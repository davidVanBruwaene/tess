(* A derivation as text: write one from a chart item, read one back, and replay it with merge/move/advance alone, no search *)

open Tess
open Recognize

(* entries are named by word, features and rank; each index points into the closure under the unrecorded steps (`advance', deriv-keeping `move') *)
type t =
  | Lex of int * string * string * int * int    (* position, word, features, rank, closure index *)
  | Null of string * int * int                  (* features, rank, closure index *)
  | Merge of t * t * int                        (* functor, argument (as `merge a b'), closure index *)
  | Move of t * int

let feat_string fs =
  String.concat " " (List.map (fun f -> try ftrtostr f with Not_found -> "?") fs)

let key it = istr it

let closure xs =
  let rec go seen frontier =
    let more = List.concat_map (fun x -> advance x @ List.filter (fun m -> m.deriv == x.deriv) (move x)) frontier in
    let fresh = List.filter (fun m -> not (List.exists (fun y -> key y = key m) seen)) more in
    let fresh = List.fold_left (fun acc m -> if List.exists (fun y -> key y = key m) acc then acc else acc @ [m]) [] fresh in
    if fresh = [] then seen else go (seen @ fresh) fresh in
  go xs xs

(* null_entries scans the whole lexicon, so both lookups are cached per lexicon *)
let cache_lx = ref [] and cache_null = ref [] and cache_words : (string, Lxcn.t list) Hashtbl.t = Hashtbl.create 64
let refresh lxcn = if not (!cache_lx == lxcn) then (cache_lx := lxcn; cache_null := null_entries lxcn; Hashtbl.reset cache_words)
let nulls_of lxcn = refresh lxcn; !cache_null
let entries_of lxcn w = refresh lxcn;
  match Hashtbl.find_opt cache_words w with Stdlib.Option.Some l -> l | Stdlib.Option.None -> let l = entries_for lxcn w in Hashtbl.add cache_words w l; l

let leaf_item pos (e : Lxcn.t) =
  { ch = lexical_chain (match pos with Stdlib.Option.Some i -> Sp (i, i + 1) | Stdlib.Option.None -> Nil);
    feats = snd e.Lxcn.syntactic_cat; movers = []; sem = e.Lxcn.expression; presup = e.Lxcn.presup;
    herit = e.Lxcn.heritage; no_accom = e.Lxcn.no_accom; lex = true; shifted = false; deriv = DLex }

let same_feats fs (e : Lxcn.t) = feat_string (snd e.Lxcn.syntactic_cat) = fs

(* the entry a leaf item came from: the physically equal meaning, else the first with its features (generated entries) *)
let rank_of cands (it : item) =
  let fs = feat_string it.feats in
  let same = List.filter (same_feats fs) cands in
  let rec find i = function
    | [] -> Stdlib.Option.none
    | e :: rest -> if e.Lxcn.expression == it.sem then Stdlib.Option.some i else find (i + 1) rest in
  match find 0 same with Stdlib.Option.Some r -> (fs, r) | Stdlib.Option.None -> (fs, 0)

exception Unwritable of string

let index_of target outs =
  let rec go i = function
    | [] -> raise (Unwritable ("no output matches " ^ key target))
    | o :: rest -> if key o = key target then i else go (i + 1) rest in
  go 0 outs

(* write: replays as it goes, so every index it records is one the reader will meet *)
let rec of_item lxcn words (it : item) : t * item =
  set_surface words;
  match it.deriv with
  | DLex ->
    (match it.ch.hd with
     | Sp (i, _) ->
       let w = List.nth words i in
       let (fs, r) = rank_of (entries_of lxcn w) it in
       let base = leaf_item (Stdlib.Option.some i) (List.nth (List.filter (same_feats fs) (entries_of lxcn w)) r) in
       let outs = closure [base] in
       (Lex (i, w, fs, r, index_of it outs), List.nth outs (index_of it outs))
     | Nil ->
       let (fs, r) = rank_of (nulls_of lxcn) it in
       let base = leaf_item Stdlib.Option.none (List.nth (List.filter (same_feats fs) (nulls_of lxcn)) r) in
       let outs = closure [base] in
       (Null (fs, r, index_of it outs), List.nth outs (index_of it outs)))
  | DMerge (a, b, _) ->
    let (da, ia) = of_item lxcn words a and (db, ib) = of_item lxcn words b in
    let outs = closure (merge ia ib) in
    let j = index_of it outs in
    (Merge (da, db, j), List.nth outs j)
  | DMove (a, _) ->
    let (da, ia) = of_item lxcn words a in
    let outs = closure (move ia) in
    let j = index_of it outs in
    (Move (da, j), List.nth outs j)

(* replay: Error names the first node that cannot be built, outermost path last *)
let rec replay lxcn words (d : t) : (item, string) result =
  set_surface words;
  let pick what outs j =
    if j >= 0 && j < List.length outs then Ok (List.nth outs j)
    else Error (Printf.sprintf "%s: index %d, but only %d outputs" what j (List.length outs)) in
  let entry what cands fs r =
    let same = List.filter (same_feats fs) cands in
    if r >= 0 && r < List.length same then Ok (List.nth same r)
    else Error (Printf.sprintf "%s: no entry of rank %d with features [%s] (%d have them)" what r fs (List.length same)) in
  match d with
  | Lex (i, w, fs, r, j) ->
    if i < 0 || i >= List.length words || List.nth words i <> w then Error (Printf.sprintf "lex %d: the word there is not %s" i w)
    else (match entry ("lex " ^ w) (entries_of lxcn w) fs r with
        | Error e -> Error e
        | Ok e -> pick ("lex " ^ w) (closure [leaf_item (Stdlib.Option.some i) e]) j)
  | Null (fs, r, j) ->
    (match entry "null" (nulls_of lxcn) fs r with
     | Error e -> Error e
     | Ok e -> pick ("null [" ^ fs ^ "]") (closure [leaf_item Stdlib.Option.none e]) j)
  | Merge (a, b, j) ->
    (match replay lxcn words a, replay lxcn words b with
     | Error e, _ | _, Error e -> Error e
     | Ok ia, Ok ib -> pick "merge" (closure (merge ia ib)) j)
  | Move (a, j) ->
    (match replay lxcn words a with Error e -> Error e | Ok ia -> pick "move" (closure (move ia)) j)

(* the recognizer's own completeness test *)
let is_complete n it =
  let is_clause c = (c = ST || c = VP || c = QC || c = JusP) in
  it.movers = [] && not it.shifted && List.length it.feats = 1 && snd (List.hd it.feats) = Cat
  && is_clause (fst (List.hd it.feats)) && yield it.ch = Good (Sp (0, n))

(* text: s-expressions; strings are quoted with their double quotes and backslashes escaped *)
let quote s =
  let b = Buffer.create (String.length s + 2) in
  Buffer.add_char b '"';
  String.iter (fun c -> if c = '"' || c = '\\' then Buffer.add_char b '\\'; Buffer.add_char b c) s;
  Buffer.add_char b '"'; Buffer.contents b

let rec to_string = function
  | Lex (i, w, fs, r, j) -> Printf.sprintf "(lex %d %s %s %d %d)" i (quote w) (quote fs) r j
  | Null (fs, r, j) -> Printf.sprintf "(null %s %d %d)" (quote fs) r j
  | Merge (a, b, j) -> Printf.sprintf "(merge %s %s %d)" (to_string a) (to_string b) j
  | Move (a, j) -> Printf.sprintf "(move %s %d)" (to_string a) j

type tok = LP | RP | Atom of string | Str of string

let tokens s =
  let n = String.length s and out = ref [] and i = ref 0 in
  while !i < n do
    (match s.[!i] with
     | '(' -> out := LP :: !out; incr i
     | ')' -> out := RP :: !out; incr i
     | ' ' | '\n' | '\t' | '\r' -> incr i
     | '"' ->
       let b = Buffer.create 16 in incr i;
       while !i < n && s.[!i] <> '"' do
         if s.[!i] = '\\' && !i + 1 < n then incr i;
         Buffer.add_char b s.[!i]; incr i done;
       incr i; out := Str (Buffer.contents b) :: !out
     | _ ->
       let st = !i in
       while !i < n && not (List.mem s.[!i] ['('; ')'; ' '; '\n'; '\t'; '\r'; '"']) do incr i done;
       out := Atom (String.sub s st (!i - st)) :: !out)
  done;
  List.rev !out

exception Malformed of string

let of_string s =
  let int_of = function Atom a -> (try int_of_string a with _ -> raise (Malformed ("not a number: " ^ a))) | _ -> raise (Malformed "expected a number") in
  let str_of = function Str x -> x | _ -> raise (Malformed "expected a quoted string") in
  let rec node = function
    | LP :: Atom "lex" :: i :: w :: fs :: r :: j :: RP :: rest -> (Lex (int_of i, str_of w, str_of fs, int_of r, int_of j), rest)
    | LP :: Atom "null" :: fs :: r :: j :: RP :: rest -> (Null (str_of fs, int_of r, int_of j), rest)
    | LP :: Atom "merge" :: rest ->
      let (a, rest) = node rest in let (b, rest) = node rest in
      (match rest with j :: RP :: rest -> (Merge (a, b, int_of j), rest) | _ -> raise (Malformed "merge: expected index and )"))
    | LP :: Atom "move" :: rest ->
      let (a, rest) = node rest in
      (match rest with j :: RP :: rest -> (Move (a, int_of j), rest) | _ -> raise (Malformed "move: expected index and )"))
    | _ -> raise (Malformed "expected (lex ...), (null ...), (merge ...) or (move ...)") in
  match node (tokens s) with
  | (d, []) -> d
  | _ -> raise (Malformed "trailing input")

let rec size = function Lex _ | Null _ -> 1 | Merge (a, b, _) -> 1 + size a + size b | Move (a, _) -> 1 + size a
let rec nulls = function Null _ -> 1 | Lex _ -> 0 | Merge (a, b, _) -> nulls a + nulls b | Move (a, _) -> nulls a
