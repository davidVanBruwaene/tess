(* Minimalist Grammar chart parser over surface order (Stabler 2001 three-component chains), on the same lexicon as `populate_chart' *)

open Tess

(* not `option': `Some' is a `gq' constructor in Tess; Nil is the empty string, Bad a failed concatenation, never conflated *)
type sp = Nil | Sp of int * int
type res = Bad | Good of sp

type chain = { spc : sp; hd : sp; cmp : sp }

(* `Owed e': e must still scope at its landing site; `Used e': consumed where it merged, kept so ATB can compare readings. Never `Vcs ()', the identity of composition. *)
type mover_sem = Used of expression | Owed of expression

type item = {
  ch     : chain;
  feats  : feature list;
  movers : (chain * feature list * mover_sem) list;
  (* alpha^a, the at-issue coordinate *)
  sem    : expression;
  (* alpha^pi, accumulated by `accum'; `Top' means presupposes nothing, never not-computed or failed *)
  presup : expression;
  (* beta^h, carried from the lexical entry *)
  herit  : heritage_fn;
  no_accom : bool;
  lex    : bool;
  (* an object took the specifier landing under a head that has not yet raised past it (Holmberg's generalization) *)
  shifted : bool;
  (* how the item was built; `DMerge'/`DMove' meanings are recomputable from the parents for phase 2 of a packed chart *)
  deriv  : deriv;
}
and deriv =
  | DLex                        (* an axiom: sem/presup came from the lexical entry *)
  (* functor, argument (as `merge a b' takes them) and the semantic branch, which the parents alone do not determine *)
  | DMerge of item * item * sem_branch
  (* the landed meaning is recorded: it cannot be recomputed from the parent *)
  | DMove of item * expression
and sem_branch =
  | BComposed                   (* sem = compose_sem a.sem b.sem *)
  | BKeepA                      (* sem = a.sem: the merge3 branch where the argument is owed *)
  | BTrace of string            (* sem = compose_sem a.sem (V t): the quantifier-trace route *)
  | BMention of string          (* sem = compose_sem a.sem (Name w): a RightQ selectee, named by its words w *)

(* the composition engine is a ref so another engine can drive the same recognizer; install it with `with_engine', and nothing here is thread-safe *)
type engine = {
  engine_name : string;
  (* the at-issue coordinate: `compose', or a port of it *)
  at_issue : expression -> expression -> expression;
  (* the pair: beta^pi, beta^h, alpha^a, alpha^pi  ->  the new pi and the heritage to carry *)
  two_dim  : expression -> heritage_fn -> expression -> expression -> expression * heritage_fn;
}

let direct_engine = {
  engine_name = "direct";
  at_issue = (fun a b -> compose a b);
  two_dim  = presup_of_application;
}

let current_engine = ref direct_engine

(* restores the old engine even if `f' raises: a leaked engine would poison every later call *)
let with_engine e f =
  let old = !current_engine in
  current_engine := e;
  (match (try Ok (f ()) with ex -> Error ex) with
   | Ok r -> current_engine := old; r
   | Error ex -> current_engine := old; raise ex)

(* bookkeeping around tess.ml's `presup_of_application'; undecided: whether the result should carry the functor's beta^h, and whether an owed argument's pi belongs here or at its landing site *)
let accum (a : item) (b : item) =
  let na = a.no_accom || b.no_accom in
  match a.herit, b.herit with
  (* D135: a Defer head holds its complement's pi; its specifier's Filter, if it has one, then places it *)
  | Defer, _ -> (a.presup, Held (b.sem, b.presup), na)
  | Held (ha, hpi), Filter g -> (andp_under (andp_under a.presup (g ha hpi)) b.presup, Trivial, na)
  | Held (_, hpi), _ -> (andp_under (andp_under a.presup hpi) b.presup, Trivial, na)
  | _ ->
  (* the functor's heritage carries over unless it staged a new one on this argument, as a binary connective does to pass its first argument's content to its second *)
  let (pi, next) = (!current_engine).two_dim a.presup a.herit b.sem b.presup in
  let hh = match a.herit with Stage _ -> next | _ -> a.herit in
  (pi, hh, na)

let mentions v e =
  let found = ref false in
  ignore (map_bottom_up (fun x -> (match x with V _ | PV _ when x = v -> found := true | _ -> ()); x) e);
  !found

(* D222, Heim 1983: the conjuncts of pi that mention the quantified argument project as [All x: restrictor] *)
let rec project_universal gq sort pv pi = match pi with
  | Lambda (t, f) -> Lambda (t, fun v -> project_universal gq sort pv (f v))
  | Uncomposed | NoSemantics -> pi
  | _ ->
    let rec flat = function Conj (x, y) -> flat x @ flat y | x -> [x] in
    let (mine, rest) = List.partition (mentions pv) (flat pi) in
    match mine with
    | [] -> pi
    | m :: ms ->
      let body = List.fold_left (fun acc c -> Conj (acc, c)) m ms in
      let univ = match naiveapply gq (Lambda (sort, fun x -> subst_var pv x body)) with
        | D (_, x, r, s) | Neg (D (_, x, r, s)) -> D (All, x, r, s)
        | Ex (xx, Conj (r, s)) | Neg (Ex (xx, Conj (r, s))) -> Un (xx, Impl (r, s))
        | _ -> Uncomposed in
      List.fold_left andp Top (rest @ [univ])

(* a quantified argument: the functor's pi takes a fresh variable, whose share then projects universally *)
let accum_q (a : item) (b : item) sort =
  match a.presup, a.herit with
  | Top, Trivial | _, (Defer | Held _ | Stage _) -> accum a b
  (* D239: a Filter head whose pi still awaits this argument takes the quantifier's fresh variable, as a Trivial one does *)
  | (Lambda _), Filter _ -> let pv = if sort = PE then PV (genplural 1) else V (gensingular 1) in
    let (pi, hh, na) = accum a { b with sem = pv } in (project_universal b.sem sort pv pi, hh, na)
  | _, Filter _ -> accum a b
  | _ ->
    let pv = if sort = PE then PV (genplural 1) else V (gensingular 1) in
    let (pi, hh, na) = accum a { b with sem = pv } in
    (project_universal b.sem sort pv pi, hh, na)

let spstr = function Nil -> "-" | Sp (a,b) -> Printf.sprintf "%d-%d" a b
let chstr c = Printf.sprintf "(%s,%s,%s)" (spstr c.spc) (spstr c.hd) (spstr c.cmp)

let cat2 (x : sp) (y : sp) : res =
  match x, y with
  | Nil, y -> Good y
  | x, Nil -> Good x
  | Sp (a,b), Sp (c,d) -> if b = c then Good (Sp (a,d)) else Bad

let cat3 a b c = match cat2 a b with Bad -> Bad | Good ab -> cat2 ab c
let yield ch = cat3 ch.spc ch.hd ch.cmp
let is_licensee (_,s) = s = Minus || s = SMinus
let lexical_chain s = { spc = Nil; hd = s; cmp = Nil }

(* each lexicon is scanned once: its entries by word form, in lexicon order, and its null heads; keyed on physical identity, the last four kept *)
let lex_indexes : (Lxcn.t list * ((string, Lxcn.t list) Hashtbl.t * Lxcn.t list)) list ref = ref []
let lex_index lxcn = match List.assq_opt lxcn !lex_indexes with
  | Stdlib.Option.Some i -> i
  | _ ->
    let t = Hashtbl.create 4096 in
    List.iter (fun (e : Lxcn.t) -> Inflection.iter (fun w ->
      Hashtbl.replace t w (e :: (try Hashtbl.find t w with Not_found -> []))) e.Lxcn.morphology) (List.rev lxcn);
    let nulls = List.filter (fun (e : Lxcn.t) ->
      is_null_form (match fst e.Lxcn.syntactic_cat with x :: _ -> x | [] -> "")) lxcn in
    lex_indexes := (lxcn, (t, nulls)) :: List.filteri (fun i _ -> i < 3) !lex_indexes;
    (t, nulls)

let entries_for lxcn w =
  let w = String.lowercase_ascii w in
  (* additive, not a fallback: a token may be both an enumerated cardinal and a quantity *)
  (try Hashtbl.find (fst (lex_index lxcn)) w with Not_found -> [])
  @ List.concat_map (fun gen -> gen w) !Tess.open_class

let null_entries lxcn = snd (lex_index lxcn)

(* the words of the sentence being parsed, from which a mentioned selectee's name is read (RightQ) *)
let surface : string array ref = ref [||]
let surface_of : string list ref = ref []
let set_surface words = if not (!surface_of == words) then (surface_of := words; surface := Array.of_list words)

(* D392: main-verb `do' never begins a sentence finite (only auxiliaries invert); `do not' and `do you' are taken as the auxiliary *)
let initial_main_do i w (e : Lxcn.t) =
  fst e.Lxcn.syntactic_cat = ["do"]
  && List.exists (fun f -> f = (KObj,Pos) || f = (KObj2,Pos)) (snd e.Lxcn.syntactic_cat)
  && ((i = 0 && (let w = String.lowercase_ascii w in w = "did" || w = "does"))
      || (i + 1 < Array.length !surface && List.mem (String.lowercase_ascii (!surface).(i + 1)) ["not"; "you"]))

(* D481: a question's `does' never directly precedes a non-third-person or plural pronoun *)
let does_q_misagrees i w (e : Lxcn.t) =
  String.lowercase_ascii w = "does" && List.mem (QC, Cat) (snd e.Lxcn.syntactic_cat)
  && i + 1 < Array.length !surface && List.mem (String.lowercase_ascii (!surface).(i + 1)) ["i"; "you"; "we"; "they"]

(* D389: nounless `own' only where no noun or adjective follows, which own_mod takes instead; a coordinator selects two nouns *)
let bare_own_before_noun lxcn i (e : Lxcn.t) =
  let nominal c = c = N || c = Npl || c = Nmass in
  let noun_or_adj fs = match fs with
    | (c, Cat) :: _ -> nominal c
    | (c, Right) :: _ when nominal c -> List.exists (fun (c, l) -> l = Cat && nominal c) fs
        && List.length (List.filter (fun (c, l) -> l = Right && nominal c) fs) = 1
    | _ -> false in
  (match snd e.Lxcn.syntactic_cat with [((OwnN | OwnNpl), Cat)] -> true | _ -> false)
  && i + 1 < Array.length !surface
  && List.exists (fun (x : Lxcn.t) -> noun_or_adj (snd x.Lxcn.syntactic_cat)) (entries_for lxcn (!surface).(i + 1))

(* D453: a begin entry over a gerund never takes `having V-en', whose meaning is the bare participle's *)
let begin_having i (e : Lxcn.t) =
  (match snd e.Lxcn.syntactic_cat with (IngN, Right) :: ((VB | VBg), Cat) :: _ -> true | _ -> false)
  && i + 1 < Array.length !surface && !surface.(i + 1) = "having"

(* D422: contact_after.(i) when word i can end a noun and word i+1 can begin a pronoun or name subject *)
let contact_after : bool array ref = ref [||] and contact_of : string list ref = ref []
(* the longest contact relative built, in words: a cost bound, not a claim about English *)
let contact_max = 4
let is_contact_entry (e : Lxcn.t) = List.exists (fun (c, _) -> c = WHc) (snd e.Lxcn.syntactic_cat)
let has_entry p es = List.exists (fun (e : Lxcn.t) -> p (snd e.Lxcn.syntactic_cat)) es
let nominal_feats fs = match fs with
  | ((N | Npl | Nmass), Cat) :: _ -> true | ((RC | RCpl), Right) :: (DP, Cat) :: _ -> true | _ -> false
(* D421/D423: `P which', `which' after a P twin, and relative `where' after a noun, each only where its neighbour is *)
let rel_pp_misplaced a i (e : Lxcn.t) =
  let fs = snd e.Lxcn.syntactic_cat and m = Array.length a in
  let at j p = j >= 0 && j < m && has_entry p a.(j) in
  let word j w = j >= 0 && j < Array.length !surface && String.lowercase_ascii (!surface).(j) = w in
  (List.mem (Prw, Cat) fs && not (i > 0 && at (i + 1) (List.mem (DPrw, Cat))))
  || (List.mem (DPrw, Cat) fs && not (at (i - 1) (List.mem (Prw, Cat))))
  (* D354's rel_op_for already builds `for whom' *)
  || (List.mem (DPrw, Cat) fs && i > 0 && i < Array.length !surface
      && String.lowercase_ascii (!surface).(i - 1) = "for" && String.lowercase_ascii (!surface).(i) = "whom")
  || (fs = [(PP, Cat); (WHpp, Minus)] && not (at (i - 1) nominal_feats))
  (* D483: the same two checks for a P twin over an interrogative; `for what reason' is for_reason's *)
  || (List.exists (fun (c, l) -> c = DPqw && l = Right) fs && not (at (i + 1) (List.mem (DPqw, Cat)) && not (word i "for" && (word (i + 2) "reason" || word (i + 2) "cause"))))
  || (List.mem (DPqw, Cat) fs && not (at (i - 1) (List.exists (fun (c, l) -> c = DPqw && l = Right))))
  || (List.mem (WhRsn, Cat) fs && not (word (i - 1) "for"))
  (* D484: in `how many sons have you' the object is `how many sons' *)
  || (List.mem (WHQ, Minus) fs && (match fs with (_, Right) :: (DP, Cat) :: _ -> true | _ -> false)
      && List.exists (fun j -> (word j "have" || word j "had") && word (j + 1) "you") (List.init (Array.length !surface) (fun j -> j)))
  (* a preposition's `what N' is the P twin's *)
  || (List.exists (fun (c, l) -> (c = WHQ || c = WHQO) && l = Minus) fs && (match fs with ((N | Nmass | Npl), Right) :: (DP, Cat) :: _ -> true | _ -> false)
      && at (i - 1) (List.exists (fun (c, l) -> c = DPqw && l = Right)))
(* D462: and_v and the objectless verbs it joins, each only where the two verbs stand next to `and' in one form *)
let vt_form fs = let rec go = function (Vt, Cat) :: l -> [List.map fst l] | _ :: r -> go r | [] -> [] in go fs
let vt_misplaced a i (e : Lxcn.t) =
  let fs = snd e.Lxcn.syntactic_cat and m = Array.length a in
  let at j bare form = j >= 0 && j < m && has_entry (fun gs -> vt_form gs = [form] && (not bare || List.hd gs = (Vt, Cat))) a.(j) in
  let pair j form = j > 0 && has_entry (function (Vt, CLeft) :: _ -> true | _ -> false) a.(j) && at (j - 1) true form && at (j + 1) false form in
  match fs with
  | (Vt, CLeft) :: r -> let rec lead = function (c, SPos) :: l -> c :: lead l | _ -> [] in not (pair i (lead r))
  | _ -> (match vt_form fs with
      | [form] -> not ((i + 1 < m && pair (i + 1) form) || (i > 0 && pair (i - 1) form))
      | _ -> false)
let opens_fronted () =
  let w0 = if Array.length !surface > 0 then String.lowercase_ascii (!surface).(0) else "" in
  List.mem w0 ["when"; "if"; "as"; "while"; "after"; "before"; "though"; "although"; "because"; "since"; "until"; "once"; "unless"; "whenever"]
  || (String.length w0 > 4 && String.sub w0 (String.length w0 - 3) 3 = "ing" && not (List.mem w0 ["everything"; "something"; "nothing"; "anything"]))
(* D449: the quote's `to' only right after one of say_voc's verbs (the grammar's `communicative') *)
let communicative_forms = ["say"; "says"; "said"; "saying"; "reply"; "replies"; "replied"; "replying"; "answer"; "answers"; "answered"; "answering";
  "exclaim"; "exclaims"; "exclaimed"; "exclaiming"; "cry"; "cries"; "cried"; "crying"; "declare"; "declares"; "declared"; "declaring"]
let to_quote_misplaced i (e : Lxcn.t) =
  List.mem (ToQh, Cat) (snd e.Lxcn.syntactic_cat)
  && not (i > 0 && i - 1 < Array.length !surface && List.mem (String.lowercase_ascii (!surface).(i - 1)) communicative_forms)
(* D494: a theme's middle phrase only between a verb that selects it and a later `to' *)
let mid_misplaced a i (e : Lxcn.t) = List.mem (MidO, Cat) (snd e.Lxcn.syntactic_cat)
  && not (List.exists (fun j -> has_entry (List.mem (MidO, Right)) a.(j)) (List.init i (fun j -> j))
          && List.exists (fun j -> j > i && !surface.(j) = "to") (List.init (Array.length !surface) (fun j -> j)))
(* D511: gap_sites.(k) when word k is a transitive verb after `to', with no object word after it, and a verb that selects ToCG stands two words or more before `to' *)
let gap_sites : bool array ref = ref [||]
let find_gap_sites ents =
  let a = Array.of_list ents in
  let nominal c = c = N || c = Npl || c = Nmass in
  let starts_object fs = match fs with
    | ((DP | DPsl | RDP | RFL), Cat) :: _ | (_, Right) :: ((DP | DPsl), Cat) :: _ -> true
    | (c, Cat) :: _ -> nominal c
    | (c, Right) :: (c', Cat) :: _ -> nominal c && nominal c'
    | _ -> false in
  let trans fs = match fs with (DP, Right) :: (KObj, Pos) :: (VB, Cat) :: _ -> true | _ -> false in
  let selects k = List.exists (fun j -> has_entry (List.mem (ToCG, Right)) a.(j)) (List.init (max 0 (k - 2)) (fun j -> j)) in
  Array.init (Array.length a) (fun k -> k > 2 && !surface.(k - 1) = "to" && has_entry trans a.(k) && selects k
    && not (k + 1 < Array.length a && has_entry starts_object a.(k + 1)))
let gap_site k = k >= 0 && k < Array.length !gap_sites && !gap_sites.(k)
let gap_misplaced a i (e : Lxcn.t) = let fs = snd e.Lxcn.syntactic_cat in
  (List.mem (ToCG, Cat) fs && not (gap_site (i + 1)))
  || (List.mem (MidG, Cat) fs && not (List.exists gap_site (List.init (Array.length !gap_sites) (fun k -> if k > i + 2 then k else -1))
       && i > 1 && List.exists (fun j -> has_entry (List.mem (MidG, Right)) a.(j)) (List.init (i - 1) (fun j -> j))))
  || (List.mem (ToCG, Right) fs && not (List.exists gap_site (List.init (Array.length !gap_sites) (fun k -> if k > i + 2 then k else -1))))
(* D511: what is given or had to eat is some food, never food in general *)
let gap_theme_gen a b = List.mem (ToCG, Right) a.feats
  && (match b.sem with
      | Lambda (CF (s, TF), f) -> (match f (Lambda (s, fun _ -> T ("gap-probe", []))) with D (Gen, _, _, _) -> true | _ -> false)
      | _ -> false)
(* D450: a tag twin needs a speaker and a clause of two words or more after its verb *)
let qts_misplaced i (e : Lxcn.t) = List.mem (QTS, Cat) (snd e.Lxcn.syntactic_cat) && Array.length !surface - i - 1 < 3
(* D451: the two asyndeton heads, and the sentences they are kept out of: an attitude, communicative or tag verb would read its clause as a second root clause *)
let is_asyn_entry (e : Lxcn.t) = match snd e.Lxcn.syntactic_cat with
  | [(ST, RightB); (ST, RightB); (VocS, Cat)] | [(ST, RightB); (JusP, RightB); (JusP, Cat)] -> true | _ -> false
let asyn_blocked ents =
  (* `tell' has no that-clause entry, so no feature below marks it as taking a clause *)
  Array.exists (fun w -> List.mem (String.lowercase_ascii w) ["tell"; "tells"; "told"; "telling"]) !surface ||
  opens_fronted () || List.exists (List.exists (fun (e : Lxcn.t) -> let fs = snd e.Lxcn.syntactic_cat in
    List.mem (ATT, SMinus) fs || List.mem (ATTP, SMinus) fs || List.mem (VocQ, RightB) fs
    (* a verb with a that-clause (`it happened the fox relaxed') would read its clause as a second root clause too *)
    || (match fs with (ThatP, Right) :: (c, Cat) :: _ -> List.mem c [VB; LvP; SLvPt; StatPv; HapPass] | _ -> false)
    || (match fs with (DP, Right) :: _ -> List.exists (fun f -> List.mem f [(ST, Cat); (QTS, Cat); (QTagI, Cat); (QTagP, Cat)]) fs | _ -> false))) ents
(* the null heads that need a ToQh or QTS word in the sentence *)
let is_to_quote_entry (e : Lxcn.t) = List.exists (fun f -> f = (ToQ, Right) || f = (ToQh, CRight)) (snd e.Lxcn.syntactic_cat)
let is_tag_cont_entry (e : Lxcn.t) = List.mem (QTS, RightB) (snd e.Lxcn.syntactic_cat)
(* D450/D451: a root pair's second clause ends the sentence and its first begins it, so neither is the whole sentence *)
let root_pair_misplaced a b =
  let edge = match a.feats with
    | [(ST, RightB); (ST, RightB); (VocS, Cat)] | [(ST, RightB); (JusP, RightB); (JusP, Cat)] | [(VP, RightB); (QTS, RightB); (VocS, Cat)]
    | [((JusP | QC), Right); (QTS, RightB); (VocS, Cat)] -> `End
    | [(ST, RightB); (VocS, Cat)] | [(JusP, RightB); (JusP, Cat)] | [(QTS, RightB); (VocS, Cat)] -> `Start
    | _ -> `None in
  match edge, yield b.ch with
  | `None, _ -> false
  | `End, Good (Sp (st, en)) -> en <> Array.length !surface || st = 0
  | `Start, Good (Sp (st, _)) -> st <> 0
  | _ -> true
(* D485: words with a double-object entry, and verbs that take two objects in English though the lexicon gives them one *)
let double_object_verbs = ["ask"; "pay"; "lend"; "offer"; "grant"; "owe"; "leave"; "cause"; "deny"; "wish"; "make"; "call"; "name"; "think"; "find"; "get"; "fetch"; "hand";
  "cost"; "read"; "write"; "envy"; "forgive"; "allow"; "win"; "render"; "serve"; "throw"; "consider"; "appoint"; "elect"; "cook"; "deem"; "pronounce"; "choose"]
let double_object_past = ["paid"; "lent"; "left"; "made"; "thought"; "found"; "got"; "wrote"; "won"; "threw"; "chose"; "chosen"; "written"; "thrown"; "making"; "leaving";
  "naming"; "writing"; "causing"; "getting"; "winning"; "serving"; "choosing"; "envied"; "envies"; "denied"; "denies"; "denying"]
let double_object_word w =
  let stem_of v = w = v || w = v ^ "s" || w = v ^ "ed" || w = v ^ "d" || w = v ^ "ing" || w = v ^ "es" in
  List.mem w double_object_past || List.exists stem_of double_object_verbs
let double_object : bool array ref = ref [||]
let double_object_sites ents = Array.of_list (List.mapi (fun i es ->
  double_object_word (String.lowercase_ascii (!surface).(i))
  || List.exists (fun (e : Lxcn.t) -> match snd e.Lxcn.syntactic_cat with
       | ((DP | RFL), Right) :: (KObj, Pos) :: ((DP | DPsl), Right) :: rest -> List.mem (VB, Cat) rest | _ -> false) es) ents)
let contact_sites ents =
  let has = has_entry and nominal = nominal_feats in
  (* a pronoun or name subject only: a determiner subject is left out to bound the chart *)
  let dp_start fs = match fs with (DP, Cat) :: _ -> true | _ -> false in
  (* a word that can head a relative or a question (who, which, that) begins the overt relative instead *)
  let rel_word fs = List.exists (fun (c, l) -> (l = Cat && (c = RC || c = RCpl)) || c = WH || c = WHpl || c = WHQ || c = WHQO) fs in
  let a = Array.of_list ents in
  let m = Array.length a in
  (* a sentence opening with a subordinate clause or a participle has its main subject after a noun there, which the relative would swallow *)
  let fronted = opens_fronted () in
  (* a noun just after a tag verb (`said the wolf you drink …') is D429's inverted speaker, which the relative would swallow *)
  let w k = if k >= 0 && k < Array.length !surface then String.lowercase_ascii (!surface).(k) else "" in
  let tagv k = List.mem (w k) ["said"; "says"; "replied"; "cried"; "asked"; "answered"; "returned"; "exclaimed"] in
  Array.init m (fun i -> not fronted && i + 1 < m && has nominal a.(i) && has dp_start a.(i + 1) && not (has rel_word a.(i + 1))
    (* D482: in `what reason he had' the pronoun begins the question's clause *)
    && not (List.mem (w (i - 1)) ["what"; "which"])
    && not (tagv (i - 1) || tagv (i - 2)))
(* D501, D506, D507: the general `a N' entries exist only where `a' or `an' precedes a present singular form, does or will *)
let is_gen_entry (e : Lxcn.t) = List.exists (fun (c, _) -> c = KGen || c = TPg || c = TAuxg) (snd e.Lxcn.syntactic_cat)
let gen_site words ents =
  let rec go seen = function
    | (w, es) :: r -> (seen && (List.mem w ["is"; "does"; "doesn't"; "does-not"; "will"] || List.exists (fun (e : Lxcn.t) -> List.mem (SG3, SMinus) (snd e.Lxcn.syntactic_cat)) es))
        || go (seen || w = "a" || w = "an") r
    | [] -> false in
  go false (List.combine words ents)

(* D504: appos_competes.(i) when a definite at word i follows a transitive verb, a preposition after one, or a particle, so a second definite may be its object or the next subject *)
let appos_competes : bool array ref = ref [||] and appos_contact : bool array ref = ref [||]
let appos_competing ents =
  let a = Array.of_list ents in
  (* fronted `did' is the auxiliary (D392), so `did his son the youth relax' keeps its subject *)
  let trans k = k >= 0 && not (k = 0 && List.mem (String.lowercase_ascii !surface.(0)) ["do"; "did"; "does"]) && has_entry (fun fs ->
    List.exists (fun (c, l) -> l = Cat && (c = VB || c = VBg || c = IngN)) fs && List.mem (KObj, Pos) fs
    && List.exists (fun (c, l) -> l = Right && (c = DP || c = DPsl)) fs) a.(k) in
  let prep k = k >= 0 && has_entry (List.mem (P, Cat)) a.(k) in
  (* a particle homograph of a preposition (`standing up in the court', `persisted in his effort the man') would end the phrase before the definite *)
  let particle k = k >= 0 && has_entry (fun fs -> List.mem (PartPby, Cat) fs || List.mem (PartP, Cat) fs) a.(k) in
  let verb k = k < Array.length a && has_entry (fun fs -> List.mem (VB, Cat) fs) a.(k) in
  (Array.init (Array.length a) (fun i -> trans (i - 1) || particle (i - 1) || (prep (i - 1) && trans (i - 2))),
   (* appos_contact.(i): `the cat the lion admired relaxed' is a relative without its pronoun, not an appositive and a participle *)
   Array.init (Array.length a) (fun i -> trans i && verb (i + 1)))

(* D484: the tense that inverts main-verb `have': no other verb raises to it, and only over a pronoun subject directly after *)
let is_have_q_entry fs = match fs with (LvP, CLeftO) :: r -> List.mem (TAuxQ, Cat) r | _ -> List.mem (HVQ, SMinus) fs
let have_q_word i = i + 1 < Array.length !surface
  && (let at j = String.lowercase_ascii (!surface).(j) and third = ["he"; "she"; "it"] and other = ["i"; "you"; "we"; "they"] in
      match at i with "has" -> List.mem (at (i + 1)) third | "have" -> List.mem (at (i + 1)) other | "had" -> List.mem (at (i + 1)) (third @ other) | _ -> false)

let axioms lxcn words =
  set_surface words;
  let n = List.length words in
  let out = ref [] in
  let ents = List.map (entries_for lxcn) words in
  contact_after := contact_sites ents; contact_of := words;
  (let (c, v) = appos_competing ents in appos_competes := c; appos_contact := v);
  double_object := double_object_sites ents; gap_sites := find_gap_sites ents;
  let contact = Array.exists (fun b -> b) !contact_after in
  let generic = gen_site words ents in
  let asyn = n >= 4 && not (asyn_blocked ents) in
  let ea = Array.of_list ents in
  List.iteri (fun i (w, es) ->
    List.iter (fun (e : Lxcn.t) -> if not (initial_main_do i w e || does_q_misagrees i w e || bare_own_before_noun lxcn i e || begin_having i e || rel_pp_misplaced ea i e
                                           || to_quote_misplaced i e || qts_misplaced i e || vt_misplaced ea i e || mid_misplaced ea i e || gap_misplaced ea i e
                                           || (not generic && is_gen_entry e)) then
      out := { ch = lexical_chain (Sp (i, i+1)); feats = snd e.Lxcn.syntactic_cat;
               movers = []; sem = e.Lxcn.expression; presup = e.Lxcn.presup;
               herit = e.Lxcn.heritage; no_accom = e.Lxcn.no_accom; lex = true; shifted = false; deriv = DLex } :: !out)
      es) (List.combine words ents);
  let lex_has c = List.exists (fun it -> List.mem (c, Cat) it.feats) !out in
  let has_toq = lex_has ToQh and has_qts = lex_has QTS in
  (* D495: the participle's object-control head only beside a verb that selects it *)
  let has_ingco = List.exists (fun it -> List.mem (IngCO, Right) it.feats) !out in
  let has_gap = Array.exists (fun b -> b) !gap_sites in
  let have_q = List.exists (fun i -> have_q_word i) (List.init n (fun i -> i)) in
  let nulls = List.filter (fun e -> (generic || not (is_gen_entry e)) && (have_q || not (is_have_q_entry (snd e.Lxcn.syntactic_cat))) && (contact || not (is_contact_entry e)) && (asyn || not (is_asyn_entry e))
    && (has_toq || not (is_to_quote_entry e)) && (has_qts || not (is_tag_cont_entry e))
    && (has_gap || not (List.mem (WHg, Minus) (snd e.Lxcn.syntactic_cat)))
    && (has_ingco || not (List.mem (IngCO, Cat) (snd e.Lxcn.syntactic_cat)))) (null_entries lxcn) in
  (* one copy: items are used freely, so a second is refused as a duplicate *)
  List.iter (fun (e : Lxcn.t) ->
      out := { ch = lexical_chain Nil; feats = snd e.Lxcn.syntactic_cat;
               movers = []; sem = e.Lxcn.expression; presup = e.Lxcn.presup;
               herit = e.Lxcn.heritage; no_accom = e.Lxcn.no_accom;
               lex = true; shifted = false; deriv = DLex } :: !out) nulls;
  !out

(* the current engine's at-issue composition, by default the volume's `compose' *)
let compose_sem a b = (!current_engine).at_issue a b

let advance a = match a.feats with
  (* Join/MinusJoin consume a feature and no string; `deriv' is inherited because `sem' is unchanged *)
  | (_, j) :: rest when j = MinusJoin || j = Join -> [{ a with feats = rest }]
  | _ -> []

(* total over the sorts: a sort added to `value' must be added here too *)
let rec tystr = function
  | E -> "e" | S -> "v" | PE -> "E" | PS -> "V" | TF -> "t" | EMPTY -> "0"
  | I -> "i" | W -> "w" | Deg -> "n"
  | CF (a, b) -> "<" ^ tystr a ^ "," ^ tystr b ^ ">"

(* census of merge3 calls by argument type, functor type and whether composition succeeded; `gate_by_type' is read off it. Off by default. *)
let gate_census = ref false
let gate_tbl : (string * string * bool, int) Hashtbl.t = Hashtbl.create 256
let gate_bad : (string * string * bool, int) Hashtbl.t = Hashtbl.create 64
let gate_n = ref 0 and gate_disagree = ref 0
let gate_census_reset () =
  Hashtbl.reset gate_tbl; Hashtbl.reset gate_bad; gate_n := 0; gate_disagree := 0

let tystr_of e = (try tystr (read_type e) with _ -> "?")

(* positive control: the predicate ignores the functor's type, so a census run must report disagreements *)
let gate_perturb = ref false

(* Categorial Type Transparency: merge3 composes exactly when the functor's argument type is the argument's type, so a generalised quantifier never composes there *)
let gate_by_type asem bsem =
  if !gate_perturb then
    (try (match read_type bsem with E | PE -> true | _ -> false) with _ -> false)
  else
  try (match read_type asem with
       | CF (argty, _) -> argty = read_type bsem
       | _ -> false)
  with _ -> false

let is_gq_type e =
  try (match read_type e with CF (CF ((E | PE), TF), TF) -> true | _ -> false)
  with _ -> false

(* per-phase call counts and per-round times, off by default; counts, not per-call timers, which would inflate the phase being measured *)
let phase = ref false
let n_key = ref 0 and n_added = ref 0
and n_merge_call = ref 0 and n_merge_out = ref 0
and n_move_call = ref 0 and n_move_out = ref 0
and n_adv_call = ref 0 and n_adv_out = ref 0
and n_bucket_scan = ref 0
and n_smc_reject = ref 0 and n_str_reject = ref 0 and n_sem_reject = ref 0

(* allocation-free SMC check; off by default because it is not measurably faster than `smc_ok_slow' *)
let smc_fast = ref false
(* `smc_audit' runs both checks and counts disagreements; `smc_audit_break' corrupts the fast path as a positive control *)
let smc_audit = ref false
let smc_audit_break = ref false
let n_smc_disagree = ref 0
let round_times : float list ref = ref []
let phase_reset () =
  n_key := 0; n_added := 0; n_merge_call := 0; n_merge_out := 0;
  n_move_call := 0; n_move_out := 0; n_adv_call := 0; n_adv_out := 0;
  n_bucket_scan := 0; n_smc_reject := 0; n_str_reject := 0; n_sem_reject := 0;
  round_times := []

(* D144, ATB: two movers unify when chain, features and meaning are one; the first licensee overt, no QT *)
let sp_eq x y = match x, y with Nil, Nil -> true | Sp (a, b), Sp (c, d) -> a = c && b = d | _ -> false
(* the physical meaning test goes first: it refuses almost every candidate pair without a polymorphic compare *)
let atb_mover_match (cb, fb, sb) (ca, fa, sa) =
  (match sb, sa with Owed e1, Owed e2 -> e1 == e2 | Used e1, Used e2 -> e1 == e2 | _ -> false)
  && sp_eq cb.spc ca.spc && sp_eq cb.hd ca.hd && sp_eq cb.cmp ca.cmp && fb = fa
  (* D460: and the controlled PRO, which only a to-infinitive's head checks, above the coordination *)
  && (match fb with (_, Minus) :: _ | (PRO, SMinus) :: _ -> true | _ -> false)
  && not (List.exists (fun (c, _) -> c = QT) fb)
let rec atb_remove m = function
  | [] -> []
  | x :: rest -> if atb_mover_match m x then [rest] else List.map (fun r -> x :: r) (atb_remove m rest)
(* D417: a quantifier that scopes over a conjunction as it does over one conjunct: existential or Gen, never every or no *)
let atb_scope_free = function
  | D ((Some | Gen), _, _, _) | Ex _ | Rex _ | RestrEx _ -> true
  | _ -> false
let atb_extra_ok (_, fb, sem) =
  fb = [(QT, SMinus)]
  && (let probe = T ("atb-probe", []) in
      match (match sem with Owed e | Used e -> e) with
      | Lambda (TF, f) -> atb_scope_free (f probe)
      | Lambda (CF (s, TF), f) -> atb_scope_free (f (Lambda (s, fun _ -> probe)))
      | _ -> false)
(* Stdlib.Some: the left conjunct's movers the right conjunct lacks; an unmatched mover on either side must pass `atb_extra_ok' *)
let atb_split bms ams =
  let rec go bms ams bx = match bms with
    | [] -> if List.for_all atb_extra_ok ams then Stdlib.Option.some (List.rev bx) else Stdlib.Option.none
    | m :: rest -> (match atb_remove m ams with
                    | r :: _ -> go rest r bx
                    | [] -> if atb_extra_ok m then go rest ams (m :: bx) else Stdlib.Option.none) in
  go bms ams []
let atb_left_extras b a = match atb_split b.movers a.movers with Stdlib.Option.Some x -> x | Stdlib.Option.None -> []
(* the lexical head of an item, found through its derivation's functors *)
let rec atb_head it = match it.deriv with
  | DLex -> [it]
  | DMove (x, _) -> atb_head x
  | DMerge (f, _, _) -> if f.lex then [f] else atb_head f
(* D505: verbs of state, which TESS builds as events with an Agent, so the logical form cannot tell them apart *)
let state_verb_forms = Hashtbl.create 256
let () =
  let reg r = let e = String.ends_with ~suffix:"e" r in
    [r; r ^ "s"; (if e then r ^ "d" else r ^ "ed"); (if e then String.sub r 0 (String.length r - 1) else r) ^ "ing"] in
  List.iter (fun w -> Hashtbl.replace state_verb_forms w ())
    (List.concat_map reg ["love"; "hate"; "like"; "dislike"; "fear"; "dread"; "admire"; "respect"; "value"; "despise"; "detest";
       "trust"; "distrust"; "doubt"; "want"; "desire"; "need"; "lack"; "own"; "possess"; "resemble"; "contain"; "deserve"; "live"; "reside"; "inhabit"; "exist"; "believe"]
     @ ["pity"; "pities"; "pitied"; "pitying"; "envy"; "envies"; "envied"; "envying"; "know"; "knows"; "knew"; "known"; "knowing";
        "understand"; "understands"; "understood"; "understanding"; "have"; "has"; "had"; "having"; "belong"; "belongs"; "belonged"; "belonging";
        "prefer"; "prefers"; "preferred"; "preferring"; "abhor"; "abhors"; "abhorred"; "abhorring"; "dwell"; "dwells"; "dwelt"; "dwelled"; "dwelling"])
(* D505: the generic bare noun: only its null determiners are empty heads over Npl or Nmass owing QT *)
let bare_generic b = List.mem (QT, SMinus) b.feats && (match atb_head b with
  | [h] -> h.ch.hd = Nil && (match h.feats with ((Npl | Nmass), Right) :: (DP, Cat) :: _ -> true | _ -> false)
  | _ -> false)
(* a slot that checks its DP's case on the spot: an object's or a preposition's, never a subject's *)
let object_slot f = match f.feats with (DP, _) :: (k, Pos) :: _ -> k <> KNom && k <> KNom2 | _ -> false
let verbal_cat c = List.mem c [VB; VBpass; PassV; CausP; CausPpass; CausPco; CausPq; LvP; LvPe; LvPc; ProgP; PerfP; PassP; NegD; NegL]
(* the group atom's verb, judged once its constitutive Voice is on: its rule and habit Voices are states *)
let verbal_below c = verbal_cat c || c = VBg || c = CausPg
let owes_qt (_, mf, _) = List.mem (QT, SMinus) mf
let finite_head f = f.lex && List.exists (fun (c, s) -> s = Cat && List.mem c [TP; TPp; TPg; TAuxg; TAux; TAuxV; TAuxD; TAuxQ; NegP; BareC; BareCN]) f.feats
let word_of it = match it.ch.hd with Sp (i, _) when i < Array.length !surface -> !surface.(i) | _ -> ""
let rec verb_words it = match it.deriv with
  | DLex -> if it.ch.hd <> Nil && List.exists (fun f -> f = (VB, Cat) || f = (VBpass, Cat) || f = (PassV, Cat) || f = (VBg, Cat)) it.feats then [word_of it] else []
  | DMove (x, _) -> verb_words x
  | DMerge (f, c, _) -> verb_words f @ (match c.feats with (k, Cat) :: _ when verbal_below k -> verb_words c | _ -> [])
(* the verbs of the smallest projection or conjunct around a generic object, or None when the mover is something else or a finite tense stands between *)
let rec gen_object it e = match it.deriv with
  | DLex -> Stdlib.Option.none
  | DMove (x, _) -> gen_object x e
  | DMerge (f, c, _) ->
      let has i = List.exists (fun (_, _, ms) -> (match ms with Owed e' | Used e' -> e') == e) i.movers in
      let r = if has f then gen_object f e
        else if has c then (if finite_head f || (f.lex && word_of f = "accustomed") then Stdlib.Option.none else
          match gen_object c e, c.feats with
          | Stdlib.Option.Some _, (k, Cat) :: _ when not (verbal_below k) -> Stdlib.Option.some []
          | r, _ -> r)
        else if object_slot f && bare_generic c then Stdlib.Option.some [] else Stdlib.Option.none in
      (match r with Stdlib.Option.Some [] -> Stdlib.Option.some (verb_words it) | r -> r)
let event_verbs ws = ws <> [] && not (List.for_all (Hashtbl.mem state_verb_forms) ws)
let gen_object_event it (_, _, ms) = match gen_object it (match ms with Owed e | Used e -> e) with
  | Stdlib.Option.Some ws -> event_verbs ws | Stdlib.Option.None -> false
(* a conjunct below the tense has its own landing site, causp_qclose *)
let rec gen_closed it = match it.deriv with
  | DLex -> false
  | DMove (x, _) -> gen_closed x
  | DMerge (f, c, _) ->
      (match f.feats with
       | (CausP, Right) :: (QT, SPos) :: _ when f.lex -> List.exists (fun m -> owes_qt m && gen_object_event c m) c.movers
       | _ -> false)
      || gen_closed f || (not (finite_head f) && gen_closed c)
(* D505: one past event is no evidence for a generality, so a bare-noun generic merged as an object or under a preposition is dead once its own clause is past and has an agent *)
let gen_past_dead a b arest =
  let direct = object_slot a && bare_generic b in
  let head = a.lex && (match a.feats with
    | ((LvP | ProgP | PerfP | PassP), _) :: _ -> finite_head a && (List.mem (PST, SPos) arest || List.mem (word_of a) ["did"; "didn't"; "did-not"]
                                                                  || (a.ch.hd = Nil && List.exists (fun f -> f = (BareC, Cat) || f = (BareCN, Cat)) arest && Array.mem "did" !surface))
    | (NegD, _) :: _ -> word_of a = "did" || (a.ch.hd = Nil && Array.mem "did" !surface)
    | _ -> false) in
  (* `was caught and squeezed to death': the second participle borrows the first one's tense *)
  let borrowed = (match a.feats with (TPp, RightATB) :: _ -> List.exists (fun h -> List.mem (PST, SPos) h.feats) (atb_head b) | _ -> false) in
  let conj = head && Array.exists (fun w -> w = "and" || w = "but" || w = "or") !surface in
  (direct || conj || List.exists owes_qt a.movers || List.exists owes_qt b.movers)
  && (head || borrowed || (List.exists (fun (c, s) -> s = Cat && verbal_cat c) arest
               && (List.mem (PST, SMinus) arest || List.exists (fun (_, mf, _) -> List.mem (PST, SMinus) mf) a.movers
                   || List.exists (fun (_, mf, _) -> List.mem (PST, SMinus) mf) b.movers)))
  (* a finite head itself ends the clause, so there the movers are read below it *)
  && (let it = if head then b else if borrowed then a else { a with feats = arest; movers = a.movers @ b.movers; deriv = DMerge (a, b, BComposed) } in
      (direct && event_verbs (verb_words it)) || List.exists (fun m -> owes_qt m && gen_object_event it m) it.movers || (conj && gen_closed b))
(* a simple eventive TP: its head is a null tense head over LvP, a clause CausP coordination already derives *)
let simple_eventive_tp it = match atb_head it with
  | [h] -> (match h.feats with (LvP, Right) :: _ -> yield h.ch = Good Nil | _ -> false)
  | _ -> false
(* nothing moves into a coordinated TP, so the left conjunct must end where the coordinator's string starts *)
let atb_adjacent a b = match yield a.ch, yield b.ch with
  | Good (Sp (st, _)), Good (Sp (_, en)) -> en = st
  | _ -> false
(* a simple present whose head checks no PST or SG3: its verb is the bare form *)
let bare_present_tp it = match atb_head it with
  | [h] -> (match h.feats with
            | (LvP, Right) :: rest -> yield h.ch = Good Nil && not (List.exists (fun c -> List.mem (c, SPos) rest) [PST; SG3; SG3R])
            | _ -> false)
  | _ -> false
(* D436: tp_qclose takes a TP only for a no or every QT mover, whose scope over both conjuncts atb_split refuses *)
let qclose_scope sem =
  let probe = T ("atb-probe", []) in
  let top = function Neg _ | D (All, _, _, _) -> true | _ -> false in
  match (match sem with Owed e | Used e -> e) with
  | Lambda (TF, f) -> top (f probe)
  | Lambda (CF (s, TF), f) -> top (f (Lambda (s, fun _ -> probe)))
  | _ -> false
let qclose_wanted b = List.exists (fun (_, mf, sem) -> mf = [(QT, SMinus)] && qclose_scope sem) b.movers
let rec qclose_inner it = match it.deriv with
  | DMove (x, _) -> qclose_inner x
  | DMerge (f, c, _) when f.lex && (match f.feats with (TP, Right) :: (QT, SPos) :: (TPq, Cat) :: _ -> true | _ -> false) -> [c]
  | _ -> []
(* D436: a closed TPq conjunct is refused wherever its TP alone would be, except beside a second TPq, which no CausP coordinator takes *)
let through_qclose p it = p it || List.exists p (qclose_inner it)
(* D436: two TPq conjuncts closing one QT mover: it came from the shared subject (`the ass seeing all these things'), not an object *)
let qclose_shared b r =
  let qts it = List.concat_map (fun c -> List.filter_map (fun (_, mf, ms) ->
      if mf = [(QT, SMinus)] then Stdlib.Option.some (match ms with Owed e | Used e -> e) else Stdlib.Option.none) c.movers) (qclose_inner it) in
  let rs = qts r in List.exists (fun e -> List.exists (fun e' -> e == e') rs) (qts b)
let atb_refused a b brest =
  List.exists is_licensee brest
  || (match atb_split b.movers a.movers with Stdlib.Option.None -> true | _ -> false)
  || (through_qclose simple_eventive_tp b
      && (match a.deriv with DMerge (_, r, _) -> through_qclose simple_eventive_tp r && not (qclose_inner b <> [] && qclose_inner r <> []) | _ -> false))
  (* D367: `didn't V and V' with a bare present right conjunct is do-support over a CausP coordination, which derives it *)
  || ((match b.feats with (NegP, Cat) :: _ -> true | _ -> false)
      && (match a.deriv with DMerge (_, r, _) -> through_qclose bare_present_tp r | _ -> false))
  || (match a.deriv with DMerge (_, r, _) -> qclose_shared b r | _ -> false)

(* D226: a quantifier's presupposition that is a function of its scope travels as a marked conjunct naming the quantifier *)
let scope_marker = "scope-presup"
let mark_scope_presup b = match b.presup, read_type b.sem with
  | Lambda (dom, _), CF (CF (s, TF), TF) when dom = CF (s, TF) -> { b with presup = T (scope_marker, [b.presup; b.sem]) }
  | _ -> b

(* D289: NPI any's licensee leaves no DP but its own, since a containing DP can take scope above the licensor *)
let npi_escapes b =
  List.exists (fun (_, mf, _) -> match mf with (NPI, _) :: _ -> true | _ -> false) b.movers
  && not (List.exists (fun h -> match h.feats with ((Nany | Nanypl), Right) :: _ -> true | _ -> false) (atb_head b))

(* a head whose next features are licensors up to (NPI,SPos) is dead without an NPI mover, since move never adds one *)
let npi_starved fs movers =
  let rec pre = function (NPI, SPos) :: _ -> true | (_, (Pos | SPos)) :: r -> pre r | _ -> false in
  pre fs && not (List.exists (fun (_, mf, _) -> List.exists (fun (c, _) -> c = NPI) mf) movers)

(* D322: relativizer_pl's clause lets only its operator (and a quantifier) out; its tense head checks the operator's SG3R, so a past verb's PST would otherwise reach the matrix tense *)
let rcpl_leaks a b =
  (match a.feats with (VP, Right) :: (WHpl, Pos) :: (RCpl, Cat) :: _ -> true | _ -> false)
  && List.exists (fun (_, mf, _) -> match mf with (c, _) :: _ -> c <> WHpl && c <> QT | [] -> false) b.movers

(* D322: rel_op_agr is dead in a clause whose verb owes a form licensee tns_pres_rel does not check, or not adjacent to its predicate, as a relative pronoun is *)
let rcpl_op_dead a b brest =
  (match brest with (SG3R, SMinus) :: (KS, Minus) :: (WHpl, Minus) :: _ -> true | _ -> false)
  && (List.exists (fun (_, mf, _) -> match mf with ((PST | SG3 | NSG3 | INF | PRF | PRFB | PRG | PFV | PSV | IMPS), _) :: _ -> true | _ -> false) a.movers
      || (match yield a.ch, yield b.ch with Good (Sp (st, _)), Good (Sp (_, en)) -> en <> st | _ -> false))

(* D323: before an -ing word `by' is ger_prep's preposition (`relaxed by seeing the fox'), never the particle *)
let by_particle_before_ing b =
  match yield b.ch with
  | Good (Sp (_, en)) -> en < Array.length !surface
      && (let w = (!surface).(en) in let n = String.length w in n > 3 && String.sub w (n - 3) 3 = "ing")
  | _ -> false

(* D302/D306/D380: the heavy-NP-shift twins' object must span 3 or more words and follow its PP, or it duplicates the canonical order *)
let light_shifted_object a b =
  match a.deriv with
  | DMerge (h, pp, _) when h.lex && (match h.feats with ((PP | OfDemR | AdvP), Right) :: ((DP | DPsl), Right) :: (KObj, Pos) :: _ -> true | _ -> false) ->
    (match yield b.ch, yield pp.ch with
     | Good (Sp (st, en)), Good (Sp (_, pe)) -> en - st < 3 || st < pe
     | _ -> true)
  | _ -> false

(* D341: a weak pronoun precedes the particle (`threw them down'), so transvp_prt's object after it is never one *)
let weak_pronouns = ["him"; "her"; "it"; "them"; "me"; "us"; "you"; "thee"; "he"; "she"; "they"; "we"; "i"; "I"]
(* D462: the right verb of and_v's pair, whose particle the shared object follows *)
let rec vt_right it = match it.deriv with
  | DMerge (h, r, _) when h.lex -> (match h.feats with (Vt, CLeft) :: _ -> [r] | _ -> [])
  | DMerge (f, _, _) | DMove (f, _) -> vt_right f
  | DLex -> []
let weak_pronoun_item b = match yield b.ch with
  | Good (Sp (st, en)) -> en = st + 1 && en <= Array.length !surface && List.mem (!surface).(st) weak_pronouns
  | _ -> false
let pronoun_after_particle a b =
  match a.deriv with
  | DMerge (h, _, _) when h.lex && (match h.feats with ((PartP | IdmGetIn | IdmPoint | IdmTry | OboP), Right) :: ((DP | DPsl), Right) :: (KObj, Pos) :: _ -> true | _ -> false) ->
    weak_pronoun_item b
  | DLex -> false
  | _ -> (match a.feats with _ :: ((KObj | KObj2), Pos) :: (VB, Cat) :: _ -> true | _ -> false)
         && weak_pronoun_item b
         && List.exists (fun r -> match yield r.ch with Good (Sp (i, j)) -> j - i > 1 | _ -> false) (vt_right a)

(* D310: pass_by's clause LF is the active's, so ing_front would read the by-agent as the subject; the By-PP derivation reads the patient *)
let clause_spine = [ST; VP; TP; TPp; PassP; LvP; LvPc; LvPe]
let rec by_agent_on_spine it = match it.deriv with
  | DLex -> (match it.feats with (ByP, Right) :: (PassV, Right) :: ([(LvP, Cat)] | [(PSV, SPos); (LvPe, Cat)]) -> true | _ -> false)
  | DMove (x, _) -> by_agent_on_spine x
  | DMerge (f, x, _) -> by_agent_on_spine f
      || (match x.feats with (c, Cat) :: _ -> List.mem c clause_spine && by_agent_on_spine x | _ -> false)
(* ing_front, not ing_front_co: its clause is open in the event (type <ev,<s,t>>), ing_front_co's is closed *)
let ing_front_over_by_agent a b = a.lex
  && (match a.feats, a.sem with (ST, Right) :: ((IngN | IngW | IngNpl), Right) :: _, Lambda (CF (_, CF (S, TF)), _) -> true | _ -> false)
  && by_agent_on_spine b

(* D319: a to-infinitive right after the raised verb's `not' keeps D116's narrow `not to V' only, as D161 has it *)
let to_inf_cats = [ToC; ToCn; ToCO; ToCG; ToCOn; ToCIO; ToP; ToF]
let rec to_inf_at pos it =
  (match it.feats, yield it.ch with
   | (c, Cat) :: _, Good (Sp (st, _)) when st = pos && List.mem c to_inf_cats -> true
   | _ -> false)
  || (match it.deriv with DMerge (f, x, _) -> to_inf_at pos f || to_inf_at pos x | DMove (x, _) -> to_inf_at pos x | DLex -> false)
(* D453: nor is `began not V-ing' a negated beginning *)
let rec gerund_compl_at pos it = match it.deriv with
  | DLex -> false
  | DMove (x, _) -> gerund_compl_at pos x
  | DMerge (f, x, _) -> (f.lex && (match f.feats, yield x.ch with (IngN, Right) :: ((VB | VBg), Cat) :: _, Good (Sp (st, _)) -> st = pos | _ -> false))
      || gerund_compl_at pos f || gerund_compl_at pos x
let not_before_to_inf a b = a.lex
  && (match a.feats, a.ch.hd with (c, CRight) :: _, Sp (_, en) when c = TAuxV || c = JAuxV -> to_inf_at en b || gerund_compl_at en b | _ -> false)
(* `not' lands between the raised verb and its remnant, so tns_auxv over a remnant not one word after the verb is dead *)
let auxv_no_gap a b = a.lex && (List.mem (TAuxV, Cat) a.feats || List.mem (JAuxV, Cat) a.feats)
  && (match b.ch.hd, b.ch.cmp with Sp (_, he), Sp (cs, _) -> cs <> he + 1 | _ -> false)
(* tns_auxv raises a verb, never the head of an LvP adjunct or auxiliary (yet, ever, been), which selects LvP itself *)
let rec head_lex it = match it.deriv with DLex -> it | DMerge (f, _, _) -> head_lex f | DMove (x, _) -> head_lex x
(* D511: with a recipient, the theme is what is drunk, never the drinker, when the infinitive's missing object is an understood one *)
let gap_theme_agent a b = (match a.feats with (ToCO, Right) :: _ -> true | _ -> false)
  && (let rec after_to it = match it.deriv with
        | DLex -> false
        | DMove (x, _) -> after_to x
        | DMerge (f, x, _) -> (match x.feats, (head_lex x).feats with (MidO, Cat) :: _, (DP, Right) :: _ -> true | _ -> false) || after_to f in
      match (head_lex a).feats with (DP, Right) :: (KObj, Pos) :: (DP, Right) :: (KObj2, Pos) :: _ -> true | (MidO, Right) :: _ -> after_to a | _ -> false)
  && (match yield b.ch with
      | Good (Sp (st, _)) -> gap_site (st + 1) && List.mem !surface.(st + 1) ["drink"; "eat"; "enjoy"]
      | _ -> false)
let double_object_before b = match yield b.ch with
  | Good (Sp (st, _)) -> let f = ref false in Array.iteri (fun i d -> if d && i < st then f := true) !double_object; !f
      (* `do', elsewhere the auxiliary, takes two objects only right before the first (`did a man a favour') *)
      || (st > 0 && List.mem (String.lowercase_ascii (!surface).(st - 1)) ["do"; "does"; "did"; "done"; "doing"])
  | _ -> true
(* D350/D351: an appositive or `you who' DP is refused where an object licensor checks it, or `gave his son a horse' and `asked you who relaxed' read as one object *)
(* D510: the thing said is never `you fellows', who are addressed in the quote *)
let after_say a b = match (head_lex a).ch.hd, yield b.ch with
  | Sp (i, _), Good (Sp (st, _)) -> i < st && List.mem !surface.(i) ["say"; "says"; "said"; "saying"] | _ -> false
let appos_object a b =
  List.exists (fun f -> f = (KObj, Pos) || f = (KObj2, Pos)) a.feats
  && (let h = head_lex b in match h.feats, h.ch.hd with
      (* D485: an indefinite's appositive (D414) is refused only after a verb that takes two objects *)
      | [((N | Npl), Right); (DP, RightO); (K, Pos); (DP, Cat); (K, Minus)], _ ->
        double_object_before b
        (* as the left conjunct it would read the list `a lion a fox and a hare' as two things *)
        || (not a.lex && List.mem (DP, Cat) a.feats)
        || not (match (try naiveapply h.sem (Lambda (E, fun x -> T ("appos_chk", [x]))) with _ -> Uncomposed) with
                | Lambda (CF (CF (E, TF), TF), _) -> true | _ -> false)
      | (NplRec, Right) :: _, _ -> double_object_before b || (not a.lex && List.mem (DP, Cat) a.feats)
      | [((RC | RCpl), Right); (DP, Cat); (K, Minus)], Sp (i, _) -> i < Array.length !surface && !surface.(i) = "you"
      (* D488: `gave you apples' is a recipient and a theme, never `you apples' *)
      | [(Npl, Right); (DP, Cat); (K, Minus)], Sp (i, _) -> i < Array.length !surface && List.mem !surface.(i) ["you"; "us"]
        && not (List.mem (OfPart, Cat) a.feats) && (double_object_before b || after_say a b)
      | _ -> false)
(* D510: a clause with a final `dear N' is a root clause, so it starts the sentence *)
let dear_voc_embedded a b = match a.feats, (head_lex a).ch.hd, yield b.ch with
  | [((ST | QC), Right); ((ST | QC), Cat)], Sp (i, _), Good (Sp (st, _)) -> !surface.(i) = "dear" && st <> 0
  | _ -> false
(* D378: `you who RC' refuses a relative whose first word after `who' is a third-singular present verb or auxiliary *)
let sg3_present_words = ["is"; "has"; "does"; "isn't"; "hasn't"; "doesn't"]
let rec leaf_at pos it = match it.deriv with
  | DLex -> (match it.ch.hd with Sp (i, _) when i = pos -> [it] | _ -> [])
  | DMerge (f, x, _) -> leaf_at pos f @ leaf_at pos x
  | DMove (x, _) -> leaf_at pos x
(* D488: `all' heads a relative over things, so never one that begins with `who' *)
let all_who a b = a.lex && (match a.feats, a.ch.hd, yield b.ch with
  | (RC, Right) :: (DP, Cat) :: _, Sp (i, j), Good (Sp (st, _)) -> st = j && !surface.(i) = "all" && List.mem !surface.(st) ["who"; "whom"]
  | _ -> false)
let you_rel_sg3 a b = a.lex
  && (match a.feats, a.ch.hd with
      | [(RC, Right); (DP, Cat); (K, Minus)], Sp (i, _) -> i < Array.length !surface && !surface.(i) = "you"
      | _ -> false)
  && (match yield b.ch with
      | Good (Sp (st, en)) -> st + 1 < en && st + 1 < Array.length !surface
          && (List.mem !surface.(st + 1) sg3_present_words
              || List.exists (fun l -> List.mem (SG3, SMinus) l.feats) (leaf_at (st + 1) b))
      | _ -> false)
(* D350/D352: the DP that K lands in this head's specifier must end where the head's string starts and compose in place, or it is a dead mover *)
let spec_dp_apart a b = (match a.feats with (DP, RightO) :: (K, Pos) :: _ -> true | _ -> false)
  && ((match yield a.ch, yield b.ch with Good (Sp (st, _)), Good (Sp (_, en)) -> en <> st | _ -> true)
      || not (gate_by_type a.sem b.sem))
(* D504: the definite appositive takes only a definite description as its anchor, and is never itself a conjunct (`the lion the fox and the ass') *)
let appos_def it = let h = head_lex it in
  (match h.feats, h.ch.hd with
   | [((N | Npl), Right); (DP, RightO); (K, Pos); (DP, Cat); (K, Minus)], Sp (i, _) -> i < Array.length !surface && !surface.(i) = "the"
   | _ -> false)
let appos_def_dead a b =
  (match a.feats with (DP, RightO) :: (K, Pos) :: _ -> appos_def a && ((match b.sem with Iota _ | PIota _ -> false | _ -> true)
       || (match yield b.ch with
           | Good (Sp (st, _)) -> st < Array.length !appos_competes && !appos_competes.(st)
           | _ -> false)
       || (match yield a.ch with
           | Good (Sp (_, en)) -> en < Array.length !appos_contact && !appos_contact.(en)
           | _ -> false)) | _ -> false)
  || (List.mem (DP, Cat) a.feats && appos_def b)
(* D454: `becoming' takes an equative's referent, never a quantifier, which its participle's type would let compose in place *)
let quantified_equative a b = (match a.feats with (DP, RightO) :: (KObj2, Pos) :: (IngN, Cat) :: _ -> true | _ -> false)
  && (match read_type b.sem with CF (CF _, _) -> true | _ -> false)
(* D452: the singular reflexives in a verb phrase's free participles, not those inside a noun phrase or an embedded clause *)
let refl_words = [("himself", ["xhe"; "xhim"]); ("herself", ["xshe"; "xher"]); ("itself", ["xit"]);
  ("myself", ["xspeaker"]); ("yourself", ["xaddressee"]); ("thyself", ["xaddressee"])]
let rec free_refl it = match it.deriv with
  | DLex -> (match it.feats, it.ch.hd with (RflC, Cat) :: _, Sp (i, _) -> [!surface.(i)] | _ -> [])
  | DMove (x, _) -> free_refl x
  | DMerge (f, x, _) -> free_refl f @ (match f.feats, x.feats with
      | (IngN, CRight) :: _, _ -> []
      | _, ((IngN | IngW | PrfN | VB | VBg | CausP | CausPg | CausPco | CausPq | CausPa | P | PP | RflC), Cat) :: _ -> free_refl x
      | _ -> [])
(* D452: a plural or a pronoun of another gender or person is no antecedent; nouns carry no gender *)
let refl_misagrees a b = (match a.feats with (DP, _) :: rest -> List.exists (fun c -> List.mem (c, Cat) rest) [LvP; SLvP; SLvPv] | _ -> false)
  && Array.exists (fun w -> List.mem_assoc w refl_words) !surface
  && (let plural = (match read_type a.sem with CF (PE, _) -> true | _ -> false) in
      let pronouns = List.concat_map snd refl_words in
      List.exists (fun w -> let mine = List.assoc w refl_words in
        if b.sem = PV "xxaddressees" then mine <> ["xaddressee"] else
        plural || (match b.sem with V x when List.mem x pronouns -> not (List.mem x mine) | _ -> List.mem (List.hd mine) ["xspeaker"; "xaddressee"])) (free_refl a))
let auxv_non_verb a b = a.lex && (List.mem (TAuxV, Cat) a.feats || List.mem (JAuxV, Cat) a.feats) && List.mem (LvP, Right) (head_lex b).feats
(* D320: an adjunct twin raises a verb that `not' follows, its remnant after `not'; a stacked (NTB) twin takes only a phrase an NTA twin built *)
let owes_licensee c it = List.mem (c, SMinus) it.feats || List.exists (fun (_, mf, _) -> match mf with (c', sl) :: _ -> c' = c && is_licensee (c', sl) | [] -> false) it.movers
let have_q_head b = match b.ch.hd with Sp (i, j) -> j = i + 1 && have_q_word i | Nil -> false
let have_q_other a b = a.lex && List.mem (TAuxQ, Cat) a.feats && is_have_q_entry a.feats
  && (not (have_q_head b && List.mem (HVQ, SPos) a.feats = owes_licensee HVQ b)
      (* the subject is the pronoun after `have', never the fronted wh *)
      || List.exists (fun (_, mf, _) -> match mf with (K, Minus) :: (WHQO, Minus) :: _ -> true | _ -> false) b.movers)
let have_twin_dead a b = not a.lex && List.mem (HVQ, SMinus) a.feats && not (have_q_head b)
let raise_twin_dead a b = not a.lex && (List.mem (NTA, SMinus) a.feats || List.mem (NTB, SMinus) a.feats)
  && ((match b.ch.hd with
      | Sp (_, he) -> he >= Array.length !surface || !surface.(he) <> "not"
                      || (match cat2 (match cat2 b.ch.spc b.ch.cmp with Good r -> r | Bad -> Nil) a.ch.cmp with
                          | Good (Sp (cs, _)) -> cs <> he + 1 | _ -> false)
      | Nil -> true)
      || (List.mem (NTB, SMinus) a.feats && not (owes_licensee NTA b)))
(* `not' checks exactly the twins' licensees its selectee owes; any other variant's item is dead *)
let nt_mismatch a b = List.exists (fun c -> List.mem (c, SPos) a.feats <> owes_licensee c b) [NTA; NTB]
(* D347: PST anywhere on a mover, since an ATT conjunct carries it behind ATT on one chain *)
let owes_anywhere c it = List.mem (c, SMinus) it.feats || List.exists (fun (_, mf, _) -> List.mem (c, SMinus) mf) it.movers
let rec checks_next c = function (c', (Pos | SPos)) :: tl -> c' = c || checks_next c tl | _ -> false
(* D347, D366: a CausP coordinator that checks no PST (SG3) on this conjunct takes none owing it, so a bare conjunct never shares a past or a 3sg *)
let bare_past_conjunct x arest b =
  (x = CausP || x = CausPco || x = CausPq || x = CausPa) && List.mem (CausPco, Cat) arest
  && List.exists (fun c -> not (checks_next c arest) && owes_anywhere c b) [PST; SG3]


(* a semantic failure is carried, not dropped, so recognition is no stricter than the base parser; `logical_forms' filters it *)
(* a mentioned selectee: only its words count, so its licensees, covert movers and presupposition go; an overt mover still owed leaves its string incomplete *)
let mention b = match b.feats, yield b.ch with
  | (y, Cat) :: brest, Good (Sp (i, j))
    when List.for_all is_licensee brest && List.for_all (fun (c, _, _) -> yield c = Good Nil) b.movers
         && j <= Array.length !surface ->
      let w = String.concat " " (Array.to_list (Array.sub !surface i (j - i))) in
      Stdlib.Option.some (w, { b with feats = [(y, Cat)]; movers = []; sem = Name w; presup = Top; herit = Trivial; no_accom = false })
  | _ -> Stdlib.Option.none

(* D421: a pied-piped PP's gap is in the clause, never inside a noun phrase *)
let wh_pp_in_noun a brest =
  (match brest with ((WHpp | WHQO), _) :: _ -> true | _ -> false)
  && (match a.feats with _ :: ((N | Npl | Nmass), Right) :: _ -> true | _ -> false)

(* D422: the contact relativizer takes only a clause that begins right after a noun *)
let contact_not_after_noun a b =
  (match a.feats with (VP, Right) :: (WHc, Pos) :: _ -> true | _ -> false)
  && !contact_of == !surface_of
  && (match yield b.ch with
      | Good (Sp (st, en)) -> not (st > 0 && st - 1 < Array.length !contact_after && (!contact_after).(st - 1) && en - st <= contact_max)
      | _ -> true)

(* D462: and_v checks each verb's own form licensee, so a pair never mixes two forms; a particle of the left verb would surface after the right one, so the left is one word *)
let vt_form_mismatch arest brest = match brest, arest with
  | (c, SMinus) :: _, (c', SPos) :: _ -> c <> c'
  | (_, SMinus) :: _, _ -> true
  | _ -> false

let rec merge_core a b =
  match a.feats, b.feats with
  | (x, RightQ) :: arest, (y, Cat) :: _ when x = y ->
      (match mention b with
       | Stdlib.Option.None -> []
       | Stdlib.Option.Some (w, b') ->
           List.map (fun it -> { it with deriv = DMerge (a, b, BMention w) })
             (merge_core { a with feats = (x, Right) :: arest } b'))
  | (x, sel) :: arest, (y, Cat) :: brest
    when x = y && (sel = Right || sel = Left || sel = CRight || sel = CLeft || sel = CLeftO || sel = RightB || sel = RightO || sel = RightATB)
         (* a barrier: a complement still owing a mover cannot be selected, so no licensee escapes a finite complement clause *)
         && not (sel = RightB && b.movers <> [])
         (* a shifted object's head must raise: only head movement may take an item that carries one *)
         && not (b.shifted && not (sel = CRight || sel = CLeft || sel = CLeftO))
         (* an overt-only selector: a null DP such as the relative operator cannot be a conjunct *)
         && not (sel = RightO && yield b.ch = Good Nil)
         && not (sel = RightATB && (not (atb_adjacent a b) || atb_refused a b brest))
         && not (y = DP && npi_escapes b)
         && not (y = VP && rcpl_leaks a b)
         && not (y = DP && rcpl_op_dead a b brest)
         && not (y = PartPby && by_particle_before_ing b)
         && not ((y = DP || y = DPsl) && (light_shifted_object a b || pronoun_after_particle a b))
         && not (y = DP && (appos_object a b || spec_dp_apart a b || appos_def_dead a b || refl_misagrees a b || gap_theme_gen a b || quantified_equative a b))
         && not (y = RC && (you_rel_sg3 a b || all_who a b))
         && not (y = VP && contact_not_after_noun a b)
         && not ((y = ST || y = QC) && dear_voc_embedded a b)
         && not (y = ToCO && gap_theme_agent a b)
         (* D511: a goal of the other number never waits for the theme's place *)
         && not (y = MidG && not (gate_by_type a.sem b.sem))
         && not ((y = ST || y = JusP || y = VP || y = QTS || y = QC) && root_pair_misplaced a b)
         && not (y = PP && wh_pp_in_noun a brest)
         && not (y = ST && ing_front_over_by_agent a b)
         && not ((y = TAuxV || y = JAuxV) && (not_before_to_inf a b || nt_mismatch a b))
         && not (sel = CLeftO && (auxv_no_gap a b || auxv_non_verb a b || raise_twin_dead a b || have_q_other a b || have_twin_dead a b))
         (* D300: a quantifier owed from a CausP conjunct would scope over the whole coordination; causp_qclose takes it inside; D511: nor may one conjunct alone miss its object *)
         && not (x = CausP && List.mem (CausPco, Cat) arest
                 && List.exists (fun (_, mf, _) -> List.exists (fun (c, _) -> c = QT || c = WHg) mf) b.movers)
         && not (x = TP && List.mem (TPq, Cat) arest && not (qclose_wanted b))
         && not (bare_past_conjunct x arest b)
         && not (x = Vt && (vt_form_mismatch arest brest || (sel = CRight && not b.lex)))
         && not (gen_past_dead a b arest) ->
      let projected = if sel = Left then brest else arest in
      (* ATB drops the left conjunct's movers: each is identical to one the right conjunct passed up *)
      let movers' = if sel = RightATB then a.movers @ atb_left_extras b a else a.movers @ b.movers in
      (* lazy: most calls fail on the SMC or string adjacency, neither of which reads the meaning; sound only while `compose_sem' is pure *)
      let composed = lazy (compose_sem a.sem b.sem) in
      (* Shortest Move Constraint: at most one live mover per licensee type, checked on the resulting list since movers also arrive by concatenation; without it the chart does not terminate *)
      let licensee_types ms =
        List.filter_map (fun (_, mf, _) ->
          match mf with (c, sl) :: _ when is_licensee (c, sl) -> Stdlib.Option.some c | _ -> None) ms in
      let smc_ok_slow ms =
        let ts = licensee_types ms in
        List.length ts = List.length (List.sort_uniq compare ts) in
      (* allocation-free equivalent: O(k^2) in the mover count, which is 0-3 in this grammar *)
      let smc_ok_fast ms =
        let rec dup c = function
          | [] -> false
          | (_, mf2, _) :: r2 ->
              (match mf2 with
               | (c2, sl2) :: _ when is_licensee (c2, sl2) -> c2 = c || dup c r2
               | _ -> dup c r2) in
        let rec outer = function
          | [] -> true
          | (_, mf, _) :: rest ->
              (match mf with
               | (c, sl) :: _ when is_licensee (c, sl) ->
                   if dup c rest then !smc_audit_break else outer rest
               | _ -> outer rest) in
        outer ms in
      let smc_ok ms =
        if !smc_audit then begin
          let a = smc_ok_slow ms and b = smc_ok_fast ms in
          if a <> b then incr n_smc_disagree;
          if !smc_fast then b else a
        end
        else if !smc_fast then smc_ok_fast ms else smc_ok_slow ms in
      (* covert movement: when every remaining licensee is covert, the string composes in place and only the features ride, on an all-Nil chain *)
      let covert_only =
        List.exists is_licensee brest
        && not (List.exists (fun (_, sl) -> sl = Minus) brest) in
      let nil_chain = { spc = Nil; hd = Nil; cmp = Nil } in
      let covert_mover = if covert_only then [(nil_chain, brest, Used b.sem)] else [] in
      (* a covert quantifier keeps its string in place but still scopes at the clause top, as the there-pivot does; additive, the in-situ item is still built *)
      let covert_qt =
        if not (covert_only && List.exists (fun f -> f = (QT, SMinus)) brest
                && not (gate_by_type a.sem b.sem)) then [] else
        match (match read_type b.sem, read_type a.sem with
               | CF (CF (E, TF), TF), CF (E, _) -> [E]
               | CF (CF (PE, TF), TF), CF (PE, _) -> [PE]
               | _ -> []) with
        | [] -> []
        | sort :: _ ->
          let t = (if sort = PE then "xxcqtr" else "cqtr") ^ string_of_int (List.length movers') in
          let tv = if sort = PE then PV t else V t in
          (match compose_sem a.sem tv with
           | Uncomposed | NoSemantics -> []
           | tr ->
             let binder = Lambda (TF, function c ->
               naiveapply b.sem (Lambda (sort, function x -> subst_var tv x c))) in
             [(t, tr, (nil_chain, brest, Owed binder), sort)]) in
      let pending =
        if covert_only then movers' @ covert_mover
        else if List.exists is_licensee brest then movers' @ [(b.ch, brest, Used b.sem)]
        else movers' in
      if not (smc_ok pending) then (if !phase then incr n_smc_reject; [])
      else if sel <> Left && npi_starved arest pending then []
      (* D322: relativizer_pl and tns_pres_rel are dead without the mover they check, which only rel_op_agr supplies; D408: split_tag_top likewise; D447: neg_of_no *)
      else if (match arest with ((WHpl | SG3R | QTG | WHpp | WHc | WHg) as c, Pos) :: _ | ((WHpl | SG3R | QTG | NoOf) as c, SPos) :: _ ->
                 not (List.exists (fun (_, mf, _) -> match mf with (c', _) :: _ -> c' = c | _ -> false) pending)
               | _ -> false) then []
      else if List.exists is_licensee brest && not covert_only then
        (* merge3: an argument that composes here is consumed and its movement only checks case; one that does not is owed to its landing site *)
        let qt_mover = List.exists (fun f -> f = (QT, SMinus)) brest in
        let refused = not (gate_by_type a.sem b.sem) in
        (* the trace route, additive: only where (a) composition refused, (b) the argument is a GQ over sort s and (c) the functor takes an s (PE for the there-pivot) *)
        let qt_sorts = (match read_type b.sem, read_type a.sem with
          | CF (CF (E, TF), TF), CF (E, _) -> [E]
          | CF (CF (PE, TF), TF), CF (PE, _) -> [PE]
          | _ -> []) in
        let qt_items =
          (* (d) an overt-only selector composes its selectee in place: a QT trace would let `every king' be an equative's referent *)
          if not (qt_mover && refused) || sel = RightO || sel = RightATB then [] else
          match qt_sorts with
          | [] -> []
          | sort :: _ ->
          (* the name decides the trace's type -- `read_type' reads the first character *)
          let t = (if sort = PE then "xxqtr" else "qtr") ^ string_of_int (List.length movers') in
          let tv = if sort = PE then PV t else V t in
          match compose_sem a.sem tv with
          | Uncomposed | NoSemantics -> []       (* the trace does not fit here; add nothing *)
          | tr ->
            (* lam c. Q(lam x. c[t := x]), type <t,t>: it discharges only where the clause is closed, so the mover survives to the clause top *)
            let binder =
              Lambda (TF, function c ->
                naiveapply b.sem (Lambda (sort, function x -> subst_var tv x c))) in
            (* D226: a scope-taking presupposition binds the same trace, and is marked with this binder *)
            let b = match b.presup with
              | Lambda (dom, _) when dom = CF (sort, TF) ->
                  let pbinder = Lambda (TF, function c -> naiveapply b.presup (Lambda (sort, function x -> subst_var tv x c))) in
                  { b with presup = T (scope_marker, [pbinder; binder]) }
              | _ -> b in
            let (pi, hh, na) = accum_q a b sort in
            [{ ch = a.ch; feats = projected; movers = movers' @ [(b.ch, brest, Owed binder)];
               sem = tr; presup = pi; herit = hh; no_accom = na; lex = false; shifted = a.shifted; deriv = DMerge (a, b, BTrace t) }] in
        (if !gate_census then begin
           let succeeded = (match Lazy.force composed with
                            | Uncomposed | NoSemantics -> false | _ -> true) in
           let predicted = gate_by_type a.sem b.sem in
           let k = (tystr_of b.sem, tystr_of a.sem, succeeded) in
           Hashtbl.replace gate_tbl k (1 + (try Hashtbl.find gate_tbl k with Not_found -> 0));
           incr gate_n;
           if predicted <> succeeded then begin
             incr gate_disagree;
             let d = (tystr_of b.sem, tystr_of a.sem, succeeded) in
             Hashtbl.replace gate_bad d (1 + (try Hashtbl.find gate_bad d with Not_found -> 0))
           end
         end);
        qt_items @
        (* a vacuous selectee such as an expletive is `Used', not `Owed', or `lost_meaning' drops it at its landing site *)
        if (match b.sem with Tess.Vcs () | Tess.NoSemantics -> true | _ -> false) then
          let (pi, hh, na) = accum a b in
          [{ ch = a.ch; feats = projected; movers = movers' @ [(b.ch, brest, Used b.sem)];
             sem = a.sem; presup = pi; herit = hh; no_accom = na; lex = false; shifted = a.shifted; deriv = DMerge (a, b, BKeepA) }]
        else if not (gate_by_type a.sem b.sem) then
          let b = mark_scope_presup b in
          (* an owed quantifier binds the outermost slot left at its landing site, so pi projects here only if this slot is the functor's last individual *)
          let last_individual () = (match read_type a.sem with CF (_, CF ((E | PE), _)) -> false | _ -> true) in
          let (pi, hh, na) = (match qt_sorts with sort :: _ when last_individual () -> accum_q a b sort | _ -> accum a b) in
          [{ ch = a.ch; feats = projected; movers = movers' @ [(b.ch, brest, Owed b.sem)];
             sem = a.sem; presup = pi; herit = hh; no_accom = na; lex = false; shifted = a.shifted; deriv = DMerge (a, b, BKeepA) }]
        else
          let (pi, hh, na) = accum a b in
          [{ ch = a.ch; feats = projected; movers = movers' @ [(b.ch, brest, Used b.sem)];
             sem = Lazy.force composed; presup = pi; herit = hh; no_accom = na; lex = false; shifted = a.shifted; deriv = DMerge (a, b, BComposed) }]
      (* `CLeftO' refuses an empty head string: inverting nothing leaves declarative order under a question parse *)
      else if sel = CLeftO && b.ch.hd = Nil then (if !phase then incr n_str_reject; [])
      else if sel = CRight || sel = CLeft || sel = CLeftO then
        (* head movement relocates only the head string; the meaning composes as in an ordinary merge *)
        (* a non-lexical functor keeps its complement after the remnant *)
        (match (if sel = CRight then cat2 b.ch.hd a.ch.hd else cat2 a.ch.hd b.ch.hd),
               (match cat2 b.ch.spc b.ch.cmp with Good r -> cat2 r a.ch.cmp | Bad -> Bad) with
         | Good h, Good rem ->
             let (pi, hh, na) = accum a b in
             [{ ch = { spc = a.ch.spc; hd = h; cmp = rem };
                feats = projected; movers = movers' @ covert_mover; sem = Lazy.force composed;
                presup = pi; herit = hh; no_accom = na; lex = false; shifted = a.shifted; deriv = DMerge (a, b, BComposed) }]
         | _ -> (if !phase then incr n_str_reject; []))
      else if a.lex then
        (match yield b.ch with
         | Bad -> (if !phase then incr n_str_reject; [])
         (* head movement always leaves a head left of its complement, so a complement starting before the head ends is dead *)
         | Good (Sp (bs, _)) when (match a.ch.hd with Sp (_, he) -> he > bs | Nil -> false) ->
             (if !phase then incr n_str_reject; [])
         | Good by -> (match cat2 a.ch.cmp by with
                       | Good c -> let (pi, hh, na) = accum a b in
                                    List.map (fun (t, tr, mv, sort) ->
                                      let (pi, hh, na) = accum_q a b sort in
                                      { ch = { a.ch with cmp = c }; feats = projected;
                                        movers = movers' @ [mv]; sem = tr;
                                        presup = pi; herit = hh; no_accom = na; lex = false; shifted = a.shifted; deriv = DMerge (a, b, BTrace t) }) covert_qt
                                    @ [{ ch = { a.ch with cmp = c }; feats = projected;
                                      movers = movers' @ covert_mover; sem = Lazy.force composed;
                                      presup = pi; herit = hh; no_accom = na; lex = false; shifted = a.shifted; deriv = DMerge (a, b, BComposed) }]
                       | Bad -> (if !phase then incr n_str_reject; [])))
      else
        (match yield b.ch with
         | Bad -> (if !phase then incr n_str_reject; [])
         (* a specifier stays left of the complement and never shares a token with the head, wherever the head moves *)
         | Good (Sp (bs, be)) when (match a.ch.hd with Sp (hs, he) -> bs < he && hs < be | Nil -> false)
                                || (match a.ch.cmp with Sp (cs, _) -> be > cs | Nil -> false) ->
             (if !phase then incr n_str_reject; [])
         | Good by -> (match cat2 by a.ch.spc with
                       | Good s -> let (pi, hh, na) = accum a b in
                                    List.map (fun (t, tr, mv, sort) ->
                                      let (pi, hh, na) = accum_q a b sort in
                                      { ch = { a.ch with spc = s }; feats = projected;
                                        movers = movers' @ [mv]; sem = tr;
                                        presup = pi; herit = hh; no_accom = na; lex = false; shifted = a.shifted; deriv = DMerge (a, b, BTrace t) }) covert_qt
                                    @ [{ ch = { a.ch with spc = s }; feats = projected;
                                      movers = movers' @ covert_mover; sem = Lazy.force composed;
                                      presup = pi; herit = hh; no_accom = na; lex = false; shifted = a.shifted; deriv = DMerge (a, b, BComposed) }]
                       | Bad -> (if !phase then incr n_str_reject; [])))
  | _ -> []

(* D362: gapping. The gapped conjunct is the left conjunct's derivation re-composed with the remnants in place of its subject and correlate *)
let gap_marker = "GapCopy"
exception Gap_refused
let rec deriv_mem t it = it == t || (match it.deriv with
  | DLex -> false | DMove (x, _) -> deriv_mem t x | DMerge (f, x, _) -> deriv_mem t f || deriv_mem t x)
let rec deriv_merges it = match it.deriv with
  | DLex -> [] | DMove (x, _) -> deriv_merges x | DMerge (f, x, _) -> (f, x) :: deriv_merges f @ deriv_merges x
(* a scope landing or an owed argument above a replaced node would be copied stale, so it refuses *)
let rec gap_replay subst it =
  match List.assq_opt it subst with
  | Stdlib.Option.Some r -> r.sem
  | Stdlib.Option.None ->
    if not (List.exists (fun (o, _) -> deriv_mem o it) subst) then it.sem else
    let touched x = List.exists (fun (o, _) -> deriv_mem o x) subst in
    match it.deriv with
    | DLex -> it.sem
    | DMerge (f, x, BComposed) -> compose_sem (gap_replay subst f) (gap_replay subst x)
    | DMerge (f, x, BKeepA) -> if touched x then raise Gap_refused else gap_replay subst f
    | DMerge (f, x, BTrace t) ->
        if touched x then raise Gap_refused
        else compose_sem (gap_replay subst f) (if String.length t > 1 && String.sub t 0 2 = "xx" then PV t else V t)
    | DMerge (_, _, BMention _) -> raise Gap_refused
    | DMove (x, landed) -> if landed == x.sem then gap_replay subst x else raise Gap_refused
let span_of it = match yield it.ch with Good (Sp (i, j)) -> Stdlib.Option.some (i, j) | _ -> Stdlib.Option.none
let starts_at p it = match span_of it with Stdlib.Option.Some (i, _) -> i = p | _ -> false
let ends_at p it = match span_of it with Stdlib.Option.Some (_, j) -> j = p | _ -> false
let width it = match span_of it with Stdlib.Option.Some (i, j) -> j - i | _ -> 0
let widest = function
  | [] -> Stdlib.Option.none
  | x :: xs -> let w = List.fold_left (fun m y -> max m (width y)) (width x) xs in
      (match List.filter (fun y -> width y = w) (x :: xs) with [y] -> Stdlib.Option.some y | _ -> Stdlib.Option.none)
let is_subject_dp = function (DP, Cat) :: ((K | KNom), Minus) :: _ -> true | _ -> false
let gap_resolve a b it =
  match it.sem with
  | T (k, [_; _]) when k = gap_marker ->
    let rec remnant d = match d with DMove (x, _) -> remnant x.deriv | DMerge (_, r, _) -> Stdlib.Option.some r | DLex -> Stdlib.Option.none in
    (match remnant a.deriv, span_of b with
     | Stdlib.Option.Some r, Stdlib.Option.Some (st, en) ->
       let rms = deriv_merges r in
       let rsubj = List.filter_map (fun (f, x) -> match f.feats with
           | (DP, Right) :: ((K | KNom), Pos) :: (GapR, Cat) :: _ -> Stdlib.Option.some x | _ -> Stdlib.Option.none) rms in
       let rcomp = List.filter_map (fun (f, x) -> if not f.lex then Stdlib.Option.none else match f.feats with
           | (PP, Right) :: _ :: _ :: (GapR, Cat) :: _ -> Stdlib.Option.some (x, `PP)
           | (DP, Right) :: (KObj, Pos) :: _ when List.mem (GapR, Cat) f.feats -> Stdlib.Option.some (x, `Obj)
           | _ -> Stdlib.Option.none) rms in
       let lms = deriv_merges b in
       let lsubj = List.filter_map (fun (f, x) -> match f.feats with
           | (DP, Right) :: (KObj, Pos) :: _ -> Stdlib.Option.none
           | (DP, Right) :: _ when is_subject_dp x.feats && starts_at st x -> Stdlib.Option.some x
           | _ -> Stdlib.Option.none) lms in
       (match rsubj, rcomp, widest lsubj with
        | [rs], [(rc, kind)], Stdlib.Option.Some ls ->
          let corr = List.filter_map (fun (f, x) -> match kind, f.feats, x.feats with
              | `PP, _, [(PP, Cat)] when ends_at en x -> Stdlib.Option.some x
              | `Obj, (DP, Right) :: (KObj, Pos) :: _, fs when is_subject_dp fs && ends_at en x -> Stdlib.Option.some x
              | _ -> Stdlib.Option.none) lms in
          (match widest corr with
           | Stdlib.Option.Some lc when not (deriv_mem ls lc || deriv_mem lc ls) ->
             (match (try gap_replay [(ls, rs); (lc, rc)] b with Gap_refused -> Uncomposed) with
              | Uncomposed | NoSemantics -> Stdlib.Option.none
              | copy -> Stdlib.Option.some { it with sem = Conj (existential_closure_top b.sem, existential_closure_top copy) })
           | _ -> Stdlib.Option.none)
        | _ -> Stdlib.Option.none)
     | _ -> Stdlib.Option.none)
  | _ -> Stdlib.Option.some it
let merge a b =
  match a.feats with
  | (ST, Right) :: (ST, Cat) :: _ -> List.filter_map (gap_resolve a b) (merge_core a b)
  | _ -> merge_core a b

(* the routes an owed quantifier takes to its scope, in the order the landing site tries them; [] if none composes *)
let scope_route e c =
  let routes = [ compose_sem; quantify_in_under_event; quantify_in_under_property; quantify_in_under_two;
                 (fun q c -> compose_sem q (close_events_under_binder c)) ] in
  let rec go = function
    | [] -> []
    | r :: rest -> (match r e c with Uncomposed | NoSemantics -> go rest | v -> [(v, r)]) in
  go routes
let scope_routes = ref true

(* where that quantifier lands, its marked presupposition takes the scope by the same route *)
let landed_presup route pi c =
  (* a bare applied predicate reads as untyped, so the route sees the presupposition in a typed shell, removed after *)
  let shell q = match q with Lambda (dom, _) -> Lambda (dom, fun p -> Conj (naiveapply q p, Top)) | _ -> q in
  let unshell = map_bottom_up (function Conj (x, Top) -> x | x -> x) in
  match route with
  | [(e, r)] -> map_bottom_up (function
      | T (k, [q; e']) when k = scope_marker && e' == e ->
          (match r (shell q) c with Uncomposed | NoSemantics -> Uncomposed | p -> unshell (existential_closure_top p))
      | x -> x) pi
  | _ -> pi

(* D230: the subexpressions of an expression, for walks that must reach every occurrence *)
let children = function
  | T (_, l) -> l
  | Neg a | Fu a | Sing a | SClose a | EClose a | Iota (_, a) | PIota (_, a) | RestrEx (_, _, a) -> [a]
  | Impl (a, b) | Bicond (a, b) | Conj (a, b) | Disj (a, b) | Plus (a, b) | Ex (a, b) | Un (a, b) | RECIP (a, b) | R (a, b)
  | PlurPart (a, b) | AtPlurPart (a, b) | Part (a, b) | Identity (a, b) | NonIdentity (a, b) | PQ (_, a, b) -> [a; b]
  | Run (a, b, c) | Rex (a, b, c) | D (_, a, b, c) | Com (_, a, b, c) | Num (_, a, b, c) -> [a; b; c]
  | _ -> []

(* D230: a pronoun is bindable by a quantifier landing over it only as a possessor or inside a world-quantified (attitude or modal) complement, an approximation of Principle B *)
let bindable p body =
  let is_world = function V w -> w <> "" && w.[0] = 'w' | _ -> false in
  let rec occ ok e = match e with
    | V _ | PV _ -> if e = p then [ok] else []
    | T ("poss", [a; b]) -> occ ok a @ occ true b
    | (Un (w, b) | Ex (w, b)) when is_world w -> occ true b
    | Lambda (t, g) -> occ ok (g (make_dummy t))
    | _ -> List.concat_map (occ ok) (children e) in
  let found = occ false body in
  found <> [] && List.for_all (fun ok -> ok) found

(* D230: the scope with a free third-person pronoun bound by the landing quantifier, one variant per pronoun; he and his share xhe *)
let bound_scopes e c =
  let rec subst_deep p x e = match e with Lambda (t, g) -> Lambda (t, fun v -> subst_deep p x (g v)) | _ -> subst_var p x e in
  match read_type e, c with
  | CF (CF (sort, TF), TF), Lambda (dom, f) when dom = sort && (sort = E || sort = PE) ->
      let ps = if sort = E then List.map (fun n -> V n) ["xhe"; "xhim"; "xshe"; "xher"; "xit"]
               else List.map (fun n -> PV n) ["xxthey"; "xxthem"] in
      let body = f (if sort = E then V "xbinder" else PV "xxbinder") in
      List.filter_map (fun p -> if bindable p body then Stdlib.Option.some (Lambda (dom, fun x -> subst_deep p x (f x))) else None) ps
  | _ -> []

(* D289: an object or preposition checks NPI any's case, a DP-internal head does not, so its existential never scopes with a containing DP *)
let npi_case x y arest =
  y = KNpi
  && (((x = KObj || x = KObj2) && not (List.exists (fun f -> f = (DP,Cat) || f = (OfPart,Cat)) arest))
      || (x = K && List.exists (fun f -> f = (P,Cat) || f = (PA,Cat)) arest))

let move a =
  match a.feats with
  | (x, p) :: arest when p = Pos || p = SPos ->
      List.concat (List.mapi (fun k (mc, mf, ms) ->
        match mf with
        (* KObj,Pos checks a DP's K,Minus: subjects and objects share one DP entry, so the licensor must tell them apart *)
        | (y, l) :: mrest when (case_checks x y arest || npi_case x y arest) && (l = Minus || l = SMinus) ->
            let others = List.filteri (fun i _ -> i <> k) a.movers in
            (* set only when a route takes the meaning, so the mover becomes `Used' then and a meaning composes once *)
            let consumed = ref false in
            (* a mover with licensees pending is not at its final site, and a case-checking move does not place a meaning *)
            let final_site = (mrest = []) in
            let route_used = ref [] in
            let landed = match ms with
              | Used _ -> a.sem
              | Owed _ when not final_site -> a.sem      (* still travelling; place nothing *)
              | Owed e when !scope_routes ->
                  (match scope_route e a.sem with
                   | [(v, r)] -> consumed := true; route_used := [(e, r)]; v
                   | _ -> a.sem)
              | Owed e ->
                  (match compose_sem e a.sem with
                   | Uncomposed | NoSemantics ->
                       (* object quantifier first: it scopes inside the event abstraction, which the subject rule below would close too early *)
                       (match (match quantify_in_under_event e a.sem with
                               | Uncomposed | NoSemantics ->
                                   (match quantify_in_under_property e a.sem with
                                    | Uncomposed | NoSemantics -> quantify_in_under_two e a.sem
                                    | c -> c)
                               | c -> c) with
                        | Uncomposed | NoSemantics ->
                       (* events closed under the subject binder, as a fallback only, so a referential argument keeps closure at the top *)
                       (match compose_sem e (close_events_under_binder a.sem) with
                        | Uncomposed | NoSemantics -> a.sem   (* cannot scope: leave the clause *)
                        | c -> consumed := true; c)
                        | c -> consumed := true; c)
                   | c -> consumed := true; c) in
            (* each landed meaning with the scope its presupposition takes: the free reading, then any bound ones (D230) *)
            let variants = (landed, a.sem) :: (match ms, !route_used with
              | Owed e, [(_, r)] -> List.filter_map (fun c' -> match r e c' with
                  | Uncomposed | NoSemantics -> None | v -> Stdlib.Option.some (v, c')) (bound_scopes e a.sem)
              | _ -> []) in
            (* an owed meaning that no route placed at the mover's last landing site is lost, and the item is not a parse *)
            let lost_meaning =
              (match ms with Owed _ -> not !consumed && mrest = [] | Used _ -> false) in
            if lost_meaning then [] else
            (* the string returns once only covert licensees remain; the rest ride on an all-Nil chain *)
            let rest_covert =
              mrest <> [] && not (List.exists (fun (_, sl) -> sl = Minus) mrest) in
            if mrest = [] || rest_covert then
              (match yield mc with
               | Bad -> []
               | Good my ->
                 (* as at merge (D88): a landing never shares a token with the head, a complement landing follows the head, a specifier landing precedes the complement *)
                 let hd_clash = match a.ch.hd, my with Sp (hs, he), Sp (ms, me) -> ms < he && hs < me | _ -> false in
                 let comp_before_hd = match a.ch.hd, my with Sp (_, he), Sp (ms, _) -> ms < he | _ -> false in
                 let spec_after_cmp = match a.ch.cmp, my with Sp (cs, _), Sp (_, me) -> me > cs | _ -> false in
                 (* KObj2 (a second object's case) and OCT (object-control infinitive) take no specifier landing, which would let head movement swap the objects *)
                 let spec = if x = KObj2 || x = KNom2 || x = OCT || hd_clash || spec_after_cmp then [] else match cat2 my a.ch.spc with
                   | Good sp -> [{ a.ch with spc = sp }] | Bad -> [] in
                 (* only the object licensors and their KNom twins land in the complement: allowing every licensee there licenses VSO *)
                 let comp = if (x <> KObj && x <> KObj2 && x <> KNom && x <> KNom2 && x <> OCT) || comp_before_hd then [] else
                   (match cat2 a.ch.cmp my with
                    | Good c -> [{ a.ch with cmp = c }] | Bad -> []) in
                 let verbal = List.exists (fun f -> f = (VB,Cat) || f = (IngN,Cat) || f = (ByP,Cat)) arest in
                 (* both landings are offered: an item whose chain yields Bad is still usable by `merge', which reads the chain's parts *)
                 List.concat_map (fun (ch_landed, is_spec) -> List.map (fun (landed, scope) ->
                               let movers' =
                                 if rest_covert
                                 then others @ [({ spc = Nil; hd = Nil; cmp = Nil }, mrest,
                                                 if !consumed then (match ms with Owed e -> Used e | u -> u) else ms)]
                                 else others in
                               { a with ch = ch_landed;
                                            feats = arest; movers = movers'; sem = landed;
                                            presup = landed_presup !route_used a.presup scope; herit = a.herit;
                                            no_accom = a.no_accom;
                                            (* `deriv' is set below: `{ a with ... }' would inherit the parent's, and `sem' differs from `a.sem' here *)
                                            shifted = a.shifted || (is_spec && x = KObj && verbal);
                                            deriv = DMove (a, landed) }) variants)
                   (List.map (fun c -> (c, true)) spec @ List.map (fun c -> (c, false)) comp))
            (* `deriv' inherited: this branch only consumes a feature and re-parks the mover, leaving `sem' as it was *)
            else [{ a with feats = arest; movers = others @ [(mc, mrest, ms)] }]
        | _ -> []) a.movers)
  | _ -> []

(* a dedup key must separate whatever items can differ by: a lambda's abstracted type and its body, which `readableLF' omits *)

(* the reference key, kept so `key_audit' can check `sem_key' against it *)
let sem_key_old e =
  let rec go n e =
    if n > 6 then "..." else
    match e with
    | Lambda (v, _) -> "L[" ^ tystr v ^ "]"
                          ^ (try readableLF (naiveapply e (make_dummy v)) with _ -> "?")
                          ^ go (n+1) (naiveapply e (make_dummy v))
    | e -> (try readableLF e with _ -> "?")
  in go 0 e

(* the same partition as `sem_key_old' without re-rendering per level; past depth 6 it falls through to `readableLF', not a constant, or deep keys coarsen *)
let sem_key e =
  let b = Buffer.create 256 in
  let rec go n e =
    match e with
    | Lambda (v, _) when n <= 6 ->
        Buffer.add_string b "L["; Buffer.add_string b (tystr v); Buffer.add_char b ']';
        go (n + 1) (naiveapply e (make_dummy v))
    | e -> Buffer.add_string b (try readableLF e with _ -> "?")
  in
  go 0 e; Buffer.contents b

(* key audit, off by default: each item is registered under both keys and divergences are counted in both directions *)
let key_audit = ref false
let audit_n = ref 0
let audit_new_to_old : (string, string) Hashtbl.t = Hashtbl.create 65536
let audit_old_to_new : (string, string) Hashtbl.t = Hashtbl.create 65536
let audit_coarsen = ref 0   (* new key merges what old separated: would drop items *)
let audit_refine  = ref 0   (* new key splits what old merged: would add items *)
let audit_reset () =
  audit_n := 0; audit_coarsen := 0; audit_refine := 0;
  Hashtbl.reset audit_new_to_old; Hashtbl.reset audit_old_to_new

(* A/B switch so the two keys can be timed alternately in one process; they induce the same partition *)
let use_old_key = ref false

(* true: the coarse selectee index; the span-boundary index is sound (`index_audit') but slower now that failing merges are cheap *)
let use_coarse_index = ref true

(* the ATB functors alone are indexed by the boundary their left conjunct must end at: under the coarse index every TP item meets every one of them *)
let atb_index = ref true

(* measurement only: drops the semantics from the key, which collapses the search; a sound packed parser needs phase 2 *)
let pack_chart = ref false

(* packs on (span, features, movers, type): merge3 branches on the type, so the type must stay in the key *)
let pack_on_type = ref false

(* rebuild every index table over the whole chart each round, for measurement only: items never leave `all', so extending is exact *)
let rebuild_index_each_round = ref false

(* gensym tokens renumbered by first appearance: a bijection on tokens, so two keys match exactly when the meanings are alpha-variants *)
let canon_vars s =
  let tbl = Hashtbl.create 16 and n = ref 0 in
  Str.global_substitute (Str.regexp "\\([A-Za-z]+\\)_{\\([0-9]+\\)}") (fun _ ->
    let tok = Str.matched_string s in
    let k = (try Hashtbl.find tbl tok with Not_found -> incr n; Hashtbl.add tbl tok !n; !n) in
    Str.matched_group 1 s ^ "_{#" ^ string_of_int k ^ "}") s

let istr it =
  chstr it.ch ^ "[" ^ String.concat " " (List.map (fun (c,s) ->
    string_of_int (Hashtbl.hash c) ^ ":" ^ string_of_int (Hashtbl.hash s)) it.feats) ^ "]"
  ^ String.concat "" (List.map (fun (c,f) ->
      " {" ^ chstr c ^ ":" ^ String.concat "," (List.map (fun (a,b) ->
        string_of_int (Hashtbl.hash a) ^ "/" ^ string_of_int (Hashtbl.hash b)) f) ^ "}")
      (List.map (fun (c,f,_) -> (c,f)) it.movers))
  ^ (if !pack_on_type then
       (* the type only: what merge3 consults, at a fraction of `sem_key's cost *)
       "<" ^ (try typetostring (read_type it.sem) with _ -> "?") ^ ">"
     else if !pack_chart then ""   (* naive packing: no semantic component, which breaks the search *)
     else "<" ^ (if !use_old_key then sem_key_old it.sem
                 (* the movers' meanings are keyed with the host and renumbered jointly, or alpha-variant hosts would merge different movers *)
                 else canon_vars (sem_key it.sem ^ String.concat "" (List.map (fun (_, _, ms) ->
                   match ms with Used _ -> "|U" | Owed e -> "|O" ^ sem_key e) it.movers))) ^ ">")

(* the same string with the old semantic key, for the audit only *)
let istr_old it =
  chstr it.ch ^ "[" ^ String.concat " " (List.map (fun (c,s) ->
    string_of_int (Hashtbl.hash c) ^ ":" ^ string_of_int (Hashtbl.hash s)) it.feats) ^ "]"
  ^ String.concat "" (List.map (fun (c,f) ->
      " {" ^ chstr c ^ ":" ^ String.concat "," (List.map (fun (a,b) ->
        string_of_int (Hashtbl.hash a) ^ "/" ^ string_of_int (Hashtbl.hash b)) f) ^ "}")
      (List.map (fun (c,f,_) -> (c,f)) it.movers))
  ^ "<" ^ sem_key_old it.sem ^ ">"

(* positive control: truncates the new key to 12 bytes, so an audit run must report coarsenings *)
let audit_control = ref false

let audit_item it =
  if !key_audit then begin
    let kn = (let s = istr it in
              if !audit_control && String.length s > 12 then String.sub s 0 12 else s)
    and ko = istr_old it in
    incr audit_n;
    (match Hashtbl.find_opt audit_new_to_old kn with
     | Some ko' when ko' <> ko -> incr audit_coarsen
     | Some _ -> () | None -> Hashtbl.add audit_new_to_old kn ko);
    (match Hashtbl.find_opt audit_old_to_new ko with
     | Some kn' when kn' <> kn -> incr audit_refine
     | Some _ -> () | None -> Hashtbl.add audit_old_to_new ko kn)
  end

(* index audit: `merge' is called on every pair the refined index drops; `index_narrow' drops a share of good candidates as a positive control *)
let index_audit = ref false
let index_narrow = ref false
let idx_dropped = ref 0 and idx_violations = ref 0 and idx_kept = ref 0
and idx_bucket_mismatch = ref 0
let index_audit_reset () =
  idx_dropped := 0; idx_violations := 0; idx_kept := 0; idx_bucket_mismatch := 0
let narrow_tick = ref 0

(* checks that the buckets match the predicate, and that no candidate the predicate rejects yields anything from `merge' *)
let audit_candidates coarse refined passes mrg =
  let passes b =
    passes b && not (!index_narrow && (incr narrow_tick; !narrow_tick mod 3 = 0)) in
  idx_kept := !idx_kept + List.length refined;
  if List.length (List.filter passes coarse) <> List.length refined then incr idx_bucket_mismatch;
  List.iter (fun b ->
    if not (passes b) then begin
      incr idx_dropped;
      if mrg b <> [] then incr idx_violations
    end) coarse;
  if !index_narrow then List.filter passes refined else refined

(* D313: a feature is removed only against a counterpart, and every counterpart comes from an axiom, so an item with a feature no axiom answers is dead with all its descendants *)
let starve_filter = ref true
let starved_by ax =
  let cats = Hashtbl.create 64 and lors = Hashtbl.create 64 in
  (* the licensor correspondences of `move' and `npi_case' *)
  let k_licensor c = c = KObj || c = KObj2 || c = KPw in
  List.iter (fun it -> List.iter (fun (c, s) -> match s with
    | Cat -> Hashtbl.replace cats c ()
    | Pos | SPos ->
        Hashtbl.replace lors c ();
        if k_licensor c then Hashtbl.replace lors K ();
        if k_licensor c || c = K then Hashtbl.replace lors KNpi ();
        if c = K || c = KNom2 then Hashtbl.replace lors KNom ()
    | _ -> ()) it.feats) ax;
  (* D468: the case-site generic subject exists only to sit beside a generic under `than' *)
  if not (Hashtbl.mem cats ThanX) then Hashtbl.remove cats DPgm;
  (* D473: only an overt modal takes a PP-initial verb phrase out of LvPw, so without one the head that builds it is dead *)
  let pp_modal = List.exists (fun it -> match it.feats with (LvPw, Right) :: (INF, SPos) :: _ -> true | _ -> false) ax in
  let answered (c, s) = match s with
    | Cat when c = LvPw -> pp_modal
    | Minus | SMinus -> Hashtbl.mem lors c
    | Right | Left | RightB | RightO | RightATB | RightQ | CRight | CLeft | CLeftO -> Hashtbl.mem cats c
    | Cat | Pos | SPos | Join | MinusJoin -> true in
  fun it -> not (List.for_all answered it.feats && List.for_all (fun (_, f, _) -> List.for_all answered f) it.movers)

(* D422: the gap is the object of the relative's first verb and the relative is at most four words, so an item owing the operator lies in that window *)
let contact_window st en =
  let a = !contact_after in
  let rec go k = k <= 3 && ((st - 1 - k >= 0 && st - 1 - k < Array.length a && a.(st - 1 - k) && en <= st - k + contact_max) || go (k + 1)) in
  go 0

(* D421/D422: an item owing a pied-piped PP must start after the PP's string, and one owing the contact operator inside the contact window *)
let pp_mover_behind it =
  it.movers <> [] && (match yield it.ch with
    | Good (Sp (st, en)) -> List.exists (fun (mc, mf, _) -> match mf, yield mc with
        | ((WHpp | WHQO), _) :: _, Good (Sp (_, me)) -> st < me
        | (WHg, _) :: _, _ -> not (gap_site st || gap_site (st + 1))
        | (WHc, _) :: _, _ -> !contact_of == !surface_of && not (contact_window st en)
        | _ -> false) it.movers
    | _ -> false)

(* D483: one clause never owes two interrogatives nor an interrogative and a relative operator (a relative is an island); a fronted string is contiguous and pronounced once *)
let two_wh it =
  let owes cs (_, mf, _) = List.exists (fun (c, l) -> l = Minus && List.mem c cs) mf in
  let bad c = yield c = Bad in
  let clash (mc, _, _) (mc', _, _) = match yield mc, yield mc' with
    | Good (Sp (s, e)), Good (Sp (s', e')) -> s < e' && s' < e | _ -> false in
  (bad it.ch && match it.feats with (DP, Cat) :: _ -> owes [WHQO; WHQ] ((), it.feats, ()) | _ -> false)
  || match List.filter (owes [WHQO; WHQ]) it.movers with
  | [] -> false
  | ((mc, _, _) as m) :: r -> bad mc || r <> [] || List.exists (fun m' -> m' != m && (owes [WH; WHpl; WHpp; WHc] m' || clash m m')) it.movers

(* D512: every overt piece of an item surfaces once in the sentence, specifiers only grow leftward and complements rightward, and a gap beside the head closes only by raising the head out;
   so an item is dead if two pieces share a word, a mover's string has a gap, or its own has one that neither stays closed in place nor is left closed by head movement *)
let string_filter = ref true
let string_dead ax n =
  let raised = Hashtbl.create 64 in
  List.iter (fun it -> List.iter (fun (c, s) -> if s = CRight || s = CLeft || s = CLeftO then Hashtbl.replace raised c ()) it.feats) ax;
  let adj x y = match x, y with Sp (_, e), Sp (s, _) -> e = s | _ -> true in
  let rec use mask = function
    | [] -> mask
    | Nil :: r -> use mask r
    | Sp (i, j) :: r -> let m = ((1 lsl (j - i)) - 1) lsl i in if mask land m <> 0 then -1 else use (mask lor m) r in
  let closed c = adj c.spc c.hd && adj c.hd c.cmp && (c.hd <> Nil || adj c.spc c.cmp) in
  let rec movers mask = function
    | [] -> false
    | (c, _, _) :: r -> not (closed c) || (let m = use mask [c.spc; c.hd; c.cmp] in m < 0 || movers m r) in
  if n > 61 || not !string_filter then (fun _ -> false) else
  fun it ->
    let m = use 0 [it.ch.spc; it.ch.hd; it.ch.cmp] in
    m < 0 || movers m it.movers
    || (not (closed it.ch) && (not (adj it.ch.spc it.ch.cmp) || (match it.feats with
         | (_, Cat) :: rest when List.exists (fun (_, l) -> l = Minus) rest -> true
         (* a Left selector projects its argument's category, unknown here *)
         | fs when List.exists (fun (_, l) -> l = Left) fs -> false
         | fs -> (match List.find_opt (fun (_, l) -> l = Cat) fs with Stdlib.Option.Some (c, _) -> not (Hashtbl.mem raised c) | _ -> false))))

(* D512: a coarse chart over strings and features alone, whose rules are `merge' and `move' without the refusals that read a meaning or a derivation; an item whose projection reaches no complete coarse item is dead.
   A new way to combine items added to `merge' or `move' must be added here too, or its parses are lost. TESS_FULL_CHART keeps the dead items, for probes that study the chart *)
let coarse_filter = ref (Sys.getenv_opt "TESS_FULL_CHART" = Stdlib.Option.none)
(* audit: the fine chart is built whole and every step in it must be a coarse step; `coarse_break' drops one coarse rule as the positive control *)
let coarse_audit = ref false
let coarse_break = ref false
let n_coarse_checked = ref 0 and n_coarse_missing = ref 0
let coarse_missing : (item * item option * item) list ref = ref []
module FeatTbl = Hashtbl.Make (struct
  type t = feature list
  let equal (a : t) b = a == b || a = b
  let hash (l : t) = List.fold_left (fun h (c, s) -> (h * 31 + Hashtbl.hash c) * 7 + Hashtbl.hash s) 17 l land max_int
end)
module KeyTbl = Hashtbl.Make (struct
  type t = int list
  let rec equal (a : t) b = match a, b with [], [] -> true | (x : int) :: r, y :: s -> x = y && equal r s | _ -> false
  let hash (l : t) = List.fold_left (fun h x -> (h * 1000003) lxor x) 7 l land max_int
end)
let sp_code = function Nil -> 0 | Sp (i, j) -> i * 1024 + j
let chain_code c = (((sp_code c.spc lsl 20) lor sp_code c.hd) lsl 20) lor sp_code c.cmp
let coarse_key feat_id it =
  let rec pairs = function [] -> [] | (c, f, _) :: r -> (chain_code c, feat_id f) :: pairs r in
  let ms = match pairs it.movers with ([] | [_]) as l -> l | l -> List.sort compare l in
  chain_code it.ch :: (feat_id it.feats * 4 + (if it.lex then 2 else 0) + (if it.shifted then 1 else 0))
  :: List.concat_map (fun (c, f) -> [c; f]) ms

(* the left conjunct's quantifiers are the only movers it may keep to itself; the meaning tests of `atb_split' are dropped *)
let coarse_atb bms ams =
  let qt (_, f, _) = f = [(QT, SMinus)] in
  let same (cb, fb, _) (ca, fa, _) = sp_eq cb.spc ca.spc && sp_eq cb.hd ca.hd && sp_eq cb.cmp ca.cmp && fb = fa in
  let rec remove m = function [] -> Stdlib.Option.none | x :: r -> if same m x then Stdlib.Option.some r else Stdlib.Option.map (fun r -> x :: r) (remove m r) in
  let rec go bms ams bx = match bms with
    | [] -> if List.for_all qt ams then Stdlib.Option.some bx else Stdlib.Option.none
    | m :: rest -> if qt m then go rest ams (m :: bx) else
        (match remove m ams with Stdlib.Option.Some r -> go rest r bx | _ -> Stdlib.Option.none) in
  go bms ams []

let rec coarse_merge a b = match a.feats, b.feats with
  | (x, RightQ) :: arest, (y, Cat) :: _ when x = y ->
      (match mention b with Stdlib.Option.Some (_, b') -> coarse_merge { a with feats = (x, Right) :: arest } b' | _ -> [])
  | (x, sel) :: arest, (y, Cat) :: brest
    when x = y && (sel = Right || sel = Left || sel = CRight || sel = CLeft || sel = CLeftO || sel = RightB || sel = RightO || sel = RightATB)
         && not (sel = RightB && b.movers <> [])
         && not (b.shifted && not (sel = CRight || sel = CLeft || sel = CLeftO))
         && not (!coarse_break && sel = CRight) ->
      let extras = if sel = RightATB then (if List.exists is_licensee brest then Stdlib.Option.none else coarse_atb b.movers a.movers) else Stdlib.Option.some b.movers in
      let overt = List.exists (fun (_, sl) -> sl = Minus) brest and owing = List.exists is_licensee brest in
      let by = yield b.ch in
      (* the string first: it refuses most pairs *)
      let chs =
        if owing && overt then [a.ch]
        else if sel = CRight || sel = CLeft || sel = CLeftO then
          if sel = CLeftO && b.ch.hd = Nil then [] else
          (match (if sel = CRight then cat2 b.ch.hd a.ch.hd else cat2 a.ch.hd b.ch.hd),
                 (match cat2 b.ch.spc b.ch.cmp with Good r -> cat2 r a.ch.cmp | Bad -> Bad) with
           | Good h, Good rem -> [{ spc = a.ch.spc; hd = h; cmp = rem }] | _ -> [])
        else if a.lex then
          (match by with
           | Bad -> []
           | Good (Sp (bs, _)) when (match a.ch.hd with Sp (_, he) -> he > bs | Nil -> false) -> []
           | Good by -> (match cat2 a.ch.cmp by with Good c -> [{ a.ch with cmp = c }] | Bad -> []))
        else
          (match by with
           | Bad -> []
           | Good (Sp (bs, be)) when (match a.ch.hd with Sp (hs, he) -> bs < he && hs < be | Nil -> false)
                                  || (match a.ch.cmp with Sp (cs, _) -> be > cs | Nil -> false) -> []
           | Good by -> (match cat2 by a.ch.spc with Good s -> [{ a.ch with spc = s }] | Bad -> [])) in
      (match chs, extras with
       | [], _ | _, Stdlib.Option.None -> []
       | ch :: _, Stdlib.Option.Some extras ->
         if (sel = RightO && by = Good Nil)
            || (sel = RightATB && not (atb_adjacent a b))
            || (y = VP && (rcpl_leaks a b || contact_not_after_noun a b))
            || (y = DP && (rcpl_op_dead a b brest
                           || (match a.feats with (DP, RightO) :: (K, Pos) :: _ -> (match yield a.ch, by with Good (Sp (st, _)), Good (Sp (_, en)) -> en <> st | _ -> true) | _ -> false)))
            || (y = PartPby && by_particle_before_ing b)
            || (y = RC && all_who a b)
            || ((y = ST || y = JusP || y = VP || y = QTS || y = QC) && root_pair_misplaced a b)
            || (y = PP && wh_pp_in_noun a brest)
            || ((y = TAuxV || y = JAuxV) && nt_mismatch a b)
            || (sel = CLeftO && (auxv_no_gap a b || raise_twin_dead a b || have_q_other a b || have_twin_dead a b))
            || (x = CausP && List.mem (CausPco, Cat) arest && List.exists (fun (_, mf, _) -> List.exists (fun (c, _) -> c = QT) mf) b.movers)
            || (x = TP && List.mem (TPq, Cat) arest && not (List.exists (fun (_, mf, _) -> mf = [(QT, SMinus)]) b.movers))
            || bare_past_conjunct x arest b
            || (x = Vt && (vt_form_mismatch arest brest || (sel = CRight && not b.lex)))
         then [] else
         let movers = a.movers @ extras in
         let pending = if not owing then movers else movers @ [((if overt then b.ch else lexical_chain Nil), brest, Used b.sem)] in
         let rec smc seen = function
           | [] -> true
           | (_, ((c, _) as f) :: _, _) :: r when is_licensee f -> not (List.mem c seen) && smc (c :: seen) r
           | _ :: r -> smc seen r in
         if not (smc [] pending) || (sel <> Left && npi_starved arest pending)
            || (match arest with ((WHpl | SG3R | QTG | WHpp | WHc) as c, Pos) :: _ | ((WHpl | SG3R | QTG | NoOf) as c, SPos) :: _ ->
                    not (List.exists (fun (_, mf, _) -> match mf with (c', _) :: _ -> c' = c | _ -> false) pending)
                  | _ -> false)
         then [] else
         [{ a with ch; feats = (if sel = Left then brest else arest); movers = pending; lex = false }])
  | _ -> []

let coarse_move a = match a.feats with
  | (x, p) :: arest when p = Pos || p = SPos ->
      List.concat (List.mapi (fun k (mc, mf, ms) -> match mf with
        | (y, l) :: mrest when (case_checks x y arest || npi_case x y arest) && (l = Minus || l = SMinus) ->
            let others = List.filteri (fun i _ -> i <> k) a.movers in
            if List.exists (fun (_, sl) -> sl = Minus) mrest then [{ a with feats = arest; movers = others @ [(mc, mrest, ms)] }]
            else (match yield mc with
              | Bad -> []
              | Good my ->
                let hd_clash = match a.ch.hd, my with Sp (hs, he), Sp (ms, me) -> ms < he && hs < me | _ -> false in
                let comp_before_hd = match a.ch.hd, my with Sp (_, he), Sp (ms, _) -> ms < he | _ -> false in
                let spec_after_cmp = match a.ch.cmp, my with Sp (cs, _), Sp (_, me) -> me > cs | _ -> false in
                let spec = if x = KObj2 || x = KNom2 || x = OCT || hd_clash || spec_after_cmp then [] else
                  match cat2 my a.ch.spc with Good sp -> [({ a.ch with spc = sp }, true)] | Bad -> [] in
                let comp = if (x <> KObj && x <> KObj2 && x <> KNom && x <> KNom2 && x <> OCT) || comp_before_hd then [] else
                  match cat2 a.ch.cmp my with Good c -> [({ a.ch with cmp = c }, false)] | Bad -> [] in
                let verbal = List.exists (fun f -> f = (VB, Cat) || f = (IngN, Cat) || f = (ByP, Cat)) arest in
                let movers = if mrest = [] then others else others @ [(lexical_chain Nil, mrest, ms)] in
                List.map (fun (ch, is_spec) -> { a with ch; feats = arest; movers; shifted = a.shifted || (is_spec && x = KObj && verbal) }) (spec @ comp))
        | _ -> []) a.movers)
  | _ -> []

let is_root_clause c = c = ST || c = VP || c = QC || c = JusP || c = VocS
let spans_root n it =
  it.movers = [] && not it.shifted
  && (match it.feats with [(c, Cat)] -> is_root_clause c | _ -> false)
  && yield it.ch = Good (Sp (0, n))

(* coarse chart size, edges and useful items of the last call *)
let n_coarse = ref 0 and n_coarse_edges = ref 0 and n_coarse_live = ref 0
let coarse_useful ~rounds refused ax n =
  let ids = FeatTbl.create 1024 in
  let feat_id f = match FeatTbl.find_opt ids f with
    | Stdlib.Option.Some i -> i | _ -> let i = FeatTbl.length ids in FeatTbl.add ids f i; i in
  let key = coarse_key feat_id in
  let seen = KeyTbl.create 8192 in
  (* parents.(i): the pairs an item was built from, (a, -1) for a unary step *)
  let parents = ref (Array.make 4096 []) and items = ref (Array.make 4096 (List.hd ax)) and count = ref 0 in
  let agenda = ref [] in
  let edges = ref 0 in
  let add pa pb it =
    let k = key it in
    match KeyTbl.find_opt seen k with
    | Stdlib.Option.Some (-1) -> ()
    | Stdlib.Option.Some i -> incr edges; if pa >= 0 then (!parents).(i) <- (pa, pb) :: (!parents).(i)
    | _ ->
      if refused it then KeyTbl.add seen k (-1) else begin
        let i = !count in
        incr count; incr edges;
        if i >= Array.length !parents then begin
          parents := Array.append !parents (Array.make i []);
          items := Array.append !items (Array.make i it) end;
        KeyTbl.add seen k i; (!items).(i) <- it;
        if pa >= 0 then (!parents).(i) <- [(pa, pb)];
        agenda := i :: !agenda end in
  let dull = Name "coarse" in
  List.iter (fun it -> add (-1) (-1) { it with sem = dull; presup = Top; herit = Trivial; deriv = DLex }) ax;
  let tbl () : (selectee * int, int list) Hashtbl.t = Hashtbl.create 512 in
  let by_cat = tbl () and cat_owing = tbl () and cat_nil = tbl () and cat_start = tbl () and cat_end = tbl () in
  let sel_head = tbl () and sel_all = tbl () and sel_free = tbl () and sel_start = tbl () and sel_end = tbl () in
  let get t k = try Hashtbl.find t k with Not_found -> [] in
  let push t k v = Hashtbl.replace t k (v :: get t k) in
  let owes rest = List.exists (fun (_, sl) -> sl = Minus) rest in
  (* an ATB functor meets a left conjunct of its category that ends where it starts and owes the same movers, quantifiers aside (`coarse_atb') *)
  let atb_sel = KeyTbl.create 256 and atb_cat = KeyTbl.create 256 in
  let atb_key x pos it = feat_id [(x, Cat)] :: pos :: List.concat_map (fun (c, f) -> [c; f]) (List.sort compare
    (List.filter_map (fun (c, f, _) -> if f = [(QT, SMinus)] then Stdlib.Option.none else Stdlib.Option.some (chain_code c, feat_id f)) it.movers)) in
  let aget t k = match KeyTbl.find_opt t k with Stdlib.Option.Some l -> l | _ -> [] in
  let atb_cats = List.sort_uniq compare (List.concat_map (fun it -> List.filter_map (fun (c, s) -> if s = RightATB then Stdlib.Option.some c else Stdlib.Option.none) it.feats) ax) in
  let head_sel s = s = CRight || s = CLeft || s = CLeftO in
  let selects s = match s with Right | Left | CRight | CLeft | CLeftO | RightB | RightO | RightATB | RightQ -> true | _ -> false in
  let index i = let it = (!items).(i) in match it.feats with
    | (y, Cat) :: rest ->
        push by_cat (y, 0) i;
        if owes rest then push cat_owing (y, 0) i
        else (match yield it.ch with
          | Bad -> () | Good Nil -> push cat_nil (y, 0) i
          | Good (Sp (st, en)) -> push cat_start (y, st) i; push cat_end (y, en) i;
              if not (List.exists is_licensee rest) && List.mem y atb_cats then (let k = atb_key y en it in KeyTbl.replace atb_cat k (i :: aget atb_cat k)))
    | (x, RightATB) :: _ ->
        (match yield it.ch with Good (Sp (st, _)) -> let k = atb_key x st it in KeyTbl.replace atb_sel k (i :: aget atb_sel k) | _ -> ())
    | (x, s) :: _ when selects s ->
        push sel_all (x, 0) i;
        if head_sel s then push sel_head (x, 0) i
        else (match (if it.lex then it.ch.cmp else it.ch.spc) with
          | Nil -> push sel_free (x, 0) i
          | Sp (st, en) -> if it.lex then push sel_start (x, en) i else push sel_end (x, st) i)
    | _ -> () in
  let r = ref 0 in
  while !agenda <> [] && !r < rounds do
    incr r;
    let cur = !agenda in agenda := [];
    List.iter index cur;
    List.iter (fun i ->
      let it = (!items).(i) in
      match it.feats with
      | (_, (Join | MinusJoin)) :: rest -> add i (-1) { it with feats = rest }
      | (_, (Pos | SPos)) :: _ -> List.iter (add i (-1)) (coarse_move it)
      | (x, s) :: _ when selects s ->
          let go js = List.iter (fun j -> List.iter (add i j) (coarse_merge it (!items).(j))) js in
          if head_sel s then go (get by_cat (x, 0))
          else if s = RightATB then (match yield it.ch with Good (Sp (st, _)) -> go (aget atb_cat (atb_key x st it)) | _ -> ())
          else begin
            go (get cat_owing (x, 0)); go (get cat_nil (x, 0));
            match (if it.lex then it.ch.cmp else it.ch.spc) with
            | Nil -> go (List.filter (fun j -> let b = (!items).(j) in
                       (match b.feats with _ :: rest -> not (owes rest) | [] -> false) && (match yield b.ch with Good (Sp _) -> true | _ -> false)) (get by_cat (x, 0)))
            | Sp (st, en) -> if it.lex then go (get cat_start (x, en)) else go (get cat_end (x, st))
          end
      | (y, Cat) :: rest ->
          let go js = List.iter (fun j -> List.iter (add j i) (coarse_merge (!items).(j) it)) js in
          if owes rest then go (get sel_all (y, 0))
          else (match yield it.ch with
            | Bad -> go (get sel_head (y, 0))
            | Good Nil -> go (get sel_all (y, 0))
            | Good (Sp (st, en)) ->
                go (get sel_head (y, 0)); go (get sel_free (y, 0)); go (get sel_start (y, st)); go (get sel_end (y, en));
                if not (List.exists is_licensee rest) && List.mem y atb_cats then go (aget atb_sel (atb_key y en it)))
      | _ -> ()) cur
  done;
  let live = Bytes.make !count '\000' and nlive = ref 0 in
  let stack = ref [] in
  let mark i = if i >= 0 && Bytes.get live i = '\000' then (Bytes.set live i '\001'; incr nlive; stack := i :: !stack) in
  for i = 0 to !count - 1 do if spans_root n (!items).(i) then mark i done;
  while !stack <> [] do
    let i = List.hd !stack in
    stack := List.tl !stack;
    List.iter (fun (a, b) -> mark a; mark b) (!parents).(i)
  done;
  n_coarse := !count; n_coarse_edges := !edges; n_coarse_live := !nlive;
  let id it = match KeyTbl.find_opt seen (key it) with Stdlib.Option.Some i -> i | _ -> -1 in
  ((fun it -> let i = id it in i >= 0 && Bytes.get live i = '\001'),
   (fun a b it -> let i = id it and ib = (match b with Stdlib.Option.Some b -> id b | _ -> -1) in
      i >= 0 && List.mem (id a, ib) (!parents).(i)))

(* every item derivable from `words', and the complete ones: full span, no movers, one category feature left *)
let recognize ?(rounds = 40) lxcn words =
  let n = List.length words in
  let seen = Hashtbl.create 8192 in
  let agenda = ref [] and all = ref [] in
  let ax = axioms lxcn words in
  let starved = if !starve_filter then starved_by ax else (fun _ -> false) in
  let gapped = if !starve_filter then string_dead ax n else (fun _ -> false) in
  let refused it = gapped it || starved it || pp_mover_behind it || two_wh it in
  let whole it = not (refused it) in
  let (useful, step) =
    if (!coarse_filter || !coarse_audit) && !starve_filter && ax <> [] then
      let (u, st) = coarse_useful ~rounds refused ax n in ((if !coarse_audit then whole else u), st)
    else (whole, fun _ _ _ -> true) in
  let checked a b out =
    if !coarse_audit then List.iter (fun it -> if whole it then begin
      incr n_coarse_checked;
      if not (step a b it) then (incr n_coarse_missing; coarse_missing := (a, b, it) :: !coarse_missing) end) out;
    out in
  let add it = if useful it then begin
    audit_item it;
    if !phase then incr n_key;
    let k = istr it in
    if not (Hashtbl.mem seen k) then
      (Hashtbl.add seen k (); if !phase then incr n_added; agenda := it :: !agenda) end in
  let tally c o r = if !phase then (incr c; o := !o + List.length r); r in
  List.iter add ax;
  let r = ref 0 in
  (* merge branches: (1) SMC, (2) merge3, (3) head movement, (4) lexical functor: cat2 cmp (yield arg), (5) otherwise cat2 (yield arg) spc; only (4) and (5) are boundary-indexed *)
  let by_cat : (selectee, item list) Hashtbl.t = Hashtbl.create 256 in
  let by_sel : (selectee, item list) Hashtbl.t = Hashtbl.create 256 in
  let cat_free : (selectee, item list) Hashtbl.t = Hashtbl.create 256 in
  let cat_nil : (selectee, item list) Hashtbl.t = Hashtbl.create 256 in
  let cat_plain : (selectee, item list) Hashtbl.t = Hashtbl.create 256 in
  let cat_start : (selectee * int, item list) Hashtbl.t = Hashtbl.create 256 in
  let cat_end : (selectee * int, item list) Hashtbl.t = Hashtbl.create 256 in
  let sel_c : (selectee, item list) Hashtbl.t = Hashtbl.create 256 in
  let sel_wild : (selectee, item list) Hashtbl.t = Hashtbl.create 256 in
  let sel_needs_start : (selectee * int, item list) Hashtbl.t = Hashtbl.create 256 in
  let sel_needs_end : (selectee * int, item list) Hashtbl.t = Hashtbl.create 256 in
  let atb_sel : (selectee * int, item list) Hashtbl.t = Hashtbl.create 64 in
  let push t k v = Hashtbl.replace t k (v :: (try Hashtbl.find t k with Not_found -> [])) in
  let is_selector sl = sl = Right || sl = Left || sl = CRight || sl = CLeft || sl = CLeftO || sl = RightB || sl = RightO || sl = RightATB || sl = RightQ in
  let owes_overt_licensee rest =
    List.exists is_licensee rest && List.exists (fun (_, sl) -> sl = Minus) rest in
  let index_item it = match it.feats with
    | (y, Cat) :: brest ->
        push by_cat y it;
        if owes_overt_licensee brest then push cat_free y it
        else (match yield it.ch with
              | Bad -> ()
              | Good Nil -> push cat_nil y it; push cat_plain y it
              | Good (Sp (st, en)) ->
                  push cat_start (y, st) it; push cat_end (y, en) it; push cat_plain y it)
    | (x, RightATB) :: _ when !atb_index ->
        (match yield it.ch with Good (Sp (st, _)) -> push atb_sel (x, st) it | _ -> ())
    | (x, sl) :: _ when is_selector sl ->
        push by_sel x it;
        if sl = CRight || sl = CLeft then push sel_c x it
        else if it.lex then
          (match it.ch.cmp with
           | Nil -> push sel_wild x it
           | Sp (_, en) -> push sel_needs_start (x, en) it)
        else
          (match it.ch.spc with
           | Nil -> push sel_wild x it
           | Sp (st, _) -> push sel_needs_end (x, st) it)
    | _ -> () in
  let bucket t k = try Hashtbl.find t k with Not_found -> [] in
  while !agenda <> [] && !r < rounds do
    incr r;
    let cur = !agenda in agenda := []; all := cur @ !all;
    if !rebuild_index_each_round then begin
      List.iter (fun t -> Hashtbl.reset t) [by_cat; by_sel; cat_free; cat_nil; cat_plain];
      Hashtbl.reset cat_start; Hashtbl.reset cat_end;
      List.iter (fun t -> Hashtbl.reset t) [sel_c; sel_wild];
      Hashtbl.reset sel_needs_start; Hashtbl.reset sel_needs_end; Hashtbl.reset atb_sel;
      List.iter index_item !all
    end else List.iter index_item cur;
    (* candidates by selectee, tried in both directions: the item as functor and as argument *)
    let t_round = if !phase then Sys.time () else 0.0 in
    List.iter (fun a ->
      List.iter add (checked a Stdlib.Option.none (tally n_adv_call n_adv_out (advance a)));
      List.iter add (checked a Stdlib.Option.none (tally n_move_call n_move_out (move a)));
      (match a.feats with
       (* a is the functor: pair it with items whose category it selects *)
       | (x, s) :: _ when is_selector s ->
           let bk =
             if s = RightATB && !atb_index then
               (match yield a.ch with Good (Sp (st, _)) -> bucket cat_end (x, st) | _ -> [])
             else if !use_coarse_index then bucket by_cat x
             else if s = CRight || s = CLeft then bucket by_cat x  (* branch (3): heads, not yields *)
             else
               bucket cat_free x @                               (* branch (2): no constraint *)
               (if a.lex then
                  match a.ch.cmp with
                  | Nil -> bucket cat_plain x                    (* cat2 Nil y = Good y *)
                  | Sp (_, en) -> bucket cat_start (x, en) @ bucket cat_nil x
                else
                  match a.ch.spc with
                  | Nil -> bucket cat_plain x
                  | Sp (st, _) -> bucket cat_end (x, st) @ bucket cat_nil x) in
           let bk =
             if not !index_audit then bk else
             let passes b = match b.feats with
               | (_, Cat) :: brest ->
                   if s = CRight || s = CLeft then true
                   else if owes_overt_licensee brest then true
                   else (match yield b.ch with
                         | Bad -> false
                         | Good by ->
                             (match (if a.lex then cat2 a.ch.cmp by else cat2 by a.ch.spc) with
                              | Good _ -> true | Bad -> false))
               | _ -> false in
             audit_candidates (bucket by_cat x) bk passes (fun b -> merge a b) in
           if !phase then n_bucket_scan := !n_bucket_scan + List.length bk;
           List.iter (fun b -> List.iter add (checked a (Stdlib.Option.some b) (tally n_merge_call n_merge_out (merge a b)))) bk
       (* a is the argument: pair it with items that select its category *)
       | (y, Cat) :: arest ->
           let bk =
             (* branch (2) turns on this item's own features: owing an overt licensee, it meets every functor with no string constraint *)
             if !use_coarse_index then bucket by_sel y
             else if owes_overt_licensee arest then bucket by_sel y
             else
               match yield a.ch with
               | Bad -> bucket sel_c y                (* (4) and (5) refuse; only head movement *)
               | Good Nil -> bucket by_sel y          (* cat2 x Nil = Good x, so anything goes *)
               | Good (Sp (st, en)) ->
                   bucket sel_c y @ bucket sel_wild y
                   @ bucket sel_needs_start (y, st) @ bucket sel_needs_end (y, en) in
           (* the ATB functors live only in `atb_sel': a left conjunct is overt, owes no licensee, and ends at the coordinator *)
           let bk =
             if not !atb_index || owes_overt_licensee arest then bk
             else match yield a.ch with Good (Sp (_, en)) -> bk @ bucket atb_sel (y, en) | _ -> bk in
           let bk =
             if not !index_audit then bk else
             let passes b =
               if owes_overt_licensee arest then true
               else match b.feats with
                 | (_, sl) :: _ when sl = CRight || sl = CLeft -> true
                 | _ ->
                     (match yield a.ch with
                      | Bad -> false
                      | Good ya ->
                          (match (if b.lex then cat2 b.ch.cmp ya else cat2 ya b.ch.spc) with
                           | Good _ -> true | Bad -> false)) in
             audit_candidates (bucket by_sel y) bk passes (fun b -> merge b a) in
           if !phase then n_bucket_scan := !n_bucket_scan + List.length bk;
           List.iter (fun b -> List.iter add (checked b (Stdlib.Option.some a) (tally n_merge_call n_merge_out (merge b a)))) bk
       | _ -> ())) cur;
    if !phase then round_times := (Sys.time () -. t_round) :: !round_times
  done;
  (* clause categories only (VocS: D283's root-only vocative clause), or a caseless DP counts as complete; QC is complete but denotes a partition (`Eval.cells'), so `logical_forms' drops it *)
  let is_clause c = (c = ST || c = VP || c = QC || c = JusP || c = VocS) in
  let complete = List.filter (fun it ->
    it.movers = [] && not it.shifted && List.length it.feats = 1 && snd (List.hd it.feats) = Cat
    && is_clause (fst (List.hd it.feats))
    && yield it.ch = Good (Sp (0, n))) !all in
  (!all, complete)

(* every item spanning the whole string, complete or not, for diagnosing failed parses; unfiltered, since a constituent's pending features need not be answered inside it *)
let full_span_items lxcn words =
  let n = List.length words in
  let old = !starve_filter in
  starve_filter := false;
  let r = (try Ok (recognize lxcn words) with ex -> Error ex) in
  starve_filter := old;
  match r with
  | Ok (all, _) -> List.filter (fun it -> yield it.ch = Good (Sp (0, n))) all
  | Error ex -> raise ex

(* does this surface string parse? *)
let parses lxcn sentence =
  let (_, complete) = recognize lxcn (Utilities.lex sentence) in complete <> []

(* the categories a surface string is complete at, deduplicated *)
let complete_categories lxcn sentence =
  let (_, complete) = recognize lxcn (Utilities.lex sentence) in
  List.sort_uniq compare (List.map (fun it -> fst (List.hd it.feats)) complete)

(* existential closure over unbound events applies at the top; failed forms are dropped *)
let logical_forms_of complete =
  List.filter (fun e ->
    match e with
    (* a lambda left after closure is an unsaturated argument, not a sentence meaning *)
    | Lambda _ | Uncomposed | NoSemantics -> false
    | Vcs () -> false
    | _ -> true)
    (* a meaning is a pair: an item whose pi failed to compose is dropped before the at-issue coordinate is taken *)
    (List.filter_map (fun it ->
       if it.presup = Uncomposed then None
       else Stdlib.Option.some (existential_closure_top it.sem)) complete)

let logical_forms lxcn sentence = logical_forms_of (snd (recognize lxcn (Utilities.lex sentence)))

(* the comparison key quotients & by associativity and commutativity: conjuncts are flattened and sorted by their key *)
let rec conj_sorted key e =
  let r = conj_sorted key in
  match e with
  | Conj _ ->
    let rec flat = function Conj (a, b) -> flat a @ flat b | x -> [r x] in
    (match List.rev (List.stable_sort (fun a b -> compare (key a) (key b)) (flat e)) with
     | [] -> e
     | last :: rest -> List.fold_left (fun acc c -> Conj (c, acc)) last rest)
  | Neg a -> Neg (r a) | Impl (a, b) -> Impl (r a, r b) | Bicond (a, b) -> Bicond (r a, r b)
  | Disj (a, b) -> Disj (r a, r b) | Ex (a, b) -> Ex (a, r b) | Un (a, b) -> Un (a, r b)
  | RestrEx (v, a, b) -> RestrEx (v, r a, r b) | Run (a, b, c) -> Run (a, r b, r c) | Rex (a, b, c) -> Rex (a, r b, r c)
  | D (q, x, a, b) -> D (q, x, r a, r b) | Com (q, x, a, b) -> Com (q, x, r a, r b) | Num (n, x, a, b) -> Num (n, x, r a, r b)
  | PQ (q, a, b) -> PQ (q, r a, r b) | Iota (v, a) -> Iota (v, r a) | PIota (v, a) -> PIota (v, r a)
  | T (n, l) -> T (n, List.map r l) | SClose a -> SClose (r a) | EClose a -> EClose (r a)
  | _ -> e

let strip_digits k = String.concat "" (List.filter_map
  (fun c -> if c >= '0' && c <= '9' then None else Stdlib.Option.some (String.make 1 c))
  (List.init (String.length k) (String.get k)))

let form_key e =
  let key x = strip_digits (try readableLF x with _ -> "?") in
  key (conj_sorted key e)

(* the <alpha^a, alpha^pi> pairs of two-dimensional composition, deduplicated as pairs; the digit-stripped key also merges forms differing only in a numeral *)
let meanings lxcn sentence =
  let (_, complete) = recognize lxcn (Utilities.lex sentence) in
  let seen = Hashtbl.create 16 in
  List.filter_map (fun it ->
    let a = existential_closure_top it.sem in
    match a, distribute_coloc it.presup with
    | (Lambda _ | Uncomposed | NoSemantics | Vcs ()), _ -> None
    (* a pi that failed to compose is not a reading: `Top' is no presupposition, `Uncomposed' is failure *)
    | _, Uncomposed -> None
    | _ ->
      let p = distribute_coloc it.presup in
      let k = form_key a ^ " | PI " ^ form_key p in
      if Hashtbl.mem seen k then None
      else (Hashtbl.add seen k (); Stdlib.Option.some (a, p))) complete

(* the pi coordinates alone, deduplicated -- for checking that presuppositions accumulate *)
let presuppositions lxcn sentence =
  let ms = meanings lxcn sentence in
  let seen = Hashtbl.create 8 in
  List.filter_map (fun (_, p) ->
    let k = (try readableLF p with _ -> "?") in
    if Hashtbl.mem seen k then None else (Hashtbl.add seen k (); Stdlib.Option.some p)) ms

let is_trivial_presup = function Top -> true | _ -> false

(* distinct logical forms, compared on printed shape: structural equality on `expression' descends into closures and raises *)
let distinct_logical_forms_of complete =
  let fs = List.map drop_vacuous_opq (logical_forms_of complete) in
  let seen = Hashtbl.create 16 in
  (* digits are stripped so alphabetic variants match; forms differing only in a numeral also collapse, so not for cardinality contrasts *)
  List.filter (fun e ->
    let k = form_key e in
    if Hashtbl.mem seen k then false else (Hashtbl.add seen k (); true)) fs

let distinct_logical_forms lxcn sentence = distinct_logical_forms_of (snd (recognize lxcn (Utilities.lex sentence)))

(* an imperative denotes a property of the addressee, not a truth value (D107): each JusP item's body at a display variable, deduplicated as above *)
let imperatives_of complete =
  let bodies = List.filter_map (fun it ->
    match it.feats, it.sem with
    | [(JusP, Cat)], (Lambda _ as p) when it.presup <> Uncomposed ->
        (match naiveapply p (V "ximpx") with
         | Uncomposed | NoSemantics | Lambda _ -> None
         | b -> Stdlib.Option.some (distribute_coloc b))
    | _ -> None) complete in
  let seen = Hashtbl.create 16 in
  List.filter (fun e ->
    let k = form_key e in
    if Hashtbl.mem seen k then false else (Hashtbl.add seen k (); true)) bodies

(* D278: a question's partition, QC applied to two worlds; counted apart from logical forms so old baselines stay comparable *)
let questions_of complete =
  let bodies = List.filter_map (fun it ->
    match it.feats, it.sem with
    | [(QC, Cat)], (Lambda _ as q) when it.presup <> Uncomposed ->
        (match naiveapply (naiveapply q (V "w1")) (V "w2") with
         | Uncomposed | NoSemantics | Lambda _ -> None
         | b -> Stdlib.Option.some (distribute_coloc b))
    | _ -> None) complete in
  let seen = Hashtbl.create 16 in
  List.filter (fun e ->
    let k = form_key e in
    if Hashtbl.mem seen k then false else (Hashtbl.add seen k (); true)) bodies

let imperatives lxcn sentence = imperatives_of (snd (recognize lxcn (Utilities.lex sentence)))
