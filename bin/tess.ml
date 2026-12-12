(* tess: the command-line front door. `tess parse [--json] [--derivation] SENTENCE' *)
open Tesslib

let usage () =
  print_string
    "usage: tess parse [--json] [--derivation] SENTENCE\n\
    \       tess --version\n\n\
     Prints each reading of SENTENCE as its at-issue logical form and its presupposition.\n\
     --json         machine-readable output\n\
     --derivation   also print the derivation tree of the first complete parse\n";
  exit 1

(* renumber variable indices by first occurrence, so alphabetic variants compare equal *)
let canonical s =
  let tbl = Hashtbl.create 16 in
  Str.global_substitute (Str.regexp "_{[0-9]+}")
    (fun s0 -> let k = Str.matched_string s0 in
      match Hashtbl.find_opt tbl k with
      | Some n -> n
      | None -> let n = Printf.sprintf "_{%d}" (Hashtbl.length tbl + 1) in Hashtbl.add tbl k n; n) s

let readable e = try Tess.readableLF e with _ -> "?"

let json_string s =
  let b = Buffer.create (String.length s + 2) in
  Buffer.add_char b '"';
  String.iter (fun c -> match c with
    | '"' -> Buffer.add_string b "\\\"" | '\\' -> Buffer.add_string b "\\\\"
    | '\n' -> Buffer.add_string b "\\n" | '\t' -> Buffer.add_string b "\\t"
    | c when Char.code c < 0x20 -> Buffer.add_string b (Printf.sprintf "\\u%04x" (Char.code c))
    | c -> Buffer.add_char b c) s;
  Buffer.add_char b '"'; Buffer.contents b

let rec show_deriv d (it : Recognize.item) =
  let pad = String.make (2 * d + 2) ' ' in
  match it.Recognize.deriv with
  | Recognize.DLex -> Printf.printf "%sLEX  %s\n" pad (Recognize.chstr it.Recognize.ch)
  | Recognize.DMove (a, _) ->
      Printf.printf "%sMOVE %s\n" pad (Recognize.chstr it.Recognize.ch);
      if d < 12 then show_deriv (d + 1) a
  | Recognize.DMerge (a, b, br) ->
      let bn = match br with
        | Recognize.BComposed -> "compose" | Recognize.BKeepA -> "keep-functor"
        | Recognize.BTrace t -> "trace:" ^ t | Recognize.BMention w -> "mention:" ^ w in
      Printf.printf "%sMERGE[%s] %s\n" pad bn (Recognize.chstr it.Recognize.ch);
      if d < 12 then (show_deriv (d + 1) a; show_deriv (d + 1) b)

let parse ~json ~deriv sentence =
  let lex = Grammars.Grammatical_non_distributivity.english_lexicon in
  let words = List.filter (fun w -> w <> "") (String.split_on_char ' ' sentence) in
  let unknown = List.filter (fun w -> Recognize.entries_for lex w = []) words in
  let complete = if unknown <> [] then [] else snd (Recognize.recognize lex words) in
  let readings =
    if unknown <> [] then [] else
    let seen = Hashtbl.create 8 in
    List.filter_map (fun (a, p) ->
      (* as lf.exe does: an opacity wrapper around name-free content is the identity (D184) *)
      let ra = readable (Tess.drop_vacuous_opq a) and rp = if Recognize.is_trivial_presup p then "" else readable (Tess.drop_vacuous_opq p) in
      let k = canonical ra ^ " | " ^ canonical rp in
      if Hashtbl.mem seen k then None else (Hashtbl.add seen k (); Some (ra, rp)))
      (Recognize.meanings lex sentence) in
  let cats = if complete = [] then [] else List.sort_uniq compare (List.map (fun (it : Recognize.item) -> fst (List.hd it.Recognize.feats)) complete) in
  let status =
    if unknown <> [] then "unknown_words"
    else if readings <> [] then "readings"
    else if List.mem Tess.QC cats then "question"
    else if (try Recognize.imperatives lex sentence <> [] with _ -> false) then "imperative"
    else "no_parse" in
  if json then begin
    let reading (a, p) =
      Printf.sprintf "{\"at_issue\": %s, \"presupposition\": %s}" (json_string a)
        (if p = "" then "null" else json_string p) in
    Printf.printf "{\"sentence\": %s, \"status\": %s, \"unknown_words\": [%s], \"complete_parses\": %d, \"readings\": [%s]}\n"
      (json_string sentence) (json_string status) (String.concat ", " (List.map json_string unknown))
      (List.length complete) (String.concat ", " (List.map reading readings))
  end else begin
    Printf.printf "%s\n" sentence;
    (match status with
     | "unknown_words" -> Printf.printf "  not in the lexicon: %s\n" (String.concat ", " unknown)
     | "question" -> print_endline "  a question: it denotes a partition of worlds, not a truth value"
     | "imperative" -> print_endline "  an imperative: it denotes a property of the addressee, not a truth value"
     | "no_parse" -> print_endline "  every word is known, and no derivation yields a reading: a gap in the grammar"
     | _ ->
       Printf.printf "  %d reading%s\n" (List.length readings) (if List.length readings = 1 then "" else "s");
       List.iteri (fun i (a, p) ->
         Printf.printf "\n  [%d] %s\n" (i + 1) a;
         Printf.printf "      presupposes: %s\n" (if p = "" then "nothing" else p)) readings);
    if deriv && complete <> [] then begin
      print_endline "\n  derivation of the first complete parse (functor first, then argument):";
      show_deriv 1 (List.hd complete)
    end
  end;
  if status = "unknown_words" then 2 else if status = "no_parse" then 3 else 0

let () =
  match List.tl (Array.to_list Sys.argv) with
  | ["--version"] -> print_endline ("tess " ^ Version.v)
  | "parse" :: rest ->
    let json = List.mem "--json" rest and deriv = List.mem "--derivation" rest in
    let words = List.filter (fun a -> a <> "--json" && a <> "--derivation") rest in
    if words = [] then usage ();
    exit (parse ~json ~deriv (String.concat " " words))
  | _ -> usage ()
