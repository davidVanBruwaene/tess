(* the worked example in docs/MODELS.md, run by dune test so the page cannot drift from the code *)
open Tesslib

let lex = Grammars.Grammatical_non_distributivity.english_lexicon

(* a lion's act a causes a relaxing r, in the past, in the actual world *)
let m = { Eval.empty_model with
  Eval.dom = ["l"; "a"; "r"];
  kinds = [("l", Eval.BasicAtom); ("a", Eval.BasicEvent); ("r", Eval.BasicEvent)];
  rels = [ "lion", [["l"]]; "relax", [["r"]]; "Agent", [["a"; "l"]]; "cause", [["a"; "r"]] ];
  times = ["past"; "now"]; subint = [("past", "past"); ("now", "now")]; prec = [("past", "now")];
  now = Some "now"; tau = [("r", "past")];
  worlds = ["w0"]; actual = Some "w0"; wld = [("r", "w0")]; mbase = [("r", ["w0"])] }

(* every free interval variable names the topic interval, here "past" *)
let topics f =
  let s = Tess.readableLF f in
  let rec go i acc = match Str.search_forward (Str.regexp "i_{[0-9]+}") s i with
    | j -> let v = Str.matched_string s in go (j + String.length v) (if List.mem_assoc v acc then acc else (v, "past") :: acc)
    | exception Not_found -> acc in
  go 0 []

let value f = Eval.string_of_tv (Eval.eval m (topics f) f)

(* a reading's value: its presupposition first, which must be 1, then its at-issue content *)
let value2 (f, p) =
  if Recognize.is_trivial_presup p || value p = "1" then value f else "*"

let () =
  let bad = ref 0 in
  let row name got want = if got <> want then incr bad;
    Printf.printf "  %-44s %-6s want %-6s %s\n" name got want (if got = want then "ok" else "**") in
  row "the model is well-formed" (if Eval.well_formed m = [] then "yes" else "no") "yes";
  let vals s = String.concat "," (List.map value2 (Recognize.meanings lex s)) in
  row "the lion relaxed" (vals "the lion relaxed") "1";
  row "the lion did not relax" (vals "the lion did not relax") "0";
  row "the cat relaxed  (no cat: \"the cat\" fails to denote)" (vals "the cat relaxed") "*";
  if !bad > 0 then (Printf.printf "  ** %d ROW(S) WRONG **\n" !bad; exit 1)
