(* A worked composition, end to end at the library level.

   This is the level the surviving code supports: build logical forms, compose them under the
   type discipline, print them. The sentence-in / LF-out pipeline needs `ndparser` and
   `ndinterpreter`, which are absent from the archive -- see README, "What is missing". *)
open Tesslib.Tess

let show label lf =
  Printf.printf "  %-34s %s\n" label (readableLF lf)

let () =
  print_endline "\nTESS — type-driven composition, worked through\n";

  (* ---- 1. atoms, and the types the engine assigns them ------------------------- *)
  let x = V "x" and s = V "s1" in
  Printf.printf "  read_type (V \"x\")  = %s   (individual)\n"
    (match read_type x with E -> "E" | S -> "S" | TF -> "TF" | EMPTY -> "EMPTY" | _ -> "CF");
  Printf.printf "  read_type (V \"s1\") = %s   (situation — decided by the name's first letter)\n"
    (match read_type s with E -> "E" | S -> "S" | TF -> "TF" | EMPTY -> "EMPTY" | _ -> "CF");

  (* ---- 2. a one-place predicate: λx. gather(x) ---------------------------------- *)
  let gather = Lambda (E, fun v -> T ("gather", [v])) in
  print_endline "\n  a lexical entry as a typed lambda:";
  Printf.printf "  %-34s <E,TF>\n" "[[gather]] = \\x. gather(x)";

  (* ---- 3. function application, which fires only when the types line up --------- *)
  print_endline "\n  composition:";
  show "[[gather]](x)"        (function_application gather x);
  show "[[gather]](s1) — mismatch" (function_application gather s);

  (* ---- 4. the plural and mereological constructors the LF language carries ------ *)
  let xx = PV "xx" and yy = PV "yy" in
  print_endline "\n  plural / mereological logical forms:";
  show "a plurality"          xx;
  show "sum"                  (Plus (xx, yy));
  show "fusion"               (Fu xx);
  show "mereological part"    (Part (x, xx));
  show "atomic plural part"   (AtPlurPart (x, xx));
  show "collective predication" (T ("gather", [xx]));

  (* ---- 5. a distributive/collective contrast, written out ----------------------- *)
  print_endline "\n  the contrast the grammar fragment is about:";
  show "collective  gather(xx)"  (T ("gather", [xx]));
  show "distributive \\x in xx. sleep(x)"
    (Un (AtPlurPart (x, xx), T ("sleep", [x])));

  print_endline "\n  Note: Fu, Part and AtPlurPart are LF constructors with a printer and a";
  print_endline "  traversal and NO interpretation. The system emits them and stays neutral on";
  print_endline "  whether sums exist. See README, \"Relation to later work\".\n"
