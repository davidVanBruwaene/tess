(* Correctness checks for the 4.01 -> 5.x migration, plus characterisation tests that pin
   the engine's ACTUAL behaviour rather than what its datatypes suggest.

   The only semantically risky migration was `implode`, rewritten from the removed
   String.create/String.set onto Bytes. Everything else was a rename. *)
open Tesslib.Utilities
open Tesslib.Tess

let fails = ref 0
let check name cond =
  if cond then Printf.printf "  ok    %s\n" name
  else (incr fails; Printf.printf "  FAIL  %s\n" name)

let () =
  print_endline "explode / implode  (the one rewritten function):";
  List.iter (fun s -> check (Printf.sprintf "round-trip %S" s) (implode (explode s) = s))
    [""; "a"; "gather"; "all boys admire cats"; "x_1 <= y"];
  check "explode length"   (List.length (explode "abcd") = 4);
  check "implode of chars" (implode ['t';'e';'s';'s'] = "tess");

  print_endline "semantic types:";
  check "E <> TF"          (E <> TF);
  check "CF is structural" (CF (E, TF) = CF (E, TF));
  check "CF discriminates" (CF (E, TF) <> CF (TF, E));

  print_endline "read_type  (characterisation -- see README 'Type discipline'):";
  (* Variables are typed by a PREFIX CONVENTION on their name, not by a signature. *)
  check "V \"s1\" is S (name starts with 's')" (read_type (V "s1") = S);
  check "V \"x\"  is E"                        (read_type (V "x")  = E);
  check "V \"\"   is E"                        (read_type (V "")   = E);
  (* Everything unmatched falls through to TF -- INCLUDING PROPER NAMES. *)
  check "Name falls through to TF"             (read_type (Name "john") = TF);
  check "relation term is TF"                  (read_type (T ("sleep", [V "x"])) = TF);
  check "Vcs is EMPTY"                         (read_type (Vcs ()) = EMPTY);
  (* Lambdas are typed properly, by their annotation and their body. *)
  check "Lambda (E,_) is CF (E, TF)"
    (read_type (Lambda (E, fun x -> T ("sleep", [x]))) = CF (E, TF));

  print_endline "type-driven composition:";
  let pred = Lambda (E, fun x -> T ("sleep", [x])) in
  (* FA fires when the argument's type matches the lambda's domain. A variable does; a Name
     does not, because a Name reads as TF. *)
  check "FA fires on a type-matching argument"
    (function_application pred (V "x") = T ("sleep", [V "x"]));
  check "FA declines on a mismatched argument"
    (function_application pred (Lambda (TF, fun x -> x)) = Vcs ());
  (* NOTE: `expression` carries a function in `Lambda`, so structural equality RAISES on any
     expression containing one. Compare by pattern, never with (=). *)
  check "Vcs is the identity of composition"
    (match function_application pred (Vcs ()) with Lambda (E, _) -> true | _ -> false);
  check "comparing a Lambda with (=) raises, as documented"
    (try ignore (pred = pred); false
     with Invalid_argument _ -> true);

  Printf.printf "\n%s\n"
    (if !fails = 0 then "ALL CHECKS PASSED" else Printf.sprintf "%d CHECK(S) FAILED" !fails);
  if !fails > 0 then exit 1
