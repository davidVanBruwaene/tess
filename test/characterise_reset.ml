(* CHARACTERISATION TEST. This records what the 2011 code DOES. It does not change it, and it
   PASSES -- an archive's tests exist to pin behaviour, not to assert the behaviour we would
   prefer. If a future reader "tidies" the typo below, this test fails and tells them what they
   changed and why it was left alone.

   THE DEFECT. lib/tess.ml:405 ends `ignore (stage_index 13)' with `;;' rather than `;'. That
   TERMINATES the function body of reset_all_var. The six resets that follow --
   genabstracvar, gensingular, genevent, genpredicate, genplural, genplurevent -- are therefore
   not part of the function at all: they are a top-level expression, evaluated ONCE when the
   module is loaded.

   THE CONSEQUENCE. populate_chart calls reset_all_var () on entry, so it resets the abstraction
   stack and the stage index and nothing else. The variable counters climb across every parse, and
   the same sentence parsed twice yields logical forms differing in their bound variables --
   x_{1} on the first parse, x_{2} on the second.

   WHY IT SURVIVED FIFTEEN YEARS. readableLF does not print a lambda's bound variable, so two
   derivations differing only in variable numbering PRINT IDENTICALLY. Every check that compares
   output passes. The defect is visible only by asking the generators directly, which is what this
   file does.

   It is fixed in the private successor repository. Here it is recorded. *)

open Tesslib.Tess

let () =
  print_endline "\n  CHARACTERISATION: reset_all_var () does not reset the variable counters\n";
  let sample () = reset_all_var (); (gensingular 1, genevent 1, genplural 1) in
  let a = sample () and b = sample () and c = sample () in
  let show (x,y,z) = Printf.sprintf "%-8s %-8s %s" x y z in
  Printf.printf "    reset then generate:  %s\n" (show a);
  Printf.printf "    reset then generate:  %s\n" (show b);
  Printf.printf "    reset then generate:  %s\n" (show c);
  print_endline "";
  if a <> b || b <> c then begin
    print_endline "  ok    the counters CLIMB across resets -- the 2011 behaviour, recorded";
    print_endline "        (cause: `;;' at lib/tess.ml:405 truncates reset_all_var)\n"
  end else begin
    print_endline "  ** THE ARCHIVE'S BEHAVIOUR HAS CHANGED **";
    print_endline "     The counters now reset. Someone has repaired lib/tess.ml:405.";
    print_endline "     That may be right, but it is a CHANGE TO AN ARCHIVED ARTIFACT and";
    print_endline "     should be a deliberate decision, not a tidy-up. See this file's header.\n";
    exit 1
  end
