(* v0.6: the Vcs/Uncomposed split, and the behaviour it was made to fix. *)
open Tesslib.Tess
let fails = ref 0
let check n c = if c then Printf.printf "  ok    %s\n" n
                else (incr fails; Printf.printf "  FAIL  %s\n" n)

let () =
  let pred  = Lambda (E, fun x -> T ("sleep", [x])) in   (* <E,TF> *)
  (* v0.6 NOTE: this was originally another <E,TF>, chosen because two one-place predicates
     could not compose. PREDICATE MODIFICATION now composes them, so that pair no longer
     witnesses failure. A DIFFERENT DOMAIN does: neither FA nor PM applies across E and S. *)
  let pred2 = Lambda (S, fun s -> T ("rain",  [s])) in   (* <S,TF> -- no rule reaches it *)
  let ind   = V "x" in                                    (* E *)

  print_endline "\n  vacuity keeps its designed role:";
  check "Vcs is still the identity of composition (left)"
    (match function_application (Vcs ()) ind with V "x" -> true | _ -> false);
  check "Vcs is still the identity of composition (right)"
    (match function_application ind (Vcs ()) with V "x" -> true | _ -> false);
  check "read_type (Vcs ()) is still EMPTY" (read_type (Vcs ()) = EMPTY);

  print_endline "\n  but a composition FAILURE is now a different thing:";
  check "predicates over different domains do not compose"
    (function_application pred pred2 = Uncomposed);
  check "and the result is NOT Vcs"
    (function_application pred pred2 <> Vcs ());
  check "it prints distinctly"
    (readableLF (function_application pred pred2) = "!!!UNCOMPOSED!!!");

  print_endline "\n  and — the defect this split exists to remove — failure PROPAGATES:";
  (* under v0.5 the failure became Vcs (), and Vcs is the identity, so a later merge
     absorbed it and the derivation carried on as though nothing had gone wrong *)
  let failed = function_application pred pred2 in
  check "a failure absorbed into a later merge stays a failure"
    (function_application failed ind = Uncomposed);
  check "...and does not silently become the other operand"
    (function_application failed ind <> ind);
  check "propagation works on the left too"
    (function_application ind failed = Uncomposed);

  ()

(* v0.6: predicate modification *)
let () =
  print_endline "  predicate modification:";
  let grey = Lambda (E, fun x -> T ("grey", [x])) in
  let cat  = Lambda (E, fun x -> T ("cat",  [x])) in
  let r = compose grey cat in
  check "two one-place predicates now compose" (r <> Uncomposed);
  check "the result is still a one-place predicate" (read_type r = CF (E, TF));
  check "and it is their conjunction"
    (match naiveapply r (V "x") with
     | Conj (T ("grey",[V "x"]), T ("cat",[V "x"])) -> true | _ -> false);
  check "it saturates"
    (match naiveapply r (Name "daisy") with
     | Conj (T ("grey",[Name "daisy"]), T ("cat",[Name "daisy"])) -> true | _ -> false);
  (* PM must NOT fire where FA can: a functor and its argument still apply *)
  let pred = Lambda (E, fun x -> T ("sleep", [x])) in
  check "FA still takes precedence over PM"
    (compose pred (V "x") = T ("sleep", [V "x"]));
  (* and PM must not fire on mismatched domains *)
  let sitpred = Lambda (S, fun s -> T ("rain", [s])) in
  check "PM does not fire across different domains"
    (compose grey sitpred = Uncomposed);
  Printf.printf "\n  %s\n\n"
    (if !fails = 0 then "ALL CHECKS PASSED" else Printf.sprintf "%d FAILED" !fails);
  if !fails > 0 then exit 1

(* v0.6: the grammar's designed vacuous element must actually be vacuous. *)
let () =
  print_endline "  the designed empty category:";
  let eemp = Vcs () in   (* what myvacuous now yields *)
  let pred = Lambda (E, fun x -> T ("sleep", [x])) in
  check "an empty category types as EMPTY" (read_type eemp = EMPTY);
  check "and is transparent to composition"
    (match function_application eemp pred with Lambda (E,_) -> true | _ -> false);
  check "not blocking it"
    (function_application eemp pred <> Uncomposed);
  ()

(* v0.6: predicate modification *)
let () =
  print_endline "  predicate modification:";
  let grey = Lambda (E, fun x -> T ("grey", [x])) in
  let cat  = Lambda (E, fun x -> T ("cat",  [x])) in
  let r = compose grey cat in
  check "two one-place predicates now compose" (r <> Uncomposed);
  check "the result is still a one-place predicate" (read_type r = CF (E, TF));
  check "and it is their conjunction"
    (match naiveapply r (V "x") with
     | Conj (T ("grey",[V "x"]), T ("cat",[V "x"])) -> true | _ -> false);
  check "it saturates"
    (match naiveapply r (Name "daisy") with
     | Conj (T ("grey",[Name "daisy"]), T ("cat",[Name "daisy"])) -> true | _ -> false);
  (* PM must NOT fire where FA can: a functor and its argument still apply *)
  let pred = Lambda (E, fun x -> T ("sleep", [x])) in
  check "FA still takes precedence over PM"
    (compose pred (V "x") = T ("sleep", [V "x"]));
  (* and PM must not fire on mismatched domains *)
  let sitpred = Lambda (S, fun s -> T ("rain", [s])) in
  check "PM does not fire across different domains"
    (compose grey sitpred = Uncomposed);
  Printf.printf "\n  %s\n\n"
    (if !fails = 0 then "ALL CHECKS PASSED" else Printf.sprintf "%d FAILED" !fails);
  if !fails > 0 then exit 1

(* v0.6: NoSemantics — an absence of computation, distinct from an empty meaning *)
let () =
  print_endline "  no-semantics (the syntax-only family):";
  let pred = Lambda (E, fun x -> T ("sleep", [x])) in
  check "NoSemantics is not Vcs"            (NoSemantics <> Vcs ());
  check "nor Uncomposed"                    (NoSemantics <> Uncomposed);
  check "it does NOT act as an identity"    (compose NoSemantics pred = NoSemantics);
  check "...unlike Vcs, which does"
    (match compose (Vcs ()) pred with Lambda (E,_) -> true | _ -> false);
  check "it prints distinctly"              (readableLF NoSemantics = "!!!NO-SEMANTICS!!!");
  check "and propagates on the right too"   (compose pred NoSemantics = NoSemantics);
  Printf.printf "\n  %s\n\n"
    (if !fails = 0 then "ALL CHECKS PASSED" else Printf.sprintf "%d FAILED" !fails);
  if !fails > 0 then exit 1

(* v0.6: plural types, and the entry they make expressible *)
let () =
  print_endline "  plural types:";
  check "PE is not E"                    (PE <> E);
  check "PS is not S"                    (PS <> S);
  check "a plural variable types plural" (read_type (PV "xx") = PE);
  check "eventive plurals by prefix"     (read_type (PV "see") = PS);
  check "singulars unchanged"            (read_type (V "x") = E);
  check "...and were TF before"          (read_type (PV "xx") <> TF);
  (* Voice*: \xx \ee. Forall x (x <= xx <-> Exists e (e <= ee & agent(e)=x)) *)
  let voice_star =
    Lambda (PE, fun xx -> Lambda (PS, fun ee ->
      Un (V "x", Bicond (AtPlurPart (V "x", xx),
        Ex (V "se", Conj (AtPlurPart (V "se", ee), T ("agent", [V "se"; V "x"]))))))) in
  check "Voice* types as <E,<V,t>>"      (read_type voice_star = CF (PE, CF (PS, TF)));
  check "and is not <e,<v,t>>"           (read_type voice_star <> CF (E, CF (S, TF)));
  Printf.printf "\n  %s\n\n"
    (if !fails = 0 then "ALL CHECKS PASSED" else Printf.sprintf "%d FAILED" !fails);
  if !fails > 0 then exit 1

(* v0.6: the volume's composition path for plural subjects, end to end at the semantic level *)
let () =
  print_endline "  directly-referential definite plural feeding Voice*:";
  let noun = Lambda (E, fun x -> T ("boy", [x])) in
  (* the^{pl} : <<e,t>,E> -- predicate to PLURALITY, not to a quantifier *)
  let thepl = Lambda (CF (E,TF), fun _ -> PV "xx") in
  let dp = compose thepl noun in
  check "the-plural + noun is a PLURALITY" (read_type dp = PE);
  check "...not a generalised quantifier"  (read_type dp <> CF (CF (E,TF), TF));
  let vstar =
    Lambda (PE, fun xx -> Lambda (PS, fun ee ->
      Un (V "x", Bicond (AtPlurPart (V "x", xx),
        Ex (V "se", Conj (AtPlurPart (V "se", ee), T ("agent", [V "se"; V "x"]))))))) in
  let applied = compose vstar dp in
  check "Voice* takes it"                  (applied <> Uncomposed);
  check "yielding a property of plural events" (read_type applied = CF (PS, TF));
  (* and the volume's own result: a QUANTIFIER DP must still fail *)
  let quant = Lambda (CF (E,TF), fun _ -> Lambda (CF (E,TF), fun _ -> T ("q", []))) in
  let qdp = compose quant noun in
  check "a quantifier DP still refuses Voice*  (quantifiers are outside the referential fragment)"
    (compose vstar qdp = Uncomposed);
  Printf.printf "\n  %s\n\n"
    (if !fails = 0 then "ALL CHECKS PASSED" else Printf.sprintf "%d FAILED" !fails);
  if !fails > 0 then exit 1
