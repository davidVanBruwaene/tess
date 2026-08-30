(* 2026 analysis of the 2011 engine. Nothing under lib/ or grammars/ is touched by this file;
   it only reads them.

   QUESTION. `merge` (lib/tess.ml:866) licenses a merge on FEATURES alone — the semantic value
   is computed first by `function_application` and never inspected, and `function_application`
   returns the vacuous element `Vcs ()` on a type mismatch rather than failing. So a licensed
   merge can carry a vacuous meaning into the derivation. Does the SHIPPED fragment contain such
   a pair, or is the gap merely permitted by the architecture?

   Both gates are computed exactly as `merge` tests them.

   ⚠ SCOPE. This ranges over LEXICON PAIRS, not over derivations the parser builds. Some pairs a
   real parse may never present in that order. The stronger check needs `ndparser`, which is
   absent from the archive (see README, "What is missing"), so the result below is a fact about
   the lexicon and is not a claim about parses.

   NOTE. TESS declares `type gq = All | Some | ...`, which SHADOWS `Option.Some`. Nothing here
   uses `option` for that reason. *)
open Tesslib.Tess
open Grammars.Grammatical_non_distributivity

let word (e : Lxcn.t) = match fst e.Lxcn.syntactic_cat with w :: _ -> w | [] -> "?"
let rec tystr = function
  | E -> "E" | S -> "S" | TF -> "TF" | EMPTY -> "EMPTY"
  | CF (a, b) -> "<" ^ tystr a ^ "," ^ tystr b ^ ">"

(* the syntactic gate: a selector meeting its category, which is all merge checks *)
let licensed l r =
  match snd l.Lxcn.syntactic_cat, snd r.Lxcn.syntactic_cat with
  | (a, Left) :: _, (b, Cat) :: _ | (a, Right) :: _, (b, Cat) :: _ -> a = b
  | _ -> false

(* the semantic gate: function application, which merge computes and never consults *)
let composes l r =
  try function_application l.Lxcn.expression r.Lxcn.expression <> Vcs () with _ -> false

let () =
  let lex = Array.of_list lexicon in
  let n = Array.length lex in
  let lic = ref 0 and gap = ref 0 in
  let shapes = Hashtbl.create 16 and examples = ref [] in
  for i = 0 to n - 1 do
    for j = 0 to n - 1 do
      let l = lex.(i) and r = lex.(j) in
      if licensed l r then begin
        incr lic;
        if not (composes l r) then begin
          incr gap;
          let k = (try tystr (read_type l.Lxcn.expression) with _ -> "?")
                  ^ "  +  " ^ (try tystr (read_type r.Lxcn.expression) with _ -> "?") in
          Hashtbl.replace shapes k (1 + (try Hashtbl.find shapes k with Not_found -> 0));
          if List.length !examples < 4 then examples := (word l, word r) :: !examples
        end
      end
    done
  done;
  Printf.printf "\n  shipped lexicon: %d entries, %d ordered pairs\n" n (n * n);
  Printf.printf "  feature-licensed pairs       : %d\n" !lic;
  Printf.printf "  ...of which the types refuse : %d\n\n" !gap;
  print_endline "  by type shape:";
  Hashtbl.fold (fun k v a -> (v, k) :: a) shapes []
  |> List.sort compare |> List.rev
  |> List.iter (fun (v, k) -> Printf.printf "    %4d   %s\n" v k);
  Printf.printf "\n  examples: %s\n"
    (String.concat ", " (List.rev_map (fun (a, b) -> a ^ " + " ^ b) !examples));
  print_endline "";
  print_endline "  The largest group is <E,TF> + <E,TF>: two one-place predicates, adjective plus";
  print_endline "  noun, which compose by PREDICATE MODIFICATION. The engine has no such rule —";
  print_endline "  merge's semantic branches are function application, function application";
  print_endline "  against a borrowed variable, and two pass-throughs. So the syntax licenses a";
  print_endline "  combination the semantics has no rule for.";
  print_endline ""
