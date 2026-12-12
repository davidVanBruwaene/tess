(* model-theoretic evaluator for TESS logical forms: trivalent {1, 0, star} with Strong Kleene compounds, so an uninterpreted predicate is star, not false *)

type tv = T1 | T0 | Tstar

let neg = function T1 -> T0 | T0 -> T1 | Tstar -> Tstar
let conj a b = match a, b with T0,_ | _,T0 -> T0 | T1,T1 -> T1 | _ -> Tstar
let disj a b = match a, b with T1,_ | _,T1 -> T1 | T0,T0 -> T0 | _ -> Tstar
let impl a b = disj (neg a) b
(* opt-in: stop at a deciding value. Exact under Strong Kleene, but a refusal in a skipped operand is not raised *)
let short_circuit = Sys.getenv_opt "TESS_EVAL_SHORT" = Some "1"
let conj_l a fb = if short_circuit && a = T0 then T0 else conj a (fb ())
let disj_l a fb = if short_circuit && a = T1 then T1 else disj a (fb ())
let impl_l a fb = if short_circuit && a = T0 then T1 else impl a (fb ())
let ex_over xs f = if short_circuit then
    let rec go acc = function [] -> acc | x :: r -> let v = disj acc (f x) in if v = T1 then T1 else go v r in go T0 xs
  else List.fold_left (fun a x -> disj a (f x)) T0 xs
let un_over xs f = if short_circuit then
    let rec go acc = function [] -> acc | x :: r -> let v = conj acc (f x) in if v = T0 then T0 else go v r in go T1 xs
  else List.fold_left (fun a x -> conj a (f x)) T1 xs
let bicond a b = match a, b with
  | Tstar,_ | _,Tstar -> Tstar
  | _ -> if a = b then T1 else T0

let string_of_tv = function T1 -> "1" | T0 -> "0" | Tstar -> "*"


type entity = string

(* lexical restrictions on a binary relation (Winter 2007 sec. 3.2); Theta is the set of relations satisfying them *)
type restriction = Sym | Asym | Trans | Acyc | WAcyc | Fun | FunInv

(* model class (i): D is partitioned into basic atoms and group-atoms, Ev into basic and institutional events *)
type ekind = BasicAtom | GroupAtom | BasicEvent | InstEvent

type model = {
  dom   : entity list;
  atoms : (entity * entity list) list;              (* sums -> their atoms, for individuals and events alike; an atom may be omitted *)
  rels  : (string * entity list list) list;         (* relation -> tuples that hold *)
  funs  : (string * (entity * entity) list) list;   (* partial unary functions, e.g. agent *)
  (* per-relation lexical restrictions; absent means none (Winter's row 1), so maximality forces Strong Reciprocity *)
  restrictions : (string * restriction list) list;
  (* model class (i)'s partition; may be empty, which is reported as unchecked, not passed *)
  kinds : (entity * ekind) list;
  (* temporal structure after Van Bruwaene 2006, The Structure of the Present: intervals are primitive, not point-sets; tau is a graph atom, so its functionality is a checked condition *)
  times  : entity list;                    (* the intervals, primitive *)
  subint : (entity * entity) list;         (* (i,j): i is a subinterval of j. Reflexive order. *)
  prec   : (entity * entity) list;         (* (i,j): i wholly precedes j. Strict order. *)
  tau    : (entity * entity) list;         (* (e,i): the temporal trace of e, partial *)
  now    : entity option;                  (* the utterance interval, if the model fixes one. *)
  actual : entity option;                  (* D113: the world a free `wactual' denotes, if the model fixes one *)
  (* modal structure, event-relative (Hacquard 2010), beyond the model class; empty means not about modality. No ordering source, so no graded modality or flavours. *)
  worlds : entity list;                    (* the world domain; [] = not about modality *)
  mbase  : (entity * entity list) list;    (* Hacquard's f(e): event -> its modal base *)
  wld    : (entity * entity) list;         (* W(e,w): the world of an eventuality, as `tau' is its time *)
  (* desire (D8): von Fintel 1999's two backgrounds, keyed to the attitude event; neither is realistic, and `check_modal' ignores them *)
  dox    : (entity * entity list) list;    (* DOX*(e): the attitude event's doxastic alternatives *)
  bul    : (entity * entity list list) list; (* its bouletic ordering source: propositions as world sets *)
  (* centred alternatives (Lewis 1979): world-individual pairs, not a function, so one world can hold two centres *)
  cpt    : (entity * (entity * entity) list) list;
  degs   : entity list;                    (* the degree domain; [] = not about degrees *)
  dless  : (entity * entity) list;         (* strict order on degrees: (a,b) iff a < b *)
  meas   : ((string * entity) * entity) list; (* the measure function: (scale,x) -> x's degree on it *)
  stnd   : (string * entity) list;         (* the contextual standard per scale, for the positive form *)
  (* D178: Agree(w,w',i), worlds as histories that agree through interval i (Thomason's T x W); [] = no branching declared *)
  agree  : (entity * entity * entity) list;
  (* D180: Choice(x,w,w',i), agent x's choice at the moment <w,i> puts w' in w's cell (Belnap, Perloff and Xu); [] = no agency declared *)
  choice : (entity * entity * entity * entity) list;
  (* D184: what a name refers to, where the model says; absent, a name denotes its own string *)
  refs   : (string * entity) list;
  (* D184: Acq(s,w,n,y), Lewis's acquaintance: in s's alternative w the holder is acquainted with y under the name n *)
  acq    : (entity * entity * entity * entity) list;
}

(* build models as `{ empty_model with ... }' so a new field touches no literal; empty fields mean not about time, modality or degrees *)
let empty_model = {
  dom = []; atoms = []; rels = []; funs = []; restrictions = []; kinds = [];
  times = []; subint = []; prec = []; tau = []; now = None; actual = None;
  worlds = []; mbase = []; wld = []; dox = []; bul = []; cpt = [];
  degs = []; dless = []; meas = []; stnd = []; agree = []; choice = []; refs = []; acq = [] }

let atoms_of m e = match List.assoc_opt e m.atoms with Some l -> l | None -> [e]

(* well-formedness per the model class (docs/MODELS.md): each check names its clause, and clauses that cannot be checked are reported, not omitted *)

type defect = { clause : string; detail : string }

let sorted_atoms m e = List.sort compare (atoms_of m e)

(* model class (ii): pluralities are extensional, so two distinct entities with the same atoms violate it *)
let check_extensional m =
  List.concat_map (fun a ->
    List.filter_map (fun b ->
      if a < b && sorted_atoms m a = sorted_atoms m b
      then Some { clause = "model class (ii) extensionality";
                  detail = Printf.sprintf "`%s' and `%s' have the same members but are distinct" a b }
      else None) m.dom) m.dom

(* model class (iv): cumulativity and non-reflexivity of cause *)
let check_cause m =
  let c = match List.assoc_opt "cause" m.rels with Some t -> t | None -> [] in
  let pairs = List.filter_map (function [x;y] -> Some (x,y) | _ -> None) c in
  let nonrefl = List.filter_map (fun (ee,e) ->
    if List.mem e (atoms_of m ee) || ee = e
    then Some { clause = "model class (iv) non-reflexivity";
                detail = Printf.sprintf "cause(%s,%s) with %s among %s's parts" ee e e ee }
    else None) pairs in
  let cumul = List.concat_map (fun (ee,e1) ->
    List.filter_map (fun (ee2,e2) ->
      if e1 <> e2 || ee >= ee2 then None else
      let union = List.sort_uniq compare (atoms_of m ee @ atoms_of m ee2) in
      match List.find_opt (fun d -> sorted_atoms m d = union) m.dom with
      | None -> Some { clause = "model class (iv) cumulativity";
                       detail = Printf.sprintf
                         "cause(%s,%s) and cause(%s,%s), but the union plurality is not in the domain"
                         ee e1 ee2 e2 }
      | Some u ->
        if List.mem [u;e1] c then None
        else Some { clause = "model class (iv) cumulativity";
                    detail = Printf.sprintf "cause(%s,%s) and cause(%s,%s) but not cause(%s,%s)"
                      ee e1 ee2 e2 u e1 }) pairs) pairs in
  nonrefl @ cumul

(* model class (v): Theta's members are partial functions on Ev, so two values for one event violate it *)
let theta_names = ["patient"; "theme"; "goal"; "Time"; "recipient"]

let check_theta m =
  List.concat_map (fun n ->
    match List.assoc_opt n m.rels with
    | None -> []
    | Some tuples ->
      let ps = List.filter_map (function [e;x] -> Some (e,x) | _ -> None) tuples in
      List.concat_map (fun (e,x) ->
        List.filter_map (fun (e2,y) ->
          if e = e2 && x < y
          then Some { clause = "model class (v) single-valuedness";
                      detail = Printf.sprintf "%s(%s,%s) and %s(%s,%s): two values for one event"
                        n e x n e2 y }
          else None) ps) ps) theta_names

(* (A1), agent(e) = x: an event has at most one agent, read off the agent function and the Agent relation *)
let check_one_agent m =
  let fn = match List.assoc_opt "agent" m.funs with Some g -> g | None -> [] in
  let rel = match List.assoc_opt "Agent" m.rels with
    | Some ts -> List.filter_map (function [e; x] -> Some (e, x) | _ -> None) ts | None -> [] in
  let pairs = List.sort_uniq compare (fn @ rel) in
  List.sort_uniq compare (List.filter_map (fun (e, x) ->
    match List.find_opt (fun (e2, y) -> e2 = e && y <> x) pairs with
    | Some (_, y) when x < y ->
      Some { clause = "(A1) one agent per event";
             detail = Printf.sprintf "%s has two agents, %s and %s" e x y }
    | _ -> None) pairs)

(* model class (i): the partition must be total over the domain and assign one kind to each *)
let check_partition m =
  if m.kinds = [] then [] else
  (* a sum is a plurality, not an object of D (model class (ii)), so the partition does not classify it *)
  List.filter_map (fun e ->
    if List.length (atoms_of m e) > 1 then None else
    match List.filter (fun (x,_) -> x = e) m.kinds with
    | [] -> Some { clause = "model class (i) partition";
                   detail = Printf.sprintf "`%s' is in the domain and unclassified" e }
    | [_] -> None
    | l -> Some { clause = "model class (i) partition";
                  detail = Printf.sprintf "`%s' has %d kinds; the partition assigns one"
                    e (List.length l) }) m.dom

(* model class (iii): a basic event's agent is a basic atom, and only institutional events take group-atoms *)
let check_agent_layering m =
  if m.kinds = [] then [] else
  (* the agent function and the Agent relation the parser's forms use are one role *)
  let fn = match List.assoc_opt "agent" m.funs with Some g -> g | None -> [] in
  let rel = match List.assoc_opt "Agent" m.rels with
    | Some ts -> List.filter_map (function [e; x] -> Some (e, x) | _ -> None) ts | None -> [] in
  let g = fn @ rel in
    List.filter_map (fun (e, x) ->
      match List.assoc_opt e m.kinds, List.assoc_opt x m.kinds with
      | Some BasicEvent, Some GroupAtom ->
        Some { clause = "model class (iii) layering";
               detail = Printf.sprintf "agent(%s)=%s: a BASIC event with a GROUP-atom agent" e x }
      | Some InstEvent, Some BasicAtom ->
        Some { clause = "model class (iii) layering";
               detail = Printf.sprintf
                 "agent(%s)=%s: an INSTITUTIONAL event with a basic-atom agent" e x }
      | _ -> None) g

let unchecked_clauses m =
  (if m.kinds = [] then
     [ "model class (i) partition -- THIS MODEL DECLARES NO KINDS, so (i) and (iii) are unchecked" ]
   else []) @
  [ "model class (ii) Comprehension -- not checked; comprehension_closure mints the sums" ]

(* temporal conditions: tau functional and into `times', subinterval a partial order, precedence a strict order; a finite model's minimal intervals are not a commitment to atomism *)
let check_temporal m =
  let err c d = { clause = c; detail = d } in
  let subint_of i = List.filter_map (fun (a,b) -> if b = i then Some a else None) m.subint in
  ignore subint_of;
  (* tau is a graph atom, so its functionality is a condition *)
  let tau_multi =
    List.filter_map (fun e ->
      match List.filter (fun (x,_) -> x = e) m.tau with
      | _ :: _ :: _ as l ->
        Some (err "v0.7 tau functionality"
                (Printf.sprintf "`%s' has %d temporal traces; tau is a partial FUNCTION written as                                  a graph atom, so at most one" e (List.length l)))
      | _ -> None)
      (List.sort_uniq compare (List.map fst m.tau)) in
  (* every trace must land in `times', or the interval is not in the model at all *)
  let tau_range =
    List.filter_map (fun (e,i) ->
      if List.mem i m.times then None
      else Some (err "v0.7 tau range"
                   (Printf.sprintf "`%s' traces to `%s', which is not among the intervals" e i)))
      m.tau in
  (* subinterval is a partial order: reflexive on times, transitive, antisymmetric *)
  let sub_refl = List.filter_map (fun i ->
      if List.mem (i,i) m.subint then None
      else Some (err "v0.7 subinterval reflexivity"
                   (Printf.sprintf "`%s' is not recorded as a subinterval of itself" i))) m.times in
  let sub_trans = List.concat_map (fun (a,b) ->
      List.filter_map (fun (c,d) ->
        if b = c && not (List.mem (a,d) m.subint)
        then Some (err "v0.7 subinterval transitivity"
                     (Printf.sprintf "`%s' <= `%s' <= `%s' but not `%s' <= `%s'" a b d a d))
        else None) m.subint) m.subint in
  let sub_antisym = List.filter_map (fun (a,b) ->
      if a <> b && List.mem (b,a) m.subint
      then Some (err "v0.7 subinterval antisymmetry"
                   (Printf.sprintf "`%s' and `%s' are subintervals of each other but distinct" a b))
      else None) m.subint in
  (* precedence is a strict order; irreflexivity follows from asymmetry but is checked too, for pairs the proof never reaches *)
  let prec_irrefl = List.filter_map (fun (a,b) ->
      if a = b then Some (err "v0.7 precedence irreflexivity"
                            (Printf.sprintf "`%s' precedes itself" a)) else None) m.prec in
  let prec_asym = List.filter_map (fun (a,b) ->
      if List.mem (b,a) m.prec
      then Some (err "v0.7 precedence asymmetry"
                   (Printf.sprintf "`%s' and `%s' each precede the other" a b))
      else None) m.prec in
  let prec_trans = List.concat_map (fun (a,b) ->
      List.filter_map (fun (c,d) ->
        if b = c && not (List.mem (a,d) m.prec)
        then Some (err "v0.7 precedence transitivity"
                     (Printf.sprintf "`%s' < `%s' < `%s' but not `%s' < `%s'" a b d a d))
        else None) m.prec) m.prec in
  let prec_range = List.filter_map (fun (a,b) ->
      if List.mem a m.times && List.mem b m.times then None
      else Some (err "v0.7 precedence range"
                   (Printf.sprintf "`%s' < `%s' relates something that is not an interval" a b)))
      m.prec in
  let now_in = match m.now with
    | Some n when not (List.mem n m.times) ->
      [ err "v0.7 now" (Printf.sprintf "the utterance interval `%s' is not among the intervals" n) ]
    | _ -> [] in
  tau_multi @ tau_range @ sub_refl @ sub_trans @ sub_antisym
  @ prec_irrefl @ prec_asym @ prec_trans @ prec_range @ now_in

(* model class (i): an entity with no atoms is outside the model class, and every universal over its atoms would be vacuously true *)
let check_atomicity m =
  List.filter_map (fun (e, ats) ->
    if ats = [] then
      Some { clause = "model class (i) atomicity";
             detail = Printf.sprintf
               "`%s' is declared with NO atoms, so every `Un x (AtPlurPart(x,%s) -> ...)' is \
                vacuously true -- including of predicates false of it. Mass terms belong in the \
                fragment (category Nmass), not in the model as atomless entities." e e }
    else None) m.atoms

(* D7, realism: an event's modal base contains its own world, and an event with a run time lies in a world and has a modal base; skipped when no worlds are declared *)
let check_modal m =
  if m.worlds = [] then [] else
  let err c d = { clause = c; detail = d } in
  let wld_range = List.filter_map (fun (e,w) ->
      if List.mem w m.worlds then None
      else Some (err "v0.8 world range"
                   (Printf.sprintf "`%s' lies in `%s', which is not among the worlds" e w))) m.wld in
  let base_range = List.concat_map (fun (e, ws) -> List.filter_map (fun w ->
      if List.mem w m.worlds then None
      else Some (err "v0.8 modal-base range"
                   (Printf.sprintf "the modal base of `%s' contains `%s', not among the worlds" e w))) ws)
      m.mbase in
  let located = List.sort_uniq compare (List.map fst m.tau) in
  (* D158: a tensed clause now locates its event at the world of evaluation, so an event with a run time may lie outside the actual world *)
  let actuality = match m.actual with
    | None -> []
    | Some a ->
        (if List.mem a m.worlds then [] else [err "v0.8 actual world range" (Printf.sprintf "the actual world `%s' is not among the worlds" a)]) in
  let anchoring = List.concat_map (fun e ->
      let ws = List.filter_map (fun (x,w) -> if x = e then Some w else None) m.wld in
      (if ws = [] then
         [err "v0.8 world location"
            (Printf.sprintf "`%s' has a run time but lies in no world: tense counts it, no modal sees it" e)]
       else [])
      @ (match List.assoc_opt e m.mbase with
         | None -> [err "v0.8 modal anchoring"
                      (Printf.sprintf "`%s' has a run time but no modal base, so a modal keyed to it is *" e)]
         | Some b -> List.filter_map (fun w ->
             if List.mem w b then None
             else Some (err "v0.8 modal realism"
                          (Printf.sprintf "`%s' lies in `%s' but its modal base excludes it" e w))) ws))
      located in
  (* centring range conditions only: an attitude event may leave some of its alternatives uncentred *)
  let cpt_range = List.concat_map (fun (e, ps) -> List.concat_map (fun (w, x) ->
      (if List.mem w m.worlds then []
       else [err "v0.9 centring world range"
               (Printf.sprintf "`%s' is centred at `%s', which is not among the worlds" e w)])
      @ (if List.mem x m.dom then []
         else [err "v0.9 centring domain"
                 (Printf.sprintf "`%s' is centred on `%s', which is not in the domain" e x)])
      @ (match List.assoc_opt e m.dox with
         | Some ws when not (List.mem w ws) ->
             [err "v0.9 centring alternative"
                (Printf.sprintf "`%s' is centred at `%s', which is not among its doxastic alternatives" e w)]
         | _ -> [])) ps) m.cpt in
  wld_range @ base_range @ actuality @ anchoring @ cpt_range

(* D143: where a scale has a standard and the model interprets its positive, P(x) holds exactly when x's degree meets it *)
let check_degrees m =
  let err c d = { clause = c; detail = d } in
  List.concat_map (fun ((sc, x), d) ->
    match List.assoc_opt sc m.stnd, List.assoc_opt sc m.rels with
    | Some st, Some tuples ->
        let pos = List.mem [x] tuples and meets = not (List.mem (d, st) m.dless) in
        if pos = meets then []
        else [err "D143 positive and degree"
                (Printf.sprintf "`%s' measures `%s' on %s against the standard `%s', but %s(%s) is %s"
                   x d sc st sc x (if pos then "true" else "false"))]
    | _ -> []) m.meas

(* D178: per interval an equivalence, inherited by earlier intervals; agreeing worlds share every event that ends by i *)
let check_branch m =
  if m.agree = [] then [] else
  let err c d = { clause = c; detail = d } in
  let ag w w' i = List.mem (w, w', i) m.agree in
  let upto j i = List.mem (j, i) m.prec || List.mem (j, i) m.subint in
  let refl = List.concat_map (fun i -> List.filter_map (fun w ->
      if ag w w i then None else Some (err "D178 agree reflexive" (Printf.sprintf "`%s' does not agree with itself through `%s'" w i)))
      m.worlds) m.times in
  let symm = List.filter_map (fun (w, w', i) ->
      if ag w' w i then None else Some (err "D178 agree symmetric" (Printf.sprintf "%s~%s through %s but not back" w w' i))) m.agree in
  let trans = List.concat_map (fun (w, w', i) -> List.filter_map (fun (v, v', j) ->
      if v <> w' || j <> i || ag w v' i then None
      else Some (err "D178 agree transitive" (Printf.sprintf "%s~%s~%s through %s but not %s~%s" w w' v' i w v'))) m.agree) m.agree in
  let hered = List.concat_map (fun (w, w', i) -> List.filter_map (fun j ->
      if j = i || not (upto j i) || ag w w' j then None
      else Some (err "D178 agree hereditary" (Printf.sprintf "%s~%s through %s but not through the earlier %s" w w' i j))) m.times) m.agree in
  let shared = List.concat_map (fun (w, w', i) -> List.filter_map (fun (e, v) ->
      if v <> w || List.mem (e, w') m.wld then None
      else match List.assoc_opt e m.tau with
        | Some j when upto j i -> Some (err "D178 shared past" (Printf.sprintf "`%s' (run time %s) lies in %s, which agrees with %s through %s, but not in %s" e j w w' i w'))
        | _ -> None) m.wld) m.agree in
  refl @ symm @ trans @ hered @ shared

(* D180: each agent's choice partitions the histories through a moment, refines Agree, divides no undivided pair, and is independent of every other agent's *)
let check_choice m =
  if m.choice = [] then [] else
  let err c d = { clause = c; detail = d } in
  let ch a w w' i = List.mem (a, w, w', i) m.choice and ag w w' i = List.mem (w, w', i) m.agree in
  let agents = List.sort_uniq compare (List.map (fun (a, _, _, _) -> a) m.choice) in
  let hist w i = List.filter (fun v -> ag w v i) m.worlds in
  let per = List.concat_map (fun a -> List.concat_map (fun i -> List.concat_map (fun w ->
      (if ch a w w i then [] else [err "D180 choice reflexive" (Printf.sprintf "%s: %s not in its own cell at %s" a w i)])
      @ List.concat_map (fun v ->
          (if ch a w v i && not (ch a v w i) then [err "D180 choice symmetric" (Printf.sprintf "%s: %s~%s at %s, not back" a w v i)] else [])
          @ (if ch a w v i && not (ag w v i) then [err "D180 choice refines agree" (Printf.sprintf "%s: %s~%s at %s but the histories are not both through it" a w v i)] else [])
          @ (if ag w v i && not (ch a w v i) && List.exists (fun j -> List.mem (i, j) m.prec && ag w v j) m.times
             then [err "D180 no choice between undivided histories" (Printf.sprintf "%s separates %s and %s at %s, which agree later" a w v i)] else [])
          @ List.filter_map (fun u -> if ch a w v i && ch a v u i && not (ch a w u i)
              then Some (err "D180 choice transitive" (Printf.sprintf "%s: %s~%s~%s at %s" a w v u i)) else None) m.worlds) m.worlds)
      m.worlds) m.times) agents in
  let indep = List.concat_map (fun a -> List.concat_map (fun b -> if a >= b then [] else
      List.concat_map (fun i -> List.concat_map (fun w -> let hs = hist w i in
        List.concat_map (fun w1 -> List.filter_map (fun w2 ->
          if List.exists (fun w3 -> ch a w1 w3 i && ch b w2 w3 i) hs then None
          else Some (err "D180 independence of agents" (Printf.sprintf "%s's cell of %s and %s's cell of %s at %s share no history" a w1 b w2 i))) hs) hs)
        m.worlds) m.times) agents) agents in
  List.sort_uniq compare (per @ indep)

(* D188: Lewis similarity, Closer(w, w1, w2): per base world a strict order with the base world strictly closest (centering) *)
let check_closer m =
  match List.assoc_opt "Closer" m.rels with
  | None | Some [] -> []
  | Some ts ->
    let err c d = { clause = c; detail = d } in
    let cl w a b = List.mem [w; a; b] ts in
    let bases = List.sort_uniq compare (List.filter_map (function [w; _; _] -> Some w | _ -> None) ts) in
    List.concat_map (fun w ->
      List.filter_map (fun v -> if v <> w && not (cl w w v) then Some (err "D188 centering" (Printf.sprintf "%s is not closer to itself than %s" w v)) else None) m.worlds
      @ List.filter_map (fun v -> if cl w v v then Some (err "D188 irreflexive" (Printf.sprintf "Closer(%s,%s,%s)" w v v)) else None) m.worlds
      @ List.concat_map (fun a -> List.concat_map (fun b -> List.filter_map (fun c ->
          if cl w a b && cl w b c && not (cl w a c) then Some (err "D188 transitive" (Printf.sprintf "Closer(%s): %s<%s<%s but not %s<%s" w a b c a c)) else None) m.worlds) m.worlds) m.worlds)
      bases

(* D192: factivity (a knower's world is among its Epi worlds) and, where Near is declared, margin for error (Williamson 2000) *)
let check_epi m =
  match List.assoc_opt "Epi" m.rels with
  | None | Some [] -> []
  | Some ts ->
    let err c d = { clause = c; detail = d } in
    let knowers = List.sort_uniq compare (List.filter_map (function [x; _] -> Some x | _ -> None) ts) in
    let near = match List.assoc_opt "Near" m.rels with Some n -> n | None -> [] in
    List.concat_map (fun s ->
      let here = List.filter_map (fun (e, w) -> if e = s then Some w else None) m.wld in
      List.filter_map (fun w -> if List.mem [s; w] ts then None
                         else Some (err "D192 factivity" (Printf.sprintf "%s lies in %s but %s is not among its Epi worlds" s w w))) here
      @ List.concat_map (fun w -> List.filter_map (function
          | [a; v] when a = w && not (List.mem [s; v] ts) ->
              Some (err "D192 margin for error" (Printf.sprintf "%s is near %s, where %s lies, but is not among its Epi worlds" v w s))
          | _ -> None) near) here)
      knowers

(* D196: I-12, constitution not causation across the sort line: no institutional event among a cause's atoms *)
let check_cause_sort m =
  if m.kinds = [] then [] else
  let inst x = List.exists (fun a -> List.assoc_opt a m.kinds = Some InstEvent) (atoms_of m x) in
  match List.assoc_opt "cause" m.rels with
  | None -> []
  | Some ts -> List.filter_map (function
      | [x; y] when inst x || inst y ->
          Some { clause = "D196 I-12 cause is basic"; detail = Printf.sprintf "cause(%s,%s) crosses the sort line" x y }
      | _ -> None) ts

(* D254: a tuple listed under both R and R? would read 1, so the settled and unsettled lists must be disjoint *)
let check_unsettled m =
  List.concat_map (fun (n, ts) ->
    match List.assoc_opt (n ^ "?") m.rels with
    | None -> []
    | Some u -> List.filter_map (fun t -> if List.mem t u then
        Some { clause = "D252 R and R? disjoint"; detail = Printf.sprintf "%s(%s) is both settled and unsettled" n (String.concat "," t) } else None) ts) m.rels

(* D255: a once-only predicate (listed under `Once') has at most one event per patient in any world *)
let check_once m =
  match List.assoc_opt "Once" m.rels with
  | None -> []
  | Some names ->
    let wld e = List.filter_map (fun (e', w) -> if e' = e then Some w else None) m.wld in
    let patient e = List.filter_map (function [e'; y] when e' = e -> Some y | _ -> None) (try List.assoc "patient" m.rels with Not_found -> []) in
    List.concat_map (function
      | [n] ->
        let evs = List.filter_map (function [e] -> Some e | _ -> None) (try List.assoc n m.rels with Not_found -> []) in
        let keyed = List.concat_map (fun e -> List.concat_map (fun w -> List.map (fun y -> ((w, y), e)) (patient e)) (wld e)) evs in
        let keys = List.sort_uniq compare (List.map fst keyed) in
        List.filter_map (fun (w, y) ->
          let es = List.filter (fun (k, _) -> k = (w, y)) keyed in
          if List.length es > 1 then Some { clause = "D255 once-only"; detail = Printf.sprintf "%s has %d events with patient %s in %s" n (List.length es) y w } else None) keys
      | _ -> []) names

(* D255: an event instances at most one case, so a domain of two cases needs two instances *)
let check_one_case m =
  match List.assoc_opt "InCase" m.rels with
  | None -> []
  | Some ts ->
    let evs = List.sort_uniq compare (List.filter_map (function [e; _] -> Some e | _ -> None) ts) in
    List.filter_map (fun e -> let cs = List.filter (function [e'; _] -> e' = e | _ -> false) ts in
      if List.length cs > 1 then Some { clause = "D255 one case per event"; detail = Printf.sprintf "%s lies in %d cases" e (List.length cs) } else None) evs

(* D273: the licence with a time, UparrowAt(g, xx, t): one plurality per atom per time, and a group-atom acts only at a time it is licensed *)
let check_licence_at m =
  match List.assoc_opt "UparrowAt" m.rels with
  | None -> []
  | Some lic ->
    let err c d = { clause = c; detail = d } in
    let fixed g i = List.sort_uniq compare (List.filter_map (function
      | [g'; xx; j] when g' = g && List.mem (i, j) m.subint -> Some (sorted_atoms m xx) | _ -> None) lic) in
    let gs = List.sort_uniq compare (List.filter_map (function [g; _; _] -> Some g | _ -> None) lic) in
    let one = List.concat_map (fun g -> List.filter_map (fun i ->
      if List.length (fixed g i) > 1
      then Some (err "D273 one plurality per atom per time" (Printf.sprintf "%s has %d member pluralities at %s" g (List.length (fixed g i)) i))
      else None) m.times) gs in
    let fn = match List.assoc_opt "agent" m.funs with Some g -> g | None -> [] in
    let agents = List.sort_uniq compare (fn @ match List.assoc_opt "Agent" m.rels with
      | Some ts -> List.filter_map (function [e; x] -> Some (e, x) | _ -> None) ts | None -> []) in
    let acts = List.filter_map (fun (e, g) ->
      match List.assoc_opt e m.kinds, List.assoc_opt g m.kinds, List.assoc_opt e m.tau with
      | Some InstEvent, Some GroupAtom, Some i when fixed g i = [] ->
        Some (err "D273 an act needs its licence then" (Printf.sprintf "agent(%s)=%s at %s, where %s is not licensed" e g i g))
      | _ -> None) agents in
    one @ acts

let well_formed m =
  check_extensional m @ check_cause m @ check_theta m
  @ check_partition m @ check_agent_layering m @ check_temporal m @ check_atomicity m
  @ check_modal m @ check_degrees m @ check_branch m @ check_choice m @ check_closer m @ check_epi m @ check_cause_sort m @ check_one_agent m
  @ check_unsettled m @ check_once m @ check_one_case m @ check_licence_at m

(* RECIP_Theta, Sabato & Winter 2005b Def. 1: R restricted to A, identities ignored, is maximal in Theta; decided by enumerating subsets of A^2 minus the identity *)

let pairs_of a = List.concat_map (fun x -> List.filter_map (fun y ->
  if x = y then None else Some (x,y)) a) a          (* A^2 minus the identity *)

let holds r x y = List.mem (x,y) r

let satisfies a r = function
  | Sym    -> List.for_all (fun (x,y) -> holds r y x) r
  | Asym   -> List.for_all (fun (x,y) -> not (holds r y x)) r
  | Trans  -> List.for_all (fun (x,y) ->
                List.for_all (fun (y',z) -> y <> y' || x = z || holds r x z) r) r
  (* acyclic: no cycle of any length. Reachability by repeated composition never returns home. *)
  | Acyc   ->
      let rec reach seen frontier =
        let nxt = List.concat_map (fun n -> List.filter_map (fun (x,y) ->
          if x = n && not (List.mem y seen) then Some y else None) r) frontier in
        if nxt = [] then seen else reach (seen @ nxt) nxt in
      List.for_all (fun x -> not (List.mem x (reach [] [x]))) a
  (* weakly acyclic: no cycle of length >= 3, so a symmetric relation can qualify (Winter's row 3, `sit alongside') *)
  | WAcyc  ->
      (* depth-first over simple paths: returning to the start after 3 or more edges is a violation, after 2 a permitted two-cycle *)
      let succ x = List.filter_map (fun (u,v) -> if u = x then Some v else None) r in
      let rec walk start path node =
        List.for_all (fun nxt ->
          if nxt = start then List.length path < 3
          else if List.mem nxt path then true          (* a cycle not through `start' *)
          else walk start (path @ [nxt]) nxt) (succ node) in
      List.for_all (fun x -> walk x [x] x) a
  | Fun    -> List.for_all (fun (x,y) ->
                List.for_all (fun (x',y') -> x <> x' || y = y') r) r
  | FunInv -> List.for_all (fun (x,y) ->
                List.for_all (fun (x',y') -> y <> y' || x = x') r) r

let in_theta a rs r = List.for_all (satisfies a r) rs

(* every subset of A^2 minus identity that satisfies the restrictions *)
let theta_on a rs =
  let ps = pairs_of a in
  let rec subsets = function
    | [] -> [[]]
    | x :: t -> let u = subsets t in List.map (fun v -> x :: v) u @ u in
  List.filter (in_theta a rs) (subsets ps)

let subrel p q = List.for_all (fun e -> List.mem e q) p
let same_rel p q = subrel p q && subrel q p

exception BadModel of string

let recip_theta m a relname =
  let rs = match List.assoc_opt relname m.restrictions with Some l -> l | None -> [] in
  let tuples = match List.assoc_opt relname m.rels with Some t -> t | None -> [] in
  (* R restricted to A, identities removed *)
  let r_a = List.filter_map (function
    | [x;y] when x <> y && List.mem x a && List.mem y a -> Some (x,y) | _ -> None) tuples in
  (* Definition 1 presupposes R is in Theta; a relation violating its own restrictions makes the model defective *)
  if not (in_theta a rs r_a) then
    raise (BadModel (relname ^ " violates its own declared restrictions on this plurality"));
  let cands = theta_on a rs in
  if List.for_all (fun r' -> not (subrel r_a r') || same_rel r_a r') cands then T1 else T0

(* minting is exponential: above this many atoms the model is returned unclosed, which callers must report *)
let comprehension_cap = 8

(* closes the model under Comprehension by minting a sum for every sub-plurality of atoms; minted sums enter no relation *)
let comprehension_closure m =
  let ats = List.filter (fun e -> atoms_of m e = [e]) m.dom in
  if List.length ats > comprehension_cap then m else
  let rec subsets = function
    | [] -> [[]]
    | x :: r -> let t = subsets r in List.map (fun u -> x :: u) t @ t in
  let wanted = List.filter (fun l -> List.length l >= 2) (subsets ats) in
  let has w = List.exists (fun e -> List.sort compare (atoms_of m e) = List.sort compare w) m.dom in
  let minted = List.filter_map (fun w ->
    if has w then None else Some ("{" ^ String.concat "+" (List.sort compare w) ^ "}", List.sort compare w))
    wanted in
  { m with dom = m.dom @ List.map fst minted; atoms = m.atoms @ minted }
let subset a b = List.for_all (fun x -> List.mem x b) a

exception Unevaluable of string

(* a free variable makes the formula ill-formed, not undefined: never caught, so it ends in a refusal rather than star *)
exception Malformed of string

(* a partial function's gap is falsity, not star (model class (iii)'s graph reading); star comes only from a partial valuation or a failed presupposition *)
exception NoValue

(* a plurality binds to a sum entity, so plural variables fill argument places like singular ones *)
type assign = (string * entity) list

let look g v = match List.assoc_opt v g with
  | Some e -> e
  | None -> raise (Malformed ("free variable `" ^ v ^ "': nothing binds it and the assignment \
                              does not supply it"))

(* Voice*(xx)(ee) iff every atom of xx is the agent of some atomic part of ee and every atomic part of ee has an agent among xx's atoms; computed, never stipulated *)
let voice_star m xx ee =
  let mems = atoms_of m xx and subs = atoms_of m ee in
  let agent_of e =
    match List.assoc_opt "agent" m.funs with
    | None -> None
    | Some f -> List.assoc_opt e f in
  let each_member_acts =
    List.fold_left (fun acc x ->
      conj acc (List.fold_left (fun a e ->
        disj a (match agent_of e with
                | Some y -> if y = x then T1 else T0
                | None   -> Tstar)) T0 subs)) T1 mems in
  let each_part_by_member =
    List.fold_left (fun acc e ->
      conj acc (match agent_of e with
                | None   -> Tstar
                | Some y -> if List.mem y mems then T1 else T0)) T1 subs in
  conj each_member_acts each_part_by_member

let rec denote m g = function
  | Tess.Name n when List.mem_assoc "__opq_r" g ->
      let r = List.assoc "__opq_r" g and w = List.assoc "__opq_w" g in
      (match List.filter_map (fun (r', w', n', y) -> if r' = r && w' = w && n' = n then Some y else None) m.acq with
       | [y] -> y
       | [] -> raise (Unevaluable ("`" ^ n ^ "' under Opq: the holder is acquainted with nothing under it"))
       | _ -> raise (Unevaluable ("`" ^ n ^ "' under Opq: more than one acquaintance under it")))
  | Tess.Name n -> (match List.assoc_opt n m.refs with Some e -> e | None -> n)
  (* `now' reads the model; a model fixing no utterance interval leaves it undefined (`Unevaluable'), not false (`NoValue') *)
  | Tess.Now ->
      (match m.now with
       | Some n -> n
       | None -> raise (Unevaluable "`now' is undefined: this model fixes no utterance interval"))
  (* D113: a negated clause's world at the root, read off the model as `now' is; an assignment still overrides it *)
  | Tess.V "wactual" when not (List.mem_assoc "wactual" g) ->
      (match m.actual with
       | Some w -> w
       | None -> raise (Unevaluable "`wactual' is undefined: this model fixes no actual world"))
  | Tess.V v | Tess.PV v | Tess.LV v -> look g v
  | Tess.Plus (a, b) ->
      (* the sum of two entities: the entity whose atoms are the union *)
      let want = List.sort_uniq compare (atoms_of m (denote m g a) @ atoms_of m (denote m g b)) in
      (match List.find_opt (fun e -> List.sort_uniq compare (atoms_of m e) = want) m.dom with
       | Some e -> e
       | None -> raise (Unevaluable "sum not in the domain"))
  | Tess.T (f, [a]) when List.mem_assoc f m.funs ->
      (match List.assoc_opt (denote m g a) (List.assoc f m.funs) with
       | Some v -> v
       | None -> raise NoValue)      (* graph reading: the containing atom is false *)
  (* the singleton shift is type-level: an atom is its own singleton, and a sum is refused rather than passed through *)
  | Tess.Sing e ->
      let d = denote m g e in
      if atoms_of m d = [d] then d
      else raise (Unevaluable "singleton shift applied to a non-atom: it is defined on singular \
                               terms, and this one denotes a plurality")

  (* the plural definite: the unique satisfying plurality, so it fails to denote when the model omits the sum *)
  | Tess.PIota (v, phi) ->
      (match List.filter (fun x -> eval m ((v,x)::g) phi = T1) m.dom with
       | [x] -> x
       | []  -> raise (Unevaluable ("`the-pl " ^ v ^ "' fails to denote: no plurality satisfies it"))
       | l   -> raise (Unevaluable (Printf.sprintf
                  "`the-pl %s' fails to denote: %d satisfying pluralities, not one"
                  v (List.length l))))

  (* an interval description ranges over `times', sorted by the `i'-prefix as Ex and Un are *)
  | Tess.Iota (v, phi) when v <> "" && String.get v 0 = 'i' ->
      (match List.filter (fun x -> eval m ((v,x)::g) phi = T1) m.times with
       | [x] -> x
       | []  -> raise (Unevaluable ("`the " ^ v ^ "' fails to denote: no interval satisfies it"))
       | l   -> raise (Unevaluable (Printf.sprintf "`the %s' fails to denote: %d intervals satisfy it, not one"
                                      v (List.length l))))
  (* the unique satisfier; none or several is presupposition failure, star, not falsity *)
  | Tess.Iota (v, phi) ->
      (match List.filter (fun x -> eval m ((v,x)::g) phi = T1) m.dom with
       | [x] -> x
       | []  -> raise (Unevaluable ("`the " ^ v ^ "' fails to denote: nothing satisfies it"))
       | l   -> raise (Unevaluable (Printf.sprintf "`the %s' fails to denote: %d satisfiers, not one"
                                      v (List.length l))))
  | Tess.Uncomposed -> raise (Unevaluable "Uncomposed: composition failed; there is nothing to evaluate")
  | Tess.NoSemantics -> raise (Unevaluable "NoSemantics: no meaning was computed here")
  | e -> raise (Unevaluable ("not a term: " ^ Tess.readableLF e))

and eval m g e = match e with
  (* failure is not falsity: an `Uncomposed' form is refused, never scored 0 *)
  | Tess.Uncomposed -> raise (Unevaluable "Uncomposed: composition failed; there is nothing to evaluate")
  | Tess.NoSemantics -> raise (Unevaluable "NoSemantics: no meaning was computed here")
  | Tess.Vcs () -> raise (Unevaluable "Vcs: vacuous, not a proposition")
  | Tess.Lambda _ -> raise (Unevaluable "open lambda: saturate before evaluating")

  (* a model with no intervals is not about time, so Tau is satisfied; gated on `times = []', not on Tau being absent from `rels' *)
  | Tess.T ("Tau", _) when m.times = [] -> T1
  (* the same escape for Prec, gated on `times = []' and not on `now', so a model with intervals but no utterance interval reaches the real clause *)
  | Tess.T ("Prec", _) when m.times = [] -> T1
  (* degrees: the same escape, gated on `degs = []', not on the atom being absent *)
  | Tess.T ("Meas", _)  when m.degs = [] -> T1
  | Tess.T ("DLess", _) when m.degs = [] -> T1
  | Tess.T ("DStnd", _) when m.degs = [] -> T1
  | Tess.T ("DLeq", _)  when m.degs = [] -> T1
  | Tess.T ("DDiff", _) when m.degs = [] -> T1
  (* Dox(e,w): w is among DOX*(e); Bst(e,w): w is among its best worlds under bul(e), von Fintel 1999 (45); no DOX* is star; no worlds declared is not about modality *)
  | Tess.T (("Dox" | "Bst"), _) when m.worlds = [] -> T1
  | Tess.T ("Dox", [e; w]) ->
      let ev = denote m g e and wd = denote m g w in
      (match List.assoc_opt ev m.dox with
       | Some ws -> if List.mem wd ws then T1 else T0
       | None -> Tstar)
  | Tess.T ("Bst", [e; w]) ->
      let ev = denote m g e and wd = denote m g w in
      (match List.assoc_opt ev m.dox with
       | None -> Tstar
       | Some ws ->
         let props = match List.assoc_opt ev m.bul with Some ps -> ps | None -> [] in
         let sat v = List.filter (fun p -> List.mem v p) props in
         let beats v' v =
           List.for_all (fun p -> List.mem p (sat v')) (sat v)
           && List.exists (fun p -> not (List.mem p (sat v))) (sat v') in
         let best = List.filter (fun v -> not (List.exists (fun v' -> beats v' v) ws)) ws in
         if List.mem wd best then T1 else T0)
  (* Cpt(e,w,x): x is a centre of e's alternatives at w (Lewis's <w,x>); undeclared centring is star, never the holder, or de se and de re merge *)
  | Tess.T ("Cpt", _) when m.worlds = [] -> T1
  | Tess.T ("Cpt", [e; w; x]) ->
      let ev = denote m g e and wd = denote m g w and xd = denote m g x in
      (match List.assoc_opt ev m.cpt with
       | Some ps -> if List.mem (wd, xd) ps then T1 else T0
       | None -> Tstar)
  | Tess.T (("Acc" | "Wld"), _) when m.worlds = [] -> T1
  (* D178: Agree(w,w',i); a model with worlds but no branching declared is *, as `Acc' of an event with no modal base is *)
  | Tess.T (("Agree" | "Choice" | "Acq" | "Epi"), _) when m.worlds = [] -> T1
  (* D192: a state with no epistemic alternatives declared is not a knowing state: *, as Dox of an event with no DOX* *)
  | Tess.T ("Epi", [e; w]) ->
      let ts = match List.assoc_opt "Epi" m.rels with Some ts -> ts | None -> [] in
      (try let ev = denote m g e and wd = denote m g w in
         if not (List.exists (function [x; _] -> x = ev | _ -> false) ts) then Tstar
         else if List.mem [ev; wd] ts then T1 else T0
       with NoValue -> T0 | Unevaluable _ -> Tstar)
  (* D184: the content as the holder presents it; a name inside denotes by acquaintance, the innermost Opq governing *)
  | Tess.T ("Opq", [r; w; p]) ->
      (try eval m (("__opq_r", denote m g r) :: ("__opq_w", denote m g w) :: g) p
       with NoValue -> T0 | Unevaluable _ -> Tstar)
  (* the name is the mode, so it is matched as a string, not through `refs' *)
  | Tess.T ("Acq", [s; w; Tess.Name n; y]) ->
      if m.acq = [] then Tstar
      else (try if List.mem (denote m g s, denote m g w, n, denote m g y) m.acq then T1 else T0
            with NoValue -> T0 | Unevaluable _ -> Tstar)
  | Tess.T ("Choice", [x; w; w'; i]) ->
      if m.choice = [] then Tstar
      else (try if List.mem (denote m g x, denote m g w, denote m g w', denote m g i) m.choice then T1 else T0
            with NoValue -> T0 | Unevaluable _ -> Tstar)
  | Tess.T ("Agree", [w; w'; i]) ->
      if m.agree = [] then Tstar
      else (try if List.mem (denote m g w, denote m g w', denote m g i) m.agree then T1 else T0
            with NoValue -> T0 | Unevaluable _ -> Tstar)
  (* Acc(e,w): w is in the modal base of e -- Hacquard's w in /\f(e). *)
  | Tess.T ("Acc", [e; w]) ->
      let ev = denote m g e and wd = denote m g w in
      (match List.assoc_opt ev m.mbase with
       | Some ws -> if List.mem wd ws then T1 else T0
       (* no modal base: the claim is unanchored, so star rather than 0, unlike `tau''s graph reading *)
       | None -> Tstar)
  (* Wld(e,w): the world e lies in -- the modal counterpart of Tau(e,i), graph reading and all. *)
  | Tess.T ("Wld", [e; w]) ->
      if List.mem (denote m g e, denote m g w) m.wld then T1 else T0
  (* the temporal fields are graph atoms: a pair absent from `tau', `subint' or `prec' is false, not undefined *)
  | Tess.T ("Tau", [e; i]) ->
      if List.mem (denote m g e, denote m g i) m.tau then T1 else T0
  (* the not-about-time escape again, gated on `times = []'; it must precede the clauses below so `Now' is never denoted *)
  | Tess.T (("SubInt" | "Within" | "ProperlyInside" | "Meets"), _) when m.times = [] -> T1
  (* `Within' is SubInt under the name tense gives a runtime inside its topic time, so pins can tell the two apart *)
  | Tess.T (("SubInt" | "Within"), [i; j]) ->
      if List.mem (denote m g i, denote m g j) m.subint then T1 else T0
  (* properly inside: i is a subinterval of j with declared intervals of j before and after it; a surrogate for interior containment, sound but model-relative (false negatives only) *)
  | Tess.T ("ProperlyInside", [i; j]) ->
      let di = denote m g i and dj = denote m g j in
      if not (List.mem (di, dj) m.subint) then T0
      else
        let room_before =
          List.exists (fun (k, j') -> j' = dj && List.mem (k, di) m.prec) m.subint in
        let room_after =
          List.exists (fun (l, j') -> j' = dj && List.mem (di, l) m.prec) m.subint in
        if room_before && room_after then T1 else T0
  (* White & Rawlins 2018's e1 ⇢ e2: i wholly precedes j and no declared interval lies between; model-relative as ProperlyInside is *)
  | Tess.T ("Meets", [i; j]) ->
      let di = denote m g i and dj = denote m g j in
      if not (List.mem (di, dj) m.prec) then T0
      else if List.exists (fun k -> List.mem (di, k) m.prec && List.mem (k, dj) m.prec) m.times then T0
      else T1
  (* `meas' is partial and its gap is falsity, as for `agent' and `tau' (model class (iii)'s graph reading) *)
  | Tess.T ("Meas", [Tess.Name sc; x; d]) ->
      let xv = denote m g x and dv = denote m g d in
      (match List.assoc_opt (sc, xv) m.meas with Some e -> if e = dv then T1 else T0 | None -> T0)
  | Tess.T ("DLess", [a; b]) ->
      if List.mem (denote m g a, denote m g b) m.dless then T1 else T0
  (* the non-strict twin, derived from `dless' so <= and < cannot disagree *)
  | Tess.T ("DLeq", [a; b]) ->
      let x = denote m g a and y = denote m g b in
      if x = y || List.mem (x, y) m.dless then T1 else T0
  (* the positive form: d meets the scale's contextual standard, i.e. is not strictly below it *)
  | Tess.T ("DStnd", [Tess.Name sc; d]) ->
      let dv = denote m g d in
      (match List.assoc_opt sc m.stnd with
       | Some st -> if List.mem (dv, st) m.dless then T0 else T1
       | None -> Tstar)
  | Tess.T ("Prec", [i; j]) ->
      if List.mem (denote m g i, denote m g j) m.prec then T1 else T0
  | Tess.T ("Voice*", [xx; ee]) -> voice_star m (denote m g xx) (denote m g ee)
  | Tess.T (n, args) ->
      (match List.assoc_opt n m.rels with
       | None -> Tstar                      (* uninterpreted: the valuation is partial, so star *)
       | Some tuples ->
           (try let a = List.map (denote m g) args in
                if List.mem a tuples then T1
                (* D252: the valuation I is partial on given arguments; a model lists a relation's unsettled tuples under its name with `?' *)
                else (match List.assoc_opt (n ^ "?") m.rels with Some u when List.mem a u -> Tstar | _ -> T0)
            with NoValue -> T0                (* graph reading: a functional gap is false *)
               | Unevaluable _ -> Tstar))     (* a failed description is presupposition failure *)

  | Tess.Neg a -> neg (eval m g a)
  | Tess.Conj (a, b) -> conj_l (eval m g a) (fun () -> eval m g b)
  | Tess.Disj (a, b) -> disj_l (eval m g a) (fun () -> eval m g b)
  | Tess.Impl (a, b) -> impl_l (eval m g a) (fun () -> eval m g b)
  | Tess.Bicond (a, b) -> bicond (eval m g a) (eval m g b)

  | Tess.Identity (a, b) ->
      (try if denote m g a = denote m g b then T1 else T0
       with NoValue -> T0 | Unevaluable _ -> Tstar)
  (* defined as the negation so the two can never drift apart *)
  | Tess.NonIdentity (a, b) -> neg (eval m g (Tess.Identity (a, b)))

  | Tess.AtPlurPart (a, b) ->
      (try if List.mem (denote m g a) (atoms_of m (denote m g b)) then T1 else T0
       with NoValue -> T0)
  | Tess.PlurPart (a, b) | Tess.Part (a, b) ->
      (try if subset (atoms_of m (denote m g a)) (atoms_of m (denote m g b)) then T1 else T0
       with NoValue -> T0)

  (* restricted existential closure: 1 if some e has psi = 1 and phi = 1; star if none but some e has psi = star and phi /= 0, or psi = 1 and phi = star; else 0 *)
  | Tess.RestrEx (v, psi, phi) ->
      let vals = List.map (fun x ->
        let g' = (v, x) :: g in (eval m g' psi, eval m g' phi)) (atoms m) in
      if List.exists (fun (p, f) -> p = T1 && f = T1) vals then T1
      else if List.exists (fun (p, f) ->
                (p = Tstar && f <> T0) || (p = T1 && f = Tstar)) vals then Tstar
      else T0

  (* world variables range over `worlds'; with none declared the existential is waived, and `Un' needs no escape since it folds to T1 over [] *)
  | Tess.Ex (Tess.V v, body) when v <> "" && String.get v 0 = 'w' && m.worlds = [] ->
      eval m ((v, "*no-world*") :: g) body
  | Tess.Ex (Tess.V v, body) when v <> "" && String.get v 0 = 'w' ->
      List.fold_left (fun a x -> disj a (eval m ((v,x)::g) body)) T0 m.worlds
  | Tess.Un (Tess.V v, body) when v <> "" && String.get v 0 = 'w' ->
      List.fold_left (fun a x -> conj a (eval m ((v,x)::g) body)) T1 m.worlds
  (* interval variables range over `times', not the domain; with none declared only the witness is waived and the body is still evaluated *)
  | Tess.Ex (Tess.V v, body) when v <> "" && String.get v 0 = 'i' && m.times = [] ->
      eval m ((v, "*no-interval*") :: g) body
  | Tess.Ex (Tess.V v, body) when v <> "" && String.get v 0 = 'i' ->
      List.fold_left (fun a x -> disj a (eval m ((v,x)::g) body)) T0 m.times
  | Tess.Un (Tess.V v, body) when v <> "" && String.get v 0 = 'i' ->
      List.fold_left (fun a x -> conj a (eval m ((v,x)::g) body)) T1 m.times
  (* degree variables range over `degs', with the same escape *)
  | Tess.Ex (Tess.V v, body) when v <> "" && String.get v 0 = 'n' && m.degs = [] ->
      eval m ((v, "*no-degree*") :: g) body
  | Tess.Ex (Tess.V v, body) when v <> "" && String.get v 0 = 'n' ->
      List.fold_left (fun a x -> disj a (eval m ((v,x)::g) body)) T0 m.degs
  | Tess.Un (Tess.V v, body) when v <> "" && String.get v 0 = 'n' ->
      List.fold_left (fun a x -> conj a (eval m ((v,x)::g) body)) T1 m.degs
  (* singular variables range over atoms, plural ones over the whole domain; |xx| >= 2 is not built in *)
  | Tess.Ex (Tess.V v, body) -> ex_over (atoms m) (fun x -> eval m ((v,x)::g) body)
  | Tess.Un (Tess.V v, body) -> un_over (atoms m) (fun x -> eval m ((v,x)::g) body)
  | Tess.Ex (Tess.PV v, body) -> ex_over m.dom (fun x -> eval m ((v,x)::g) body)
  | Tess.Un (Tess.PV v, body) -> un_over m.dom (fun x -> eval m ((v,x)::g) body)

  (* Num: a plurality with exactly n atoms satisfying restr and body, so Krifka's object and event counts can be told apart *)
  | Tess.Num (n, Tess.PV v, restr, body) ->
      List.fold_left (fun a x ->
        if List.length (atoms_of m x) <> n then a
        else disj a (conj (eval m ((v,x)::g) restr) (eval m ((v,x)::g) body))) T0 m.dom
  | Tess.Num (n, Tess.V v, restr, body) ->
      if n <> 1 then T0
      else List.fold_left (fun a x ->
        disj a (conj (eval m ((v,x)::g) restr) (eval m ((v,x)::g) body))) T0 (atoms m)

  (* RECIP (plurality, Name relname): the reciprocal, one meaning, output varying with Theta *)
  | Tess.RECIP (aexp, Tess.Name relname) ->
      let a = atoms_of m (denote m g aexp) in
      (* Definition 2 is stated for |A| >= 2, so the operator has no content below that *)
      if List.length a < 2 then Tstar else recip_theta m a relname

  (* generalised determiners; `The' is trivalent by presupposition, as `Iota' is: not exactly one satisfier is star *)
  | Tess.D (q, xv, restr, scope) ->
      let v = (match xv with Tess.V v | Tess.PV v -> v
               | _ -> raise (Malformed "a determiner's variable is not a variable")) in
      let dom = (match xv with Tess.PV _ -> m.dom | _ -> atoms m) in
      let bind x = ((v, x) :: g) in
      let sat p = List.filter (fun x -> eval m (bind x) p = T1) dom in
      (match q with
       (* Gen has no published truth condition TESS can implement; refused as `Unevaluable', since star would read as presupposition failure *)
       | Tess.Gen ->
           raise (Unevaluable
             "Gen: the generic quantifier has no truth condition in TESS, and five sources were \
              checked. Diesing 1992:354, Carlson 1977 §4.1 and Liebesman 2011 each decline one. \
              Asher & Morreau 1995's most-normal-worlds condition is refuted by `mosquitoes carry \
              the West Nile virus\' and `sharks attack swimmers\', where the property is not \
              normal. Leslie 2008's condition needs a `striking\' predicate with no formal \
              definition. Folding Gen as All would assert that a single exception falsifies a \
              generic, which every source denies")
       | Tess.All | Tess.Each ->
           List.fold_left (fun a x ->
             conj a (impl (eval m (bind x) restr) (eval m (bind x) scope))) T1 dom
       | Tess.Some ->
           List.fold_left (fun a x ->
             disj a (conj (eval m (bind x) restr) (eval m (bind x) scope))) T0 dom
       | Tess.The ->
           (* exactly one satisfier of the restrictor, or the definite fails to denote *)
           (match sat restr with
            | [x] -> eval m (bind x) scope
            | _ -> Tstar)
       | Tess.Most ->
           let r = sat restr in
           let yes = List.length (List.filter (fun x -> eval m (bind x) scope = T1) r) in
           if 2 * yes > List.length r then T1 else T0
       | Tess.With ->
           raise (Unevaluable "comitative quantifier: no evaluation clause"))

  | Tess.Rex (v, restr, body) -> eval m g (Tess.Ex (v, Tess.Conj (restr, body)))
  (* D255: a restricted universal over individuals reads its body only where the restriction is not 0, since 0 -> anything is 1 *)
  | Tess.Run (Tess.V v, restr, body) when v <> "" && not (List.mem (String.get v 0) ['w'; 'i'; 'n']) ->
      List.fold_left (fun a x -> let g' = (v, x) :: g in
        let r = eval m g' restr in conj a (if r = T0 then T1 else impl r (eval m g' body))) T1 m.dom
  | Tess.Run (v, restr, body) -> eval m g (Tess.Un (v, Tess.Impl (restr, body)))

  | Tess.SClose a | Tess.EClose a -> eval m g a

  | e -> raise (Unevaluable ("no evaluation clause for: " ^ Tess.readableLF e))

and atoms m = List.filter (fun e -> atoms_of m e = [e]) m.dom

let value m e =
  try Ok (eval m [] e) with
  | Unevaluable s -> Error s
  | Malformed s -> Error ("malformed: " ^ s)
  | NoValue -> Error "a functional gap escaped to the top level"

let report m e = match value m e with
  | Ok v -> string_of_tv v
  | Error s -> "REFUSED (" ^ s ^ ")"

(* a meaning's value: a failed or unsettled presupposition gives star, or 0 when locally accommodated into the at-issue coordinate, which hard triggers forbid *)
let verdict ?(accommodate = false) m g (at_issue, presup) =
  if accommodate then eval m g (Tess.Conj (presup, at_issue))
  else match eval m g presup with
    | T1 -> eval m g at_issue
    (* failed and unsettled presuppositions both give star; the taxonomy separates them by which coordinate failed *)
    | T0 | Tstar -> Tstar

(* raised rather than returning an empty partition, which would read as distinguishing nothing; pass `g' for a tensed clause's free interval *)
exception Unpartitionable of string

(* the cells of a question's partition (Groenendijk & Stokhof 1984), the quotient of its relation on the finite `worlds'; a question has no truth value *)
let cells ?(g = []) m q =
  let rel a b =
    match Tess.naiveapply q (Tess.V "wq1") with
    | Tess.Lambda _ as f ->
        (match (try eval m (("wq1", a) :: ("wq2", b) :: g) (Tess.naiveapply f (Tess.V "wq2"))
                with Malformed d -> raise (Unpartitionable d)
                   | Unevaluable d -> raise (Unpartitionable d)) with
         | T1 -> true
         | T0 -> false
         | Tstar -> raise (Unpartitionable
             (Printf.sprintf "the relation is undefined at <%s,%s>, so the worlds cannot be quotiented" a b)))
    | _ -> raise (Unpartitionable "not a question: a partition needs a two-place relation on worlds") in
  List.sort_uniq compare (List.map (fun w -> List.filter (rel w) m.worlds) m.worlds)
