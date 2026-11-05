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

let entries_for lxcn w =
  let w = String.lowercase_ascii w in
  (* additive, not a fallback: a token may be both an enumerated cardinal and a quantity *)
  List.filter (fun (e : Lxcn.t) -> Inflection.mem w e.Lxcn.morphology) lxcn
  @ List.concat_map (fun gen -> gen w) !Tess.open_class

let null_entries lxcn =
  List.filter (fun (e : Lxcn.t) ->
    let f = match fst e.Lxcn.syntactic_cat with x :: _ -> x | [] -> "" in is_null_form f) lxcn

let axioms lxcn words =
  let n = List.length words in
  let out = ref [] in
  List.iteri (fun i w ->
    List.iter (fun (e : Lxcn.t) ->
      out := { ch = lexical_chain (Sp (i, i+1)); feats = snd e.Lxcn.syntactic_cat;
               movers = []; sem = e.Lxcn.expression; presup = e.Lxcn.presup;
               herit = e.Lxcn.heritage; no_accom = e.Lxcn.no_accom; lex = true; shifted = false; deriv = DLex } :: !out)
      (entries_for lxcn w)) words;
  for _ = 0 to n do
    List.iter (fun (e : Lxcn.t) ->
      out := { ch = lexical_chain Nil; feats = snd e.Lxcn.syntactic_cat;
               movers = []; sem = e.Lxcn.expression; presup = e.Lxcn.presup;
               herit = e.Lxcn.heritage; no_accom = e.Lxcn.no_accom;
               lex = true; shifted = false; deriv = DLex } :: !out) (null_entries lxcn)
  done;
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
  && (match fb with (_, Minus) :: _ -> true | _ -> false)
  && not (List.exists (fun (c, _) -> c = QT) fb)
let rec atb_remove m = function
  | [] -> []
  | x :: rest -> if atb_mover_match m x then [rest] else List.map (fun r -> x :: r) (atb_remove m rest)
let rec atb_movers_ok bms ams = match bms with
  | [] -> (match ams with [] -> true | _ -> false)
  | m :: rest -> (match atb_remove m ams with [] -> false | r :: _ -> atb_movers_ok rest r)
(* the lexical head of an item, found through its derivation's functors *)
let rec atb_head it = match it.deriv with
  | DLex -> [it]
  | DMove (x, _) -> atb_head x
  | DMerge (f, _, _) -> if f.lex then [f] else atb_head f
(* a simple eventive TP: its head is a null tense head over LvP, a clause CausP coordination already derives *)
let simple_eventive_tp it = match atb_head it with
  | [h] -> (match h.feats with (LvP, Right) :: _ -> yield h.ch = Good Nil | _ -> false)
  | _ -> false
(* nothing moves into a coordinated TP, so the left conjunct must end where the coordinator's string starts *)
let atb_adjacent a b = match yield a.ch, yield b.ch with
  | Good (Sp (st, _)), Good (Sp (_, en)) -> en = st
  | _ -> false
let atb_refused a b brest =
  List.exists is_licensee brest
  || List.compare_lengths b.movers a.movers <> 0
  || not (atb_movers_ok b.movers a.movers)
  || (simple_eventive_tp b
      && (match a.deriv with DMerge (_, r, _) -> simple_eventive_tp r | _ -> false))

(* D226: a quantifier's presupposition that is a function of its scope travels as a marked conjunct naming the quantifier *)
let scope_marker = "scope-presup"
let mark_scope_presup b = match b.presup, read_type b.sem with
  | Lambda (dom, _), CF (CF (s, TF), TF) when dom = CF (s, TF) -> { b with presup = T (scope_marker, [b.presup; b.sem]) }
  | _ -> b

(* a semantic failure is carried, not dropped, so recognition is no stricter than the base parser; `logical_forms' filters it *)
let merge a b =
  match a.feats, b.feats with
  | (x, sel) :: arest, (y, Cat) :: brest
    when x = y && (sel = Right || sel = Left || sel = CRight || sel = CLeft || sel = CLeftO || sel = RightB || sel = RightO || sel = RightATB)
         (* a barrier: a complement still owing a mover cannot be selected, so no licensee escapes a finite complement clause *)
         && not (sel = RightB && b.movers <> [])
         (* a shifted object's head must raise: only head movement may take an item that carries one *)
         && not (b.shifted && not (sel = CRight || sel = CLeft || sel = CLeftO))
         (* an overt-only selector: a null DP such as the relative operator cannot be a conjunct *)
         && not (sel = RightO && yield b.ch = Good Nil)
         && not (sel = RightATB && (not (atb_adjacent a b) || atb_refused a b brest)) ->
      let projected = if sel = Left then brest else arest in
      (* ATB drops the left conjunct's movers: each is identical to one the right conjunct passed up *)
      let movers' = if sel = RightATB then a.movers else a.movers @ b.movers in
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
        (match (if sel = CRight then cat2 b.ch.hd a.ch.hd else cat2 a.ch.hd b.ch.hd),
               cat2 b.ch.spc b.ch.cmp with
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

let move a =
  match a.feats with
  | (x, p) :: arest when p = Pos || p = SPos ->
      List.concat (List.mapi (fun k (mc, mf, ms) ->
        match mf with
        (* KObj,Pos checks a DP's K,Minus: subjects and objects share one DP entry, so the licensor must tell them apart *)
        | (y, l) :: mrest when (y = x || ((x = KObj || x = KObj2) && y = K)) && (l = Minus || l = SMinus) ->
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
                 let spec = if x = KObj2 || x = OCT || hd_clash || spec_after_cmp then [] else match cat2 my a.ch.spc with
                   | Good sp -> [{ a.ch with spc = sp }] | Bad -> [] in
                 (* only objective case lands in the complement: allowing every licensee there licenses VSO *)
                 let comp = if (x <> KObj && x <> KObj2 && x <> OCT) || comp_before_hd then [] else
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

(* every item derivable from `words', and the complete ones: full span, no movers, one category feature left *)
let recognize ?(rounds = 40) lxcn words =
  let n = List.length words in
  let seen = Hashtbl.create 8192 in
  let agenda = ref [] and all = ref [] in
  let add it = audit_item it;
    if !phase then incr n_key;
    let k = istr it in
    if not (Hashtbl.mem seen k) then
      (Hashtbl.add seen k (); if !phase then incr n_added; agenda := it :: !agenda) in
  let tally c o r = if !phase then (incr c; o := !o + List.length r); r in
  List.iter add (axioms lxcn words);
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
  let is_selector sl = sl = Right || sl = Left || sl = CRight || sl = CLeft || sl = CLeftO || sl = RightB || sl = RightO || sl = RightATB in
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
      List.iter add (tally n_adv_call n_adv_out (advance a));
      List.iter add (tally n_move_call n_move_out (move a));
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
           List.iter (fun b -> List.iter add (tally n_merge_call n_merge_out (merge a b))) bk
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
           List.iter (fun b -> List.iter add (tally n_merge_call n_merge_out (merge b a))) bk
       | _ -> ())) cur;
    if !phase then round_times := (Sys.time () -. t_round) :: !round_times
  done;
  (* clause categories only, or a caseless DP counts as complete; QC is complete but denotes a partition (`Eval.cells'), so `logical_forms' drops it *)
  let is_clause c = (c = ST || c = VP || c = QC || c = JusP) in
  let complete = List.filter (fun it ->
    it.movers = [] && not it.shifted && List.length it.feats = 1 && snd (List.hd it.feats) = Cat
    && is_clause (fst (List.hd it.feats))
    && yield it.ch = Good (Sp (0, n))) !all in
  (!all, complete)

(* every item spanning the whole string, complete or not, for diagnosing failed parses *)
let full_span_items lxcn words =
  let n = List.length words in
  let (all, _) = recognize lxcn words in
  List.filter (fun it -> yield it.ch = Good (Sp (0, n))) all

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
    match a, it.presup with
    | (Lambda _ | Uncomposed | NoSemantics | Vcs ()), _ -> None
    (* a pi that failed to compose is not a reading: `Top' is no presupposition, `Uncomposed' is failure *)
    | _, Uncomposed -> None
    | _ ->
      let k = form_key a ^ " | PI " ^ form_key it.presup in
      if Hashtbl.mem seen k then None
      else (Hashtbl.add seen k (); Stdlib.Option.some (a, it.presup))) complete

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
         | b -> Stdlib.Option.some b)
    | _ -> None) complete in
  let seen = Hashtbl.create 16 in
  List.filter (fun e ->
    let k = form_key e in
    if Hashtbl.mem seen k then false else (Hashtbl.add seen k (); true)) bodies

let imperatives lxcn sentence = imperatives_of (snd (recognize lxcn (Utilities.lex sentence)))
