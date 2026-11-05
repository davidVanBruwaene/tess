# Models and evaluation

TESS evaluates a reading in a finite model. A model is an OCaml record, `Eval.model` in
`lib/eval.ml`; there is no file format for models yet. Start from `Eval.empty_model` and fill the
fields a sentence needs.

## A worked example

This is `test/test_docs_models.ml`, which `dune test` runs, so it stays true:

```ocaml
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
```

`Recognize.meanings lex "the lion relaxed"` returns each reading as a pair (at-issue,
presupposition). `Eval.eval m g f` evaluates a formula `f` under an assignment `g` and returns
`T1`, `T0` or `Tstar`; `Eval.string_of_tv` prints them as `1`, `0` and `*`. A clause's topic
interval is a free variable (`i_{…}`), so the assignment must give it a value; the example assigns
every free interval variable to `past`. A reading's value is its at-issue value if its
presupposition is `1` (or trivial), and `*` otherwise.

| sentence | value | why |
|---|---|---|
| the lion relaxed | 1 | |
| the lion did not relax | 0 | |
| the cat relaxed | * | the model has no cat, so *the cat* fails to denote |

## Evaluation

- **Trivalent, Strong Kleene.** A predicate with no entry in `rels` is uninterpreted and gives
  `*`, not `0`. A definite description with no unique satisfier gives `*`.
- **Partial on given arguments (D252).** A declared relation `R` is `1` on its tuples and `0` elsewhere, except on
  the tuples listed under `R?`, where it is `*`: `"Entry?", [["sA"; "Acme*"]]` leaves Acme's entry unsettled.
- **Failure is not falsity.** Evaluating `!!!UNCOMPOSED!!!` or a non-formula raises
  `Eval.Unevaluable`; it never returns `0`.
- **Plural variables** range over the whole domain, sums included. Singular variables range over
  atoms.
- **`Voice*` is computed**, from `Agent` and the mereology, and is never given an extension.

## The fields

| fields | what they hold |
|---|---|
| `dom`, `atoms` | the domain; each sum mapped to its atoms (an entity not listed is its own atom) |
| `kinds` | the partition: `BasicAtom`, `GroupAtom`, `BasicEvent`, `InstEvent`. A sum is not classified. |
| `rels` | each relation name mapped to the tuples that hold |
| `funs` | partial unary functions, such as `agent` |
| `restrictions` | per-relation lexical restrictions, for reciprocals |
| `times`, `subint`, `prec`, `tau`, `now` | intervals, the subinterval order, strict precedence, each eventuality's temporal trace, the utterance interval |
| `worlds`, `actual`, `wld`, `mbase` | worlds, the actual world, each eventuality's world, each event's modal base |
| `dox`, `bul`, `cpt` | for attitude states: doxastic alternatives, the bouletic ordering source, centred (world, individual) alternatives |
| `degs`, `dless`, `meas`, `stnd` | degrees, their order, the measure function, the contextual standard per scale |
| `choice` | `Choice(x,w,w',i)`: agent `x`'s choice at `<w,i>` puts `w'` in `w`'s cell (stit) |
| `refs`, `acq` | what a name refers to; Lewis's acquaintance relation, for names under attitudes |
| `agree` | `Agree(w,w',i)`: worlds as histories that agree through interval `i` (branching time) |

## Well-formedness

`Eval.well_formed m` returns the list of the model's defects, each naming the clause it violates;
an empty list means the model is in the class. Among the checks:

- **model class (i):** the partition is total over the atoms and assigns one kind to each;
- **model class (ii):** pluralities are extensional;
- **model class (iii):** layering, where a basic event's agent is a basic atom and an
  institutional event's agent is a group-atom;
- **model class (iv):** `cause` is cumulative and non-reflexive;
- **I-12:** `cause` relates basic eventualities only, so no institutional event is a cause or an effect;
- **(A1):** an event has at most one agent;
- the temporal order, the modal base, the degree order, and branching-time choice.

A model that declares no `kinds` gets no partition, layering or I-12 defects, and
`Eval.unchecked_clauses` reports the partition and layering as unchecked.
