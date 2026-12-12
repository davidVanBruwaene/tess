# The logical-form language

`tess parse` prints each reading of a sentence as two formulas: the **at-issue** content and the
**presupposition**. This page describes how to read them. The definitions are `type value` and
`type expression` in `lib/tess.ml`; the printer is `readableLF` in the same file.

## Two coordinates

Every expression is composed as a pair: what the sentence asserts and what it presupposes.
Function application composes
both; the presupposition of an argument is conjoined with the functor's; negation passes the
presupposition through untouched; a conditional's consequent
presupposition is filtered by its antecedent; a quantified argument's presupposition projects
universally over the quantifier's restrictor (D222).

`presupposes: nothing` means the presupposition is trivial. A reading whose presupposition fails
to compose is not reported.

## Types

| type | what it is |
|---|---|
| `E` | an individual (an atom, basic or group) |
| `PE` | a plurality of individuals |
| `S` | an eventuality (event or state) |
| `PS` | a plurality of eventualities |
| `I` | a time interval |
| `W` | a world |
| `Deg` | a degree |
| `TF` | a truth value |
| `CF(a, b)` | a function from `a` to `b` |

A variable's type is read from its name. A singular variable beginning with `s` is an eventuality,
with `i` an interval, with `w` a world, with `n` a degree, and otherwise an individual. A plural
variable beginning with `s` is a plurality of eventualities (`ss_{…}`), and otherwise a plurality
of individuals (`xx_{…}`). Indices such as `_{334}` only keep variables apart; two readings that
differ only in their indices are the same reading.

## Printed forms

| printed | meaning |
|---|---|
| `relax(s)`, `Agent(s,x)` | a predicate or relation applied to its arguments |
| `(φ & ψ)`, `(φ or ψ)`, `notφ` | conjunction, disjunction, negation |
| `(φ -> ψ)`, `(φ <-> ψ)` | material conditional, biconditional |
| `E x (φ)`, `Forall x (φ)` | existential and universal quantification |
| `E v : ψ . φ` | restricted existential closure: an unsatisfied restriction gives falsity, a partial one undefinedness |
| `[All(x): ρ] (σ)` | every `x` satisfying `ρ` satisfies `σ`; likewise `Some`, `The`, `Each`, `Most` |
| `[Gen(x): ρ] (σ)` | the generic quantifier |
| `[3(xx): ρ] (σ)` | a numeral |
| `the x[φ]` | the unique `x` such that `φ`; undefined when there is none or more than one |
| `the-pl xx[φ]` | the unique plurality such that `φ` |
| `{e}` | the singleton plurality of `e` (a type shift; it denotes `e` itself) |
| `x Atplurpart xx` | `x` is an atom of the plurality `xx` |
| `x plurpart xx`, `x =< y` | plural part, mereological part |
| `x = y`, `x \= y` | identity, non-identity |
| `RECIP(…)` | the reciprocal (Sabato and Winter's `RECIP_Θ`) |
| `now`, `wactual` | the utterance interval, the actual world |
| `Acme*` | a group-atom: an institution as an atom of the domain |
| `T` | the trivial presupposition |

Three markers mean something did not compose. They should never appear in a reported reading:
`!!!UNCOMPOSED!!!` (composition failed), `!!!VACUOUS!!!` (a semantically empty element), and
`!!!NO-SEMANTICS!!!` (no meaning was computed).

## Recurring predicates

| predicate | meaning |
|---|---|
| `Agent(s, x)` | `x` is the agent of `s` |
| `patient(s, y)` | `y` is the patient of `s` |
| `cause(ss, s)` | the plurality of eventualities `ss` causes `s` |
| `Holder(s, x)` | `x` holds the state `s` |
| `Tau(s, i)` | `i` is the temporal trace of `s` |
| `Within(i, j)`, `Prec(i, j)` | interval inclusion, precedence |
| `Wld(s, w)` | `s` occurs in world `w` |
| `Dox(s, w)` | `w` is a doxastic alternative of the attitude state `s` |
| `Res(s, r)` | `r` is the result state of `s` |
| `Meas(Old, s, n)` | the measure of `s` on the scale `Old` is `n` |
| `Acc(s, w)`, `Epi(s, w)` | `w` is a circumstantially accessible, or epistemic, alternative of the event `s` |
| `Con(s, w)` | `w` is compatible with the content of the speech event `s` |
| `Ful(s, w)` | in `w` the commitment or command `s` is fulfilled |
| `Perm(s, w)` | `w` is compatible with the permission given in `s` |
| `Pur(s, w)` | in `w` the purpose of `s` is fulfilled |
| `Pret(s, w)` | `w` is compatible with what is pretended in `s` |
| `Percept(s, s')` | the eventuality `s'` is perceived in `s` |
| `InOcc(x, s)` | `x` takes part in the occasion `s` that a generic or habitual quantifies over |
| `Closer(w, u, v)` | `u` is closer to `w` than `v` is (Lewis's comparative similarity) |
| `MannerLike(s, s')` | `s` is like `s'` in manner |
| `Fel(s, w)` | `w` is compatible with what the experiencer of the state `s` feels |
| `Ben(s, x)` | `x` is the beneficiary of `s` |
| `Onset(s, s')` | `s` is the beginning of `s'` |
| `Inch(s)` | `s` is a change of state |
| `Utters(s, "…")` | in `s` the quoted words are uttered; their content is not composed |

A relation with no entry here and no clause in `lib/eval.ml` is uninterpreted: `By(s, x)`, `At(s, x)`
and the other prepositions record what the sentence says and carry no further meaning postulate.

A clause's tense appears as `Tau(s,i) & Within(i,t) & Prec(t,now)`: the eventuality's trace lies
within a topic interval `t` that precedes the utterance. The topic interval is free; a model and an
assignment fix it (see `docs/MODELS.md`).

## An example

```
$ tess parse "every lion signed the contract"
...
  [2] [All(x): lion(x)] (E s (E s' (... signing(s') & Agent(s',x) & Counts-as-acceptance(s',x,the y[contract(y)]) ...)))
      presupposes: (Juridical-document(the y[contract(y)]) & [All(x): lion(x)] (Juridical-person(x)))
```

The second reading is the institutional *sign*. Its presupposition says that the
contract is a juridical document and that every lion is a juridical person. In a model where the
lions merely press inked paws to the contract, that presupposition fails and the reading has no
truth value, while the first, ordinary reading is true.
