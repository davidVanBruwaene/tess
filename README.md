# TESS — Type-Evaluating Semantic System

**David Van Bruwaene** · written 2004–2011 · packaged 2026

A type-driven compositional semantics engine for a Minimalist-grammar fragment of English,
written in OCaml. Original header: *TESS: Type-Evaluating Semantic System v.0.5, March 2011.*

## What this repository is, and what it is not

**The semantics is sealed at 2011.** Not one type, lexical entry, composition rule or logical
form has been changed. Work on it stopped that year and was not resumed.

**Only the build was modernised.** Four stdlib calls removed from OCaml since 4.01 were
replaced, and three `#use` directives became module `open`s. Every change is listed in *The
4.01 → 5.x migration* below, so the diff against the original is auditable line by line. Tests
round-trip the one function whose body was rewritten.

So: a preserved research artifact that compiles and runs on a current compiler, not a live
project. It is published because a working 2011 system is more useful preserved than described,
and because the design position recorded in it is one the author later argued against — see
*Relation to later work*.

## What is 2011 and what is 2026

Everything under `lib/` and `grammars/` is the 2011 system, unchanged apart from the four
stdlib migrations listed below. `example/`, `test/` and `bin/` are 2026 scaffolding around it —
a worked demonstration, characterisation tests, and a documentation guard. They add nothing to
the semantics and exist so the thing can be read and trusted.

**`analysis/` is 2026 work of a different kind: it examines the 2011 engine and reports a
property of it.** `gap_check.ml` asks whether the shipped lexicon contains a pair whose features
license a merge that the types refuse. It does — **118 of 282 feature-licensed pairs** — and the
largest group is adjective + noun, two one-place predicates that compose by *predicate
modification*, for which the engine has no rule. That result is about this code and could not
have been written in 2011, so it is kept separate from it and marked as such.

The archive is sealed; the analysis of it is not.

## Why it might be interesting

Three things, stated at their real size rather than inflated.

**The combination is still uncommon.** Minimalist-grammar syntax driving composition, *with*
plural-sensitive semantics, in one pipeline. The comparable tools split differently: the Lambda
Calculator composes but takes syntax trees as given; Minimalist-grammar parsers handle the syntax
and attach semantics afterwards, usually via Curry–Howard; Grail handles plurals but in a
categorial/Lambek setting rather than a Minimalist one. Whether that gap is worth filling is a
separate question — it is a small niche and this system does not fill it either, because it
cannot parse (see *What is missing*).

**It takes a position by declining to take one.** `Fu`, `Part` and `PlurPart` are logical-form
constructors with a printer and a traversal and *no interpretation*. The system emits
fusion-shaped displays while staying neutral on whether sums exist. That is a coherent stance,
not an omission, and it is what later allowed the same ⊕-notation to be kept and reinterpreted
under a semantics that rejects plural objects outright.

**The type discipline is instructive where it fails.** The datatypes promise more than the
implementation delivers — a variable's type is decided by the first letter of its name, and
proper names fall through to the truth-value case. Those are pinned by tests rather than hidden,
and they are the kind of thing a reader building something similar would rather see than repeat.

## Quick look

```
$ dune exec example/demo.exe

  read_type (V "x")  = E   (individual)
  read_type (V "s1") = S   (situation — decided by the name's first letter)

  a lexical entry as a typed lambda:
  [[gather]] = \x. gather(x)         <E,TF>

  composition:
  [[gather]](x)                      gather(x)
  [[gather]](s1) — mismatch          !!!VACUOUS!!!

  plural / mereological logical forms:
  sum                                [xx (+) yy]
  fusion                             Fu(xx)
  mereological part                  x =< xx
  atomic plural part                 x Atplurpart xx

  the contrast the grammar fragment is about:
  collective   gather(xx)            gather(xx)
  distributive \x in xx. sleep(x)    Forall x Atplurpart xx (sleep(x))
```

`example/demo.ml` is built by `dune build`, so the code cannot drift from the library. The block
above is transcribed from its output, and `bin/check-readme.sh` refuses if the transcription
stops matching — prose quoting a program drifts from it otherwise, and this one already had.

## Status

**It builds and its library is exercised by tests. It does not run end to end.** See *What is
missing* below before assuming otherwise.

```
dune build      # compiles tesslib and grammars, byte and native
dune test       # 21 checks + 1 characterisation: migration, types, composition
```

## What it is

A Montague-style semantics driven by a Minimalist syntax. Categories are selectee/selector
feature pairs; composition is bidirectional type-driven function application, so a constituent
combines with its neighbour only when the types line up and yields a vacuous element otherwise.

Semantic types are `E | S | TF | CF of value * value | EMPTY` — individuals, situations/events,
truth values, and curried functions. The logical-form language carries plural and mereological
constructors — `PV` (plural variables), `Plus`, `Fu` (fusion), `PlurPart`, `AtPlurPart`, `Part`
— alongside generalised quantifiers, comitatives, and a Dalrymple-style reciprocator.

`grammars/grammatical_non_distributivity.ml` is a fragment covering collective predicates
(*gather*, *congregate*, *overlap*) and the distributive/collective contrast.

## Concepts, briefly

**Syntax.** Categories are `selectee * selector` feature pairs, in the Minimalist-grammar style:
a head carries features saying what it selects and what it can be selected by, and a derivation
is a sequence of merges licensed by those features.

**Composition.** `function_application` is bidirectional and type-driven. Given two expressions
it reads both types; if one is `CF (a, b)` and the other is `a`, it applies — in whichever
direction fits — and otherwise returns `Vcs ()`, the vacuous element. So a constituent combines
with its neighbour only when the types line up, and failure is a value rather than an exception.

**Logical forms.** `expression` is the LF language: quantifiers (`D`, `Num`, `PQ`, `Com`),
connectives, plural variables (`PV`), sums (`Plus`), fusion (`Fu`), and three part-relations
(`Part`, `PlurPart`, `AtPlurPart`). `readableLF` prints them; `tex_writer` emits LaTeX.

## Repository layout

| path | |
|---|---|
| `lib/utilities.ml` | list, string and tree helpers; defines `type tree = Leaf \| Node` |
| `lib/tess.ml` | the engine — types, LF language, composition, printers (1,675 lines) |
| `grammars/grammatical_non_distributivity.ml` | the fragment: collective predicates, distributivity |
| `example/demo.ml` | the worked composition shown above |
| `test/test_tess.ml` | migration checks and characterisation tests |
| `analysis/gap_check.ml` | 2026: measures where the syntactic and semantic gates disagree |
| `bin/check-readme.sh` | refuses if the README's quoted output stops matching the demo |
| `archive/` | files excluded from the build — see below |

## What is missing

**`ndparser` and `ndinterpreter` are referenced but defined nowhere in the surviving source.**
They are the drivers that turn a sentence into a parse and a logical form. The engine and the
grammar are here; the top-level entry point is not. The library therefore compiles and can be
used, but there is no working string-in, LF-out pipeline. This is a gap in the archive, not
something the packaging introduced.

`archive/` holds three files excluded from the build:

- `writetree.ml` — **dead code.** Its two functions, `dot_of_tree` and `writetree`, were inlined
  into `tess.ml` (lines 1259 and 1284). Nothing loaded it.
- `testingsentences.ml` — the test harness, which calls the missing drivers. It also calls
  `lfofstringfromgrammar` with two arguments where the function takes one: a latent bug from 2011.
- `tests.ml` — a driver script, same dependency.

## The 4.01 → 5.x migration

The original targets OCaml 4.01 (2013). Four changes were needed, all recorded here so the
diff against the archive is auditable:

| change | why |
|---|---|
| `String.create` → `Bytes.create` in `implode` | strings became immutable in 4.06 |
| `String.set` → `Bytes.set`, with `Bytes.to_string` | same |
| `String.lowercase` → `String.lowercase_ascii` | renamed |
| `Pervasives.` → `Stdlib.` | renamed |

`implode` is the only function whose body was rewritten rather than renamed, so the tests
round-trip it against `explode` on five inputs.

The three `#use` directives became module `open`s; nothing else in the sources changed.

## Type discipline — read this before relying on it

The datatypes suggest a stronger type system than the implementation delivers. Pinned by
characterisation tests in `test/`:

- **A variable's type is decided by its name.** `read_type (V "s1") = S` because the string
  starts with `s`; `read_type (V "x") = E`. There is no signature.
- **Proper names are typed `TF`.** `read_type (Name "john") = TF` — names fall through the
  catch-all with relations and everything else. A name should be type `E`.
- **Lambdas are typed properly**, by annotation and body: `Lambda (E, …)` reads as `CF (E, TF)`.
- **`expression` contains a function**, so structural equality *raises* on any expression
  containing a `Lambda`. Compare by pattern, never with `=`.

So the composition discipline is genuine at the lambda layer and ad hoc at the atoms. That is
worth knowing before extending it.

## Relation to later work

This is the earliest artifact in a continuing line of work on the semantics of plurals, and the
distance between it and the later work is a specific one worth stating.

**Here, plurality lives in the expression language.** `Fu`, `Part` and `PlurPart` are
logical-form constructors with a printer and a traversal and no interpretation. The system emits
fusion-shaped displays while leaving undecided whether there are any sums for them to denote.
That is a coherent stance rather than an omission — an implementation can be neutral on an
ontological question its notation appears to settle.

**The later work decides it, and decides against sums.** Under a treatment on which plural
reference is irreducibly plural — several things referred to, not one further thing — the
`⊕`-notation survives unchanged and is redefined beneath: `e₁ ⊕ … ⊕ eₙ` names a plurality rather
than a fusion. What changes is not the notation but what it commits you to.

**And that decision has a consequence this system could not have had.** Once there are no plural
objects, singular and plural terms cannot share a type: plural reference differs in *how* a term
refers, not in what it refers to, so the type system has to split where TESS's does not. TESS
carries `E | S | TF | CF` and handles plurality inside expressions; the later treatment needs
distinct types for singular and plural individuals and events. The entry stating exhaustivity
over the members of a plurality is not typeable here, and that is the precise point at which the
two part company.

So the continuity is in the notation and the composition discipline; the divergence is in the
ontology, and the type system is where the divergence becomes visible.

## Building

```
dune build              # library, grammar fragment, example
dune test               # 21 checks + 1 characterisation test (see test/)
dune exec example/demo.exe
dune exec analysis/gap_check.exe   # where the two gates disagree, over the shipped lexicon
./bin/check-readme.sh   # the README's quoted output still matches the demo
```

If your OCaml is installed but unlinked, point `OCAMLLIB` at its `lib/ocaml`.

## Licence

See `LICENSE`.
