# TESS — Type-Evaluating Semantic System

A type-driven compositional semantics engine for a Minimalist-grammar fragment of English,
written in OCaml in 2011. This repository packages the surviving source with dune so that it
builds on a current compiler, and records honestly what it does and does not do.

Original header: *TESS: Type-Evaluating Semantic System v.0.5, March 2011.*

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
  distributive                       Forall x Atplurpart xx (sleep(x))
```

`example/demo.ml` is built and run by `dune build`, so it cannot drift from the library.

## Status

**It builds and its library is exercised by tests. It does not run end to end.** See *What is
missing* below before assuming otherwise.

```
dune build      # compiles tesslib and grammars, byte and native
dune test       # 22 checks: the migration, the type discipline, composition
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

The semantics keeps plurality in the **expression language** — `Fu`, `Part`, `PlurPart` are
logical-form constructors with a printer and a traversal and no interpretation. The ontology is
left undecided, which is a coherent position and not an omission: a system can emit
fusion-shaped displays while staying neutral on whether sums exist.

## Building

`dune build`. If your OCaml is installed but unlinked, point `OCAMLLIB` at its `lib/ocaml`.

## Licence

See `LICENSE`.
