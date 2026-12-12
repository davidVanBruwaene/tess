# TESS — Type-Evaluating Semantic System

**David Van Bruwaene** · version 0.8.0

TESS parses English sentences with a Minimalist Grammar and composes, for each reading, an
event-semantic logical form with two coordinates: what the sentence asserts and what it
presupposes. A reading can then be evaluated, trivalently (true, false or undefined), in a finite
model of a declared class.

```
$ tess parse "the lion relaxed"
the lion relaxed
  1 reading

  [1] E s_{955} (E s_{956} (((Agent(s_{955},the x_{443}[lion(x_{443})]) & (relax(s_{956}) & cause({s_{955}},s_{956}))) & ...
      presupposes: nothing
```

## Two versions in one repository

- **v0.5 (2004–2011)** is the original system, written by hand. It is preserved unchanged on
  `main` at commit `96c1464`, packaged to build on a current compiler, with its own README.
- **v0.6 and later (2026)** is this branch. It was developed with AI assistance, starting from
  the 2011 code: `lib/tess.ml`, `lib/utilities.ml` and the grammar file grew out of v0.5's,
  and kept its lexicon format. The rest is new:
  - a recognizer that turns a string into complete derivations (v0.5's drivers did not survive);
  - a presuppositional coordinate beside the at-issue one;
  - plural types and an interpretation of plurality (v0.5's plural constructors had none);
  - tense, modal and degree semantics;
  - an evaluator over finite models.

## New in 0.8.0

The fragment grew. Newly covered, among others:

- counterfactuals: *if the lion were alive he would relax*, *if he had been alive he would have relaxed*, *he relaxed as if he were dead*
- questions: *why did the lion relax*, *what reason had he*, embedded questions, prepositional phrases fronted in relatives
- coordination of verbs over one object (*the fox saw and seized the prey*), gapping, and quantifiers inside one conjunct
- participial and subordinate clauses before, inside and after the main clause, with a plural controller where the main clause has a plural subject
- infinitives whose subject is the main clause's object (*they gave them an eel to govern them*), and *see* with a participle (*he saw him leaping*)
- *would* under a past attitude (*he said that he would relax*), placed after the attitude event
- a general reading beside the existential one for a present-tense *a N* subject (*a lion is strong*)
- existential sentences with event nouns and relative clauses: *there was no battle*, *there are creatures who relax*
- direct quotation, with the tag before, inside or after the quote
- degrees: equatives, *so A that S*, *so great a beast*, *much A-er than*, *more N than N*
- reflexives in the first and second person and under participles, *himself and his hens*
- contact relatives (*the company he keeps*), apposition (*these robbers the cranes*), *we lions*, and the pronoun *one*
- about 180 more nouns, verbs and adjectives

A count of readings is not a claim that each reading is right. The fragment still gives some sentences a reading they do not have
in English, and some the wrong reading only.

## Build and test

Requires OCaml 5.0 or later and dune 3.0 or later. The only other library is `str`, from the
OCaml distribution.

```bash
dune build
```

```bash
dune test
```

```bash
dune exec tess -- parse "every lion signed the contract"
```

`tess parse --json` prints machine-readable output; `tess parse --derivation` also prints the
derivation tree of the first complete parse.

## What is here

| path | contents |
|---|---|
| `lib/tess.ml` | types, logical-form expressions, the composition rules and the printer |
| `lib/recognize.ml` | the Minimalist Grammar recognizer and its two-coordinate composition |
| `lib/eval.ml` | finite models, their well-formedness conditions, and the trivalent evaluator |
| `lib/derivation.ml` | derivations written and read as text, and replayed without search |
| `grammars/` | the English fragment: the lexicon, null heads and open-class word lists |
| `bin/tess.ml` | the command-line program |
| `test/` | checks on composition failure and plural composition, and the worked example from `docs/MODELS.md` |
| `docs/LF.md` | how to read the logical forms TESS prints |
| `docs/MODELS.md` | how to build a model and evaluate a reading in it |

Comments in the source cite decision numbers (`D201` and so on) from the development log. The
log is not part of this release; the numbers only identify where an entry was introduced.

## Licence

MIT. See `LICENSE`.
