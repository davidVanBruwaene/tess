(lang dune 3.0)
(name tess)
(generate_opam_files true)
(license MIT)
(authors "David Van Bruwaene")
(maintainers "David Van Bruwaene")
(package
 (name tess)
 (synopsis "A Minimalist Grammar parser with two-dimensional event semantics, evaluated in finite models")
 (description "TESS parses English with a Minimalist Grammar and composes an event-semantic logical form with an at-issue and a presuppositional coordinate, evaluated trivalently in finite models of a declared class.")
 (depends
  (ocaml (>= 5.0))))
