# Comparator pairs

Each folder `Theorem<n>_<m>/` restates a main theorem of the book and proves the restatement from
the library. [leanprover/comparator](https://github.com/leanprover/comparator) checks that the
restated theorem and the proved theorem are the same statement, with the same definitions. It also
checks that the proof uses only `propext`, `Classical.choice` and `Quot.sound`, and it replays the
proof with the Lean kernel and with nanoda, an independent implementation of the kernel.

| File | Role |
| --- | --- |
| `Challenge.lean` | The statement, copied from the library, with one `sorry` for each theorem. **This is the file to read.** |
| `Solution.lean` | The same statement, proved by the library theorem. |
| `comparator.json` | The challenge and solution modules, the theorem names and the permitted axioms. |

## What the challenges contain

The statements use many definitions of the library: coefficient fields, the assumptions on their
law, the `O_s` notation of Appendix A, Sobolev spaces, the correctors and the coarse-grained
matrices. The files in [`Vocabulary/`](Vocabulary/) are copies of the declarations that the
statements use. Each file corresponds to one module of the library or of its dependencies
CoarseGraining and EllipticRegularityLean. It keeps the declarations of that module that the
statements use, with the `open`, `namespace` and `variable` lines around them. A vocabulary file
imports only Mathlib and other vocabulary files.

The comparator compares every declaration that a challenge statement uses with the declaration of
the same name in the library, as kernel terms. A copied definition that differed from the library's
would be rejected. To know what a theorem says, it is enough to read `Challenge.lean` and the
vocabulary files it imports. No proof in the library has to be trusted.

The copies include the instances of the library and the lemmas that occur inside definitions, with
their proofs, because the comparator compares those too. One line in
[`Vocabulary/QuantitativeStochasticHomogenization/Front/Notation.lean`](Vocabulary/QuantitativeStochasticHomogenization/Front/Notation.lean)
is not a copy: it generates the equation lemma of `triadicCube`, as an early module of the library
does, so that later proofs name their auxiliary lemmas as in the library.

Theorem 5.32 is the exception. Its statement uses private instances of CoarseGraining and
EllipticRegularityLean, which cannot be copied into another module. Its vocabulary, in
[`VocabularyWithDeps/`](VocabularyWithDeps/), copies the definitions of this library in the same way,
but imports the modules of the two dependencies that hold the remaining definitions. For this pair
the definitions of those modules are read in the dependencies.

## The pairs

| Pair | Book | Library theorem |
| --- | --- | --- |
| [`Theorem1_17`](Theorem1_17/) | Theorem 1.17, for a bounded Lipschitz domain | `QSH.TwoScale.theorem_1_17_of_isLipschitzDomain` |
| [`Theorem2_4`](Theorem2_4/) | Theorem 2.4 | `QSH.theorem_2_4` |
| [`Theorem3_3`](Theorem3_3/) | Theorem 3.3 | `QSH.theorem_3_3` |
| [`Theorem3_8`](Theorem3_8/) | Theorem 3.8, (i)–(iii) for every `k` above one random scale, and (3.42) | `QSH.theorem_3_8_full` |
| [`Theorem4_1`](Theorem4_1/) | Theorem 4.1, (4.2), (4.3) and (4.4) | `QSH.theorem_4_1_gradient`, `QSH.theorem_4_1_flux`, `QSH.theorem_4_1_energy` |
| [`Theorem5_32`](Theorem5_32/) | Theorem 5.32 | `QSH.theorem_5_32` |
| [`Theorem6_4`](Theorem6_4/) | Theorem 6.4 | `QSH.theorem_6_4` |
| [`Theorem7_1`](Theorem7_1/) | Theorem 7.1 | `QSH.theorem_7_1` |
| [`Theorem8_12`](Theorem8_12/) | Theorem 8.12 | `QSH.theorem_8_12` |
| [`Theorem8_20`](Theorem8_20/) | Theorem 8.20 | `QSH.theorem_8_20` |
| [`Theorem9_1`](Theorem9_1/) | Theorem 9.1 | `QSH.theorem_9_1` |
| [`Theorem10_11`](Theorem10_11/) | Theorem 10.11 | `QSH.theorem_10_11` |
| [`Theorem10_20`](Theorem10_20/) | Theorem 10.20 | `QSH.theorem_10_20` |
| [`Theorem11_4`](Theorem11_4/) | Theorem 11.4 | `QSH.theorem_11_4` |
| [`Theorem11_13`](Theorem11_13/) | Theorem 11.13 | `QSH.theorem_11_13` |

Several of these statements differ from the printed ones. The [roadmap](../ROADMAP.md) gives, for
each theorem, the form proved in Lean and the corrections it uses.

## Running a pair

Build [leanprover/comparator](https://github.com/leanprover/comparator), `lean4export` at the tag
`v4.35.0-rc2`, [nanoda](https://github.com/ammkrn/nanoda_lib) and
[landrun](https://github.com/Zouuup/landrun) at the revisions pinned in
[`.github/workflows/comparator.yml`](../.github/workflows/comparator.yml). Then, from the root of
the repository, with the library built:

```bash
COMPARATOR_LANDRUN=<landrun> COMPARATOR_LEAN4EXPORT=<lean4export> COMPARATOR_NANODA=<nanoda_bin> \
  lake env <comparator>/.lake/build/bin/comparator QSHAudit/Theorem3_3/comparator.json
# expect: Your solution is okay!
```

On Linux, the export of a large environment may need `sudo sysctl -w vm.max_map_count=262144`.
