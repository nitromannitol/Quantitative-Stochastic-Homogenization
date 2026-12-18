# Quantitative stochastic homogenization and large-scale regularity

[![CI](https://github.com/nitromannitol/Quantitative-Stochastic-Homogenization/actions/workflows/build.yml/badge.svg?branch=main)](https://github.com/nitromannitol/Quantitative-Stochastic-Homogenization/actions/workflows/build.yml) [![Comparator audit](https://github.com/nitromannitol/Quantitative-Stochastic-Homogenization/actions/workflows/comparator.yml/badge.svg?branch=main)](https://github.com/nitromannitol/Quantitative-Stochastic-Homogenization/actions/workflows/comparator.yml)

A Lean 4 formalization of the book

> Scott Armstrong, Tuomo Kuusi and Jean-Christophe Mourrat,
> *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
> Grundlehren der mathematischen Wissenschaften 352, Springer, 2019
> ([arXiv:1705.05300](https://arxiv.org/abs/1705.05300),
> [doi:10.1007/978-3-030-15545-2](https://doi.org/10.1007/978-3-030-15545-2)).

On large scales, solutions of elliptic equations with random coefficients approach solutions of constant-coefficient equations.
The book quantifies this approximation and uses it to prove regularity and estimates on the correctors.
All 226 numbered results of the book, in Chapters 1–11 and Appendices A–E, are in Lean.
The 205 theorems, propositions, lemmas and corollaries are proved and the 21 definitions are
formalized. Fifty-two of these results are proved or defined in a corrected form, and some are
proved in a narrower setting than the book's; see [Corrections](#corrections). The library contains no `sorry` and uses only the standard axioms
(see [Checking the proofs](#checking-the-proofs)).

## The book

The book studies the elliptic equation `−∇·(a(x)∇u) = 0` in `ℝᵈ` with a random coefficient field
`a`. The field takes values in the symmetric matrices with `I ≤ a(x) ≤ ΛI`. Its law is invariant
under translations by `ℤᵈ` and has a unit range of dependence: the restrictions of `a` to two sets
at distance at least one are independent. These are the standing assumptions (0.6), (0.10) and
(0.11) of the book.

On large scales the solutions behave like those of an equation `−∇·(ā∇u) = 0` with a constant,
deterministic matrix `ā`, the *homogenized matrix*. The book makes this quantitative. It proves an
algebraic rate of convergence for subadditive energy quantities (Chapter 2). It proves a regularity
theory that holds above a random scale with a stretched exponential moment (Chapter 3). It derives
optimal bounds on the first-order correctors `φ_e` (Chapter 4) and their scaling limit, a Gaussian
free field (Chapter 5). Later chapters treat two-scale expansions, Calderón–Zygmund estimates,
parabolic equations, nonsymmetric coefficients and nonlinear equations.

## The main theorems in Lean

| Book | Lean declaration |
| --- | --- |
| Definition 1.2, the homogenized matrix | `QSH.exists_homogenizedMatrix` |
| Proposition 1.12, multiscale Poincaré inequality | `QSH.proposition_1_12` |
| Theorem 2.4 | `QSH.theorem_2_4` |
| Theorem 2.17 | `QSH.theorem_2_17` |
| Proposition 3.2, harmonic approximation | `QSH.proposition_3_2` |
| Theorem 3.3, quenched `C^{0,1}`-type estimate | `QSH.theorem_3_3` |
| Theorem 3.8, higher regularity theory (corrected) | `QSH.theorem_3_8_full` |
| Lemma 3.16, existence of the correctors | `QSH.homogenizationDataExists` |
| Proposition 3.21 | `QSH.uniformGaussianCorrectorRate` |
| Theorem 4.1, (4.2)–(4.4) (corrected) | `QSH.theorem_4_1_gradient`, `QSH.theorem_4_1_flux`, `QSH.theorem_4_1_energy` |
| Theorem 4.6 (i)–(iv), the additive structure of `J₁` | `QSH.uniformAdditivityJ1_holds`, `QSH.uniformExpectationJ1_holds`, `QSH.uniformFluctuationJ1_holds`, `QSH.uniformLocalizationJ1Full_holds` |
| Theorem 4.24, (4.126) with `p = 2` (corrected) | `QSH.negativeSobolevCorrector_holds` |
| Lemma 5.24 | `QSH.coarsenedCoefficientEstimates_holds` |
| Lemma 5.29 (i) | `QSH.blockCLT_holds` |
| Theorem 5.32, scaling limit of the corrector | `QSH.theorem_5_32` |
| Theorem 6.4, quantitative two-scale expansion (corrected) | `QSH.theorem_6_4` |
| Theorem 7.1, gradient `Lᵖ`-type estimates (corrected) | `QSH.theorem_7_1` |
| Lemma 8.1, parabolic Caccioppoli inequality (corrected) | `QSH.lemma_8_1` |
| Theorem 8.20, homogenization of the parabolic Green function | `QSH.theorem_8_20` |
| Theorem 9.1, optimal decay of the parabolic semigroup | `QSH.theorem_9_1` |
| Theorem 9.12, optimal convergence of the parabolic Green function | `QSH.theorem_9_12` |
| Proposition 10.3 | `QSH.GeneralCoefficientField.proposition_10_3` |
| Theorem 11.13, quenched `C^{0,1}`-type estimate for nonlinear equations | `QSH.theorem_11_13` |
| Theorem C.1, interior Meyers estimate | `QSH.theorem_C_1` |

How to read the statements: a coefficient field is `QSH.CoefficientField d Λ`, and the standing
assumptions on its law `P` are `QSH.LawHypotheses P`. The book writes `X ≤ O_s(θ)` for
`E[exp((X/θ)ˢ)] ≤ 2` (Appendix A); in Lean this is `QSH.OsBound P X s θ`. The constants in the
stochastic estimates are chosen before the law. See the individual declarations for the
dimension, the range of `Λ`, and the other parameters on which the constants depend.

Seven statements are pinned for the formalization of the Einstein relation in
[einstein-relation-lean](https://github.com/nitromannitol/einstein-relation-lean). Each is a
proposition in [`Frozen/`](QuantitativeStochasticHomogenization/Frozen/), fixed by its hash in
[`FROZEN.md`](FROZEN.md). All seven are proved with no hypothesis in
[`Ch05/Sec04/FrozenProved.lean`](QuantitativeStochasticHomogenization/Ch05/Sec04/FrozenProved.lean),
a separate module because the modules the proofs use import the pinned files.

| id | Book | Pinned statement | Proof |
| --- | --- | --- | --- |
| E1 | Theorem 4.1, (4.2) | `QSH.Frozen.averagedCorrectorGradient` | `QSH.averagedCorrectorGradient_holds` |
| E2 | Lemma 5.29 (ii), (5.91)–(5.92) | `QSH.Frozen.blockBoundary` | `QSH.blockBoundary_holds` |
| E3 | Lemma 5.29 (iii) | `QSH.Frozen.blockChange` | `QSH.blockChange_holds` |
| E4 | Lemma 5.29 (i), (5.90) | `QSH.Frozen.blockCLT` | `QSH.blockCLT_holds` |
| E5 | Lemma 5.24, (5.63)–(5.64) | `QSH.Frozen.coarsenedCoefficientEstimates` | `QSH.coarsenedCoefficientEstimates_holds` |
| E6 | (5.85), Theorem 4.6 (iv) | `QSH.Frozen.localizedEnergy` | `QSH.localizedEnergy_holds` |
| E7 | Theorem 4.24, (4.126) | `QSH.Frozen.negativeSobolevCorrector` | `QSH.negativeSobolevCorrector_holds` |

## All numbered results

The [roadmap](ROADMAP.md) lists the hypotheses, the Lean declarations and the
corrections for each numbered result. The count excludes remarks, exercises
and intermediate displays.

| Chapter | Topic | Numbered | Proved or defined |
| --- | --- | ---: | ---: |
| 1 | Introduction and Qualitative Theory | 12 | 12 |
| 2 | Convergence of the Subadditive Quantities | 12 | 12 |
| 3 | Regularity on Large Scales | 23 | 23 |
| 4 | Quantitative Description of First-Order Correctors | 25 | 25 |
| 5 | Scaling Limits of First-Order Correctors | 19 | 19 |
| 6 | Quantitative Two-Scale Expansions | 13 | 13 |
| 7 | Calderón–Zygmund Gradient L^p Estimates | 10 | 10 |
| 8 | Estimates for Parabolic Problems | 19 | 19 |
| 9 | Decay of the Parabolic Semigroup | 18 | 18 |
| 10 | Linear Equations with Nonsymmetric Coefficients | 16 | 16 |
| 11 | Nonlinear Equations | 12 | 12 |
| A | The O_s Notation | 10 | 10 |
| B | Function Spaces and Elliptic Equations on Lipschitz Domains | 16 | 16 |
| C | The Meyers L^{2+δ} Estimate | 9 | 9 |
| D | Sobolev Norms and Heat Flow | 5 | 5 |
| E | Parabolic Green Functions | 7 | 7 |
| | **Total** | **226** | **226** |

The [correspondence](CORRESPONDENCE.md) explains the mathematical scope of the declarations.
[`DEVIATIONS.md`](DEVIATIONS.md) lists the places where a Lean proof departs from the printed
proof. Page numbers in these files refer to the Springer edition.

## Corrections

The roadmap marks 52 results as corrected. Some corrections replace a printed estimate that
fails. Others restrict a parameter to the range that the proof covers, or let a constant depend
on more parameters. Some results are proved in a narrower setting than the printed one. For
example, Lemma 11.2 is proved for bounded convex sets, where the book takes bounded Lipschitz
domains, and the fractional case `α ∈ (0, 1)` of Proposition B.11 is proved on cubes, the case
that Lemmas 6.8 and 6.9 use. The roadmap gives the setting of each declaration, and
[`CORRESPONDENCE.md`](CORRESPONDENCE.md) gives each correction and its reason. Examples of
corrections:

- **Proposition 1.11.** The proof bounds `Σ_{n ≤ m} 3^{n−m} 3^{−dn/4}` by `C 3^{−(d/4 ∧ 1)m}`, which
  fails for `d = 4`, where the sum is `(m + 1) 3^{−m}`. So (1.41) is proved as printed for `d ≠ 4`,
  and for `d = 4` with `C (m + 1) 3^{−m}` in place of `C 3^{−m}`; the limit `E[E(m)] → 0` is proved
  in every dimension.
- **Proposition 1.15, (1.53).** The proved right side is `C (3^{-2m} + E(m))^{1/2}`.
  A layered coefficient field under an admissible law gives a lower bound of order `3^{-3m/2}`
  for the left side when the printed right side is of order `3^{-2m}`. See the construction
  in [the correspondence](CORRESPONDENCE.md#section-14-lemma-116-and-proposition-115-ch01sec04-appbnegativesobolevtwolean).
- **Lemma 3.31.** The boundary approximation requires the boundary value `u = g` and an
  upper bound on the physical scale `εR` depending on the domain. The domain may be unbounded.
- **Lemma 4.4, (4.15).** The left inequality holds with the factor `½`:
  `½ ‖∇v‖²_{L²(Ψ)} ≤ J₁(Ψ, p, q)`. For `a = 1` the printed form fails when `p ≠ q`.
- **Proposition 5.14, (5.20).** The constant is `C(d, α)`. As `α` decreases to `d/2`, disjoint smooth
  tests of bounded Sobolev norm give a growing maximum of independent Gaussian evaluations.
  The construction and the dependence in (5.33) are recorded in [the correspondence](CORRESPONDENCE.md#section-52-proposition-514-ch05sec02existencelean).
- **Proposition 5.21, (5.48).** The constant depends on `d` and `α` and
  is uniform in the elliptic matrix. The proof compares Gaussian covariances.
- **Lemma 5.36, (5.130).** The estimate includes the factor `‖∇ψ‖_{L¹}`.
  The decay condition away from the origin alone gives no uniform bound on this weight.
- **Lemma 7.2.** The book assumes (7.6) and (7.7) only for balls centred in `B_{1/2}`, but its proof
  uses them at balls whose centres need not lie there. `QSH.lemma_7_2` proves the conclusion on
  `B_{1/4}` under the printed hypotheses, and `QSH.lemma_7_2_ball` assumes them on every ball, the
  form that the proof of Proposition 7.3 supplies.
- **Theorems 7.7 and 7.16.** The global maximal estimate in Theorem 7.7
  requires `p > 2`. The formalization of Theorem 7.16 uses this range and
  also proves the case `p = 2` for `0 < α < 1/2`. See
  [`CORRESPONDENCE.md`](CORRESPONDENCE.md) for the endpoint `p = 2`.
- **Proposition B.15.** The trace estimate covers `1/p < α ≤ 1`.
  The order-one trace and its right inverse give the boundary data for
  Proposition B.16 on bounded Lipschitz domains.

## Scope

- **Ellipticity.** The book allows `Λ ≥ 1`. The seven pinned statements assume `Λ > 1`.
  The roadmap names the declarations that also cover `Λ = 1`.
- **Random scales.** Random scales are real valued, and statements hold for almost every coefficient
  field.
- [`CORRESPONDENCE.md`](CORRESPONDENCE.md) records every departure from the book: a different proof,
  a hypothesis made explicit, or a measurability fact that the book takes for granted.

## Checking the proofs

- **No `sorry`.** [`scripts/check_frozen.py`](scripts/check_frozen.py) rejects `sorry`, `axiom`,
  `admit`, `sorryAx`, `native_decide`, `unsafe` and similar tokens in the library. It also rejects
  any change to a pinned statement or to a definition it uses. The comparator challenges under
  [`QSHAudit/`](QSHAudit/) contain one intentional `sorry` for each restated theorem, which the
  matching solution proves.
- **Standard axioms only.**
  [`Meta/AxiomsAudit.lean`](QuantitativeStochasticHomogenization/Meta/AxiomsAudit.lean) fails to
  compile when a declaration of the library depends on an axiom other than `propext`,
  `Classical.choice` and `Quot.sound`.
- **Independent check of the statements.** Fifteen main theorems of the book have a comparator
  pair in [`QSHAudit/`](QSHAudit/): Theorems 1.17, 2.4, 3.3, 3.8, 4.1, 5.32, 6.4, 7.1, 8.12, 8.20,
  9.1, 10.11, 10.20, 11.4 and 11.13. The challenge restates the theorem as it is proved in Lean,
  together with copies of every definition that the statement uses, and depends only on Mathlib.
  The solution proves it from the library. [leanprover/comparator](https://github.com/leanprover/comparator)
  checks that the statements and every definition agree, that only the standard axioms are used,
  and replays the proofs with the Lean kernel and with nanoda, an independent kernel. The challenge
  of Theorem 5.32 also imports modules of CoarseGraining and EllipticRegularityLean, because its
  statement uses private instances of these libraries. See [`QSHAudit/README.md`](QSHAudit/README.md).
- **Continuous integration.** The **CI** workflow builds the library, rejects any warning, and runs
  the checker of the pinned statements and the axiom audit. The **Comparator audit** workflow runs
  the fifteen comparator pairs after each push to `main`.

## Building

Install [elan](https://github.com/leanprover/elan). The toolchain is pinned in
[`lean-toolchain`](lean-toolchain), and Lake fetches the dependencies.

```bash
lake exe cache get   # prebuilt mathlib
lake build
```

The dependencies are public repositories, pinned to exact revisions in
[`lakefile.lean`](lakefile.lean) and [`lake-manifest.json`](lake-manifest.json):

- Lean and mathlib `v4.35.0-rc2`.
- [CoarseGraining](https://github.com/scottnarmstrong/CoarseGraining), the homogenization library
  of Armstrong and Kuusi, at `310d1a6bab3ba2d398cdaffec32f3c9d4b5a24be`.
- [HighContrastHomogenization](https://github.com/scottnarmstrong/HighContrastHomogenization) at
  `7a13dbcd8d6609264a713373f5c69ceeac870472`.
- [EllipticRegularityLean](https://github.com/scottnarmstrong/EllipticRegularityLean) at
  `1e29da02bcc6e3c2359a5b8e0559e76d02ec4002`.
- [subdiffusive-process](https://github.com/nitromannitol/subdiffusive-process) at
  `4c6b8fa60357a07fd5713e5104a6cc70f8e432dc`, which brings
  [MarkovProcess](https://github.com/scottnarmstrong/MarkovProcess) at
  `666cda029098a1106914fc9fa7abd1727573284a`.

## Repository layout

```text
QuantitativeStochasticHomogenization.lean   the root module, importing all proof modules transitively
QuantitativeStochasticHomogenization/       namespace QSH
  Front/                 the chapters "Assumptions and Examples" and "Notation"
  Ch01/ ... Ch11/        the chapter statements and proofs
  Ch04/Opening.lean      the text of Chapter 4 before Section 4.1 (it states Theorem 4.1)
  AppA/ ... AppE/        the appendix statements and proofs
  Frozen/                the seven statements pinned for the formalization of the Einstein relation
  Meta/AxiomsAudit.lean  the axiom audit, compiled by `lake build`, not imported by the root
QSHAudit/                the comparator pairs, with copies of the definitions they use
scripts/                 the checker of the pinned statements and the warning checker
ROADMAP.md               every numbered result of the book, with its status
FROZEN.md                the pinned statements, with their hashes
CORRESPONDENCE.md        the correspondence between Lean and the book
DEVIATIONS.md            the departures from the printed proofs
```

## How this was built

The Lean code was written with AI assistance, using models from Anthropic (Claude) and OpenAI
(GPT), under the direction of Ahmed Bou-Rabee. Every proof is checked by the Lean kernel.

## Authors and citation

The Lean formalization is by **Ahmed Bou-Rabee**. To cite it, use [`CITATION.cff`](CITATION.cff).

## Licence

No licence has been chosen for this repository yet.
