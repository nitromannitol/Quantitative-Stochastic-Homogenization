# Roadmap

**Current priority.** The frozen statements needed by [einstein-relation-lean](https://github.com/nitromannitol/einstein-relation-lean), listed in [FROZEN.md](FROZEN.md): seven statements, E1–E7. All seven are proved with no hypothesis (`Ch05/Sec04/FrozenProved.lean`); their rows in FROZEN.md are in the state `proved` and point to these theorems, since a proof after the markers of a frozen file would close an import cycle, as explained in [README.md](README.md). The full-book list follows below.

## Numbering and status

The numbered results below are those of the Springer edition of the book (Armstrong, Kuusi and Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*, Grundlehren der mathematischen Wissenschaften 352, 2019), read from its text: definitions, theorems, propositions, lemmas and corollaries, by chapter and section. The counter of a chapter is shared with remarks, examples and exercises, which are not listed, so the numbers are not consecutive. The numbering differs from that of the arXiv version (arXiv:1705.05300v2), in which exercises have their own counter: for instance Proposition 5.14 here is Proposition 5.9 there. The appendices have no sections and one module each. In Appendix A, A.2 is a remark and A.6 an exercise.

A name in the second column is the one given in the heading of the result in the book. The statuses are `not started`, `in progress` (with the note `moving from einstein-relation-lean` when the work is being moved from that repository), `statement frozen` (the statement is registered in [FROZEN.md](FROZEN.md)), `proved` (for a definition: `defined`), with a pointer to [CORRESPONDENCE.md](CORRESPONDENCE.md) when the Lean statement differs from the book.

The book has **226 numbered results**: 38 theorems, 37 propositions, 124 lemmas, 6 corollaries and 21 definitions. 177 of them are proved or defined and 41 are in progress; the summary table below gives the counts by chapter and the sections below list the status of each result.

## Moving from einstein-relation-lean

- Moved: the `O_s` calculus of Appendix A (all its numbered results, Lemmas A.1, A.3–A.5 and A.7–A.12, proved), Definitions 4.7–4.9, Theorem 4.6, parts (i), (iii) and (iv), conditional on Propositions 4.10–4.12, and the semigroup property of the heat kernel (Chapter 4, opening).
- Moved, in the form used as the sublinear corrector input: Lemma 3.17, Lemma 6.1 and Proposition 6.2 (`sublinearCorrectors`), with the classification of `A₁` from the first-order Liouville theorem (`firstOrderLiouville`, proved). Also moved from einstein-relation-lean: the scalar distribution construction of Proposition 5.14 for compact smooth tests.

## Summary by chapter

| Chapter | Title | Numbered results | Proved or defined | In progress |
| --- | --- | --- | --- | --- |
| 1 | Introduction and Qualitative Theory | 12 | 12 | 0 |
| 2 | Convergence of the Subadditive Quantities | 12 | 12 | 0 |
| 3 | Regularity on Large Scales | 23 | 19 | 1 |
| 4 | Quantitative Description of First-Order Correctors | 25 | 21 | 3 |
| 5 | Scaling Limits of First-Order Correctors | 19 | 18 | 1 |
| 6 | Quantitative Two-Scale Expansions | 13 | 10 | 3 |
| 7 | Calderón–Zygmund Gradient L^p Estimates | 10 | 7 | 3 |
| 8 | Estimates for Parabolic Problems | 19 | 15 | 4 |
| 9 | Decay of the Parabolic Semigroup | 18 | 1 | 17 |
| 10 | Linear Equations with Nonsymmetric Coefficients | 16 | 16 | 0 |
| 11 | Nonlinear Equations | 12 | 12 | 0 |
| Appendix A | The O_s Notation | 10 | 10 | 0 |
| Appendix B | Function Spaces and Elliptic Equations on Lipschitz Domains | 16 | 5 | 7 |
| Appendix C | The Meyers L^{2+δ} Estimate | 9 | 9 | 0 |
| Appendix D | Sobolev Norms and Heat Flow | 5 | 3 | 2 |
| Appendix E | Parabolic Green Functions | 7 | 7 | 0 |
| | **Total** | **226** | **177** | **41** |

## Front matter

The chapters "Assumptions and Examples" and "Notation" state no numbered result. Modules: `Front/Assumptions.lean` and `Front/Notation.lean`. Status: not started.

## Chapter 1: Introduction and Qualitative Theory

### 1.1 A Brief and Informal Introduction to Homogenization, module `Ch01/Sec01BriefIntroduction.lean`

No numbered result.

### 1.2 The Subadditive Quantity μ and Its Basic Properties, module `Ch01/Sec02SubadditiveQuantity.lean` (proofs in `Ch01/Sec02/DirichletEnergyBounds.lean`, `Ch01/Sec02/DirichletEnergyMeasurability.lean`, `Ch01/Sec02/DirichletEnergyTests.lean`, `Ch01/Sec02/TestPoincare.lean`, `Ch01/Sec02/DirichletMinimizer.lean` and `Ch01/Sec02/Lemma11.lean`)

| Result | Name | Status |
| --- | --- | --- |
| Lemma 1.1 | Basic properties of μ | proved for bounded sets of positive measure (`lemma_1_1`: the matrix `a(U)` of (1.9)–(1.10), `coarseMatrix`; the subadditivity (1.11) for partitions by disjoint open sets; the existence, uniqueness and first variation (1.12) of the minimizer; the quadratic response (1.13)); see CORRESPONDENCE.md — printed route; FORM F-1.1-aU (DEVIATIONS.md) |

### 1.3 Convergence of the Subadditive Quantity, module `Ch01/Sec03ConvergenceOfSubadditiveQuantity.lean` (proofs in `Ch01/Sec03/ParallelogramQuadratic.lean`, `Ch01/Sec03/SubadditiveLimit.lean`, `Ch01/Sec03/DirichletEnergyCorrectorBounds.lean`, `Ch01/Sec03/LocalMeasurability.lean`, `Ch01/Sec03/TriadicPartition.lean`, `Ch01/Sec03/Proposition17.lean`, `Ch01/Sec03/MinimizerOscillation.lean` and `Ch01/Sec03/Proposition18.lean`)

| Result | Name | Status |
| --- | --- | --- |
| Definition 1.2 | Homogenized coefficients | defined (the limit (1.22) exists and equals `½ e·āe` with `ā` symmetric, `exists_homogenizedMatrix`; the bounds (1.25) for homogenization data, `HomogenizationData.homogenizedMatrixBounds`; see CORRESPONDENCE.md) |
| Proposition 1.7 |  | proved (`proposition_1_7`, for the Frobenius norm of matrices, with `C(d, Λ)` chosen before the law; `homogenizedMatrix`, and the modulus `ω` of (1.27), `omegaModulus`; the measurability (1.29), `measurable_dirichletEnergy_localSigma`); see CORRESPONDENCE.md |
| Proposition 1.8 |  | proved (`proposition_1_8`, for every choice of the minimizers, with `C(d, Λ)` chosen before the law; the estimate (1.35), `minimizer_setAverage_sq_le`); see CORRESPONDENCE.md |

### 1.4 Weak Convergence of Gradients and Fluxes, module `Ch01/Sec04WeakConvergenceOfGradientsAndFluxes.lean` (proofs in `Ch01/Sec04/Proposition111.lean`, `Ch01/Sec04/HatNegativeSobolev.lean`, `Ch01/Sec04/CubePoincare.lean`, `Ch01/Sec04/TriadicChildren.lean`, `Ch01/Sec04/Proposition112.lean`, `Ch01/Sec04/FluxAverage.lean`, `Ch01/Sec04/SubcubeAverages.lean`, `Ch01/Sec04/Proposition110.lean`, `Ch01/Sec04/Lemma113.lean`, `Ch01/Sec04/Corollary114.lean` and `Ch01/Sec04/Proposition115.lean`)

| Result | Name | Status |
| --- | --- | --- |
| Proposition 1.10 |  | proved (`proposition_1_10`, for every minimizer `v(·, □_m, p) = ℓ_p + u` with gradient `p + g`, with `C(d, Λ)` chosen before the law, `E(m)` of (1.39) for the Frobenius norm and the `Ĥ⁻¹` norm of a vector field the sum of the norms of its components; (1.49), `IsDirichletMinimizer.setAverage_flux_eq`); see CORRESPONDENCE.md |
| Proposition 1.11 |  | proved with a correction for `d = 4`: (1.41) for `d ≠ 4` (`proposition_1_11_of_ne_four`) and for `d = 4` with `C (m + 1) 3^{-m}` in place of `C 3^{-m}` (`proposition_1_11_four`), since the book's bound of the geometric sum does not hold there; in every dimension, the bound `C Σ_{n ≤ m} 3^{n-m}(3^{-dn/4} + ω(⌈n/2⌉))` of the proof (`proposition_1_11`) and the limit `E[E(m)] → 0` (`tendsto_integral_coarseDeviation`), with `E(m)` of (1.39), `coarseDeviation`; see CORRESPONDENCE.md |
| Proposition 1.12 | Multiscale Poincaré inequality | proved (`proposition_1_12`, with the normalized `Ĥ⁻¹(□_m)` norm of (0.31), `hatNegativeSobolevNorm`, and the normalized `H¹` norm of (0.26), `h1Norm`; the Poincaré inequality (1.43) on cubes, `setIntegral_sq_sub_setAverage_le`); see CORRESPONDENCE.md |
| Lemma 1.13 |  | proved (`lemma_1_13`, (1.44) for `H¹(□_m)` and (1.45) for `H¹₀(□_m)`, both with the `Ĥ⁻¹(□_m)` norm of the gradient); see CORRESPONDENCE.md |
| Corollary 1.14 |  | proved (`corollary_1_14`; in the conventions of the coarse-graining library, `exists_originCube_multiscalePoincare`) |
| Proposition 1.15 |  | proved with the corrected right side `C (3^{-2m} + E(m))^{1/2}` in (1.53), for `d ≥ 2` (`proposition_1_15`, module `Ch01/Sec04/Proposition115.lean`, with the normalized `W^{-2,q}` norm `negativeSobolevTwoNorm` of `AppB/NegativeSobolevTwo.lean`). A counterexample to the printed bound is in CORRESPONDENCE.md |
| Lemma 1.16 | Div-curl lemma | proved (for `d ≥ 2` and a bounded Lipschitz domain `U`, with the normalized norms of (0.29) and `C(U, q, d)`, `lemma_1_16_of_isLipschitzDomain`, module `Ch01/Sec04/LipschitzLemma116.lean`; on bounded open convex domains `lemma_1_16`, and with the constant `C(q, d, κ) D` on domains of diameter at most `D` and volume at least `κ D^d`, `lemma_1_16_quantitative`; both from `lemma_1_16_of_sobolevPoincare`, modules `Ch01/Sec04/DivCurlIdentity.lean`, `Ch01/Sec04/DivCurlBounds.lean` and `Ch01/Sec04/Lemma116.lean`); see CORRESPONDENCE.md |

### 1.5 Homogenization of the Dirichlet Problem, module `Ch01/Sec05HomogenizationOfDirichletProblem.lean` (proofs in `Ch01/Sec05/`)

| Result | Name | Status |
| --- | --- | --- |
| Theorem 1.17 |  | proved (for `d ≥ 2` and a bounded Lipschitz domain `U ⊆ □_0`, with `β` depending also on `U` and any constant symmetric `ā` with `Id ≤ ā ≤ Λ Id`, `TwoScale.theorem_1_17_of_isLipschitzDomain`, module `Ch01/Sec05/LipschitzTheorem117.lean`; on bounded open convex `U ⊆ □_0`, `theorem_1_17`, module `Ch01/Sec05/Theorem117.lean`; both from `TwoScale.theorem_1_17_of_estimates`; the quantity (1.56) `twoScaleDeviation` and its bound (1.57) `twoScaleDeviation_le`, module `Ch01/Sec05/TwoScaleDeviationBound.lean`); see CORRESPONDENCE.md |

## Chapter 2: Convergence of the Subadditive Quantities

### 2.1 The Dual Subadditive Quantity μ*, module `Ch02/Sec01DualSubadditiveQuantity.lean` (proofs in `Ch02/Sec01/DualEnergy.lean`, `Ch02/Sec01/DualMaximizer.lean`, `Ch02/Sec01/Lemma21.lean`, `Ch02/Sec01/DefectMaximizer.lean`, `Ch02/Sec01/Lemma22.lean` and `Ch02/Sec01/Lemma27.lean`; Theorem 2.4 in `Ch02/Sec01/DualEnergyMeasurability.lean`, `Ch02/Sec01/DefectTrials.lean`, `Ch02/Sec01/SkewCutoff.lean`, `Ch02/Sec01/CorrectorTrials.lean`, `Ch02/Sec01/CubeCorrectorDefect.lean`, `Ch02/Sec01/Theorem24Prelim.lean`, `Ch02/Sec02/Theorem24Printed.lean`, `Ch02/Sec02/Theorem24Printed2.lean` and `Ch02/Sec01/Theorem24.lean`)

| Result | Name | Status |
| --- | --- | --- |
| Lemma 2.1 |  | proved for bounded open convex sets (`lemma_2_1`: (2.9) with `dualityDefect`, the quantity `J` of (2.6), and `dualEnergy`, the quantity `μ*` of (2.1); the maximizer of (2.1) exists, `exists_isDualMaximizer`, and the maximizer of (2.9) is its difference with the minimizer of (1.7)); see CORRESPONDENCE.md |
| Lemma 2.2 | Basic properties of J | proved for bounded open convex sets (`lemma_2_2`: the matrices `coarseDualMatrix` `a*(U)` and `coarseDualInvMatrix` `a*⁻¹(U)`, (2.11)–(2.17)); see CORRESPONDENCE.md — printed route |
| Theorem 2.4 |  | proved for `Λ > 1` and the Frobenius norm (`theorem_2_4`, by the printed proof from Proposition 2.11: Lemma A.7, `osBound_dualityDefect_sub_two_integral`; (2.64), `estimate_2_64`; Lemma 2.7 and (2.65), `estimate_step_3`; the choice of `m`, `theorem_2_4_printed`; modules `Ch02/Sec02/Theorem24Printed.lean`, `Ch02/Sec02/Theorem24Printed2.lean`; `X ≤ A + O₁(θ)` is `OsBound P (X - A) 1 θ`); see CORRESPONDENCE.md |
| Lemma 2.7 |  | proved for bounded open convex sets (`lemma_2_7`, for the Frobenius norm); see CORRESPONDENCE.md |

### 2.2 Quantitative Convergence of the Subadditive Quantities, module `Ch02/Sec02QuantitativeConvergence.lean` (proofs in `Ch02/Sec02/Proposition211.lean`, `Ch02/Sec02/Proposition211Iteration.lean`, `Ch02/Sec02/Proposition211Iteration2.lean`, `Ch02/Sec02/Proposition211Iteration3.lean`, `Ch02/Sec02/Proposition211Iteration4.lean`, `Ch02/Sec02/Proposition211Iteration5.lean`, `Ch02/Sec02/DualityDefectMeasurable.lean`, `Ch02/Sec02/Lemma212.lean`, `Ch02/Sec02/Definition214.lean`, `Ch02/Sec02/MaximizerAverage.lean`, `Ch02/Sec02/DualEnergyLocal.lean`, `Ch02/Sec02/DualEnergyTranslation.lean`, `Ch02/Sec02/AdditivityDefect.lean`, `Ch02/Sec02/SubcubeMeanGradient.lean`, `Ch02/Sec02/SubcubeVariance.lean`, `Ch02/Sec02/Lemma213.lean`, `Ch02/Sec02/MaximizerMeasurability.lean`, `Ch02/Sec02/PartitionMeanGradient.lean`, `Ch02/Sec02/SubcubeDeviation.lean`, `Ch02/Sec02/Lemma215.lean`, `Ch02/Sec02/CubeCaccioppoli.lean` and `Ch02/Sec02/Lemma216.lean`)

| Result | Name | Status |
| --- | --- | --- |
| Proposition 2.11 |  | proved for `Λ > 1` (`proposition_2_11`, by the printed iteration: `F_n`, `F̃_n` and (2.61), `propIterFTilde_succ_le`; (2.56), `estimate_2_56`; (2.63), `propIter_estimate_2_63`; Lemma 2.7 and `â = ā`, `propIter_estimate_2_29`; modules `Ch02/Sec02/Proposition211Iteration.lean` to `Ch02/Sec02/Proposition211Iteration5.lean`); see CORRESPONDENCE.md — errata E-2.62a and E-2.56-alpha (DEVIATIONS.md) |
| Lemma 2.12 |  | proved for bounded open sets and partitions by open sets, for given maximizers (they exist on bounded open convex sets, `exists_isDefectMaximizer`) (`lemma_2_12`); see CORRESPONDENCE.md |
| Lemma 2.13 |  | proved (`lemma_2_13`, with `C` depending only on `d`; `τ_n` is `additivityDefect`, `var` is `vecVariance`); see CORRESPONDENCE.md |
| Definition 2.14 |  | defined for bounded open convex sets (`averagedDualMatrix`, the inverse of the entrywise expectation `expectedDualInvMatrix` of `a*⁻¹(U)`; (2.42), `averagedDualMatrix_bounds`); see CORRESPONDENCE.md |
| Lemma 2.15 |  | proved (`lemma_2_15`, for every choice of the maximizers, centered by the mean of `v - ℓ`); see CORRESPONDENCE.md |
| Lemma 2.16 |  | proved (`lemma_2_16`); see CORRESPONDENCE.md |

### 2.3 Quantitative Homogenization of the Dirichlet Problem, module `Ch02/Sec03QuantitativeDirichletHomogenization.lean` (proofs in `Ch02/Sec03/HatNormAlgebra.lean`, `Ch02/Sec03/HomogenizedInverse.lean`, `Ch02/Sec03/MaximizerHatBound.lean`, `Ch02/Sec03/CoarseDeviationOs.lean`, `Ch02/Sec03/Theorem217.lean`, `Ch02/Sec03/CoarseDeviationRate.lean` and `Ch02/Sec03/Theorem218.lean`)

| Result | Name | Status |
| --- | --- | --- |
| Theorem 2.17 |  | proved for `Λ > 1` (`theorem_2_17`, with `U = □_m` and every maximizer of (2.9); `X ≤ A + O₁(θ)` is `X ≤ A + Y` with one random variable `Y ≤ O₁(θ)` for all `p, q ∈ B₁`); see CORRESPONDENCE.md |
| Theorem 2.18 |  | proved (for `d ≥ 2`, `Λ > 1` and a bounded Lipschitz domain `U ⊆ □_0`, with `β` depending also on `U` and (2.72) for almost every coefficient field, `theorem_2_18_of_isLipschitzDomain`, module `Ch02/Sec03/LipschitzTheorem218.lean`; on bounded open convex `U ⊆ □_0`, `theorem_2_18`, module `Ch02/Sec03/Theorem218.lean`; both from `theorem_2_18_of_theorem_1_17`); see CORRESPONDENCE.md |

## Chapter 3: Regularity on Large Scales

### 3.1 Brief Review of Classical Elliptic Regularity, module `Ch03/Sec01ClassicalEllipticRegularity.lean` (proofs in `Ch03/Sec01/`)

| Result | Name | Status |
| --- | --- | --- |
| Proposition 3.2 | Harmonic approximation | proved, for `Λ > 1` (the hypothesis of Theorem 2.18), with (3.13) for almost every coefficient field and `X_s ≥ 1` real valued (`proposition_3_2`, module `Ch03/Sec01/Proposition32.lean`, with the Meyers estimate (3.14) on half balls `meyers_halfBall`, module `Ch03/Sec01/HalfBallMeyers.lean`); see CORRESPONDENCE.md |

### 3.2 A C^{0,1}-Type Estimate, module `Ch03/Sec02LipschitzTypeEstimate.lean`

| Result | Name | Status |
| --- | --- | --- |
| Theorem 3.3 | Quenched C^{0,1}-type estimate | proved, for `Λ > 1` (the hypothesis of Proposition 3.2), with (3.17)–(3.18) for almost every coefficient field and `X_s ≥ 1` real valued (`theorem_3_3`, module `Ch03/Sec02/Theorem33.lean`), from Proposition 3.2 and Lemma 3.4 with the approximations on half balls (`lemma_3_4_halfBall`); see CORRESPONDENCE.md |
| Lemma 3.4 |  | proved, for every symmetric `A` with `1 ≤ A ≤ Λ` (in particular `ā`), with a constant depending only on `α, K, d, Λ` (`lemma_3_4`, module `Ch03/Sec02/Lemma34.lean`; the proof needs the approximations only on the half balls, `lemma_3_4_halfBall`), from the harmonic expansion on balls (`harmonicExpansionBall`); see CORRESPONDENCE.md |
| Lemma 3.6 |  | proved, for every `k` and `α > 0`, with `Ā_k` the polynomials of degree at most `k` that are weakly `ā`-harmonic (`lemma_3_6`, module `Ch03/Sec02/Lemma36.lean`), and as printed, with `Ā_k` the space (3.23), as `lemma_3_6_growth` (module `Ch03/Sec02/HarmonicGrowth.lean`, which identifies (3.23) with these polynomials up to almost everywhere equality), from (3.24) at every order (`exists_harmonicPoly_scalarRms_ball_le`, module `Ch03/Sec02/HarmonicPolynomials.lean`), which rests on the pointwise derivative bounds for harmonic functions of the elliptic regularity library and the harmonicity of Taylor polynomials (Exercise 3.5, `laplacian_eval_taylorPoly`); the case `k = 1` is also `lemma_3_6_one`, module `Ch03/Sec02/Lemma34.lean`; for `α = 0`, `lemma_3_6_alpha_zero` at `θ = 1/4` (erratum E-3.6-alpha0, DEVIATIONS.md); see CORRESPONDENCE.md |

### 3.3 Higher-Order Regularity Theory and Liouville Theorems, module `Ch03/Sec03HigherOrderRegularityAndLiouville.lean`

| Result | Name | Status |
| --- | --- | --- |
| Theorem 3.8 | Higher regularity theory | in progress (case `k = 1`, the classification of `A₁`, proved as `firstOrderLiouville` from the harmonic approximation on ellipsoids `harmonicApproximation`; the case `k = 0`, (i)₀–(iii)₀ from Theorem 3.3, as `theorem_3_8_zero`, module `Ch03/Sec03/Theorem38Base.lean`; the implication (3.48) for every `k`, deterministic, from (3.50) and (ii)_k, as `implication_348`, module `Ch03/Sec03/Implication348.lean`, and (3.50) above the random scale of Proposition 3.2 with its combination with (3.48), `equation_3_50` and `implication_348_random`, module `Ch03/Sec03/Equation350.lean`, and (3.52), Step 1 of (3.46), `equation_3_52`, module `Ch03/Sec03/Equation352.lean`, and (3.53), `bound_353`, module `Ch03/Sec03/Bound353.lean`, with the reduction to homogeneous `q`, `homogeneousComponent_mem_harmonicPolys`, (3.46) for homogeneous `q`, `implication_346_homogeneous`, module `Ch03/Sec03/Implication346.lean`, with the limit of Step 2 without compactness, `solution_limit`, and statement (ii)₁ above a random scale, `theorem_3_8_ii_one`, module `Ch03/Sec03/Theorem38IIOne.lean`, and the estimate (iii')₁, `theorem_3_8_iii_prime_one`, module `Ch03/Sec03/Theorem38IIIPrimeOne.lean`, and statement (i)₁ above a random scale, (3.47) for `k = 1`, `theorem_3_8_i_one`, module `Ch03/Sec03/Theorem38IOne.lean`, with Steps 1–3 of the proof of (3.47) `exists_homogeneous_growth`, modules `Ch03/Sec03/GrowthIteration.lean` and `Ch03/Sec03/GrowthIterationHigher.lean`, and the linear functions of `Ch03/Sec03/LinearCoefficients.lean`, and statement (ii)₂ above a random scale, `theorem_3_8_ii_two`, module `Ch03/Sec03/Theorem38IITwo.lean`, and the estimate (iii')₂, `theorem_3_8_iii_prime_two`, through (3.48) above a random scale for every `k`, `iii_prime_of_ii`, modules `Ch03/Sec03/Theorem38IIIPrimeOne.lean` and `Ch03/Sec03/Theorem38IIIPrimeTwo.lean`, and statement (i)₂ above a random scale, `theorem_3_8_i_two`, through (3.47) for every `k ≥ 1`, deterministic, `implication_347`, module `Ch03/Sec03/Theorem38ITwo.lean`, with the growth iteration for every `k`, `exists_homogeneous_growth`, module `Ch03/Sec03/GrowthIterationHigher.lean`, and statement (iii)₁ above a random scale, `theorem_3_8_iii_one`, through (3.49) for every `k`, deterministic, `implication_349`, module `Ch03/Sec03/Theorem38IIIOne.lean`, and statements (i)_k, (ii)_k and (iii)_k for every `k` by induction over `k`, `theorem_3_8`, module `Ch03/Sec03/Theorem38AllK.lean`, with a random scale depending on `k`; and, as in the first paragraph of Remark 3.13, (i)₁–(iii)₁ on balls centred at a lattice point, `theorem_3_8_i_one_lattice`, `theorem_3_8_ii_one_lattice`, `theorem_3_8_iii_one_lattice`, module `Ch03/Sec03/Theorem38Lattice.lean`, with the translation of the statements, module `Ch03/Sec03/Theorem38Translate.lean`, and on balls centred at every `x ∈ ℝ^d` with one jointly measurable scale `X(a, x)`, `theorem_3_8_i_one_at`, `theorem_3_8_ii_one_at`, module `Ch03/Sec03/Theorem38Round.lean`, and `theorem_3_8_iii_one_at`, module `Ch03/Sec03/Theorem38RoundIII.lean` (the 2-Lipschitz regularity (3.84) of the scale is not part of them); and one exponent with one random scale for every `k`, `theorem_3_8_uniform`, module `Ch03/Sec03/Theorem38UniformScale.lean` (route deviation, erratum E-T38c-enlarge); and (3.76), (3.42) for every `k` almost surely, by induction on `k`, `equation_3_76`, `equation_3_42`, module `Ch03/Sec03/Theorem38DimensionInduction.lean` (dimensions modulo a.e. equality; `k = 0` included); see CORRESPONDENCE.md) |
| Lemma 3.9 |  | proved (`lemma_3_9`, module `Ch03/Sec03/Lemma39Proof.lean`, with `A[p]` and `A_k[p]` as `IsSourceSolutionBall` and `solutionGrowthSpaceSource`, module `Ch03/Sec03/Lemma39.lean`: one exponent `δ(s, d, Λ)` and one random scale `X_s ≤ O_s(C)` for every `k`, by the printed route, the proof of (3.46) with the right-hand side `-∇·(ā∇p)`: (3.52) for it, `equation_3_52_source`, and Step 2 by compactness, `implication_346_source`; see CORRESPONDENCE.md) |
| Corollary 3.10 | Higher regularity theory, generalized | proved (`corollary_3_10`, `corollary_3_10_affine`, module `Ch03/Sec03/Corollary310.lean`: (i)_k, (ii)_k and (iii)_k with one `δ` and one random scale for every `k`, by the printed route; (3.79) with the scale `R^{j+2}`, erratum E-3.10-scale; (3.80), the dimension count modulo a.e. equality, `equation_3_80`, module `Ch03/Sec03/Corollary310Dimension.lean`; see CORRESPONDENCE.md) |

### 3.4 The First-Order Correctors, module `Ch03/Sec04FirstOrderCorrectors.lean`

| Result | Name | Status |
| --- | --- | --- |
| Definition 3.14 | Stationary random field | defined (`IsStationaryRandomField`, module `Ch03/Sec04/StationaryFields.lean`; the gradient of a corrector is one, `Corrector.isStationaryPotentialField_grad`) |
| Definition 3.15 | Stationary random potential field | defined (`IsStationaryPotentialField`, module `Ch03/Sec04/StationaryFields.lean`, with `H¹_loc(ℝ^d)` as a weak gradient on `ℝ^d` square integrable on balls together with its potential; the gradients of the correctors belong to `L²_pot`, `Corrector.isStationaryPotentialField_grad`) |
| Lemma 3.16 |  | proved (every law satisfying (0.10)–(0.11) has correctors with jointly measurable stationary gradients and homogenization data, `homogenizationDataExists`; the gradients of `A₁` are the corrected fields for all homogenization data, `ae_gradientsOfA1AreCorrected_of_liouville` with `firstOrderLiouville`, and by the printed route `ae_gradientsOfA1AreCorrected_printed` with `firstOrderLiouville_printed`; `homogenizationDataExists` by the printed route, modules `Ch03/Sec04/Lemma316*.lean`; see CORRESPONDENCE.md) — printed route (RW-3.16 closed for the lemma; `firstOrderLiouville` stays for its other users until the refactor) |
| Lemma 3.17 |  | proved (`lemma_3_17`, module `Ch03/Sec04/Lemma317.lean`): (3.85), (3.86) and (3.87) on one scale `X_s ≤ O_s(C(s, d, Λ))` above which Theorem 3.8 (i)₁ and the harmonic approximation (3.13) of Proposition 3.2 hold; the book's "X_s as in Theorem 3.8" is read as a scale for (i)₁ that also dominates the scale of Proposition 3.2; the earlier forms `lemma_3_17_*` remain; see CORRESPONDENCE.md — |
| Remark 3.19 | Pointwise bounds for scalar equations | proved (`remark_3_19`, module `Ch03/Sec04/Remark319.lean`: (3.94) with `β(d, Λ)`, `C(d, Λ)` chosen before `s`, by the printed route; see CORRESPONDENCE.md) |
| Proposition 3.21 |  | proved as printed, with constants chosen before the law and at every center (`uniformGaussianCorrectorRate` = `proposition_3_21_printed`): Lemma 3.22 with `β = 2d`, `ψ = exp(−|x|²/4)` and Lemma 3.17 (3.85) under the printed `t`-integral; modules `Ch03/Sec04/Proposition321Printed.lean`, `Proposition321Printed2.lean`, `Proposition321Printed3.lean`, `Ch04/Sec01/UniformGaussianRatePrelim.lean`, `Ch04/Sec01/UniformGaussianRate.lean`; see CORRESPONDENCE.md |
| Lemma 3.22 |  | proved in the printed class ψ ∈ W^{k,p'}_loc (`QSH.lemma_3_22_sobolev`, statement `Lemma322SobolevStatement` approved qa-362, modules `Ch03/Sec04/Lemma322SobolevProof.lean`, `Ch03/Sec04/Lemma322Sobolev.lean`), with the added hypothesis f ∈ L^p_loc (not printed, forced by the Lebesgue pairing) and the constant C(d, k, β) (erratum E-3.22-C); the form with ψ smooth is `QSH.lemma_3_22` (`Ch03/Sec04/Lemma322.lean`); see CORRESPONDENCE.md |
| Lemma 3.23 |  | proved (`lemma_3_23`, (3.106)–(3.108) with the rate `C exp(-c r²)`, `c = 4π²`, and constants chosen before the law, for the homogenization data of Proposition 3.21, from the periodized heat kernel bound `periodizationError_le_exp` and `expectedAveragesBounds_of_energy_and_rate`; see CORRESPONDENCE.md) |

### 3.5 Boundary Regularity, module `Ch03/Sec05BoundaryRegularity.lean`

| Result | Name | Status |
| --- | --- | --- |
| Theorem 3.26 | Quenched C^{0,1}-type estimate, boundary version | proved (`QSH.theorem_3_26`, Ch03/Sec05/Theorem326Final.lean; see CORRESPONDENCE.md) |
| Lemma 3.29 |  | proved (`Lemma329.lemma_3_29`, Ch03/Sec05/Lemma329.lean; see CORRESPONDENCE.md) |
| Lemma 3.30 |  | proved (`QSH.lemma_3_30`, Ch03/Sec05/Lemma330.lean; see CORRESPONDENCE.md) |
| Lemma 3.31 | Harmonic approximation, boundary version | proved (`QSH.lemma_3_31`, Ch03/Sec05/Lemma331Final.lean; see CORRESPONDENCE.md) |
| Lemma 3.32 |  | proved (`QSH.lemma_3_32`, Ch03/Sec05/Theorem326Final.lean; see CORRESPONDENCE.md) |
| Lemma 3.35 |  | not started |
| Lemma 3.37 |  | not started |
| Theorem 3.38 | Higher regularity theory in half spaces | not started |

### 3.6 Optimality of the Regularity Theory, module `Ch03/Sec06OptimalityOfRegularityTheory.lean`

| Result | Name | Status |
| --- | --- | --- |
| Lemma 3.40 |  | proved (`lemma_3_40`, modules `Ch03/Sec06/Lemma340.lean`, `Ch03/Sec06/CheckerboardSolution.lean`; α = π/(2 arccos(−3/5)); see CORRESPONDENCE.md) |

## Chapter 4: Quantitative Description of First-Order Correctors

### Opening of the chapter, module `Ch04/Opening.lean`

| Result | Name | Status |
| --- | --- | --- |
| Theorem 4.1 |  | in progress ((4.2) and (4.3) for every `s ∈ (0, 2)`, every homogenization datum, constants chosen before the law (`theorem_4_1_gradient`, `theorem_4_1_flux`); (4.4) for `s ∈ (0, 1)` (`theorem_4_1_energy`); (4.5) for `d ≥ 3` (`theorem_4_1_stationaryCorrector`); (4.6) in `d = 2` (`theorem_4_1_oscillation_ball`); (4.7) with `log` in place of `log^{1/2}` (`theorem_4_1_oscillation_log`); the frozen statement E1 also follows from (4.2) (`averagedCorrectorGradient_of_theorem_4_1_gradient`). Open: (4.4) for `s ∈ [1, 2)`, which the book's argument does not reach (not shown false), and (4.7) with `log^{1/2}`, whose proof goes through Proposition 4.27; see CORRESPONDENCE.md) |

### 4.1 The Energy Quantity J₁ and Its Basic Properties, module `Ch04/Sec01EnergyQuantityJ1.lean`

| Result | Name | Status |
| --- | --- | --- |
| Definition 4.2 | Nondegeneracy at Ψ | defined (`J1Nondegenerate`, module `Ch04/Sec01/Lemma44.lean`) |
| Proposition 4.3 |  | proved, from Proposition 3.21, with an explicit constant (`flucEstimateAt_of_gaussianCorrectorRate`, `proposition43_at`) and with constants chosen before the law for bounded jointly measurable versions of `J₁` (`uniformBaseFluctuation_holds`); see CORRESPONDENCE.md |
| Lemma 4.4 | Basic properties of J₁ | proved, almost surely, for the masks `Ψ ≥ 0` with `∫ Ψ = 1` on which the gradients of `A₁` form a `d`-dimensional subspace of `L²(Ψ)` (`J1Mask`, which holds almost surely for the heat kernel masks, `ae_j1Mask_heatKernel`), with the constants `16` and `16 Λ` in (4.17)–(4.18) and the factor `½` in the left inequality of (4.15) (`lemma_4_4`, module `Ch04/Sec01/Lemma44.lean`); see CORRESPONDENCE.md |
| Definition 4.5 | Minimal scale 𝒴ₛ | defined (`IsMinimalScale P S s δ μ C Y`: `Y(a, x) ≥ 1` jointly measurable, `O_s(C)` at every `x`, and `r ≥ Y(a, x)` gives the conclusions of Theorem 3.8 (i)₁–(iii)₁ on balls centred at `x`, of Proposition 3.21 and of Proposition 4.3 at `Φ_{x,r}`; existence with the exponents and the constant chosen before the law, `exists_isMinimalScale`, module `Ch04/Sec01/Definition45.lean`; the inclusions (4.25), `gradA1Ball_inclusions`, module `Ch04/Sec01/MinimalScaleInclusions.lean`; the bound (4.24) is `OsBound.indicator_le_of`; see CORRESPONDENCE.md) |

### 4.2 The Additive Structure of J₁, module `Ch04/Sec02AdditiveStructureOfJ1.lean`

| Result | Name | Status |
| --- | --- | --- |
| Theorem 4.6 | The additive structure of J₁ | proved (Proposition 4.10 input: RW-4.10): (i)–(iii) proved, with Proposition 4.11 by the printed route (`uniformLocalizationEstimates_holds`, qa-334c); (iv) proved in the book's range (`uniformLocalizationJ1Full_holds`, the frozen statement `UniformLocalizationJ1Full`, module `Ch04/Sec02/Theorem46Corner2.lean`), by Step 4 as printed from Proposition 4.11 by the printed route (Lemmas 4.21-4.22 from (4.91), `flucApproximationEstimates_holds`). Parts (i)–(iii) with constants chosen before the law: (i) `uniformAdditivityJ1_holds`, (ii) `uniformExpectationJ1_holds` (module `Ch05/Sec04/UniformExpectationJ1.lean`), (iii) `uniformFluctuationJ1_holds` (the statements `UniformAdditivityJ1`, `UniformExpectationJ1`, `UniformFluctuationJ1`); part (iv) for `s ∈ (0, 2)`, `δ, ε > 0`, `γ = (d/s ∧ (d/2(1+δ) + δ)) − ε`, with one localized energy for every law and the constant chosen before the law, and with the corner `s ≤ 1`, `γ ≥ d` excluded by hypothesis (`uniformLocalizationJ1_holds`, the statement `UniformLocalizationJ1`, from `uniformLocalizationJ1Full_holds`, module `Ch04/Sec02/Theorem46Corner2.lean`), and in the form (5.85), the frozen statement E6 (`localizedEnergy_holds`), for `s ∈ (1, 2)` and `d(1+δ)/2 < γ < d/s ∧ (d(1+δ)/2 + δ)`; (5.58) with a constant chosen before the law (`uniformEnergyEstimate_holds`); the earlier forms conditional on the inputs of the bootstrap (`theorem46_expectation_and_558`, `estimate558_of_law`) remain; see CORRESPONDENCE.md |
| Definition 4.7 | Add(s, α) | defined (see CORRESPONDENCE.md) |
| Definition 4.8 | Fluc(s, α) | defined (see CORRESPONDENCE.md) |
| Definition 4.9 | Loc(s, δ, α) | defined (see CORRESPONDENCE.md) |
| Proposition 4.10 | Improvement of additivity | proved, for bounded jointly measurable versions of `J₁` and with constants chosen before the law, with (4.70) (`uniformImprovementOfAdditivity_holds`, `uniformExpectationEstimates_holds`), from Proposition 3.21 and the heat identity (H) (`uniformGaussianInputs_holds`); also: the heat identity (H) of the route and the pathwise heat bound for every law and all homogenization data, `heatPathwiseBound_of_lawHypotheses`, with a kernel of mass `(d + 1)/u` in `exists_heatPathwiseKernel`; (5.58) for every law from Proposition 3.21, the Borel joint measurability of `J1Heat` and the conclusions of Propositions 4.11 and 4.12, `estimate558_of_law`, with a constant that depends on the law; with constants chosen before the law, the Borel measurability being replaced by bounded jointly measurable versions of `J₁`, from Proposition 3.21 with constants chosen before the law and the heat identity, `uniformImprovementOfAdditivity_of_gaussianInputs`; see CORRESPONDENCE.md — route deviation, rework pending (DEVIATIONS.md) |
| Proposition 4.11 | Localization estimates | proved, at the exponents of the bootstrap, with constants chosen before the law, for bounded jointly measurable versions of `J₁` (`uniformLocalizationEstimates_holds`), by the printed route: `Fluc(s, α)` feeds Lemma 4.21 directly and the localized families are built at the same `α`, from Lemmas 4.21-4.22 on the classes `FlucLaw` (`uniformLocalizationEstimates_of_flucApproximation`, `flucApproximationEstimates_holds`; RW-4.11 reworked, qa-334c); the earlier form from the single-slope estimate on the classes of laws with the linear estimate (`uniformLocalizationEstimates_of_linearSlope`) remains; see CORRESPONDENCE.md |
| Proposition 4.12 | Fluctuation estimates | proved, with the constant of the conclusion chosen before the law (`exists_flucEstimateAt_of_add_local`; see CORRESPONDENCE.md) |

### 4.3 Improvement of Additivity, module `Ch04/Sec03ImprovementOfAdditivity.lean`

| Result | Name | Status |
| --- | --- | --- |
| Lemma 4.13 |  | proved, from `Fluc(s, α)` with the constant chosen before the law, for bounded jointly measurable versions of `J₁`, with the linear estimate (`exists_uniform_commutator_linear_of_fluctuations`, through `exists_uniform_commutator_of_fluctuations` with Proposition 3.21 and the expectations (1)); and the printed form (4.34), the supremum `H_r(z)` over `A₁(Φ_{z,r})` of `|∫Φ_{z,r}(a − ā)∇u|`, `commutatorSup`, `lemma_4_13`, module `Ch04/Sec03/Lemma413Sup.lean`; see CORRESPONDENCE.md — route deviation, rework pending (DEVIATIONS.md) |
| Lemma 4.14 |  | proved (`lemma_4_14`: (4.45), `0 ≤ H_r(x) ≤ C` for every coefficient field and `H_r(x) = O_s(C r^{-α})`; (4.46) for every coefficient field, `u ∈ A₁` and `ψ ∈ H¹` with compact support; modules `Ch04/Sec03/Lemma414.lean`, `Ch04/Sec03/Lemma414Bound.lean`, `Ch04/Sec03/Lemma414Flux.lean`, `Ch04/Sec03/Lemma414Gradient.lean`; see CORRESPONDENCE.md) |
| Lemma 4.15 |  | proved (`lemma_4_15`: (4.47) at every centre `z` (the book prints `z = 0`), the left side `smoothingDefect a z R r` as an `AEOsBound` at the exponent `s/2`; module `Ch04/Sec03/Lemma415.lean`, steps in `Ch04/Sec03/Lemma415*.lean`, `Ch04/Sec03/CommutatorJointMeasurable.lean` and `Ch04/Sec01/MinimalScaleMaximizers.lean`; see CORRESPONDENCE.md) |
| Lemma 4.16 |  | proved (`lemma_4_16`: for the corrector gradient, at every centre `x`, from `lemma_4_15`; `ξ(∞) = 0` from Proposition 3.21 at the centre instead of the ergodic theorem; module `Ch04/Sec03/Lemma416.lean`, steps in `Ch04/Sec03/Lemma416Steps.lean`; see CORRESPONDENCE.md) |
| Lemma 4.17 |  | proved (`lemma_4_17`: at every centre `x`, for every almost-sure family of maximizers, from Lemma 4.16; the left side of (4.59) is almost surely measurable, `aemeasurable_lemma_4_17_lhs`; module `Ch04/Sec03/Lemma417.lean`, steps in `Ch04/Sec03/Lemma417Average.lean`, `Lemma417Fluctuation.lean`, `Lemma417Slope.lean`, `Lemma417Measurable.lean`; see CORRESPONDENCE.md) |

### 4.4 Localization Estimates, module `Ch04/Sec04LocalizationEstimates.lean`

| Result | Name | Status |
| --- | --- | --- |
| Lemma 4.19 | Multiscale Poincaré inequality, heat kernel version | proved (`lemma_4_19`, (4.72) for the heat extension `w(t) = Φ(t) ∗ f` of every `f` with `∫ Ψ_R f² < ∞`, `Ch04/Sec04/Lemma419.lean`; see CORRESPONDENCE.md) |
| Lemma 4.20 |  | proved at the origin (`lemma_4_20`, modules `Ch04/Sec04/Lemma420.lean`, `Ch04/Sec04/Lemma420Steps.lean`; route deviations, errata L420-4.82 and E-4.20-scale; for Lemma 4.21 the finite-ball observation `finiteBallObservation_of_compactTests` remains the form used; see CORRESPONDENCE.md) |
| Lemma 4.21 |  | proved as printed, (4.91) for the printed class A₁(Φ_r) (`lemma_4_21_printed`, module `Ch04/Sec04/Lemma421PrintedStatement.lean`, route audit qa-r18); also proved, on the classes of laws with the linear estimate at an exponent above the construction exponent, with constants chosen before the law (`uniformLinearSlopeEstimates_holds`), and (5.85): the frozen statement E6 with no hypothesis (`localizedEnergy_holds`); the single-slope estimate from the excess decay of one slope in high contrast (`ballExcessDecay`), the observation of the smoothed correctors (`smoothedCorrectorObservation_of_gaussianGradient`) and the finite-ball observation (`slopeEstimateOnClass_of_linear_finiteBall`), the finite-ball observation from the estimate with compact tests (`finiteBallObservation_of_compactTests`, `compactTestFiniteBall`), and (5.85) from the single-slope estimate (`localizedEnergy_of_linearSlope`, `localizedEnergy_of_compactTests`); see CORRESPONDENCE.md — route deviation, rework pending (DEVIATIONS.md) |
| Lemma 4.22 |  | proved as printed: the frozen statement (`lemma_4_22`, module `Ch05/Sec04/Lemma422.lean`) from (4.91) (`flucApproximationEstimates_holds`, `Ch04/Sec04/Lemma421Bridge.lean`) and the perturbation of the supremum over `V_r^δ`; the deterministic form `abs_J1Heat_sub_localizedJ1_le` and (5.85) (`localizedEnergy_holds`) as before; see CORRESPONDENCE.md |

### 4.5 Fluctuation Estimates, module `Ch04/Sec05FluctuationEstimates.lean`

| Result | Name | Status |
| --- | --- | --- |
| Lemma 4.23 |  | proved (`lemma_4_23`), printed route |

### 4.6 Corrector Estimates in Weak Norms, module `Ch04/Sec06CorrectorEstimatesInWeakNorms.lean`

| Result | Name | Status |
| --- | --- | --- |
| Theorem 4.24 | Corrector estimates in W^{-α,p} | in progress ((4.126) with `p = 2`, constants chosen before the law: for integer `m > d/2` at every exponent `s ∈ (0, 2)` (`negativeSobolevCorrectorAt_holds`; at `s = 1` it is the frozen statement E7, `negativeSobolevCorrector_holds`); for integer `0 < m < d/2`, `O_{2+δ}(C ε^m)` (`negativeSobolevCorrectorBelow_holds`); at `m = d/2`, `O_s(C ε^{d/2} |log ε|^{1/2})` for `s ∈ (0, 2)` (`negativeSobolevCorrectorCritical_holds`). Open: `p ≠ 2`, non-integer orders, and the rescaled form (4.149), held because only Proposition 4.27 uses it; see CORRESPONDENCE.md. Non-integer orders at the critical exponent (α − ⌊α⌋)·p/(p−1) = 1 are excluded (statement erratum D6-frac; lc-coord ruling 2026-12-09T04:00Z for Theorem 4.24, option (a)).) |
| Lemma 4.25 |  | in progress ((4.137) for `α ∈ (0, d/2]`, `s < 2` (`lemma_4_25`); the variational form at `α = d` (`lemma_4_25_variational`); (4.138) for `α ≤ d/2`, `s < 1` (`lemma_4_25_energy`). Open: (4.138) for `s ∈ [1, 2)`. The book's argument gives `s < 1`, and the bound is not shown false. For `α > d/2` the book's proof step (4.140) is wrong and the statement is expected to fail; see CORRESPONDENCE.md) |

### 4.7 Corrector Oscillation Estimates in Two Dimensions, module `Ch04/Sec07CorrectorOscillationInTwoDimensions.lean`

| Result | Name | Status |
| --- | --- | --- |
| Proposition 4.27 |  | not started (its step (4.165) uses Lemma 4.25 for `α > d/2`, whose proof step (4.140) is wrong, so the book's proof is incomplete; Theorem 4.1 (4.7) with `log^{1/2}` in `d = 2`, Remark 4.28 (4.169) and (6.16) rest on it; (4.148) gives `log` in place of `log^{1/2}`; see CORRESPONDENCE.md) |

## Chapter 5: Scaling Limits of First-Order Correctors

### 5.1 White Noise and the Gaussian Free Field, module `Ch05/Sec01WhiteNoiseAndGaussianFreeField.lean`

| Result | Name | Status |
| --- | --- | --- |
| Definition 5.1 | Scalar white noise | defined (`QSH.WhiteNoise.IsScalarWhiteNoise`, module `Ch05/Sec02/WhiteNoiseL2.lean`), with existence for every dimension and nonnegative variance, `QSH.WhiteNoise.exists_isScalarWhiteNoise`; see CORRESPONDENCE.md |
| Lemma 5.2 | Cramér–Wold lemma | proved, for `ℝ^d`-valued random variables on possibly different probability spaces (`lemma_5_2_tendstoInDistribution`, `lemma_5_2_map_eq`, module `Ch05/Sec01/Lemma52.lean`), from Lévy's continuity theorem and the uniqueness of characteristic functions in Mathlib; see CORRESPONDENCE.md |
| Definition 5.5 | Vector white noise | defined (`WhiteNoise.IsVectorWhiteNoise`); existence for a nonnegative symmetric `Q` (Exercise 5.6) proved (`WhiteNoise.exists_isVectorWhiteNoise`) |
| Definition 5.8 | Gradient GFF | defined (`WhiteNoise.IsGradientGFF`, with the projection `P_ā` of (5.11) as the relation `WhiteNoise.IsHelmholtzProjection`, `u` in the homogeneous space `Ḣ¹(ℝ^d)`; an earlier form asked `u ∈ L²(ℝ^d)` and could not be satisfied; see CORRESPONDENCE.md) |
| Lemma 5.10 |  | proved (`lemma_5_10`, module `Ch05/Sec01/Lemma510.lean`), with the smoothness of line integrals of smooth compactly supported functions (`contDiff_setIntegral_add_smul`); see CORRESPONDENCE.md |

### 5.2 Explicit Constructions of Random Fields, module `Ch05/Sec02ExplicitConstructionsOfRandomFields.lean`

| Result | Name | Status |
| --- | --- | --- |
| Proposition 5.14 | Construction of white noise | in progress (the corrected smooth-test form of (5.20), `QSH.WhiteNoise.SmoothUnitBallSobolevMajorant`, is proved (`QSH.WhiteNoise.smoothUnitBallSobolevMajorant`): a joint law of scalar white noise and a measurable `O₂(C(d, α))` majorant bounding every smooth test supported in the unit ball with `‖f‖_{W^{α,1}} ≤ 1`, for every `α > d/2`, by the book's construction from the Haar coefficients (Steps 1-2, (5.29)-(5.38)); scalar white noise also exists by another construction (`QSH.WhiteNoise.whiteNoiseExistence`). Open: the extension to compactly supported `W^{α,1}` tests and to every ball, i.e. `W ∈ W^{-α,∞}_loc`); see CORRESPONDENCE.md |
| Lemma 5.16 |  | proved, in the reading of Remark 5.17 (`QSH.WhiteNoise.lemma_5_16`, module `Ch05/Sec02/Lemma516.lean`): for `α < d/2`, almost every sample of scalar white noise is unbounded on the smooth tests supported in `B₁` with `‖f‖_{W^{α,∞}} ≤ 1` (`smoothSobolevInftyNorm`), with the printed scaling corrected (variance `ε^{2d}`); see CORRESPONDENCE.md |
| Proposition 5.21 | Construction of gradient GFF | proved for smooth tests supported in the unit ball, with C(d, α) uniform in ā (`QSH.WhiteNoise.smoothUnitBallGradientGFFMajorant`, module `Ch05/Sec02/Proposition521.lean`; Steps 1-3 as printed in the C^N form (FORM qa-275c, erratum E-5.21-mesh), the limit r → ∞ by the translation remark, the Helmholtz projection on L² (5.9)-(5.11) as a filled gap, (5.48) by erratum E-5.21-U; route audit qa-r19); the extension to W^{α,1} tests and balls B_R is not formalized; see CORRESPONDENCE.md and DEVIATIONS.md) |

### 5.3 Heuristic Derivation of the Scaling Limit, module `Ch05/Sec03HeuristicScalingLimit.lean`

| Result | Name | Status |
| --- | --- | --- |
| Definition 5.23 | Coarsened coefficients | defined (`coarsenedCoefficient`, by its entries `p = e_j`, `p' = e_k` in (5.62); (5.62) for all `p, p'` where `A₁` has the structure (4.12), `dot_coarsenedCoefficient_mulVec`; see CORRESPONDENCE.md) |
| Lemma 5.24 |  | proved, (5.63)-(5.64) for every `s ∈ (0, 2)` (`QSH.lemma_5_24`, module `Ch05/Sec03/CoarsenedCoefficientEstimatesAll.lean`), with the deterministic bound `H_r ≤ C` (`QSH.coarseFluxDefect_le_const`); the `s = 1` instance is the frozen statement E5 (`coarsenedCoefficientEstimates_holds`), from (5.58) with a constant chosen before the law (`uniformEnergyEstimate_holds`) and the first-order Liouville theorem; see CORRESPONDENCE.md |

### 5.4 A Central Limit Theorem for J₁, module `Ch05/Sec04CentralLimitTheoremForJ1.lean` (the notation (5.79) and Lemmas 5.27, 5.28 and 5.30 in `Ch05/Sec04/NearGaussian.lean`)

| Result | Name | Status |
| --- | --- | --- |
| Proposition 5.25 |  | proved (`proposition_5_25`, module `Ch05/Sec04/Proposition525.lean`, with the trimmed blocks of `Ch05/Sec04/TrimmedBlocks.lean`; see CORRESPONDENCE.md) |
| Theorem 5.26 |  | proved (`theorem_5_26`, module `Ch05/Sec04/Theorem526.lean`, steps 1-12 in `Ch05/Sec04/Theorem526*.lean`; step 2 by erratum E-5.26-S2 and step 12 by erratum E-5.26-S12, see DEVIATIONS.md and CORRESPONDENCE.md) |
| Lemma 5.27 |  | proved (`lemma_5_27`, for the notation (5.79), `IsNearGaussian`; see CORRESPONDENCE.md) |
| Lemma 5.28 |  | proved (`lemma_5_28`, for independent `X : Fin k → Ω → ℝ`; see CORRESPONDENCE.md) |
| Lemma 5.29 |  | proved: (i)-(iii) for centered local additive fields, and for the localized energy the frozen statements E4, E2 and E3 with no hypothesis (`blockCLT_holds`, `blockBoundary_holds`, `blockChange_holds`), from Theorem 4.6 (i) with constants chosen before the law (`uniformAdditivityJ1_holds`, `blockCLT_of_uniformAdditivity`, `blockBoundary_of_uniformAdditivity`, `blockChange_of_uniformAdditivity`); see CORRESPONDENCE.md |
| Lemma 5.30 |  | proved (`lemma_5_30`, for `s ∈ (1, 2]`, with Hölder's inequality for exponential moments, `log_integral_exp_add_le`; see CORRESPONDENCE.md) |

### 5.5 Convergence of the Correctors to a Gaussian Free Field, module `Ch05/Sec05ConvergenceToGaussianFreeField.lean`

| Result | Name | Status |
| --- | --- | --- |
| Theorem 5.32 | Scaling limit of the corrector | proved for test fields `F ∈ C_c^∞` (ruling R3, item 8: (5.137) jointly with (5.77)-(5.78), `theorem_5_32_testFunctions`, module `Ch05/Sec05/Lemma535.lean`, from `theorem_5_32_testFunctions_of_lemma_5_35`, modules `Ch05/Sec05/Theorem532*.lean`; the convergence in `H^{-γ}_loc` (tightness) is not part of the statement; see CORRESPONDENCE.md) |
| Lemma 5.35 |  | proved (`lemma_5_35`, module `Ch05/Sec05/Lemma535.lean`, with steps 1-2 in `Ch05/Sec05/Lemma535Steps.lean` (the centring is a filled gap) and step 4 in `Ch05/Sec05/Lemma535Limit.lean`; see CORRESPONDENCE.md) |
| Lemma 5.36 |  | proved in corrected form (`QSH.lemma_5_36` and the rescaled `QSH.lemma_5_36_rescaled`, module `Ch05/Sec05/Lemma536.lean`): the bound `O_s(C ‖∇ψ‖_{L¹} r^{-d/2-κ})` with the `L¹` weight, (5.129) only for `\|x\| ≥ 1` and `ψ` not identically 0, for every `s < 2` with the book's `κ`; the printed form without the weight is false; see CORRESPONDENCE.md |

## Chapter 6: Quantitative Two-Scale Expansions

### 6.1 The Flux Correctors, module `Ch06/Sec01FluxCorrectors.lean`

| Result | Name | Status |
| --- | --- | --- |
| Lemma 6.1 |  | proved for `d ≥ 2` and every `Λ ≥ 1` (`lemma_6_1`, module `Ch06/Sec01/Lemma61.lean`): `∇S_{e,ij} ∈ L²_pot` for every `e`, (6.8) with one majorant per law for all unit slopes, (6.9) for `0 < s < 2`, the weak identity (6.10) with the corrected sign, (6.5) up to a spatial constant, and (6.6) for the pointwise skew representative with the same gradient; assembled from `exists_fluxCorrector_gradient_unitBall_tail`, `exists_fluxCorrector_gradient_gaussian_decay`, `FluxCorrector.isStationaryPotentialField_grad`, `FluxCorrector.ae_weakPoisson_all_slopes`, `FluxCorrector.ae_add_transpose_eq_const` and `FluxCorrector.ae_hasWeakDivergence_homogenized_all_slopes` and their unit-ellipticity forms. The vector Hessian estimates (6.11) of the proof are `exists_corrector_flux_heatHessian_vector_bounds`. See CORRESPONDENCE.md |
| Proposition 6.2 | Flux corrector estimates | in progress (for `d ≥ 2` and `Λ > 1`, the simultaneous all-unit-slope bound (6.13) for the selected family in `proposition_6_2_oscillation`, on an event with `X ≥ 1`. For `d ≥ 3` and `Λ > 1`, (6.14) restated as printed (lc-coord 9 Dec 01:51Z) and proved by the printed route in `proposition_6_2_stationary`: a lattice-stationary flux corrector with the supplied unit-slope gradient and zero expected unit-cell mean exists, with the corrected unsquared cell `L²` bound at an exponent above two, by the proof of (4.5) run entrywise (`exists_stationary_fluxCorrector_cell_bound`, modules `Ch06/Sec01/Proposition62Stationary*.lean`), and it is unique almost surely and almost everywhere (`FluxCorrector.ae_potential_eq_of_stationary`, from the lattice ergodicity of the law). For `d = 2`, every `Λ ≥ 1` and `0 < s < 2`, `proposition_6_2_planar_oscillation` gives the corrected (6.15): for every unit slope and `r ≥ 1`, the unsquared normalized `L²(B_r)` Frobenius norm of the supplied flux corrector minus its Gaussian average at scale `r` is `O_s(C sqrt(log(1+r)))`. (6.16) remains open. See CORRESPONDENCE.md for the errata.) |

### 6.2 Quantitative Two-Scale Expansions Without Boundaries, module `Ch06/Sec02TwoScaleExpansionWithoutBoundaries.lean`

| Result | Name | Status |
| --- | --- | --- |
| Theorem 6.4 | Quantitative two-scale expansion | proved (`theorem_6_4`, module `Ch06/Sec02/Theorem64Final.lean`; statement `theorem_6_4_statement` in `Ch06/Sec02/Statements.lean`, deterministic, with the factor `1 + X_{ε,p}` (erratum); by the book's route from Lemmas 6.7, 6.8 (first bound) and 6.9, `Ch06/Sec02/Theorem64.lean`; for a law with the book's assumptions, almost every field has the corrector data, `Ch06/Sec02/Bridge.lean`; see CORRESPONDENCE.md) |
| Lemma 6.7 |  | proved (`lemma_6_7`, module `Ch06/Sec02/Lemma67.lean`; statement `lemma_6_7_statement` in `Ch06/Sec02/Statements.lean`, deterministic; (6.29) with `C = 1`; the identity (6.27) by the book's route, the field written as the row divergences of the skew matrix field `Σ_k (ζ_ε ∗ ∂_k u) ε S^ε_{e_k}`, `Ch06/Sec02/Lemma67Identity.lean`; see CORRESPONDENCE.md) |
| Lemma 6.8 |  | proved (`lemma_6_8`, module `Ch06/Sec02/Lemma68.lean`; statement `lemma_6_8_statement` in `Ch06/Sec02/Statements.lean`, deterministic; (6.31) by the Poincaré inequality on the lattice cubes, `Lemma68a.lean`; (6.32) by the book's Step 2, near pairs by the Lipschitz bound of the kernel `ζ_ε` on cells of mesh `ε/4`, far pairs by the triangle inequality and (6.31), `Lemma68b.lean`, `Lemma68c.lean`, `Lemma68d.lean`, `SingularIntegrals.lean`; see CORRESPONDENCE.md) |
| Lemma 6.9 |  | proved (`lemma_6_9`, module `Ch06/Sec02/Lemma69.lean`; statement `lemma_6_9_statement` in `Ch06/Sec02/Statements.lean`, deterministic; by the book's route: Hölder on the lattice cubes of mesh `ε` and the bounds of `ζ_ε ∗ g` and its gradient on each cube; see CORRESPONDENCE.md) |

### 6.3 Two-Scale Expansions for the Dirichlet Problem, module `Ch06/Sec03TwoScaleExpansionForDirichletProblem.lean`

| Result | Name | Status |
| --- | --- | --- |
| Theorem 6.11 | Quantitative two-scale expansion for the Dirichlet problem | proved (`theorem_6_11`, module `Ch06/Sec03/Theorem611Final.lean`; statement `theorem_6_11_statement` in `Ch06/Sec03/Statements.lean`, deterministic, with `X_{ε,p}` on `U` and the factor `1 + X_{ε,p}` (erratum); the book's proof: the boundary layer solution `v^ε` (`Ch06/Sec03/BoundaryLayerSolution.lean`), (6.52) (`estimate_6_52`, `Ch06/Sec03/Estimate652.lean`), (6.56) in the corrected form (`estimate_6_56`, `Ch06/Sec03/Estimate656.lean`) and the Poincaré inequality in `H¹₀(U)` (`Ch06/Sec03/Theorem611.lean`); the random form `theorem_6_11_random_statement` waits on the stochastic input of Section 6.3; see CORRESPONDENCE.md) |
| Lemma 6.13 |  | proved (`lemma_6_13`, module `Ch06/Sec03/Lemma613Final.lean`, from `lemma_6_13_of_lemma_6_14` in `Ch06/Sec03/Lemma613.lean` and Lemma 6.14; statement `lemma_6_13_statement` in `Ch06/Sec03/Statements.lean`, deterministic, `Z_ε` the explicit function `boundaryLayerZ` of the correctors; random form `lemma_6_13_random_statement`; for radii above `1` the bound on the layer is the bound on `ℝ^d`; see CORRESPONDENCE.md) |
| Lemma 6.14 |  | proved (`lemma_6_14`, module `Ch06/Sec03/Lemma614.lean`; statement `lemma_6_14_statement` in `Ch06/Sec03/Statements.lean`; the book's route, with the gap of Step 1 filled: the level sets near `∂U` are Lipschitz graphs with the chart constants of `U`, the coarea step as an inequality proved chart by chart, and the case of Proposition B.15 below; see CORRESPONDENCE.md) |
| Theorem 6.15 | Quantitative two-scale expansion for the Neumann problem | proved (`theorem_6_15`, module `Ch06/Sec03/Theorem615.lean`; statement `theorem_6_15_statement` in `Ch06/Sec03/Statements.lean`, deterministic, weak form; the route of the plan (the print has no proof, Exercise 6.16): the skew flux field (`Ch06/Sec03/SkewFluxRepresentation.lean`), the energy step (`Ch06/Sec03/Theorem615Energy.lean`), the bound of `F^ε` in `L²(U)` (`Ch06/Sec03/FluxBoundOn.lean`) and the layer bound of the cut-off skew flux (`Ch06/Sec03/Theorem615Layer.lean`); the random form `theorem_6_15_random_statement` waits on the stochastic input of Section 6.3; see CORRESPONDENCE.md) |

### 6.4 Boundary Layer Estimates, module `Ch06/Sec04BoundaryLayerEstimates.lean`

| Result | Name | Status |
| --- | --- | --- |
| Theorem 6.17 | Optimal L² homogenization error estimate | in progress (statement `theorem_6_17_statement`, module `Ch06/Sec04/Statements.lean`, deterministic, for bounded convex or `C^{1,1}` domains (`IsConvexOrC11Domain`), with the explicit random variable `optimalErrorX`; random form `theorem_6_17_random_statement`; proved with the regularity (6.78) of the dual problem as a hypothesis (`theorem_6_17_of_dual_regularity`, module `Ch06/Sec04/Theorem617.lean`); (6.78) needs Propositions B.18 and B.14; **proved on bounded `C^{1,1}` domains** (`theorem_6_17_c11`, module `Ch06/Sec04/DualRegularityC11.lean`, from (6.78) on `C^{1,1}` domains, `dualRegularity_c11`); the convex case remains; see CORRESPONDENCE.md) |
| Proposition 6.18 | Dirichlet boundary layer estimate | proved (`proposition_6_18`, module `Ch06/Sec04/Proposition618.lean`; statement `proposition_6_18_statement` in `Ch06/Sec04/Statements.lean`, deterministic, with the explicit random variable `dirichletLayerY` and the corrected power `R(ε)^{-(α∧1/2)}` of its Step 4; the book's route (Theorem 6.11, Lemma 6.14, (6.33), (6.34)); random form `proposition_6_18_random_statement`, which waits on the stochastic input of Section 6.4, with the rate `|log ε|^{(1-α)/2}` for `d = 2`, `α ≤ 1/2`, where the printed `O_s(C)` stays open; see CORRESPONDENCE.md) |
| Proposition 6.19 | Estimates for v^ε | in progress (statement `proposition_6_19_statement`, module `Ch06/Sec04/Statements.lean`, deterministic, for bounded convex or `C^{1,1}` domains, with the explicit random variable `boundaryLayerSolutionX` and the dual problem at `α₁ = 3/4`, `p₁ = 8d/(4d-1)`; random form `proposition_6_19_random_statement`; proved with the regularity (6.78) of the dual problem as a hypothesis (`proposition_6_19_of_dual_regularity`, module `Ch06/Sec04/Proposition619.lean`); (6.78) needs Propositions B.18 and B.14; **proved on bounded `C^{1,1}` domains** (`proposition_6_19_c11`, module `Ch06/Sec04/DualRegularityC11.lean`); the convex case remains; see CORRESPONDENCE.md) |

## Chapter 7: Calderón–Zygmund Gradient L^p Estimates

### 7.1 Interior Calderón–Zygmund Estimates, module `Ch07/Sec01InteriorCalderonZygmund.lean` (Lemma 7.2 in `Ch07/Sec01/GoodLambda.lean` and `Ch07/Sec01/Lemma72.lean`)

| Result | Name | Status |
| --- | --- | --- |
| Theorem 7.1 | Gradient L^p-type estimates | proved (`theorem_7_1`, module `Ch07/Sec01/Theorem71.lean`, the printed form `theorem_7_1_statement`; the deterministic forms `theorem_7_1_maximal` (7.4) and `theorem_7_1_mollified` (7.5), module `Ch07/Sec01/Theorem71Deterministic.lean`; statements `theorem_7_1_maximal_statement` (7.4) and `theorem_7_1_mollified_statement` (7.5), module `Ch07/Sec01/Statements.lean`, deterministic for a positive 2-Lipschitz scale `ρ` above which the Lipschitz estimate holds (`LipschitzEstimateAbove`); the scale `X` of Remark 3.13 is `IsLipschitzScale`, its existence `lipschitzScale_exists_statement` is proved (`lipschitzScale_exists`, module `Ch07/Sec01/LipschitzScale.lean`), and the full form `theorem_7_1_statement`; `p ∈ (2, ∞)` ((7.4) fails at `p = 2`), and in (7.5) the random factor `O_{s/2}` multiplies both terms, the form the book's proof gives; see CORRESPONDENCE.md) |
| Lemma 7.2 |  | in progress (`lemma_7_2_ball`: for every `R > 0`, with (7.6) and (7.7) on every ball `B_r(x)` with `r < R/2` and `B_{2r}(x) ⊆ B_R`, the conclusion (7.8) on `B_{R/2}`; `lemma_7_2`: under the printed hypotheses (centers in `B_{1/2}`, `r < 1/4`), the conclusion on `B_{1/4}`; the book's proof uses the hypotheses at centers outside `B_{1/2}`; see CORRESPONDENCE.md) |
| Proposition 7.3 |  | proved (`proposition_7_3`, module `Ch07/Sec01/Proposition73.lean`; statement `proposition_7_3_statement` in `Ch07/Sec01/Statements.lean`; the book's route: Remark B.6, the frozen solutions (`Ch07/Sec01/Prop73Freeze.lean`), (7.17) by (3.7) after a change of variables (`Ch07/Sec01/ConstantGradientBound.lean`) and Lemma 7.2 with `q = ∞`; see CORRESPONDENCE.md) |
| Lemma 7.6 |  | proved (`lemma_7_6`, module `Ch07/Sec01/Lemma76.lean`; statement `lemma_7_6_statement` in `Ch07/Sec01/Statements.lean`, deterministic for a positive 2-Lipschitz scale `ρ`, `p ∈ (2, ∞)`: the book's proof needs `p > 2`, and `p = 2` is not decided; see CORRESPONDENCE.md) |

### 7.2 Global Calderón–Zygmund Estimates, module `Ch07/Sec02GlobalCalderonZygmund.lean`

| Result | Name | Status |
| --- | --- | --- |
| Theorem 7.7 | Global gradient L^p-type estimates | in progress (conditional on L-H01: (7.29) `theorem_7_7_maximal_of_h01InterBallMulHypothesis`, module `Ch07/Sec02/Theorem77Maximal.lean`, from `H01InterBallMulHypothesis` (team A's localized `H¹₀` characterization, pending), by the route through `Ũ` (erratum 7.7-loc, route deviation of the proof, lc-coord 10 Dec 08:41Z); statements, module `Ch07/Sec02/Statements.lean`: the deterministic (7.29) `theorem_7_7_maximal_statement` on a bounded `C^{1,γ}` domain `U`, for every auxiliary set `Ũ` of the proof of Lemma 7.15 (`IsLemma715Domain`, BATCH-715A, lc-coord 20:02Z, 9 Dec) and a positive 2-Lipschitz scale `ρ` above which the interior Lipschitz estimate and the boundary Lipschitz estimates on `U` and `Ũ` hold (`LipschitzEstimateAbove`, `BoundaryLipschitzEstimateAbove`), `p ∈ (2, ∞)` ((7.29) fails at `p = 2`); the global form on `U` for `u ∈ H¹₀(U)` `theorem_7_7_global_statement` (not numbered in the book; the form (7.56)-(7.57) of Section 7.3 use), **proved** (`theorem_7_7_global`, with (7.37) on `U` `lemma_7_15_global`, module `Ch07/Sec02/TheoremGlobal.lean`), by the book's Step 2 of Lemma 7.15 with `Ũ = U`; the printed form `theorem_7_7_statement` (for every `Ũ`) with the random scale of the interior and boundary estimates on `U` and `Ũ` (`IsBoundaryLipschitzScale`, existence `boundaryLipschitzScale_exists_statement`, not a statement of the book), which needs Theorem 3.26 (Section 3.5, not started); the existence of `Ũ` is proved (`lemma715Domain_exists`, module `Ch07/Sec02/UtildeDomainMain.lean`); open obligation: the Ũ-scale assembly (plan §5, after the table); see CORRESPONDENCE.md) |
| Lemma 7.8 |  | proved (`lemma_7_8`, module `Ch07/Sec02/Lemma78.lean`, by the good-λ inequality on `U` (`Ch07/Sec02/GoodLambdaDomain.lean`); statement `lemma_7_8_statement`, module `Ch07/Sec02/Statements.lean`, with the relative doubling (7.30) `IsRelativelyDoubling`; normalized form of (7.33), whose printed exponent of `|U|` is a print error (E1); see CORRESPONDENCE.md) |
| Lemma 7.15 |  | in progress (conditional on L-H01: (7.37) `lemma_7_15_of_h01InterBallMulHypothesis` and its form on `Ũ` `lemma_7_15_tilde_of_h01InterBallMulHypothesis`, module `Ch07/Sec02/Lemma715.lean`, the printed Steps 1-3, from `H01InterBallMulHypothesis` (team A's localized `H¹₀` characterization, pending); statement `lemma_7_15_statement`, module `Ch07/Sec02/Statements.lean`, deterministic, on a bounded `C^{1,γ}` domain `U`, for every auxiliary set `Ũ` (`IsLemma715Domain`: an open set with `C^{1,γ}` boundary, `IsCkAlphaOpenSet`, not necessarily connected) with the boundary Lipschitz estimate on `∂U` and on `∂Ũ` (route (A); BATCH-715A, lc-coord 20:02Z, 9 Dec); the existence of `Ũ` is proved (`lemma715Domain_exists`, plan `plans/qsh-7-15-utilde.md` §5 U1-U9: H0 `Ch07/Sec02/HolderCalculus.lean`, U1 `Ch07/Sec02/C1GammaChartCover.lean`, U2 `Ch07/Sec02/DefiningFunction.lean`, U3 `Ch07/Sec02/MollifiedDefining.lean`, U4 `Ch07/Sec02/PushIn.lean`, U5 `Ch07/Sec02/TransversalSphere.lean`, U6 `Ch07/Sec02/SmoothMax.lean`, U7 `Ch07/Sec02/LevelSetC1Gamma.lean`, U8 `Ch07/Sec02/UtildeDomain.lean` (the assembly from the properties of the smooth maximum `H`), U9 `Ch07/Sec02/UtildeDomainMain.lean`); open obligation: the Ũ-scale assembly (plan §5, after the table); see CORRESPONDENCE.md) |

### 7.3 W^{1,p}-Type Estimates for the Two-Scale Expansion Error, module `Ch07/Sec03W1pEstimatesForTwoScaleExpansionError.lean`

| Result | Name | Status |
| --- | --- | --- |
| Theorem 7.16 | Two-scale expansion, L^p estimates | proved in deterministic form (`theorem_7_16`, module `Ch07/Sec03/Theorem716Final.lean`, from `theorem_7_16_of_proposition_7_17_lemma_7_18`, module `Ch07/Sec03/Theorem716.lean`: the book's proof with the boundary layer solution, (7.54)-(7.55), the global Theorem 7.7 twice, the energy bounds and the passage (7.58); Proposition 7.17 applied on `U`); statements approved, `Ch07/Sec03/Statements.lean`: the printed form `theorem_7_16_random_statement` for `p ∈ (2, ∞)`, one choice of correctors for every `ε`; the deterministic library step `theorem_7_16_statement` with a scale `ρ ≥ ε` and the hypotheses of the global Theorem 7.7; the existence of the boundary scale needs Theorem 3.26; proved so far: the passage from the scale `ρ ≥ ε` to the scale `ε` after (7.57), `exists_scaleComparison_of_isLipschitzDomain`, module `Ch07/Sec03/ScaleComparison.lean`) |
| Proposition 7.17 | L^p-type estimates for the two-scale expansion | proved (`proposition_7_17`, module `Ch07/Sec03/Proposition717.lean`; statement `proposition_7_17_statement` in `Ch07/Sec03/Statements.lean`, deterministic, with `ε^α (1 + X)`, as (6.24); the book's route with Lemma 6.8 at the exponent `q` for the first term (E2) and Lemma 6.9 in `L^{p/2}` form after a second mollification, module `Ch07/Sec03/LocalTwoScaleBounds.lean`; the printed random form `proposition_7_17_random_statement`, checked correct, is open; see CORRESPONDENCE.md) |
| Lemma 7.18 |  | proved (`lemma_7_18`, module `Ch07/Sec03/Lemma718.lean`; statement `lemma_7_18_statement` in `Ch07/Sec03/Statements.lean`, deterministic, also for `q = ∞`, with the left side `‖ζ_ε ∗ 1_U |∇T_ε|²‖_{L^{p/2}(U)}`, at most the print's; the book's route: (7.50), Lemma 6.9 after a second mollification on the inner layer, the layer norms at the exponent `p'`, Lemma 6.14; the printed random form `lemma_7_18_random_statement` is open; see CORRESPONDENCE.md) |

## Chapter 8: Estimates for Parabolic Problems

### 8.1 Function Spaces and Some Basic Estimates, module `Ch08/Sec01FunctionSpacesAndBasicEstimates.lean`

| Result | Name | Status |
| --- | --- | --- |
| Lemma 8.1 | Parabolic Caccioppoli inequality | proved, with `u* = ∇·F` and (8.9) in the form given by its proof, `C ‖u‖_{L̲²(Q_{2r})} + C r ‖u*‖` on the right (`lemma_8_1`, module `Ch08/Sec01/Lemma81.lean`); see CORRESPONDENCE.md |
| Lemma 8.2 | L² gradient estimate in time slices | proved, for almost every time slice (`lemma_8_2`, module `Ch08/Sec01/Lemma82.lean`), by the printed proof (rework rw10 1216ed03, route audit ra44): the printed steps for solutions whose time derivative is in `H¹_par` (`lemma_8_2_of_weakTimeDerivative`, module `Ch08/Sec01/SliceGradientEstimate.lean`: (8.11) by Lemma 8.1, (8.12), the test with `η∂ₜu`, the covering and Lemma C.6) and backward mollification in time for step 1 (modules `Ch08/Sec01/TimeMollification*.lean`; difference of form ra44-F1; see CORRESPONDENCE.md and DEVIATIONS.md) |

### 8.2 Homogenization of the Cauchy–Dirichlet Problem, module `Ch08/Sec02CauchyDirichletHomogenization.lean`

| Result | Name | Status |
| --- | --- | --- |
| Theorem 8.3 |  | proved for the approved statements: the printed random form (8.13) `theorem_8_3_random` and the deterministic (8.21) `theorem_8_3` (module `Ch08/Sec02/Theorem83Proved.lean`), from the global parabolic Meyers estimate (8.17) `meyers_8_17` (Filled gap, cited from [7, Prop. B.2]; modules `Ch08/Sec02/GlobalMeyersEstimate.lean`, `GlobalMeyersGehring.lean`, `GlobalMeyersBackwardReverseHolder.lean` with the reverse Hölder and energy modules) through `theorem_8_3_of_meyers` and `theorem_8_3_random_of`; Lemma 8.5 enters with step 6 as printed (q35s6, route audit ra226); the deterministic form with the printed `E(ε)` is open: it needs the Nečas inequality on the cube (~600-900 lines); see CORRESPONDENCE.md |
| Lemma 8.4 |  | proved (`lemma_8_4`, module `Ch08/Sec02/Theorem83Proved.lean`, from `lemma_8_4_of_inputs` and (8.17) `meyers_8_17`; statement approved, `Ch08/Sec02/Statements.lean`, with the corrector of mean zero on `□₀` in (8.14) and `δ ≤ δ₀(U, d, Λ)`) |
| Lemma 8.5 |  | proved (`lemma_8_5_holds`, module `Ch08/Sec02/Theorem83Proved.lean`, from `lemma_8_5` and (8.17) `meyers_8_17`), with step 6 as printed (q35s6, `Ch08/Sec02/ResidualTriangle.lean`; route audit ra226; the earlier route deviation "Lemma 8.5, step 6" is withdrawn) and the differences of form of the rows "Lemma 8.5" and "Lemma 8.5, step 4"; statement approved, `Ch08/Sec02/Statements.lean` |
| Lemma 8.6 |  | proved (`lemma_8_6`, module `Ch08/Sec02/Theorem83Proved.lean`, from `lemma_8_6_of_inputs` and (8.17) `meyers_8_17`; statement approved, `Ch08/Sec02/Statements.lean`, with the corrector of mean zero on `□₀` in (8.14)) |

### 8.3 A Parabolic C^{0,1}-Type Estimate, module `Ch08/Sec03ParabolicLipschitzTypeEstimate.lean`

| Result | Name | Status |
| --- | --- | --- |
| Theorem 8.7 | Parabolic C^{0,1}-type estimate | proved (`theorem_8_7`, module `Ch08/Sec02/Theorem83Proved.lean`: `theorem_8_7_of_theorem_8_3_only` with `theorem_8_3_random`); before: in progress (proved given Theorem 8.3 (random) and the source lemma: `theorem_8_7_of_theorem_8_3`, module `Ch08/Sec03/Theorem87Assembled.lean`, hypotheses `theorem_8_3_random_statement` and `exists_domain_parH1_solution_source` (team C's open input); the latter is now proved (`exists_domain_parH1_solution_source_holds`), and `theorem_8_7_of_theorem_8_3_only` (module `Ch08/Sec04/CauchyDirichletFieldSource.lean`) is conditional on `theorem_8_3_random_statement` only; statement `theorem_8_7_statement`, module `Ch08/Sec03/Statements.lean`: (8.22)–(8.24) in the random form of `theorem_3_3`, for every weak solution on `B_R × (-R², 0)`; no printed proof, the route is the proof of Theorem 3.3 transposed with the caloric approximation (`section_8_3_caloric_approximation_of`), the interior parabolic Meyers estimate (`interior_parabolic_meyers`) and the Cauchy–Dirichlet existence (`cauchy_dirichlet_existence`); see CORRESPONDENCE.md) |
| Remark 8.8 |  | proved (`remark_8_8`, module `Ch08/Sec02/Theorem83Proved.lean`: `remark_8_8_of_theorem_8_3_only` with `theorem_8_3_random`); before: in progress (proved given Theorem 8.3 (random) and the source lemma: `remark_8_8_of_theorem_8_3`, module `Ch08/Sec03/Theorem87Assembled.lean`; conditional on Theorem 8.3 (random) only: `remark_8_8_of_theorem_8_3_only`, module `Ch08/Sec04/CauchyDirichletFieldSource.lean`; from Theorem 8.7 and the deterministic step `remark_8_8_of_estimate`; statement `remark_8_8_statement`, module `Ch08/Sec03/Statements.lean`: (8.24) and (8.25) under the one random scale of Theorem 8.7; the bounds (8.26) `equation_8_26_statement` and (8.27) `equation_8_27_statement`; see CORRESPONDENCE.md) |
| Lemma 8.9 |  | proved for every `d`, `α > 0`, `K ≥ 1` and every symmetric `A` with `1 ≤ A ≤ Λ` (`lemma_8_9`, module `Ch08/Sec03/Lemma89.lean`): if `u ∈ L²(Q_R)` has, for every `r ∈ [X, R/2]`, a weak `A`-caloric `w` on `Q_r` with `‖u − w‖_{L̲²(Q_{r/2})} ≤ K r^{-α} ‖u − (u)_{Q_r}‖_{L̲²(Q_r)}`, then (8.29) holds for every `r ∈ [X, R]`; proved like Lemma 3.4 from Lemma 8.11 for `k = 1` and the affine improvement step on cylinders (`exists_caloric_affine_improvement`), which rests on (8.33) for `k = 1` at small ratios for constant matrices (`exists_affine_ae_caloric_const_estimate`, by the change of variables `A = M Mᵀ` from the identity case `exists_affine_ae_caloric_identity_estimate`); see CORRESPONDENCE.md |
| Lemma 8.11 |  | proved for every `k` (`lemma_8_11_unconditional`, `α > 0`, and `lemma_8_11_zero_unconditional`, `α = 0` with `K ≥ 1`, route deviation, erratum 8.11-α0, module `Ch08/Sec03/Lemma811Assembly.lean`, with (8.33) for every `k` as printed, `caloricPolyApproximation_unconditional`; the reduction of (8.33) to the unit cylinder, `Ch08/Sec03/CaloricPolynomialEstimate.lean`, with its filled gaps, route audit ra224 PASS; see CORRESPONDENCE.md and DEVIATIONS.md) |

### 8.4 Parabolic Higher Regularity and Liouville Theorems, module `Ch08/Sec04ParabolicHigherRegularityAndLiouville.lean`

| Result | Name | Status |
| --- | --- | --- |
| Theorem 8.12 | Parabolic higher regularity theory | in progress: the per-`k` form for every `k` is proved (`theorem_8_12_per_k_holds`), the random half of (8.39) is proved (`caloricGrowthSpace_dimension`), both in module `Ch08/Sec02/Theorem83Proved.lean` with `theorem_8_3_random`; the one-scale form `theorem_8_12_statement` stays open; before: in progress (statements approved, `Ch08/Sec04/Statements.lean`: the printed form `theorem_8_12_statement` with one exponent `δ(s, d, Λ)` and one scale `X_s` for every `k` and constants `C(k, s, d, Λ)` (erratum qa-145: the printed proof, that of Theorem 3.8, takes its constants from `H(s, k, d, Λ)`, AKM 19812-19814 and 5974-5984); the per-`k` forms `parabolicStatementI`–`III` (the form of `theorem_3_8`); (8.39) as `caloricPolys_finrank_statement` and `caloricGrowthSpace_dimension_statement`; `A_k(Q_∞)` is `caloricGrowthSpace`, with `H¹_par,loc(Q_∞)` in place of the printed `H¹_par(Q_∞)`; proved so far: the deterministic half of (8.39), `caloricPolys_finrank` (module `Ch08/Sec04/Dimension.lean`), and the inclusion `A_k(Q_∞) ⊆ Ā_k` of (8.31) for a constant matrix, `exists_caloricPoly_ae_of_mem_caloricGrowthSpace` (module `Ch08/Sec04/CaloricGrowth.lean`); the per-`k` form for every `k`, `theorem_8_12_per_k_conditional` (module `Ch08/Sec04/Theorem812Assembly.lean`), conditional on Theorem 8.7, Theorem 8.3 (random) and the Cauchy–Dirichlet problem with zero data and a source for a coefficient field; that problem is now proved (`cauchy_dirichlet_zero_source_field`, module `Ch08/Sec04/CauchyDirichletFieldSource.lean`), and `theorem_8_12_per_k_of_8_7_8_3` is conditional on Theorem 8.7 and Theorem 8.3 (random) only; with Theorem 8.7 from Theorem 8.3, `theorem_8_12_per_k_of_8_3` is conditional on Theorem 8.3 (random) only (the one-scale form `theorem_8_12_statement` stays open); the random half of (8.39), `caloricGrowthSpace_dimension_of_8_3`, conditional on Theorem 8.3 (random) only (module `Ch08/Sec06/CaloricDimensionRandom.lean`, plan row N12, route audit ra220 PASS); see CORRESPONDENCE.md) |

### 8.5 Decay of the Green Functions and Their Gradients, module `Ch08/Sec05DecayOfGreenFunctions.lean`

| Result | Name | Status |
| --- | --- | --- |
| Theorem 8.15 | Parabolic Green function decay bounds | proved: (8.51)-(8.53) `theorem_8_15 : theorem_8_15_statement` and the random (8.54) `theorem_8_15_random : theorem_8_15_random_statement` (Remark 8.18), module `Ch08/Sec05/Theorem815Proved.lean`; composed from (8.51)-(8.52) `theorem_8_15_first_second` (modules `Ch08/Sec05/Theorem815Slice.lean`, `Ch08/Sec05/GreenSliceLargeRadius.lean`, `Ch08/Sec05/ExactTimeSlice.lean`, `Ch08/Sec05/CentredCaccioppoli.lean`), (8.53) `theorem_8_15_of_first_second` (modules `Ch08/Sec05/Theorem815Mixed.lean`, `Ch08/Sec05/SolutionSlice.lean`, `Ch08/Sec05/Theorem815.lean`), (8.54) `theorem_8_15_random_of_scale` (module `Ch08/Sec05/Theorem815Random.lean`) with the scale of Remark 8.14 built from Theorem 8.7 (`theorem87Scale_holds`, module `Ch08/Sec05/Theorem815RandomScale.lean`); erratum 8.5-c (ii), fill 8.5-c (i); route audits ra117, ra123, ra223, ra225; see CORRESPONDENCE.md and DEVIATIONS.md |
| Theorem 8.16 | Elliptic Green function decay bounds | in progress (statement approved, `Ch08/Sec05/Statements.lean` (`theorem_8_16_statement`), with `G = ellipticGreenOf P` of (8.49)/(8.50) and (8.56) as (8.55) with `x` and `y` exchanged, erratum 8.5-a; see [CORRESPONDENCE.md](CORRESPONDENCE.md); proved so far: (8.58) upper bound for `d > 2`, (8.50) for `d = 2`, (8.59), module `Ch08/Sec05/GreenOscillation.lean`; for `G = ellipticGreenOf P`: `theorem_8_16_ellipticGreenOf` (`d ≥ 3`) and `theorem_8_16_ellipticGreenOf_two` (`d = 2`), module `Ch08/Sec05/Theorem816Green.lean`, conditional on named hypotheses; open input of 8.16 at `d = 2`: `NashHolderOscillationPar` (the oscillation of `P` on backward cylinders, team C's b24 with (E.3), not merged)) |
| Lemma 8.19 |  | proved (`lemma_8_19`, module `Ch08/Sec05/Lemma819.lean`, by the printed proof: the `B_{r√s}(y)` branch (`lemma819_near_all`) and the `B_{r√t}(x)` branch (`lemma819_far_all`: `lemma819_far_green` for `P`, the `∇_y P` term (8.67) as printed for `t ≤ 4s`, `Ch08/Sec05/Lemma819FarGrad.lean`, and by erratum 8.19-g for `t > 4s`, `Ch08/Sec05/Lemma819FarAnnuli.lean`, `Ch08/Sec05/Lemma819FarLarge.lean`), combined by the minimum in `Γ_p`; route audits ra119, ra129 PASS; before: in progress (statement approved, `Ch08/Sec05/Statements.lean` (`lemma_8_19_statement`), deterministic form; the layer-cake step (8.61)-(8.62) is `heatKernel_layerCake_statement`, proved as printed (`heatKernel_layerCake`, module `Ch08/Sec05/HeatKernelLayerCake.lean`); Steps 2-3 ((8.63), (8.64)-(8.65), `lemma819_near`, with erratum 8.5-e; modules `Ch08/Sec05/Lemma819Tools.lean`, `Ch08/Sec05/Lemma819Near.lean`); see CORRESPONDENCE.md and DEVIATIONS.md); for the data of Section 9.2, (8.60) is `greenConvolution_8_19`, `Ch09/Sec02/GreenConvolutionStatement.lean`, batch b25, approved, a hypothesis of the Lemma 9.19 files, proved from Proposition E.1 (open input): `greenConvolution_8_19_of`, `Ch09/Sec02/GreenConvolutionOf.lean` (`lemma_8_19_of_grad` with the scale `exists_scale_8_19` of Remark 8.14, `Ch09/Sec02/GreenConvolutionScale.lean`; filled gaps: `max 1`, `Λ = 1` by widening); (8.60) without the scale, with `(t ∧ s)^{1/2}` (FILL c95f, for Step 1 of Lemma 9.19 below `X_σ(y)²` only): `lemma_8_19_noScale_statement` and its Section 9.2 form, `greenConvolution_8_19_noScale`, `Ch09/Sec02/GreenConvolutionNoScaleStatement.lean`, batch b26; proved from Proposition E.1 (Filled gap c95f): `lemma_8_19_noScale_of`, `greenConvolution_8_19_noScale_of`, `Ch09/Sec02/GreenConvolutionNoScaleOf.lean`) |

### 8.6 Homogenization of the Green Functions, module `Ch08/Sec06HomogenizationOfGreenFunctions.lean`

| Result | Name | Status |
| --- | --- | --- |
| Theorem 8.20 | Homogenization of the parabolic Green function | in progress: proved given `propositionE1_statement` only (`theorem_8_20_of_E1`, module `Ch08/Sec06/Theorem820ScaleInputsProved.lean`: `Theorem820ScaleInputs` from Proposition E.1, `theorem820ScaleInputs_of`, with Theorem 8.7 proved; inherited route deviation of (6.13), rework pending); before: proved given `Theorem820ScaleInputs` only (`theorem_8_20_of_scaleInputs`, module `Ch08/Sec02/Theorem83Proved.lean`: `theorem_8_20_of_scaleInputs_8_3_only` with `theorem_8_3_random`; `CaloricA1Classification` proved, `caloricA1Classification`); before: in progress (proved given Theorem 8.7, Proposition E.1 and the gradient input of Step 3 `Theorem820GradientInput`: `theorem_8_20_of_theorem_8_7`, module `Ch08/Sec06/Theorem820FromTheorem87.lean`, with Lemmas 8.22 and 8.25; proved from Lemmas 8.22, 8.25 and the named inputs `Theorem820ScaleInputs`, `Theorem820StepThreeInputs` (`theorem_8_20_of_envelope_inputs`, `Ch08/Sec06/Theorem820RandomEnvelope.lean`; errata 8.20-large, 8.20-E1, 8.20-s; route audit ra209); of `Theorem820StepThreeInputs`, Lemmas 8.1/8.2 at a centre, the corrector gradients and their weak gradients are proved, so Theorem 8.20 holds given `Theorem820ScaleInputs` and the `C^{1,1}` estimate `CaloricC11At` only (`theorem_8_20_of_envelope_inputs_C11`, `Ch08/Sec06/Theorem820StepThreeHolds.lean`); the `C^{1,1}` estimate is proved from Theorem 8.12 `(iii)_1` (via Theorem 8.3, random form) at the lattice points, the covering to the nearest lattice point and the named input `CaloricA1Classification` (`A_1(Q_∞) = {c + ℓ_ξ + φ_ξ}`), so Theorem 8.20 holds given `Theorem820ScaleInputs`, `theorem_8_3_random_statement` and `CaloricA1Classification` (`theorem_8_20_of_scaleInputs_8_3`, `Ch08/Sec06/Theorem820C11.lean`, `Ch08/Sec06/Theorem820C11Centre.lean`; route audit ra218 PASS); `CaloricA1Classification` is proved from Theorem 8.3 (random) (`caloricA1Classification_of_8_3`, module `Ch08/Sec06/CaloricDimensionRandom.lean`, plan row N12), so Theorem 8.20 holds given `Theorem820ScaleInputs` and `theorem_8_3_random_statement` only (`theorem_8_20_of_scaleInputs_8_3_only`; route audit ra220 PASS); statement approved, `Ch08/Sec06/Statements.lean` (`theorem_8_20_statement`), printed random form with (8.76)) |
| Corollary 8.21 | Homogenization of the elliptic Green function | in progress: proved given `propositionE1_statement` and `NashHolderOscillationPar` in d = 2 only (`corollary_8_21_of_E1_holder`, module `Ch08/Sec06/Theorem820ScaleInputsProved.lean`; errata 8.21-small, E3), and given `propositionE1_statement` and the named case d = 2 `Corollary821GradientInputsTwo` (`corollary_8_21_of_E1`); before: (statement approved, `Ch08/Sec06/Statements.lean` (`corollary_8_21_statement`), together with Theorem 8.20 under one random scale `Y`; in d = 2, (8.74) up to a constant `c(y)`, erratum E3; `δ` chosen after `σ`; (8.75) proved for d > 2 from `theorem_8_20_statement` and `Theorem820ScaleInputs` (`corollary_8_21_of_scaleInputs`, module `Ch08/Sec06/Corollary821Random.lean`); d = 2 from Proposition E.1 and the oscillation `NashHolderOscillationPar` (named inputs; `corollary821GradientInputsTwo_of_holder`, `corollary_8_21_of_scaleInputs_holder`, erratum E3); see [CORRESPONDENCE.md](CORRESPONDENCE.md)) |
| Lemma 8.22 |  | proved, in the approved deterministic form (`lemma_8_22`, module `Ch08/Sec06/Lemma822GradientBound.lean`), by the printed proof from (8.65) (`Ch08/Sec06/Lemma822.lean`), with the case split of erratum 8.5-e and the time slice of erratum E-8.65-cite; see [CORRESPONDENCE.md](CORRESPONDENCE.md) and [DEVIATIONS.md](DEVIATIONS.md) |
| Lemma 8.23 |  | proved, in the approved deterministic form (`lemma_8_23`, module `Ch08/Sec06/Lemma823.lean`), as printed: (8.82) from (3.94) of Remark 3.19, the bound of the integrand of (8.79), and the Gaussian semigroup; see CORRESPONDENCE.md |
| Lemma 8.24 |  | proved, in the approved deterministic form (`lemma_8_24`, module `Ch08/Sec06/Lemma824.lean`): the identity (8.83) in weak form (`Ch08/Sec06/Lemma824HeatAverage.lean`, `Ch08/Sec06/Lemma824Identity.lean`), the bounds of `P̄` (`Ch08/Sec06/HomogenizedHeatKernel.lean`, `Ch08/Sec06/HomogenizedHeatKernelUniform.lean`) and (8.84) (`Ch08/Sec06/Lemma824Bound.lean`, `Ch08/Sec06/Lemma824Integral.lean`); see [CORRESPONDENCE.md](CORRESPONDENCE.md) |
| Lemma 8.25 |  | proved, in the approved deterministic form (`lemma_8_25`, module `Ch08/Sec06/Theorem820FromTheorem87.lean`, from Lemma 8.24 by `lemma_8_25_of_lemma_8_24`, modules `Ch08/Sec06/Lemma825*.lean`); see [CORRESPONDENCE.md](CORRESPONDENCE.md) |

## Chapter 9: Decay of the Parabolic Semigroup

### 9.1 Optimal Decay of the Parabolic Semigroup, module `Ch09/Sec01OptimalDecayOfSemigroup.lean`

| Result | Name | Status |
| --- | --- | --- |
| Theorem 9.1 | Optimal decay of the parabolic semigroup | in progress (statement approved, `theorem_9_1_statement`, `Ch09/Sec01/Statements.lean`; printed step proved, `theorem_9_1_of`, `Ch09/Sec01/Theorem91Of.lean`; b16 proved from Proposition E.1 (`semigroupSolution_regular_of`); inputs open: Proposition E.1, Lemmas 9.2, 9.5, 9.7, 9.8, 9.10) |
| Lemma 9.2 |  | in progress (statement approved, `lemma_9_2_statement`, `Ch09/Sec01/Statements.lean`, gradient half restated by statement erratum L92-grad; proved from Proposition E.1, `lemma_9_2_of`, `Ch09/Sec01/Lemma92Of.lean`; input open) |
| Lemma 9.3 | Localization of P | in progress (statement approved, `lemma_9_3_statement`, `Ch09/Sec01/Statements.lean`; printed step proved with route deviations 9.16-t, 9.16-t2, L93-norm, `lemma_9_3_of_duhamel`, `Ch09/Sec01/Lemma93Step1.lean`; inputs open: Proposition E.1, `greenDuhamel_statement` (b17), `greenHolderGain_statement` (b24)) |
| Lemma 9.4 | Localization of u | in progress (statement approved, `lemma_9_4_statement`, `Ch09/Sec01/Statements.lean`; (9.24) omitted, statement erratum L94-grad; proved from Proposition E.1, `lemma_9_4_of`, `Ch09/Sec01/Lemma94Of.lean`; input open) |
| Lemma 9.5 |  | in progress (statement approved, `lemma_9_5_statement`, `Ch09/Sec01/Statements.lean`; printed step proved, `lemma_9_5_of`, `Ch09/Sec01/Lemma95Of.lean`; b16 proved from Proposition E.1 (`semigroupSolution_regular_of`); inputs open: Proposition E.1, Lemmas 9.2, 9.6) |
| Lemma 9.6 |  | in progress (statement approved, `lemma_9_6_statement`, `Ch09/Sec01/Statements.lean`; printed step proved, inputs open: `lemma_9_6_of`, `Ch09/Sec01/Lemma96Of.lean`) |
| Lemma 9.7 |  | in progress (statement approved, `lemma_9_7_statement`, `Ch09/Sec01/Statements.lean`; printed steps proved from inputs, `lemma_9_7_of`, `Ch09/Sec01/Lemma97Proof.lean`; b16 proved from Proposition E.1 (`semigroupSolution_regular_of`); inputs open: E.1, Lemma 9.3) |
| Lemma 9.8 |  | in progress (statement approved, `lemma_9_8_statement`, `Ch09/Sec01/Statements.lean`; printed step proved, `lemma_9_8_of`, `Ch09/Sec01/Lemma98Kernel.lean` (with `Ch09/Sec01/Lemma98Of.lean`), the test cut off by `χ_R` on cylinders and `R → ∞` by dominated convergence (filled gap), route audit ra-c59 (FIX: docstrings); b16 proved from Proposition E.1 (`semigroupSolution_regular_of`); input open: Proposition E.1) |
| Lemma 9.9 |  | in progress (statement approved, `lemma_9_9_statement`, `Ch09/Sec01/Statements.lean`) |
| Lemma 9.10 |  | in progress (statement approved, `lemma_9_10_statement`, `Ch09/Sec01/Statements.lean`; Step 1 (9.46′) `lemma_9_10_step1_of`, Ch09/Sec01/Lemma910Step1.lean, route deviation L910-S2; quenched bound L910-input proved, QuenchedGreenGradient.lean; Step 2 representation and localization error, Ch09/Sec01/Lemma910Step2.lean, Lemma910Step2Local.lean; mean term of the centring, Filled gap L910-S2d, Lemma910Step2Mean.lean; locality of the cube integrals, Lemma910Step2Locality.lean; expectation of the pairing, cube sums with the per-cube centring, sizes, dyadic sum, Lemma910Step2Expect/Cells/Sizes/Family/Apply/Dyadic.lean, Lemma910Bounds.lean; proved from inputs: `lemma_9_10_of` (Proposition E.1, Lemmas 9.3, 9.4, 9.9, quenched bound), Ch09/Sec01/Lemma910Of.lean, route deviation L910-S2, errata E-L910-r, E-L910-A12, Filled gap L910-S2d) |

### 9.2 Homogenization of the Green Functions: Optimal Scaling, module `Ch09/Sec02OptimalScalingOfGreenFunctions.lean`

| Result | Name | Status |
| --- | --- | --- |
| Theorem 9.12 | Optimal convergence of the parabolic Green function | in progress (statement approved, `theorem_9_12_statement`, `Ch09/Sec02/Statements.lean`; printed step proved, `theorem_9_12_of`, `Ch09/Sec02/Theorem912Of.lean`; `theorem_9_12_of_inputs`, `Ch09/Sec02/MeasurableCorrectorsProof.lean`, with uniqueness and b19 (`measurableCorrectors`) supplied; inputs open: (9.73), Lemma 9.15, (9.66) (from Lemma 9.14, `estimate_9_66_of_lemma_9_14`), (9.70), Proposition E.1; not complete until they are) |
| Corollary 9.13 | Optimal convergence of the elliptic Green function | in progress (statement approved, `corollary_9_13_statement`, `Ch09/Sec02/Statements.lean`; `d = 2` restated by erratum C913-d2: the random additive constant `c(y)`, `greenConstant2`) |
| Lemma 9.14 |  | in progress (statement approved, `lemma_9_14_statement`, `Ch09/Sec02/Statements.lean`; `d > 2`: printed step proved; inputs open (Proposition E.1, Theorem 9.1), `lemma_9_14_three_le_of`, `Ch09/Sec02/Lemma914Bound.lean`; `d = 2`: printed step proved; inputs open (Proposition E.1, Theorem 9.1, Lemma 9.6, b23 `correctorRepresentation_9_3_statement`, b23b `remark_4_28_statement`, (4.147) of Proposition 4.27), `estimate_9_65_two_of`, `Ch09/Sec02/Lemma914TwoDimAssembly.lean` ((9.69): `estimate_9_69_of`, `estimate_9_69_smul_of`, `Ch09/Sec02/Lemma914TwoDimLimit.lean`); all `d`: `lemma_9_14_of`, `Ch09/Sec02/Lemma914TwoDimAssembly.lean`; the consequence (9.70) of (9.63), `estimate_9_70_of_lemma_9_14`, `Ch09/Sec02/Estimates966970Of.lean`: printed step proved; inputs open; the consequence (9.66) of (9.65) and (9.63), `estimate_9_66_of_lemma_9_14`, `Ch09/Sec02/Estimate966Of.lean`: printed step proved; inputs open) |
| Lemma 9.15 |  | in progress (statement approved, `lemma_9_15_statement`, `Ch09/Sec02/Statements.lean`, with the measurability of the corrector potentials in `(a, x)` as a filled hypothesis, batch b11 Part 5; printed step proved, `Lemma915.lemma_9_15_of`, `Ch09/Sec02/Lemma915Local.lean`, `Lemma915ThreeLe.lean`, `Lemma915Two.lean`; inputs open: (9.70) (via Lemma 9.14), (4.147) of Proposition 4.27 (team A, qa-269) for d = 2; not complete until they are) |
| Definition 9.16 |  | defined (`greenExpansionBound`, `Ch09/Sec02/Statements.lean`) |
| Lemma 9.17 |  | in progress (statement approved, `lemma_9_17_statement`, `Ch09/Sec02/Statements.lean`, with the measurability of the corrector potentials in `(a, x)` as a filled hypothesis, batch b11 Part 4; printed step proved from Lemma 9.15, `lemma_9_17_of : lemma_9_15_statement → lemma_9_17_statement`, `Ch09/Sec02/Lemma917Of.lean`; inputs open: not complete until Lemma 9.15 is) |
| (9.73) | The induction step S(T, C) ⟹ S(2T, C) | in progress (statement approved, `induction_9_73_statement`, `Ch09/Sec02/Statements.lean`; printed step proved, `induction_9_73_of`, `Ch09/Sec02/Induction973Of.lean`, route deviation for σ < 1, erratum E-9.73-sum; inputs open: (9.74) `duhamel_9_74_statement`, Lemmas 9.15, 9.17, 9.18, 9.19; not complete until they are) |
| Lemma 9.18 |  | in progress (statement approved, `lemma_9_18_statement`, `Ch09/Sec02/Statements.lean`; printed step proved, `lemma_9_18_of`, `Ch09/Sec02/Lemma918Of.lean`; with (8.76) derived from Theorem 8.20 (`greenScale_8_76_of`) and the uniqueness of the parabolic Green function supplied, `lemma_9_18_of_8_20`, `Ch09/Sec02/GreenScale876Of.lean`; inputs open: `theorem_8_20_statement` (team B), Lemma 9.15, (9.70), Proposition E.1; not complete until they are) |
| Lemma 9.19 |  | in progress (statement approved, `lemma_9_19_statement`, `Ch09/Sec02/Statements.lean`, with the measurability of the corrector potentials in `(a, x)` as a filled hypothesis, batch b11 Part 4; setup: `K̃` of (9.83), `K̄` and the two-scale coefficients, `Ch09/Sec02/Lemma919Setup.lean`, `Lemma919Coeff.lean`; `B_k` of `K` in the two-scale class field by field, `Lemma919Kernel.lean`, `Lemma919Growth.lean`; `A` of `K`, and `K`, `K̃` in the class, `Lemma919KernelA.lean`; (9.84) for `K` from b20, `Lemma919Duhamel.lean`; the flux of `K̄` against `∇zP` (filled gap c95g), `Lemma919Terminal.lean`; (9.85), `Lemma919Display85.lean`; the transfer to continuous correctors (filled gap c95g), `Lemma919Transfer.lean`; inputs open: b20 (9.84), b25 `greenConvolution_8_19`; b26 `greenConvolution_8_19_noScale` proved from Proposition E.1, `greenConvolution_8_19_noScale_of`) |

## Chapter 10: Linear Equations with Nonsymmetric Coefficients

### 10.1 Variational Formulation of General Linear Equations, module `Ch10/Sec01VariationalFormulation.lean`

| Result | Name | Status |
| --- | --- | --- |
| Definition 10.2 |  | defined (`VariationallyRepresents`, module `Ch10/Sec01/VariationalRepresentation.lean`; the quadratic form (10.7) represents `p ↦ a p` for a matrix with positive definite symmetric part, (10.10)–(10.11), `variationallyRepresents_linearRepresentative`; see CORRESPONDENCE.md) |
| Proposition 10.3 |  | proved (`GeneralCoefficientField.proposition_10_3`, with `proposition_10_3_of_nonempty` (the printed form) and `proposition_10_3_attained`, module `Ch10/Sec01/Proposition103.lean`; the set Ω of (10.2) is `GeneralCoefficientField`, module `Ch10/Sec01/GeneralCoefficients.lean`; see CORRESPONDENCE.md) |

### 10.2 The Double-Variable Subadditive Quantities, module `Ch10/Sec02DoubleVariableSubadditiveQuantities.lean`

| Result | Name | Status |
| --- | --- | --- |
| Lemma 10.5 |  | proved, with Exercise 10.6, on bounded open convex domains, for a field equal a.e. on the domain to a symmetric field (`lemma_10_5`, module `Ch10/Sec02/Lemma105.lean`) |
| Lemma 10.7 |  | proved, on bounded open convex domains: `J(U, X, X*) = μ(U, X) + μ*(U, X*) − X·X*` (`lemma_10_7`), (10.23) (`doubleMuStar_eq_doubleJ`), and `S(·, U, X, X*)` is the difference of the maximizer of (10.16) and the minimizer of (10.15) (`lemma_10_7_maximizer`, `exists_isMuStarMaximizer`), module `Ch10/Sec02/Lemma107.lean` |
| Lemma 10.8 | Caccioppoli inequality in S(U) | proved on triadic cubes, `‖S‖_{L̲²(□_n)} ≤ C 3^{-n} ‖S‖_{Ĥ⁻¹(□_{n+1})}` for `S ∈ S(□_{n+1})`, the form used in Section 10.3 (`lemma_10_8_scale`, module `Ch10/Sec02/Lemma108.lean`), by the book's periodic route: Fourier coefficients on the cell (`PeriodicFourier.lean`, `PeriodicMultipliers.lean`), the decomposition (10.28)–(10.30) with (10.32), (10.34) (`periodicHodge`, `PeriodicHodge.lean`), the periodic dual norm (`PeriodicDualNorm.lean`), the harmonic part (`Lemma108Harmonic.lean`), `∇·T` solenoidal (`PeriodicSkew.lean`); (10.33) by Lemma 1.13; see CORRESPONDENCE.md |
| Lemma 10.9 |  | proved, on bounded open convex domains (`GeneralCoefficientField.lemma_10_9`, module `Ch10/Sec02/Lemma109.lean`; `S(U)`, `μ(U, p, q)`, `μ*(U, q*, p*)` and `J(U, X, X*)` of (10.15)–(10.20) are defined in `Ch10/Sec02/Quantities.lean`; see CORRESPONDENCE.md) |
| Lemma 10.10 | Basic properties of J | proved, on bounded open convex domains, with (10.42)–(10.43) for `X* = 0`, resp. `X = 0` (the printed identities hold only then; in general the averages are `A*(U)⁻¹X* − X` and `A(U)X − X*`): (10.41) (`lemma_10_10_quadratic`, `lemma_10_10_posDef`), existence and a.e. uniqueness of the maximizer (`exists_isResponseMaximizer`, `isResponseMaximizer_unique`), (10.45)–(10.46) (`lemma_10_10_firstVariation`, `isResponseMaximizer_iff_firstVariation`, `lemma_10_10_quadraticResponse`) and (10.40) (`lemma_10_10_bounds`), module `Ch10/Sec02/Lemma1010.lean`; (10.44) for partitions into such domains (`lemma_10_10_subadditive`, module `Ch10/Sec02/Lemma1010Subadditivity.lean`); (10.42)–(10.43) (`lemma_10_10_fluxAverage`, `lemma_10_10_average`, and the general forms, module `Ch10/Sec02/Lemma1010Averages.lean`) |

### 10.3 Convergence of the Subadditive Quantities, module `Ch10/Sec03ConvergenceOfSubadditiveQuantities.lean`

| Result | Name | Status |
| --- | --- | --- |
| Theorem 10.11 |  | proved (`theorem_10_11`, module `Ch10/Sec03/Theorem1011.lean`), from the decay of `E[J(□_n, X, ĀX)]` (Lemma 10.16 and the iteration), Lemma A.7 for the subadditive, stationary, local `J(□_n, X, ĀX)`, and the comparison of `J` with its diagonal (`Ch10/Sec03/JComparison.lean`) |
| Lemma 10.12 |  | proved, on bounded open convex domains, for the Frobenius norm of `2d×2d` matrices and the open unit ball of `ℝ^{2d}` (`lemma_10_12`, module `Ch10/Sec03/Lemma1012.lean`; see CORRESPONDENCE.md) |
| Lemma 10.13 |  | proved, for partitions into bounded open convex domains up to a null set (`lemma_10_13`, module `Ch10/Sec03/Lemma1013.lean`) |
| Lemma 10.14 |  | proved (`lemma_10_14_holds`, module `Ch10/Sec03/Lemma1014.lean`), with `κ = log₃(1 − 9⁻ᵈ)⁻¹`; the proof is that of Lemma 2.13 |
| Definition 10.15 |  | defined (`QSH.averagedBlockMatrix`, `Ā_U = E[A*⁻¹(U)]⁻¹`, module `Ch10/Sec03/Setting.lean`; the book prints `E[A⁻¹(U)]⁻¹`, see CORRESPONDENCE.md); symmetry, bounds and (10.52) proved (`averagedBlockMatrix_holds`, module `Ch10/Sec03/AveragedBlockMatrix.lean`) |
| Lemma 10.16 |  | proved (`lemma_10_16_holds`, module `Ch10/Sec03/Lemma1016.lean`), with `X* = Ā_n X`; the `Ĥ⁻¹` estimate of `S` (the analogue of Lemma 2.15) is `hatNegativeEstimate_holds` (`Ch10/Sec03/HatNegativeEstimate.lean`), and the iteration to `E[J(□_n, X, ĀX)] ≤ C 3^{-nα}` is `expected_blockJ_decay_of_lemma_10_16` (`Ch10/Sec03/ExpectedDecay.lean`); see CORRESPONDENCE.md |
| Lemma 10.17 |  | proved (`lemma_10_17_holds`, module `Ch10/Sec03/Lemma1017.lean`), with the constant of (10.55) restored and the lower bound `|ξ|² ≤ ξ·aξ` by an energy argument (see CORRESPONDENCE.md); (10.60) by Proposition 10.3 and the Dirichlet problem (`exists_affineDirichlet_solution`, `Ch10/Sec02/DirichletProblem.lean`) |

### 10.4 Quantitative Homogenization of the Dirichlet Problem, module `Ch10/Sec04QuantitativeDirichletHomogenization.lean`

| Result | Name | Status |
| --- | --- | --- |
| Proposition 10.19 | Weak convergence of (S, AS) | proved (`proposition_10_19`, module `Ch10/Sec04/Proposition1019.lean`; statement `proposition_10_19_statement` in `Ch10/Sec04/Statements.lean`: (10.62) with `S(X, X*) = Ā⁻¹X* − X` (`effectiveMeanVec`) and the unsquared `Ĥ̲⁻¹(□_m)` norms, in the form of `theorem_2_17`; by the route of Theorem 2.17 with the entrywise rate of Theorem 10.11; see CORRESPONDENCE.md for the errata) |
| Theorem 10.20 |  | proved (`theorem_10_20`, module `Ch10/Sec04/Theorem1020.lean`; statement `theorem_10_20_statement` in `Ch10/Sec04/Statements.lean`, in the form of `theorem_2_18_of_isLipschitzDomain` with `ā` the matrix of Lemma 10.17; by the book's route: the proof of Theorem 1.17 for a nonsymmetric field and the correctors (10.63)-(10.70) from Proposition 10.19; see CORRESPONDENCE.md) |

## Chapter 11: Nonlinear Equations

### 11.1 Assumptions and Preliminaries, module `Ch11/Sec01AssumptionsAndPreliminaries.lean`

| Result | Name | Status |
| --- | --- | --- |
| Lemma 11.1 | Caccioppoli inequality | proved (`lemma_11_1`, module `Ch11/Sec01/Lemma111.lean`; the set `Ω` of Lagrangians, `L(U)` and the assumptions on the law are defined in `Ch11/Sec01/Lagrangian.lean`; see CORRESPONDENCE.md) |

### 11.2 Subadditive Quantities and Basic Properties, module `Ch11/Sec02SubadditiveQuantities.lean`

| Result | Name | Status |
| --- | --- | --- |
| Lemma 11.2 | Basic properties of μ and μ* | proved, on bounded open convex nonempty sets (`lemma_11_2`, module `Ch11/Sec02/Lemma112.lean`; `μ`, `μ*`, the minimizer and the maximizer are defined in `Ch11/Sec02/Quantities.lean`); see CORRESPONDENCE.md |

### 11.3 Convergence of the Subadditive Quantities, module `Ch11/Sec03ConvergenceOfSubadditiveQuantities.lean`

| Result | Name | Status |
| --- | --- | --- |
| Theorem 11.4 |  | proved (`theorem_11_4`, module `Ch11/Sec03/Theorem114.lean`, with the `O₁` term as `OsBound P (X - A) 1 θ`; `τₙ`, `τₙ*`, `L̄_U`, `L̄` and `L̄*` are defined in `Ch11/Sec03/EffectiveLagrangian.lean`; Step 2 uses a variant of Lemma A.7 with the factor `1 + δ`, `osBound_triadicCube_sub_one_add_mul_integral`); see CORRESPONDENCE.md |
| Lemma 11.5 |  | proved (`lemma_11_5`, module `Ch11/Sec03/Lemma115.lean`, for every choice of the maximizers); see CORRESPONDENCE.md |
| Lemma 11.6 |  | proved, with `u - p·x` centered in (11.49) (`lemma_11_6`, module `Ch11/Sec03/Lemma116.lean`); see CORRESPONDENCE.md |
| Lemma 11.7 |  | proved (`lemma_11_7`, module `Ch11/Sec03/Lemma117.lean`); see CORRESPONDENCE.md |
| Proposition 11.8 |  | proved (`proposition_11_8`, module `Ch11/Sec03/Proposition118.lean`, with the differentiability of `L̄`, `differentiable_effLagrangian`, and Exercise 11.9, (11.61), `tendsto_integral_muStar_effLagrangianDual`, module `Ch11/Sec03/MeanConvergence.lean`); see CORRESPONDENCE.md |

### 11.4 Quantitative Homogenization of the Dirichlet Problem, module `Ch11/Sec04QuantitativeDirichletHomogenization.lean`

| Result | Name | Status |
| --- | --- | --- |
| Theorem 11.10 |  | proved (`theorem_11_10`, module `Ch11/Sec04/Theorem1110.lean`; `α` is chosen after `U` (the Meyers exponent of `U` enters), the norms are the normalized `Ĥ⁻¹(U)` norms and the estimate holds for almost every `L`, see CORRESPONDENCE.md) |
| Lemma 11.11 |  | proved (`lemma_11_11`, module `Ch11/Sec04/Lemma1111.lean`; the deviation of `μ` from `L̄` at each scale is defined in `Ch11/Sec04/ScaleDeviation.lean`; the proof bounds the small scales deterministically, see CORRESPONDENCE.md) |
| Lemma 11.12 |  | proved (`lemma_11_12`, module `Ch11/Sec04/Lemma1112.lean`; (11.74) is `lemma_11_12_meyers`, module `Ch11/Sec04/Lemma1112Meyers.lean`; `D L̄` is `effFlux`, module `Ch11/Sec04/EffectiveFlux.lean`; (11.75) is proved by difference quotients and the De Giorgi–Nash–Moser estimate, see CORRESPONDENCE.md) |

### 11.5 C^{0,1}-Type Estimate, module `Ch11/Sec05LipschitzTypeEstimate.lean`

| Result | Name | Status |
| --- | --- | --- |
| Theorem 11.13 | Quenched C^{0,1}-type estimate | proved (`theorem_11_13`, module `Ch11/Sec05/Theorem1113.lean`; `X_s` is real valued with values in `[1, ∞)`, the estimate holds for almost every `L` and `r ∈ [X_s, R/2]`; the bound with the oscillation of `u` on the right of (11.100) uses dyadic levels of `M`, see CORRESPONDENCE.md) |
| Proposition 11.14 | Harmonic approximation | proved (`proposition_11_14`, module `Ch11/Sec05/Proposition1114.lean`; `α` is chosen before `s`, `X_s` is real valued with values in `[1, ∞)`, the estimate holds for almost every `L` and the homogenized solution is given with its weak gradient, see CORRESPONDENCE.md) |

## Appendix A: The O_s Notation

Module `AppA/OsNotation.lean`.

| Result | Name | Status |
| --- | --- | --- |
| Lemma A.1 | Tail probability | proved |
| Lemma A.3 |  | proved |
| Lemma A.4 |  | proved (see CORRESPONDENCE.md) |
| Lemma A.5 | Laplace transform | proved (see CORRESPONDENCE.md) |
| Lemma A.7 |  | proved (see CORRESPONDENCE.md) |
| Lemma A.8 |  | proved (see CORRESPONDENCE.md) |
| Lemma A.9 |  | proved (see CORRESPONDENCE.md) |
| Lemma A.10 |  | proved (see CORRESPONDENCE.md) |
| Lemma A.11 |  | proved |
| Lemma A.12 |  | proved (see CORRESPONDENCE.md) |

## Appendix B: Function Spaces and Elliptic Equations on Lipschitz Domains

Module `AppB/FunctionSpacesAndEllipticEquations.lean` (Remark B.6 on balls and on open subsets of a ball (`remark_B_6_of_subset_ball`) in `AppB/DivergenceRepresentation.lean`).

| Result | Name | Status |
| --- | --- | --- |
| Definition B.1 | C^{k,α} domain | defined with the standard one-sided orthogonal chart convention (`IsCkAlphaDomain`, `IsLipschitzDomain`, module `AppB/DefinitionB1.lean`); the local boundary graph follows, `IsCkAlphaDomain.exists_frontier_inter_eq`; see CORRESPONDENCE.md |
| Definition B.2 | Sobolev space W^{k,p}(U) | defined (every `k`: `W^{k,p}(U)` as `IsWkp` with the weak derivatives along lists of coordinates, the norm (B.1) as `wkpNorm` (summed over lists, equivalent up to `C(k, d)`), the rescaled norm as `wkpNormRescaled`, `W^{k,p}_0(U)` as `IsW0kp`, `W^{k,p}_loc(U)` as `IsWkpLoc`, `|∇^k u|` as `kGradNorm`, module `AppB/SobolevSpacesK.lean`; the case `k = 1` also as `IsW1p`, `w1pNorm`, `IsW01p`, module `AppB/SobolevSpaces.lean`, with `isWkp_one_iff` and `wkpNorm_one`); see CORRESPONDENCE.md |
| Definition B.3 | Sobolev space W^{α,p}(U) | in progress (on `ℝ^d`, `α = m + β` with `β ∈ (0, 1)`, multi-indices written as lists of coordinates: the seminorm (B.2), `fractionalSeminorm`; `∑_{|w| = m} [∂_w u]_{W^{β,p}}` for `u ∈ W^{m,p}(ℝ^d)` given with its weak derivatives, `fractionalSobolevSeminorm` (module `AppD/PropositionD2Fractional.lean`); the norm (B.3), `fractionalSobolevNorm` for smooth functions (`AppD/PropositionD1Fractional.lean`) and `fractionalSobolevFamilyNorm` for `u ∈ W^{m,p}(ℝ^d)` (`AppD/PropositionD5Fractional.lean`); the space on `U ≠ ℝ^d`, `p = ∞`, the rescaled norm, `W^{α,p}_0(U)` and `W^{α,p}_loc(U)` not defined; see the Appendix D section of CORRESPONDENCE.md) |
| Definition B.4 | Sobolev space W^{-α,p}(U) | in progress (`α = 1`, `p ∈ (1, ∞)`: the normalized norm `negativeSobolevOneNorm p U f F` of `h = f + ∇·F`, `AppC/NegativeSobolevPairing.lean`, with Remark B.6 on balls, `remark_B_6`, and on open subsets of a ball, `remark_B_6_of_subset_ball`; for a linear functional `h` on the test functions of `U`, the norm `negativeSobolevNorm p U h` (`AppC/TheoremC7.lean`) and the representation `h = ∇·H` on open subsets of a ball, `exists_divergence_representation_of_functional`; every continuous `H¹₀` dual functional on an open set admits the `L²` representation `h = f + ∇·F`, `exists_zeroBoundary_dual_representation`; `α = m + β ∉ ℕ`, `p ∈ (1, ∞)`, on `ℝ^d`: the norm (B.4) of `u ∈ L^p(ℝ^d)`, `negativeFractionalSobolevNorm`, and of its derivatives `∂^l u`, `negativeFractionalSobolevNormDeriv` (`AppD/PropositionD1Fractional.lean`, `AppD/PropositionD5Fractional.lean`); the order `2` normalized as in (0.29), for `q ∈ [1, ∞]`: `negativeSobolevTwoNorm` (`AppB/NegativeSobolevTwo.lean`); the other orders, the fractional orders on `U ≠ ℝ^d` or for other distributions, and `p ∈ {1, ∞}` for `α = 1` and `α ∉ ℕ` not formalized; see CORRESPONDENCE.md) |
| Definition B.7 | Besov space B^{p,p}_α(∂U) | not started |
| Theorem B.8 | Global Sobolev inequality | proved for every `k` (`theorem_B_8`, module `AppB/TheoremB8K.lean`, by induction on `k` from the case `k = 1`, `theorem_B_8_one`, module `AppB/TheoremB8.lean`); see CORRESPONDENCE.md |
| Theorem B.9 | Local Sobolev–Poincaré inequality | proved for every `k`, both parts, on balls `B_r(z)` (`theorem_B_9`, module `AppB/TheoremB9K.lean`, with the polynomial correction in `AppB/PolynomialCorrection.lean`, by induction on `k` from the case `k = 1`, `theorem_B_9_one`, module `AppB/TheoremB9.lean`); see CORRESPONDENCE.md |
| Theorem B.10 | Morrey's inequality | proved for every `k`, for `d ≥ 1`: (B.8) on balls `B_r(z)`, its zero-boundary form and (B.9) (`theorem_B_10`, module `AppB/TheoremB10K.lean`, by induction on `k` from the case `k = 1`, `theorem_B_10_one`, module `AppB/TheoremB10.lean`, proofs in `AppB/ConvexMorreySmooth.lean` and `AppB/ConvexMorrey.lean`); see CORRESPONDENCE.md |
| Proposition B.11 | Sobolev–Poincaré–Wirtinger inequality | in progress (the case `α = 1` on bounded open convex domains, proved as `proposition_B_11_convex`, module `AppB/PropositionB11.lean`; on bounded Lipschitz domains for `u ∈ H¹(U)` and the exponents `p ∈ [1, 2)`, `p < d`, with `‖∇u‖` in `L̲²(U)`, `exists_sobolevPoincare_H1_of_isLipschitzDomain`, module `AppB/LipschitzSobolevPoincare.lean`; the other exponents on Lipschitz domains, and the case `α < 1` on cubes, not proved); see CORRESPONDENCE.md |
| Proposition B.13 | Embedding between fractional Sobolev spaces | not started |
| Proposition B.14 | Extension theorem | in progress (the case `α = 2`, `p = 2` on bounded convex or `C^{1,1}` domains: statement `proposition_B_14_H2_statement`, module `AppB/H2Statements.lean`, with a linear `Ext` and `Ext u`, its weak gradient and weak second derivatives vanishing outside a fixed ball; proof by reflection in `C^{1,1}` charts and by Stein's radial operator on convex domains, `C^{1,1}` first; proved so far: the higher-order reflection across a coordinate plane with its `H²` bound (`AppB/HalfSpaceReflectionH2.lean`), the flattening of `C^{1,1}` charts (see Proposition B.18), and **the case on bounded `C^{1,1}` domains** (`proposition_B_14_H2_c11`, module `AppB/ExtensionH2C11.lean`); for the convex case, the distance to a convex set with its `C^{1,1}` bounds outside `Ū` (`AppB/ConvexDistance.lean`), Stein's operator with its `H²` bound on smooth functions (plan row X4, `AppB/SteinExtensionConvexH2.lean`, audit ra211 PASS), the density of smooth functions in `H²(U)` (plan row X5 step 1, `AppB/SteinExtensionConvexDensity.lean`, audit ra215 PASS) and the closure (plan row X5 step 2, `AppB/PropositionB14Convex.lean`, audit ra217 PASS): **the case on bounded convex domains** (`proposition_B_14_H2_convex`), hence **`proposition_B_14_H2 : proposition_B_14_H2_statement`**. Open (drafted in the same module, not approved targets): the `H²` case on bounded Lipschitz domains, `proposition_B_14_H2_lipschitz_statement`, and the `W^{1+α,p}` case, `proposition_B_14_onePlus_statement`. The case `α > 2` cannot be stated with the library's definitions; see CORRESPONDENCE.md) |
| Proposition B.15 | Sobolev trace theorem | in progress (the case used by Lemma 6.14, statements in `AppB/TraceStatements.lean`: the `L^p(∂V)` part of (B.10) for `p ∈ (1, ∞)`, `α ∈ (1/p, 1]` and continuous `f`, whose trace is its restriction, with a constant depending on the chart data only, `proposition_B_15_lp_uniform_statement`, and for a bounded Lipschitz domain with the `ℝ^d` norm, `proposition_B_15_lp_statement`; this case is proved: `proposition_B_15_lp_uniform`, module `AppB/PropositionB15.lean`, and `proposition_B_15_lp`, module `Ch06/Sec03/Lemma614.lean`; the Besov seminorm part of (B.10) and `α > 1` are not stated; see CORRESPONDENCE.md) |
| Proposition B.16 |  | not started |
| Lemma B.17 | Interior H² estimate | in progress (the second derivatives for `-∇·(B∇u) = h` with `B` elliptic and Lipschitz on balls, bounded by `‖∇u‖_{L²(B_R)} + ‖h‖_{L²(B_R)}`: `exists_isW2p_ball_of_hasWeakDivergence`, module `AppB/InteriorH2.lean`; the printed (B.12), with `‖u‖_{H²(B_{1/2})}` bounded by `‖u‖_{L²(B_1)} + ‖f‖_{L²(B_1)}`, needs in addition the Caccioppoli estimate (Lemma C.2)) |
| Proposition B.18 | Global H² estimate | in progress (statements `proposition_B_18_statement` (the print, `-Δ`) and `proposition_B_18_matrix_statement` (`-∇·A∇`, one constant for every symmetric `A` with ellipticity `[1, Λ]`, the form (6.77) uses), module `AppB/H2Statements.lean`, with `W^{2,p}` in `AppB/W2p.lean`; `proposition_B_18_of_matrix` reduces the first to the second; proofs by Grisvard 2.4.2.5 (`C^{1,1}`, flattening and tangential difference quotients) and 3.1.2.1 (convex, smooth convex approximation and Kadlec's inequality), `C^{1,1}` first; proved so far: the basic facts on `W^{2,p}` (`AppB/W2pBasic.lean`), uniqueness, the energy bound and localization for the `H¹₀` problem (`AppB/H2Energy.lean`), difference quotients in `H¹` and their converse (`AppB/DifferenceQuotientH1.lean`), the interior `H²` estimate for Lipschitz coefficients (`AppB/InteriorH2.lean`), the `H²` estimate on a half-ball with zero data on the flat part (`AppB/HalfBallH2.lean`, `AppB/HalfBallH2Normal.lean`), the flattening of a `C^{1,1}` chart and the transport of `H¹`, `H¹₀`, the equation and `W^{2,2}` (`AppB/C11Flattening.lean`, `AppB/C11FlatteningH01.lean`, `AppB/C11FlatteningH2.lean`, with weak gradients of Lipschitz functions `AppB/LipschitzProduct.lean`), a finite `C^{1,1}` chart cover with a partition of unity (`AppB/C11ChartCover.lean`), and **the matrix form on bounded `C^{1,1}` domains** (`proposition_B_18_matrix_c11`, module `AppB/PropositionB18C11.lean`, with the local step `AppB/C11LocalH2.lean`); for the convex case, the smooth convex approximation `exists_smoothConvexDomain_approx` (`AppB/SmoothConvexApprox.lean`), Kadlec's identity and its sign on one convex chart (`kadlec_identity_chart_nonneg`, `AppB/KadlecIdentity.lean`) and summed over the charts of a bounded smooth convex domain (`integral_sum_sq_hess_le_of_isSmoothConvexDomain`, `AppB/KadlecIdentitySign.lean`; the bridge to `KadlecIdentitySign` and the approximation step of K3 remain), Kadlec's inequality given the boundary-identity sign and the approximation step as hypotheses (`kadlec_inequality_of_identitySign`, `AppB/KadlecInequality.lean`), and the convex case conditional on Kadlec's inequality on smooth convex domains (`proposition_B_18_convex_of_kadlec`, module `AppB/PropositionB18Convex.lean`, conditional on K2/K3), and for `-∇·A∇` by the change of variables `x ↦ A^{1/2}x` (`proposition_B_18_matrix_of_kadlec`, module `AppB/PropositionB18ConvexMatrix.lean`, conditional on K2/K3); the convex case remains; see CORRESPONDENCE.md) |
| Lemma B.19 |  | not started |

## Appendix C: The Meyers L^{2+δ} Estimate

Module `AppC/MeyersEstimate.lean` (proofs in `AppC/VitaliCovering.lean`, `AppC/IterationLemma.lean`, `AppC/NegativeSobolevPairing.lean`, `AppC/InteriorCaccioppoli.lean`, `AppC/ReverseHolder.lean`, `AppC/BallLebesgueDifferentiation.lean`, `AppC/GehringBallEstimates.lean`, `AppC/GehringLevelSet.lean`, `AppC/GehringIntegration.lean`, `AppC/GehringLemma.lean`, `AppC/InteriorMeyers.lean`, `AppC/GlobalCaccioppoli.lean`, `AppC/GlobalCaccioppoliBoundary.lean`, `AppC/GlobalCaccioppoliLemma.lean`, `AppC/VanishingSobolevPoincare.lean`, `AppC/ReverseHolderRatio.lean`, `AppC/GlobalReverseHolder.lean` and `AppC/GlobalMeyers.lean`; Remark B.6 in `AppB/DivergenceRepresentation.lean`).

| Result | Name | Status |
| --- | --- | --- |
| Theorem C.1 | Interior Meyers estimate | proved (`theorem_C_1`, for `d ≥ 2`; see CORRESPONDENCE.md) |
| Lemma C.2 | Interior Caccioppoli inequality | proved (`lemma_C_2`; see CORRESPONDENCE.md) |
| Corollary C.3 |  | proved (`corollary_C_3`, for `d ≥ 2`; see CORRESPONDENCE.md) |
| Lemma C.4 | Gehring's lemma | proved (`lemma_C_4`; see CORRESPONDENCE.md) |
| Lemma C.5 | Vitali covering lemma | proved (`lemma_C_5`); see CORRESPONDENCE.md |
| Lemma C.6 |  | proved (`lemma_C_6`; see CORRESPONDENCE.md) |
| Theorem C.7 | Global Meyers estimate | proved (`theorem_C_7`, module `AppC/TheoremC7.lean`, on bounded Lipschitz domains for `h ∈ W^{-1,p}(U)` a linear functional on the test functions of `U` with the normalized norm (B.4) `negativeSobolevNorm`, through the representation `h = ∇·H` (`exists_divergence_representation_of_functional`) and the represented form `theorem_C_7_isW1p_of_isLipschitzDomain`; also on open sets with boundary density for represented data, `theorem_C_7_of_boundaryDensity`); see CORRESPONDENCE.md |
| Lemma C.8 | Global Caccioppoli estimate | proved ((C.17) and (C.18) on bounded Lipschitz domains with arbitrary zero-boundary Sobolev dual forcing, `lemma_C_8_zeroBoundaryDual`, module `AppC/AbstractDualCaccioppoli.lean`, using the one-sided charts of Definition B.1 and one constant for all boundary centers and radii). See CORRESPONDENCE.md |
| Corollary C.9 |  | proved (`corollary_C_9`, module `AppC/CorollaryC9.lean`, (C.19) on bounded Lipschitz domains for `h ∈ H^{-1}(U)` a linear functional on the test functions, with the norm `negativeSobolevNorm` of its restriction to `B_r(z) ∩ U`, for every `z ∈ U` and `r > 0`; through the representation `h = ∇·H`, the step from `B_{ρ/8}(y)` to `B_ρ(y)` with the dual norm (`reverseHolder_eighth_global_dual`), the covering with centres in `U` (`reverseHolder_half_of_eighth_dual`) and (C.17) for `U ⊆ B_{r/2}(z)` (`corollary_C_9_large_radius`); for `h = ∇·H` with `H ∈ L²` on open sets with boundary density also `reverseHolder_eighth_global`); see CORRESPONDENCE.md |

## Appendix D: Sobolev Norms and Heat Flow

Module `AppD/SobolevNormsAndHeatFlow.lean` (proofs in `AppD/MaximalFunction.lean`, `AppD/HeatEnergyIdentity.lean`, `AppD/HeatGradientKernel.lean`, `AppD/HeatGradientL2.lean`, `AppD/LemmaD3.lean`, `AppD/PropositionD2.lean`, `AppD/PropositionD2Fractional.lean`, `AppD/HeatFlowLp.lean`, `AppD/PropositionD1Fractional.lean` and `AppD/PropositionD5Fractional.lean`, `AppD/HeatSquareHighSteps.lean` and `AppD/HeatSquareHigh.lean`).

| Result | Name | Status |
| --- | --- | --- |
| Proposition D.1 |  | in progress (the first inequality of (D.2), `α ∉ ℕ`, every `p ∈ (1, ∞)`, on the class of Remark B.6 (`∑ ∂^l f_l`, `f_l ∈ L^p(ℝ^d)`): `propositionD1_distribution`, with the cases `u ∈ L^p` (`propositionD1_fractional`) and `∂^l u` (`propositionD1_fractional_foldr`); the first inequality of (D.1), `α ∈ ℕ`, every `p ∈ (1, ∞)`, on the same class: `propositionD1_integer_lower` (statement `propositionD1_integer_lower_statement`, batch b7; route audit ra20); the second inequality of (D.1) stated (`propositionD1_integer_upper_statement`, batch b7) and not proved (Step 1 needs Remark B.6 on `ℝ^d` at order `α`); the second inequality of (D.2) not stated (Step 2 needs (D.25), cited from [128]); a variant of the first inequality of (D.1) for `p = 2` and integer orders, with the normalized norm of `H^{-m}(B_1)`, is used for (4.126): `negativeIntegerSobolevNorm_le_heatBracket`; see CORRESPONDENCE.md) |
| Proposition D.2 |  | proved ((D.3), `α ∈ ℕ` (`α = 0` included), every `q ∈ (1, ∞)` and `k ∈ ℕ ∩ (α, ∞)`: `propositionD2_integer`, statement `propositionD2_integer_statement` (batch b2), Step 4 by the Marcinkiewicz interpolation theorem (`marcinkiewicz_interpolation_strong`), route deviation, erratum D2-reverse in Step 3, route audits ra11, ra13; (D.4), `α ∉ ℕ`, every `k ∈ ℕ ∩ (α, ∞)`, with `C(k, α, d)` chosen before `q` as printed (batch b4): `propositionD2_fractional`, route deviation, erratum D.2-frac (rework fx05, audit ra19); (D.3) for `q = 2` is also `propositionD2_two`, which is Lemma D.3; see CORRESPONDENCE.md) |
| Lemma D.3 |  | proved (`lemmaD3`; see CORRESPONDENCE.md) |
| Lemma D.4 |  | proved (`lemmaD4`; see CORRESPONDENCE.md) |
| Proposition D.5 |  | in progress (`α ∉ ℕ`: `propositionD5_fractional_of_lifting`, from the observation `‖u‖_{W^{α,q}} ≤ C ‖u‖_{L^q} + ‖∇^k u‖_{W^{α-k,q}}` of the book's proof, which the book does not prove, taken as a hypothesis; the first inequality of (D.2) for `∇^k u`: `propositionD1_fractional_foldr`; `α ∈ ℕ` not proved; see CORRESPONDENCE.md) |
| Remark D.6 |  | proved, route audit of the zero extension files ra-wave7 (c97) PASS: (D.26) for `p > 2`, (D.27), (D.28) (`remarkD6_D26`, `AppD/RemarkD6Local.lean`; `remarkD6_D27`, `AppD/FractionalHardyGT1.lean`; `remarkD6_D28`, `AppD/RemarkD6D28.lean`), with the zero extension bound for `βq > 1` (`zeroExtensionBoundGT1`, `AppD/FractionalHardyChain.lean`, `AppD/FractionalHardyOuter.lean`, `AppD/FractionalHardyGT1.lean`) (the local statements approved: (D.26) for `p > 2` `remarkD6_D26_statement`, (D.27) `remarkD6_D27_statement` and (D.28) `remarkD6_D28_statement` restated under STATEMENT ERRATUM D6-frac (critical exponent `(α − ⌊α⌋)p/(p−1) = 1`, resp. `α − ⌊α⌋ = 1/2`, excluded; b8 approval withdrawn, batch b12, approved by lc-coord 2026-12-09T04:31Z (replaces b8 for (D.27)/(D.28))), with the norm of `W^{-α,p}(B₁)` `negativeSobolevNormBall`, `AppD/RemarkD6Statements.lean`; the integer case of (D.26) at `p = 2` is proved, `negativeIntegerSobolevNorm_le_heatSquareFunction`; for `βq < 1`, the extension by zero `fractionalSeminorm_rpow_le_of_test_of_lt_one` with the fractional Hardy inequality `lintegral_hardy_weight_le`, library, `AppD/FractionalZeroExtension.lean`, `AppD/FractionalHardyGeometry.lean`, `AppD/FractionalHardy.lean`) |

## Appendix E: Parabolic Green Functions

Module `AppE/ParabolicGreenFunctions.lean` (statements in `AppE/Statements.lean`, with the parabolic Green function `IsParabolicGreenFunction`; proofs in `AppE/ReverseHolderImprovement.lean`).

| Result | Name | Status |
| --- | --- | --- |
| Proposition E.1 |  | proved (`propositionE1_holds`, `AppE/PropositionE1Holds.lean`, from `propositionE1_of` (`AppE/PropositionE1Of.lean`; printed steps, (E.9) by the printed route with Lemma E.4 on the pole difference quotients as a filled gap, ruling c60fix-F1; route audits ra-c60, ra-c60fix) and `lemma_E_8_holds`; statement `propositionE1_statement`, `AppE/Statements.lean`; (E.7) and (E.8) for every parabolic Green function by uniqueness, `greenBounds_of_propositionE1`; see CORRESPONDENCE.md) |
| Proposition E.3 |  | proved (`propositionE3_holds`, `AppE/PropositionE3Holds.lean`, filled gap, De Giorgi–Nash–Moser route; statement `propositionE3_statement`, `AppE/Statements.lean`, with errata E3-r, E3-gamma; ball case `propositionE3_balls_statement` by `propositionE3_balls_of_propositionE3`; route audits ra-E3a, ra-E3b) |
| Lemma E.4 |  | proved (`lemma_E_4`, `AppE/LemmaE4.lean`; see CORRESPONDENCE.md) |
| Lemma E.5 | `AppE/LemmaE5.lean`, `AppE/LemmaE5Steps.lean` | proved (`lemma_E_5`; errata E5-1, E5-2; d = 0 separate case, form forced); see CORRESPONDENCE.md and DEVIATIONS.md |
| Lemma E.6 |  | proved, route deviation, erratum E.6-Young (`lemma_E_6`, conclusion on `⅔U` as printed; general measurable space in `reverseHolder_improvement`); see CORRESPONDENCE.md |
| Lemma E.7 | `AppE/LemmaE7.lean`, `AppE/LemmaE7Steps.lean`, `AppE/LemmaE7Tools.lean`, `AppE/LemmaE7Early.lean`, `AppE/LemmaE7Late.lean`, `AppE/LemmaE7Every.lean` | proved (`lemma_E_7`; route deviation erratum E7-1 for t ⩾ cδ⁻², approved by lc-coord 2026-12-09; (E.25) filled gap, form forced); see CORRESPONDENCE.md and DEVIATIONS.md |
| Lemma E.8 | `AppE/LemmaE8Pole.lean`, `AppE/LemmaE8Assembly.lean`, `AppE/LemmaE8Of.lean`, `AppE/LemmaE8Bounds.lean`, `AppE/LemmaE8Region.lean`, `AppE/LemmaE8Limit.lean`, `AppE/LemmaE8Step2.lean`, `AppE/LemmaE8Mass.lean`, `AppE/LemmaE8MassLimit.lean`, `AppE/LemmaE8Column.lean`, `AppE/LemmaE8Holder.lean`, `AppE/LemmaE8Far.lean`, `AppE/LemmaE8Grad.lean`, `AppE/LemmaE8Every.lean`, `AppE/LemmaE8E31.lean`, `AppE/LemmaE8Interfaces.lean`, `AppE/LemmaE8Zero.lean` | proved (`lemma_E_8_holds`, `AppE/LemmaE8Holds.lean`, from `E8.lemma_E_8_of_E3` and `propositionE3_balls_holds`; before Proposition E.3 it was proved conditional on `propositionE3_balls_statement` (`E8.lemma_E_8_of_E3`, `AppE/LemmaE8Pole.lean`; `E8.lemma_E_8_of` with both inputs; d = 0 separate case, form forced (`lemma_E_8_zero`); route audit ra-E8) (statement approved, `lemmaE8_statement`, `AppE/Statements.lean`, with the memberships in `H¹_par` of (E.28) on unbounded sets read locally, as (8.2) defines `H¹_par(I × U)` for bounded `U`; for the existence input of Step 1, the `L²` energy bound of the Cauchy–Dirichlet problem on `(0, T) × B_R`, `CauchyDirichlet.lintegral_sq_le_initial`, library, `AppE/CauchyDirichletEnergy.lean`; existence input (E.34): `cauchyDirichletBall_existence` (`AppE/CauchyDirichletBall.lean`, library, b15a, proved)) |
