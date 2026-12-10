import QuantitativeStochasticHomogenization.Ch07.Sec02.C1GammaChartCover

/-!
# A `C^{1,γ}` defining function near a compact piece of the boundary

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Lemma 7.15, the choice of the `C^{1,γ}` domain `Ũ` (AKM.txt 18117–18124). The printed
proof only states that such a `Ũ` can be selected. Filled gap (AKM.txt 18117–18124): the
construction of `Ũ` starts from a defining function `ρ` of `U` near `∂U ∩ B̄_1`, built from the
charts and a partition of unity (step 2.2 of the construction):
* `ρ_j(y) = g_j(y'_j) - y_{j,i_j}` in the coordinates `y_j = Q_j y` of the chart `j`
  (`chartDefining`), so that `U = {ρ_j < 0}` and `∂U = {ρ_j = 0}` in the chart ball;
* `ρ = ∑_j ζ_j ρ_j - ζ₀` (`DefiningData.rho`), with the partition of unity `ζ₀, ζ_j` of
  `exists_c1GammaChartCover` (`ζ₀` supported in `U`, `ζ_j` in the half chart balls).

Results, for `D : DefiningData U γ` (the charts and the partition of unity,
`exists_definingData`):
* (a) `ρ` is `C^{1,γ}` near every point (`DefiningData.exists_isCkAlphaOn`) and `C¹`
  (`DefiningData.contDiff_rho`);
* (b) `ρ < 0` on `U ∩ O`, `ρ > 0` on `O \ Ū`, `ρ = 0` on `∂U`, where `O ⊇ B ∩ Ū` is the open set
  on which the partition of unity sums to `1` (`rho_neg`, `rho_pos`, `rho_eq_zero`);
* (c) `|∇ρ(p)| ≥ 1` at `p ∈ ∂U ∩ O` (`one_le_euclideanNorm_gradient`). Two one-sided charts at
  `p` have positively proportional gradients (`exists_pos_smul_of_neg_imp`, from the fact that
  `U` lies on the same side, `fderiv_nonpos_of_neg_imp`); so `∇ρ(p) = ∑ ζ_j(p) ∇ρ_j(p)` is a
  combination with nonnegative weights of positively proportional vectors with `|∇ρ_j(p)| ≥ 1`;
* (d) a collar: an open `V ⊇ B ∩ ∂U` with compact closure in `O` on which `|∇ρ| > 1/2`, and
  `δ₁ > 0` with `ρ ≤ -δ₁` on `(B ∩ U) \ V` (`DefiningData.exists_collar`, by compactness).

Norms of gradients are Euclidean: `euclideanNorm (gradient ρ p)`.
-/

open Set Filter
open scoped NNReal Matrix Topology

noncomputable section

namespace QSH

namespace DefiningFunction

variable {d : ℕ}

/-! ## Euclidean facts -/

/-- The vector `(ℓ e_1, …, ℓ e_d)` of a linear functional `ℓ`. -/
def gradVec (ℓ : Vec d →L[ℝ] ℝ) : Vec d := fun k => ℓ (Pi.single k 1)

theorem apply_eq_dot (ℓ : Vec d →L[ℝ] ℝ) (v : Vec d) : ℓ v = dot (gradVec ℓ) v := by
  have hv : v = ∑ k, v k • (Pi.single k 1 : Vec d) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  simp only [map_sum, map_smul, smul_eq_mul, dot, gradVec]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem gradVec_smul (c : ℝ) (ℓ : Vec d →L[ℝ] ℝ) : gradVec (c • ℓ) = c • gradVec ℓ := by
  ext k
  simp [gradVec]

/-- Cauchy–Schwarz for `dot`. -/
theorem abs_dot_le (a b : Vec d) : |dot a b| ≤ euclideanNorm a * euclideanNorm b := by
  have ha : 0 ≤ euclideanSq a := by
    unfold euclideanSq dot
    exact Finset.sum_nonneg fun k _ => mul_self_nonneg (a k)
  rw [euclideanNorm, euclideanNorm, ← Real.sqrt_mul ha]
  refine Real.abs_le_sqrt ?_
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  simpa [dot, euclideanSq, sq] using h

theorem euclideanNorm_smul (c : ℝ) (v : Vec d) :
    euclideanNorm (c • v) = |c| * euclideanNorm v := by
  have h : euclideanSq (c • v) = c ^ 2 * euclideanSq v := by
    simp only [euclideanSq, dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [euclideanNorm, euclideanNorm, h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

theorem ne_zero_of_one_le_euclideanNorm {ℓ : Vec d →L[ℝ] ℝ}
    (h : 1 ≤ euclideanNorm (gradVec ℓ)) : ℓ ≠ 0 := by
  rintro rfl
  simp [gradVec, euclideanNorm, euclideanSq, dot] at h
  linarith

/-! ## The chart defining function -/

variable {U : Set (Vec d)} {γ L M : ℝ≥0} {x y : Vec d} {r : ℝ}
  {Q : Matrix (Fin d) (Fin d) ℝ} {i : Fin d} {g : ({k : Fin d // k ≠ i} → ℝ) → ℝ}
  {W : Set ({k : Fin d // k ≠ i} → ℝ)}

/-- `y ↦ y'`, the coordinates of `Q y` other than `i`, as a continuous linear map. -/
def chartCoords (Q : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) :
    Vec d →L[ℝ] ({k : Fin d // k ≠ i} → ℝ) :=
  ContinuousLinearMap.pi fun k => (ContinuousLinearMap.proj k.1).comp
    (LinearMap.toContinuousLinearMap (Matrix.mulVecLin Q))

/-- `y ↦ (Q y)_i` as a continuous linear map. -/
def chartHeight (Q : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) : Vec d →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (LinearMap.toContinuousLinearMap (Matrix.mulVecLin Q))

theorem chartCoords_apply (y : Vec d) : chartCoords Q i y = coordsExcept i (Q *ᵥ y) := rfl

theorem chartHeight_apply (y : Vec d) : chartHeight Q i y = (Q *ᵥ y) i := rfl

/-- The chart defining function `ρ_j(y) = g(y') - y_i` in the coordinates `Q y`. -/
def chartDefining (Q : Matrix (Fin d) (Fin d) ℝ) (i : Fin d)
    (g : ({k : Fin d // k ≠ i} → ℝ) → ℝ) (y : Vec d) : ℝ :=
  g (coordsExcept i (Q *ᵥ y)) - (Q *ᵥ y) i

/-- The unit vector `Qᵀ e_i`, the direction of the coordinate `i` of the chart. -/
def chartNormal (Q : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) : Vec d := Qᵀ *ᵥ Pi.single i 1

theorem chartNormal_apply (k : Fin d) : chartNormal Q i k = Q i k := by
  simp [chartNormal, Matrix.mulVec, dotProduct, Pi.single_apply]

theorem euclideanNorm_chartNormal (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    euclideanNorm (chartNormal Q i) = 1 := by
  have hsq : euclideanSq (chartNormal Q i) = 1 := by
    have h1 := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).1 hQ) i) i
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
    simp only [euclideanSq, dot, chartNormal_apply]
    simpa [Matrix.star_apply] using h1
  rw [euclideanNorm, hsq, Real.sqrt_one]

theorem chartCoords_chartNormal (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    chartCoords Q i (chartNormal Q i) = 0 := by
  rw [chartCoords_apply, chartNormal, mulVec_transpose_mulVec_of_mem_orthogonalGroup hQ]
  ext k
  simp [coordsExcept, k.2]

theorem chartHeight_chartNormal (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    chartHeight Q i (chartNormal Q i) = 1 := by
  rw [chartHeight_apply, chartNormal, mulVec_transpose_mulVec_of_mem_orthogonalGroup hQ]
  simp

/-- In a chart ball, `ρ_j < 0` exactly on `U`. -/
theorem chartDefining_neg_iff (h : IsC1GammaChartBall U γ L M x r Q i g W)
    (hy : y ∈ ball x r) : chartDefining Q i g y < 0 ↔ y ∈ U := by
  have h9 := h.2.2.2.2.2.2.2.2
  constructor
  · intro hneg
    have : y ∈ U ∩ ball x r := by
      rw [h9]
      exact ⟨hy, by unfold chartDefining at hneg; linarith⟩
    exact this.1
  · intro hyU
    have : y ∈ U ∩ ball x r := ⟨hyU, hy⟩
    rw [h9] at this
    unfold chartDefining
    linarith [this.2]

/-- In a chart ball of an open set, `ρ_j = 0` exactly on `∂U`. -/
theorem chartDefining_eq_zero_iff (hUo : IsOpen U) (h : IsC1GammaChartBall U γ L M x r Q i g W)
    (hy : y ∈ ball x r) : chartDefining Q i g y = 0 ↔ y ∈ frontier U := by
  have hf := h.frontier_inter_eq hUo
  constructor
  · intro h0
    have : y ∈ frontier U ∩ ball x r := by
      rw [hf]
      exact ⟨hy, by unfold chartDefining at h0; linarith⟩
    exact this.1
  · intro hyf
    have : y ∈ frontier U ∩ ball x r := ⟨hyf, hy⟩
    rw [hf] at this
    unfold chartDefining
    linarith [this.2]

/-- In a chart ball of an open set, `ρ_j > 0` off `Ū`. -/
theorem chartDefining_pos (hUo : IsOpen U) (h : IsC1GammaChartBall U γ L M x r Q i g W)
    (hy : y ∈ ball x r) (hyc : y ∉ closure U) : 0 < chartDefining Q i g y := by
  rcases lt_trichotomy (chartDefining Q i g y) 0 with hlt | heq | hgt
  · exact absurd (subset_closure ((chartDefining_neg_iff h hy).1 hlt)) hyc
  · exact absurd (frontier_subset_closure ((chartDefining_eq_zero_iff hUo h hy).1 heq)) hyc
  · exact hgt

/-- The derivative of `ρ_j` in the chart ball: `Dρ_j(y) = Dg(y') ∘ (y ↦ y') - (y ↦ y_i)`. -/
theorem hasFDerivAt_chartDefining (h : IsC1GammaChartBall U γ L M x r Q i g W)
    (hy : y ∈ ball x r) :
    HasFDerivAt (chartDefining Q i g)
      ((fderiv ℝ g (chartCoords Q i y)).comp (chartCoords Q i) - chartHeight Q i) y := by
  obtain ⟨-, -, hWo, hmaps, hg, -⟩ := h
  have hgd : DifferentiableAt ℝ g (chartCoords Q i y) :=
    HolderCalculus.differentiableAt_of_contDiffOn_one hWo
      (HolderCalculus.isCkAlphaOn_one_iff.1 hg).1 (hmaps hy)
  exact (hgd.hasFDerivAt.comp y (chartCoords Q i).hasFDerivAt).sub
    (chartHeight Q i).hasFDerivAt

/-- `|∇ρ_j| ≥ 1` in the chart ball: `Dρ_j(y) (Qᵀ e_i) = -1` and `|Qᵀ e_i| = 1`. -/
theorem one_le_euclideanNorm_gradVec_chart (h : IsC1GammaChartBall U γ L M x r Q i g W)
    (hy : y ∈ ball x r) :
    1 ≤ euclideanNorm (gradVec (fderiv ℝ (chartDefining Q i g) y)) := by
  have hQ := h.2.1
  rw [(hasFDerivAt_chartDefining h hy).fderiv]
  have hval : ((fderiv ℝ g (chartCoords Q i y)).comp (chartCoords Q i) - chartHeight Q i)
      (chartNormal Q i) = -1 := by
    rw [sub_apply, ContinuousLinearMap.comp_apply,
      chartCoords_chartNormal hQ, chartHeight_chartNormal hQ, map_zero]
    ring
  have := abs_dot_le (gradVec ((fderiv ℝ g (chartCoords Q i y)).comp (chartCoords Q i) -
    chartHeight Q i)) (chartNormal Q i)
  rw [← apply_eq_dot, hval, euclideanNorm_chartNormal hQ] at this
  simpa using this

/-- `C^{1,α}` regularity on an open set depends only on the values on the set. -/
theorem isCkAlphaOn_one_congr {f f' : Vec d → ℝ} {α : ℝ≥0} {s : Set (Vec d)} (hs : IsOpen s)
    (h : EqOn f f' s) (hf' : IsCkAlphaOn 1 α f' s) : IsCkAlphaOn 1 α f s := by
  rw [HolderCalculus.isCkAlphaOn_one_iff] at hf' ⊢
  obtain ⟨hf1, C, hC⟩ := hf'
  refine ⟨hf1.congr h, C, (HolderCalculus.holderOnWith_congr fun z hz => ?_).2 hC⟩
  exact Filter.EventuallyEq.fderiv_eq
    (Filter.mem_of_superset (hs.mem_nhds hz) fun w hw => h hw)

/-- **`ζ ρ_j` is `C^{1,γ}` near every point** (fact (a) for one term): inside the chart ball by the
product rule (on an auxiliary convex bounded neighborhood, a sup-norm ball, where `ρ_j` is
`γ`-Hölder), and outside `tsupport ζ` because the term vanishes there. -/
theorem exists_isCkAlphaOn_chartTerm (h : IsC1GammaChartBall U γ L M x r Q i g W) (hγ : γ ≤ 1)
    {ζ : Vec d → ℝ} (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hζc : HasCompactSupport ζ)
    (hζs : tsupport ζ ⊆ ball x (r / 2)) (y : Vec d) :
    ∃ V : Set (Vec d), IsOpen V ∧ y ∈ V ∧
      IsCkAlphaOn 1 γ (fun z => ζ z * chartDefining Q i g z) V := by
  have hζ2 : ContDiff ℝ 2 ζ := by simpa using contDiff_infty.1 hζ 2
  by_cases hy : y ∈ tsupport ζ
  · have hyb : y ∈ ball x r := C1GammaBall.ball_subset_ball x (by linarith [h.1]) (hζs hy)
    obtain ⟨-, -, hWo, hmaps, hg, -⟩ := h
    have hPo : IsOpen (chartCoords Q i ⁻¹' W ∩ ball x r) :=
      (hWo.preimage (chartCoords Q i).continuous).inter (C1GammaBall.isOpen_ball x r)
    have hρP : IsCkAlphaOn 1 γ (chartDefining Q i g) (chartCoords Q i ⁻¹' W ∩ ball x r) := by
      have h1 := HolderCalculus.isCkAlphaOn_one_comp_clm hWo hg (chartCoords Q i)
      have h2 := HolderCalculus.isCkAlphaOn_one_sub
        (hWo.preimage (chartCoords Q i).continuous) h1
        (HolderCalculus.isCkAlphaOn_one_clm (chartHeight Q i))
      exact HolderCalculus.isCkAlphaOn_mono h2 inter_subset_left
    obtain ⟨ε, hε, hεP⟩ := Metric.isOpen_iff.1 hPo y ⟨hmaps hyb, hyb⟩
    have hV := HolderCalculus.isCkAlphaOn_mono hρP hεP
    obtain ⟨C, hC⟩ := HolderCalculus.exists_holderOnWith_of_isCkAlphaOn_one Metric.isOpen_ball
      (convex_ball y ε) Metric.isBounded_ball hγ hV
    exact ⟨Metric.ball y ε, Metric.isOpen_ball, Metric.mem_ball_self hε,
      HolderCalculus.isCkAlphaOn_one_mul_of_contDiff_two Metric.isOpen_ball
        Metric.isBounded_ball hγ hζ2 hζc hV ⟨C, hC⟩⟩
  · refine ⟨(tsupport ζ)ᶜ, (isClosed_tsupport ζ).isOpen_compl, hy, ?_⟩
    refine isCkAlphaOn_one_congr (isClosed_tsupport ζ).isOpen_compl (f' := fun _ => 0)
      (fun z hz => ?_) (HolderCalculus.isCkAlphaOn_one_const 0)
    have : ζ z = 0 := by
      by_contra hz0
      exact hz (subset_tsupport _ hz0)
    simp [this]

/-! ## The defining function -/

/-- **The data of the defining function**: finitely many `C^{1,γ}` chart balls with common
constants and a smooth partition of unity `ζ₀, ζ_j` (`ζ₀` supported in `U`, `ζ_j` in the half
chart balls) summing to `1` on an open set `O` (from `exists_c1GammaChartCover`). -/
structure DefiningData (U : Set (Vec d)) (γ : ℝ≥0) where
  J : ℕ
  L : ℝ≥0
  M : ℝ≥0
  x : Fin J → Vec d
  r : Fin J → ℝ
  Q : Fin J → Matrix (Fin d) (Fin d) ℝ
  i : Fin J → Fin d
  g : (j : Fin J) → ({k : Fin d // k ≠ i j} → ℝ) → ℝ
  W : (j : Fin J) → Set ({k : Fin d // k ≠ i j} → ℝ)
  ζ₀ : Vec d → ℝ
  ζ : Fin J → Vec d → ℝ
  O : Set (Vec d)
  chart : ∀ j, IsC1GammaChartBall U γ L M (x j) (r j) (Q j) (i j) (g j) (W j)
  smooth₀ : ContDiff ℝ (⊤ : ℕ∞) ζ₀
  compact₀ : HasCompactSupport ζ₀
  support₀ : tsupport ζ₀ ⊆ U
  nonneg₀ : ∀ y, 0 ≤ ζ₀ y
  smooth : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (ζ j)
  compact : ∀ j, HasCompactSupport (ζ j)
  support : ∀ j, tsupport (ζ j) ⊆ ball (x j) (r j / 2)
  nonneg : ∀ j y, 0 ≤ ζ j y
  isOpen_O : IsOpen O
  sum_eq_one : ∀ y ∈ O, ζ₀ y + ∑ j, ζ j y = 1

/-- **Existence of the data** for a `C^{1,γ}` domain and a compact `B`, with `B ∩ Ū ⊆ O` and the
chart centers on `B ∩ ∂U`. -/
theorem exists_definingData (hU : IsCkAlphaDomain 1 γ U) {B : Set (Vec d)} (hB : IsCompact B) :
    ∃ D : DefiningData U γ, B ∩ closure U ⊆ D.O ∧ ∀ j, D.x j ∈ B ∩ frontier U := by
  obtain ⟨J, L, M, x, r, Q, i, g, W, U₀, ζ₀, ζ, O, hx, hch, -, -, hcl, -, -, hζ₀, hζ₀c, hζ₀s,
    hζ₀01, hζ, hζc, hζs, hζ01, hOo, hBO, hsum⟩ := exists_c1GammaChartCover hU hB
  exact ⟨⟨J, L, M, x, r, Q, i, g, W, ζ₀, ζ, O, hch, hζ₀, hζ₀c,
    hζ₀s.trans (subset_closure.trans hcl), fun y => (hζ₀01 y).1, hζ, hζc, hζs,
    fun j y => (hζ01 j y).1, hOo, hsum⟩, hBO, hx⟩

namespace DefiningData

variable (D : DefiningData U γ)

/-- **The defining function** `ρ = ∑_j ζ_j ρ_j - ζ₀`. -/
def rho (y : Vec d) : ℝ :=
  ∑ j, D.ζ j y * chartDefining (D.Q j) (D.i j) (D.g j) y - D.ζ₀ y

/-- The derivative at `p` of the chart defining function `ρ_j`. -/
def chartDeriv (j : Fin D.J) (p : Vec d) : Vec d →L[ℝ] ℝ :=
  fderiv ℝ (chartDefining (D.Q j) (D.i j) (D.g j)) p

variable {D}

theorem mem_ball_of_ne_zero {j : Fin D.J} {y : Vec d} (h : D.ζ j y ≠ 0) :
    y ∈ ball (D.x j) (D.r j) :=
  C1GammaBall.ball_subset_ball _ (by linarith [(D.chart j).1])
    (D.support j (subset_tsupport _ h))

theorem term_nonpos {y : Vec d} (hy : y ∈ U) (j : Fin D.J) :
    D.ζ j y * chartDefining (D.Q j) (D.i j) (D.g j) y ≤ 0 := by
  by_cases h : D.ζ j y = 0
  · rw [h, zero_mul]
  · have hneg := (chartDefining_neg_iff (D.chart j) (mem_ball_of_ne_zero h)).2 hy
    nlinarith [D.nonneg j y]

/-! ### (b) Signs -/

theorem sum_eq_one_of_zero {y : Vec d} (hO : y ∈ D.O) (h0 : D.ζ₀ y = 0) :
    ∑ j, D.ζ j y = 1 := by
  have := D.sum_eq_one y hO
  rwa [h0, zero_add] at this

/-- **`ρ < 0` on `U ∩ O`.** -/
theorem rho_neg {y : Vec d} (hy : y ∈ U) (hO : y ∈ D.O) : D.rho y < 0 := by
  unfold rho
  have hle : ∀ j, D.ζ j y * chartDefining (D.Q j) (D.i j) (D.g j) y ≤ 0 := term_nonpos hy
  by_cases h0 : D.ζ₀ y = 0
  · obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (by rw [sum_eq_one_of_zero hO h0]; exact one_ne_zero)
    have hjneg : D.ζ j y * chartDefining (D.Q j) (D.i j) (D.g j) y < 0 := by
      have hpos : 0 < D.ζ j y := lt_of_le_of_ne (D.nonneg j y) (Ne.symm hj)
      have hneg := (chartDefining_neg_iff (D.chart j) (mem_ball_of_ne_zero hj)).2 hy
      nlinarith
    have h1 := Finset.add_sum_erase Finset.univ
      (fun k => D.ζ k y * chartDefining (D.Q k) (D.i k) (D.g k) y) (Finset.mem_univ j)
    have h2 := Finset.sum_nonpos fun k (_ : k ∈ Finset.univ.erase j) => hle k
    linarith [D.nonneg₀ y]
  · have hpos : 0 < D.ζ₀ y := lt_of_le_of_ne (D.nonneg₀ y) (Ne.symm h0)
    have := Finset.sum_nonpos fun j (_ : j ∈ Finset.univ) => hle j
    linarith

/-- **`ρ > 0` on `O \ Ū`.** -/
theorem rho_pos (hUo : IsOpen U) {y : Vec d} (hy : y ∉ closure U) (hO : y ∈ D.O) :
    0 < D.rho y := by
  unfold rho
  have h0 : D.ζ₀ y = 0 := by
    by_contra h
    exact hy (subset_closure (D.support₀ (subset_tsupport _ h)))
  have hge : ∀ j, 0 ≤ D.ζ j y * chartDefining (D.Q j) (D.i j) (D.g j) y := fun j => by
    by_cases h : D.ζ j y = 0
    · rw [h, zero_mul]
    · have := chartDefining_pos hUo (D.chart j) (mem_ball_of_ne_zero h) hy
      nlinarith [D.nonneg j y]
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (by rw [sum_eq_one_of_zero hO h0]; exact one_ne_zero)
  have hjpos : 0 < D.ζ j y * chartDefining (D.Q j) (D.i j) (D.g j) y :=
    mul_pos (lt_of_le_of_ne (D.nonneg j y) (Ne.symm hj))
      (chartDefining_pos hUo (D.chart j) (mem_ball_of_ne_zero hj) hy)
  have hsingle := Finset.single_le_sum (fun k (_ : k ∈ Finset.univ) => hge k) (Finset.mem_univ j)
  rw [h0]
  linarith

/-- **`ρ = 0` on `∂U`.** -/
theorem rho_eq_zero (hUo : IsOpen U) {y : Vec d} (hy : y ∈ frontier U) : D.rho y = 0 := by
  unfold rho
  have hyU : y ∉ U := by
    rw [hUo.frontier_eq] at hy
    exact hy.2
  have h0 : D.ζ₀ y = 0 := by
    by_contra h
    exact hyU (D.support₀ (subset_tsupport _ h))
  have hterm : ∀ j, D.ζ j y * chartDefining (D.Q j) (D.i j) (D.g j) y = 0 := fun j => by
    by_cases h : D.ζ j y = 0
    · rw [h, zero_mul]
    · rw [(chartDefining_eq_zero_iff hUo (D.chart j) (mem_ball_of_ne_zero h)).2 hy, mul_zero]
  rw [Finset.sum_eq_zero fun j _ => hterm j, h0, sub_zero]

/-! ### (a) Regularity -/

/-- **`ρ` is `C^{1,γ}` near every point.** -/
theorem exists_isCkAlphaOn (hγ : γ ≤ 1) (y : Vec d) :
    ∃ V : Set (Vec d), IsOpen V ∧ y ∈ V ∧ IsCkAlphaOn 1 γ D.rho V := by
  choose V hVo hyV hV using fun j => exists_isCkAlphaOn_chartTerm (D.chart j) hγ (D.smooth j)
    (D.compact j) (D.support j) y
  have hV'o : IsOpen ((⋂ j, V j) ∩ ball y 1) :=
    (isOpen_iInter_of_finite hVo).inter (C1GammaBall.isOpen_ball y 1)
  have hV'b : Bornology.IsBounded ((⋂ j, V j) ∩ ball y 1) :=
    (Metric.isBounded_ball.subset (C1GammaBall.ball_subset_metricBall y 1)).subset
      inter_subset_right
  refine ⟨(⋂ j, V j) ∩ ball y 1, hV'o, ⟨mem_iInter.2 hyV, C1GammaBall.mem_ball_self y one_pos⟩,
    ?_⟩
  have hsum := HolderCalculus.isCkAlphaOn_one_sum Finset.univ hV'o
    (f := fun j z => D.ζ j z * chartDefining (D.Q j) (D.i j) (D.g j) z)
    fun j _ => HolderCalculus.isCkAlphaOn_mono (hV j)
      (inter_subset_left.trans (iInter_subset _ j))
  have h0 : IsCkAlphaOn 1 γ D.ζ₀ ((⋂ j, V j) ∩ ball y 1) :=
    HolderCalculus.isCkAlphaOn_one_of_contDiff_two hV'b hγ
      (by simpa using contDiff_infty.1 D.smooth₀ 2) D.compact₀
  exact HolderCalculus.isCkAlphaOn_one_sub hV'o hsum h0

/-- **`ρ` is `C¹`.** -/
theorem contDiff_rho (hγ : γ ≤ 1) : ContDiff ℝ 1 D.rho :=
  contDiff_iff_contDiffAt.2 fun y => by
    obtain ⟨V, hVo, hyV, hV⟩ := D.exists_isCkAlphaOn hγ y
    exact (HolderCalculus.isCkAlphaOn_one_iff.1 hV).1.contDiffAt (hVo.mem_nhds hyV)

end DefiningData

/-! ## (c) The gradient on the boundary -/

theorem eventually_neg_of_hasDerivAt {φ : ℝ → ℝ} {a : ℝ} (h : HasDerivAt φ a 0) (h0 : φ 0 = 0)
    (ha : a < 0) : ∀ᶠ t in 𝓝[>] (0 : ℝ), φ t < 0 := by
  filter_upwards [h.tendsto_slope_zero_right.eventually (eventually_lt_nhds ha),
    self_mem_nhdsWithin] with t h1 h2
  simp only [zero_add, h0, sub_zero, smul_eq_mul] at h1
  have ht : 0 < t := h2
  by_contra hφ
  have : 0 ≤ t⁻¹ * φ t := mul_nonneg (inv_nonneg.2 ht.le) (not_lt.1 hφ)
  linarith

theorem eventually_pos_of_hasDerivAt {φ : ℝ → ℝ} {a : ℝ} (h : HasDerivAt φ a 0) (h0 : φ 0 = 0)
    (ha : 0 < a) : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < φ t := by
  filter_upwards [h.tendsto_slope_zero_right.eventually (eventually_gt_nhds ha),
    self_mem_nhdsWithin] with t h1 h2
  simp only [zero_add, h0, sub_zero, smul_eq_mul] at h1
  have ht : 0 < t := h2
  by_contra hφ
  have : t⁻¹ * φ t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 ht.le) (not_lt.1 hφ)
  linarith

/-- **One side.** If `f₁ < 0` implies `f₂ < 0` near `p`, where both vanish, then a direction of
decrease of `f₁` is not a direction of increase of `f₂`. -/
theorem fderiv_nonpos_of_neg_imp {f₁ f₂ : Vec d → ℝ} {p : Vec d} {N : Set (Vec d)}
    (hN : N ∈ 𝓝 p) (h : ∀ y ∈ N, f₁ y < 0 → f₂ y < 0) {ℓ₁ ℓ₂ : Vec d →L[ℝ] ℝ}
    (h₁ : HasFDerivAt f₁ ℓ₁ p) (h₂ : HasFDerivAt f₂ ℓ₂ p) (hp₁ : f₁ p = 0) (hp₂ : f₂ p = 0)
    (v : Vec d) (hv : ℓ₁ v < 0) : ℓ₂ v ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have hl : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (x := (0 : ℝ))).smul_const v).const_add p
  have hline : ∀ (f : Vec d → ℝ) (ℓ : Vec d →L[ℝ] ℝ), HasFDerivAt f ℓ p →
      HasDerivAt (fun t : ℝ => f (p + t • v)) (ℓ v) 0 := fun f ℓ hf => by
    have hf' : HasFDerivAt f ℓ ((fun t : ℝ => p + t • v) 0) := by simpa using hf
    exact hf'.comp_hasDerivAt (0 : ℝ) hl
  have hN' : ∀ᶠ t in 𝓝[>] (0 : ℝ), p + t • v ∈ N := by
    have : Tendsto (fun t : ℝ => p + t • v) (𝓝 0) (𝓝 p) := by
      simpa using hl.continuousAt.tendsto
    exact (this.mono_left nhdsWithin_le_nhds).eventually hN
  have e₁ := eventually_neg_of_hasDerivAt (hline f₁ ℓ₁ h₁) (by simpa using hp₁) hv
  have e₂ := eventually_pos_of_hasDerivAt (hline f₂ ℓ₂ h₂) (by simpa using hp₂) hpos
  obtain ⟨t, ht₁, ht₂, htN⟩ := (e₁.and (e₂.and hN')).exists
  exact lt_asymm (h _ htN ht₁) ht₂

/-- **Two one-sided charts have positively proportional derivatives.** If `ℓ₂ v < 0` implies
`ℓ₁ v ≤ 0` for every `v`, and `ℓ₁, ℓ₂ ≠ 0`, then `ℓ₁ = c ℓ₂` with `c > 0`. -/
theorem exists_pos_smul_of_neg_imp {ℓ₁ ℓ₂ : Vec d →L[ℝ] ℝ} (h₁ : ℓ₁ ≠ 0) (h₂ : ℓ₂ ≠ 0)
    (h21 : ∀ v, ℓ₂ v < 0 → ℓ₁ v ≤ 0) : ∃ c : ℝ, 0 < c ∧ ℓ₁ = c • ℓ₂ := by
  obtain ⟨u, hu⟩ : ∃ u, ℓ₂ u ≠ 0 := by
    by_contra hall
    push Not at hall
    exact h₂ (ContinuousLinearMap.ext fun u => by simpa using hall u)
  set w : Vec d := (-(ℓ₂ u)⁻¹) • u with hwdef
  have hw : ℓ₂ w = -1 := by
    rw [hwdef, map_smul, smul_eq_mul]
    field_simp
  -- `ℓ₁ v + ℓ₂ v ℓ₁ w ≤ 0` for every `v`: test `h21` on `v + s w`, `s > ℓ₂ v`, and let `s ↓ ℓ₂ v`
  have key : ∀ v, ℓ₁ v + ℓ₂ v * ℓ₁ w ≤ 0 := by
    intro v
    have hcl : IsClosed {s : ℝ | ℓ₁ v + s * ℓ₁ w ≤ 0} :=
      isClosed_le (continuous_const.add (continuous_id.mul continuous_const)) continuous_const
    have hsub : Ioi (ℓ₂ v) ⊆ {s : ℝ | ℓ₁ v + s * ℓ₁ w ≤ 0} := fun s hs => by
      have hs' : ℓ₂ v < s := hs
      have hlt : ℓ₂ (v + s • w) < 0 := by
        rw [map_add, map_smul, hw, smul_eq_mul]
        linarith
      have := h21 _ hlt
      rw [map_add, map_smul, smul_eq_mul] at this
      exact this
    exact hcl.closure_subset_iff.2 hsub (by rw [closure_Ioi]; exact mem_Ici.2 le_rfl)
  have hw1 : ℓ₁ w ≤ 0 := h21 w (by rw [hw]; norm_num)
  have heq : ℓ₁ = (-ℓ₁ w) • ℓ₂ := by
    ext v
    have h1 := key v
    have h2 := key (-v)
    rw [map_neg, map_neg] at h2
    show ℓ₁ v = (-ℓ₁ w) • ℓ₂ v
    rw [smul_eq_mul]
    nlinarith
  refine ⟨-ℓ₁ w, lt_of_le_of_ne (neg_nonneg.2 hw1) fun h0 => h₁ ?_, heq⟩
  rw [heq, ← h0, zero_smul]

namespace DefiningData

variable {D : DefiningData U γ}

/-- **`|∇ρ(p)| ≥ 1` on `∂U ∩ O`** (fact (c)). At `p ∈ ∂U` the terms `ρ_j ∇ζ_j` and `∇ζ₀` vanish,
so `∇ρ(p) = ∑_j ζ_j(p) ∇ρ_j(p)`; the `∇ρ_j(p)` with `ζ_j(p) ≠ 0` are positive multiples of one
of them (the charts see `U` on the same side), each has length `≥ 1`, and `∑_j ζ_j(p) = 1`. -/
theorem one_le_euclideanNorm_gradient (hUo : IsOpen U) {p : Vec d} (hp : p ∈ frontier U)
    (hpO : p ∈ D.O) : 1 ≤ euclideanNorm (gradient D.rho p) := by
  classical
  have hpU : p ∉ U := by
    have hp' := hp
    rw [hUo.frontier_eq] at hp'
    exact hp'.2
  -- `ζ₀` vanishes near `p`
  have hζ₀ : ∀ᶠ y in 𝓝 p, D.ζ₀ y = 0 := by
    have hpt : p ∉ tsupport D.ζ₀ := fun h => hpU (D.support₀ h)
    filter_upwards [(isClosed_tsupport D.ζ₀).isOpen_compl.mem_nhds hpt] with y hy
    by_contra h
    exact hy (subset_tsupport _ h)
  have hζ₀d : HasFDerivAt D.ζ₀ (0 : Vec d →L[ℝ] ℝ) p :=
    (hasFDerivAt_const (0 : ℝ) p).congr_of_eventuallyEq hζ₀
  -- the derivative of each term at `p`
  have hterm : ∀ j, HasFDerivAt (fun y => D.ζ j y * chartDefining (D.Q j) (D.i j) (D.g j) y)
      (D.ζ j p • D.chartDeriv j p) p := by
    intro j
    by_cases hj : p ∈ tsupport (D.ζ j)
    · have hb : p ∈ ball (D.x j) (D.r j) :=
        C1GammaBall.ball_subset_ball _ (by linarith [(D.chart j).1]) (D.support j hj)
      have hd := hasFDerivAt_chartDefining (D.chart j) hb
      have hz : chartDefining (D.Q j) (D.i j) (D.g j) p = 0 :=
        (chartDefining_eq_zero_iff hUo (D.chart j) hb).2 hp
      have hζd : HasFDerivAt (D.ζ j) (fderiv ℝ (D.ζ j) p) p :=
        ((D.smooth j).differentiable (by simp)).differentiableAt.hasFDerivAt
      have := hζd.mul hd
      rw [hz, zero_smul, add_zero, ← hd.fderiv] at this
      exact this
    · have hz : ∀ᶠ y in 𝓝 p, D.ζ j y = 0 := by
        filter_upwards [(isClosed_tsupport (D.ζ j)).isOpen_compl.mem_nhds hj] with y hy
        by_contra h
        exact hy (subset_tsupport _ h)
      rw [hz.self_of_nhds, zero_smul]
      exact (hasFDerivAt_const (0 : ℝ) p).congr_of_eventuallyEq
        (hz.mono fun y hy => by simp [hy])
  have hrho : HasFDerivAt D.rho (∑ j, D.ζ j p • D.chartDeriv j p) p := by
    have := (HasFDerivAt.fun_sum (u := Finset.univ) fun j _ => hterm j).sub hζ₀d
    rw [sub_zero] at this
    exact this
  -- the weights sum to `1`, and one chart `j₀` has positive weight
  have hsum : ∑ j, D.ζ j p = 1 := sum_eq_one_of_zero hpO hζ₀.self_of_nhds
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (by rw [hsum]; exact one_ne_zero : ∑ j, D.ζ j p ≠ 0)
  have hzero : ∀ j, D.ζ j p ≠ 0 → chartDefining (D.Q j) (D.i j) (D.g j) p = 0 := fun j h =>
    (chartDefining_eq_zero_iff hUo (D.chart j) (mem_ball_of_ne_zero h)).2 hp
  have hfd : ∀ j, D.ζ j p ≠ 0 →
      HasFDerivAt (chartDefining (D.Q j) (D.i j) (D.g j)) (D.chartDeriv j p) p := fun j h =>
    (hasFDerivAt_chartDefining (D.chart j) (mem_ball_of_ne_zero h)).differentiableAt.hasFDerivAt
  have hone : ∀ j, D.ζ j p ≠ 0 → 1 ≤ euclideanNorm (gradVec (D.chartDeriv j p)) := fun j h =>
    one_le_euclideanNorm_gradVec_chart (D.chart j) (mem_ball_of_ne_zero h)
  -- chart independence of the normal direction
  have hprop : ∀ j, D.ζ j p ≠ 0 →
      ∃ c : ℝ, 0 < c ∧ D.chartDeriv j p = c • D.chartDeriv j₀ p := by
    intro j hj
    refine exists_pos_smul_of_neg_imp (ne_zero_of_one_le_euclideanNorm (hone j hj))
      (ne_zero_of_one_le_euclideanNorm (hone j₀ hj₀)) fun v hv => ?_
    exact fderiv_nonpos_of_neg_imp (N := ball (D.x j) (D.r j) ∩ ball (D.x j₀) (D.r j₀))
      (((C1GammaBall.isOpen_ball _ _).inter (C1GammaBall.isOpen_ball _ _)).mem_nhds
        ⟨mem_ball_of_ne_zero hj, mem_ball_of_ne_zero hj₀⟩)
      (fun y hy hneg => (chartDefining_neg_iff (D.chart j) hy.1).2
        ((chartDefining_neg_iff (D.chart j₀) hy.2).1 hneg))
      (hfd j₀ hj₀) (hfd j hj) (hzero j₀ hj₀) (hzero j hj) v hv
  have hc : ∀ j, ∃ c : ℝ, 0 ≤ c ∧ D.ζ j p • D.chartDeriv j p = c • D.chartDeriv j₀ p ∧
      D.ζ j p ≤ c * euclideanNorm (gradVec (D.chartDeriv j₀ p)) := by
    intro j
    by_cases hj : D.ζ j p = 0
    · exact ⟨0, le_rfl, by rw [hj, zero_smul, zero_smul], by rw [hj, zero_mul]⟩
    · obtain ⟨c, hc, hceq⟩ := hprop j hj
      have hpos : 0 < D.ζ j p := lt_of_le_of_ne (D.nonneg j p) (Ne.symm hj)
      have h1 := hone j hj
      rw [hceq, gradVec_smul, euclideanNorm_smul, abs_of_pos hc] at h1
      refine ⟨D.ζ j p * c, by positivity, by rw [hceq, smul_smul], ?_⟩
      rw [mul_assoc]
      nlinarith
  choose c hc0 hceq hcle using hc
  have hderiv : fderiv ℝ D.rho p = (∑ j, c j) • D.chartDeriv j₀ p := by
    rw [hrho.fderiv, Finset.sum_smul]
    exact Finset.sum_congr rfl fun j _ => hceq j
  have hgrad : gradient D.rho p = gradVec (fderiv ℝ D.rho p) := rfl
  rw [hgrad, hderiv, gradVec_smul, euclideanNorm_smul,
    abs_of_nonneg (Finset.sum_nonneg fun j _ => hc0 j), Finset.sum_mul]
  calc (1 : ℝ) = ∑ j, D.ζ j p := hsum.symm
    _ ≤ _ := Finset.sum_le_sum fun j _ => hcle j

/-! ## (d) The collar -/

/-- **The collar** (fact (d)). For a compact `B` with `B ∩ Ū ⊆ O` there are an open `V ⊇ B ∩ ∂U`
with compact closure in `O` on which `|∇ρ| > 1/2`, and `δ₁ > 0` with `ρ ≤ -δ₁` on `(B ∩ U) \ V`:
`(B ∩ Ū) \ V` is a compact subset of `U ∩ O`, where `ρ < 0`. -/
theorem exists_collar (hUo : IsOpen U) (hγ : γ ≤ 1) {B : Set (Vec d)} (hB : IsCompact B)
    (hBO : B ∩ closure U ⊆ D.O) :
    ∃ V : Set (Vec d), IsOpen V ∧ B ∩ frontier U ⊆ V ∧ IsCompact (closure V) ∧
      closure V ⊆ D.O ∧ (∀ y ∈ closure V, 1 / 2 < euclideanNorm (gradient D.rho y)) ∧
      ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ y ∈ B ∩ U, y ∉ V → D.rho y ≤ -δ₁ := by
  have hfd : Continuous (fderiv ℝ D.rho) := (D.contDiff_rho hγ).continuous_fderiv one_ne_zero
  have hgc : Continuous fun y => gradient D.rho y :=
    continuous_pi fun k => (show Continuous fun y => fderiv ℝ D.rho y (unitVector k) from
      hfd.clm_apply continuous_const)
  have hc : Continuous fun y => euclideanNorm (gradient D.rho y) :=
    C1GammaBall.continuous_euclideanNorm.comp hgc
  have hGo : IsOpen (D.O ∩ {y | 1 / 2 < euclideanNorm (gradient D.rho y)}) :=
    D.isOpen_O.inter (isOpen_lt continuous_const hc)
  have hKG : B ∩ frontier U ⊆ D.O ∩ {y | 1 / 2 < euclideanNorm (gradient D.rho y)} :=
    fun p hp => by
      have hpO := hBO ⟨hp.1, frontier_subset_closure hp.2⟩
      have := one_le_euclideanNorm_gradient hUo hp.2 hpO
      refine ⟨hpO, ?_⟩
      show 1 / 2 < euclideanNorm (gradient D.rho p)
      linarith
  obtain ⟨V, hVo, hKV, hVG, hVc⟩ :=
    exists_open_between_and_isCompact_closure (hB.inter_right isClosed_frontier) hGo hKG
  refine ⟨V, hVo, hKV, hVc, fun y hy => (hVG hy).1, fun y hy => (hVG hy).2, ?_⟩
  have hS : IsCompact ((B ∩ closure U) \ V) := (hB.inter_right isClosed_closure).diff hVo
  have hSU : (B ∩ closure U) \ V ⊆ U := fun y hy => by
    by_contra hyU
    exact hy.2 (hKV ⟨hy.1.1, by rw [hUo.frontier_eq]; exact ⟨hy.1.2, hyU⟩⟩)
  have hneg : ∀ y ∈ (B ∩ closure U) \ V, D.rho y < 0 := fun y hy => rho_neg (hSU hy) (hBO hy.1)
  rcases ((B ∩ closure U) \ V).eq_empty_or_nonempty with hSe | hSne
  · refine ⟨1, one_pos, fun y hy hyV => ?_⟩
    have : y ∈ (B ∩ closure U) \ V := ⟨⟨hy.1, subset_closure hy.2⟩, hyV⟩
    rw [hSe] at this
    simp at this
  · obtain ⟨y₀, hy₀, hmax⟩ :=
      hS.exists_isMaxOn hSne (D.contDiff_rho hγ).continuous.continuousOn
    refine ⟨-D.rho y₀, neg_pos.2 (hneg y₀ hy₀), fun y hy hyV => ?_⟩
    rw [neg_neg]
    exact isMaxOn_iff.1 hmax y ⟨⟨hy.1, subset_closure hy.2⟩, hyV⟩

end DefiningData

end DefiningFunction

end QSH
