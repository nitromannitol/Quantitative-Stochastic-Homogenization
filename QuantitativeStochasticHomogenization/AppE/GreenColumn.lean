import QuantitativeStochasticHomogenization.AppE.GreenSemigroup

/-!
# Columns of a parabolic Green function

Proof of Proposition E.1 from Lemma E.8 (AKM.txt 30754-30810), first piece. The printed proof
defines `P(t, x, y) := u(t, x)`, `u` the solution of Lemma E.8 with pole `y`, and obtains the
symmetry (E.3) by duality (AKM.txt 30763-30789). Here a *column* with pole `y` is a function
`v(x, t)` with the properties that Lemma E.8 gives for its `u` (`IsGreenColumn`): continuous and
nonnegative at positive times, a weak solution in `(0, ∞) × ℝ^d`, initial value `δ_y`, mass `1`,
bounded for `t ≥ τ₀ > 0`.

* `IsGreenColumn.columnParH1`, `IsGreenColumn.isCauchySolution`: on `ℝ^d × [ε, T]` a column is an
  energy solution of the Cauchy problem (Step B of AppE/GreenUniquenessSteps.lean, for a column:
  the energy bound by Lemma E.4, the slices, the weak formulation on balls). Filled gap: the print
  uses "since u, v ∈ H¹_par((t₁, t₂) × ℝ^d)" (AKM 30770-30772) without argument;
  `lemmaE8_statement` reads (E.28) locally, so the membership on `ℝ^d × [ε, T]` is rebuilt by
  Lemma E.4 (`exists_column_energy_bound`).
* `IsGreenColumn.symm`: the duality of AKM.txt 30763-30789, `v_y(x, t) = v_x(y, t)` (E.3), from
  the duality of the two Cauchy solutions on `[ε, t]` and the initial traces as `ε ↓ 0`.
* `IsGreenColumn.semigroup`: `v_x(z, s + t) = ∫ v_x(y, t) v_z(y, s) dy`.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **A column of a parabolic Green function with pole `y`**: `v(x, t)` is continuous and
nonnegative at positive times, solves the equation in `(0, ∞) × ℝ^d` with spatial gradient `Dv`,
has initial value `δ_y` and mass `1`, and is bounded on `t ≥ τ₀` for each `τ₀ > 0` ((E.27),
(E.29), (E.30) of Lemma E.8 for its solution `u`). -/
structure IsGreenColumn {Λ : ℝ} (a : CoefficientField d Λ) (v : Vec d × ℝ → ℝ)
    (Dv : Vec d × ℝ → Vec d) (y : Vec d) : Prop where
  /-- `v` is continuous at positive times. -/
  continuousOn : ContinuousOn v (univ ×ˢ Ioi 0)
  /-- `v` is nonnegative at positive times. -/
  nonneg : ∀ z : Vec d × ℝ, 0 < z.2 → 0 ≤ v z
  /-- `v` solves the equation in `(0, ∞) × ℝ^d`. -/
  solves : IsHalfSpaceParabolicSolution a v Dv
  /-- `v(0, ·) = δ_y`. -/
  initial : HasInitialDirac v y
  /-- The mass of `v(t, ·)` is `1`. -/
  mass : ∀ t : ℝ, 0 < t → ∫⁻ x, ENNReal.ofReal (v (x, t)) = 1
  /-- `v` is bounded on `t ≥ τ₀` for each `τ₀ > 0`. -/
  bounded : ∀ τ₀ : ℝ, 0 < τ₀ → ∃ M : ℝ, ∀ t : ℝ, τ₀ ≤ t → ∀ x : Vec d, v (x, t) ≤ M

namespace IsGreenColumn

variable {Λ : ℝ} {a : CoefficientField d Λ} {v : Vec d × ℝ → ℝ} {Dv : Vec d × ℝ → Vec d}
  {y : Vec d}

/-- `x ↦ v(x, τ)` is continuous for `τ > 0`. -/
theorem continuous_slice (hv : IsGreenColumn a v Dv y) {τ : ℝ} (hτ : 0 < τ) :
    Continuous (fun x => v (x, τ)) :=
  hv.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
    (fun _ => ⟨mem_univ _, hτ⟩)

/-- `x ↦ v(x, τ)` is integrable for `τ > 0`. -/
theorem integrable_slice (hv : IsGreenColumn a v Dv y) {τ : ℝ} (hτ : 0 < τ) :
    Integrable (fun x => v (x, τ)) := by
  refine ⟨(hv.continuous_slice hτ).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => hv.nonneg (x, τ) hτ),
    hv.mass τ hτ]
  exact ENNReal.one_lt_top

/-- `∫ v(x, τ) dx = 1` for `τ > 0`. -/
theorem integral_slice (hv : IsGreenColumn a v Dv y) {τ : ℝ} (hτ : 0 < τ) :
    ∫ x, v (x, τ) = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => hv.nonneg (x, τ) hτ)
    (hv.continuous_slice hτ).aestronglyMeasurable, hv.mass τ hτ, ENNReal.toReal_one]

/-- `v(ε, ·) ∈ L²(ℝ^d)` for `ε > 0`. -/
theorem memLp_slice (hv : IsGreenColumn a v Dv y) {ε : ℝ} (hε : 0 < ε) :
    MemLp (fun x => v (x, ε)) 2 volume := by
  obtain ⟨M, hM⟩ := hv.bounded ε hε
  rw [memLp_two_iff_integrable_sq (hv.integrable_slice hε).aestronglyMeasurable]
  refine ((hv.integrable_slice hε).const_mul M).mono'
    ((hv.integrable_slice hε).aestronglyMeasurable.pow 2) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right (hM ε le_rfl x) (hv.nonneg (x, ε) hε)

/-- The mass of `v` on `ℝ^d × J` is `|J|` for a measurable `J ⊆ (0, ∞)`. -/
theorem lintegral_prod (hv : IsGreenColumn a v Dv y) {J : Set ℝ} (hJ : MeasurableSet J)
    (hJ0 : J ⊆ Ioi 0) :
    ∫⁻ z in (univ : Set (Vec d)) ×ˢ J, ENNReal.ofReal (v z) = volume J := by
  have hm : AEMeasurable (fun z : Vec d × ℝ => ENNReal.ofReal (v z))
      (volume.restrict ((univ : Set (Vec d)) ×ˢ J)) :=
    ((hv.continuousOn.mono (prod_mono subset_rfl hJ0)).aemeasurable
      (MeasurableSet.univ.prod hJ)).ennreal_ofReal
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at hm ⊢
  rw [lintegral_prod_symm _ hm, setLIntegral_congr_fun hJ (fun τ hτ => hv.mass τ (hJ0 hτ))]
  simp

/-- `v` is integrable on `ℝ^d × J` for a measurable `J ⊆ (0, ∞)` of finite measure. -/
theorem integrableOn_prod (hv : IsGreenColumn a v Dv y) {J : Set ℝ} (hJ : MeasurableSet J)
    (hJ0 : J ⊆ Ioi 0) (hJf : volume J ≠ ⊤) :
    IntegrableOn v ((univ : Set (Vec d)) ×ˢ J) := by
  refine ⟨(hv.continuousOn.mono (prod_mono subset_rfl hJ0)).aestronglyMeasurable
    (MeasurableSet.univ.prod hJ), ?_⟩
  rw [hasFiniteIntegral_iff_ofReal ((ae_restrict_iff' (MeasurableSet.univ.prod hJ)).2
    (Eventually.of_forall fun z hz => hv.nonneg z (hJ0 hz.2))), hv.lintegral_prod hJ hJ0]
  exact hJf.lt_top

end IsGreenColumn

section Energy

variable {Λ : ℝ}

/-- The integrand of the weak formulation vanishes off the support of the test function. -/
private theorem parFluxIntegrand_eq_zero_of_notMem_tsupport' {U : Set (Vec d)} {I : Set ℝ}
    (u : PDE.ParH1Function U I) (G : Vec d × ℝ → Vec d) {φ : Vec d × ℝ → ℝ}
    {z : Vec d × ℝ} (hz : z ∉ tsupport φ) :
    -(u.toFun z * PDE.parTimeDeriv φ z) + dot (G z) (PDE.parSpaceGrad φ z) = 0 := by
  have h0 : fderiv ℝ φ z = 0 := fderiv_of_notMem_tsupport (𝕜 := ℝ) hz
  simp [PDE.parTimeDeriv, PDE.parSpaceGrad, h0, dot]

/-- A weak solution on `U × [t₀, t₁]` is a weak solution on `U × (t₀, t₁)`. -/
private theorem isParabolicSolution_Ioo' (a : CoefficientField d Λ) {U : Set (Vec d)}
    {t₀ t₁ : ℝ} {u : PDE.ParH1Function U (Icc t₀ t₁)}
    (hu : IsParabolicSolution a U (Icc t₀ t₁) u (fun _ => 0)) :
    IsParabolicSolution a U (Ioo t₀ t₁)
      (PDE.Parabolic.NashLower.restrictParH1 subset_rfl Ioo_subset_Icc_self u)
      (fun _ => 0) := by
  intro φ
  have hKS : tsupport φ.toFun ⊆ U ×ˢ Ioo t₀ t₁ := fun z hz => by
    have h := φ.tsupport_subset hz
    rwa [interior_Ioo] at h
  have hφ : tsupport φ.toFun ⊆ U ×ˢ interior (Icc t₀ t₁) := by
    rw [interior_Icc]; exact hKS
  obtain ⟨hI, h0⟩ := hu ⟨φ.toFun, φ.contDiff, φ.hasCompactSupport, hφ⟩
  have hsub : U ×ˢ Ioo t₀ t₁ ⊆ U ×ˢ Icc t₀ t₁ := prod_mono subset_rfl Ioo_subset_Icc_self
  simp only [PDE.Parabolic.NashLower.restrictParH1_toFun,
    PDE.Parabolic.NashLower.restrictParH1_grad]
  refine ⟨hI.mono_set hsub, ?_⟩
  have key := PDE.Parabolic.NashLower.setIntegral_eq_of_zero_off' (μ := volume) hsub
    (isClosed_tsupport _).measurableSet hKS
    (F := fun z => -(u.toFun z * PDE.parTimeDeriv φ.toFun z) +
      dot ((a z.1).mulVec (u.grad z) + (fun _ => (0 : Vec d)) z) (PDE.parSpaceGrad φ.toFun z))
    (fun z hz => parFluxIntegrand_eq_zero_of_notMem_tsupport' u
      (fun z => (a z.1).mulVec (u.grad z) + (fun _ => (0 : Vec d)) z) hz)
  exact key.trans h0

/-- A point of a full-measure subset of `(a, b)` lies in every nonempty subinterval. -/
private theorem exists_mem_of_null_compl' {T₀ : Set ℝ} {a b c e : ℝ}
    (hnull : volume (Ioo a b \ T₀) = 0) (hac : a ≤ c) (hce : c < e) (heb : e ≤ b) :
    ∃ s ∈ T₀, c < s ∧ s < e := by
  by_contra h
  push Not at h
  have hsub : Ioo c e ⊆ Ioo a b \ T₀ := fun s hs =>
    ⟨⟨hac.trans_lt hs.1, hs.2.trans_le heb⟩, fun hsT => (h s hsT hs.1).not_gt hs.2⟩
  have h0 := measure_mono_null hsub hnull
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h0
  linarith

variable {a : CoefficientField d Λ} {v : Vec d × ℝ → ℝ} {Dv : Vec d × ℝ → Vec d} {y : Vec d}

/-- **The energy bound of a column.** For `0 < ε < T` there is `K` with
`∫_ε^T ∫_{B_R} |∇v|² ≤ K` for every `R ≥ 1`: Lemma E.4 on `B_{3R} × (ε/2, T + 1)` with the
time-independent cutoff of `B_R` in `B_{2R}` (gradient `≤ 32/R`), the bound `v ≤ M` for
`t ≥ ε/2` (so `v² ≤ M v`) and the mass. -/
private theorem exists_column_energy_bound (hv : IsGreenColumn a v Dv y) {ε T : ℝ} (hε : 0 < ε)
    (hεT : ε < T) :
    ∃ K : ℝ, ∀ R : ℝ, 1 ≤ R →
      ∫⁻ z in ball (0 : Vec d) R ×ˢ Icc ε T, ENNReal.ofReal (euclideanSq (Dv z)) ≤
        ENNReal.ofReal K := by
  obtain ⟨M, hM⟩ := hv.bounded (ε / 2) (half_pos hε)
  have hM0 : 0 ≤ M := (hv.nonneg (0, ε) hε).trans (hM ε (by linarith) 0)
  set C : ℝ := 4 * |Λ| / 3 * 1024 with hC
  have hC0 : 0 ≤ C := by positivity
  refine ⟨4 * (M + C * M * (T + 1)), fun R hR => ?_⟩
  have hR0 : 0 < R := by linarith
  have h3R : 0 < 3 * R := by linarith
  obtain ⟨u0, hag, hsol⟩ := hv.solves (3 * R) h3R (ε / 2) (T + 1) (half_pos hε) (by linarith)
  set u := PDE.Parabolic.NashLower.restrictParH1 subset_rfl Ioo_subset_Icc_self u0 with hu_def
  have hu := isParabolicSolution_Ioo' a hsol
  set ζc := PDE.Parabolic.Cauchy.Energy.cauchySpatialCutoff (d := d) R hR0 with hζc
  set ψ : Vec d × ℝ → ℝ :=
    (PDE.Parabolic.Cauchy.Energy.cauchyParabolicCutoff (d := d) (ε / 2) (T + 1) R hR0).toFun
    with hψ
  have hψeq : ∀ z, ψ z = 1 * ζc.toFun z.1 := fun z => rfl
  have hψsmooth : ContDiff ℝ (⊤ : ℕ∞) ψ := by
    change ContDiff ℝ (⊤ : ℕ∞) (fun z : Vec d × ℝ => (1 : ℝ) * ζc.toFun z.1)
    exact contDiff_const.mul (ζc.smooth.comp contDiff_fst)
  have hball : ball (0 : Vec d) (3 * R) = PDE.euclideanBall 0 (3 * R) :=
    ball_eq_euclideanBall 0 h3R
  have hbo : IsOpen (ball (0 : Vec d) (3 * R)) := by
    rw [hball]; exact PDE.isOpen_euclideanBall _ _
  have hbm : MeasurableSet (ball (0 : Vec d) (3 * R)) := hbo.measurableSet
  have hfin : volume (ball (0 : Vec d) (3 * R)) ≠ ⊤ := by
    rw [hball]; exact PDE.volume_euclideanBall_ne_top 0 h3R.le
  have : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) (3 * R))) :=
    isFiniteMeasure_restrict.2 hfin
  -- the slices of `u` are in `H¹(B_{3R})` for a.e. `t`, so `uψ ∈ H¹₀(B_{3R})`
  have hsl0 := PDE.Parabolic.Energy.ae_slice_memLp hbm u.memL2
  have hsl1 := ae_all_iff.2 fun i => PDE.Parabolic.Energy.ae_slice_memLp hbm (u.gradMemL2 i)
  have hspace : ∀ x t, PDE.parSpaceGrad ψ (x, t) = gradient (fun x' => ψ (x', t)) x := by
    intro x t
    have h1 : PDE.parSpaceGrad ψ (x, t) = (fun _ : ℝ => (1 : ℝ)) t • PDE.spaceGradC1 ζc.toFun x :=
      PDE.Parabolic.WeakSlice.parSpaceGrad_prod (θ := fun _ : ℝ => (1 : ℝ))
        contDiff_const (ζc.smooth.of_le (by norm_num)) (x, t)
    rw [h1, one_smul]
    ext i
    simp only [PDE.spaceGradC1, gradient, coordinateDerivative, hψeq, one_mul, unitVector,
      PDE.basisVec]
  have hH : ∀ᵐ t ∂(volume.restrict (Ioo (ε / 2) (T + 1))),
      H01 (ball (0 : Vec d) (3 * R)) (fun x => u.toFun (x, t) * ψ (x, t))
        (fun x => ψ (x, t) • u.grad (x, t) + u.toFun (x, t) • PDE.parSpaceGrad ψ (x, t)) := by
    filter_upwards [hsl0, hsl1, u.sliceWeakGradient] with t h0 h1 h2
    have hm0 : MemLp (fun x => u.toFun (x, t)) 2 (volume.restrict (ball (0 : Vec d) (3 * R))) :=
      (memLp_indicator_iff_restrict hbm).1 h0
    have hm1 : ∀ i, MemLp (fun x => u.grad (x, t) i) 2
        (volume.restrict (ball (0 : Vec d) (3 * R))) :=
      fun i => (memLp_indicator_iff_restrict hbm).1 (h1 i)
    have hwg : HasWeakGradient (ball (0 : Vec d) (3 * R)) (fun x => u.toFun (x, t))
        (fun x => u.grad (x, t)) :=
      hasWeakGradient_of_pdeHasWeakGradientOn h2
        (IntegrableOn.locallyIntegrableOn (hm0.integrable one_le_two))
        (fun i => IntegrableOn.locallyIntegrableOn ((hm1 i).integrable one_le_two))
    have hηs : ContDiff ℝ (⊤ : ℕ∞) (fun x => ψ (x, t)) := by
      change ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec d => (1 : ℝ) * ζc.toFun x)
      exact contDiff_const.mul ζc.smooth
    have hηc : HasCompactSupport (fun x => ψ (x, t)) := by
      change HasCompactSupport (fun x : Vec d => (1 : ℝ) * ζc.toFun x)
      exact ζc.hasCompactSupport.mul_left
    have hηU : tsupport (fun x => ψ (x, t)) ⊆ ball (0 : Vec d) (3 * R) := by
      change tsupport (fun x : Vec d => (1 : ℝ) * ζc.toFun x) ⊆ _
      refine (tsupport_mul_subset_right).trans (ζc.tsupport_subset.trans ?_)
      rw [hball]
      exact PDE.euclideanBall_mono (by linarith) (by linarith)
    have key := h01_cutoff_mul_of_isOpen hbo hm0 hm1 hwg hηs hηc hηU
    have e1 : (fun x => u.toFun (x, t) * ψ (x, t)) = fun x => ψ (x, t) * u.toFun (x, t) := by
      funext x; ring
    have e2 : (fun x => ψ (x, t) • u.grad (x, t) + u.toFun (x, t) • PDE.parSpaceGrad ψ (x, t)) =
        fun x => ψ (x, t) • u.grad (x, t) + u.toFun (x, t) • gradient (fun x' => ψ (x', t)) x := by
      funext x; rw [hspace]
    rw [e1, e2]
    exact key
  obtain ⟨T₀, hT₀sub, hT₀null, hE⟩ := lemma_E_4_closedBall d Λ a (3 * R) (ε / 2) (T + 1) u ψ univ hu
    isOpen_univ (subset_univ _) hψsmooth.contDiffOn hH (1 / 4) (by norm_num) (by norm_num)
  obtain ⟨s, hsT, hs1, hs2⟩ := exists_mem_of_null_compl' hT₀null (le_refl (ε / 2))
    (by linarith : ε / 2 < ε) (by linarith : ε ≤ T + 1)
  obtain ⟨t, htT, ht1, ht2⟩ := exists_mem_of_null_compl' hT₀null (by linarith : ε / 2 ≤ T)
    (by linarith : T < T + 1) le_rfl
  have hst : s ≤ t := by linarith
  have hE' := hE s hsT t htT hst
  -- the values of `u` and of its gradient
  have huP : ∀ x ∈ ball (0 : Vec d) (3 * R), ∀ τ ∈ Icc (ε / 2) (T + 1),
      u.toFun (x, τ) = v (x, τ) ∧ u.grad (x, τ) = Dv (x, τ) :=
    fun x hx τ hτ => hag (x, τ) ⟨hx, hτ⟩
  have hPle : ∀ τ, ε / 2 ≤ τ → ∀ x, v (x, τ) ^ 2 ≤ M * v (x, τ) := fun τ hτ x => by
    rw [sq]; exact mul_le_mul_of_nonneg_right (hM τ hτ x) (hv.nonneg (x, τ) (by linarith))
  have hψ01 : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ 1 := fun z =>
    PDE.Parabolic.Cauchy.Energy.cauchyParabolicCutoff_nonneg_le_one (ε / 2) (T + 1) R hR0 z
  -- `½ ∫ (uψ)²(t) ≥ 0`
  have hAt : 0 ≤ ∫ x in ball (0 : Vec d) (3 * R), (u.toFun (x, t) * ψ (x, t)) ^ 2 :=
    setIntegral_nonneg hbm fun x _ => sq_nonneg _
  -- `∫ (uψ)²(s) ≤ M`
  have hAs : ∫ x in ball (0 : Vec d) (3 * R), (u.toFun (x, s) * ψ (x, s)) ^ 2 ≤ M := by
    calc _ ≤ ∫ x in ball (0 : Vec d) (3 * R), M * v (x, s) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _)
            ((hv.integrable_slice (by linarith)).integrableOn.const_mul M) ?_
          refine (ae_restrict_iff' hbm).2 (Eventually.of_forall fun x hx => ?_)
          show (u.toFun (x, s) * ψ (x, s)) ^ 2 ≤ M * v (x, s)
          rw [(huP x hx s ⟨by linarith, by linarith⟩).1, mul_pow]
          calc v (x, s) ^ 2 * ψ (x, s) ^ 2 ≤ v (x, s) ^ 2 * 1 := by
                gcongr
                exact pow_le_one₀ (hψ01 _).1 (hψ01 _).2
            _ ≤ M * v (x, s) := by rw [mul_one]; exact hPle s (by linarith) x
      _ ≤ ∫ x, M * v (x, s) := setIntegral_le_integral
          ((hv.integrable_slice (by linarith)).const_mul M)
          (Eventually.of_forall fun x => mul_nonneg hM0 (hv.nonneg (x, s) (by linarith)))
      _ = M := by rw [integral_const_mul, hv.integral_slice (by linarith), mul_one]
  -- the right side
  have hJ0 : Ioc s t ⊆ Ioi 0 := fun τ hτ => show (0 : ℝ) < τ by linarith [hτ.1]
  have hstripI : IntegrableOn v ((univ : Set (Vec d)) ×ˢ Ioc s t) :=
    hv.integrableOn_prod measurableSet_Ioc hJ0
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have hstrip : ∫ z in (univ : Set (Vec d)) ×ˢ Ioc s t, v z = t - s := by
    have hnn : 0 ≤ᵐ[volume.restrict ((univ : Set (Vec d)) ×ˢ Ioc s t)] v :=
      (ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_Ioc)).2
        (Eventually.of_forall fun z hz => hv.nonneg z (hJ0 hz.2))
    rw [integral_eq_lintegral_of_nonneg_ae hnn hstripI.aestronglyMeasurable,
      hv.lintegral_prod measurableSet_Ioc hJ0, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
  set S := ball (0 : Vec d) (3 * R) ×ˢ Ioc s t with hS
  have hSm : MeasurableSet S := hbm.prod measurableSet_Ioc
  have hB : ∫ z in S, u.toFun z ^ 2 * (Λ / (1 - 1 / 4) * euclideanSq (PDE.parSpaceGrad ψ z) +
      ψ z * PDE.parTimeDeriv ψ z) ≤ C * M * (T + 1) := by
    have hg : IntegrableOn (fun z : Vec d × ℝ => C * M * v z) S :=
      (hstripI.mono_set (prod_mono (subset_univ _) subset_rfl)).const_mul (C * M)
    have hpt : ∀ z ∈ S, u.toFun z ^ 2 * (Λ / (1 - 1 / 4) * euclideanSq (PDE.parSpaceGrad ψ z) +
        ψ z * PDE.parTimeDeriv ψ z) ≤ C * M * v z := by
      rintro ⟨x, τ⟩ ⟨hx, hτ⟩
      have hτI : τ ∈ Icc (ε / 2) (T + 1) := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      have htd : PDE.parTimeDeriv ψ (x, τ) = 0 :=
        PDE.Parabolic.Cauchy.Energy.cauchyParabolicCutoff_timeDeriv_eq_zero _ _ R hR0 x τ
      rw [(huP x hx τ hτI).1, htd, mul_zero, add_zero]
      have hg32 : PDE.vecEuclideanNorm (PDE.parSpaceGrad ψ (x, τ)) ≤ 32 / R :=
        PDE.Parabolic.Cauchy.Energy.cauchyParabolicCutoff_spatialGrad_bound
          (ε / 2) (T + 1) R hR0 x τ
      have hsq : euclideanSq (PDE.parSpaceGrad ψ (x, τ)) ≤ 1024 := by
        rw [euclideanSq_eq_vecNormSq]
        have h0 := PDE.vecEuclideanNorm_nonneg (PDE.parSpaceGrad ψ (x, τ))
        have h1 : PDE.vecNormSq (PDE.parSpaceGrad ψ (x, τ)) =
            PDE.vecEuclideanNorm (PDE.parSpaceGrad ψ (x, τ)) ^ 2 := by
          rw [PDE.vecEuclideanNorm, Real.sq_sqrt (PDE.vecNormSq_nonneg _)]
        have h32 : 32 / R ≤ 32 := div_le_self (by norm_num) hR
        rw [h1]
        nlinarith
      have hsq0 : 0 ≤ euclideanSq (PDE.parSpaceGrad ψ (x, τ)) := by
        rw [euclideanSq_eq_vecNormSq]; exact PDE.vecNormSq_nonneg _
      have hΛ : Λ / (1 - 1 / 4) * euclideanSq (PDE.parSpaceGrad ψ (x, τ)) ≤ C := by
        calc Λ / (1 - 1 / 4) * euclideanSq (PDE.parSpaceGrad ψ (x, τ))
            ≤ |Λ| / (1 - 1 / 4) * euclideanSq (PDE.parSpaceGrad ψ (x, τ)) := by
              gcongr; exact le_abs_self Λ
          _ ≤ |Λ| / (1 - 1 / 4) * 1024 := by gcongr
          _ = C := by rw [hC]; ring
      have hP2 := hPle τ (by linarith [hτ.1]) x
      calc v (x, τ) ^ 2 * (Λ / (1 - 1 / 4) * euclideanSq (PDE.parSpaceGrad ψ (x, τ)))
          ≤ v (x, τ) ^ 2 * C := mul_le_mul_of_nonneg_left hΛ (sq_nonneg _)
        _ ≤ M * v (x, τ) * C := mul_le_mul_of_nonneg_right hP2 hC0
        _ = C * M * v (x, τ) := by ring
    calc _ ≤ ∫ z in S, C * M * v z := by
          by_cases hf : IntegrableOn (fun z => u.toFun z ^ 2 * (Λ / (1 - 1 / 4) *
              euclideanSq (PDE.parSpaceGrad ψ z) + ψ z * PDE.parTimeDeriv ψ z)) S
          · exact setIntegral_mono_on hf hg hSm hpt
          · rw [integral_undef hf]
            exact setIntegral_nonneg hSm fun z hz =>
              mul_nonneg (mul_nonneg hC0 hM0) (hv.nonneg z (hJ0 hz.2))
      _ ≤ ∫ z in (univ : Set (Vec d)) ×ˢ Ioc s t, C * M * v z :=
          setIntegral_mono_set (hstripI.const_mul (C * M))
            ((ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_Ioc)).2
              (Eventually.of_forall fun z hz =>
                mul_nonneg (mul_nonneg hC0 hM0) (hv.nonneg z (hJ0 hz.2))))
            (Eventually.of_forall (prod_mono (subset_univ _) subset_rfl))
      _ = C * M * (t - s) := by rw [integral_const_mul, hstrip]
      _ ≤ C * M * (T + 1) := by
          gcongr
          linarith
  -- the energy term
  have hGint : IntegrableOn (fun z => euclideanSq (u.grad z) * ψ z ^ 2) S := by
    have hsq : ∀ i, IntegrableOn (fun z => u.grad z i ^ 2) S := fun i =>
      IntegrableOn.mono_set ((memLp_two_iff_integrable_sq (u.gradMemL2 i).aestronglyMeasurable).1
        (u.gradMemL2 i)) (prod_mono subset_rfl fun τ hτ =>
          ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
    have hsum : IntegrableOn (fun z => euclideanSq (u.grad z)) S := by
      have := integrable_finsetSum (s := Finset.univ) (fun i _ => hsq i)
      refine this.congr (Eventually.of_forall fun z => ?_)
      simp [euclideanSq, dot, sq]
    refine hsum.mono' (hsum.aestronglyMeasurable.mul
      ((hψsmooth.continuous.pow 2).aestronglyMeasurable)) (Eventually.of_forall fun z => ?_)
    have h0 : 0 ≤ euclideanSq (u.grad z) := by
      rw [euclideanSq_eq_vecNormSq]; exact PDE.vecNormSq_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 (sq_nonneg _))]
    calc euclideanSq (u.grad z) * ψ z ^ 2 ≤ euclideanSq (u.grad z) * 1 := by
          gcongr; exact pow_le_one₀ (hψ01 z).1 (hψ01 z).2
      _ = euclideanSq (u.grad z) := mul_one _
  have hG : ∫ z in S, euclideanSq (u.grad z) * ψ z ^ 2 ≤ 4 * (M + C * M * (T + 1)) := by
    linarith
  calc ∫⁻ z in ball (0 : Vec d) R ×ˢ Icc ε T, ENNReal.ofReal (euclideanSq (Dv z))
      ≤ ∫⁻ z in ball (0 : Vec d) R ×ˢ Icc ε T,
          ENNReal.ofReal (euclideanSq (u.grad z) * ψ z ^ 2) := by
        refine setLIntegral_mono' ((measurableSet_ball' 0 R).prod measurableSet_Icc) ?_
        rintro ⟨x, τ⟩ ⟨hx, hτ⟩
        have hxe : x ∈ PDE.euclideanBall 0 R := by rwa [← ball_eq_euclideanBall 0 hR0]
        have hx3 : x ∈ ball (0 : Vec d) (3 * R) := by
          rw [hball]; exact PDE.euclideanBall_mono hR0.le (by linarith) hxe
        have h1 : ψ (x, τ) = 1 :=
          PDE.Parabolic.Cauchy.Energy.cauchyParabolicCutoff_eq_one _ _ R hR0 hxe
        rw [(huP x hx3 τ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩).2, h1, one_pow, mul_one]
    _ ≤ ∫⁻ z in S, ENNReal.ofReal (euclideanSq (u.grad z) * ψ z ^ 2) := by
        refine lintegral_mono_set (prod_mono ?_ ?_)
        · rw [hball, ball_eq_euclideanBall 0 hR0]
          exact PDE.euclideanBall_mono hR0.le (by linarith)
        · intro τ hτ; exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    _ = ENNReal.ofReal (∫ z in S, euclideanSq (u.grad z) * ψ z ^ 2) :=
        (ofReal_integral_eq_lintegral_ofReal hGint (Eventually.of_forall fun z =>
          mul_nonneg (by rw [euclideanSq_eq_vecNormSq]; exact PDE.vecNormSq_nonneg _)
            (sq_nonneg _))).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hG

end Energy

section Global

variable {Λ : ℝ} {a : CoefficientField d Λ} {v : Vec d × ℝ → ℝ} {Dv : Vec d × ℝ → Vec d}
  {y : Vec d}

/-- A bounded set of `ℝ^d` lies in a ball `B_{n+1}`. -/
private theorem exists_nat_subset_ball' {s : Set (Vec d)} (hs : Bornology.IsBounded s) :
    ∃ n : ℕ, s ⊆ ball (0 : Vec d) (n + 1) := by
  obtain ⟨R, hR⟩ := hs.subset_closedBall 0
  obtain ⟨n, hn⟩ := exists_nat_gt (d * max R 0)
  refine ⟨n, fun x hx => ?_⟩
  have hx' : ‖x‖ ≤ max R 0 := (by simpa using hR hx : ‖x‖ ≤ R).trans (le_max_left _ _)
  change euclideanNorm (x - 0) < _
  rw [sub_zero]
  have := euclideanNorm_le_mul_norm x
  have : (d : ℝ) * ‖x‖ ≤ d * max R 0 := mul_le_mul_of_nonneg_left hx' (Nat.cast_nonneg d)
  linarith

/-- The balls `B_{n+1}` exhaust `ℝ^d`. -/
private theorem iUnion_ball_nat_succ_zero' :
    (⋃ n : ℕ, ball (0 : Vec d) ((n : ℝ) + 1)) = univ := by
  refine eq_univ_of_forall fun x => mem_iUnion.mpr ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (euclideanNorm (x - 0))
  exact ⟨n, show euclideanNorm (x - 0) < (n : ℝ) + 1 by linarith⟩

/-- The balls `B_r` increase with `r`. -/
private theorem ball_zero_mono' {r R : ℝ} (h : r ≤ R) :
    ball (0 : Vec d) r ⊆ ball (0 : Vec d) R :=
  fun _ hp => lt_of_lt_of_le hp h

/-- `v ∈ L²(ℝ^d × [ε, T])`: `v² ≤ M v` and the mass. -/
private theorem memLp_column (hv : IsGreenColumn a v Dv y) {ε T : ℝ} (hε : 0 < ε) :
    MemLp v 2 (volume.restrict ((univ : Set (Vec d)) ×ˢ Icc ε T)) := by
  obtain ⟨M, hM⟩ := hv.bounded ε hε
  have hS : MeasurableSet ((univ : Set (Vec d)) ×ˢ Icc ε T) :=
    MeasurableSet.univ.prod measurableSet_Icc
  have hJ0 : Icc ε T ⊆ Ioi 0 := fun τ hτ => show (0 : ℝ) < τ from hε.trans_le hτ.1
  have hint : Integrable v (volume.restrict ((univ : Set (Vec d)) ×ˢ Icc ε T)) :=
    hv.integrableOn_prod measurableSet_Icc hJ0
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  rw [memLp_two_iff_integrable_sq hint.aestronglyMeasurable]
  refine (hint.const_mul M).mono' (hint.aestronglyMeasurable.pow 2)
    ((ae_restrict_iff' hS).2 (Eventually.of_forall fun z hz => ?_))
  have h0 := hv.nonneg z (hJ0 hz.2)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right (hM _ hz.2.1 _) h0

/-- `∇v ∈ L²(ℝ^d × [ε, T])`: measurability from the pieces on the balls `B_{n+1}`, the bound
from the energy bound by monotone convergence. -/
private theorem memLp_grad_column (hv : IsGreenColumn a v Dv y) {ε T : ℝ} (hε : 0 < ε)
    (hεT : ε < T) (i : Fin d) :
    MemLp (fun z => Dv z i) 2 (volume.restrict ((univ : Set (Vec d)) ×ˢ Icc ε T)) := by
  have hU : (univ : Set (Vec d)) ×ˢ Icc ε T = ⋃ n : ℕ, ball (0 : Vec d) (n + 1) ×ˢ Icc ε T := by
    rw [← iUnion_prod_const, iUnion_ball_nat_succ_zero']
  have hmeas : AEStronglyMeasurable (fun z => Dv z i)
      (volume.restrict ((univ : Set (Vec d)) ×ˢ Icc ε T)) := by
    rw [hU, aestronglyMeasurable_iUnion_iff]
    intro n
    obtain ⟨u, hag, -⟩ := hv.solves (n + 1) (by positivity) ε T hε hεT
    refine (u.gradMemL2 i).aestronglyMeasurable.congr ?_
    exact (ae_restrict_iff' ((measurableSet_ball' 0 _).prod measurableSet_Icc)).2
      (Eventually.of_forall fun z hz => by simp only [(hag z hz).2])
  obtain ⟨K, hK⟩ := exists_column_energy_bound hv hε hεT
  rw [memLp_two_iff_integrable_sq hmeas]
  refine ⟨hmeas.pow 2, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun z => sq_nonneg _)]
  have hdir : Directed (· ⊆ ·) (fun n : ℕ => ball (0 : Vec d) (n + 1) ×ˢ Icc ε T) :=
    Monotone.directed_le fun m n hmn => prod_mono (ball_zero_mono' (by
      have : (m : ℝ) ≤ n := by exact_mod_cast hmn
      linarith)) subset_rfl
  calc ∫⁻ z in (univ : Set (Vec d)) ×ˢ Icc ε T, ENNReal.ofReal (Dv z i ^ 2)
      ≤ ∫⁻ z in (univ : Set (Vec d)) ×ˢ Icc ε T, ENNReal.ofReal (euclideanSq (Dv z)) :=
        lintegral_mono fun z => ENNReal.ofReal_le_ofReal (sq_apply_le_euclideanSq _ i)
    _ = ⨆ n : ℕ, ∫⁻ z in ball (0 : Vec d) (n + 1) ×ˢ Icc ε T,
          ENNReal.ofReal (euclideanSq (Dv z)) := by
        rw [hU, setLIntegral_iUnion_of_directed _ hdir]
    _ ≤ ENNReal.ofReal K := iSup_le fun n => hK _ (by
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith)
    _ < ⊤ := ENNReal.ofReal_lt_top

/-- An integral over `ℝ^d` of a function vanishing off a set `K ⊆ B` is the integral over `B`. -/
private theorem integral_univ_eq_setIntegral_of_zero_off' {B K : Set (Vec d)}
    (hK : MeasurableSet K) (hKB : K ⊆ B) {F : Vec d → ℝ} (hF : ∀ x, x ∉ K → F x = 0) :
    ∫ x in univ, F x = ∫ x in B, F x :=
  (PDE.Parabolic.NashLower.setIntegral_eq_of_zero_off' (subset_univ B) hK hKB hF).symm

/-- The slices of a column have the weak gradient `Dv` on `ℝ^d` for a.e. `t ∈ [ε, T]`: on each
ball from the pieces, and a test function is supported in a ball. -/
private theorem ae_hasWeakGradientOn_column (hv : IsGreenColumn a v Dv y) {ε T : ℝ}
    (hε : 0 < ε) (hεT : ε < T) :
    ∀ᵐ t ∂(volume.restrict (Icc ε T)),
      PDE.HasWeakGradientOn (univ : Set (Vec d)) (PDE.parSlice v t) (PDE.parSlice Dv t) := by
  choose u hag _ using fun n : ℕ => hv.solves ((n : ℝ) + 1) (by positivity) ε T hε hεT
  have hn : ∀ n : ℕ, ∀ᵐ t ∂(volume.restrict (Icc ε T)),
      PDE.HasWeakGradientOn (ball (0 : Vec d) (n + 1)) (PDE.parSlice (u n).toFun t)
        (PDE.parSlice (u n).grad t) := fun n => (u n).sliceWeakGradient
  filter_upwards [ae_all_iff.2 hn, ae_restrict_mem measurableSet_Icc] with t ht htI
  intro i φ hφ hφc _
  obtain ⟨n, hsub⟩ := exists_nat_subset_ball' hφc.isCompact.isBounded
  have hKm : MeasurableSet (tsupport φ) := (isClosed_tsupport φ).measurableSet
  have hval : ∀ x ∈ ball (0 : Vec d) (n + 1),
      (u n).toFun (x, t) = v (x, t) ∧ (u n).grad (x, t) = Dv (x, t) :=
    fun x hx => hag n (x, t) ⟨hx, htI⟩
  have h1 := ht n i φ hφ hφc hsub
  have hd0 : ∀ x, x ∉ tsupport φ → fderiv ℝ φ x = 0 := fun x hx =>
    fderiv_of_notMem_tsupport (𝕜 := ℝ) hx
  have hφ0 : ∀ x, x ∉ tsupport φ → φ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  rw [integral_univ_eq_setIntegral_of_zero_off' hKm hsub (fun x hx => by
      simp [hd0 x hx]),
    integral_univ_eq_setIntegral_of_zero_off' hKm hsub (fun x hx => by
      simp only [hφ0 x hx, mul_zero])]
  have e1 : ∫ x in ball (0 : Vec d) (n + 1), PDE.parSlice v t x *
      (fderiv ℝ φ x) (PDE.basisVec i) =
      ∫ x in ball (0 : Vec d) (n + 1), PDE.parSlice (u n).toFun t x *
      (fderiv ℝ φ x) (PDE.basisVec i) :=
    setIntegral_congr_fun (measurableSet_ball' 0 _) fun x hx => by
      simp only [PDE.parSlice, (hval x hx).1]
  have e2 : ∫ x in ball (0 : Vec d) (n + 1), PDE.parSlice Dv t x i * φ x =
      ∫ x in ball (0 : Vec d) (n + 1), PDE.parSlice (u n).grad t x i * φ x :=
    setIntegral_congr_fun (measurableSet_ball' 0 _) fun x hx => by
      simp only [PDE.parSlice, (hval x hx).2]
  rw [e1, e2]
  exact h1

namespace IsGreenColumn

/-- **A column on `ℝ^d × [ε, T]` as a function of `H¹_par`.** Filled gap: the print uses
"since u, v ∈ H¹_par((t₁, t₂) × ℝ^d)" (AKM 30770-30772); `lemmaE8_statement` reads (E.28) locally,
so the membership on `ℝ^d × [ε, T]` is rebuilt by Lemma E.4 (`exists_column_energy_bound`). -/
def columnParH1 (hv : IsGreenColumn a v Dv y) {ε T : ℝ} (hε : 0 < ε) (hεT : ε < T) :
    PDE.ParH1Function (univ : Set (Vec d)) (Icc ε T) where
  toFun := v
  grad := Dv
  memL2 := memLp_column hv hε
  gradMemL2 i := memLp_grad_column hv hε hεT i
  sliceWeakGradient := ae_hasWeakGradientOn_column hv hε hεT
  sliceL2loc t ht K hK _ := by
    obtain ⟨M, hM⟩ := hv.bounded ε hε
    have : IsFiniteMeasure (volume.restrict K) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
    exact MemLp.of_bound (hv.continuous_slice (hε.trans_le ht.1)).aestronglyMeasurable M
      (Eventually.of_forall fun x => by
        show ‖v (x, t)‖ ≤ M
        rw [Real.norm_eq_abs, abs_of_nonneg (hv.nonneg (x, t) (hε.trans_le ht.1))]
        exact hM t ht.1 x)
  weakCont ψ hψ := by
    obtain ⟨M, hM⟩ := hv.bounded ε hε
    obtain ⟨hψ2, K, hK, -, hψ0⟩ := hψ
    have hK2 : MemLp ψ 2 (volume.restrict K) := by
      have h := hψ2.restrict K
      rwa [PDE.volumeOn, Measure.restrict_restrict hK.measurableSet, inter_univ] at h
    have : IsFiniteMeasure (volume.restrict K) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
    have hψK : IntegrableOn ψ K := hK2.integrable one_le_two
    have hψint : Integrable ψ :=
      (integrableOn_iff_integrable_of_support_subset fun x hx => by
        by_contra h; exact hx (hψ0 x h)).1 hψK
    simp only [Measure.restrict_univ]
    refine continuousOn_of_dominated (bound := fun x => M * |ψ x|)
      (fun t ht => (hv.continuous_slice (hε.trans_le ht.1)).aestronglyMeasurable.mul
        hψint.aestronglyMeasurable)
      (fun t ht => Eventually.of_forall fun x => ?_) (hψint.abs.const_mul M)
      (Eventually.of_forall fun x => ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hv.nonneg (x, t) (hε.trans_le ht.1))]
      exact mul_le_mul_of_nonneg_right (hM t ht.1 x) (abs_nonneg _)
    · have h1 : ContinuousOn (fun t : ℝ => v (x, t)) (Icc ε T) :=
        hv.continuousOn.comp (f := fun t : ℝ => (x, t))
          (continuous_const.prodMk continuous_id).continuousOn
          (fun t (ht : t ∈ Icc ε T) => ⟨mem_univ _, show (0 : ℝ) < t from hε.trans_le ht.1⟩)
      exact h1.mul continuousOn_const

/-- **A column solves the Cauchy problem on `ℝ^d × [ε, T]` with datum `v(ε, ·)`**: a test
function is supported in some `B_{n+1} × (ε, T)`, where the piece of (E.27) is a weak solution.
Filled gap: the print uses "since u, v ∈ H¹_par((t₁, t₂) × ℝ^d)" (AKM 30770-30772); the
membership is `columnParH1`, rebuilt by Lemma E.4. -/
theorem isCauchySolution (hv : IsGreenColumn a v Dv y) {ε T : ℝ} (hε : 0 < ε) (hεT : ε < T) :
    PDE.IsCauchySolution (fun z : Vec d × ℝ => a z.1) ε T (fun x => v (x, ε))
      (hv.columnParH1 hε hεT) := by
  refine ⟨fun φ => ?_, Eventually.of_forall fun x => rfl⟩
  have hKc : IsCompact (tsupport φ.toFun) := φ.hasCompactSupport.isCompact
  obtain ⟨n, hsub⟩ := exists_nat_subset_ball' (hKc.image continuous_fst).isBounded
  have hsupp : tsupport φ.toFun ⊆ ball (0 : Vec d) (n + 1) ×ˢ interior (Icc ε T) :=
    fun z hz => ⟨hsub ⟨z, hz, rfl⟩, (φ.tsupport_subset hz).2⟩
  obtain ⟨u, hag, hsol⟩ := hv.solves ((n : ℝ) + 1) (by positivity) ε T hε hεT
  have hw := isParabolicWeakSolution_of_isParabolicSolution a hsol
  obtain ⟨hI, h0⟩ := hw ⟨φ.toFun, φ.contDiff, φ.hasCompactSupport, hsupp⟩
  have hBm : MeasurableSet (ball (0 : Vec d) (n + 1) ×ˢ Icc ε T) :=
    (measurableSet_ball' 0 _).prod measurableSet_Icc
  have heq : ∀ z ∈ ball (0 : Vec d) (n + 1) ×ˢ Icc ε T,
      PDE.parWeakIntegrand (fun z : Vec d × ℝ => a z.1) u φ.toFun z =
      PDE.parWeakIntegrand (fun z : Vec d × ℝ => a z.1) (hv.columnParH1 hε hεT)
        φ.toFun z := fun z hz => by
    simp only [PDE.parWeakIntegrand, (hag z hz).1, (hag z hz).2]
    rfl
  have hKB : tsupport φ.toFun ⊆ ball (0 : Vec d) (n + 1) ×ˢ Icc ε T :=
    hsupp.trans (prod_mono subset_rfl interior_subset)
  have hI' : IntegrableOn (PDE.parWeakIntegrand (fun z : Vec d × ℝ => a z.1)
      (hv.columnParH1 hε hεT) φ.toFun) (ball (0 : Vec d) (n + 1) ×ˢ Icc ε T) :=
    hI.congr_fun heq hBm
  refine ⟨hI'.of_forall_sdiff_eq_zero (MeasurableSet.univ.prod measurableSet_Icc)
    fun z hz => PDE.Parabolic.NashLower.parWeakIntegrand_eq_zero_of_notMem_tsupport _
      fun h => hz.2 (hKB h), ?_⟩
  rw [← PDE.Parabolic.NashLower.setIntegral_eq_of_zero_off'
    (prod_mono (subset_univ _) subset_rfl) (isClosed_tsupport _).measurableSet hKB
    (fun z hz =>
      PDE.Parabolic.NashLower.parWeakIntegrand_eq_zero_of_notMem_tsupport _ hz),
    ← setIntegral_congr_fun hBm heq]
  exact h0

end IsGreenColumn

end Global

section Duality

variable {Λ : ℝ} {a : CoefficientField d Λ} {v w : Vec d × ℝ → ℝ} {Dv Dw : Vec d × ℝ → Vec d}

namespace IsGreenColumn

/-- **The symmetry (E.3) of two columns** (AKM.txt 30763-30789): for a column `v` with pole `y`
and a column `w` with pole `x`, `w(y, t) = v(x, t)`. The duality of the Cauchy solutions `v` and
`w` on `[ε, t]` gives `∫ w(z, ε) v(z, t) dz = ∫ v(z, ε) w(z, t) dz`, and as `ε ↓ 0` the initial
traces `δ_x`, `δ_y` give `v(x, t)` and `w(y, t)`. -/
theorem symm {x y : Vec d} (hv : IsGreenColumn a v Dv y) (hw : IsGreenColumn a w Dw x) {t : ℝ}
    (ht : 0 < t) : w (y, t) = v (x, t) := by
  have hadj : ∀ c, PDE.parAdjCoeff (fun z : Vec d × ℝ => a z.1) c = fun z => a z.1 := by
    intro c; funext z; exact a.symmetric z.1
  obtain ⟨M, hM⟩ := hw.bounded t ht
  obtain ⟨M', hM'⟩ := hv.bounded t ht
  have hdual : ∀ ε ∈ Ioo 0 t, ∫ z, w (z, ε) * v (z, t) = ∫ z, v (z, ε) * w (z, t) := by
    rintro ε ⟨hε, hεt⟩
    have ha := isParabolicCoeff_coefficientField a univ (Icc ε t)
    have hu := hv.isCauchySolution hε hεt
    have hw' : PDE.IsCauchySolution (PDE.parAdjCoeff (fun z : Vec d × ℝ => a z.1) (ε + t)) ε t
        (fun z => w (z, ε)) (hw.columnParH1 hε hεt) := by
      rw [hadj]; exact hw.isCauchySolution hε hεt
    exact (PDE.Ch5NashCauchyDualityProof.result d 1 (max Λ 1) _ ε t hεt ha
      (fun z => v (z, ε)) (fun z => w (z, ε)) (hv.memLp_slice hε) (hw.memLp_slice hε) _ hu _
      hw').2.2
  have hL : Tendsto (fun ε => ∫ z, w (z, ε) * v (z, t)) (𝓝[>] 0) (𝓝 (v (x, t))) :=
    tendsto_integral_mul_of_hasInitialDirac hw.initial (fun s hs z => hw.nonneg (z, s) hs)
      (fun s hs => hw.continuous_slice hs) hw.mass (hv.continuous_slice ht)
      (K := M') fun z => by
        rw [abs_of_nonneg (hv.nonneg (z, t) ht)]; exact hM' t le_rfl z
  have hR : Tendsto (fun ε => ∫ z, v (z, ε) * w (z, t)) (𝓝[>] 0) (𝓝 (w (y, t))) :=
    tendsto_integral_mul_of_hasInitialDirac hv.initial (fun s hs z => hv.nonneg (z, s) hs)
      (fun s hs => hv.continuous_slice hs) hv.mass (hw.continuous_slice ht)
      (K := M) fun z => by
        rw [abs_of_nonneg (hw.nonneg (z, t) ht)]; exact hM t le_rfl z
  have hL' : Tendsto (fun ε => ∫ z, v (z, ε) * w (z, t)) (𝓝[>] 0) (𝓝 (v (x, t))) :=
    hL.congr' (eventually_of_mem (Ioo_mem_nhdsGT ht) hdual)
  exact tendsto_nhds_unique hR hL'

/-- **The semigroup property of columns**: for a column `v` with pole `z` and a column `w` (any
pole), `w(z, s + t) = ∫ w(y, t) v(y, s) dy` for `s, t > 0`. Filled gap: the book states the
semigroup property (AKM 30171-30173) without proof; here it is proved from the duality, and it
gives the continuity of `P` (`PropositionE1.continuousOn_green`). The duality on `[ε, s + ε]` of `v`
(datum `v(ε, ·)`) and of the time translate of `w` (datum `w(t, ·)`) gives
`∫ w(y, t) v(y, s + ε) dy = ∫ v(y, ε) w(y, s + t) dy`; as `ε ↓ 0` the left side tends to
`∫ w(y, t) v(y, s) dy` (continuity and the bound of `v`), the right side to `w(z, s + t)` (the
initial trace `δ_z` of `v`). -/
theorem semigroup {z x : Vec d} (hv : IsGreenColumn a v Dv z) (hw : IsGreenColumn a w Dw x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) : w (z, s + t) = ∫ y, w (y, t) * v (y, s) := by
  have hadj : ∀ c, PDE.parAdjCoeff (fun w : Vec d × ℝ => a w.1) c = fun w => a w.1 := by
    intro c; funext w; exact a.symmetric w.1
  have hst : 0 < s + t := add_pos hs ht
  obtain ⟨M, hM⟩ := hv.bounded (s / 2) (half_pos hs)
  obtain ⟨M', hM'⟩ := hw.bounded (s + t) hst
  -- the duality on `[ε, s + ε]`
  have hdual : ∀ ε ∈ Ioo 0 t,
      ∫ y, w (y, t) * v (y, s + ε) = ∫ y, v (y, ε) * w (y, s + t) := by
    rintro ε ⟨hε, hεt⟩
    set h := t - ε with hh
    have hεh : ε + h = t := by rw [hh]; ring
    have hT : s + ε + h = s + t := by rw [hh]; ring
    have hεT : ε < s + ε := by linarith
    have ha := isParabolicCoeff_coefficientField a univ (Icc ε (s + ε))
    have hu := hv.isCauchySolution hε hεT
    have hw0 := hw.isCauchySolution (by rw [hεh]; exact ht) (by linarith : ε + h < s + ε + h)
    have hw' : PDE.IsCauchySolution (PDE.parAdjCoeff (fun w : Vec d × ℝ => a w.1) (ε + (s + ε)))
        ε (s + ε) (fun y => w (y, ε + h)) (parH1Shift h (hw.columnParH1
          (by rw [hεh]; exact ht) (by linarith : ε + h < s + ε + h))) := by
      rw [hadj]
      exact isCauchySolution_parH1Shift (fun _ => rfl) hw0
    have := (PDE.Ch5NashCauchyDualityProof.result d 1 (max Λ 1) _ ε (s + ε) hεT ha
      (fun y => v (y, ε)) (fun y => w (y, ε + h)) (hv.memLp_slice hε)
      (hw.memLp_slice (by rw [hεh]; exact ht)) _ hu _ hw').2.2
    simp only [parH1Shift_toFun, hεh] at this
    refine this.trans ?_
    congr 1
    funext y
    show v (y, ε) * w (y, s + ε + h) = _
    rw [hT]
  -- `ε ↓ 0` on the left: continuity of `v` in time and its bound
  have hL : Tendsto (fun ε => ∫ y, w (y, t) * v (y, s + ε)) (𝓝[>] 0)
      (𝓝 (∫ y, w (y, t) * v (y, s))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun y => w (y, t) * M) ?_ ?_
      ((hw.integrable_slice ht).mul_const M) (Eventually.of_forall fun y => ?_)
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact ((hw.continuous_slice ht).mul
        (hv.continuous_slice (by linarith : 0 < s + ε))).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      refine Eventually.of_forall fun y => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw.nonneg (y, t) ht),
        abs_of_nonneg (hv.nonneg (y, s + ε) (by show (0 : ℝ) < s + ε; linarith))]
      exact mul_le_mul_of_nonneg_left (hM _ (by linarith) y) (hw.nonneg (y, t) ht)
    · have hc : ContinuousAt v (y, s) :=
        hv.continuousOn.continuousAt (prod_mem_nhds univ_mem (Ioi_mem_nhds hs))
      have hg : Tendsto (fun ε : ℝ => (y, s + ε)) (𝓝 0) (𝓝 (y, s)) := by
        have hcont : Continuous (fun ε : ℝ => (y, s + ε)) := by fun_prop
        simpa using hcont.tendsto (0 : ℝ)
      exact (tendsto_const_nhds.mul (hc.tendsto.comp hg)).mono_left nhdsWithin_le_nhds
  -- `ε ↓ 0` on the right: the initial trace `δ_z`
  have hR : Tendsto (fun ε => ∫ y, v (y, ε) * w (y, s + t)) (𝓝[>] 0) (𝓝 (w (z, s + t))) :=
    tendsto_integral_mul_of_hasInitialDirac hv.initial (fun τ hτ y => hv.nonneg (y, τ) hτ)
      (fun τ hτ => hv.continuous_slice hτ) hv.mass (hw.continuous_slice hst)
      (K := M') fun y => by
        rw [abs_of_nonneg (hw.nonneg (y, s + t) hst)]; exact hM' (s + t) le_rfl y
  have hR' : Tendsto (fun ε => ∫ y, w (y, t) * v (y, s + ε)) (𝓝[>] 0) (𝓝 (w (z, s + t))) :=
    hR.congr' (eventually_of_mem (Ioo_mem_nhdsGT ht) fun ε hε => (hdual ε hε).symm)
  exact tendsto_nhds_unique hR' hL

end IsGreenColumn

end Duality

end QSH
