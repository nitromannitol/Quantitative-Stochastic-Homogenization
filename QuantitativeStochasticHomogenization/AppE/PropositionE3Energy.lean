import QuantitativeStochasticHomogenization.AppE.PropositionE3Caccioppoli
import QuantitativeStochasticHomogenization.AppE.PropositionE3DeGiorgi
import QuantitativeStochasticHomogenization.Ch01.Sec05.SmoothCutoff

/-!
# Proposition E.3: the De Giorgi energy hypothesis for `(u - k)₊` up to the lateral boundary

Armstrong–Kuusi–Mourrat, Appendix E, Proposition E.3 (AKM.txt 30267–30289). Filled gap: proved in
the book by the parabolic De Giorgi–Nash–Moser theory. The De Giorgi bound of
`PropositionE3DeGiorgi` takes the Caccioppoli inequality in the form `E3.HasDeGiorgiEnergy`. This
file derives it, for the extension by zero outside `U × (t₀, t₁)` of `(u - k)₊`, from the
Caccioppoli inequality between two times of `PropositionE3Caccioppoli`, for every backward cylinder
`Q_ρ(x, t)` with `t₀ < t - ρ² < t < t₁` and `ψ ≤ k` on `Q_ρ(x, t) ∩ (U × (t₀, t₁))`; the center `x`
is arbitrary (near, on or off `∂U`). Cylinders reaching the initial time are not treated here.

* `exists_ball_cutoff`: smooth `η`, `1` on `B_s`, supported in `B_r`, `|∇η| ≤ C(d)/(r - s)`.
* `caccioppoli_absorbed`: the Caccioppoli inequality with the gradient term absorbed.
* `caccioppoli_average`: averaged over the starting time `σ ∈ (t - r², t - s²)`.
* `hasDeGiorgiEnergy_of_shift`: the energy hypothesis under time translation.
* `hasDeGiorgiEnergy_frame`: the energy hypothesis on `Q_ρ(x, ρ²)` for a solution on `[0, ρ²]`,
  with `v = 1_U η (u - k - h)₊`, whose slices are in `H¹₀(U)` (domination by `|u - ψ|`) and
  extend by zero to `H¹(ℝ^d)`.
* `hasDeGiorgiEnergy_posPart`, `hasDeGiorgiEnergy_negPart`: Proposition E.3's setting,
  for `(u - k)₊` with `ψ ≤ k` and for `(-u - k)₊` with `ψ ≥ -k` on the cylinder.

CORRESPONDENCE: no line of AKM states these lemmas; they are the energy hypothesis of the De Giorgi
iteration behind AKM.txt 30288–30289.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

noncomputable section

namespace QSH

namespace E3

open MaximumPrinciple E7

variable {d : ℕ} {Λ : ℝ}

/-! ## Balls and the cutoff -/

theorem isOpen_eball (x : Vec d) (r : ℝ) : IsOpen (ball x r) :=
  isOpen_lt (continuous_euclideanNorm.comp (continuous_id.sub continuous_const)) continuous_const

theorem euclideanNorm_add_le' (u v : Vec d) :
    euclideanNorm (u + v) ≤ euclideanNorm u + euclideanNorm v := by
  exact PDE.vecEuclideanNorm_add_le u v

theorem norm_le_euclideanNorm'' (v : Vec d) : ‖v‖ ≤ euclideanNorm v := by
  exact PDE.norm_le_vecEuclideanNorm v

theorem isBounded_eball (x : Vec d) (r : ℝ) : Bornology.IsBounded (ball x r) := by
  refine (Metric.isBounded_closedBall (x := x) (r := r)).subset fun y hy => ?_
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact ((norm_le_euclideanNorm'' _).trans (le_of_lt hy))

/-- **The cutoff of a ball**: `η ∈ C^∞_c(B_r(x))`, `0 ≤ η ≤ 1`, `η = 1` on `B_s(x)`,
`|∇η| ≤ C(d)/(r - s)`. -/
theorem exists_ball_cutoff : ∃ C : ℝ, 0 < C ∧ ∀ (x : Vec d) (s r : ℝ), 0 ≤ s → s < r →
    ∃ η : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧ tsupport η ⊆ ball x r ∧
      (∀ y, 0 ≤ η y ∧ η y ≤ 1) ∧ (∀ y ∈ ball x s, η y = 1) ∧
      ∀ y, euclideanNorm (PDE.spaceGradC1 η y) ≤ C / (r - s) := by
  set K : ℝ := ∑ i : Fin d, ∫ y, |PDE.euclideanCoordDeriv i (PDE.harmonicKernel (d := d)) y|
    with hK
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun i _ => integral_nonneg fun y => abs_nonneg _
  refine ⟨4 * K + 1, by positivity, fun x s r hs hsr => ?_⟩
  set t : ℝ := (r - s) / 4 with htdef
  have ht : 0 < t := by rw [htdef]; linarith
  set A := ball x ((r + s) / 2) with hA
  have hAm : MeasurableSet A := (isOpen_eball x _).measurableSet
  refine ⟨TwoScale.mollifiedIndicator t A, TwoScale.contDiff_mollifiedIndicator ht hAm, ?_, ?_,
    fun y => ⟨TwoScale.mollifiedIndicator_nonneg ht A y,
      TwoScale.mollifiedIndicator_le_one ht hAm y⟩, ?_, ?_⟩
  · have hsub : tsupport (TwoScale.mollifiedIndicator t A) ⊆ ball x r := by
      intro y hy
      obtain ⟨y', hy'A, hyy'⟩ := TwoScale.exists_mem_of_mem_tsupport_mollifiedIndicator ht hy
      have h1 : euclideanNorm (y' - x) < (r + s) / 2 := hy'A
      have h2 := euclideanNorm_add_le' (y - y') (y' - x)
      rw [show y - y' + (y' - x) = y - x by abel] at h2
      show euclideanNorm (y - x) < r
      rw [htdef] at hyy'
      linarith
    exact Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport _)
      ((isBounded_eball x r).subset hsub)
  · intro y hy
    obtain ⟨y', hy'A, hyy'⟩ := TwoScale.exists_mem_of_mem_tsupport_mollifiedIndicator ht hy
    have h1 : euclideanNorm (y' - x) < (r + s) / 2 := hy'A
    have h2 := euclideanNorm_add_le' (y - y') (y' - x)
    rw [show y - y' + (y' - x) = y - x by abel] at h2
    show euclideanNorm (y - x) < r
    rw [htdef] at hyy'
    linarith
  · intro y hy
    refine TwoScale.mollifiedIndicator_eq_one ht fun y' hy' => ?_
    have h1 : euclideanNorm (y - x) < s := hy
    have h2 := euclideanNorm_add_le' (y' - y) (y - x)
    rw [show y' - y + (y - x) = y' - x by abel] at h2
    show euclideanNorm (y' - x) < (r + s) / 2
    rw [htdef] at hy'
    linarith
  · intro y
    refine (euclideanNorm_le_sum_abs _).trans ?_
    calc ∑ i, |PDE.spaceGradC1 (TwoScale.mollifiedIndicator t A) y i|
        ≤ ∑ i : Fin d, t⁻¹ * ∫ y, |PDE.euclideanCoordDeriv i (PDE.harmonicKernel (d := d)) y| :=
          Finset.sum_le_sum fun i _ =>
            TwoScale.abs_coordinateDerivative_mollifiedIndicator_le ht hAm i y
      _ = 4 * K / (r - s) := by
          rw [← Finset.mul_sum, ← hK, htdef]
          field_simp
      _ ≤ (4 * K + 1) / (r - s) := by
          gcongr
          all_goals linarith

/-- A smooth function with compact support is Lipschitz for the Euclidean distance. -/
theorem exists_eucLip_of_contDiff {η : Vec d → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hηc : HasCompactSupport η) : ∃ L : ℝ, 0 ≤ L ∧ PDE.Ch4Infra.EucLip L η := by
  obtain ⟨C, hC⟩ := hη.lipschitzWith_of_hasCompactSupport hηc (by simp) (𝕂 := ℝ)
  refine ⟨C, C.2, PDE.Ch4Infra.EucLip.of_norm C.2 fun x y => ?_⟩
  have := lipschitzWith_iff_dist_le_mul.1 hC x y
  rwa [Real.dist_eq, dist_eq_norm] at this

/-! ## The Caccioppoli inequality with the gradient term absorbed -/

/-- **The Caccioppoli inequality between two times**, the gradient term absorbed, for
`|η| ≤ 1`: `∫_U η²(u(τ) - k)₊² + ∫∫ 1_{u>k} η² ∇u·a∇u ≤
∫_U η²(u(σ) - k)₊² + 8Λ ∫∫ (u - k)₊² |∇η|²`. -/
theorem caccioppoli_absorbed (hd : 1 ≤ d) (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ)
    {U : Set (Vec d)} (hUL : IsLipschitzDomain U) (hb : Bornology.IsBounded U) {T : ℝ}
    (u : PDE.ParH1Function U (Icc 0 T)) (hu : IsParabolicSolution a U (Icc 0 T) u (fun _ => 0))
    (k : ℝ) {η : Vec d → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hη1 : ∀ x, |η x| ≤ 1) {σ τ : ℝ}
    (hσ : 0 < σ) (hστ : σ < τ) (hτ : τ ≤ T) {F : Vec d × ℝ → ℝ} {G : Vec d × ℝ → Vec d}
    (hFH : ∀ᵐ r ∂(volume.restrict (Ioo σ τ)), H01 U (fun x => F (x, r)) (fun x => G (x, r)))
    (hG : ∫⁻ r in Ioo σ τ, ∫⁻ x in U, ENNReal.ofReal (euclideanSq (G (x, r))) ≠ ⊤)
    (hFdom : ∀ᵐ z ∂(volume.restrict (U ×ˢ Ioo σ τ)),
      η z.1 ^ 2 * max (u.toFun z - k) 0 ≤ |F z|) :
    (∫⁻ x in U, ENNReal.ofReal (η x ^ 2 * max (u.toFun (x, τ) - k) 0 ^ 2)) +
      ∫⁻ z in U ×ˢ Ioo σ τ, ENNReal.ofReal ((if 0 < u.toFun z - k then 1 else 0) *
        η z.1 ^ 2 * energyDensity a u z) ≤
    (∫⁻ x in U, ENNReal.ofReal (η x ^ 2 * max (u.toFun (x, σ) - k) 0 ^ 2)) +
      ∫⁻ z in U ×ˢ Ioo σ τ, ENNReal.ofReal
        (8 * Λ * max (u.toFun z - k) 0 ^ 2 * euclideanNorm (PDE.spaceGradC1 η z.1) ^ 2) := by
  have hmain := caccioppoli_lintegral_le hd hΛ a hUL hb u hu k hη hσ hστ hτ hFH hG hFdom
  have hIcc : Ioo σ τ ⊆ Icc 0 T := fun r hr => ⟨(hσ.trans hr.1).le, hr.2.le.trans hτ⟩
  have hq : IntegrableOn (energyDensity a u) (U ×ˢ Ioo σ τ) :=
    integrableOn_energyDensity hΛ a u hIcc
  have hq0 : ∀ z, 0 ≤ energyDensity a u z := fun z => vecDot_flux_grad_nonneg a u z
  have hμle : volume.restrict (U ×ˢ Ioo σ τ) ≤ volume.restrict (U ×ˢ Icc 0 T) :=
    Measure.restrict_mono (prod_mono subset_rfl hIcc) le_rfl
  have hum : AEMeasurable u.toFun (volume.restrict (U ×ˢ Ioo σ τ)) :=
    (u.memL2.aestronglyMeasurable.mono_measure hμle).aemeasurable
  have hηc : Continuous η := hη.continuous
  have hind := measurable_ind_pos.comp_aemeasurable (hum.sub_const k)
  have hη2 : AEMeasurable (fun z : Vec d × ℝ => η z.1 ^ 2) (volume.restrict (U ×ˢ Ioo σ τ)) :=
    (hηc.comp continuous_fst).aemeasurable.pow_const 2
  -- the half term
  set H := ∫⁻ z in U ×ˢ Ioo σ τ, ENNReal.ofReal (1 / 2 * η z.1 ^ 2 *
    (if 0 < u.toFun z - k then 1 else 0) * energyDensity a u z) with hHdef
  have hHm : AEMeasurable (fun z => ENNReal.ofReal (1 / 2 * η z.1 ^ 2 *
      (if 0 < u.toFun z - k then 1 else 0) * energyDensity a u z))
      (volume.restrict (U ×ˢ Ioo σ τ)) :=
    (((aemeasurable_const.mul hη2).mul hind).mul hq.aemeasurable).ennreal_ofReal
  have hH : H ≠ ⊤ := by
    refine ne_top_of_le_ne_top hq.lintegral_lt_top.ne (lintegral_mono fun z => ?_)
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : η z.1 ^ 2 ≤ 1 := by
      rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hη1 _)
    have h2 := ind_pos_nonneg (u.toFun z - k)
    have h3 : (if 0 < u.toFun z - k then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
    have := hq0 z
    have h4 : 0 ≤ η z.1 ^ 2 := sq_nonneg _
    have h5 : η z.1 ^ 2 * (if 0 < u.toFun z - k then (1 : ℝ) else 0) ≤ 1 :=
      (mul_le_mul h1 h3 h2 zero_le_one).trans (by norm_num)
    nlinarith
  -- split the two sides
  have hL : (∫⁻ z in U ×ˢ Ioo σ τ, ENNReal.ofReal ((if 0 < u.toFun z - k then 1 else 0) *
        η z.1 ^ 2 * energyDensity a u z)) + H ≤
      ∫⁻ z in U ×ˢ Ioo σ τ, ENNReal.ofReal ((if 0 < u.toFun z - k then 2 else 0) *
        η z.1 ^ 2 * energyDensity a u z) := by
    rw [hHdef, ← lintegral_add_right' _ hHm]
    refine lintegral_mono fun z => ?_
    have h2 := ind_pos_nonneg (u.toFun z - k)
    have := hq0 z
    have h4 : 0 ≤ η z.1 ^ 2 := sq_nonneg _
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hs : 0 < u.toFun z - k
    · simp only [hs, ↓reduceIte]
      nlinarith [mul_nonneg h4 this]
    · simp only [hs, ↓reduceIte]
      simp
  have hR : (∫⁻ z in U ×ˢ Ioo σ τ, ENNReal.ofReal (1 / 2 * η z.1 ^ 2 *
        (if 0 < u.toFun z - k then 1 else 0) * energyDensity a u z +
        8 * Λ * max (u.toFun z - k) 0 ^ 2 * euclideanNorm (PDE.spaceGradC1 η z.1) ^ 2)) =
      H + ∫⁻ z in U ×ˢ Ioo σ τ, ENNReal.ofReal
        (8 * Λ * max (u.toFun z - k) 0 ^ 2 * euclideanNorm (PDE.spaceGradC1 η z.1) ^ 2) := by
    rw [hHdef, ← lintegral_add_left' hHm]
    refine lintegral_congr fun z => ?_
    have h2 := ind_pos_nonneg (u.toFun z - k)
    have := hq0 z
    have : (0 : ℝ) ≤ Λ := by linarith
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  rw [hR] at hmain
  refine ENNReal.le_of_add_le_add_right hH ?_
  calc _ = (∫⁻ x in U, ENNReal.ofReal (η x ^ 2 * max (u.toFun (x, τ) - k) 0 ^ 2)) +
        ((∫⁻ z in U ×ˢ Ioo σ τ, ENNReal.ofReal ((if 0 < u.toFun z - k then 1 else 0) *
          η z.1 ^ 2 * energyDensity a u z)) + H) := by rw [add_assoc]
    _ ≤ _ := add_le_add le_rfl hL
    _ ≤ _ := hmain
    _ = _ := by ring

/-! ## Shifts in time -/

theorem lintegral_shift_Ioo (S : Set (Vec d)) (c α β : ℝ) (f : Vec d × ℝ → ℝ≥0∞) :
    ∫⁻ z in S ×ˢ Ioo (α - c) (β - c), f (z.1, z.2 + c) = ∫⁻ z in S ×ˢ Ioo α β, f z := by
  have h := (shiftMap_restrict (d := d) c S (Ioo α β)).lintegral_comp_emb
    (shiftMap_measurableEmbedding c) f
  rw [preimage_add_const_Ioo] at h
  exact h

/-- Tonelli on `U × J` for an a.e. measurable function. -/
theorem lintegral_prod_restrict_eq {U : Set (Vec d)} {J : Set ℝ} (f : Vec d × ℝ → ℝ≥0∞)
    (hf : AEMeasurable f (volume.restrict (U ×ˢ J))) :
    ∫⁻ z in U ×ˢ J, f z = ∫⁻ r in J, ∫⁻ x in U, f (x, r) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hf ⊢
  exact lintegral_prod_symm f hf

/-! ## Averaging over the starting time -/

/-- **The Caccioppoli inequality averaged over the starting time** `σ ∈ (α, β)`, for `θ ≥ β`:
`(β - α) (∫_U η²(u(θ) - k)₊² + ∫∫_{(β, θ)} 1_{u>k} η² q) ≤
  ∫∫_{(α, β)} η² (u - k)₊² + (β - α) 8Λ ∫∫_{(α, T)} (u - k)₊² |∇η|²`. -/
theorem caccioppoli_average (hd : 1 ≤ d) (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ)
    {U : Set (Vec d)} (hUL : IsLipschitzDomain U) (hb : Bornology.IsBounded U) {T : ℝ}
    (u : PDE.ParH1Function U (Icc 0 T)) (hu : IsParabolicSolution a U (Icc 0 T) u (fun _ => 0))
    (k : ℝ) {η : Vec d → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hη1 : ∀ x, |η x| ≤ 1) {α β θ : ℝ}
    (hα : 0 ≤ α) (hβθ : β ≤ θ) (hθ : θ ≤ T)
    {F : Vec d × ℝ → ℝ} {G : Vec d × ℝ → Vec d}
    (hFH : ∀ᵐ r ∂(volume.restrict (Ioo α T)), H01 U (fun x => F (x, r)) (fun x => G (x, r)))
    (hG : ∫⁻ r in Ioo α T, ∫⁻ x in U, ENNReal.ofReal (euclideanSq (G (x, r))) ≠ ⊤)
    (hFdom : ∀ᵐ z ∂(volume.restrict (U ×ˢ Ioo α T)),
      η z.1 ^ 2 * max (u.toFun z - k) 0 ≤ |F z|) :
    ENNReal.ofReal (β - α) *
      ((∫⁻ x in U, ENNReal.ofReal (η x ^ 2 * max (u.toFun (x, θ) - k) 0 ^ 2)) +
      ∫⁻ z in U ×ˢ Ioo β θ, ENNReal.ofReal ((if 0 < u.toFun z - k then 1 else 0) *
        η z.1 ^ 2 * energyDensity a u z)) ≤
    (∫⁻ z in U ×ˢ Ioo α β, ENNReal.ofReal (η z.1 ^ 2 * max (u.toFun z - k) 0 ^ 2)) +
      ENNReal.ofReal (β - α) * ∫⁻ z in U ×ˢ Ioo α T, ENNReal.ofReal
        (8 * Λ * max (u.toFun z - k) 0 ^ 2 * euclideanNorm (PDE.spaceGradC1 η z.1) ^ 2) := by
  set Y := ∫⁻ z in U ×ˢ Ioo α T, ENNReal.ofReal
    (8 * Λ * max (u.toFun z - k) 0 ^ 2 * euclideanNorm (PDE.spaceGradC1 η z.1) ^ 2) with hYdef
  set L := (∫⁻ x in U, ENNReal.ofReal (η x ^ 2 * max (u.toFun (x, θ) - k) 0 ^ 2)) +
      ∫⁻ z in U ×ˢ Ioo β θ, ENNReal.ofReal ((if 0 < u.toFun z - k then 1 else 0) *
        η z.1 ^ 2 * energyDensity a u z) with hLdef
  have hpt : ∀ σ ∈ Ioo α β, L ≤
      (∫⁻ x in U, ENNReal.ofReal (η x ^ 2 * max (u.toFun (x, σ) - k) 0 ^ 2)) + Y := by
    intro σ hσ
    have hσ0 : 0 < σ := hα.trans_lt hσ.1
    have hσθ : σ < θ := hσ.2.trans_le hβθ
    have hsubI : Ioo σ θ ⊆ Ioo α T := Ioo_subset_Ioo hσ.1.le hθ
    have hsubP : U ×ˢ Ioo σ θ ⊆ U ×ˢ Ioo α T := prod_mono subset_rfl hsubI
    have h := caccioppoli_absorbed hd hΛ a hUL hb u hu k hη hη1 hσ0 hσθ hθ
      (ae_mono (Measure.restrict_mono hsubI le_rfl) hFH)
      (ne_top_of_le_ne_top hG (lintegral_mono_set hsubI))
      (ae_mono (Measure.restrict_mono hsubP le_rfl) hFdom)
    refine le_trans ?_ (h.trans (add_le_add le_rfl (lintegral_mono_set hsubP)))
    exact add_le_add le_rfl (lintegral_mono_set (prod_mono subset_rfl
      (Ioo_subset_Ioo_left hσ.2.le)))
  have hint := setLIntegral_mono' (μ := volume) measurableSet_Ioo hpt
  rw [setLIntegral_const, Real.volume_Ioo, lintegral_add_right _ measurable_const,
    setLIntegral_const, Real.volume_Ioo] at hint
  rw [mul_comm]
  refine hint.trans (add_le_add ?_ (by rw [mul_comm]))
  have hIcc : Ioo α β ⊆ Icc 0 T := fun r hr => ⟨(hα.trans hr.1.le), hr.2.le.trans (hβθ.trans hθ)⟩
  have hμle : volume.restrict (U ×ˢ Ioo α β) ≤ volume.restrict (U ×ˢ Icc 0 T) :=
    Measure.restrict_mono (prod_mono subset_rfl hIcc) le_rfl
  have hum : AEMeasurable u.toFun (volume.restrict (U ×ˢ Ioo α β)) :=
    (u.memL2.aestronglyMeasurable.mono_measure hμle).aemeasurable
  have hη2 : AEMeasurable (fun z : Vec d × ℝ => η z.1 ^ 2) (volume.restrict (U ×ˢ Ioo α β)) :=
    (hη.continuous.comp continuous_fst).aemeasurable.pow_const 2
  have hm2 : AEMeasurable (fun z : Vec d × ℝ => max (u.toFun z - k) 0 ^ 2)
      (volume.restrict (U ×ˢ Ioo α β)) := ((hum.sub_const k).max aemeasurable_const).pow_const 2
  exact (lintegral_prod_restrict_eq
    (fun z => ENNReal.ofReal (η z.1 ^ 2 * max (u.toFun z - k) 0 ^ 2))
    (hη2.mul hm2).ennreal_ofReal).ge

/-! ## Time translation of the energy hypothesis -/

theorem ae_restrict_Ioo_shift {P : ℝ → Prop} {a b e : ℝ}
    (h : ∀ᵐ τ ∂(volume.restrict (Ioo (a + e) (b + e))), P τ) :
    ∀ᵐ τ ∂(volume.restrict (Ioo a b)), P (τ + e) := by
  have hmp := (measurePreserving_add_right volume e).restrict_preimage_emb
    (measurableEmbedding_addRight e) (Ioo (a + e) (b + e))
  rw [preimage_add_const_Ioo, add_sub_cancel_right, add_sub_cancel_right] at hmp
  exact hmp.quasiMeasurePreserving.ae h

theorem ae_restrict_prod_shift {P : Vec d × ℝ → Prop} (S : Set (Vec d)) {a b e : ℝ}
    (h : ∀ᵐ z ∂(volume.restrict (S ×ˢ Ioo (a + e) (b + e))), P z) :
    ∀ᵐ z ∂(volume.restrict (S ×ˢ Ioo a b)), P (shiftMap e z) := by
  have hmp := shiftMap_restrict (d := d) e S (Ioo (a + e) (b + e))
  rw [preimage_add_const_Ioo, add_sub_cancel_right, add_sub_cancel_right] at hmp
  exact hmp.quasiMeasurePreserving.ae h

theorem shiftMap_shiftMap_neg (c : ℝ) (z : Vec d × ℝ) : shiftMap c (shiftMap (-c) z) = z :=
  Prod.ext rfl (by simp [shiftMap])

/-- **Time translation of the energy hypothesis**: if `w'` agrees with `w(·, · + c)` on
`Q_ρ(x, t')` and `t' + c = t`, the energy hypothesis passes from `w'` at `(x, t')` to `w` at
`(x, t)`. -/
theorem hasDeGiorgiEnergy_of_shift {w w' : Vec d × ℝ → ℝ} {x : Vec d} {t t' c ρ C₀ : ℝ}
    (htc : t' + c = t) (h' : HasDeGiorgiEnergy w' x t' ρ C₀)
    (hw : ∀ z ∈ backwardCylinder x t' ρ, w' z = w (shiftMap c z)) :
    HasDeGiorgiEnergy w x t ρ C₀ := by
  intro h hh s r hs hsr hr
  obtain ⟨v, g, hv, hg, hslice, heq, hsup, hgrad⟩ := h' h hh s r hs hsr hr
  have hs0 : 0 ≤ s := by linarith
  have hQ : (∫⁻ z in backwardCylinder x t' r, ENNReal.ofReal (w' z - h) ^ (2 : ℝ)) =
      ∫⁻ z in backwardCylinder x t r, ENNReal.ofReal (w z - h) ^ (2 : ℝ) := by
    have e1 := lintegral_shift_Ioo (ball x r) c (t - r ^ 2) t
      (fun z => ENNReal.ofReal (w z - h) ^ (2 : ℝ))
    rw [show t - r ^ 2 - c = t' - r ^ 2 by linarith, show t - c = t' by linarith] at e1
    unfold backwardCylinder
    rw [← e1]
    refine lintegral_congr_ae ((ae_restrict_iff' ((isOpen_eball x r).measurableSet.prod
      measurableSet_Ioo)).2 (ae_of_all _ fun z hz => ?_))
    beta_reduce
    rw [hw z (backwardCylinder_mono x t' (hs0.trans hsr.le) hr hz)]
    rfl
  have hmpT : MeasurePreserving (shiftMap (d := d) (-c))
      (volume.restrict (univ ×ˢ Ioo (t - s ^ 2) t))
      (volume.restrict (univ ×ˢ Ioo (t' - s ^ 2) t')) := by
    have hmp := shiftMap_restrict (d := d) (-c) univ (Ioo (t' - s ^ 2) t')
    rwa [preimage_add_const_Ioo, show t' - s ^ 2 - -c = t - s ^ 2 by linarith,
      show t' - -c = t by linarith] at hmp
  have hIoo : Ioo (t - s ^ 2 + -c) (t + -c) = Ioo (t' - s ^ 2) t' := by
    rw [show t - s ^ 2 + -c = t' - s ^ 2 by linarith, show t + -c = t' by linarith]
  refine ⟨fun z => v (shiftMap (-c) z), fun z => g (shiftMap (-c) z),
    hv.comp_quasiMeasurePreserving hmpT.quasiMeasurePreserving,
    hg.comp_quasiMeasurePreserving hmpT.quasiMeasurePreserving, ?_, ?_, ?_, ?_⟩
  · have := ae_restrict_Ioo_shift (a := t - s ^ 2) (b := t) (e := -c) (by rw [hIoo]; exact hslice)
    filter_upwards [this] with τ hτ
    obtain ⟨f, hf1, hf2⟩ := hτ
    exact ⟨f, hf1, hf2⟩
  · have hmeas : MeasurableSet (backwardCylinder x t' s) :=
      (isOpen_eball x s).measurableSet.prod measurableSet_Ioo
    have := ae_restrict_prod_shift (ball x s) (a := t - s ^ 2) (b := t) (e := -c)
      (P := fun z => z ∈ backwardCylinder x t' s ∧ v z = max (w' z - h) 0)
      (by rw [hIoo]; exact (ae_restrict_mem hmeas).and heq)
    filter_upwards [this] with z hz
    rw [hz.2, hw _ (backwardCylinder_mono x t' hs0 (hsr.le.trans hr) hz.1),
      shiftMap_shiftMap_neg]
  · have := ae_restrict_Ioo_shift (a := t - s ^ 2) (b := t) (e := -c) (by rw [hIoo]; exact hsup)
    filter_upwards [this] with τ hτ
    rw [← hQ]
    exact hτ
  · rw [← hQ]
    refine le_trans (le_of_eq ?_) hgrad
    exact hmpT.lintegral_comp_emb (shiftMap_measurableEmbedding _)
      (fun z => ‖PDE.vecEuclideanNorm (g z)‖ₑ ^ (2 : ℝ))

/-! ## Pointwise and integral bounds for the energy hypothesis -/

/-- The constant of the ball cutoff. -/
def ballCutoffConst (d : ℕ) : ℝ := (exists_ball_cutoff (d := d)).choose

theorem ballCutoffConst_pos : 0 < ballCutoffConst d := (exists_ball_cutoff (d := d)).choose_spec.1

theorem exists_ball_cutoff' (x : Vec d) {s r : ℝ} (hs : 0 ≤ s) (hsr : s < r) :
    ∃ η : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧ tsupport η ⊆ ball x r ∧
      (∀ y, 0 ≤ η y ∧ η y ≤ 1) ∧ (∀ y ∈ ball x s, η y = 1) ∧
      ∀ y, euclideanNorm (PDE.spaceGradC1 η y) ≤ ballCutoffConst d / (r - s) :=
  (exists_ball_cutoff (d := d)).choose_spec.2 x s r hs hsr

/-- The constant of the energy hypothesis. -/
def energyConst (d : ℕ) (Λ : ℝ) : ℝ :=
  2 * (1 + 8 * Λ * ballCutoffConst d ^ 2) + 2 * ballCutoffConst d ^ 2

theorem euclideanSq_grad_le_energyDensity (a : CoefficientField d Λ) {U : Set (Vec d)}
    {I : Set ℝ} (u : PDE.ParH1Function U I) (z : Vec d × ℝ) :
    euclideanSq (u.grad z) ≤ energyDensity a u z := by
  have h := (a.elliptic z.1 (u.grad z)).1
  have e : energyDensity a u z = dot (u.grad z) ((a z.1).mulVec (u.grad z)) := by
    simp only [energyDensity, flux, PDE.vecDot, PDE.matVecMul, dot, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [e]
  exact h

theorem enorm_rpow_two (a : ℝ) : ‖a‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (a ^ 2) := by
  rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg a) (by norm_num),
    Real.rpow_two, sq_abs]

theorem ofReal_rpow_two (a : ℝ) : ENNReal.ofReal a ^ (2 : ℝ) = ENNReal.ofReal (max a 0 ^ 2) := by
  rcases le_total a 0 with ha | ha
  · rw [ENNReal.ofReal_of_nonpos ha, max_eq_right ha, ENNReal.zero_rpow_of_pos (by norm_num)]
    simp
  · rw [max_eq_left ha, ENNReal.ofReal_rpow_of_nonneg ha (by norm_num), Real.rpow_two]

theorem max_max_sub (a h : ℝ) (hh : 0 ≤ h) : max (max a 0 - h) 0 = max (a - h) 0 := by
  rcases le_total a 0 with ha | ha
  · rw [max_eq_right ha, max_eq_right (by linarith), max_eq_right (by linarith)]
  · rw [max_eq_left ha]

theorem euclideanSq_nonneg' (v : Vec d) : 0 ≤ euclideanSq v := by
  unfold euclideanSq dot
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

theorem vecEuclideanNorm_sq (v : Vec d) : PDE.vecEuclideanNorm v ^ 2 = euclideanSq v :=
  Real.sq_sqrt (euclideanSq_nonneg' v)

theorem euclideanSq_smul_add_le (c m : ℝ) (p q : Vec d) :
    euclideanSq (c • p + m • q) ≤ 2 * (c ^ 2 * euclideanSq p) + 2 * (m ^ 2 * euclideanSq q) := by
  simp only [euclideanSq, dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (c * p i - m * q i)]

theorem spaceGradC1_eq_zero_of_notMem {η : Vec d → ℝ} {y : Vec d} (hy : y ∉ tsupport η) :
    PDE.spaceGradC1 η y = 0 := by
  funext i
  simp [PDE.spaceGradC1, fderiv_of_notMem_tsupport ℝ hy]

/-- A set integral over `U × J`, `J ⊆ (t - r², t)`, of a function vanishing off `B_r(x)` and
bounded by `c g` is at most `c ∫_{Q_r(x, t)} g`. -/
theorem setLIntegral_le_cylinder {U : Set (Vec d)} (hUm : MeasurableSet U) {x : Vec d}
    {t r : ℝ} {J : Set ℝ} (hJm : MeasurableSet J) (hJ : J ⊆ Ioo (t - r ^ 2) t)
    {f g : Vec d × ℝ → ℝ≥0∞} {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hf : ∀ z ∈ U ×ˢ J, f z ≤ (ball x r ×ˢ (univ : Set ℝ)).indicator (fun z => c * g z) z) :
    ∫⁻ z in U ×ˢ J, f z ≤ c * ∫⁻ z in backwardCylinder x t r, g z := by
  have hBm : MeasurableSet (ball x r ×ˢ (univ : Set ℝ)) :=
    (isOpen_eball x r).measurableSet.prod MeasurableSet.univ
  calc ∫⁻ z in U ×ˢ J, f z
      ≤ ∫⁻ z in U ×ˢ J, (ball x r ×ˢ (univ : Set ℝ)).indicator (fun z => c * g z) z :=
        setLIntegral_mono' (hUm.prod hJm) hf
    _ = ∫⁻ z in (ball x r ×ˢ (univ : Set ℝ)) ∩ (U ×ˢ J), c * g z := by
        rw [lintegral_indicator hBm, Measure.restrict_restrict hBm]
    _ ≤ ∫⁻ z in backwardCylinder x t r, c * g z :=
        lintegral_mono_set fun z hz => ⟨hz.1.1, hJ hz.2.2⟩
    _ = c * ∫⁻ z in backwardCylinder x t r, g z := lintegral_const_mul' c _ hc

/-- The extension by zero outside `U` of `(u - k)₊`, slice by slice. -/
def posPartExt (U : Set (Vec d)) (u : Vec d × ℝ → ℝ) (k : ℝ) (z : Vec d × ℝ) : ℝ :=
  U.indicator (fun y => max (u (y, z.2) - k) 0) z.1

theorem ofReal_posPartExt_sub {U : Set (Vec d)} {u : Vec d × ℝ → ℝ} {k h : ℝ} (hh : 0 ≤ h)
    {z : Vec d × ℝ} (hz : z.1 ∈ U) :
    ENNReal.ofReal (posPartExt U u k z - h) ^ (2 : ℝ) =
      ENNReal.ofReal (max (u z - (k + h)) 0 ^ 2) := by
  rw [ofReal_rpow_two, posPartExt, indicator_of_mem hz, max_max_sub _ _ hh, sub_sub]

theorem ennreal_le_of_mul_le {D X A B : ℝ≥0∞} (hD0 : D ≠ 0) (hDt : D ≠ ⊤)
    (h : D * X ≤ A + D * B) : X ≤ D⁻¹ * A + B :=
  calc X = D⁻¹ * (D * X) := by rw [← mul_assoc, ENNReal.inv_mul_cancel hD0 hDt, one_mul]
    _ ≤ D⁻¹ * (A + D * B) := mul_le_mul_of_nonneg_left h zero_le
    _ = D⁻¹ * A + B := by rw [mul_add, ← mul_assoc, ENNReal.inv_mul_cancel hD0 hDt, one_mul]

/-- The cut-off extension by zero `1_U η (u - k)₊`, slice by slice. -/
def cutExt (U : Set (Vec d)) (η : Vec d → ℝ) (u : Vec d × ℝ → ℝ) (k : ℝ) (z : Vec d × ℝ) : ℝ :=
  U.indicator (fun y => η y * max (u (y, z.2) - k) 0) z.1

/-- Its gradient `1_U (η 1_{u > k} ∇u + (u - k)₊ ∇η)`, slice by slice. -/
def cutExtGrad (U : Set (Vec d)) (η : Vec d → ℝ) (u : Vec d × ℝ → ℝ) (Du : Vec d × ℝ → Vec d)
    (k : ℝ) (z : Vec d × ℝ) : Vec d :=
  U.indicator (fun y => η y • {y' | k < u (y', z.2)}.indicator (fun y' => Du (y', z.2)) y +
    max (u (y, z.2) - k) 0 • PDE.classicalGradient η y) z.1

theorem cutExt_eq (U : Set (Vec d)) (η : Vec d → ℝ) (u : Vec d × ℝ → ℝ) (k : ℝ) :
    cutExt U η u k = (U ×ˢ (univ : Set ℝ)).indicator (fun z => η z.1 * max (u z - k) 0) := by
  funext ⟨y, τ⟩
  by_cases hy : y ∈ U
  · rw [indicator_of_mem (show (y, τ) ∈ U ×ˢ (univ : Set ℝ) from ⟨hy, trivial⟩)]
    exact indicator_of_mem hy _
  · rw [indicator_of_notMem (show (y, τ) ∉ U ×ˢ (univ : Set ℝ) from fun h' => hy h'.1)]
    exact indicator_of_notMem hy _

theorem cutExtGrad_eq (U : Set (Vec d)) (η : Vec d → ℝ) (u : Vec d × ℝ → ℝ)
    (Du : Vec d × ℝ → Vec d) (k : ℝ) :
    cutExtGrad U η u Du k = (U ×ˢ (univ : Set ℝ)).indicator (fun z =>
      η z.1 • ((if 0 < u z - k then (1 : ℝ) else 0) • Du z) +
        max (u z - k) 0 • PDE.classicalGradient η z.1) := by
  funext ⟨y, τ⟩
  by_cases hy : y ∈ U
  · rw [indicator_of_mem (show (y, τ) ∈ U ×ˢ (univ : Set ℝ) from ⟨hy, trivial⟩)]
    simp only [cutExtGrad, indicator_of_mem hy]
    by_cases hk : k < u (y, τ)
    · rw [indicator_of_mem (show y ∈ {y' | k < u (y', τ)} from hk)]
      simp only [sub_pos.2 hk, ↓reduceIte, one_smul]
    · rw [indicator_of_notMem (show y ∉ {y' | k < u (y', τ)} from hk)]
      simp only [show ¬ (0 < u (y, τ) - k) from fun h' => hk (sub_pos.1 h'), ↓reduceIte,
        zero_smul]
  · rw [indicator_of_notMem (show (y, τ) ∉ U ×ˢ (univ : Set ℝ) from fun h' => hy h'.1)]
    exact indicator_of_notMem hy _

theorem continuous_classicalGradient {η : Vec d → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) :
    Continuous (PDE.classicalGradient η) :=
  continuous_pi fun i => (hη.continuous_fderiv (by simp)).clm_apply continuous_const

theorem euclideanSq_cutExtGrad_le {U : Set (Vec d)} {η : Vec d → ℝ} {u : Vec d × ℝ → ℝ}
    {Du : Vec d × ℝ → Vec d} {k : ℝ} (z : Vec d × ℝ) :
    euclideanSq (cutExtGrad U η u Du k z) ≤
      2 * ((if 0 < u z - k then (1 : ℝ) else 0) * η z.1 ^ 2 * euclideanSq (Du z)) +
        2 * (max (u z - k) 0 ^ 2 * euclideanNorm (PDE.spaceGradC1 η z.1) ^ 2) := by
  have hind := ind_pos_nonneg (u z - k)
  rw [cutExtGrad_eq]
  by_cases hz : z ∈ U ×ˢ (univ : Set ℝ)
  · rw [indicator_of_mem hz]
    refine (euclideanSq_smul_add_le _ _ _ _).trans (le_of_eq ?_)
    have e1 : euclideanSq ((if 0 < u z - k then (1 : ℝ) else 0) • Du z) =
        (if 0 < u z - k then (1 : ℝ) else 0) * euclideanSq (Du z) := by
      by_cases hk : 0 < u z - k
      · simp [hk]
      · simp [hk, euclideanSq, dot]
    have e2 : euclideanNorm (PDE.spaceGradC1 η z.1) ^ 2 =
        euclideanSq (PDE.classicalGradient η z.1) := by
      rw [euclideanNorm, Real.sq_sqrt (euclideanSq_nonneg' _)]
      rfl
    rw [e1, e2]
    ring
  · rw [indicator_of_notMem hz]
    have : euclideanSq (0 : Vec d) = 0 := by simp [euclideanSq, dot]
    rw [this]
    have h1 := euclideanSq_nonneg' (Du z)
    have h3 : 0 ≤ (if 0 < u z - k then (1 : ℝ) else 0) * η z.1 ^ 2 * euclideanSq (Du z) :=
      mul_nonneg (mul_nonneg hind (sq_nonneg _)) h1
    have h4 : 0 ≤ max (u z - k) 0 ^ 2 * euclideanNorm (PDE.spaceGradC1 η z.1) ^ 2 :=
      mul_nonneg (sq_nonneg _) (sq_nonneg _)
    linarith

/-! ## The energy hypothesis in the translated frame -/

/-- **The energy hypothesis in the frame `t = ρ²`**: for a solution `u` on `U × [0, ρ²]` and
`F ∈ L²(0, ρ²; H¹₀(U))` with `(u - k)₊ ≤ |F|` on `(U ∩ B_ρ(x)) × (0, ρ²)`, the extension by zero
of `(u - k)₊` satisfies the energy hypothesis on `Q_ρ(x, ρ²)`. -/
theorem hasDeGiorgiEnergy_frame (hd : 1 ≤ d) (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ)
    {U : Set (Vec d)} (hUL : IsLipschitzDomain U) (hb : Bornology.IsBounded U) {ρ : ℝ}
    (u : PDE.ParH1Function U (Icc 0 (ρ ^ 2)))
    (hu : IsParabolicSolution a U (Icc 0 (ρ ^ 2)) u (fun _ => 0)) (k : ℝ) (x : Vec d)
    {F : Vec d × ℝ → ℝ} {G : Vec d × ℝ → Vec d}
    (hFH : ∀ᵐ r ∂(volume.restrict (Ioo 0 (ρ ^ 2))),
      H01 U (fun y => F (y, r)) (fun y => G (y, r)))
    (hG : ∫⁻ r in Ioo 0 (ρ ^ 2), ∫⁻ y in U, ENNReal.ofReal (euclideanSq (G (y, r))) ≠ ⊤)
    (hdom : ∀ y ∈ U, y ∈ ball x ρ → ∀ τ ∈ Ioo 0 (ρ ^ 2),
      max (u.toFun (y, τ) - k) 0 ≤ |F (y, τ)|) :
    HasDeGiorgiEnergy (posPartExt U u.toFun k) x (ρ ^ 2) ρ (energyConst d Λ) := by
  intro h hh s r hs hsr hr
  have hs0 : 0 ≤ s := by linarith
  have hr0 : 0 < r := by linarith
  have hΛ0 : 0 ≤ Λ := by linarith
  have hU : IsOpen U := hUL.1
  have hUm : MeasurableSet U := hU.measurableSet
  have hUt : volume U ≠ ⊤ := hb.measure_lt_top.ne
  obtain ⟨K, hKdef⟩ : ∃ K, K = ballCutoffConst d := ⟨_, rfl⟩
  obtain ⟨η, hη, hηc, hηsupp, hη01, hη1, hgradη⟩ := exists_ball_cutoff' x hs0 hsr
  rw [← hKdef] at hgradη
  obtain ⟨k', hk'⟩ : ∃ k', k' = k + h := ⟨_, rfl⟩
  have hη1' : ∀ y, |η y| ≤ 1 := fun y => abs_le.2 ⟨by linarith [(hη01 y).1], (hη01 y).2⟩
  have hηball : ∀ y, y ∉ ball x r → η y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport fun h' => hy (hηsupp h')
  have hgrad0 : ∀ y, y ∉ ball x r → PDE.spaceGradC1 η y = 0 := fun y hy =>
    spaceGradC1_eq_zero_of_notMem fun h' => hy (hηsupp h')
  have hηsq : ∀ y, η y ^ 2 ≤ 1 := fun y => by
    rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hη1' y)
  -- domination by `|F|`
  have hdomη : ∀ y ∈ U, ∀ τ ∈ Ioo 0 (ρ ^ 2),
      |η y| * max (u.toFun (y, τ) - k') 0 ≤ |F (y, τ)| := by
    intro y hy τ hτ
    by_cases hyr : y ∈ ball x r
    · have h1 := hdom y hy (show euclideanNorm (y - x) < ρ from
        lt_of_lt_of_le (show euclideanNorm (y - x) < r from hyr) hr) τ hτ
      have h2 : max (u.toFun (y, τ) - k') 0 ≤ max (u.toFun (y, τ) - k) 0 :=
        max_le_max (by linarith) le_rfl
      calc |η y| * max (u.toFun (y, τ) - k') 0 ≤ 1 * max (u.toFun (y, τ) - k) 0 :=
            mul_le_mul (hη1' y) h2 (le_max_right _ _) zero_le_one
        _ ≤ |F (y, τ)| := by rw [one_mul]; exact h1
    · rw [hηball y hyr, abs_zero, zero_mul]; exact abs_nonneg _
  -- times
  obtain ⟨α, hαdef⟩ : ∃ α, α = ρ ^ 2 - r ^ 2 := ⟨_, rfl⟩
  obtain ⟨β, hβdef⟩ : ∃ β, β = ρ ^ 2 - s ^ 2 := ⟨_, rfl⟩
  rw [← hβdef]
  have hα : 0 ≤ α := by rw [hαdef]; nlinarith
  have hαβ : α < β := by rw [hαdef, hβdef]; nlinarith
  have hβρ : β ≤ ρ ^ 2 := by rw [hβdef]; nlinarith
  have hIα : Ioo α (ρ ^ 2) ⊆ Ioo 0 (ρ ^ 2) := Ioo_subset_Ioo_left hα
  have hFH' := ae_mono (Measure.restrict_mono hIα le_rfl) hFH
  have hG' : ∫⁻ r in Ioo α (ρ ^ 2), ∫⁻ y in U, ENNReal.ofReal (euclideanSq (G (y, r))) ≠ ⊤ :=
    ne_top_of_le_ne_top hG (lintegral_mono_set hIα)
  have hFdom : ∀ᵐ z ∂(volume.restrict (U ×ˢ Ioo α (ρ ^ 2))),
      η z.1 ^ 2 * max (u.toFun z - k') 0 ≤ |F z| := by
    refine ae_restrict_of_forall_mem (hUm.prod measurableSet_Ioo) fun z hz => ?_
    have h1 := hdomη z.1 hz.1 z.2 (hIα hz.2)
    have h2 : η z.1 ^ 2 ≤ |η z.1| := by
      rw [← sq_abs]; nlinarith [abs_nonneg (η z.1), hη1' z.1]
    exact (mul_le_mul_of_nonneg_right h2 (le_max_right _ _)).trans h1
  have hav := fun θ (hβθ : β ≤ θ) (hθ : θ ≤ ρ ^ 2) =>
    caccioppoli_average hd hΛ a hUL hb u hu k' hη hη1' hα hβθ hθ hFH' hG' hFdom
  -- the right side
  set I := ∫⁻ z in backwardCylinder x (ρ ^ 2) r,
    ENNReal.ofReal (posPartExt U u.toFun k z - h) ^ (2 : ℝ) with hIdef
  have hpt : ∀ z : Vec d × ℝ, z.1 ∈ U →
      ENNReal.ofReal (posPartExt U u.toFun k z - h) ^ (2 : ℝ) =
        ENNReal.ofReal (max (u.toFun z - k') 0 ^ 2) := fun z hz => by
    rw [ofReal_posPartExt_sub hh hz, hk']
  have hmemB : ∀ z : Vec d × ℝ, z.1 ∈ ball x r → z ∈ ball x r ×ˢ (univ : Set ℝ) :=
    fun z hz => ⟨hz, trivial⟩
  have hA : ∫⁻ z in U ×ˢ Ioo α β,
      ENNReal.ofReal (η z.1 ^ 2 * max (u.toFun z - k') 0 ^ 2) ≤ I := by
    have := setLIntegral_le_cylinder hUm measurableSet_Ioo (t := ρ ^ 2) (r := r) (x := x)
      (Ioo_subset_Ioo (le_of_eq hαdef.symm) hβρ)
      (f := fun z => ENNReal.ofReal (η z.1 ^ 2 * max (u.toFun z - k') 0 ^ 2))
      (g := fun z => ENNReal.ofReal (posPartExt U u.toFun k z - h) ^ (2 : ℝ))
      ENNReal.one_ne_top fun z hz => ?_
    · rwa [one_mul] at this
    · by_cases hzr : z.1 ∈ ball x r
      · rw [indicator_of_mem (hmemB z hzr), one_mul, hpt z hz.1]
        exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (sq_nonneg _) (hηsq _))
      · rw [hηball _ hzr]; simp
  have hcK : 0 ≤ K ^ 2 / (r - s) ^ 2 := div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hgrad2 : ∀ y, euclideanNorm (PDE.spaceGradC1 η y) ^ 2 ≤ K ^ 2 / (r - s) ^ 2 := fun y => by
    rw [← div_pow]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (hgradη y) 2
  have hY : ∫⁻ z in U ×ˢ Ioo α (ρ ^ 2), ENNReal.ofReal (8 * Λ * max (u.toFun z - k') 0 ^ 2 *
      euclideanNorm (PDE.spaceGradC1 η z.1) ^ 2) ≤
        ENNReal.ofReal (8 * Λ * (K ^ 2 / (r - s) ^ 2)) * I := by
    refine setLIntegral_le_cylinder hUm measurableSet_Ioo (t := ρ ^ 2) (r := r) (x := x)
      (by rw [hαdef]) ENNReal.ofReal_ne_top fun z hz => ?_
    by_cases hzr : z.1 ∈ ball x r
    · rw [indicator_of_mem (hmemB z hzr), hpt z hz.1,
        ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (by norm_num) hΛ0) hcK)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h8 : 0 ≤ 8 * Λ * max (u.toFun z - k') 0 ^ 2 :=
        mul_nonneg (mul_nonneg (by norm_num) hΛ0) (sq_nonneg _)
      calc 8 * Λ * max (u.toFun z - k') 0 ^ 2 * euclideanNorm (PDE.spaceGradC1 η z.1) ^ 2
          ≤ 8 * Λ * max (u.toFun z - k') 0 ^ 2 * (K ^ 2 / (r - s) ^ 2) :=
            mul_le_mul_of_nonneg_left (hgrad2 _) h8
        _ = 8 * Λ * (K ^ 2 / (r - s) ^ 2) * max (u.toFun z - k') 0 ^ 2 := by ring
    · rw [hgrad0 _ hzr]; simp [euclideanNorm, euclideanSq, dot]
  have hZ : ∫⁻ z in U ×ˢ Ioo β (ρ ^ 2), ENNReal.ofReal (max (u.toFun z - k') 0 ^ 2 *
      euclideanNorm (PDE.spaceGradC1 η z.1) ^ 2) ≤ ENNReal.ofReal (K ^ 2 / (r - s) ^ 2) * I := by
    refine setLIntegral_le_cylinder hUm measurableSet_Ioo (t := ρ ^ 2) (r := r) (x := x)
      (Ioo_subset_Ioo_left ((le_of_eq hαdef.symm).trans hαβ.le)) ENNReal.ofReal_ne_top
      fun z hz => ?_
    by_cases hzr : z.1 ∈ ball x r
    · rw [indicator_of_mem (hmemB z hzr), hpt z hz.1, ← ENNReal.ofReal_mul hcK]
      refine ENNReal.ofReal_le_ofReal ?_
      calc max (u.toFun z - k') 0 ^ 2 * euclideanNorm (PDE.spaceGradC1 η z.1) ^ 2
          ≤ max (u.toFun z - k') 0 ^ 2 * (K ^ 2 / (r - s) ^ 2) :=
            mul_le_mul_of_nonneg_left (hgrad2 _) (sq_nonneg _)
        _ = K ^ 2 / (r - s) ^ 2 * max (u.toFun z - k') 0 ^ 2 := by ring
    · rw [hgrad0 _ hzr]; simp [euclideanNorm, euclideanSq, dot]
  -- the averaged inequality divided by `β - α ≥ (r - s)²`
  have hD0 : 0 < β - α := by linarith
  have hDle : (r - s) ^ 2 ≤ β - α := by rw [hαdef, hβdef]; nlinarith
  have hrs : 0 < (r - s) ^ 2 := pow_pos (by linarith) 2
  obtain ⟨S, hSdef⟩ : ∃ S, S = (1 + 8 * Λ * K ^ 2) / (r - s) ^ 2 := ⟨_, rfl⟩
  have hDne : ENNReal.ofReal (β - α) ≠ 0 := (ENNReal.ofReal_pos.2 hD0).ne'
  have hDt : ENNReal.ofReal (β - α) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hXQ : ∀ θ, β ≤ θ → θ ≤ ρ ^ 2 →
      (∫⁻ y in U, ENNReal.ofReal (η y ^ 2 * max (u.toFun (y, θ) - k') 0 ^ 2)) +
        ∫⁻ z in U ×ˢ Ioo β θ, ENNReal.ofReal ((if 0 < u.toFun z - k' then 1 else 0) *
          η z.1 ^ 2 * energyDensity a u z) ≤ ENNReal.ofReal S * I := by
    intro θ hβθ hθ
    have h1 := (hav θ hβθ hθ).trans (add_le_add hA (mul_le_mul_of_nonneg_left hY zero_le))
    refine (ennreal_le_of_mul_le hDne hDt h1).trans ?_
    rw [← ENNReal.ofReal_inv_of_pos hD0, ← add_mul, ← ENNReal.ofReal_add (inv_nonneg.2 hD0.le)
      (mul_nonneg (mul_nonneg (by norm_num) hΛ0) hcK)]
    refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
    have h2 : (β - α)⁻¹ ≤ 1 / (r - s) ^ 2 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le hrs hDle
    rw [hSdef, add_div, mul_div_assoc]
    linarith
  have hSC : S ≤ energyConst d Λ / (r - s) ^ 2 := by
    rw [hSdef, energyConst, ← hKdef]
    refine div_le_div_of_nonneg_right ?_ hrs.le
    nlinarith [sq_nonneg K, mul_nonneg hΛ0 (sq_nonneg K)]
  have hS0 : 0 ≤ S := by
    rw [hSdef]
    exact div_nonneg (by have := mul_nonneg hΛ0 (sq_nonneg K); linarith) (sq_nonneg _)
  -- measurability
  have hsubβ : Ioo β (ρ ^ 2) ⊆ Icc 0 (ρ ^ 2) := fun τ hτ => ⟨by linarith [hτ.1], hτ.2.le⟩
  have hUmu : MeasurableSet (U ×ˢ (univ : Set ℝ)) := hUm.prod MeasurableSet.univ
  have hμ : (volume.restrict (univ ×ˢ Ioo β (ρ ^ 2))).restrict (U ×ˢ (univ : Set ℝ)) ≤
      volume.restrict (U ×ˢ Icc 0 (ρ ^ 2)) := by
    rw [Measure.restrict_restrict hUmu]
    exact Measure.restrict_mono (show (U ×ˢ (univ : Set ℝ)) ∩ (univ ×ˢ Ioo β (ρ ^ 2)) ⊆
      U ×ˢ Icc 0 (ρ ^ 2) from fun z hz => ⟨hz.1.1, hsubβ hz.2.2⟩) le_rfl
  have hum : AEMeasurable u.toFun ((volume.restrict (univ ×ˢ Ioo β (ρ ^ 2))).restrict
      (U ×ˢ (univ : Set ℝ))) := (u.memL2.aestronglyMeasurable.mono_measure hμ).aemeasurable
  have hgm : AEMeasurable u.grad ((volume.restrict (univ ×ˢ Ioo β (ρ ^ 2))).restrict
      (U ×ˢ (univ : Set ℝ))) := aemeasurable_pi_iff.2 fun i =>
    ((u.gradMemL2 i).aestronglyMeasurable.mono_measure hμ).aemeasurable
  have hv : AEMeasurable (cutExt U η u.toFun k') (volume.restrict (univ ×ˢ Ioo β (ρ ^ 2))) := by
    rw [cutExt_eq]
    exact (aemeasurable_indicator_iff hUmu).2
      ((hη.continuous.comp continuous_fst).aemeasurable.mul
        ((hum.sub_const k').max aemeasurable_const))
  have hg : AEMeasurable (cutExtGrad U η u.toFun u.grad k')
      (volume.restrict (univ ×ˢ Ioo β (ρ ^ 2))) := by
    rw [cutExtGrad_eq]
    exact (aemeasurable_indicator_iff hUmu).2
      (((hη.continuous.comp continuous_fst).aemeasurable.smul
        ((measurable_ind_pos.comp_aemeasurable (hum.sub_const k')).smul hgm)).add
        (((hum.sub_const k').max aemeasurable_const).smul
          ((continuous_classicalGradient hη).comp continuous_fst).aemeasurable))
  obtain ⟨L, hL0, hLip⟩ := exists_eucLip_of_contDiff hη hηc
  have hIβ : Ioo β (ρ ^ 2) ⊆ Ioo 0 (ρ ^ 2) := Ioo_subset_Ioo_left (hα.trans hαβ.le)
  refine ⟨cutExt U η u.toFun k', cutExtGrad U η u.toFun u.grad k', hv, hg, ?_, ?_, ?_, ?_⟩
  · -- the slices are in `H¹(ℝ^d)`
    have hsl := PDE.Parabolic.Energy.ae_slice_memLp hUm u.memL2
    have hslg (i : Fin d) := PDE.Parabolic.Energy.ae_slice_memLp hUm (u.gradMemL2 i)
    have hmono : volume.restrict (Ioo β (ρ ^ 2)) ≤ volume.restrict (Icc 0 (ρ ^ 2)) :=
      Measure.restrict_mono hsubβ le_rfl
    have hmono' : volume.restrict (Ioo β (ρ ^ 2)) ≤ volume.restrict (Ioo 0 (ρ ^ 2)) :=
      Measure.restrict_mono hIβ le_rfl
    filter_upwards [ae_mono hmono hsl, ae_mono hmono (ae_all_iff.2 hslg),
      ae_mono hmono u.sliceWeakGradient, ae_mono hmono' hFH, ae_restrict_mem measurableSet_Ioo]
      with τ hψt hgt hw hFτ hτ
    let ut : PDE.H1Function U :=
      ⟨PDE.parSlice u.toFun τ, PDE.parSlice u.grad τ,
        (memLp_indicator_iff_restrict hUm).1 hψt,
        fun i => (memLp_indicator_iff_restrict hUm).1 (hgt i), hw⟩
    let up := PDE.Ch4Infra.positivePartOpen hU ut k'
      (PDE.Ch4Infra.memL2On_positivePart_of_finite ut hUt k')
    let um := PDE.Ch4Infra.mulLip hU up hLip hL0 hη1'
    have hH : H01 U um.toFun um.grad := H01_of_nonneg_of_le hU hUt um (H01_abs hU hUt hFτ)
      (ae_of_all _ fun y => mul_nonneg (hη01 y).1 (le_max_right _ _))
      (ae_restrict_of_forall_mem hUm fun y hy =>
        (mul_le_mul_of_nonneg_right (le_abs_self (η y)) (le_max_right _ _)).trans
          (hdomη y hy τ (hIβ hτ)))
    exact ⟨PDE.H10Function.zeroExtendToH1 isOpen_univ hU (subset_univ U) hH.toH10Function,
      rfl, rfl⟩
  · -- `v = (w - h)₊` on `Q_s`
    refine ae_restrict_of_forall_mem ((isOpen_eball x s).measurableSet.prod measurableSet_Ioo)
      fun z hz => ?_
    obtain ⟨hz1, -⟩ : z.1 ∈ ball x s ∧ z.2 ∈ Ioo (ρ ^ 2 - s ^ 2) (ρ ^ 2) := hz
    by_cases hzU : z.1 ∈ U
    · simp only [cutExt, posPartExt, indicator_of_mem hzU]
      rw [hη1 z.1 hz1, one_mul, max_max_sub _ _ hh, hk', sub_sub]
    · simp only [cutExt, posPartExt, indicator_of_notMem hzU]
      rw [zero_sub, max_eq_right (by linarith)]
  · -- the bound at each time
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    have e : (∫⁻ y, ‖cutExt U η u.toFun k' (y, τ)‖ₑ ^ (2 : ℝ)) =
        ∫⁻ y in U, ENNReal.ofReal (η y ^ 2 * max (u.toFun (y, τ) - k') 0 ^ 2) := by
      rw [← lintegral_indicator hUm]
      refine lintegral_congr fun y => ?_
      by_cases hy : y ∈ U
      · simp only [cutExt, indicator_of_mem hy]
        rw [enorm_rpow_two, mul_pow]
      · simp only [cutExt, indicator_of_notMem hy]
        simp
    rw [e]
    refine (le_self_add.trans (hXQ τ hτ.1.le hτ.2.le)).trans ?_
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hSC) zero_le
  · -- the gradient bound
    have hzero : ∀ z, z ∉ U ×ˢ (univ : Set ℝ) → cutExtGrad U η u.toFun u.grad k' z = 0 :=
      fun z hz => by rw [cutExtGrad_eq, indicator_of_notMem hz]
    have hset : (U ×ˢ (univ : Set ℝ)) ∩ (univ ×ˢ Ioo β (ρ ^ 2)) = U ×ˢ Ioo β (ρ ^ 2) := by
      rw [prod_inter_prod, inter_univ, univ_inter]
    have hum' : AEMeasurable u.toFun (volume.restrict (U ×ˢ Ioo β (ρ ^ 2))) :=
      (u.memL2.aestronglyMeasurable.mono_measure
        (Measure.restrict_mono (prod_mono subset_rfl hsubβ) le_rfl)).aemeasurable
    have hq := integrableOn_energyDensity hΛ a u hsubβ
    have hQm : AEMeasurable (fun z => 2 * ENNReal.ofReal
        ((if 0 < u.toFun z - k' then 1 else 0) * η z.1 ^ 2 * energyDensity a u z))
        (volume.restrict (U ×ˢ Ioo β (ρ ^ 2))) :=
      ((((measurable_ind_pos.comp_aemeasurable (hum'.sub_const k')).mul
        ((hη.continuous.comp continuous_fst).aemeasurable.pow_const 2)).mul
          hq.aemeasurable).ennreal_ofReal).const_mul 2
    have hEC : energyConst d Λ / (r - s) ^ 2 = 2 * S + 2 * (K ^ 2 / (r - s) ^ 2) := by
      rw [hSdef, energyConst, ← hKdef]; ring
    calc (∫⁻ z in univ ×ˢ Ioo β (ρ ^ 2),
          ‖PDE.vecEuclideanNorm (cutExtGrad U η u.toFun u.grad k' z)‖ₑ ^ (2 : ℝ))
        = ∫⁻ z in univ ×ˢ Ioo β (ρ ^ 2), (U ×ˢ (univ : Set ℝ)).indicator (fun z =>
            ‖PDE.vecEuclideanNorm (cutExtGrad U η u.toFun u.grad k' z)‖ₑ ^ (2 : ℝ)) z := by
          refine lintegral_congr fun z => ?_
          by_cases hz : z ∈ U ×ˢ (univ : Set ℝ)
          · rw [indicator_of_mem hz]
          · rw [indicator_of_notMem hz, hzero z hz, enorm_rpow_two, vecEuclideanNorm_sq]
            simp [euclideanSq, dot]
      _ = ∫⁻ z in U ×ˢ Ioo β (ρ ^ 2),
            ‖PDE.vecEuclideanNorm (cutExtGrad U η u.toFun u.grad k' z)‖ₑ ^ (2 : ℝ) := by
          rw [lintegral_indicator hUmu, Measure.restrict_restrict hUmu, hset]
      _ ≤ ∫⁻ z in U ×ˢ Ioo β (ρ ^ 2), (2 * ENNReal.ofReal
            ((if 0 < u.toFun z - k' then 1 else 0) * η z.1 ^ 2 * energyDensity a u z) +
            2 * ENNReal.ofReal (max (u.toFun z - k') 0 ^ 2 *
              euclideanNorm (PDE.spaceGradC1 η z.1) ^ 2)) := by
          refine lintegral_mono fun z => ?_
          have h1 := euclideanSq_grad_le_energyDensity a u z
          have h2 := mul_nonneg (ind_pos_nonneg (u.toFun z - k')) (sq_nonneg (η z.1))
          have h3 : 0 ≤ energyDensity a u z := vecDot_flux_grad_nonneg a u z
          have h4 : 0 ≤ max (u.toFun z - k') 0 ^ 2 * euclideanNorm (PDE.spaceGradC1 η z.1) ^ 2 :=
            mul_nonneg (sq_nonneg _) (sq_nonneg _)
          rw [enorm_rpow_two, vecEuclideanNorm_sq]
          have h5 := mul_le_mul_of_nonneg_left h1 h2
          calc ENNReal.ofReal (euclideanSq (cutExtGrad U η u.toFun u.grad k' z))
              ≤ ENNReal.ofReal (2 * ((if 0 < u.toFun z - k' then 1 else 0) * η z.1 ^ 2 *
                  energyDensity a u z) + 2 * (max (u.toFun z - k') 0 ^ 2 *
                  euclideanNorm (PDE.spaceGradC1 η z.1) ^ 2)) :=
                ENNReal.ofReal_le_ofReal ((euclideanSq_cutExtGrad_le z).trans (by linarith))
            _ = _ := by
                rw [ENNReal.ofReal_add (mul_nonneg (by norm_num) (mul_nonneg h2 h3))
                  (mul_nonneg (by norm_num) h4), ENNReal.ofReal_mul (p := 2) (by norm_num),
                  ENNReal.ofReal_mul (p := 2) (by norm_num), ENNReal.ofReal_ofNat]
      _ = 2 * (∫⁻ z in U ×ˢ Ioo β (ρ ^ 2), ENNReal.ofReal
            ((if 0 < u.toFun z - k' then 1 else 0) * η z.1 ^ 2 * energyDensity a u z)) +
          2 * ∫⁻ z in U ×ˢ Ioo β (ρ ^ 2), ENNReal.ofReal (max (u.toFun z - k') 0 ^ 2 *
              euclideanNorm (PDE.spaceGradC1 η z.1) ^ 2) := by
          rw [lintegral_add_left' hQm, lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
      _ ≤ 2 * (ENNReal.ofReal S * I) + 2 * (ENNReal.ofReal (K ^ 2 / (r - s) ^ 2) * I) := by
          exact add_le_add (mul_le_mul_of_nonneg_left
            (le_add_self.trans (hXQ (ρ ^ 2) hβρ le_rfl)) zero_le)
            (mul_le_mul_of_nonneg_left hZ zero_le)
      _ = ENNReal.ofReal (energyConst d Λ / (r - s) ^ 2) * I := by
          rw [hEC, ENNReal.ofReal_add (mul_nonneg (by norm_num) hS0)
            (mul_nonneg (by norm_num) hcK), ENNReal.ofReal_mul (by norm_num),
            ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
          ring

/-! ## The energy hypothesis for `(u - k)₊` -/

theorem lintegral_euclideanSq_ne_top {μ : Measure (Vec d × ℝ)} {g : Vec d × ℝ → Vec d}
    (hg : ∀ i, MemLp (fun z => g z i) 2 μ) :
    ∫⁻ z, ENNReal.ofReal (euclideanSq (g z)) ∂μ ≠ ⊤ := by
  have hint : Integrable (fun z => euclideanSq (g z)) μ := by
    have e : (fun z => euclideanSq (g z)) = fun z => ∑ i, g z i * g z i := rfl
    rw [e]
    exact integrable_finsetSum _ fun i _ => by simpa [sq] using (hg i).integrable_sq
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun z => euclideanSq_nonneg' _)]
  exact ENNReal.ofReal_ne_top

theorem iterated_euclideanSq_ne_top {U : Set (Vec d)} {J : Set ℝ} {G : Vec d × ℝ → Vec d}
    (hG : ∀ i, MemLp (fun z => G z i) 2 (volume.restrict (U ×ˢ J))) :
    ∫⁻ r in J, ∫⁻ y in U, ENNReal.ofReal (euclideanSq (G (y, r))) ≠ ⊤ := by
  have hm : AEMeasurable G (volume.restrict (U ×ˢ J)) :=
    aemeasurable_pi_iff.2 fun i => (hG i).aestronglyMeasurable.aemeasurable
  have hc : Continuous (euclideanSq : Vec d → ℝ) := by unfold euclideanSq dot; fun_prop
  rw [← lintegral_prod_restrict_eq (fun z => ENNReal.ofReal (euclideanSq (G z)))
    (hc.measurable.comp_aemeasurable hm).ennreal_ofReal]
  exact lintegral_euclideanSq_ne_top hG

theorem energyConst_pos (hΛ : 0 ≤ Λ) : 0 < energyConst d Λ := by
  unfold energyConst
  have := mul_nonneg hΛ (sq_nonneg (ballCutoffConst d))
  nlinarith [sq_nonneg (ballCutoffConst d)]

/-- **Proposition E.3, the energy hypothesis for `(u - k)₊`**: for a solution `u` with
`u - ψ ∈ L²(t₀, t₁; H¹₀(U))` and `ψ ≤ k` on `Q_ρ(x, t) ∩ (U × (t₀, t₁))`, the extension by zero
of `(u - k)₊` outside `U × (t₀, t₁)` satisfies the energy hypothesis of the De Giorgi bound on
`Q_ρ(x, t)`, for every center `x` and every `t₀ < t - ρ² < t < t₁`, with a constant `C(d, Λ)`. -/
theorem hasDeGiorgiEnergy_posPart (hd : 1 ≤ d) (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ)
    {U : Set (Vec d)} (hUL : IsLipschitzDomain U) (hb : Bornology.IsBounded U) {t₀ t₁ : ℝ}
    (ψ u : PDE.ParH1Function U (Ioo t₀ t₁))
    (hu : IsParabolicSolution a U (Ioo t₀ t₁) u (fun _ => 0))
    (hD : IsParabolicDirichletZero U t₀ t₁ (fun z => u.toFun z - ψ.toFun z)
      (fun z => u.grad z - ψ.grad z))
    (k : ℝ) (x : Vec d) {t ρ : ℝ} (ht₀ : t₀ < t - ρ ^ 2) (ht₁ : t < t₁)
    (hψ : ∀ z ∈ backwardCylinder x t ρ ∩ U ×ˢ Ioo t₀ t₁, ψ.toFun z ≤ k) :
    HasDeGiorgiEnergy ((U ×ˢ Ioo t₀ t₁).indicator fun z => max (u.toFun z - k) 0) x t ρ
      (energyConst d Λ) := by
  obtain ⟨c, hc⟩ : ∃ c, c = t - ρ ^ 2 := ⟨_, rfl⟩
  have hJI : Icc 0 (ρ ^ 2) ⊆ (fun s => s + c) ⁻¹' Ioo t₀ t₁ := fun τ hτ =>
    show t₀ < τ + c ∧ τ + c < t₁ from ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  let uS := PDE.Parabolic.NashLower.restrictParH1 subset_rfl hJI (shiftParH1 c u)
  let ψS := PDE.Parabolic.NashLower.restrictParH1 subset_rfl hJI (shiftParH1 c ψ)
  have huS : IsParabolicSolution a U (Icc 0 (ρ ^ 2)) uS (fun _ => 0) :=
    isParabolicSolution_restrict subset_rfl hJI (isParabolicSolution_shift a c hu)
  have hsub : Ioo (0 + c) (ρ ^ 2 + c) ⊆ Ioo t₀ t₁ :=
    Ioo_subset_Ioo (by linarith) (by linarith)
  have hFH : ∀ᵐ r ∂(volume.restrict (Ioo 0 (ρ ^ 2))),
      H01 U (fun y => u.toFun (y, r + c) - ψ.toFun (y, r + c))
        (fun y => u.grad (y, r + c) - ψ.grad (y, r + c)) := by
    have := ae_restrict_Ioo_shift (a := 0) (b := ρ ^ 2) (e := c)
      (ae_mono (Measure.restrict_mono hsub le_rfl) hD.1)
    filter_upwards [this] with τ hτ
    exact hτ
  have hG : ∫⁻ r in Ioo 0 (ρ ^ 2), ∫⁻ y in U,
      ENNReal.ofReal (euclideanSq (u.grad (y, r + c) - ψ.grad (y, r + c))) ≠ ⊤ :=
    iterated_euclideanSq_ne_top (G := fun z => uS.grad z - ψS.grad z) fun i =>
      ((uS.gradMemL2 i).sub (ψS.gradMemL2 i)).mono_measure
        (Measure.restrict_mono (prod_mono subset_rfl Ioo_subset_Icc_self) le_rfl)
  have hdom : ∀ y ∈ U, y ∈ ball x ρ → ∀ τ ∈ Ioo 0 (ρ ^ 2),
      max (uS.toFun (y, τ) - k) 0 ≤ |u.toFun (y, τ + c) - ψ.toFun (y, τ + c)| := by
    intro y hy hyb τ hτ
    have hm1 : τ + c ∈ Ioo (t - ρ ^ 2) t := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have hm2 : τ + c ∈ Ioo t₀ t₁ := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have hk := hψ (y, τ + c) ⟨⟨hyb, hm1⟩, ⟨hy, hm2⟩⟩
    have h1 : max (u.toFun (y, τ + c) - k) 0 ≤ max (u.toFun (y, τ + c) - ψ.toFun (y, τ + c)) 0 :=
      max_le_max (by linarith) le_rfl
    exact h1.trans (max_le (le_abs_self _) (abs_nonneg _))
  have core := hasDeGiorgiEnergy_frame hd hΛ a hUL hb uS huS k x
    (F := fun z => u.toFun (z.1, z.2 + c) - ψ.toFun (z.1, z.2 + c))
    (G := fun z => u.grad (z.1, z.2 + c) - ψ.grad (z.1, z.2 + c)) hFH hG hdom
  refine hasDeGiorgiEnergy_of_shift (t' := ρ ^ 2) (c := c) (by rw [hc]; ring) core
    fun z hz => ?_
  obtain ⟨-, hz2⟩ : z.1 ∈ ball x ρ ∧ z.2 ∈ Ioo (ρ ^ 2 - ρ ^ 2) (ρ ^ 2) := hz
  have hT : z.2 + c ∈ Ioo t₀ t₁ := ⟨by linarith [hz2.1], by linarith [hz2.2]⟩
  by_cases hzU : z.1 ∈ U
  · rw [posPartExt, indicator_of_mem hzU,
      indicator_of_mem (show shiftMap c z ∈ U ×ˢ Ioo t₀ t₁ from ⟨hzU, hT⟩)]
    rfl
  · rw [posPartExt, indicator_of_notMem hzU,
      indicator_of_notMem (show shiftMap c z ∉ U ×ˢ Ioo t₀ t₁ from fun h' => hzU h'.1)]

/-! ## The negative part -/

/-- The negative `-u` of `u ∈ H¹_par`. -/
def negParH1 {U : Set (Vec d)} {I : Set ℝ} (u : PDE.ParH1Function U I) :
    PDE.ParH1Function U I where
  toFun := fun z => -u.toFun z
  grad := fun z => -u.grad z
  memL2 := u.memL2.neg
  gradMemL2 := by
    intro i
    change MemLp (fun z => -(u.grad z i)) 2 (volume.restrict (U ×ˢ I))
    exact (u.gradMemL2 i).neg
  sliceWeakGradient := by
    filter_upwards [u.sliceWeakGradient] with t ht
    intro i φ hφ hcompact hsub
    have h := ht i φ hφ hcompact hsub
    simp only [PDE.parSlice, Pi.neg_apply, neg_mul, integral_neg] at h ⊢
    linarith
  sliceL2loc := by
    intro t ht K hK hKU
    change MemLp (fun x => -u.toFun (x, t)) 2 (volume.restrict K)
    exact (u.sliceL2loc t ht K hK hKU).neg
  weakCont := by
    intro ψ hψ
    have hcont := u.weakCont ψ hψ
    have hneg : (fun t => ∫ x in U, -u.toFun (x, t) * ψ x) =
        fun t => -(∫ x in U, u.toFun (x, t) * ψ x) := by
      funext t
      rw [show (fun x => -u.toFun (x, t) * ψ x) =
        fun x => -(u.toFun (x, t) * ψ x) by funext x; ring, integral_neg]
    rw [hneg]
    exact hcont.neg

theorem isParabolicSolution_negParH1 (a : CoefficientField d Λ) {U : Set (Vec d)} {I : Set ℝ}
    {u : PDE.ParH1Function U I} (hu : IsParabolicSolution a U I u (fun _ => 0)) :
    IsParabolicSolution a U I (negParH1 u) (fun _ => 0) := by
  intro φ
  obtain ⟨h1, h2⟩ := hu φ
  have e : ∀ z, -((negParH1 u).toFun z * PDE.parTimeDeriv φ.toFun z) +
      dot ((a z.1).mulVec ((negParH1 u).grad z) + 0) (PDE.parSpaceGrad φ.toFun z) =
      -(-(u.toFun z * PDE.parTimeDeriv φ.toFun z) +
        dot ((a z.1).mulVec (u.grad z) + 0) (PDE.parSpaceGrad φ.toFun z)) := fun z => by
    simp only [negParH1, Matrix.mulVec_neg, add_zero, dot, Pi.neg_apply, neg_mul,
      Finset.sum_neg_distrib]
    ring
  exact ⟨h1.neg.congr (ae_of_all _ fun z => (e z).symm),
    (integral_congr_ae (ae_of_all _ e)).trans (by rw [integral_neg, h2, neg_zero])⟩

theorem isParabolicDirichletZero_neg {U : Set (Vec d)} {t₀ t₁ : ℝ} {v : Vec d × ℝ → ℝ}
    {Dv : Vec d × ℝ → Vec d} (hv : IsParabolicDirichletZero U t₀ t₁ v Dv) :
    IsParabolicDirichletZero U t₀ t₁ (fun z => -v z) (fun z => -Dv z) := by
  refine ⟨?_, fun φ hφ => ?_⟩
  · filter_upwards [hv.1] with t ht
    exact ht.neg
  · have := (hv.2 φ hφ).neg
    rw [neg_zero] at this
    refine this.congr fun t => ?_
    simp only [neg_mul, integral_neg]

/-- **Proposition E.3, the energy hypothesis for `(-u - k)₊`**, for `ψ ≥ -k` on
`Q_ρ(x, t) ∩ (U × (t₀, t₁))`. -/
theorem hasDeGiorgiEnergy_negPart (hd : 1 ≤ d) (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ)
    {U : Set (Vec d)} (hUL : IsLipschitzDomain U) (hb : Bornology.IsBounded U) {t₀ t₁ : ℝ}
    (ψ u : PDE.ParH1Function U (Ioo t₀ t₁))
    (hu : IsParabolicSolution a U (Ioo t₀ t₁) u (fun _ => 0))
    (hD : IsParabolicDirichletZero U t₀ t₁ (fun z => u.toFun z - ψ.toFun z)
      (fun z => u.grad z - ψ.grad z))
    (k : ℝ) (x : Vec d) {t ρ : ℝ} (ht₀ : t₀ < t - ρ ^ 2) (ht₁ : t < t₁)
    (hψ : ∀ z ∈ backwardCylinder x t ρ ∩ U ×ˢ Ioo t₀ t₁, -k ≤ ψ.toFun z) :
    HasDeGiorgiEnergy ((U ×ˢ Ioo t₀ t₁).indicator fun z => max (-u.toFun z - k) 0) x t ρ
      (energyConst d Λ) := by
  have hD' : IsParabolicDirichletZero U t₀ t₁
      (fun z => (negParH1 u).toFun z - (negParH1 ψ).toFun z)
      (fun z => (negParH1 u).grad z - (negParH1 ψ).grad z) := by
    have e1 : (fun z => (negParH1 u).toFun z - (negParH1 ψ).toFun z) =
        fun z => -(u.toFun z - ψ.toFun z) := funext fun z => by
      simp only [negParH1]; ring
    have e2 : (fun z => (negParH1 u).grad z - (negParH1 ψ).grad z) =
        fun z => -(u.grad z - ψ.grad z) := funext fun z => by
      simp only [negParH1]; rw [neg_sub_neg, neg_sub]
    rw [e1, e2]
    exact isParabolicDirichletZero_neg hD
  exact hasDeGiorgiEnergy_posPart hd hΛ a hUL hb (negParH1 ψ) (negParH1 u)
    (isParabolicSolution_negParH1 a hu) hD' k x ht₀ ht₁ fun z hz => by
      have := hψ z hz
      show -ψ.toFun z ≤ k
      linarith

end E3

end QSH
