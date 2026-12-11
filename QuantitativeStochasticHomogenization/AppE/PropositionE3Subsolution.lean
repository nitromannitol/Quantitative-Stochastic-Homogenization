import QuantitativeStochasticHomogenization.AppE.PropositionE3TruncationPar
import QuantitativeStochasticHomogenization.Ch08.Sec02.ResidualRepresentative

/-!
# Proposition E.3: `M - k - 1_U (u - k)₊` is a weak supersolution on `B_r(c) × (T - r², T]`

Armstrong–Kuusi–Mourrat, Appendix E, Proposition E.3 (AKM.txt 30267–30289). Filled gap: the book
proves E.3 in one sentence by the parabolic De Giorgi–Nash–Moser theory. Near the lateral
boundary that theory applies the weak Harnack inequality to `M - k - w`, `w = 1_U (u - k)₊`, on
`B_r(c) × (T - r², T]`, where `ψ ≤ k`. `AppE/PropositionE3TruncationPar.lean` puts `w` and
`M - k - w` in `H¹_par` of that cylinder; this file proves that `w` is a weak subsolution there,
i.e. `∫∫ -w ∂ₜφ + a∇w·∇φ ≤ 0` for `φ ≥ 0` in `C¹_c`, across `∂U`.

The proof tests the renormalized equation (`PDE.Parabolic.Chain.weak_solution_renormalization_H1`)
with `F_ε(u - k)` and `φ χ_h`:

* `posG`: `F_ε = profile (posG ε)` is convex with `F_ε'(s) = (s₊/(ε + s₊))²`, so
  `0 ≤ F_ε' ≤ min(1, s₊/ε)`, `F_ε → s₊` and `F_ε' → 1_{s>0}` as `ε → 0`;
* `layerTest`: `φ χ_h`, with `χ_h = layerChi U h` the interior cutoff of `U`;
* `renorm_layer_le`: at fixed `ε, h`, the `F''` term is dropped (it is `≥ 0`), which leaves the
  layer term `F_ε'(u - k) φ a∇u·∇χ_h`;
* `abs_integral_layerTerm_le`: the layer term is at most `C ε⁻¹ √(∫∫_{L_h} ∇u·a∇u)`:
  `F_ε'(u - k) ≤ (u - k)₊/ε ≤ |u - ψ|/ε` where `φ ≠ 0`, `|∇χ_h| ≤ C/h` on the layer
  `L_h = {dist(·, Uᶜ) ≤ 3h}`, and the layer Poincaré inequality (`exists_layerPoincare`) for
  `u - ψ ∈ H¹₀(U)`; its limit `h → 0` is taken in `prof_integral_nonpos`;
* `prof_integral_nonpos`, `trunc_integral_nonpos`: the limits `h → 0`, then `ε → 0`.

CORRESPONDENCE: no line of AKM states these lemmas; they are inputs of the weak Harnack
inequality behind AKM.txt 30288–30289.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

noncomputable section

namespace QSH

namespace E3

open MaximumPrinciple E7

variable {d : ℕ} {Λ : ℝ}

/-! ## The profiles `F_ε` of `s₊` -/

/-- `g_ε(s) = 2ε s₊/(ε + s₊)³`, the second derivative of the convex profile `F_ε` of `s₊`
with `F_ε'(s) = (s₊/(ε + s₊))²`. -/
def posG (ε s : ℝ) : ℝ := 2 * ε * max s 0 / (ε + max s 0) ^ 3

section PosG

variable {ε : ℝ} (hε : 0 < ε)
include hε

theorem posG_den_pos (s : ℝ) : 0 < (ε + max s 0) ^ 3 :=
  pow_pos (add_pos_of_pos_of_nonneg hε (le_max_right s 0)) 3

theorem posG_continuous : Continuous (posG ε) := by
  unfold posG
  exact (continuous_const.mul (continuous_id.max continuous_const)).div
    ((continuous_const.add (continuous_id.max continuous_const)).pow 3)
    fun s => (posG_den_pos hε s).ne'

theorem posG_nonneg (s : ℝ) : 0 ≤ posG ε s :=
  div_nonneg (mul_nonneg (mul_nonneg zero_le_two hε.le) (le_max_right s 0))
    (posG_den_pos hε s).le

theorem posG_le (s : ℝ) : posG ε s ≤ 2 / ε := by
  unfold posG
  have hm : 0 ≤ max s 0 := le_max_right s 0
  rw [div_le_div_iff₀ (posG_den_pos hε s) hε]
  have h3 : ε ^ 2 * max s 0 ≤ (ε + max s 0) ^ 3 := by
    nlinarith [mul_nonneg (mul_nonneg hε.le hε.le) hm, mul_nonneg (mul_nonneg hε.le hm) hm,
      pow_nonneg hm 3, pow_pos hε 3]
  nlinarith [h3]

theorem prof1_posG_of_nonneg {r : ℝ} (hr : 0 ≤ r) : prof1 (posG ε) r = (r / (ε + r)) ^ 2 := by
  unfold prof1
  have hderiv : ∀ ρ ∈ uIcc (0 : ℝ) r,
      HasDerivAt (fun ρ => (ρ / (ε + ρ)) ^ 2) (posG ε ρ) ρ := by
    intro ρ hρ
    rw [uIcc_of_le hr] at hρ
    have hne : ε + ρ ≠ 0 := by linarith [hρ.1]
    have h1 : HasDerivAt (fun x : ℝ => x / (ε + x)) ((1 * (ε + ρ) - ρ * 1) / (ε + ρ) ^ 2) ρ :=
      (hasDerivAt_id' ρ).div ((hasDerivAt_id' ρ).const_add ε) hne
    have h := h1.pow 2
    unfold posG
    rw [max_eq_left hρ.1]
    convert h using 1
    push_cast
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((posG_continuous hε).intervalIntegrable 0 r)]
  simp

omit hε in
theorem prof1_posG_of_nonpos {r : ℝ} (hr : r ≤ 0) : prof1 (posG ε) r = 0 := by
  unfold prof1
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun ρ hρ => ?_]
  · simp
  rw [uIcc_of_ge hr] at hρ
  simp [posG, max_eq_right hρ.2]

theorem prof1_posG (r : ℝ) : prof1 (posG ε) r = (max r 0 / (ε + max r 0)) ^ 2 := by
  rcases le_total 0 r with h | h
  · rw [prof1_posG_of_nonneg hε h, max_eq_left h]
  · rw [prof1_posG_of_nonpos h, max_eq_right h]
    simp

theorem posQ_nonneg (r : ℝ) : 0 ≤ max r 0 / (ε + max r 0) :=
  div_nonneg (le_max_right r 0) (add_pos_of_pos_of_nonneg hε (le_max_right r 0)).le

theorem posQ_le_one (r : ℝ) : max r 0 / (ε + max r 0) ≤ 1 :=
  (div_le_one (add_pos_of_pos_of_nonneg hε (le_max_right r 0))).2 (by linarith)

theorem prof1_posG_nonneg (r : ℝ) : 0 ≤ prof1 (posG ε) r := by
  rw [prof1_posG hε]; positivity

theorem prof1_posG_le_one (r : ℝ) : prof1 (posG ε) r ≤ 1 := by
  rw [prof1_posG hε]
  exact pow_le_one₀ (posQ_nonneg hε r) (posQ_le_one hε r)

theorem abs_prof1_posG_le_one (r : ℝ) : |prof1 (posG ε) r| ≤ 1 := by
  rw [abs_of_nonneg (prof1_posG_nonneg hε r)]; exact prof1_posG_le_one hε r

/-- `F_ε'(s) ≤ s₊/ε`. -/
theorem prof1_posG_le_div (r : ℝ) : prof1 (posG ε) r ≤ max r 0 / ε := by
  rw [prof1_posG hε]
  have h0 := posQ_nonneg hε r
  have h1 := posQ_le_one hε r
  calc (max r 0 / (ε + max r 0)) ^ 2 ≤ max r 0 / (ε + max r 0) := by nlinarith
    _ ≤ max r 0 / ε :=
        div_le_div_of_nonneg_left (le_max_right r 0) hε (by linarith [le_max_right r 0])

theorem profile_posG_nonneg (x : ℝ) : 0 ≤ profile (posG ε) x :=
  profile_nonneg (posG_nonneg hε) x

/-- `0 ≤ F_ε(s) ≤ s₊`. -/
theorem profile_posG_le (x : ℝ) : profile (posG ε) x ≤ max x 0 := by
  have hc := prof1_continuous (posG_continuous hε)
  unfold profile
  rcases le_total 0 x with hx | hx
  · rw [max_eq_left hx]
    calc ∫ r in (0 : ℝ)..x, prof1 (posG ε) r ≤ ∫ _r in (0 : ℝ)..x, (1 : ℝ) :=
          intervalIntegral.integral_mono_on hx (hc.intervalIntegrable 0 x)
            intervalIntegrable_const fun r _ => prof1_posG_le_one hε r
      _ = x := by simp
  · rw [max_eq_right hx, intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun r hr => ?_]
    · simp
    rw [uIcc_of_ge hx] at hr
    exact prof1_posG_of_nonpos hr.2

theorem abs_profile_posG_le (x : ℝ) : |profile (posG ε) x| ≤ max x 0 := by
  rw [abs_of_nonneg (profile_posG_nonneg hε x)]; exact profile_posG_le hε x

end PosG

/-- `ε_n = 1/(n + 1)`. -/
theorem epsSeq_pos (n : ℕ) : 0 < 1 / ((n : ℝ) + 1) := by positivity

/-- `F_ε' → 1_{s > 0}` as `ε → 0`. -/
theorem tendsto_prof1_posG (r : ℝ) :
    Tendsto (fun n : ℕ => prof1 (posG (1 / ((n : ℝ) + 1))) r) atTop
      (𝓝 (if 0 < r then 1 else 0)) := by
  rcases le_or_gt r 0 with hr | hr
  · rw [ite_eq_right (not_lt.2 hr)]
    exact tendsto_const_nhds.congr fun n => (prof1_posG_of_nonpos hr).symm
  · rw [ite_eq_left hr]
    have hε : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h : Tendsto (fun n : ℕ => (r / (1 / ((n : ℝ) + 1) + r)) ^ 2) atTop
        (𝓝 ((r / (0 + r)) ^ 2)) :=
      (((tendsto_const_nhds : Tendsto (fun _ : ℕ => r) atTop (𝓝 r)).div
        (hε.add (tendsto_const_nhds : Tendsto (fun _ : ℕ => r) atTop (𝓝 r)))
        (by linarith)).pow 2)
    rw [zero_add, div_self hr.ne', one_pow] at h
    exact h.congr fun n => (prof1_posG_of_nonneg (epsSeq_pos n) hr.le).symm

/-- `F_ε → s₊` as `ε → 0`. -/
theorem tendsto_profile_posG (x : ℝ) :
    Tendsto (fun n : ℕ => profile (posG (1 / ((n : ℝ) + 1))) x) atTop (𝓝 (max x 0)) := by
  rcases le_total x 0 with hx | hx
  · rw [max_eq_right hx]
    refine tendsto_const_nhds.congr fun n => ?_
    have h1 := profile_posG_nonneg (epsSeq_pos n) x
    have h2 := profile_posG_le (epsSeq_pos n) x
    rw [max_eq_right hx] at h2
    linarith
  · have h := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (μ := volume) (a := 0) (b := x) (l := atTop)
      (F := fun n : ℕ => prof1 (posG (1 / ((n : ℝ) + 1))))
      (f := fun r => if 0 < r then (1 : ℝ) else 0) (fun _ => 1)
      (Eventually.of_forall fun n =>
        (prof1_continuous (posG_continuous (epsSeq_pos n))).aestronglyMeasurable)
      (Eventually.of_forall fun n => Eventually.of_forall fun r _ => by
        rw [Real.norm_eq_abs]; exact abs_prof1_posG_le_one (epsSeq_pos n) r)
      intervalIntegrable_const
      (Eventually.of_forall fun r _ => tendsto_prof1_posG r)
    have e : ∫ r in (0 : ℝ)..x, (if 0 < r then (1 : ℝ) else 0) = max x 0 := by
      rw [max_eq_left hx, intervalIntegral.integral_of_le hx,
        setIntegral_congr_fun measurableSet_Ioc (g := fun _ => (1 : ℝ)) fun r hr => by
          simp [hr.1]]
      simp [hx]
    rw [← e]
    exact h

/-! ### `F_ε(· - k)` as a renormalization -/

section Shift

variable {ε : ℝ} (hε : 0 < ε) (k : ℝ)
include hε

theorem deriv_profile_shift :
    deriv (fun s => profile (posG ε) (s - k)) = fun s => prof1 (posG ε) (s - k) :=
  funext fun s => ((profile_hasDerivAt (posG_continuous hε) (s - k)).comp_sub_const s k).deriv

theorem deriv_deriv_profile_shift :
    deriv (deriv (fun s => profile (posG ε) (s - k))) = fun s => posG ε (s - k) := by
  rw [deriv_profile_shift hε k]
  exact funext fun s => ((prof1_hasDerivAt (posG_continuous hε) (s - k)).comp_sub_const s k).deriv

theorem profile_shift_contDiff : ContDiff ℝ 2 (fun s => profile (posG ε) (s - k)) :=
  (profile_contDiff (posG_continuous hε)).comp (contDiff_id.sub contDiff_const)

theorem profile_shift_lipschitz : LipschitzWith 1 (fun s => profile (posG ε) (s - k)) :=
  lipschitzWith_of_nnnorm_deriv_le
    (fun s => ((profile_hasDerivAt (posG_continuous hε) (s - k)).comp_sub_const s k).differentiableAt)
    fun s => by
      rw [deriv_profile_shift hε k, ← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs]
      exact abs_prof1_posG_le_one hε _

end Shift

/-! ## The test function `φ χ` -/

section Product

variable {φ : Vec d × ℝ → ℝ} {χ : Vec d → ℝ}

theorem hasFDerivAt_mul_fst (hφ : Differentiable ℝ φ) (hχ : Differentiable ℝ χ)
    (z : Vec d × ℝ) :
    HasFDerivAt (fun w => φ w * χ w.1)
      (φ z • ((fderiv ℝ χ z.1).comp (ContinuousLinearMap.fst ℝ (Vec d) ℝ)) +
        χ z.1 • fderiv ℝ φ z) z :=
  (hφ z).hasFDerivAt.mul ((hχ z.1).hasFDerivAt.comp z hasFDerivAt_fst)

theorem parTimeDeriv_mul_fst (hφ : Differentiable ℝ φ) (hχ : Differentiable ℝ χ)
    (z : Vec d × ℝ) :
    PDE.parTimeDeriv (fun w => φ w * χ w.1) z = χ z.1 * PDE.parTimeDeriv φ z := by
  unfold PDE.parTimeDeriv
  rw [(hasFDerivAt_mul_fst hφ hχ z).fderiv]
  simp

theorem parSpaceGrad_mul_fst (hφ : Differentiable ℝ φ) (hχ : Differentiable ℝ χ)
    (z : Vec d × ℝ) :
    PDE.parSpaceGrad (fun w => φ w * χ w.1) z =
      χ z.1 • PDE.parSpaceGrad φ z + φ z • PDE.spaceGradC1 χ z.1 := by
  funext i
  simp only [PDE.parSpaceGrad]
  rw [(hasFDerivAt_mul_fst hφ hχ z).fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, PDE.parSpaceGrad, PDE.spaceGradC1]
  ring

theorem tsupport_mul_fst_subset {z : Vec d × ℝ} (hz : z ∈ tsupport fun w => φ w * χ w.1) :
    z ∈ tsupport φ ∧ z.1 ∈ tsupport χ := by
  refine ⟨tsupport_mul_subset_left hz, ?_⟩
  have h : tsupport (fun w : Vec d × ℝ => χ w.1) ⊆ Prod.fst ⁻¹' tsupport χ :=
    closure_minimal (fun w hw => subset_tsupport χ hw)
      ((isClosed_tsupport χ).preimage continuous_fst)
  exact h (tsupport_mul_subset_right hz)

end Product

/-- **The test function `φ χ_h`** of `U × J`, for `φ ∈ C¹_c` with time support in `J`. -/
def layerTest {U : Set (Vec d)} (hUm : MeasurableSet U) {h : ℝ} (hh : 0 < h)
    {φ : Vec d × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) {J : Set ℝ}
    (hJ : ∀ z ∈ tsupport φ, z.2 ∈ J) : PDE.ParTestFunction U J where
  toFun := fun w => φ w * layerChi U h w.1
  contDiff := hφ.mul (((layerChi_contDiff hUm hh).of_le (by simp)).comp contDiff_fst)
  hasCompactSupport := hφc.mono' fun z hz => subset_tsupport φ (left_ne_zero_of_mul hz)
  tsupport_subset := fun z hz => by
    obtain ⟨h1, h2⟩ := tsupport_mul_fst_subset hz
    exact ⟨tsupport_layerChi_subset hh h2, hJ z h1⟩

/-! ## The inequality at fixed `ε` and `h` -/

section Fixed

variable {U : Set (Vec d)} {t₀ t₁ : ℝ} (a : CoefficientField d Λ)
  (u : PDE.ParH1Function U (Ioo t₀ t₁)) (k : ℝ)

/-- The integrand `-F(u - k) ∂ₜφ + F'(u - k) a∇u·∇φ`, `F = profile g`. -/
def profIntegrand (g : ℝ → ℝ) (φ : Vec d × ℝ → ℝ) (z : Vec d × ℝ) : ℝ :=
  -(profile g (u.toFun z - k) * PDE.parTimeDeriv φ z) +
    prof1 g (u.toFun z - k) * PDE.vecDot (flux a u z) (PDE.parSpaceGrad φ z)

/-- The integrand `-(u - k)₊ ∂ₜφ + 1_{u > k} a∇u·∇φ`. -/
def truncIntegrand (φ : Vec d × ℝ → ℝ) (z : Vec d × ℝ) : ℝ :=
  -(max (u.toFun z - k) 0 * PDE.parTimeDeriv φ z) +
    (if 0 < u.toFun z - k then 1 else 0) * PDE.vecDot (flux a u z) (PDE.parSpaceGrad φ z)

/-- The layer term `F'(u - k) φ a∇u·∇χ`. -/
def layerTerm (g : ℝ → ℝ) (φ : Vec d × ℝ → ℝ) (χ : Vec d → ℝ) (z : Vec d × ℝ) : ℝ :=
  prof1 g (u.toFun z - k) * φ z * PDE.vecDot (flux a u z) (PDE.spaceGradC1 χ z.1)

theorem isFiniteMeasure_cyl (hb : Bornology.IsBounded U) {s t : ℝ} :
    IsFiniteMeasure (volume.restrict (U ×ˢ Ioc s t)) := by
  refine isFiniteMeasure_restrict.2 ?_
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_ne_top hb.measure_lt_top.ne (by simp)

variable {a u k}

theorem memLp_toFun_cyl {s t : ℝ} (hst : Ioc s t ⊆ Ioo t₀ t₁) :
    MemLp u.toFun 2 (volume.restrict (U ×ˢ Ioc s t)) :=
  u.memL2.mono_measure (Measure.restrict_mono (prod_mono subset_rfl hst) le_rfl)

theorem memLp_flux_cyl (hΛ : 1 ≤ Λ) {s t : ℝ} (hst : Ioc s t ⊆ Ioo t₀ t₁) (i : Fin d) :
    MemLp (fun z => flux a u z i) 2 (volume.restrict (U ×ˢ Ioc s t)) :=
  (MaximumPrinciple.memLp_flux hΛ a u i).mono_measure (Measure.restrict_mono (prod_mono subset_rfl hst) le_rfl)

/-- `a∇u·V` is integrable on `U × (s, t]` for a bounded continuous field `V`. -/
theorem integrableOn_vecDot_flux (hΛ : 1 ≤ Λ) (hb : Bornology.IsBounded U) {s t : ℝ}
    (hst : Ioc s t ⊆ Ioo t₀ t₁) {V : Vec d × ℝ → Vec d} (hV : ∀ i, Continuous fun z => V z i)
    (hM : ∀ i, ∃ M : ℝ, ∀ z, ‖V z i‖ ≤ M) :
    IntegrableOn (fun z => PDE.vecDot (flux a u z) (V z)) (U ×ˢ Ioc s t) := by
  have := isFiniteMeasure_cyl (U := U) hb (s := s) (t := t)
  refine integrable_vecDot (memLp_flux_cyl hΛ hst) fun i => ?_
  obtain ⟨M, hM⟩ := hM i
  exact memLp_of_bounded (a := -M) (b := M)
    (Eventually.of_forall fun z => abs_le.1 ((Real.norm_eq_abs _).symm.trans_le (hM z)))
    (hV i).aestronglyMeasurable 2

theorem integrableOn_energyDensity_cyl (hΛ : 1 ≤ Λ) {s t : ℝ} (hst : Ioc s t ⊆ Ioo t₀ t₁) :
    IntegrableOn (energyDensity a u) (U ×ˢ Ioc s t) :=
  integrable_vecDot (memLp_flux_cyl hΛ hst) fun i =>
    (u.gradMemL2 i).mono_measure (Measure.restrict_mono (prod_mono subset_rfl hst) le_rfl)

theorem integrableOn_posPart_cyl (hb : Bornology.IsBounded U) {s t : ℝ}
    (hst : Ioc s t ⊆ Ioo t₀ t₁) :
    IntegrableOn (fun z => max (u.toFun z - k) 0) (U ×ˢ Ioc s t) := by
  have := isFiniteMeasure_cyl (U := U) hb (s := s) (t := t)
  have hu := (memLp_toFun_cyl (u := u) hst).integrable one_le_two
  refine (hu.abs.add (integrable_const |k|)).mono'
    ((hu.aestronglyMeasurable.sub aestronglyMeasurable_const).sup aestronglyMeasurable_const)
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  show max (u.toFun z - k) 0 ≤ |u.toFun z| + |k|
  exact max_le (by linarith [le_abs_self (u.toFun z), neg_abs_le k]) (by positivity)

end Fixed

section TestBounds

variable {φ : Vec d × ℝ → ℝ}

theorem continuous_parTimeDeriv (hφ : ContDiff ℝ 1 φ) : Continuous (PDE.parTimeDeriv φ) :=
  (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem exists_bound_parTimeDeriv (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    ∃ M : ℝ, ∀ z, ‖PDE.parTimeDeriv φ z‖ ≤ M :=
  (continuous_parTimeDeriv hφ).bounded_above_of_compact_support
    ((hφc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Vec d × ℝ →L[ℝ] ℝ => L (0, 1)) (by simp))

theorem continuous_parSpaceGrad_apply (hφ : ContDiff ℝ 1 φ) (i : Fin d) :
    Continuous fun z => PDE.parSpaceGrad φ z i :=
  (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem exists_bound_parSpaceGrad (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (i : Fin d) :
    ∃ M : ℝ, ∀ z, ‖PDE.parSpaceGrad φ z i‖ ≤ M :=
  (continuous_parSpaceGrad_apply hφ i).bounded_above_of_compact_support
    ((hφc.fderiv (𝕜 := ℝ)).comp_left
      (g := fun L : Vec d × ℝ →L[ℝ] ℝ => L (PDE.basisVec i, 0)) (by simp))

theorem parTimeDeriv_eq_zero {z : Vec d × ℝ} (hz : z ∉ tsupport φ) :
    PDE.parTimeDeriv φ z = 0 := by
  have : fderiv ℝ φ z = 0 := Function.notMem_support.1 fun h => hz (support_fderiv_subset ℝ h)
  simp [PDE.parTimeDeriv, this]

theorem parSpaceGrad_eq_zero {z : Vec d × ℝ} (hz : z ∉ tsupport φ) :
    PDE.parSpaceGrad φ z = 0 := by
  have : fderiv ℝ φ z = 0 := Function.notMem_support.1 fun h => hz (support_fderiv_subset ℝ h)
  funext i
  simp [PDE.parSpaceGrad, this]

end TestBounds

section Fixed2

variable {U : Set (Vec d)} {t₀ t₁ : ℝ} {a : CoefficientField d Λ}
  {u : PDE.ParH1Function U (Ioo t₀ t₁)} {k : ℝ}

/-- The integrand of the renormalized equation is integrable on `U × (s, t]`. -/
theorem integrableOn_profIntegrand (hΛ : 1 ≤ Λ) (hb : Bornology.IsBounded U) {ε : ℝ}
    (hε : 0 < ε) {φ : Vec d × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    {s t : ℝ} (hst : Ioc s t ⊆ Ioo t₀ t₁) :
    IntegrableOn (profIntegrand a u k (posG ε) φ) (U ×ˢ Ioc s t) := by
  have hum := (memLp_toFun_cyl (u := u) hst).aestronglyMeasurable
  have hsub := hum.sub (aestronglyMeasurable_const (b := k))
  obtain ⟨Mt, hMt⟩ := exists_bound_parTimeDeriv hφ hφc
  have h1 : IntegrableOn (fun z => profile (posG ε) (u.toFun z - k)) (U ×ˢ Ioc s t) :=
    (integrableOn_posPart_cyl (k := k) hb hst).mono'
      ((profile_contDiff (posG_continuous hε)).continuous.comp_aestronglyMeasurable hsub)
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs]; exact abs_profile_posG_le hε _)
  have h1' : IntegrableOn (fun z => PDE.parTimeDeriv φ z * profile (posG ε) (u.toFun z - k))
      (U ×ˢ Ioc s t) :=
    h1.bdd_mul (continuous_parTimeDeriv hφ).aestronglyMeasurable (Eventually.of_forall hMt)
  have h2 := (integrableOn_vecDot_flux (a := a) (u := u) hΛ hb hst
    (continuous_parSpaceGrad_apply hφ) (exists_bound_parSpaceGrad hφ hφc)).bdd_mul
    ((prof1_continuous (posG_continuous hε)).comp_aestronglyMeasurable hsub)
    (c := 1) (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]; exact abs_prof1_posG_le_one hε _)
  refine (h1'.neg.add h2).congr (Eventually.of_forall fun z => ?_)
  simp only [profIntegrand, Pi.add_apply, Pi.neg_apply, Pi.sub_apply]
  ring

/-- **The renormalized equation tested with `F_ε(u - k)` and `φ χ_h`**, the `F''` term dropped:
`∫∫ χ_h (-F(u - k) ∂ₜφ + F'(u - k) a∇u·∇φ) ≤ -∫∫ F'(u - k) φ a∇u·∇χ_h`. -/
theorem renorm_layer_le (hΛ : 1 ≤ Λ) (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hu : IsParabolicSolution a U (Ioo t₀ t₁) u (fun _ => 0)) {ε : ℝ} (hε : 0 < ε)
    {h : ℝ} (hh : 0 < h) {φ : Vec d × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (hφ0 : ∀ z, 0 ≤ φ z) {s t : ℝ} (hs : s ∈ Ioo t₀ t₁) (ht : t ∈ Ioo t₀ t₁) (hst : s < t)
    (hφst : ∀ z ∈ tsupport φ, z.2 ∈ Ioo s t) :
    ∫ z in U ×ˢ Ioc s t, layerChi U h z.1 * profIntegrand a u k (posG ε) φ z ≤
      -∫ z in U ×ˢ Ioc s t, layerTerm a u k (posG ε) φ (layerChi U h) z := by
  have hUm := hU.measurableSet
  have hsub : Ioc s t ⊆ Ioo t₀ t₁ := fun τ hτ => ⟨hs.1.trans hτ.1, hτ.2.trans_lt ht.2⟩
  have hJ : ∀ z ∈ tsupport φ, z.2 ∈ interior (Ioo t₀ t₁) := fun z hz => by
    rw [interior_Ioo]; exact ⟨hs.1.trans (hφst z hz).1, (hφst z hz).2.trans ht.2⟩
  have hsupp : tsupport (layerTest hUm hh hφ hφc hJ).toFun ⊆ U ×ˢ Ioo s t := fun z hz => by
    obtain ⟨h1, h2⟩ := tsupport_mul_fst_subset hz
    exact ⟨tsupport_layerChi_subset hh h2, hφst z h1⟩
  obtain ⟨hRen, hZero⟩ := PDE.Parabolic.Chain.weak_solution_renormalization_H1 hU
    ordConnected_Ioo (isParabolicCoeff_coefficientField a U (Ioo t₀ t₁)) u
    (isParabolicWeakSolution_of_isParabolicSolution a hu) (fun s => profile (posG ε) (s - k))
    (profile_shift_contDiff hε k) ⟨1, profile_shift_lipschitz hε k⟩
    ⟨1, fun s => by
      rw [deriv_profile_shift hε k, NNReal.coe_one]; exact abs_prof1_posG_le_one hε _⟩
    ⟨⟨2 / ε, by positivity⟩, fun s => by
      rw [deriv_deriv_profile_shift hε k, abs_of_nonneg (posG_nonneg hε _)]
      exact posG_le hε _⟩
    (layerTest hUm hh hφ hφc hJ) hs ht hst hsupp
  have hφd : Differentiable ℝ φ := hφ.differentiable one_ne_zero
  have hχd : Differentiable ℝ (layerChi U h) :=
    (layerChi_contDiff hUm hh).differentiable (by simp)
  have hform : ∀ z, PDE.Parabolic.Chain.renormalizedIntegrand (fun z : Vec d × ℝ => a z.1) u
      (fun s => profile (posG ε) (s - k)) (layerTest hUm hh hφ hφc hJ).toFun z =
      layerChi U h z.1 * profIntegrand a u k (posG ε) φ z +
        layerTerm a u k (posG ε) φ (layerChi U h) z +
        posG ε (u.toFun z - k) * energyDensity a u z * (φ z * layerChi U h z.1) := by
    intro z
    show PDE.Parabolic.Chain.renormalizedIntegrand (fun z : Vec d × ℝ => a z.1) u
      (fun s => profile (posG ε) (s - k)) (fun w => φ w * layerChi U h w.1) z = _
    unfold PDE.Parabolic.Chain.renormalizedIntegrand
    rw [deriv_deriv_profile_shift hε k, deriv_profile_shift hε k,
      parTimeDeriv_mul_fst hφd hχd, parSpaceGrad_mul_fst hφd hχd, vecDot_add_right',
      vecDot_smul_right', vecDot_smul_right']
    unfold profIntegrand layerTerm energyDensity flux
    ring
  have := isFiniteMeasure_cyl (U := U) hb (s := s) (t := t)
  have hP := integrableOn_profIntegrand (a := a) (u := u) (k := k) hΛ hb hε hφ hφc hsub
  have hχP : IntegrableOn (fun z => layerChi U h z.1 * profIntegrand a u k (posG ε) φ z)
      (U ×ˢ Ioc s t) :=
    hP.bdd_mul ((hχd.continuous.comp continuous_fst).aestronglyMeasurable) (c := 1)
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (layerChi_nonneg hUm hh _)]
        exact layerChi_le_one hh _)
  obtain ⟨Mφ, hMφ⟩ := hφ.continuous.bounded_above_of_compact_support hφc
  have hum := (memLp_toFun_cyl (u := u) hsub).aestronglyMeasurable
  have hN : IntegrableOn (fun z => posG ε (u.toFun z - k) * energyDensity a u z *
      (φ z * layerChi U h z.1)) (U ×ˢ Ioc s t) := by
    have h1 := (integrableOn_energyDensity_cyl (a := a) (u := u) hΛ hsub).bdd_mul
      ((posG_continuous hε).comp_aestronglyMeasurable (hum.sub (aestronglyMeasurable_const (b := k))))
      (c := 2 / ε) (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (posG_nonneg hε _)]; exact posG_le hε _)
    refine (h1.bdd_mul ((hφ.continuous.mul (hχd.continuous.comp continuous_fst)).aestronglyMeasurable)
      (c := Mφ) (Eventually.of_forall fun z => ?_)).congr
      (Eventually.of_forall fun z => by simp only [Pi.mul_apply, Pi.sub_apply, Function.comp_apply]; ring)
    simp only [Pi.mul_apply, Function.comp_apply]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (layerChi_nonneg hUm hh _)]
    have h0 := layerChi_nonneg hUm hh z.1
    have h1 := layerChi_le_one (U := U) hh z.1
    calc |φ z| * layerChi U h z.1 ≤ |φ z| * 1 := by gcongr
      _ = ‖φ z‖ := by rw [mul_one, Real.norm_eq_abs]
      _ ≤ Mφ := hMφ z
  have hN0 : 0 ≤ ∫ z in U ×ˢ Ioc s t, posG ε (u.toFun z - k) * energyDensity a u z *
      (φ z * layerChi U h z.1) :=
    setIntegral_nonneg (hUm.prod measurableSet_Ioc) fun z _ =>
      mul_nonneg (mul_nonneg (posG_nonneg hε _) (vecDot_flux_grad_nonneg a u z))
        (mul_nonneg (hφ0 z) (layerChi_nonneg hUm hh _))
  have e : ∀ z, layerTerm a u k (posG ε) φ (layerChi U h) z =
      PDE.Parabolic.Chain.renormalizedIntegrand (fun z : Vec d × ℝ => a z.1) u
        (fun s => profile (posG ε) (s - k)) (layerTest hUm hh hφ hφc hJ).toFun z -
        layerChi U h z.1 * profIntegrand a u k (posG ε) φ z -
        posG ε (u.toFun z - k) * energyDensity a u z * (φ z * layerChi U h z.1) := fun z => by
    rw [hform z]; ring
  have hA : IntegrableOn (fun z => PDE.Parabolic.Chain.renormalizedIntegrand
      (fun z : Vec d × ℝ => a z.1) u (fun s => profile (posG ε) (s - k))
      (layerTest hUm hh hφ hφc hJ).toFun z - layerChi U h z.1 * profIntegrand a u k (posG ε) φ z)
      (U ×ˢ Ioc s t) := hRen.sub hχP
  rw [integral_congr_ae (Eventually.of_forall e), integral_sub hA hN,
    integral_sub hRen hχP, hZero]
  linarith

/-! ## The layer term vanishes as `h → 0` -/

/-- **The bound of the layer term**: with `F_ε'(u - k) ≤ |u - ψ|/ε` where `φ ≠ 0`,
`|∇χ_h| ≤ C/h` on the layer `L_h = {dist(·, Uᶜ) ≤ 3h}` and `0` off it, Cauchy–Schwarz and the
layer Poincaré inequality `∫∫_{L_h} (u - ψ)² ≤ C_P (4h)² ∫∫ |∇(u - ψ)|²`:
`|∫∫ F_ε'(u - k) φ a∇u·∇χ_h| ≤ C ε⁻¹ (∫∫_{L_h} ∇u·a∇u)^{1/2}`. -/
theorem abs_integral_layerTerm_le (hΛ : 1 ≤ Λ) (hU : IsOpen U) (hne : (Uᶜ).Nonempty)
    (hb : Bornology.IsBounded U) (ψ : PDE.ParH1Function U (Ioo t₀ t₁))
    (hFH : ∀ᵐ r ∂(volume.restrict (Ioo t₀ t₁)),
      H01 U (fun x => u.toFun (x, r) - ψ.toFun (x, r)) (fun x => u.grad (x, r) - ψ.grad (x, r)))
    {ε : ℝ} (hε : 0 < ε) {h : ℝ} (hh : 0 < h) {CP : ℝ} (hCP : 0 ≤ CP)
    (hP : ∀ (f : Vec d → ℝ) (g : Vec d → Vec d), H01 U f g →
      ∫ x in U ∩ {x | Metric.infDist x (frontier U) < 4 * h}, f x ^ 2 ≤
        CP * (4 * h) ^ 2 * ∫ x in U, euclideanSq (g x))
    {Cχ : ℝ} (hCχ : 0 < Cχ)
    (hχb : ∀ x, euclideanNorm (PDE.spaceGradC1 (layerChi U h) x) ≤ Cχ / h)
    {φ : Vec d × ℝ → ℝ} {Mφ : ℝ} (hMφ : ∀ z, |φ z| ≤ Mφ) {s t : ℝ}
    (hsub : Ioc s t ⊆ Ioo t₀ t₁) (hψk : ∀ z ∈ U ×ˢ Ioc s t, φ z ≠ 0 → ψ.toFun z ≤ k) :
    |∫ z in U ×ˢ Ioc s t, layerTerm a u k (posG ε) φ (layerChi U h) z| ≤
      Mφ * Real.sqrt Λ * Cχ / ε * (4 * Real.sqrt CP *
        Real.sqrt (∫⁻ r in Ioo t₀ t₁, ∫⁻ x in U,
          ENNReal.ofReal (euclideanSq (u.grad (x, r) - ψ.grad (x, r)))).toReal) *
      Real.sqrt (∫⁻ z in U ×ˢ Ioc s t,
        ENNReal.ofReal (energyDensity a u z * (layerSet U h).indicator 1 z.1)).toReal := by
  set E := ∫⁻ r in Ioo t₀ t₁, ∫⁻ x in U,
    ENNReal.ofReal (euclideanSq (u.grad (x, r) - ψ.grad (x, r))) with hEdef
  set b := ∫⁻ z in U ×ˢ Ioc s t,
    ENNReal.ofReal (energyDensity a u z * (layerSet U h).indicator 1 z.1) with hbdef
  have hUm := hU.measurableSet
  have hSm : MeasurableSet (U ×ˢ Ioc s t) := hUm.prod measurableSet_Ioc
  have hsubS : U ×ˢ Ioc s t ⊆ U ×ˢ Ioo t₀ t₁ := prod_mono subset_rfl hsub
  have := isFiniteMeasure_cyl (U := U) hb (s := s) (t := t)
  have hE : E ≠ ⊤ := iterated_euclideanSq_ne_top fun i => (u.gradMemL2 i).sub (ψ.gradMemL2 i)
  have hMφ0 : 0 ≤ Mφ := (abs_nonneg _).trans (hMφ 0)
  have hq := integrableOn_energyDensity_cyl (a := a) (u := u) hΛ hsub
  have hq0 : ∀ z, 0 ≤ energyDensity a u z := fun z => vecDot_flux_grad_nonneg a u z
  have hind : Measurable fun z : Vec d × ℝ => (layerSet U h).indicator (1 : Vec d → ℝ) z.1 :=
    (measurable_one.indicator (measurableSet_layerSet U h)).comp measurable_fst
  set A : Vec d × ℝ → ℝ := fun z =>
    |u.toFun z - ψ.toFun z| * (layerSet U h).indicator 1 z.1 with hAdef
  set B : Vec d × ℝ → ℝ := fun z =>
    Real.sqrt (energyDensity a u z) * (layerSet U h).indicator 1 z.1 with hBdef
  have hAm : AEMeasurable A (volume.restrict (U ×ˢ Ioc s t)) :=
    (((memLp_toFun_cyl (u := u) hsub).aestronglyMeasurable.sub
      (memLp_toFun_cyl (u := ψ) hsub).aestronglyMeasurable).aemeasurable.abs).mul
      hind.aemeasurable
  have hBm : AEMeasurable B (volume.restrict (U ×ˢ Ioc s t)) :=
    (Real.continuous_sqrt.measurable.comp_aemeasurable hq.aemeasurable).mul hind.aemeasurable
  have hA2 : ∫⁻ z in U ×ˢ Ioc s t, ENNReal.ofReal (A z ^ 2) ≤
      ENNReal.ofReal (CP * (4 * h) ^ 2) * E := by
    have hlay := layer_sq_lintegral_le hUm (CP := CP * (4 * h) ^ 2) (h' := 4 * h)
      (mul_nonneg hCP (sq_nonneg _)) (F := fun z => u.toFun z - ψ.toFun z)
      (G := fun z => u.grad z - ψ.grad z) (inter_layerSet_subset hU hne hh) hP hFH
    refine le_trans (le_of_eq (lintegral_congr fun z => ?_))
      ((lintegral_mono_set hsubS).trans hlay)
    congr 1
    by_cases hz : z.1 ∈ layerSet U h <;> simp [hAdef, hz, sq_abs]
  have hB2 : ∫⁻ z in U ×ˢ Ioc s t, ENNReal.ofReal (B z ^ 2) ≤ b := by
    refine le_of_eq (lintegral_congr fun z => ?_)
    congr 1
    by_cases hz : z.1 ∈ layerSet U h <;> simp [hBdef, hz, Real.sq_sqrt (hq0 z)]
  have hAt : ENNReal.ofReal (CP * (4 * h) ^ 2) * E ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hE
  have hbt : b ≠ ⊤ := by
    refine ne_top_of_le_ne_top hq.lintegral_lt_top.ne (lintegral_mono fun z => ?_)
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hz : z.1 ∈ layerSet U h <;> simp [hz, hq0 z]
  have hAL := memLp_two_of_lintegral hAm.aestronglyMeasurable (ne_top_of_le_ne_top hAt hA2)
  have hBL := memLp_two_of_lintegral hBm.aestronglyMeasurable (ne_top_of_le_ne_top hbt hB2)
  have hAB : Integrable (fun z => A z * B z) (volume.restrict (U ×ˢ Ioc s t)) :=
    hAL.integrable_mul hBL
  have hCS := abs_integral_mul_le_sqrt hAm hBm hA2 hB2 hAt hbt
  have hκ : 0 ≤ Mφ * Real.sqrt Λ * Cχ / (ε * h) :=
    div_nonneg (mul_nonneg (mul_nonneg hMφ0 (Real.sqrt_nonneg _)) hCχ.le) (mul_pos hε hh).le
  have hpt : ∀ z ∈ U ×ˢ Ioc s t, ‖layerTerm a u k (posG ε) φ (layerChi U h) z‖ ≤
      Mφ * Real.sqrt Λ * Cχ / (ε * h) * (A z * B z) := by
    intro z hz
    have hA0 : 0 ≤ A z := mul_nonneg (abs_nonneg _) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    have hB0 : 0 ≤ B z :=
      mul_nonneg (Real.sqrt_nonneg _) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    rw [Real.norm_eq_abs]
    by_cases hφz : φ z = 0
    · simp only [layerTerm, hφz, mul_zero, zero_mul, abs_zero]
      exact mul_nonneg hκ (mul_nonneg hA0 hB0)
    have hψz := hψk z hz hφz
    have hV := abs_vecDot_flux_le (by linarith : (0 : ℝ) ≤ Λ) a z.1 (u.grad z)
      (PDE.spaceGradC1 (layerChi U h) z.1)
    have hp0 := prof1_posG_nonneg hε (u.toFun z - k)
    by_cases hzL : z.1 ∈ layerSet U h
    · have hp : prof1 (posG ε) (u.toFun z - k) ≤ |u.toFun z - ψ.toFun z| / ε :=
        (prof1_posG_le_div hε _).trans (div_le_div_of_nonneg_right (posPart_le_of_le hψz) hε.le)
      have hV' : |PDE.vecDot (flux a u z) (PDE.spaceGradC1 (layerChi U h) z.1)| ≤
          Real.sqrt Λ * (Cχ / h) * Real.sqrt (energyDensity a u z) := by
        refine hV.trans ?_
        unfold energyDensity flux
        gcongr
        exact hχb z.1
      simp only [layerTerm, hAdef, hBdef, Set.indicator_of_mem hzL, Pi.one_apply, mul_one]
      rw [abs_mul, abs_mul, abs_of_nonneg hp0]
      calc prof1 (posG ε) (u.toFun z - k) * |φ z| *
            |PDE.vecDot (flux a u z) (PDE.spaceGradC1 (layerChi U h) z.1)| ≤
          |u.toFun z - ψ.toFun z| / ε * Mφ *
            (Real.sqrt Λ * (Cχ / h) * Real.sqrt (energyDensity a u z)) := by
            gcongr
            exact hMφ z
        _ = Mφ * Real.sqrt Λ * Cχ / (ε * h) *
            (|u.toFun z - ψ.toFun z| * Real.sqrt (energyDensity a u z)) := by
            field_simp
    · have hinf : 3 * h < Metric.infDist z.1 Uᶜ := lt_of_not_ge hzL
      rw [norm_grad_layerChi_eq_zero hh hinf, mul_zero, zero_mul] at hV
      have hV0 : PDE.vecDot (flux a u z) (PDE.spaceGradC1 (layerChi U h) z.1) = 0 :=
        abs_nonpos_iff.1 hV
      simp only [layerTerm, hV0, mul_zero, abs_zero]
      exact mul_nonneg hκ (mul_nonneg hA0 hB0)
  calc |∫ z in U ×ˢ Ioc s t, layerTerm a u k (posG ε) φ (layerChi U h) z|
      = ‖∫ z in U ×ˢ Ioc s t, layerTerm a u k (posG ε) φ (layerChi U h) z‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∫ z in U ×ˢ Ioc s t, Mφ * Real.sqrt Λ * Cχ / (ε * h) * (A z * B z) :=
        norm_integral_le_of_norm_le (hAB.const_mul _) ((ae_restrict_mem hSm).mono hpt)
    _ = Mφ * Real.sqrt Λ * Cχ / (ε * h) * ∫ z in U ×ˢ Ioc s t, A z * B z :=
        integral_const_mul _ _
    _ ≤ Mφ * Real.sqrt Λ * Cχ / (ε * h) *
          (Real.sqrt (ENNReal.ofReal (CP * (4 * h) ^ 2) * E).toReal * Real.sqrt b.toReal) :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans hCS) hκ
    _ = _ := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hCP (sq_nonneg _)),
          Real.sqrt_mul (mul_nonneg hCP (sq_nonneg _)), Real.sqrt_mul hCP,
          Real.sqrt_sq (by positivity)]
        field_simp

/-- **`∫∫ -F_ε(u - k) ∂ₜφ + F_ε'(u - k) a∇u·∇φ ≤ 0`**: the limit `h → 0` of `renorm_layer_le`. -/
theorem prof_integral_nonpos (hd : 1 ≤ d) (hΛ : 1 ≤ Λ) (hUL : IsLipschitzDomain U)
    (hb : Bornology.IsBounded U) (ψ : PDE.ParH1Function U (Ioo t₀ t₁))
    (hu : IsParabolicSolution a U (Ioo t₀ t₁) u (fun _ => 0))
    (hFH : ∀ᵐ r ∂(volume.restrict (Ioo t₀ t₁)),
      H01 U (fun x => u.toFun (x, r) - ψ.toFun (x, r)) (fun x => u.grad (x, r) - ψ.grad (x, r)))
    {ε : ℝ} (hε : 0 < ε) {φ : Vec d × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (hφ0 : ∀ z, 0 ≤ φ z) {s t : ℝ} (hs : s ∈ Ioo t₀ t₁) (ht : t ∈ Ioo t₀ t₁) (hst : s < t)
    (hφst : ∀ z ∈ tsupport φ, z.2 ∈ Ioo s t)
    (hψk : ∀ z ∈ U ×ˢ Ioc s t, φ z ≠ 0 → ψ.toFun z ≤ k) :
    ∫ z in U ×ˢ Ioc s t, profIntegrand a u k (posG ε) φ z ≤ 0 := by
  have hU : IsOpen U := hUL.1
  have hUm := hU.measurableSet
  have hne : (Uᶜ).Nonempty := by
    have : Nontrivial (Vec d) := by
      have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
      infer_instance
    by_contra hc
    rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hc
    rw [hc] at hb
    exact NormedSpace.unbounded_univ ℝ (Vec d) hb
  have hsub : Ioc s t ⊆ Ioo t₀ t₁ := fun τ hτ => ⟨hs.1.trans hτ.1, hτ.2.trans_lt ht.2⟩
  obtain ⟨CP, h₀, hCP, hh₀, hP⟩ := exists_layerPoincare hd hUL hb
  obtain ⟨Cχ, hCχ, hχb⟩ := exists_norm_grad_layerChi_le (d := d)
  obtain ⟨Mφ, hMφ⟩ := hφ.continuous.bounded_above_of_compact_support hφc
  have hP' := integrableOn_profIntegrand (a := a) (u := u) (k := k) hΛ hb hε hφ hφc hsub
  have hq := integrableOn_energyDensity_cyl (a := a) (u := u) hΛ hsub
  have hL : Tendsto (fun m : ℕ => ∫ z in U ×ˢ Ioc s t,
      layerChi U (1 / ((m : ℝ) + 1)) z.1 * profIntegrand a u k (posG ε) φ z) atTop
      (𝓝 (∫ z in U ×ˢ Ioc s t, profIntegrand a u k (posG ε) φ z)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun z => ‖profIntegrand a u k (posG ε) φ z‖)
      (fun m => (((layerChi_contDiff hUm (epsSeq_pos m)).continuous.comp
        continuous_fst).aestronglyMeasurable.mul hP'.aestronglyMeasurable)) hP'.norm
      (fun m => Eventually.of_forall fun z => ?_) ?_
    · rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (layerChi_nonneg hUm (epsSeq_pos m) _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (layerChi_le_one (epsSeq_pos m) _)
    · filter_upwards [ae_restrict_mem (hUm.prod measurableSet_Ioc)] with z hz
      simpa using (tendsto_layerChi hU hne hz.1).mul_const (profIntegrand a u k (posG ε) φ z)
  set K := Mφ * Real.sqrt Λ * Cχ / ε * (4 * Real.sqrt CP *
    Real.sqrt (∫⁻ r in Ioo t₀ t₁, ∫⁻ x in U,
      ENNReal.ofReal (euclideanSq (u.grad (x, r) - ψ.grad (x, r)))).toReal) with hK
  have hR : Tendsto (fun m : ℕ => K * Real.sqrt (∫⁻ z in U ×ˢ Ioc s t,
      ENNReal.ofReal (energyDensity a u z *
        (layerSet U (1 / ((m : ℝ) + 1))).indicator 1 z.1)).toReal) atTop (𝓝 0) := by
    have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (tendsto_lintegral_layer hU hne measurableSet_Ioc hq)
    have h2 := ((Real.continuous_sqrt.tendsto _).comp h1).const_mul K
    simpa using h2
  have hev : ∀ᶠ m : ℕ in atTop, 1 / ((m : ℝ) + 1) ≤ h₀ / 4 :=
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (ge_mem_nhds (by linarith))
  refine le_of_tendsto_of_tendsto hL hR (hev.mono fun m hm => ?_)
  have hh := epsSeq_pos m
  exact (renorm_layer_le hΛ hU hb hu hε hh hφ hφc hφ0 hs ht hst hφst).trans
    ((neg_le_abs _).trans (abs_integral_layerTerm_le hΛ hU hne hb ψ hFH hε hh hCP.le
      (fun f g hfg => hP f g hfg (4 * (1 / ((m : ℝ) + 1))) (by positivity) (by linarith))
      hCχ (hχb U hUm _ hh) (fun z => by simpa [Real.norm_eq_abs] using hMφ z) hsub hψk))

/-- **`∫∫ -(u - k)₊ ∂ₜφ + 1_{u > k} a∇u·∇φ ≤ 0`**: the limit `ε → 0` of `prof_integral_nonpos`. -/
theorem trunc_integral_nonpos (hd : 1 ≤ d) (hΛ : 1 ≤ Λ) (hUL : IsLipschitzDomain U)
    (hb : Bornology.IsBounded U) (ψ : PDE.ParH1Function U (Ioo t₀ t₁))
    (hu : IsParabolicSolution a U (Ioo t₀ t₁) u (fun _ => 0))
    (hFH : ∀ᵐ r ∂(volume.restrict (Ioo t₀ t₁)),
      H01 U (fun x => u.toFun (x, r) - ψ.toFun (x, r)) (fun x => u.grad (x, r) - ψ.grad (x, r)))
    {φ : Vec d × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (hφ0 : ∀ z, 0 ≤ φ z) {s t : ℝ} (hs : s ∈ Ioo t₀ t₁) (ht : t ∈ Ioo t₀ t₁) (hst : s < t)
    (hφst : ∀ z ∈ tsupport φ, z.2 ∈ Ioo s t)
    (hψk : ∀ z ∈ U ×ˢ Ioc s t, φ z ≠ 0 → ψ.toFun z ≤ k) :
    ∫ z in U ×ˢ Ioc s t, truncIntegrand a u k φ z ≤ 0 := by
  have hsub : Ioc s t ⊆ Ioo t₀ t₁ := fun τ hτ => ⟨hs.1.trans hτ.1, hτ.2.trans_lt ht.2⟩
  have := isFiniteMeasure_cyl (U := U) hb (s := s) (t := t)
  obtain ⟨Mt, hMt⟩ := exists_bound_parTimeDeriv hφ hφc
  have hpos := integrableOn_posPart_cyl (u := u) (k := k) hb hsub
  have hV := integrableOn_vecDot_flux (a := a) (u := u) hΛ hb hsub
    (continuous_parSpaceGrad_apply hφ) (exists_bound_parSpaceGrad hφ hφc)
  have hbound : IntegrableOn (fun z => Mt * max (u.toFun z - k) 0 +
      |PDE.vecDot (flux a u z) (PDE.parSpaceGrad φ z)|) (U ×ˢ Ioc s t) :=
    (hpos.const_mul Mt).add hV.abs
  have hlim : Tendsto (fun n : ℕ => ∫ z in U ×ˢ Ioc s t,
      profIntegrand a u k (posG (1 / ((n : ℝ) + 1))) φ z) atTop
      (𝓝 (∫ z in U ×ˢ Ioc s t, truncIntegrand a u k φ z)) := by
    refine tendsto_integral_of_dominated_convergence _
      (fun n => (integrableOn_profIntegrand hΛ hb (epsSeq_pos n) hφ hφc hsub).aestronglyMeasurable)
      hbound (fun n => Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z => ?_)
    · have h1 := abs_profile_posG_le (epsSeq_pos n) (u.toFun z - k)
      have h2 := abs_prof1_posG_le_one (epsSeq_pos n) (u.toFun z - k)
      have h3 : |PDE.parTimeDeriv φ z| ≤ Mt := by simpa [Real.norm_eq_abs] using hMt z
      have h4 := mul_le_mul h1 h3 (abs_nonneg _) (le_max_right _ _)
      have h5 := mul_le_of_le_one_left
        (abs_nonneg (PDE.vecDot (flux a u z) (PDE.parSpaceGrad φ z))) h2
      simp only [profIntegrand, Real.norm_eq_abs]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg, abs_mul, abs_mul]
      linarith
    · simp only [profIntegrand, truncIntegrand]
      exact (((tendsto_profile_posG _).mul_const _).neg).add
        ((tendsto_prof1_posG _).mul_const _)
  exact le_of_tendsto' hlim fun n => prof_integral_nonpos hd hΛ hUL hb ψ hu hFH (epsSeq_pos n)
    hφ hφc hφ0 hs ht hst hφst hψk

end Fixed2

/-! ## `w` is a weak subsolution and `m - w` a weak supersolution on `B_r(c) × (T - r², T]` -/

/-- A compact set with times in `(α, β)` has times in some `(s, t)`, `α < s < t < β`. -/
theorem exists_time_window {K : Set (Vec d × ℝ)} (hK : IsCompact K) {α β : ℝ} (hαβ : α < β)
    (hKt : ∀ z ∈ K, z.2 ∈ Ioo α β) :
    ∃ s t : ℝ, α < s ∧ s < t ∧ t < β ∧ ∀ z ∈ K, z.2 ∈ Ioo s t := by
  have hK' : IsCompact (Prod.snd '' K) := hK.image continuous_snd
  obtain ⟨δ, hδ, hthick⟩ := hK'.exists_thickening_subset_open isOpen_Ioo
    (by rintro _ ⟨z, hz, rfl⟩; exact hKt z hz)
  set η := min (δ / 2) ((β - α) / 3) with hη
  have hη0 : 0 < η := lt_min (by positivity) (by linarith)
  have hη1 : η ≤ δ / 2 := min_le_left _ _
  have hη2 : η ≤ (β - α) / 3 := min_le_right _ _
  refine ⟨α + η, β - η, by linarith, by linarith, by linarith, fun z hz => ?_⟩
  have hmem : ∀ e : ℝ, |e| < δ → z.2 + e ∈ Ioo α β := fun e he =>
    hthick (Metric.mem_thickening_iff.2 ⟨z.2, ⟨z, hz, rfl⟩, by
      rw [Real.dist_eq, add_sub_cancel_left]; exact he⟩)
  have h1 := hmem (-(δ / 2)) (by rw [abs_neg, abs_of_pos (by positivity)]; linarith)
  have h2 := hmem (δ / 2) (by rw [abs_of_pos (by positivity)]; linarith)
  exact ⟨by linarith [h1.1], by linarith [h2.2]⟩

theorem vecDot_matVecMul_smul (A : Mat d) (c : ℝ) (g v : Vec d) :
    PDE.vecDot (PDE.matVecMul A (c • g)) v = c * PDE.vecDot (PDE.matVecMul A g) v := by
  rw [vecDot_matVecMul_eq, vecDot_matVecMul_eq, Matrix.mulVec_smul]
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem vecDot_matVecMul_neg (A : Mat d) (g v : Vec d) :
    PDE.vecDot (PDE.matVecMul A (-g)) v = -PDE.vecDot (PDE.matVecMul A g) v := by
  rw [vecDot_matVecMul_eq, vecDot_matVecMul_eq, Matrix.mulVec_neg]
  simp only [dot, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

/-- The weak integrand of an element of `H¹_par(V × I)` against a test function is integrable
when `V × I` has finite measure. -/
theorem integrableOn_parWeakIntegrand_par (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ)
    {V : Set (Vec d)} {I J : Set ℝ} [IsFiniteMeasure (volume.restrict (V ×ˢ I))]
    (v : PDE.ParH1Function V I) (φ : PDE.ParTestFunction V J) :
    IntegrableOn (PDE.parWeakIntegrand (fun z : Vec d × ℝ => a z.1) v φ.toFun) (V ×ˢ I) :=
  integrableOn_parWeakIntegrand_of_hasCompactSupport (v.memL2.integrable one_le_two)
    (G := fun z => PDE.matVecMul (a z.1) (v.grad z))
    (fun i => (MaximumPrinciple.memLp_flux hΛ a v i).integrable one_le_two) φ.contDiff φ.hasCompactSupport

theorem truncIntegrand_eq_zero {U : Set (Vec d)} {t₀ t₁ : ℝ} (a : CoefficientField d Λ)
    (u : PDE.ParH1Function U (Ioo t₀ t₁)) (k : ℝ) {φ : Vec d × ℝ → ℝ} {z : Vec d × ℝ}
    (hz : z ∉ tsupport φ) : truncIntegrand a u k φ z = 0 := by
  simp [truncIntegrand, parTimeDeriv_eq_zero hz, parSpaceGrad_eq_zero hz, PDE.vecDot]

section Cylinder

variable {U : Set (Vec d)} {t₀ t₁ : ℝ} (ψ u : PDE.ParH1Function U (Ioo t₀ t₁)) (k : ℝ)
  {c : Vec d} {r T : ℝ}

theorem parWeakIntegrand_truncPar (hd : 1 ≤ d) (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ)
    (hUL : IsLipschitzDomain U) (hb : Bornology.IsBounded U)
    (hu : IsParabolicSolution a U (Ioo t₀ t₁) u (fun _ => 0))
    (hD : IsParabolicDirichletZero U t₀ t₁ (fun z => u.toFun z - ψ.toFun z)
      (fun z => u.grad z - ψ.grad z))
    (hr : 0 < r) (hT0 : t₀ ≤ T - r ^ 2) (hT1 : T < t₁)
    (hψk : ∀ z ∈ U ×ˢ Ioc (T - r ^ 2) T, z.1 ∈ ball c r → ψ.toFun z ≤ k)
    (φ : Vec d × ℝ → ℝ) (z : Vec d × ℝ) :
    PDE.parWeakIntegrand (fun z : Vec d × ℝ => a z.1)
      (truncPar ψ u k hd hΛ a hUL hb hu hD hr hT0 hT1 hψk) φ z =
      (U ×ˢ Ioo t₀ t₁).indicator (truncIntegrand a u k φ) z := by
  simp only [PDE.parWeakIntegrand, truncPar, truncExt, truncExtGrad]
  by_cases hz : z ∈ U ×ˢ Ioo t₀ t₁
  · rw [indicator_of_mem hz, indicator_of_mem hz, indicator_of_mem hz,
      vecDot_matVecMul_smul]
    rfl
  · rw [indicator_of_notMem hz, indicator_of_notMem hz, indicator_of_notMem hz]
    simp [PDE.vecDot, PDE.matVecMul]

/-- **`w = 1_U (u - k)₊` is a weak subsolution on `B_r(c) × (T - r², T]`** when `ψ ≤ k` on
`(B_r(c) ∩ U) × (T - r², T]`. -/
theorem truncPar_isParabolicWeakSubsolution (hd : 1 ≤ d) (hΛ : 1 ≤ Λ)
    (a : CoefficientField d Λ) (hUL : IsLipschitzDomain U) (hb : Bornology.IsBounded U)
    (hu : IsParabolicSolution a U (Ioo t₀ t₁) u (fun _ => 0))
    (hD : IsParabolicDirichletZero U t₀ t₁ (fun z => u.toFun z - ψ.toFun z)
      (fun z => u.grad z - ψ.grad z))
    (hr : 0 < r) (hT0 : t₀ ≤ T - r ^ 2) (hT1 : T < t₁)
    (hψk : ∀ z ∈ U ×ˢ Ioc (T - r ^ 2) T, z.1 ∈ ball c r → ψ.toFun z ≤ k) :
    PDE.IsParabolicWeakSubsolution (fun z : Vec d × ℝ => a z.1) (PDE.euclideanBall c r)
      (Ioc (T - r ^ 2) T) (truncPar ψ u k hd hΛ a hUL hb hu hD hr hT0 hT1 hψk) := by
  intro φ hφ0
  have hfin : IsFiniteMeasure (volume.restrict (PDE.euclideanBall c r ×ˢ Ioc (T - r ^ 2) T)) := by
    refine isFiniteMeasure_restrict.2 ?_
    rw [Measure.volume_eq_prod, Measure.prod_prod, ← ball_eq_euclideanBall c hr]
    exact ENNReal.mul_ne_top (volume_ball_ne_top' c r) (by simp)
  refine ⟨integrableOn_parWeakIntegrand_par hΛ a _ φ, ?_⟩
  have hφs : ∀ z ∈ tsupport φ.toFun, z ∈ ball c r ×ˢ Ioo (T - r ^ 2) T := fun z hz => by
    have h := φ.tsupport_subset hz
    rw [interior_Ioc, ← ball_eq_euclideanBall c hr] at h
    exact h
  have hr2 : T - r ^ 2 < T := by have := pow_pos hr 2; linarith
  obtain ⟨s, t, hs, hst, ht, hwin⟩ := exists_time_window φ.hasCompactSupport.isCompact hr2
    fun z hz => (hφs z hz).2
  have hsI : s ∈ Ioo t₀ t₁ := ⟨hT0.trans_lt hs, hst.trans (ht.trans hT1)⟩
  have htI : t ∈ Ioo t₀ t₁ := ⟨hT0.trans_lt (hs.trans hst), ht.trans hT1⟩
  have hUm := hUL.1.measurableSet
  have hnz : ∀ z, z ∉ tsupport φ.toFun → truncIntegrand a u k φ.toFun z = 0 :=
    fun z hz => truncIntegrand_eq_zero a u k hz
  have hψk' : ∀ z ∈ U ×ˢ Ioc s t, φ.toFun z ≠ 0 → ψ.toFun z ≤ k := fun z hz hφz => by
    have hzs := hφs z (subset_tsupport _ hφz)
    exact hψk z ⟨hz.1, hzs.2.1, hzs.2.2.le⟩ hzs.1
  have key := trunc_integral_nonpos hd hΛ hUL hb ψ hu hD.1 φ.contDiff φ.hasCompactSupport hφ0
    hsI htI hst hwin hψk'
  calc ∫ z in PDE.euclideanBall c r ×ˢ Ioc (T - r ^ 2) T,
        PDE.parWeakIntegrand (fun z : Vec d × ℝ => a z.1)
          (truncPar ψ u k hd hΛ a hUL hb hu hD hr hT0 hT1 hψk) φ.toFun z
      = ∫ z, (U ×ˢ Ioo t₀ t₁).indicator (truncIntegrand a u k φ.toFun) z := by
        simp only [parWeakIntegrand_truncPar]
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
        have hz' : z ∉ tsupport φ.toFun := fun h => hz (by
          have := hφs z h
          rw [← ball_eq_euclideanBall c hr]
          exact ⟨this.1, this.2.1, this.2.2.le⟩)
        by_cases hzU : z ∈ U ×ˢ Ioo t₀ t₁
        · rw [indicator_of_mem hzU, hnz z hz']
        · rw [indicator_of_notMem hzU]
    _ = ∫ z in U ×ˢ Ioo t₀ t₁, truncIntegrand a u k φ.toFun z :=
        integral_indicator (hUm.prod measurableSet_Ioo)
    _ = ∫ z in U ×ˢ Ioc s t, truncIntegrand a u k φ.toFun z :=
        setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (hUm.prod measurableSet_Ioo)
          (prod_mono subset_rfl fun τ hτ => ⟨hsI.1.trans hτ.1, hτ.2.trans_lt htI.2⟩)
          fun z hz => hnz z fun h => hz.2 ⟨hz.1.1, (hwin z h).1, (hwin z h).2.le⟩
    _ ≤ 0 := key

/-- **`m - w` is a weak supersolution when `w` is a weak subsolution** (coefficient fields of
`CoefficientField d Λ`, `V × I` of finite measure): the time term of `m` integrates to `0`. -/
theorem constSubPar_isParabolicWeakSupersolution (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ)
    {V : Set (Vec d)} {I : Set ℝ} (hV : IsOpen V) (hIm : MeasurableSet I)
    (hfin : volume (V ×ˢ I) ≠ ⊤) (hVfin : volume V ≠ ⊤) (m : ℝ) (w : PDE.ParH1Function V I)
    (hw : PDE.IsParabolicWeakSubsolution (fun z : Vec d × ℝ => a z.1) V I w) :
    PDE.IsParabolicWeakSupersolution (fun z : Vec d × ℝ => a z.1) V I
      (constSubPar hV hIm hfin hVfin m w) := by
  intro φ hφ0
  have : IsFiniteMeasure (volume.restrict (V ×ˢ I)) := isFiniteMeasure_restrict.2 hfin
  refine ⟨integrableOn_parWeakIntegrand_par hΛ a _ φ, ?_⟩
  obtain ⟨-, hsub⟩ := hw φ hφ0
  have hw' := integrableOn_parWeakIntegrand_par hΛ a w φ
  have hT : Integrable (PDE.parTimeDeriv φ.toFun) :=
    (continuous_parTimeDeriv φ.contDiff).integrable_of_hasCompactSupport
      ((φ.hasCompactSupport.fderiv (𝕜 := ℝ)).comp_left
        (g := fun L : Vec d × ℝ →L[ℝ] ℝ => L (0, 1)) (by simp))
  have hT0' : ∫ z in V ×ˢ I, PDE.parTimeDeriv φ.toFun z = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz =>
      parTimeDeriv_eq_zero fun h => hz (prod_mono subset_rfl interior_subset
        (φ.tsupport_subset h))]
    exact PDE.Parabolic.Chain.integral_parTimeDeriv_eq_zero φ.toFun φ.contDiff φ.hasCompactSupport
  have hmT : IntegrableOn (fun z => -(m * PDE.parTimeDeriv φ.toFun z)) (V ×ˢ I) :=
    (hT.integrableOn.const_mul m).neg
  have e : ∀ z, PDE.parWeakIntegrand (fun z : Vec d × ℝ => a z.1)
      (constSubPar hV hIm hfin hVfin m w) φ.toFun z =
      -(m * PDE.parTimeDeriv φ.toFun z) -
        PDE.parWeakIntegrand (fun z : Vec d × ℝ => a z.1) w φ.toFun z := fun z => by
    simp only [PDE.parWeakIntegrand, constSubPar]
    rw [vecDot_matVecMul_neg]
    ring
  rw [integral_congr_ae (Eventually.of_forall e), integral_sub hmT hw', integral_neg,
    integral_const_mul, hT0']
  linarith

/-- **`m - w` is a weak supersolution on `B_r(c) × (T - r², T]`**, `w = 1_U (u - k)₊`, when
`ψ ≤ k` on `(B_r(c) ∩ U) × (T - r², T]`: the input of the weak Harnack inequality. -/
theorem constSubPar_truncPar_isParabolicWeakSupersolution (hd : 1 ≤ d) (hΛ : 1 ≤ Λ)
    (a : CoefficientField d Λ) (hUL : IsLipschitzDomain U) (hb : Bornology.IsBounded U)
    (hu : IsParabolicSolution a U (Ioo t₀ t₁) u (fun _ => 0))
    (hD : IsParabolicDirichletZero U t₀ t₁ (fun z => u.toFun z - ψ.toFun z)
      (fun z => u.grad z - ψ.grad z))
    (hr : 0 < r) (hT0 : t₀ ≤ T - r ^ 2) (hT1 : T < t₁)
    (hψk : ∀ z ∈ U ×ˢ Ioc (T - r ^ 2) T, z.1 ∈ ball c r → ψ.toFun z ≤ k)
    (hV : IsOpen (PDE.euclideanBall c r)) (hIm : MeasurableSet (Ioc (T - r ^ 2) T))
    (hfin : volume (PDE.euclideanBall c r ×ˢ Ioc (T - r ^ 2) T) ≠ ⊤)
    (hVfin : volume (PDE.euclideanBall c r) ≠ ⊤) (m : ℝ) :
    PDE.IsParabolicWeakSupersolution (fun z : Vec d × ℝ => a z.1) (PDE.euclideanBall c r)
      (Ioc (T - r ^ 2) T) (constSubPar hV hIm hfin hVfin m
        (truncPar ψ u k hd hΛ a hUL hb hu hD hr hT0 hT1 hψk)) :=
  constSubPar_isParabolicWeakSupersolution hΛ a hV hIm hfin hVfin m _
    (truncPar_isParabolicWeakSubsolution ψ u k hd hΛ a hUL hb hu hD hr hT0 hT1 hψk)

end Cylinder

end E3

end QSH
