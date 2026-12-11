import QuantitativeStochasticHomogenization.Ch08.Sec06.Lemma825Energy
import EllipticRegularity.Parabolic.Cauchy.Lions.ClosedExistence
import EllipticRegularity.Parabolic.Cauchy.Weights.NashRestriction

/-!
# Lemma 8.25, (8.86): `Q` and `v` are energy solutions with data in `L²`

Armstrong–Kuusi–Mourrat, Section 8.6, (8.77)–(8.80) and (8.86) (AKM.txt 20958–20971). The
functions `Q` (8.77) and `v` (8.79) are Duhamel integrals against `P(t - s, x, ·)` with the data
* `P̄(s, · - y)` for `Q`,
* `∑_k (φ_{e_k} - (φ_{e_k} ∗ Φ(s, ·))(y)) ∂_kP̄(s, · - y)` for `v`.

Filled gap (as in `Lemma825Energy.lean`): both data are in `L²(ℝ^d)` (the Gaussian bounds of `P̄`
and `∇P̄`, and the linear growth of the corrector oscillation from (3.94), Lemma 8.23), so the
energy solution of the Cauchy problem on `[s, T]` with each datum exists
(`exists_cauchy_energy_solution`), and its slice at every `t ∈ (s, T]` is `Q(t, ·, s, y)`,
respectively `v(t, ·, s, y)`, almost everywhere (`cauchySolution_ae_eq_green` on `[s, t]`, after
restriction).
-/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## `L²` data with Gaussian bounds -/

/-- `gaussianDecay β s w ≤ s^{-d/2}`. -/
theorem gaussianDecay_le_rpow {β s : ℝ} (hβ : 0 ≤ β) (hs : 0 < s) (w : Vec d) :
    gaussianDecay β s w ≤ s ^ (-(d : ℝ) / 2) := by
  unfold gaussianDecay
  have h : Real.exp (-(β * euclideanSq w) / (4 * s)) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_div, neg_nonpos]
    exact div_nonneg (mul_nonneg hβ (EnergyE4.euclideanSq_nonneg' w)) (by linarith)
  calc s ^ (-(d : ℝ) / 2) * Real.exp (-(β * euclideanSq w) / (4 * s))
      ≤ s ^ (-(d : ℝ) / 2) * 1 := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hs.le _)
    _ = s ^ (-(d : ℝ) / 2) := mul_one _

/-- A function bounded a.e. by a Gaussian envelope `c gaussianDecay β s (· - y)`, `β > 0`, is in
`L²(ℝ^d)`. -/
theorem memLp_two_of_ae_abs_le_gaussianDecay {g : Vec d → ℝ}
    (hg : AEStronglyMeasurable g volume) {c β s : ℝ} (hβ : 0 < β) (hs : 0 < s) (y : Vec d)
    (hle : ∀ᵐ z, |g z| ≤ c * gaussianDecay β s (z - y)) : MemLp g 2 volume := by
  rw [memLp_two_iff_integrable_sq hg]
  have hG := (integrable_gaussianDecay (d := d) hβ hs).comp_sub_right y
  refine (hG.const_mul (c ^ 2 * s ^ (-(d : ℝ) / 2))).mono' (hg.pow 2) ?_
  filter_upwards [hle] with z hz
  have h0 : 0 ≤ gaussianDecay β s (z - y) := (gaussianDecay_pos hs _).le
  have h1 := gaussianDecay_le_rpow (d := d) hβ.le hs (z - y)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  calc g z ^ 2 = |g z| ^ 2 := (sq_abs _).symm
    _ ≤ (c * gaussianDecay β s (z - y)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hz 2
    _ = (c ^ 2 * gaussianDecay β s (z - y)) * gaussianDecay β s (z - y) := by ring
    _ ≤ (c ^ 2 * gaussianDecay β s (z - y)) * s ^ (-(d : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg (sq_nonneg c) h0)
    _ = c ^ 2 * s ^ (-(d : ℝ) / 2) * gaussianDecay β s (z - y) := by ring

/-- **The datum of `Q`**: `P̄(s, · - y) ∈ L²(ℝ^d)`. -/
theorem memLp_homogenizedHeatKernel_datum {Λ : ℝ} (hΛ : 0 < Λ) {aBar : Mat d}
    (hsymm : aBar.transpose = aBar) (haBar : HomogenizedMatrixBounds aBar Λ) {s : ℝ}
    (hs : 0 < s) (y : Vec d) :
    MemLp (fun z => homogenizedHeatKernel aBar s (z - y)) 2 volume := by
  have hα : Λ⁻¹ / 2 ∈ Ioo (0 : ℝ) Λ⁻¹ :=
    ⟨half_pos (inv_pos.2 hΛ), half_lt_self (inv_pos.2 hΛ)⟩
  obtain ⟨C, -, hC⟩ := exists_homogenizedHeatKernel_le_gaussianDecay (d := d) hα
  refine memLp_two_of_ae_abs_le_gaussianDecay (c := C) ?_ hα.1 hs y
    (Eventually.of_forall fun z => ?_)
  · exact ((contDiff_homogenizedHeatKernel aBar s).continuous.comp
      (continuous_id.sub continuous_const)).aestronglyMeasurable
  · obtain ⟨h0, h1⟩ := hC aBar hsymm haBar s hs (z - y)
    rw [abs_of_nonneg h0]
    exact h1

/-- The `k`-th datum of `v`: `(φ_{e_k} - (φ_{e_k} ∗ Φ(s, ·))(y)) ∂_kP̄(s, · - y)`. -/
def correctorDatum (aBar : Mat d) (φ : Vec d → Vec d → ℝ) (s : ℝ) (y : Vec d) (k : Fin d)
    (z : Vec d) : ℝ :=
  (φ (unitVector k) z - heatKernelConvolution s (φ (unitVector k)) y) *
    coordinateDerivative k (homogenizedHeatKernel aBar s) (z - y)

/-- **The data of `v` are in `L²(ℝ^d)`**: by the linear growth of the corrector oscillation
(`hasHeatAverage_and_ae_abs_sub_heatKernelConvolution_le`, from (3.94)), the bound
`√s |∂_kP̄(s, w)| ≤ C gaussianDecay α₀ s w` and the absorption of `1 + |w|/√s` by the envelope
(`one_add_mul_gaussianDecay_le`). -/
theorem memLp_correctorDatum {Λ : ℝ} (hΛ : 0 < Λ) {aBar : Mat d}
    (hsymm : aBar.transpose = aBar) (haBar : HomogenizedMatrixBounds aBar Λ)
    {φ : Vec d → Vec d → ℝ} {y : Vec d} {X θ K : ℝ} (hθ0 : 0 ≤ θ)
    (hosc : CorrectorOscillationAbove φ y X θ K) {s : ℝ} (hs : 0 < s) (hXs : X ≤ Real.sqrt s)
    (k : Fin d) : MemLp (correctorDatum aBar φ s y k) 2 volume := by
  set α₀ : ℝ := Λ⁻¹ / 2 with hα₀
  have hα : α₀ ∈ Ioo (0 : ℝ) Λ⁻¹ :=
    ⟨half_pos (inv_pos.2 hΛ), half_lt_self (inv_pos.2 hΛ)⟩
  obtain ⟨C, hC0, hC⟩ := exists_coordinateDerivative_homogenizedHeatKernel_le_gaussianDecay
    (d := d) hα
  obtain ⟨-, hgrowth⟩ := hasHeatAverage_and_ae_abs_sub_heatKernelConvolution_le hθ0 hosc hs hXs k
  set A : ℝ := 2 * |K| * (1 + correctorHeatAverageConst d) * Real.sqrt s ^ (1 - θ) with hA
  have hA0 : 0 ≤ A := by
    have := correctorHeatAverageConst_nonneg (d := d)
    rw [hA]
    positivity
  have hss : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
  have hε : 0 < α₀ / 8 := by linarith [hα.1]
  have hβ : 0 < α₀ - 4 * (α₀ / 8) := by linarith [hα.1]
  have hcont :
      Continuous (fun z => coordinateDerivative k (homogenizedHeatKernel aBar s) (z - y)) :=
    ((((contDiff_homogenizedHeatKernel aBar s).of_le le_top).continuous_fderiv
      one_ne_zero).clm_apply continuous_const).comp (continuous_id.sub continuous_const)
  refine memLp_two_of_ae_abs_le_gaussianDecay
    (c := A * (C / Real.sqrt s) * (1 + 1 / (4 * (α₀ / 8)))) ?_ hβ hs y ?_
  · exact ((aestronglyMeasurable_of_correctorOscillationAbove hosc k).sub
      aestronglyMeasurable_const).mul hcont.aestronglyMeasurable
  · filter_upwards [hgrowth] with z hz
    have hD : |coordinateDerivative k (homogenizedHeatKernel aBar s) (z - y)| ≤
        C / Real.sqrt s * gaussianDecay α₀ s (z - y) := by
      have h := hC aBar hsymm haBar s hs (z - y) k
      rw [div_mul_eq_mul_div, le_div_iff₀ hss]
      linarith
    have hab := one_add_mul_gaussianDecay_le (β := α₀) hε hs (z - y)
    have hG0 : 0 ≤ gaussianDecay α₀ s (z - y) := (gaussianDecay_pos hs _).le
    have hCs : 0 ≤ C / Real.sqrt s := div_nonneg hC0 hss.le
    have h1 : 0 ≤ 1 + euclideanNorm (z - y) / Real.sqrt s :=
      add_nonneg zero_le_one (div_nonneg (Real.sqrt_nonneg _) hss.le)
    unfold correctorDatum
    rw [abs_mul]
    calc |φ (unitVector k) z - heatKernelConvolution s (φ (unitVector k)) y| *
          |coordinateDerivative k (homogenizedHeatKernel aBar s) (z - y)|
        ≤ (A * (1 + euclideanNorm (z - y) / Real.sqrt s)) *
            (C / Real.sqrt s * gaussianDecay α₀ s (z - y)) :=
          mul_le_mul hz hD (abs_nonneg _) (mul_nonneg hA0 h1)
      _ = A * (C / Real.sqrt s) *
            ((1 + euclideanNorm (z - y) / Real.sqrt s) * gaussianDecay α₀ s (z - y)) := by ring
      _ ≤ A * (C / Real.sqrt s) *
            ((1 + 1 / (4 * (α₀ / 8))) * gaussianDecay (α₀ - 4 * (α₀ / 8)) s (z - y)) :=
          mul_le_mul_of_nonneg_left hab (mul_nonneg hA0 hCs)
      _ = A * (C / Real.sqrt s) * (1 + 1 / (4 * (α₀ / 8))) *
            gaussianDecay (α₀ - 4 * (α₀ / 8)) s (z - y) := by ring

/-! ## Restriction of the Green representation -/

section Green

variable {Λ : ℝ} {a : CoefficientField d Λ} {P : ℝ → Vec d → Vec d → ℝ}
  {DxP DyP : ℝ → Vec d → Vec d → Vec d}

/-- **Green representation at every time** (filled gap): the energy solution `U` on `[s, T]` with
datum `g ∈ L²` satisfies `U(t, x) = ∫ g(z) P(t - s, x, z) dz` for a.e. `x`, for every
`t ∈ (s, T]` (restriction to `[s, t]` and `cauchySolution_ae_eq_green`). -/
theorem cauchySolution_slice_ae_eq_green (hd : 0 < d) (hΛ : 0 < Λ)
    (hP : IsParabolicGreenFunction a P DxP DyP) {CA : ℝ → ℝ} (hNA : IsNashAronsonBounded Λ P CA)
    {s T : ℝ} {g : Vec d → ℝ} (hg : MemLp g 2 volume)
    {U : PDE.ParH1Function (univ : Set (Vec d)) (Icc s T)}
    (hU : PDE.IsCauchySolution (fun z : Vec d × ℝ => a z.1) s T g U) {t : ℝ} (hst : s < t)
    (htT : t ≤ T) :
    (fun x => U.toFun (x, t)) =ᵐ[volume] fun x => ∫ z, g z * P (t - s) x z := by
  have hsub : Icc s t ⊆ Icc s T := Icc_subset_Icc le_rfl htT
  have hr := PDE.Parabolic.Cauchy.Weights.cauchy_solution_restrict_closedInterval hsub U hU
  have hg0 : (fun x => U.toFun (x, s)) =ᵐ[volume] g := hU.2
  have hg' : MemLp (fun x => U.toFun (x, s)) 2 volume := hg.ae_eq hg0.symm
  have h := cauchySolution_ae_eq_green hd hΛ hP hNA hst hg' hr
  refine h.trans (Eventually.of_forall fun x => ?_)
  refine integral_congr_ae (hg0.mono fun z hz => ?_)
  show U.toFun (z, s) * P (t - s) x z = g z * P (t - s) x z
  rw [show U.toFun (z, s) = g z from hz]

/-- `P(τ, x, ·) ∈ L²(ℝ^d)` (symmetry (E.3) and `memLp_green_slice`). -/
theorem memLp_green_slice_snd (hd : 0 < d) (hP : IsParabolicGreenFunction a P DxP DyP) {τ : ℝ}
    (hτ : 0 < τ) (x : Vec d) : MemLp (fun z => P τ x z) 2 volume :=
  (memLp_green_slice hd hP hτ x).ae_eq (Eventually.of_forall fun z => (hP.symm τ hτ z x))

/-- **`Q` as an energy solution** ((8.77), filled gap): there is an energy solution `U` of the
Cauchy problem on `[s, T]` with datum `P̄(s, · - y)`, and `U(t, ·) = Q(t, ·, s, y)` a.e. for every
`t ∈ (s, T]`. -/
theorem exists_cauchySolution_greenInitialValueApprox (hd : 0 < d) (hΛ : 0 < Λ)
    (hP : IsParabolicGreenFunction a P DxP DyP) {CA : ℝ → ℝ} (hNA : IsNashAronsonBounded Λ P CA)
    {aBar : Mat d} (hsymm : aBar.transpose = aBar) (haBar : HomogenizedMatrixBounds aBar Λ)
    {s T : ℝ} (hs : 0 < s) (hsT : s < T) (y : Vec d) :
    ∃ U : PDE.ParH1Function (univ : Set (Vec d)) (Icc s T),
      PDE.IsCauchySolution (fun z : Vec d × ℝ => a z.1) s T
        (fun z => homogenizedHeatKernel aBar s (z - y)) U ∧
      ∀ t : ℝ, s < t → t ≤ T →
        (fun x => U.toFun (x, t)) =ᵐ[volume] fun x => greenInitialValueApprox aBar P t x s y := by
  have hg := memLp_homogenizedHeatKernel_datum hΛ hsymm haBar hs y
  obtain ⟨U, hU⟩ := PDE.Parabolic.Lions.exists_cauchy_energy_solution hsT
    (isParabolicCoeff_coefficientField a univ (Icc s T)) _ hg
  exact ⟨U, hU, fun t hst htT => cauchySolution_slice_ae_eq_green hd hΛ hP hNA hg hU hst htT⟩

/-- The datum of `v`: `∑_k (φ_{e_k} - (φ_{e_k} ∗ Φ(s, ·))(y)) ∂_kP̄(s, · - y)`. -/
def correctorInitialDatum (aBar : Mat d) (φ : Vec d → Vec d → ℝ) (s : ℝ) (y : Vec d)
    (z : Vec d) : ℝ :=
  ∑ k : Fin d, correctorDatum aBar φ s y k z

/-- `v(t, x, s, y) = ∫ (∑_k datum_k)(z) P(t - s, x, z) dz`: the sum of (8.79) taken under the
integral (each term is a product of two `L²` functions). -/
theorem greenCorrectorInitialError_eq_integral (hd : 0 < d)
    (hP : IsParabolicGreenFunction a P DxP DyP) {aBar : Mat d} {φ : Vec d → Vec d → ℝ}
    {s t : ℝ} {y : Vec d} (hst : s < t)
    (hdat : ∀ k, MemLp (correctorDatum aBar φ s y k) 2 volume) (x : Vec d) :
    greenCorrectorInitialError aBar φ P t x s y =
      ∫ z, correctorInitialDatum aBar φ s y z * P (t - s) x z := by
  have hP2 := memLp_green_slice_snd hd hP (sub_pos.2 hst) x
  have hint : ∀ k ∈ (Finset.univ : Finset (Fin d)),
      Integrable (fun z => correctorDatum aBar φ s y k z * P (t - s) x z) := fun k _ =>
    (hdat k).integrable_mul hP2
  show ∑ k, ∫ z, correctorDatum aBar φ s y k z * P (t - s) x z =
    ∫ z, (∑ k, correctorDatum aBar φ s y k z) * P (t - s) x z
  rw [← integral_finsetSum _ hint]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [Finset.sum_mul]

/-- **`v` as an energy solution** ((8.79), filled gap): under (3.94) at `y` above `X ≤ √s`, there is
an energy solution `U` of the Cauchy problem on `[s, T]` with datum
`∑_k (φ_{e_k} - (φ_{e_k} ∗ Φ(s, ·))(y)) ∂_kP̄(s, · - y)`, and `U(t, ·) = v(t, ·, s, y)` a.e. for
every `t ∈ (s, T]`. -/
theorem exists_cauchySolution_greenCorrectorInitialError (hd : 0 < d) (hΛ : 0 < Λ)
    (hP : IsParabolicGreenFunction a P DxP DyP) {CA : ℝ → ℝ} (hNA : IsNashAronsonBounded Λ P CA)
    {aBar : Mat d} (hsymm : aBar.transpose = aBar) (haBar : HomogenizedMatrixBounds aBar Λ)
    {φ : Vec d → Vec d → ℝ} {y : Vec d} {X θ K : ℝ} (hθ0 : 0 ≤ θ)
    (hosc : CorrectorOscillationAbove φ y X θ K) {s T : ℝ} (hs : 0 < s) (hXs : X ≤ Real.sqrt s)
    (hsT : s < T) :
    ∃ U : PDE.ParH1Function (univ : Set (Vec d)) (Icc s T),
      PDE.IsCauchySolution (fun z : Vec d × ℝ => a z.1) s T
        (correctorInitialDatum aBar φ s y) U ∧
      ∀ t : ℝ, s < t → t ≤ T →
        (fun x => U.toFun (x, t)) =ᵐ[volume]
          fun x => greenCorrectorInitialError aBar φ P t x s y := by
  have hdat := fun k => memLp_correctorDatum hΛ hsymm haBar hθ0 hosc hs hXs k
  have hg : MemLp (correctorInitialDatum aBar φ s y) 2 volume := by
    have h := memLp_finsetSum' (Finset.univ : Finset (Fin d)) fun k _ => hdat k
    refine h.ae_eq (Eventually.of_forall fun z => ?_)
    simp only [Finset.sum_apply, correctorInitialDatum]
  obtain ⟨U, hU⟩ := PDE.Parabolic.Lions.exists_cauchy_energy_solution hsT
    (isParabolicCoeff_coefficientField a univ (Icc s T)) _ hg
  refine ⟨U, hU, fun t hst htT => ?_⟩
  refine (cauchySolution_slice_ae_eq_green hd hΛ hP hNA hg hU hst htT).trans
    (Eventually.of_forall fun x => ?_)
  exact (greenCorrectorInitialError_eq_integral hd hP hst hdat x).symm

end Green

end QSH
