import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma416
import QuantitativeStochasticHomogenization.Ch03.Sec04.Lemma323
import QuantitativeStochasticHomogenization.Ch05.Sec03.CoarsenedCoefficientEstimatesLiouville
import QuantitativeStochasticHomogenization.Ch03.Sec04.Lemma316Liouville

/-!
# Lemma 4.17, Step 3: the identification of the slope (4.65)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 4.3, proof of Lemma 4.17, Step 3. Write `G_ξ = ξ + ∇φ_ξ` (`correctedField`),
`F(ξ) = -½ ξ·āξ - p·āξ + q·ξ` (`homogenizedJ1Objective`) and `ξ* = -p + ā⁻¹q`
(`homogenizedSlope`), the maximizer of `F`. Let `v ∈ A₁` be the maximizer of `J₁(Φ_{x,r}, p, q)`.
For every slope `L`,
`|L - ξ*|² ≤ Λ E[∫ Φ_{x,r} |∇v - G_L|²] + C (1 + |L|² + |p|² + |q|²) exp(-c r²)`
(`lemma_4_17_slope`); with `L = L_{x,r}(p, q)` and (4.62) this is (4.65).

The argument is that of the book, pathwise and then in expectation:

* almost surely, by (4.12), every `G_ξ` is the gradient of an element of `A₁`, so the functional
  of (4.8) at `G_{ξ*}` is at most `J₁`; by the second variation (4.19) at the element of `A₁` of
  gradient `G_L` and `a ≤ Λ`, `J₁` is at most the functional at `G_L` plus
  `(Λ/2) ∫ Φ_{x,r} |∇v - G_L|²` (`j1Functional_le_add_energy`);
* by Lemma 3.23 and the linearity `G_{t e} = t G_e` (`correctedField_smul_l417`), the expectation of
  the functional at `G_ξ` is within `2 C (|ξ|² + |p|² + |q|²) exp(-c r²)` of `F(ξ)`
  (`integral_j1Functional_correctedField_smul`);
* `F(ξ*) - F(L) = ½ (L - ξ*)·ā(L - ξ*) ≥ ½ |L - ξ*|²` (`homogenizedJ1Objective_eq`, `ā ≥ 1`).

Lemma 3.23 provides its own homogenization datum `S'`; the corrected fields of `S` and `S'` agree
almost everywhere, almost surely (uniqueness of corrector gradients, `Corrector.ae_grad_eq`), and
`S.homogenized = S'.homogenized` (both are `ā`).
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

open BaseExponent

section Slope

variable {P : Measure (CoefficientField d Λ)}

/-- Linearity of the corrected field in the slope: `G_{t e} = t G_e`. -/
theorem correctedField_smul_l417 (S : HomogenizationData P) (a : CoefficientField d Λ) (t : ℝ)
    (e y : Vec d) : correctedField S a (t • e) y = t • correctedField S a e y := by
  rw [← correctedAffineGrad_eq_correctedField, correctedAffineGrad_smul,
    correctedAffineGrad_eq_correctedField]

/-- Every vector is `t e` with `t ≥ 0` and `|e| = 1` (`d > 0`). -/
theorem exists_eq_smul_unit_l417 (hd : 0 < d) (ξ : Vec d) :
    ∃ (t : ℝ) (e : Vec d), euclideanNorm e = 1 ∧ ξ = t • e ∧ 0 ≤ t := by
  by_cases h : ξ = 0
  · exact ⟨0, unitVector ⟨0, hd⟩, euclideanNorm_unitVector_eq_one _, by rw [h, zero_smul],
      le_rfl⟩
  · have hpos : 0 < euclideanNorm ξ := by
      rw [euclideanNorm_eq_norm_toLp]
      exact norm_pos_iff.mpr (by simpa using h)
    refine ⟨euclideanNorm ξ, (euclideanNorm ξ)⁻¹ • ξ, ?_, (smul_inv_smul₀ hpos.ne' ξ).symm,
      hpos.le⟩
    rw [euclideanNorm_smul_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']

/-- The functional of (4.8) at `G_{t e}`, against a mask of mass one, is `F(t e)` corrected by the
averages of `½ G_e·aG_e - ½ e·Ae`, `aG_e - Ae` and `G_e - e`. -/
theorem j1Functional_correctedField_smul_eq (S : HomogenizationData P) (a : CoefficientField d Λ)
    {Φ : Vec d → ℝ} (hΦ : Integrable Φ) (hΦ1 : ∫ y, Φ y = 1) (A : Mat d) (p q e : Vec d) (t : ℝ)
    (h1 : Integrable fun y => Φ y • (correctedField S a e y - e))
    (h2 : Integrable fun y => Φ y • ((a y).mulVec (correctedField S a e y) - A.mulVec e))
    (h3 : Integrable fun y => Φ y * ((1 / 2) * dot (correctedField S a e y)
      ((a y).mulVec (correctedField S a e y)) - (1 / 2) * dot e (A.mulVec e))) :
    j1Functional a Φ p q (correctedField S a (t • e)) =
      homogenizedJ1Objective A p q (t • e) -
        t ^ 2 * (∫ y, Φ y * ((1 / 2) * dot (correctedField S a e y)
          ((a y).mulVec (correctedField S a e y)) - (1 / 2) * dot e (A.mulVec e))) -
        t * dot p (∫ y, Φ y • ((a y).mulVec (correctedField S a e y) - A.mulVec e)) +
        t * dot q (∫ y, Φ y • (correctedField S a e y - e)) := by
  have hpt : (fun y => Φ y * (-(1 / 2 : ℝ) * dot (correctedField S a (t • e) y)
        ((a y).mulVec (correctedField S a (t • e) y)) -
        dot p ((a y).mulVec (correctedField S a (t • e) y)) +
        dot q (correctedField S a (t • e) y))) =
      fun y => Φ y * homogenizedJ1Objective A p q (t • e) -
        t ^ 2 * (Φ y * ((1 / 2) * dot (correctedField S a e y)
          ((a y).mulVec (correctedField S a e y)) - (1 / 2) * dot e (A.mulVec e))) -
        t * dot p (Φ y • ((a y).mulVec (correctedField S a e y) - A.mulVec e)) +
        t * dot q (Φ y • (correctedField S a e y - e)) := by
    funext y
    simp only [homogenizedJ1Objective, correctedField_smul_l417, Matrix.mulVec_smul,
      dot_eq_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_sub, smul_eq_mul]
    ring
  have i0 : Integrable fun y => Φ y * homogenizedJ1Objective A p q (t • e) := hΦ.mul_const _
  have i3 : Integrable fun y => t ^ 2 * (Φ y * ((1 / 2) * dot (correctedField S a e y)
      ((a y).mulVec (correctedField S a e y)) - (1 / 2) * dot e (A.mulVec e))) :=
    h3.const_mul _
  have i2 : Integrable fun y =>
      t * dot p (Φ y • ((a y).mulVec (correctedField S a e y) - A.mulVec e)) :=
    (integrable_dot_left p h2).const_mul t
  have i1 : Integrable fun y => t * dot q (Φ y • (correctedField S a e y - e)) :=
    (integrable_dot_left q h1).const_mul t
  have i03 : Integrable fun y => Φ y * homogenizedJ1Objective A p q (t • e) -
      t ^ 2 * (Φ y * ((1 / 2) * dot (correctedField S a e y)
        ((a y).mulVec (correctedField S a e y)) - (1 / 2) * dot e (A.mulVec e))) := i0.sub i3
  have i032 : Integrable fun y => Φ y * homogenizedJ1Objective A p q (t • e) -
      t ^ 2 * (Φ y * ((1 / 2) * dot (correctedField S a e y)
        ((a y).mulVec (correctedField S a e y)) - (1 / 2) * dot e (A.mulVec e))) -
      t * dot p (Φ y • ((a y).mulVec (correctedField S a e y) - A.mulVec e)) := i03.sub i2
  unfold j1Functional
  rw [hpt, integral_add i032 i1, integral_sub i03 i2, integral_sub i0 i3, integral_mul_const, hΦ1, one_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, ← dot_integral p h2, ← dot_integral q h1]

/-- **The expectation of the functional at a deterministic slope** (Lemma 3.23 and linearity):
from the bounds (3.106)–(3.108) at the unit vector `e`, at error `ε`, the functional of (4.8) at
`G_{t e}` is integrable and its expectation is within `(t² + |t| (|p| + |q|)) ε` of `F(t e)`. -/
theorem integral_j1Functional_correctedField_smul [IsProbabilityMeasure P]
    (S : HomogenizationData P) (x : Vec d) {r : ℝ} (hr : 0 < r) (p q e : Vec d) (t : ℝ) {ε : ℝ}
    (hae : ∀ᵐ a ∂P, Integrable (fun y => heatKernel x r y • (correctedField S a e y - e)) ∧
      Integrable (fun y => heatKernel x r y •
        ((a y).mulVec (correctedField S a e y) - S.homogenized.mulVec e)) ∧
      Integrable (fun y => heatKernel x r y *
        ((1 / 2) * dot (correctedField S a e y) ((a y).mulVec (correctedField S a e y)) -
          (1 / 2) * dot e (S.homogenized.mulVec e))))
    (hi1 : Integrable (fun a => ∫ y, heatKernel x r y • (correctedField S a e y - e)) P)
    (hi2 : Integrable (fun a => ∫ y, heatKernel x r y •
      ((a y).mulVec (correctedField S a e y) - S.homogenized.mulVec e)) P)
    (hi3 : Integrable (fun a => ∫ y, heatKernel x r y *
      ((1 / 2) * dot (correctedField S a e y) ((a y).mulVec (correctedField S a e y)) -
        (1 / 2) * dot e (S.homogenized.mulVec e))) P)
    (hb1 : euclideanNorm (∫ a, (∫ y, heatKernel x r y • (correctedField S a e y - e)) ∂P) ≤ ε)
    (hb2 : euclideanNorm (∫ a, (∫ y, heatKernel x r y •
      ((a y).mulVec (correctedField S a e y) - S.homogenized.mulVec e)) ∂P) ≤ ε)
    (hb3 : |∫ a, (∫ y, heatKernel x r y *
      ((1 / 2) * dot (correctedField S a e y) ((a y).mulVec (correctedField S a e y)) -
        (1 / 2) * dot e (S.homogenized.mulVec e))) ∂P| ≤ ε) :
    Integrable (fun a => j1Functional a (heatKernel x r) p q (correctedField S a (t • e))) P ∧
    |(∫ a, j1Functional a (heatKernel x r) p q (correctedField S a (t • e)) ∂P) -
        homogenizedJ1Objective S.homogenized p q (t • e)| ≤
      (t ^ 2 + |t| * (euclideanNorm p + euclideanNorm q)) * ε := by
  set F := homogenizedJ1Objective S.homogenized p q (t • e) with hF
  have hJ : (fun a => j1Functional a (heatKernel x r) p q (correctedField S a (t • e))) =ᵐ[P]
      fun a => F -
        t ^ 2 * (∫ y, heatKernel x r y * ((1 / 2) * dot (correctedField S a e y)
          ((a y).mulVec (correctedField S a e y)) - (1 / 2) * dot e (S.homogenized.mulVec e))) -
        t * dot p (∫ y, heatKernel x r y •
          ((a y).mulVec (correctedField S a e y) - S.homogenized.mulVec e)) +
        t * dot q (∫ y, heatKernel x r y • (correctedField S a e y - e)) := by
    filter_upwards [hae] with a ha
    exact j1Functional_correctedField_smul_eq S a (integrable_heatKernel x hr)
      (integral_heatKernel x hr) _ p q e t ha.1 ha.2.1 ha.2.2
  set I1 : CoefficientField d Λ → Vec d :=
    fun a => ∫ y, heatKernel x r y • (correctedField S a e y - e) with hI1
  set I2 : CoefficientField d Λ → Vec d := fun a => ∫ y, heatKernel x r y •
    ((a y).mulVec (correctedField S a e y) - S.homogenized.mulVec e) with hI2
  set I3 : CoefficientField d Λ → ℝ := fun a => ∫ y, heatKernel x r y *
    ((1 / 2) * dot (correctedField S a e y) ((a y).mulVec (correctedField S a e y)) -
      (1 / 2) * dot e (S.homogenized.mulVec e)) with hI3
  have i0 : Integrable (fun _ : CoefficientField d Λ => F) P := integrable_const F
  have i3 : Integrable (fun a => t ^ 2 * I3 a) P := hi3.const_mul (t ^ 2)
  have i2 : Integrable (fun a => t * dot p (I2 a)) P := (integrable_dot_left p hi2).const_mul t
  have i1 : Integrable (fun a => t * dot q (I1 a)) P := (integrable_dot_left q hi1).const_mul t
  have i03 : Integrable (fun a => F - t ^ 2 * I3 a) P := i0.sub i3
  have i032 : Integrable (fun a => F - t ^ 2 * I3 a - t * dot p (I2 a)) P := i03.sub i2
  have i0321 : Integrable (fun a => F - t ^ 2 * I3 a - t * dot p (I2 a) + t * dot q (I1 a)) P :=
    i032.add i1
  refine ⟨i0321.congr hJ.symm, ?_⟩
  rw [integral_congr_ae hJ, integral_add i032 i1, integral_sub i03 i2, integral_sub i0 i3, integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_const_mul, integral_const_mul, ← dot_integral p hi2, ← dot_integral q hi1]
  set E1 := ∫ a, I1 a ∂P
  set E2 := ∫ a, I2 a ∂P
  set E3 := ∫ a, I3 a ∂P
  have hp0 := euclideanNorm_nonneg p
  have hq0 := euclideanNorm_nonneg q
  have k3 : |t ^ 2 * E3| ≤ t ^ 2 * ε := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg t)]
    exact mul_le_mul_of_nonneg_left hb3 (sq_nonneg t)
  have k2 : |t * dot p E2| ≤ |t| * (euclideanNorm p * ε) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      ((abs_dot_le p E2).trans (mul_le_mul_of_nonneg_left hb2 hp0)) (abs_nonneg t)
  have k1 : |t * dot q E1| ≤ |t| * (euclideanNorm q * ε) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      ((abs_dot_le q E1).trans (mul_le_mul_of_nonneg_left hb1 hq0)) (abs_nonneg t)
  obtain ⟨k3l, k3u⟩ := abs_le.mp k3
  obtain ⟨k2l, k2u⟩ := abs_le.mp k2
  obtain ⟨k1l, k1u⟩ := abs_le.mp k1
  rw [abs_le]
  constructor <;> linarith

/-- **The pathwise inequality** (second variation (4.19), `a ≤ Λ`, and (4.12)): if `v` maximizes
`J₁(Φ_{x,r}, p, q)`, then for all slopes `ξ`, `L`, the functional of (4.8) at `G_ξ` is at most the
functional at `G_L` plus `(Λ/2) ∫ Φ_{x,r} |∇v - G_L|²`. -/
theorem j1Functional_le_add_energy (S : HomogenizationData P) (a : CoefficientField d Λ)
    (hS : J1Structure S a) {x : Vec d} {r : ℝ} (hr : 0 < r) (hΨ : J1Mask S a (heatKernel x r))
    (hspan : GradientsOfA1AreCorrected S a) {p q : Vec d} {v : HarmonicA1 a}
    (hv : IsJ1Maximizer a (heatKernel x r) p q v) (ξ L : Vec d) :
    j1Functional a (heatKernel x r) p q (correctedField S a ξ) ≤
      j1Functional a (heatKernel x r) p q (correctedField S a L) +
        Λ / 2 * ∫ y, heatKernel x r y * euclideanNorm (v.grad y - correctedField S a L y) ^ 2 := by
  have h1 : j1Functional a (heatKernel x r) p q (correctedField S a ξ) ≤
      J1 a (heatKernel x r) p q :=
    j1Functional_correctedField_le_J1Heat S a hspan x hr p q ξ
  obtain ⟨w, hw⟩ := hS.exists_affine L
  have hwG : w.grad = correctedField S a L :=
    funext fun y => by rw [hw, correctedAffineGrad_eq_correctedField]
  obtain ⟨i1, -, e⟩ := hv.secondVariation hS hΨ w
  rw [hwG] at e i1
  -- the energy of `∇v - G_L`
  have hsq : ∀ y, euclideanNorm (v.grad y - correctedField S a L y) ^ 2 =
      euclideanSq (correctedField S a L y - v.grad y) := fun y => by
    rw [euclideanNorm_sq]
    simp only [euclideanSq, dot, Pi.sub_apply]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hvm : AEStronglyMeasurable v.grad volume :=
    (measurable_correctedAffineGrad S a (J1Slope S a (heatKernel x r) p q)).aestronglyMeasurable.congr
      (Filter.EventuallyEq.symm (hv.grad_ae_eq hS hΨ))
  have hGm : AEStronglyMeasurable (correctedField S a L) volume := by
    rw [← hwG, hw]
    exact (measurable_correctedAffineGrad S a L).aestronglyMeasurable
  have hΦm : AEStronglyMeasurable (heatKernel x r) volume :=
    (integrable_heatKernel x hr).aestronglyMeasurable
  have hc : Continuous fun u : Vec d => euclideanSq u := by
    unfold euclideanSq dot
    fun_prop
  have hgm : AEStronglyMeasurable
      (fun y => heatKernel x r y * euclideanNorm (v.grad y - correctedField S a L y) ^ 2) volume := by
    have e' : (fun y => heatKernel x r y * euclideanNorm (v.grad y - correctedField S a L y) ^ 2) =
        fun y => heatKernel x r y * euclideanSq (correctedField S a L y - v.grad y) :=
      funext fun y => by rw [hsq]
    rw [e']
    exact hΦm.mul (hc.comp_aestronglyMeasurable (hGm.sub hvm))
  have hle : ∀ y, heatKernel x r y * euclideanNorm (v.grad y - correctedField S a L y) ^ 2 ≤
      heatKernel x r y * dot (correctedField S a L y - v.grad y)
        ((a y).mulVec (correctedField S a L y - v.grad y)) := fun y => by
    rw [hsq]
    exact mul_le_mul_of_nonneg_left (a.elliptic y _).1 (heatKernel_nonneg x r y)
  have hg : Integrable
      (fun y => heatKernel x r y * euclideanNorm (v.grad y - correctedField S a L y) ^ 2) :=
    i1.mono' hgm (Filter.Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (heatKernel_nonneg x r y) (sq_nonneg _))]
      exact hle y)
  have hup : ∀ y, heatKernel x r y * dot (correctedField S a L y - v.grad y)
        ((a y).mulVec (correctedField S a L y - v.grad y)) ≤
      Λ * (heatKernel x r y * euclideanNorm (v.grad y - correctedField S a L y) ^ 2) :=
    fun y => by
      rw [hsq, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (a.elliptic y _).2 (heatKernel_nonneg x r y)
  have h2 := integral_mono i1 (hg.const_mul Λ) hup
  rw [integral_const_mul] at h2
  linarith

/-- **Lemma 4.17, Step 3** (4.65): the slope `L` of a corrected field close in `L²(Φ_{x,r})` to
`∇v(·, Φ_{x,r}, p, q)` is close to `ξ* = -p + ā⁻¹q`: `|L - ξ*|²` is at most `Λ` times the
expected energy of `∇v - G_L` against `Φ_{x,r}`, up to `C (1 + |L|² + |p|² + |q|²) exp(-c r²)`.
The constants are chosen before the law. -/
theorem lemma_4_17_slope (hd : 2 ≤ d) (hΛ : 1 < Λ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ (S : HomogenizationData P) (x : Vec d) (r : ℝ), 1 ≤ r → ∀ p q : Vec d,
      ∀ v : (a : CoefficientField d Λ) → HarmonicA1 a,
        (∀ᵐ a ∂P, IsJ1Maximizer a (heatKernel x r) p q (v a)) → ∀ L : Vec d,
        Integrable (fun a => ∫ y, heatKernel x r y *
          euclideanNorm ((v a).grad y - correctedField S a L y) ^ 2) P →
        euclideanSq (L - homogenizedSlope S.homogenized p q) ≤
          Λ * ∫ a, (∫ y, heatKernel x r y *
            euclideanNorm ((v a).grad y - correctedField S a L y) ^ 2) ∂P +
            C * (1 + euclideanSq L + euclideanSq p + euclideanSq q) * Real.exp (-(c * r ^ 2)) := by
  obtain ⟨c, C₀, hc, hC₀, h323⟩ := lemma_3_23 hd hΛ
  refine ⟨c, 16 * C₀, hc, by positivity, ?_⟩
  intro P hP S x r hr p q v hv L hint
  have : IsProbabilityMeasure P := hP.1
  have hΛ0 : 0 ≤ Λ := by linarith
  have hr0 : 0 < r := by linarith
  have hd0 : 0 < d := by omega
  obtain ⟨S', hS'⟩ := h323 P hP
  obtain ⟨ε, hε⟩ : ∃ ε, Real.exp (-(c * r ^ 2)) = ε := ⟨_, rfl⟩
  rw [hε]
  have hε0 : 0 ≤ ε := by
    rw [← hε]
    exact (Real.exp_pos _).le
  have hp0 := euclideanNorm_nonneg p
  have hq0 := euclideanNorm_nonneg q
  have hp2 : euclideanNorm p ^ 2 = euclideanSq p := euclideanNorm_sq p
  have hq2 : euclideanNorm q ^ 2 = euclideanSq q := euclideanNorm_sq q
  -- the expectation of the functional at every deterministic slope, for `S'`
  have hexp : ∀ ξ : Vec d,
      Integrable (fun a => j1Functional a (heatKernel x r) p q (correctedField S' a ξ)) P ∧
      |(∫ a, j1Functional a (heatKernel x r) p q (correctedField S' a ξ) ∂P) -
          homogenizedJ1Objective S'.homogenized p q ξ| ≤
        2 * C₀ * (euclideanSq ξ + euclideanSq p + euclideanSq q) * ε := by
    intro ξ
    obtain ⟨t, e, he, rfl, ht⟩ := exists_eq_smul_unit_l417 hd0 ξ
    obtain ⟨hae, hi1, hi2, hi3, hb1, hb2, hb3⟩ := hS' x r hr e he
    rw [hε] at hb1 hb2 hb3
    obtain ⟨hI, hB⟩ := integral_j1Functional_correctedField_smul S' x hr0 p q e t hae hi1 hi2 hi3
      hb1 hb2 hb3
    refine ⟨hI, hB.trans ?_⟩
    have he2 : euclideanSq e = 1 := by rw [← euclideanNorm_sq, he, one_pow]
    rw [euclideanSq_smul_eq_sq_mul, he2, mul_one, abs_of_nonneg ht]
    have hCε : 0 ≤ C₀ * ε := mul_nonneg hC₀.le hε0
    have k : t * (euclideanNorm p + euclideanNorm q) ≤
        t ^ 2 + (euclideanSq p + euclideanSq q) / 2 := by
      nlinarith [sq_nonneg (t - euclideanNorm p), sq_nonneg (t - euclideanNorm q)]
    have k' := mul_le_mul_of_nonneg_left k hCε
    have h1' := mul_nonneg hCε (add_nonneg (euclideanSq_nonneg p) (euclideanSq_nonneg q))
    have h2' := mul_nonneg hCε (sq_nonneg t)
    linarith
  -- `ā` does not depend on the datum
  have hA : S.homogenized = S'.homogenized := by
    rw [S.homogenized_eq_homogenizedMatrix hP hΛ0, S'.homogenized_eq_homogenizedMatrix hP hΛ0]
  -- `G_L` does not depend on the datum
  have hGL : ∀ᵐ a ∂P, correctedField S a L =ᵐ[volume] correctedField S' a L := by
    filter_upwards [Corrector.ae_grad_eq hd hΛ.le hP (S.linearize.corrector L)
      (S'.linearize.corrector L)] with a ha
    filter_upwards [ha] with y hy
    rw [correctedField_eq_linearize, correctedField_eq_linearize, hy]
  set Y : CoefficientField d Λ → ℝ := fun a => ∫ y, heatKernel x r y *
    euclideanNorm ((v a).grad y - correctedField S a L y) ^ 2 with hYdef
  have hY : ∀ᵐ a ∂P, Y a = ∫ y, heatKernel x r y *
      euclideanNorm ((v a).grad y - correctedField S' a L y) ^ 2 := by
    filter_upwards [hGL] with a ha
    refine integral_congr_ae ?_
    filter_upwards [ha] with y hy
    rw [hy]
  set ξs := homogenizedSlope S.homogenized p q with hξs
  -- the pathwise inequality, for `S'`
  have hpath : ∀ᵐ a ∂P, j1Functional a (heatKernel x r) p q (correctedField S' a ξs) ≤
      j1Functional a (heatKernel x r) p q (correctedField S' a L) + Λ / 2 * Y a := by
    filter_upwards [ae_j1Structure hd hΛ hP S', ae_j1Mask_heatKernel hd hΛ hP S',
      ae_gradientsOfA1AreCorrected_of_liouville firstOrderLiouville_printed hd hΛ hP S', hv, hY]
      with a h1 h2 h3 h4 h5
    rw [h5]
    exact j1Functional_le_add_energy S' a h1 hr0 (h2 x r hr0) h3 h4 ξs L
  obtain ⟨i1, b1⟩ := hexp ξs
  obtain ⟨i2, b2⟩ := hexp L
  have hmono : (∫ a, j1Functional a (heatKernel x r) p q (correctedField S' a ξs) ∂P) ≤
      ∫ a, (j1Functional a (heatKernel x r) p q (correctedField S' a L) + Λ / 2 * Y a) ∂P :=
    integral_mono_ae i1 (i2.add (hint.const_mul (Λ / 2))) hpath
  rw [integral_add i2 (hint.const_mul _), integral_const_mul] at hmono
  -- the strong concavity of `F`
  have hcoer : ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (S'.homogenized.mulVec ξ) :=
    fun ξ => (S'.homogenizedMatrixBounds hΛ0 ξ).1
  have hdet : IsUnit S'.homogenized.det := isUnit_det_of_coercive hcoer
  have hξs' : ξs = S'.homogenized⁻¹.mulVec q - p := by rw [hξs, homogenizedSlope, hA]
  have hF1 := homogenizedJ1Objective_eq S'.symmetric hdet p q ξs
  have hF2 := homogenizedJ1Objective_eq S'.symmetric hdet p q L
  rw [← hξs', sub_self, Matrix.mulVec_zero] at hF1
  rw [← hξs'] at hF2
  have hdot0 : dot (0 : Vec d) 0 = 0 := by simp [dot]
  rw [hdot0, mul_zero, sub_zero] at hF1
  have hLξ := hcoer (L - ξs)
  -- `|ξ*|² ≤ 2 |p|² + 2 |q|²`
  have hξs2 : euclideanSq ξs ≤ 2 * euclideanSq q + 2 * euclideanSq p := by
    have h := euclideanSq_add_le_two (S'.homogenized⁻¹.mulVec q) (-p)
    rw [← sub_eq_add_neg, ← hξs'] at h
    have hn := euclideanNorm_inv_mulVec_le hcoer q
    have hq1 : euclideanSq (S'.homogenized⁻¹.mulVec q) ≤ euclideanSq q := by
      rw [← euclideanNorm_sq, ← euclideanNorm_sq]
      exact pow_le_pow_left₀ (euclideanNorm_nonneg _) hn 2
    have hneg : euclideanSq (-p) = euclideanSq p := by
      simp only [euclideanSq, dot, Pi.neg_apply, neg_mul_neg]
    linarith
  obtain ⟨b1l, -⟩ := abs_le.mp b1
  obtain ⟨-, b2u⟩ := abs_le.mp b2
  have hCε : 0 ≤ C₀ * ε := mul_nonneg hC₀.le hε0
  have k1 := mul_le_mul_of_nonneg_left hξs2 hCε
  have k2 := mul_nonneg hCε (euclideanSq_nonneg L)
  have k3 := mul_nonneg hCε (euclideanSq_nonneg p)
  have k4 := mul_nonneg hCε (euclideanSq_nonneg q)
  linarith

end Slope

end QSH
