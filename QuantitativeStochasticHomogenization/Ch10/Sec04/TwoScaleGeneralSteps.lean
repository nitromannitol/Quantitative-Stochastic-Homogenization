import QuantitativeStochasticHomogenization.Ch01.Sec05.TwoScaleConstants
import QuantitativeStochasticHomogenization.Ch10.Sec04.TwoScaleGeneralIdentity

/-!
# Steps 2–4 of the proof of Theorem 1.17 for a general (nonsymmetric) field

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 1.5, Steps 2, 3 and 4 of the proof of Theorem 1.17 and the boundary layer term (1.63), for
`b : GeneralCoefficientField d Λ` (`|ξ|² ≤ ξ·b(x)ξ`, `|b(x)ξ| ≤ Λ|ξ|`), as needed in Section 10.4.
The proofs are those of `TwoScaleSteps` and `TwoScaleConstants`; the symmetry of the field entered
only through the bound `|b(x)ξ| ≤ Λ|ξ|`, which is now part of the definition.

* `generalStepOneConstant`: the constant `K₁` of (1.64) for `b`.
* `vectorRms_mulVec_general_le`: `‖b h‖_{L̲²(U)} ≤ Λ ‖h‖_{L̲²(U)}`.
* `vectorHat_flux_general_le`: the bound of `‖b(·)∇u^ε - A∇u‖_{Ĥ̲⁻¹(U)}` in Step 4.
* `exists_twoScale_steps_general`: Steps 2–4 for fixed data. The energy estimate of Lemma C.8, which
  the original takes from `lemma_C_8_energy` (symmetric fields only), enters as the hypothesis `hE`,
  of exactly the form of the conclusion of `lemma_C_8_energy` for a general field.
* `l2_boundaryLayer_general_le`: the boundary layer term (1.63). The constant matrix `A` is required
  only to satisfy `|Aξ| ≤ Λ|ξ|`, in place of the three hypotheses (symmetric, `0 ≤ ξ·Aξ ≤ Λ|ξ|²`)
  of the original, which a nonsymmetric homogenized matrix does not satisfy.

The lemmas of `TwoScaleSteps` that do not mention the field (`l2_sum_le`,
`hatNegativeSobolevNorm_finsetSum_le`, `scalarRms_apply_le_vectorRms`, `scalarRms_eq_inv_mul_l2`,
`hatNegativeSobolevNorm_le_rms'`, `scalarRms_le_of_setIntegral_sq_le`, `vectorHat_grad_le`) are reused.
-/

open MeasureTheory Filter Set
open scoped Topology ENNReal

noncomputable section

namespace QSH

namespace TwoScale

variable {d : ℕ} {Λ : ℝ}

/-- The constant `K₁` of (1.64) for a general field, see `abs_integral_twoScaleGrad_general_le`. -/
def generalStepOneConstant (U V : Set (Vec d)) (b : GeneralCoefficientField d Λ) (A : Mat d)
    (η : Vec d → ℝ) (g : Vec d → Vec d) (G Φ : Fin d → Vec d → ℝ) (M : ℝ)
    (N : Fin d → Fin d → ℝ) : ℝ :=
  ∑ k, l2 U (fun x => ((1 - η x) • ((b x).mulVec (g x) - A.mulVec (g x))) k) +
    ∑ j, ∑ k, l2 U (fun x => (b x).mulVec (Φ j x • gradient (G j) x) k) +
    (volume V).toReal ^ (1 / 2 : ℝ) * ((1 + d) * M) * ∑ j, ∑ i, N j i

/-- `‖b h‖_{L̲²(U)} ≤ Λ ‖h‖_{L̲²(U)}` for a general field. -/
theorem vectorRms_mulVec_general_le {U : Set (Vec d)} (hΛ : 0 ≤ Λ) (b : GeneralCoefficientField d Λ)
    {h : Vec d → Vec d} (hh : ∀ i, MemLp (fun x => h x i) 2 (volume.restrict U))
    (hUt : volume U ≠ ⊤) :
    vectorRms volume U (fun x => (b x).mulVec (h x)) ≤ Λ * vectorRms volume U h := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUt
  have hpt : ∀ x, euclideanSq ((b x).mulVec (h x)) ≤ Λ ^ 2 * euclideanSq (h x) := fun x =>
    b.euclideanSq_mulVec_le x (h x)
  have hint : ∀ {Q : Vec d → Vec d}, (∀ i, MemLp (fun x => Q x i) 2 (volume.restrict U)) →
      Integrable (fun x => euclideanSq (Q x)) (volume.restrict U) := fun {Q} hQ => by
    have h' : Integrable (fun x => ∑ i, Q x i ^ 2) (volume.restrict U) :=
      integrable_finsetSum _ fun i _ => (hQ i).integrable_sq
    refine h'.congr (Eventually.of_forall fun x => ?_)
    simp [euclideanSq, dot, sq]
  have hbh : ∀ i, MemLp (fun x => (b x).mulVec (h x) i) 2 (volume.restrict U) := fun i =>
    memLp_generalCoefficient_mulVec_apply b (memLp_pi_iff.2 hh) i
  unfold vectorRms
  rw [show Λ * Real.sqrt (⨍ x in U, euclideanSq (h x) ∂volume) =
      Real.sqrt (Λ ^ 2 * ⨍ x in U, euclideanSq (h x) ∂volume) by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hΛ]]
  refine Real.sqrt_le_sqrt ?_
  calc ⨍ x in U, euclideanSq ((b x).mulVec (h x)) ∂volume
      = (volume.real U)⁻¹ * ∫ x in U, euclideanSq ((b x).mulVec (h x)) := by
        rw [setAverage_eq, smul_eq_mul]
    _ ≤ (volume.real U)⁻¹ * ∫ x in U, Λ ^ 2 * euclideanSq (h x) :=
        mul_le_mul_of_nonneg_left (setIntegral_mono (hint hbh) ((hint hh).const_mul _) hpt)
          (inv_nonneg.2 measureReal_nonneg)
    _ = Λ ^ 2 * ⨍ x in U, euclideanSq (h x) ∂volume := by
        rw [integral_const_mul, setAverage_eq, smul_eq_mul]; ring

variable {U : Set (Vec d)}

/-- The bound of `‖b(·)∇u^ε - A∇u‖_{Ĥ̲⁻¹(U)}` in Step 4, for a general field. -/
theorem vectorHat_flux_general_le (hΛ : 1 ≤ Λ) (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    (hU0 : volume U ≠ 0) {V : Set (Vec d)} (hUV : U ⊆ V) (hV1 : 1 ≤ (volume V).toReal)
    (hVt : volume V ≠ ⊤) {b : GeneralCoefficientField d Λ} {A : Mat d} {η : Vec d → ℝ}
    {g gε h : Vec d → Vec d} {G Φ : Fin d → Vec d → ℝ} {DΦ : Fin d → Vec d → Vec d}
    (hg : ∀ i, MemLp (fun x => g x i) 2 (volume.restrict U))
    (hh : ∀ i, MemLp (fun x => h x i) 2 (volume.restrict U))
    (hη : Continuous η) (hη01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1)
    (hG : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (G j)) (hGc : ∀ j, HasCompactSupport (G j))
    (hGU : ∀ j, tsupport (G j) ⊆ U)
    (hGη : ∀ᵐ x ∂(volume.restrict U), (fun j => G j x) = η x • g x)
    (hΦ : ∀ j, MemLp (Φ j) 2 (volume.restrict U))
    (hDΦ : ∀ j i, MemLp (fun x => DΦ j x i) 2 (volume.restrict U))
    (hhw : ∀ x, h x = gε x - twoScaleGrad g G Φ DΦ x)
    {M : ℝ} (hM : 0 ≤ M) (hM0 : ∀ j x, |G j x| ≤ M)
    (hM1 : ∀ j i x, |coordinateDerivative i (G j) x| ≤ M)
    {N : Fin d → Fin d → ℝ} (hN0 : ∀ j i, 0 ≤ N j i)
    (hN : ∀ j i, negativeSobolevOneNorm 2 V
      (fun x => ((b x).mulVec (unitVector j + DΦ j x) - A.mulVec (unitVector j)) i) 0 ≤
        ENNReal.ofReal (N j i))
    {Y : ℝ} (hY : vectorRms volume U h ≤ Y) :
    vectorHatNegativeSobolevNorm U (fun x => (b x).mulVec (gε x) - A.mulVec (g x)) ≤
      ENNReal.ofReal (d * (volume U).toReal ^ ((1 : ℝ) / d) * (Λ * Y) +
        (volume U).toReal ^ ((1 : ℝ) / d) * ((volume U).toReal ^ (1 / 2 : ℝ))⁻¹ *
          (∑ k, l2 U (fun x => ((1 - η x) • ((b x).mulVec (g x) - A.mulVec (g x))) k) +
            ∑ j, ∑ k, l2 U (fun x => (b x).mulVec (Φ j x • gradient (G j) x) k)) +
        ((volume U).toReal ^ (1 / 2 : ℝ))⁻¹ * ((volume V).toReal ^ (1 / 2 : ℝ) *
          (M * ∑ j, ∑ i, N j i)) * ((1 + d) * (volume U).toReal ^ ((1 : ℝ) / d) + d)) := by
  have hUt : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUt
  have hΛ0 : 0 ≤ Λ := by linarith
  have hY0 : 0 ≤ Y := (Real.sqrt_nonneg _).trans hY
  set R := (volume U).toReal ^ ((1 : ℝ) / d) with hR
  set s := (volume U).toReal ^ (1 / 2 : ℝ) with hs
  have hR0 : 0 ≤ R := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hs0 : 0 ≤ s⁻¹ := inv_nonneg.2 (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  have hV0 : 0 ≤ (volume V).toReal ^ (1 / 2 : ℝ) := Real.rpow_nonneg ENNReal.toReal_nonneg _
  -- the memberships
  have hbM : ∀ {Q : Vec d → Vec d}, (∀ i, MemLp (fun x => Q x i) 2 (volume.restrict U)) →
      ∀ i, MemLp (fun x => (b x).mulVec (Q x) i) 2 (volume.restrict U) := fun hQ i =>
    memLp_generalCoefficient_mulVec_apply b (memLp_pi_iff.2 hQ) i
  have hDe : ∀ j i, MemLp (fun x => (unitVector j + DΦ j x) i) 2 (volume.restrict U) :=
    fun j i => (memLp_const (unitVector (d := d) j i)).add (hDΦ j i)
  have hF : ∀ j i, MemLp (fun x => ((b x).mulVec (unitVector j + DΦ j x) -
      A.mulVec (unitVector j)) i) 2 (volume.restrict U) := fun j i =>
    (hbM (hDe j) i).sub (memLp_const _)
  have hΦG : ∀ j i, MemLp (fun x => (Φ j x • gradient (G j) x) i) 2 (volume.restrict U) :=
    fun j i => by
      have h := memLp_continuous_mul (continuous_gradient_apply (hG j) i)
        (hasCompactSupport_gradient_apply (hGc j) i) (hΦ j)
      refine h.ae_eq (Eventually.of_forall fun x => ?_)
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
  have hΨ1 : ∀ k, MemLp (fun x => ((1 - η x) • ((b x).mulVec (g x) - A.mulVec (g x))) k) 2
      (volume.restrict U) := fun k => by
    have h1 : MemLp (fun x => 1 - η x) ⊤ (volume.restrict U) :=
      memLp_top_of_bound (continuous_const.sub hη).aestronglyMeasurable 1
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hη01 x])
    have h2 := MemLp.mul (r := 2) h1 ((hbM hg k).sub (memLp_const_mulVec A hg k))
    refine h2.ae_eq (Eventually.of_forall fun x => ?_)
    simp only [Pi.smul_apply, smul_eq_mul, Pi.mul_apply, Pi.sub_apply]
  have hGF : ∀ j k, MemLp (fun x => G j x * ((b x).mulVec (unitVector j + DΦ j x) -
      A.mulVec (unitVector j)) k) 2 (volume.restrict U) := fun j k =>
    memLp_continuous_mul (hG j).continuous (hGc j) (hF j k)
  have hT4 : ∀ j k, 0 ≤ s⁻¹ * ((volume V).toReal ^ (1 / 2 : ℝ) * N j k) *
      ((M + d * M) * R + d * M) := fun j k =>
    mul_nonneg (mul_nonneg hs0 (mul_nonneg hV0 (hN0 j k)))
      (add_nonneg (mul_nonneg (add_nonneg hM (mul_nonneg (Nat.cast_nonneg d) hM)) hR0)
        (mul_nonneg (Nat.cast_nonneg d) hM))
  -- the decomposition of the flux
  have hdec : ∀ k, (fun x => ((b x).mulVec (gε x) - A.mulVec (g x)) k) =ᵐ[volume.restrict U]
      fun x => ((b x).mulVec (h x) k + ((1 - η x) • ((b x).mulVec (g x) - A.mulVec (g x))) k) +
        ∑ j, (b x).mulVec (Φ j x • gradient (G j) x) k +
        ∑ j, G j x * ((b x).mulVec (unitVector j + DΦ j x) - A.mulVec (unitVector j)) k := by
    intro k
    filter_upwards [hGη] with x hx
    have key := mulVec_twoScaleGrad_eq (b x) A (g x) (η x) (fun j => G j x) (fun j => Φ j x)
      (fun j => DΦ j x) (fun j => gradient (G j) x) hx
    have e1 : (b x).mulVec (gε x) = (b x).mulVec (h x) + (b x).mulVec (twoScaleGrad g G Φ DΦ x) := by
      rw [hhw x, Matrix.mulVec_sub, sub_add_cancel]
    rw [e1, twoScaleGrad, key]
    simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    ring
  -- the bound of each component
  have hk : ∀ k, hatNegativeSobolevNorm U (fun x => ((b x).mulVec (gε x) - A.mulVec (g x)) k) ≤
      ENNReal.ofReal (R * (Λ * Y) + R * s⁻¹ * l2 U (fun x =>
        ((1 - η x) • ((b x).mulVec (g x) - A.mulVec (g x))) k) +
        ∑ j, R * s⁻¹ * l2 U (fun x => (b x).mulVec (Φ j x • gradient (G j) x) k) +
        ∑ j, s⁻¹ * ((volume V).toReal ^ (1 / 2 : ℝ) * N j k) *
          ((M + d * M) * R + d * M)) := by
    intro k
    rw [hatNegativeSobolevNorm_congr_ae (hdec k)]
    have m1 : MemLp (fun x => (b x).mulVec (h x) k +
        ((1 - η x) • ((b x).mulVec (g x) - A.mulVec (g x))) k) 2 (volume.restrict U) :=
      (hbM hh k).add (hΨ1 k)
    have m2 : MemLp (fun x => ∑ j, (b x).mulVec (Φ j x • gradient (G j) x) k) 2
        (volume.restrict U) := memLp_finsetSum _ fun j _ => hbM (hΦG j) k
    have m3 : MemLp (fun x => ∑ j, G j x * ((b x).mulVec (unitVector j + DΦ j x) -
        A.mulVec (unitVector j)) k) 2 (volume.restrict U) := memLp_finsetSum _ fun j _ => hGF j k
    refine (hatNegativeSobolevNorm_add_le (m1.add m2) m3).trans ?_
    refine (add_le_add (hatNegativeSobolevNorm_add_le m1 m2) le_rfl).trans ?_
    refine (add_le_add (add_le_add (hatNegativeSobolevNorm_add_le (hbM hh k) (hΨ1 k))
      (hatNegativeSobolevNorm_finsetSum_le _ fun j _ => hbM (hΦG j) k))
      (hatNegativeSobolevNorm_finsetSum_le _ fun j _ => hGF j k)).trans ?_
    have b1 : hatNegativeSobolevNorm U (fun x => (b x).mulVec (h x) k) ≤
        ENNReal.ofReal (R * (Λ * Y)) :=
      hatNegativeSobolevNorm_le_rms' hU0 hUt (hbM hh k)
        ((scalarRms_apply_le_vectorRms hUt hU0 (hbM hh) k).trans
          ((vectorRms_mulVec_general_le hΛ0 b hh hUt).trans (mul_le_mul_of_nonneg_left hY hΛ0)))
    have b2 : hatNegativeSobolevNorm U (fun x =>
        ((1 - η x) • ((b x).mulVec (g x) - A.mulVec (g x))) k) ≤
        ENNReal.ofReal (R * s⁻¹ * l2 U (fun x =>
          ((1 - η x) • ((b x).mulVec (g x) - A.mulVec (g x))) k)) := by
      rw [mul_assoc]
      exact hatNegativeSobolevNorm_le_rms' hU0 hUt (hΨ1 k)
        (scalarRms_eq_inv_mul_l2 hUt hU0 (hΨ1 k)).le
    have b3 : ∀ j, hatNegativeSobolevNorm U (fun x => (b x).mulVec (Φ j x • gradient (G j) x) k)
        ≤ ENNReal.ofReal (R * s⁻¹ * l2 U (fun x => (b x).mulVec (Φ j x • gradient (G j) x) k)) :=
      fun j => by
        rw [mul_assoc]
        exact hatNegativeSobolevNorm_le_rms' hU0 hUt (hbM (hΦG j) k)
          (scalarRms_eq_inv_mul_l2 hUt hU0 (hbM (hΦG j) k)).le
    have b4 : ∀ j, hatNegativeSobolevNorm U (fun x => G j x *
        ((b x).mulVec (unitVector j + DΦ j x) - A.mulVec (unitVector j)) k) ≤
        ENNReal.ofReal (s⁻¹ * ((volume V).toReal ^ (1 / 2 : ℝ) * N j k) *
          ((M + d * M) * R + d * M)) := fun j =>
      hatNegativeSobolevNorm_mul_le hUo hUb hUV hV1 hVt (hG j) (hGc j) (hGU j) hM hM (hM0 j)
        (fun i x => hM1 j i x) (hF j k) (hN0 j k) (hN j k)
    have hl : ∀ f : Vec d → ℝ, 0 ≤ l2 U f := l2_nonneg U
    have p1 : 0 ≤ R * (Λ * Y) := mul_nonneg hR0 (mul_nonneg hΛ0 hY0)
    have p2 := mul_nonneg (mul_nonneg hR0 hs0) (hl (fun x =>
      ((1 - η x) • ((b x).mulVec (g x) - A.mulVec (g x))) k))
    have p3 : 0 ≤ ∑ j, R * s⁻¹ * l2 U (fun x => (b x).mulVec (Φ j x • gradient (G j) x) k) :=
      Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg hR0 hs0) (hl _)
    rw [ENNReal.ofReal_add (add_nonneg (add_nonneg p1 p2) p3)
        (Finset.sum_nonneg fun j _ => hT4 j k),
      ENNReal.ofReal_add (add_nonneg p1 p2) p3, ENNReal.ofReal_add p1 p2,
      ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg (mul_nonneg hR0 hs0) (hl _)),
      ENNReal.ofReal_sum_of_nonneg (fun j _ => hT4 j k)]
    exact add_le_add (add_le_add (add_le_add b1 b2) (Finset.sum_le_sum fun j _ => b3 j))
      (Finset.sum_le_sum fun j _ => b4 j)
  unfold vectorHatNegativeSobolevNorm
  refine (Finset.sum_le_sum fun k _ => hk k).trans ?_
  have hl : ∀ f : Vec d → ℝ, 0 ≤ l2 U f := l2_nonneg U
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => by
    refine add_nonneg (add_nonneg (add_nonneg (mul_nonneg hR0 (mul_nonneg hΛ0 hY0))
      (mul_nonneg (mul_nonneg hR0 hs0) (hl _)))
      (Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg hR0 hs0) (hl _)))
      (Finset.sum_nonneg fun j _ => hT4 j k)]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [Finset.sum_comm (f := fun k j => R * s⁻¹ * l2 U (fun x =>
      (b x).mulVec (Φ j x • gradient (G j) x) k)),
    Finset.sum_comm (f := fun k j => s⁻¹ * ((volume V).toReal ^ (1 / 2 : ℝ) * N j k) *
      ((M + d * M) * R + d * M))]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  have hNs : 0 ≤ ∑ j, ∑ i, N j i := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ =>
    hN0 j i
  have e : (M + d * M) * R + d * M = M * ((1 + d) * R + d) := by ring
  rw [e]
  have : s⁻¹ * ((volume V).toReal ^ (1 / 2 : ℝ) * ∑ j, ∑ i, N j i) * (M * ((1 + d) * R + d)) =
      s⁻¹ * ((volume V).toReal ^ (1 / 2 : ℝ) * (M * ∑ j, ∑ i, N j i)) * ((1 + d) * R + d) := by
    ring
  linarith

theorem generalStepOneConstant_nonneg (U V : Set (Vec d)) (b : GeneralCoefficientField d Λ) (A : Mat d)
    (η : Vec d → ℝ) (g : Vec d → Vec d) (G Φ : Fin d → Vec d → ℝ) {M : ℝ} (hM : 0 ≤ M)
    {N : Fin d → Fin d → ℝ} (hN0 : ∀ j i, 0 ≤ N j i) :
    0 ≤ generalStepOneConstant U V b A η g G Φ M N := by
  unfold generalStepOneConstant
  refine add_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => l2_nonneg _ _)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => l2_nonneg _ _))
    (mul_nonneg (mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) (by positivity))
      (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => hN0 j i))

/-- **Steps 2–4 of the proof of Theorem 1.17** for fixed data and a general field, given the
energy estimate `hE` of Lemma C.8 for general fields. -/
theorem exists_twoScale_steps_general [NeZero d] (hΛ : 1 ≤ Λ) (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (hU0 : volume U ≠ 0) (hUcube : U ⊆ cube 0 1)
    (hE : ∃ C : ℝ, 0 < C ∧ ∀ (a : GeneralCoefficientField d Λ) (u : Vec d → ℝ) (g : Vec d → Vec d)
      (f : Vec d → ℝ) (F : Vec d → Vec d), H01 U u g →
      MemLp f 2 (volume.restrict U) →
      (∀ i, MemLp (fun x => F x i) 2 (volume.restrict U)) →
      HasWeakDivergence U (fun x => (a x).mulVec (g x) + F x) (fun x => -f x) →
      ENNReal.ofReal (vectorRms volume U g) ≤
        ENNReal.ofReal C * negativeSobolevOneNorm 2 U f F) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (V : Set (Vec d)), U ⊆ V → 1 ≤ (volume V).toReal → volume V ≠ ⊤ →
      ∀ (b : GeneralCoefficientField d Λ) (A : Mat d),
      ∀ (u uε η : Vec d → ℝ) (g gε : Vec d → Vec d) (G Φ : Fin d → Vec d → ℝ)
        (DΦ : Fin d → Vec d → Vec d) (M : ℝ) (N : Fin d → Fin d → ℝ),
      (∀ i, MemLp (fun x => g x i) 2 (volume.restrict U)) →
      HasWeakDivergence U (fun x => A.mulVec (g x)) (fun _ => 0) →
      H01 U (fun x => uε x - u x) (fun x => gε x - g x) →
      HasWeakDivergence U (fun x => (b x).mulVec (gε x)) (fun _ => 0) →
      Continuous η → (∀ x, 0 ≤ η x ∧ η x ≤ 1) →
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (G j)) → (∀ j, HasCompactSupport (G j)) →
      (∀ j, tsupport (G j) ⊆ U) →
      (∀ᵐ x ∂(volume.restrict U), (fun j => G j x) = η x • g x) →
      (∀ j, MemLp (Φ j) 2 (volume.restrict U)) →
      (∀ j i, MemLp (fun x => DΦ j x i) 2 (volume.restrict U)) →
      (∀ j, HasWeakGradient U (Φ j) (DΦ j)) →
      (∀ j, HasWeakDivergence U (fun x => (b x).mulVec (unitVector j + DΦ j x))
        (fun _ => 0)) →
      0 ≤ M → (∀ j x, |G j x| ≤ M) → (∀ j i x, |coordinateDerivative i (G j) x| ≤ M) →
      (∀ j i k x, |coordinateDerivative k (coordinateDerivative i (G j)) x| ≤ M) →
      (∀ j i, 0 ≤ N j i) →
      (∀ j i, negativeSobolevOneNorm 2 V
        (fun x => ((b x).mulVec (unitVector j + DΦ j x) - A.mulVec (unitVector j)) i) 0 ≤
          ENNReal.ofReal (N j i)) →
      scalarRms volume U (fun x => uε x - u x) ≤
          c * (generalStepOneConstant U V b A η g G Φ M N + M * ∑ j, l2 U (Φ j)) ∧
        vectorHatNegativeSobolevNorm U (fun x => gε x - g x) ≤
          ENNReal.ofReal (c * (generalStepOneConstant U V b A η g G Φ M N + M * ∑ j, l2 U (Φ j))) ∧
        vectorHatNegativeSobolevNorm U (fun x => (b x).mulVec (gε x) - A.mulVec (g x)) ≤
          ENNReal.ofReal (c * (generalStepOneConstant U V b A η g G Φ M N + M * ∑ j, l2 U (Φ j))) := by
  have hUt : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUt
  obtain ⟨C8, hC8, h8⟩ := hE
  set CP := testPoincareConstant d with hCP
  have hCP0 : 0 ≤ CP := testPoincareConstant_nonneg d
  set R := (volume U).toReal ^ ((1 : ℝ) / d) with hR
  set s := (volume U).toReal ^ (1 / 2 : ℝ) with hs
  have hR0 : 0 ≤ R := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hs0 : 0 ≤ s⁻¹ := inv_nonneg.2 (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  have hΛ0 : 0 ≤ Λ := by linarith
  set cU := s⁻¹ * (R + 1) with hcU
  have hcU0 : 0 ≤ cU := mul_nonneg hs0 (by linarith)
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have q0 : 0 ≤ Real.sqrt CP * (C8 * cU) := by positivity
  have q3 : 0 ≤ d * (R * (C8 * cU)) := by positivity
  have q4 : 0 ≤ (d : ℝ) * s⁻¹ := by positivity
  have q5 : 0 ≤ d * R * (Λ * (C8 * cU)) + R * s⁻¹ + s⁻¹ * ((1 + d) * R + d) := by positivity
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = Real.sqrt CP * (C8 * cU) + s⁻¹ + (d * (R * (C8 * cU)) + d * s⁻¹) +
      (d * R * (Λ * (C8 * cU)) + R * s⁻¹ + s⁻¹ * ((1 + d) * R + d)) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; linarith
  have c1 : Real.sqrt CP * (C8 * cU) ≤ c := by rw [hc]; linarith
  have c2 : s⁻¹ ≤ c := by rw [hc]; linarith
  have c3 : d * (R * (C8 * cU)) ≤ c := by rw [hc]; linarith
  have c4 : d * s⁻¹ ≤ c := by rw [hc]; linarith
  have c5 : d * R * (Λ * (C8 * cU)) + R * s⁻¹ + s⁻¹ * ((1 + d) * R + d) ≤ c := by
    rw [hc]; linarith
  clear hc
  refine ⟨c, hc0, fun V hUV hV1 hVt b A u uε η g gε G Φ DΦ M N hg hu hε hdivε hη hη01
    hG hGc hGU hGη hΦ hDΦ hΦw hflux hM hM0 hM1 hM2 hN0 hN => ?_⟩
  set K1 := generalStepOneConstant U V b A η g G Φ M N with hK1def
  have hK1 : 0 ≤ K1 := generalStepOneConstant_nonneg U V b A η g G Φ hM hN0
  -- Step 1 in normalized form
  have hS1 : ∀ ψ, IsSpatialTest U ψ →
      |∫ x in U, dot ((b x).mulVec (twoScaleGrad g G Φ DΦ x)) (gradient ψ x)| ≤
        K1 * (l2 U ψ + ∑ k, l2 U (coordinateDerivative k ψ)) := fun ψ hψ =>
    abs_integral_twoScaleGrad_general_le hUt hUV hV1 hVt hg hu hη hη01 hG hGc hGη hΦ hDΦ hflux hM hM1 hM2
      hN0 hN hψ
  have hneg := negativeSobolevOneNorm_le_of_abs_setIntegral_le hU0 hUt hK1 hS1
  -- the corrector part of the expansion
  have hW : H01 U (fun x => ∑ j, G j x * Φ j x)
      (fun x => ∑ j, (G j x • DΦ j x + Φ j x • gradient (G j) x)) :=
    H01.finsetSum _ fun j _ =>
      h01_cutoff_mul_of_isOpen hUo (hΦ j) (hDΦ j) (hΦw j) (hG j) (hGc j) (hGU j)
  -- Step 2
  have hv := hε.sub hW
  set h : Vec d → Vec d := fun x => gε x - g x - ∑ j, (G j x • DΦ j x + Φ j x • gradient (G j) x)
    with hh
  have hhw : ∀ x, h x = gε x - twoScaleGrad g G Φ DΦ x := fun x => by
    simp only [hh, twoScaleGrad, sub_sub]
  have hhm : ∀ i, MemLp (fun x => h x i) 2 (volume.restrict U) := fun i => hv.2.1.eval i
  have hwg : ∀ i, MemLp (fun x => twoScaleGrad g G Φ DΦ x i) 2 (volume.restrict U) := fun i =>
    ((hg i).add (hW.2.1.eval i)).ae_eq (Eventually.of_forall fun x => by
      simp [twoScaleGrad])
  have hbw : ∀ i, MemLp (fun x => (b x).mulVec (twoScaleGrad g G Φ DΦ x) i) 2
      (volume.restrict U) := fun i => memLp_generalCoefficient_mulVec_apply b (memLp_pi_iff.2 hwg) i
  have hdiv8 : HasWeakDivergence U
      (fun x => (b x).mulVec (h x) + (b x).mulVec (twoScaleGrad g G Φ DΦ x))
      (fun x => -(fun _ => (0 : ℝ)) x) := by
    have e : (fun x => (b x).mulVec (h x) + (b x).mulVec (twoScaleGrad g G Φ DΦ x)) =
        fun x => (b x).mulVec (gε x) := funext fun x => by
      rw [hhw x, Matrix.mulVec_sub, sub_add_cancel]
    rw [e]
    simpa using hdivε
  have h8' := h8 b _ h (fun _ => 0) (fun x => (b x).mulVec (twoScaleGrad g G Φ DΦ x)) hv
    (memLp_const 0) hbw hdiv8
  have hY : vectorRms volume U h ≤ C8 * (cU * K1) := by
    have h1 : ENNReal.ofReal (vectorRms volume U h) ≤
        ENNReal.ofReal C8 * ENNReal.ofReal (cU * K1) :=
      h8'.trans (mul_le_mul' le_rfl (by rw [hcU, mul_assoc]; exact hneg))
    rw [← ENNReal.ofReal_mul hC8.le] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1
  have hY0 : 0 ≤ C8 * (cU * K1) := by positivity
  -- Poincaré for `u^ε - w^ε`
  have hP := setIntegral_sq_le_of_H01 (0 : Vec d) one_pos hUcube hv
  rw [one_pow, mul_one] at hP
  have hvr := scalarRms_le_of_setIntegral_sq_le hCP0 hP
  -- the corrector part
  have hWl : l2 U (fun x => ∑ j, G j x * Φ j x) ≤ M * ∑ j, l2 U (Φ j) := by
    have hGΦ : ∀ j, MemLp (fun x => G j x * Φ j x) 2 (volume.restrict U) := fun j =>
      memLp_continuous_mul (hG j).continuous (hGc j) (hΦ j)
    refine (l2_sum_le _ fun j _ => hGΦ j).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => l2_le_mul (hGΦ j).aestronglyMeasurable (hΦ j) hM
      fun x => by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hM0 j x) (abs_nonneg _)
  have hWr : scalarRms volume U (fun x => ∑ j, G j x * Φ j x) ≤ s⁻¹ * (M * ∑ j, l2 U (Φ j)) := by
    rw [scalarRms_eq_inv_mul_l2 hUt hU0 hW.1]
    exact mul_le_mul_of_nonneg_left hWl hs0
  have hMS : 0 ≤ M * ∑ j, l2 U (Φ j) := mul_nonneg hM (Finset.sum_nonneg fun _ _ => l2_nonneg _ _)
  refine ⟨?_, ?_, ?_⟩
  · -- the `L²` bound
    have e : (fun x => uε x - u x) = fun x => (uε x - u x - ∑ j, G j x * Φ j x) +
        ∑ j, G j x * Φ j x := funext fun x => by ring
    have hm : MemLp (fun x => (uε x - u x - ∑ j, G j x * Φ j x) + ∑ j, G j x * Φ j x) 2
        (volume.restrict U) := hv.1.add hW.1
    rw [e, scalarRms_eq_inv_mul_l2 hUt hU0 hm]
    have h1 := l2_add_le hv.1 hW.1
    rw [l2_eq_sqrt_mul_scalarRms hUt hv.1] at h1
    have hsp : 0 < s := Real.rpow_pos_of_pos (ENNReal.toReal_pos hU0 hUt) _
    have h2 : s⁻¹ * l2 U (fun x => (uε x - u x - ∑ j, G j x * Φ j x) + ∑ j, G j x * Φ j x) ≤
        Real.sqrt CP * (C8 * (cU * K1)) + s⁻¹ * (M * ∑ j, l2 U (Φ j)) := by
      calc s⁻¹ * l2 U (fun x => (uε x - u x - ∑ j, G j x * Φ j x) + ∑ j, G j x * Φ j x)
          ≤ s⁻¹ * (s * scalarRms volume U (fun x => uε x - u x - ∑ j, G j x * Φ j x) +
            M * ∑ j, l2 U (Φ j)) :=
            mul_le_mul_of_nonneg_left (h1.trans (add_le_add le_rfl hWl)) hs0
        _ = scalarRms volume U (fun x => uε x - u x - ∑ j, G j x * Φ j x) +
            s⁻¹ * (M * ∑ j, l2 U (Φ j)) := by
            rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hsp.ne', one_mul]
        _ ≤ _ := add_le_add (hvr.trans (mul_le_mul_of_nonneg_left hY (Real.sqrt_nonneg _))) le_rfl
    refine h2.trans ?_
    calc Real.sqrt CP * (C8 * (cU * K1)) + s⁻¹ * (M * ∑ j, l2 U (Φ j))
        = (Real.sqrt CP * (C8 * cU)) * K1 + s⁻¹ * (M * ∑ j, l2 U (Φ j)) := by ring
      _ ≤ c * K1 + c * (M * ∑ j, l2 U (Φ j)) :=
          add_le_add (mul_le_mul_of_nonneg_right c1 hK1) (mul_le_mul_of_nonneg_right c2 hMS)
      _ = c * (K1 + M * ∑ j, l2 U (Φ j)) := by ring
  · -- the gradient bound
    refine (vectorHat_grad_le hU0 hUt hW hhm (fun x => by simp only [hh]; abel)
      (hY.trans le_rfl) hWr).trans (ENNReal.ofReal_le_ofReal ?_)
    calc d * (R * (C8 * (cU * K1)) + s⁻¹ * (M * ∑ j, l2 U (Φ j)))
        = d * (R * (C8 * cU)) * K1 + d * s⁻¹ * (M * ∑ j, l2 U (Φ j)) := by ring
      _ ≤ c * K1 + c * (M * ∑ j, l2 U (Φ j)) :=
          add_le_add (mul_le_mul_of_nonneg_right c3 hK1) (mul_le_mul_of_nonneg_right c4 hMS)
      _ = c * (K1 + M * ∑ j, l2 U (Φ j)) := by ring
  · -- the flux bound
    refine (vectorHat_flux_general_le hΛ hUo hUb hU0 hUV hV1 hVt hg hhm hη hη01 hG hGc hGU hGη hΦ hDΦ hhw hM
      hM0 hM1 hN0 hN hY).trans (ENNReal.ofReal_le_ofReal ?_)
    have hV0 : 0 ≤ (volume V).toReal ^ (1 / 2 : ℝ) := Real.rpow_nonneg ENNReal.toReal_nonneg _
    have hNs : 0 ≤ ∑ j, ∑ i, N j i :=
      Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => hN0 j i
    have hpart : ∑ k, l2 U (fun x => ((1 - η x) • ((b x).mulVec (g x) - A.mulVec (g x))) k) +
        ∑ j, ∑ k, l2 U (fun x => (b x).mulVec (Φ j x • gradient (G j) x) k) ≤ K1 := by
      rw [hK1def, generalStepOneConstant]
      have := mul_nonneg (mul_nonneg hV0 (mul_nonneg (by positivity : (0 : ℝ) ≤ 1 + d) hM)) hNs
      linarith
    have hpart2 : (volume V).toReal ^ (1 / 2 : ℝ) * (M * ∑ j, ∑ i, N j i) ≤ K1 := by
      rw [hK1def, generalStepOneConstant]
      have h1 : 0 ≤ ∑ k, l2 U (fun x => ((1 - η x) • ((b x).mulVec (g x) - A.mulVec (g x))) k) +
          ∑ j, ∑ k, l2 U (fun x => (b x).mulVec (Φ j x • gradient (G j) x) k) :=
        add_nonneg (Finset.sum_nonneg fun _ _ => l2_nonneg _ _)
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => l2_nonneg _ _)
      have h2 : (volume V).toReal ^ (1 / 2 : ℝ) * (M * ∑ j, ∑ i, N j i) ≤
          (volume V).toReal ^ (1 / 2 : ℝ) * ((1 + d) * M) * ∑ j, ∑ i, N j i := by
        have := mul_nonneg (mul_nonneg hV0 (mul_nonneg hd0 hM)) hNs
        nlinarith
      linarith
    have q1 := mul_le_mul_of_nonneg_left hpart (mul_nonneg hR0 hs0)
    have q2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpart2 hs0)
      (by positivity : (0 : ℝ) ≤ (1 + d) * R + d)
    have e1 : d * R * (Λ * (C8 * (cU * K1))) = (d * R * (Λ * (C8 * cU))) * K1 := by ring
    have e2 : s⁻¹ * ((volume V).toReal ^ (1 / 2 : ℝ) * (M * ∑ j, ∑ i, N j i)) *
        ((1 + d) * R + d) ≤ s⁻¹ * K1 * ((1 + d) * R + d) := q2
    calc d * R * (Λ * (C8 * (cU * K1))) + R * s⁻¹ *
          (∑ k, l2 U (fun x => ((1 - η x) • ((b x).mulVec (g x) - A.mulVec (g x))) k) +
            ∑ j, ∑ k, l2 U (fun x => (b x).mulVec (Φ j x • gradient (G j) x) k)) +
          s⁻¹ * ((volume V).toReal ^ (1 / 2 : ℝ) * (M * ∑ j, ∑ i, N j i)) * ((1 + d) * R + d)
        ≤ (d * R * (Λ * (C8 * cU))) * K1 + R * s⁻¹ * K1 + s⁻¹ * K1 * ((1 + d) * R + d) := by
          rw [e1]; linarith [q1, e2]
      _ = (d * R * (Λ * (C8 * cU)) + R * s⁻¹ + s⁻¹ * ((1 + d) * R + d)) * K1 := by ring
      _ ≤ c * K1 := mul_le_mul_of_nonneg_right c5 hK1
      _ ≤ c * (K1 + M * ∑ j, l2 U (Φ j)) := mul_le_mul_of_nonneg_left (by linarith) hc0

/-- **The boundary layer term (1.63)** by Hölder's inequality, for a general field `b` and a constant
matrix `A` with `|Aξ| ≤ Λ|ξ|`. -/
theorem l2_boundaryLayer_general_le (hΛ : 1 ≤ Λ) {U : Set (Vec d)} (hUt : volume U ≠ ⊤)
    (b : GeneralCoefficientField d Λ) {A : Mat d}
    (hA : ∀ ξ, euclideanNorm (A.mulVec ξ) ≤ Λ * euclideanNorm ξ)
    {η : Vec d → ℝ} (hη : Continuous η) (hη01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1)
    {g : Vec d → Vec d} (hg : ∀ i, MemLp (fun x => g x i) 2 (volume.restrict U))
    {q : ℝ≥0∞} (hq2 : 2 ≤ q) (hgq : MemLp (fun x => euclideanNorm (g x)) q (volume.restrict U))
    (k : Fin d) :
    l2 U (fun x => ((1 - η x) • ((b x).mulVec (g x) - A.mulVec (g x))) k) ≤
      2 * Λ * (eLpNorm (fun x => euclideanNorm (g x)) q (volume.restrict U)).toReal *
        (volume.real {x ∈ U | η x ≠ 1}) ^ (1 / 2 - 1 / q.toReal) := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUt
  have hΛ0 : 0 ≤ Λ := by linarith
  set S : Set (Vec d) := {x | η x ≠ 1} with hS
  have hSm : MeasurableSet S := (measurableSet_singleton (1 : ℝ)).compl.preimage hη.measurable
  set F : Vec d → ℝ := fun x => euclideanNorm (g x) with hF
  have hF2 : MemLp F 2 (volume.restrict U) := hgq.mono_exponent hq2
  have hFS : MemLp (S.indicator F) 2 (volume.restrict U) := hF2.indicator hSm
  have hbM : ∀ i, MemLp (fun x => (b x).mulVec (g x) i) 2 (volume.restrict U) := fun i =>
    memLp_generalCoefficient_mulVec_apply b (memLp_pi_iff.2 hg) i
  have hΨ : AEStronglyMeasurable (fun x => ((1 - η x) • ((b x).mulVec (g x) - A.mulVec (g x))) k)
      (volume.restrict U) := by
    have h1 := ((hbM k).sub (memLp_const_mulVec A hg k)).aestronglyMeasurable
    have hc : Continuous (fun x => (1 : ℝ) - η x) := continuous_const.sub hη
    exact (hc.aestronglyMeasurable.mul h1).congr
      (Eventually.of_forall fun x => by simp [smul_eq_mul])
  -- the pointwise bound
  have hpt : ∀ x, |((1 - η x) • ((b x).mulVec (g x) - A.mulVec (g x))) k| ≤
      (2 * Λ) * |S.indicator F x| := by
    intro x
    by_cases hx : η x = 1
    · simp only [hx, sub_self, zero_smul, Pi.zero_apply, abs_zero]
      exact mul_nonneg (by linarith) (abs_nonneg _)
    · have hxS : x ∈ S := hx
      rw [Set.indicator_of_mem hxS, abs_of_nonneg (show 0 ≤ F x from Real.sqrt_nonneg _)]
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
      have h1 : |1 - η x| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [hη01 x]
      have h2 : |((b x).mulVec (g x) - A.mulVec (g x)) k| ≤ 2 * Λ * euclideanNorm (g x) := by
        refine (abs_apply_le_sqrt_euclideanSq _ k).trans ?_
        refine (euclideanNorm_sub_le' _ _).trans ?_
        have hb := (b.elliptic x (g x)).2
        have hA' := hA (g x)
        change euclideanNorm _ + euclideanNorm _ ≤ _
        linarith
      calc |1 - η x| * |((b x).mulVec (g x) - A.mulVec (g x)) k|
          ≤ 1 * (2 * Λ * euclideanNorm (g x)) :=
            mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
        _ = 2 * Λ * euclideanNorm (g x) := one_mul _
  have hstep1 := l2_le_mul hΨ hFS (by positivity) hpt
  -- Hölder on `S ∩ U`
  have hres : eLpNorm (S.indicator F) 2 (volume.restrict U) =
      eLpNorm F 2 (volume.restrict (S ∩ U)) := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hSm, Measure.restrict_restrict hSm]
  have hhold := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict (S ∩ U)) hq2
    (hF2.aestronglyMeasurable.mono_measure (Measure.restrict_mono inter_subset_right le_rfl))
  have hmono : eLpNorm F q (volume.restrict (S ∩ U)) ≤ eLpNorm F q (volume.restrict U) :=
    eLpNorm_mono_measure _ (Measure.restrict_mono inter_subset_right le_rfl)
  rw [Measure.restrict_apply MeasurableSet.univ, univ_inter] at hhold
  have hSU : volume (S ∩ U) ≠ ⊤ := measure_ne_top_of_subset inter_subset_right hUt
  have he : 0 ≤ 1 / (2 : ℝ≥0∞).toReal - 1 / q.toReal := by
    rcases eq_or_ne q ⊤ with hqt | hqt
    · simp [hqt]
    · have hq2' : (2 : ℝ) ≤ q.toReal := by
        have := ENNReal.toReal_mono hqt hq2
        simpa using this
      have : (0 : ℝ) < 2 := by norm_num
      simp only [ENNReal.toReal_ofNat]
      rw [sub_nonneg]
      exact one_div_le_one_div_of_le this hq2'
  have hfin : volume (S ∩ U) ^ (1 / (2 : ℝ≥0∞).toReal - 1 / q.toReal) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg he hSU
  have hall : l2 U (S.indicator F) ≤
      (eLpNorm F q (volume.restrict U)).toReal *
        (volume (S ∩ U)).toReal ^ (1 / 2 - 1 / q.toReal) := by
    unfold l2
    rw [hres]
    have h1 := hhold.trans (mul_le_mul_left hmono _ |>.trans_eq (mul_comm _ _) |>.trans_eq
      (mul_comm _ _))
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top hgq.eLpNorm_ne_top hfin) h1
    rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow] at h2
    simpa using h2
  have hvol : volume.real {x ∈ U | η x ≠ 1} = (volume (S ∩ U)).toReal := by
    have : {x ∈ U | η x ≠ 1} = S ∩ U := by
      ext x; simp [hS, and_comm]
    rw [this, measureReal_def]
  rw [hvol]
  calc l2 U (fun x => ((1 - η x) • ((b x).mulVec (g x) - A.mulVec (g x))) k)
      ≤ 2 * Λ * l2 U (S.indicator F) := hstep1
    _ ≤ 2 * Λ * ((eLpNorm F q (volume.restrict U)).toReal *
          (volume (S ∩ U)).toReal ^ (1 / 2 - 1 / q.toReal)) :=
        mul_le_mul_of_nonneg_left hall (by positivity)
    _ = _ := by ring

end TwoScale

end QSH
