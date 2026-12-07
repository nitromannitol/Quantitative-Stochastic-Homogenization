import QuantitativeStochasticHomogenization.Ch04.Sec01.Lemma44

/-!
# Theorem 4.1, Step 1: the polarization identities (4.129)–(4.130)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 4.2, proof of Theorem 4.1, Step 1.

Let `v` be a maximizer of `J₁(Ψ, -e, 0)` at an admissible mask `Ψ` (`J1Structure`, `J1Mask`).
The polarization (4.16) (`IsJ1Maximizer.J1_add_add`) gives, for all `p, q`,

* `q · ∫ Ψ ∇v = J₁(Ψ, -e, q) - J₁(Ψ, -e, 0) - J₁(Ψ, 0, q)` (`dot_integral_grad_eq`, (4.130)),
* `p · ∫ Ψ a∇v = -J₁(Ψ, p - e, 0) + J₁(Ψ, -e, 0) + J₁(Ψ, p, 0)` (`dot_integral_flux_eq`, (4.129)),

with `a` symmetric. The signs are those of (4.16): the term `J₁(Ψ, 0, q)` of (4.130) has a minus
sign (the book prints a plus sign), and (4.129) has the opposite overall sign to the printed one.
Check at `a = 1`, where `∇v = e` for the maximizer at `(-e, 0)` and `J₁(Ψ, p, q) = ½|q - p|²`:
the left sides are `q·e` and `p·e`.
The deterministic counterparts for `homogenizedJ1` are `homogenizedJ1_polarization_gradient` and
`homogenizedJ1_polarization_flux`, and the differences `J₁ - h` of Step 1 are
`dot_integral_grad_sub_eq` and `dot_integral_flux_sub_eq`.

All identities hold for arbitrary vectors `e, p, q` (no norm restriction). To stay in the open unit
ball downstream, apply them at `e/2`, `p = q = ½ eᵢ` and rescale by `J1Structure.J1_smul_smul`
and `IsJ1Maximizer.grad_smul`.
-/

open MeasureTheory Filter

noncomputable section

namespace QSH

open BaseExponent

variable {d : ℕ} {Λ : ℝ} {P : Measure (CoefficientField d Λ)} {S : HomogenizationData P}
  {a : CoefficientField d Λ} {Ψ : Vec d → ℝ}

/-- Integral of a `Vec d`-valued function against a vector, componentwise. -/
theorem dot_integral_eq_integral_dot {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (q : Vec d) {g : X → Vec d} (hg : ∀ i, Integrable (fun x => g x i) μ) :
    dot q (∫ x, g x ∂μ) = ∫ x, dot q (g x) ∂μ := by
  have hi : ∀ i, Integrable (fun x => q i * g x i) μ := fun i => (hg i).const_mul (q i)
  have hc : ∀ i, (∫ x, g x ∂μ) i = ∫ x, g x i ∂μ := fun i => by
    have := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).integral_comp_comm
      ((integrable_pi_iff.mpr hg))
    simpa using this.symm
  simp only [dot, hc]
  rw [integral_finsetSum _ (fun i _ => hi i)]
  exact Finset.sum_congr rfl fun i _ => (integral_const_mul _ _).symm

theorem dot_neg_left_vec (u w : Vec d) : dot (-u) w = -dot u w := by
  simp only [dot, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

theorem dot_smul_right_vec (c : ℝ) (q w : Vec d) : dot q (c • w) = c * dot q w := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem dot_sub_right_vec (q w w' : Vec d) : dot q (w - w') = dot q w - dot q w' := by
  simp only [dot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

section Polarization

variable {v : HarmonicA1 a}

/-- The components of `Ψ ∇v` are integrable at a maximizer. -/
theorem IsJ1Maximizer.integrable_mask_smul_grad {p q : Vec d} (hv : IsJ1Maximizer a Ψ p q v)
    (hS : J1Structure S a) (hΨ : J1Mask S a Ψ) : Integrable (fun x => Ψ x • v.grad x) := by
  refine integrable_pi_iff.mpr fun i => ?_
  have h := (hv.J1_add_add hS hΨ 0 (unitVector i)).1
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  simp [dot_unitVector_left]

/-- The components of the flux `Ψ a∇v` are integrable at a maximizer. -/
theorem IsJ1Maximizer.integrable_mask_smul_flux {p q : Vec d} (hv : IsJ1Maximizer a Ψ p q v)
    (hS : J1Structure S a) (hΨ : J1Mask S a Ψ) :
    Integrable (fun x => Ψ x • (a x).mulVec (v.grad x)) := by
  refine integrable_pi_iff.mpr fun i => ?_
  have h := (hv.J1_add_add hS hΨ (unitVector i) 0).1.neg
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  have hs := dot_mulVec_comm_of_symm (a.symmetric x) (unitVector i) (v.grad x)
  have hs' : dot (v.grad x) ((a x).mulVec (unitVector i)) =
      dot ((a x).mulVec (unitVector i)) (v.grad x) := by
    simp only [dot, mul_comm]
  simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, add_zero, dot_neg_left_vec]
  rw [← hs', ← hs, dot_unitVector_left]
  ring

/-- **(4.130) with the signs of (4.16)**: at a maximizer `v` of `J₁(Ψ, -e, 0)`,
`q · ∫ Ψ ∇v = J₁(Ψ, -e, q) - J₁(Ψ, -e, 0) - J₁(Ψ, 0, q)`. -/
theorem IsJ1Maximizer.dot_integral_grad_eq {e : Vec d} (hv : IsJ1Maximizer a Ψ (-e) 0 v)
    (hS : J1Structure S a) (hΨ : J1Mask S a Ψ) (q : Vec d) :
    dot q (∫ x, Ψ x • v.grad x) = J1 a Ψ (-e) q - J1 a Ψ (-e) 0 - J1 a Ψ 0 q := by
  have hc := dot_integral_eq_integral_dot q (μ := volume) (g := fun x => Ψ x • v.grad x)
    (fun i => (integrable_pi_iff.mp (hv.integrable_mask_smul_grad hS hΨ)) i)
  obtain ⟨-, h⟩ := hv.J1_add_add hS hΨ 0 q
  simp only [add_zero, zero_add, Matrix.mulVec_zero, neg_zero] at h
  rw [hc]
  simp only [dot_smul_right_vec]
  linarith

/-- **(4.129) with the signs of (4.16)**: at a maximizer `v` of `J₁(Ψ, -e, 0)`,
`p · ∫ Ψ a∇v = -J₁(Ψ, p - e, 0) + J₁(Ψ, -e, 0) + J₁(Ψ, p, 0)`. -/
theorem IsJ1Maximizer.dot_integral_flux_eq {e : Vec d} (hv : IsJ1Maximizer a Ψ (-e) 0 v)
    (hS : J1Structure S a) (hΨ : J1Mask S a Ψ) (p : Vec d) :
    dot p (∫ x, Ψ x • (a x).mulVec (v.grad x)) =
      -J1 a Ψ (p - e) 0 + J1 a Ψ (-e) 0 + J1 a Ψ p 0 := by
  have hc := dot_integral_eq_integral_dot p (μ := volume)
    (g := fun x => Ψ x • (a x).mulVec (v.grad x))
    (fun i => (integrable_pi_iff.mp (hv.integrable_mask_smul_flux hS hΨ)) i)
  obtain ⟨-, h⟩ := hv.J1_add_add hS hΨ p 0
  have hpt : ∀ x, Ψ x * dot (-(a x).mulVec p) (v.grad x) =
      -(Ψ x * dot p ((a x).mulVec (v.grad x))) := fun x => by
    have hs := dot_mulVec_comm_of_symm (a.symmetric x) p (v.grad x)
    have hs' : dot (v.grad x) ((a x).mulVec p) = dot ((a x).mulVec p) (v.grad x) := by
      simp only [dot, mul_comm]
    rw [dot_neg_left_vec, ← hs', ← hs]
    ring
  simp only [hpt, integral_neg, add_zero, neg_add_eq_sub ] at h
  rw [hc]
  simp only [dot_smul_right_vec]
  linarith

end Polarization

section Deterministic

/-- **Deterministic counterpart of (4.130)**: `h(-e, q) - h(-e, 0) - h(0, q) = q · e`. -/
theorem homogenizedJ1_polarization_gradient (A : Mat d) (e q : Vec d) :
    homogenizedJ1 A (-e) q - homogenizedJ1 A (-e) 0 - homogenizedJ1 A 0 q = dot q e := by
  have hc : dot e q = dot q e := dotProduct_comm _ _
  simp only [homogenizedJ1, dot_eq_dotProduct, Matrix.mulVec_neg, Matrix.mulVec_zero,
    neg_dotProduct, dotProduct_neg, dotProduct_zero, zero_dotProduct, neg_neg] at hc ⊢
  linarith

/-- **Deterministic counterpart of (4.129)**, `A` symmetric:
`-h(p - e, 0) + h(-e, 0) + h(p, 0) = p · A e`. -/
theorem homogenizedJ1_polarization_flux {A : Mat d} (hA : A.transpose = A) (e p : Vec d) :
    -homogenizedJ1 A (p - e) 0 + homogenizedJ1 A (-e) 0 + homogenizedJ1 A p 0 =
      dot p (A.mulVec e) := by
  have hs := dot_mulVec_comm hA e p
  simp only [homogenizedJ1, dot_eq_dotProduct, Matrix.mulVec_neg, Matrix.mulVec_sub,
    Matrix.mulVec_zero, neg_dotProduct, dotProduct_neg, dotProduct_zero, dotProduct_sub,
    sub_dotProduct, neg_neg] at hs ⊢
  linarith

end Deterministic

section Difference

/-- **The gradient difference of Step 1**: with `h = homogenizedJ1 ā`,
`q · (∫ Ψ ∇v - e) = [J₁ - h](-e, q) - [J₁ - h](-e, 0) - [J₁ - h](0, q)`. -/
theorem IsJ1Maximizer.dot_integral_grad_sub_eq {e : Vec d} {v : HarmonicA1 a}
    (hv : IsJ1Maximizer a Ψ (-e) 0 v) (hS : J1Structure S a) (hΨ : J1Mask S a Ψ) (q : Vec d) :
    dot q ((∫ x, Ψ x • v.grad x) - e) =
      (J1 a Ψ (-e) q - homogenizedJ1 S.homogenized (-e) q) -
        (J1 a Ψ (-e) 0 - homogenizedJ1 S.homogenized (-e) 0) -
        (J1 a Ψ 0 q - homogenizedJ1 S.homogenized 0 q) := by
  have h1 := hv.dot_integral_grad_eq hS hΨ q
  have h2 := homogenizedJ1_polarization_gradient S.homogenized e q
  rw [dot_sub_right_vec, h1]
  linarith

/-- **The flux difference of Step 1**:
`p · (∫ Ψ a∇v - ā e) = -[J₁ - h](p - e, 0) + [J₁ - h](-e, 0) + [J₁ - h](p, 0)`. -/
theorem IsJ1Maximizer.dot_integral_flux_sub_eq {e : Vec d} {v : HarmonicA1 a}
    (hv : IsJ1Maximizer a Ψ (-e) 0 v) (hS : J1Structure S a) (hΨ : J1Mask S a Ψ) (p : Vec d) :
    dot p ((∫ x, Ψ x • (a x).mulVec (v.grad x)) - S.homogenized.mulVec e) =
      -(J1 a Ψ (p - e) 0 - homogenizedJ1 S.homogenized (p - e) 0) +
        (J1 a Ψ (-e) 0 - homogenizedJ1 S.homogenized (-e) 0) +
        (J1 a Ψ p 0 - homogenizedJ1 S.homogenized p 0) := by
  have h1 := hv.dot_integral_flux_eq hS hΨ p
  have h2 := homogenizedJ1_polarization_flux S.symmetric e p
  rw [dot_sub_right_vec, h1]
  linarith

end Difference

end QSH
