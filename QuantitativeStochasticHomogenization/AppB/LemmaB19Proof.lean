import QuantitativeStochasticHomogenization.AppB.LemmaB19Neumann
import QuantitativeStochasticHomogenization.AppB.LemmaB19Statement
import QuantitativeStochasticHomogenization.AppB.HalfBallH2

/-!
# Lemma B.19

Armstrong–Kuusi–Mourrat, Appendix B, Lemma B.19 (AKM 28591-28646): the solution of the Neumann
problem (B.15) on a cube with mean-zero right side `f ∈ L²` is in `H²` with (B.16).

The printed proof: by translation and scaling, `□ = (0, 1)^d` (P1,
`AppB/LemmaB19Transport.lean`); the even reflection `f̃` of `f` to `□̃ = (-1, 1)^d` (P2,
`AppB/LemmaB19Orthants.lean`); the periodic mean-zero solution `w̃` of `-Δw̃ = f̃` on `□̃`, with
`∫_□̃ |∇²w̃|² = ∫_□̃ f̃²` (P3-P4, `AppB/LemmaB19Periodic.lean`); the restriction of `w̃` to `□`
solves (B.15) (P5, `AppB/LemmaB19Neumann.lean`); hence the given solution `w` is `w̃|_□` up to a
constant, and `‖∇²w‖_{L²(□)} ≤ ‖∇²w̃‖_{L²(□̃)} = 2^{d/2}‖f‖_{L²(□)}`.

* Filled gap (AKM 28646, "the restriction of `w̃` to `□` solves (B.15)", which identifies the given
  `w` with it): two weak solutions of (B.15) have the same gradient (`neumann_grad_ae_eq`), and
  `∇²w` is then defined through the gradient of `w̃` (`IsW2p.of_grad_ae_eq`), in
  `neumann_H2_unitCube`.
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ}

namespace LemmaB19

/-- **Lemma B.19 on `□ = (0, 1)^d`** with the constant `2^d` in the squared form. -/
theorem neumann_H2_unitCube {f w : Vec d → ℝ} {Dw : Vec d → Vec d}
    (hf : MemLp f 2 (volume.restrict (unitCube d))) (h0 : ∫ y in unitCube d, f y = 0)
    (hw : IsW1p (unitCube d) 2 w Dw)
    (hweak : ∀ (φ : Vec d → ℝ) (Dφ : Vec d → Vec d), IsW1p (unitCube d) 2 φ Dφ →
      ∫ y in unitCube d, dot (Dw y) (Dφ y) = ∫ y in unitCube d, f y * φ y) :
    ∃ D2w : Fin d → Vec d → Vec d, IsW2p (unitCube d) 2 w Dw D2w ∧
      (∫ y in unitCube d, ∑ k, ∑ j, D2w k y j ^ 2) ≤ 2 ^ d * ∫ y in unitCube d, f y ^ 2 := by
  obtain ⟨W, v, h, hW, hb, hc⟩ := periodicSolution_exists hf h0
  have hWQ := hW.mono unitCube_subset_reflCell
  have hv : ∀ l, MemLp (fun x => v x l) 2 (volume.restrict (reflCell d)) := fun l =>
    hW.1.2.1.eval l
  have hae := neumann_grad_ae_eq hw hWQ.1 hweak fun φ Dφ hφ =>
    neumann_weak_form_unitCube hf h0 hv hc hφ
  exact ⟨h, IsW2p.of_grad_ae_eq hw hae.symm hWQ.2, hb⟩

private theorem memLp_sqrt_sum_sq {U : Set (Vec d)} {G : Fin d → Vec d → Vec d}
    (hG : ∀ k, MemLp (G k) 2 (volume.restrict U)) :
    MemLp (fun x => Real.sqrt (∑ k, ∑ j, G k x j ^ 2)) 2 (volume.restrict U) := by
  have hm : ∀ k j, MemLp (fun x => G k x j) 2 (volume.restrict U) := fun k j => (hG k).eval j
  have hmeas : AEStronglyMeasurable (fun x => Real.sqrt (∑ k, ∑ j, G k x j ^ 2))
      (volume.restrict U) :=
    (Finset.aemeasurable_fun_sum _ fun k _ => Finset.aemeasurable_fun_sum _ fun j _ =>
      ((hm k j).aestronglyMeasurable.aemeasurable.pow_const 2)).sqrt.aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq hmeas).2 ?_
  have e : (fun x => Real.sqrt (∑ k, ∑ j, G k x j ^ 2) ^ 2) = fun x => ∑ k, ∑ j, G k x j ^ 2 :=
    funext fun x => Real.sq_sqrt (by positivity)
  rw [e]
  exact integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun j _ =>
    (hm k j).integrable_sq

end LemmaB19

open LemmaB19 in
/-- **Lemma B.19** (AKM 28591-28646), with `C(d) = 2^{d/2}`. -/
theorem lemma_B_19 (d : ℕ) : LemmaB19Statement d := by
  refine ⟨Real.sqrt (2 ^ d), Real.sqrt_nonneg _, ?_⟩
  intro z R hR f hf hmean w Dw hw hweak
  set b : Vec d := z - R • halfVec d with hbdef
  set b' : Vec d := halfVec d - R⁻¹ • z with hb'def
  have hRi : 0 < R⁻¹ := inv_pos.2 hR
  have hpre : {y | b + R • y ∈ cube z R} = unitCube d := preimage_affine_cube z hR
  have hpre' : {x | b' + R⁻¹ • x ∈ unitCube d} = cube z R := preimage_affine_unitCube z hR
  have hcan : ∀ y, b' + R⁻¹ • (b + R • y) = y := affine_unitCube_cancel z hR
  have hcan' : ∀ x, b + R • (b' + R⁻¹ • x) = x := affine_cube_cancel z hR
  have hint : ∀ F : Vec d → ℝ,
      ∫ y in unitCube d, F (b + R • y) = (R ^ d)⁻¹ * ∫ x in cube z R, F x := by
    intro F
    rw [← hpre]
    exact setIntegral_comp_affine hR b _ F
  have hint' : ∀ F : Vec d → ℝ,
      ∫ x in cube z R, F (b' + R⁻¹ • x) = ((R⁻¹) ^ d)⁻¹ * ∫ y in unitCube d, F y := by
    intro F
    rw [← hpre']
    exact setIntegral_comp_affine hRi b' _ F
  -- P1: the problem on `(0, 1)^d`
  have hw' : IsW1p (unitCube d) 2 (fun y => w (b + R • y)) (fun y => R • Dw (b + R • y)) := by
    have := hw.comp_affine hR b (isOpen_cube z R)
    rwa [hpre] at this
  have hf' : MemLp (fun y => R ^ 2 * f (b + R • y)) 2 (volume.restrict (unitCube d)) := by
    have := MemLp.comp_affine hR b hf
    rw [hpre] at this
    exact this.const_mul _
  have h0' : ∫ y in unitCube d, R ^ 2 * f (b + R • y) = 0 := by
    rw [integral_const_mul, hint f, hmean, mul_zero, mul_zero]
  have hweak' : ∀ (φ : Vec d → ℝ) (Dφ : Vec d → Vec d), IsW1p (unitCube d) 2 φ Dφ →
      ∫ y in unitCube d, dot (R • Dw (b + R • y)) (Dφ y) =
        ∫ y in unitCube d, R ^ 2 * f (b + R • y) * φ y := by
    intro φ Dφ hφ
    have hφc : IsW1p (cube z R) 2 (fun x => φ (b' + R⁻¹ • x))
        (fun x => R⁻¹ • Dφ (b' + R⁻¹ • x)) := by
      have := hφ.comp_affine hRi b' (isOpen_cube _ _)
      rwa [hpre'] at this
    have e := hweak _ _ hφc
    have L : ∫ y in unitCube d, dot (R • Dw (b + R • y)) (Dφ y) =
        R ^ 2 * ∫ y in unitCube d,
          (fun x => dot (Dw x) (R⁻¹ • Dφ (b' + R⁻¹ • x))) (b + R • y) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      simp only [hcan, dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        linear_combination (-(R * Dw (b + R • y) i * Dφ y i)) * mul_inv_cancel₀ hR.ne'
    have Rr : ∫ y in unitCube d, R ^ 2 * f (b + R • y) * φ y =
        R ^ 2 * ∫ y in unitCube d, (fun x => f x * φ (b' + R⁻¹ • x)) (b + R • y) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      simp only [hcan]
      ring
    rw [L, Rr, hint (fun x => dot (Dw x) (R⁻¹ • Dφ (b' + R⁻¹ • x))),
      hint (fun x => f x * φ (b' + R⁻¹ • x)), e]
  -- P2-P5 on `(0, 1)^d`
  obtain ⟨D2w', hW2, hbd⟩ := neumann_H2_unitCube hf' h0' hw' hweak'
  -- back to `cube z R`
  have hB := hW2.comp_affine hRi b' (isOpen_cube _ _)
  rw [hpre'] at hB
  simp only [hcan'] at hB
  have eDw : (fun x => R⁻¹ • R • Dw x) = Dw :=
    funext fun x => by rw [smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
  rw [eDw] at hB
  refine ⟨fun k x => R⁻¹ • R⁻¹ • D2w' k (b' + R⁻¹ • x), hB, ?_⟩
  have hS : ∀ x, ∑ k, ∑ j, (R⁻¹ • R⁻¹ • D2w' k (b' + R⁻¹ • x)) j ^ 2 =
      (R⁻¹) ^ 4 * (fun y => ∑ k, ∑ j, D2w' k y j ^ 2) (b' + R⁻¹ • x) := by
    intro x
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
  have hf2 : ∫ y in unitCube d, (R ^ 2 * f (b + R • y)) ^ 2 =
      R ^ 4 * ((R ^ d)⁻¹ * ∫ x in cube z R, f x ^ 2) := by
    rw [← hint fun x => f x ^ 2, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => by ring)
  have hbound : ∫ x in cube z R, ∑ k, ∑ j, (R⁻¹ • R⁻¹ • D2w' k (b' + R⁻¹ • x)) j ^ 2 ≤
      2 ^ d * ∫ x in cube z R, f x ^ 2 := by
    simp only [hS]
    rw [integral_const_mul, hint' (fun y => ∑ k, ∑ j, D2w' k y j ^ 2)]
    rw [hf2] at hbd
    have hRd : 0 < R ^ d := pow_pos hR d
    have hpos : 0 < (R⁻¹) ^ 4 * ((R⁻¹) ^ d)⁻¹ := by positivity
    calc (R⁻¹) ^ 4 * (((R⁻¹) ^ d)⁻¹ * ∫ y in unitCube d, ∑ k, ∑ j, D2w' k y j ^ 2)
        = (R⁻¹) ^ 4 * ((R⁻¹) ^ d)⁻¹ * ∫ y in unitCube d, ∑ k, ∑ j, D2w' k y j ^ 2 := by ring
      _ ≤ (R⁻¹) ^ 4 * ((R⁻¹) ^ d)⁻¹ *
          (2 ^ d * (R ^ 4 * ((R ^ d)⁻¹ * ∫ x in cube z R, f x ^ 2))) :=
          mul_le_mul_of_nonneg_left hbd hpos.le
      _ = 2 ^ d * ∫ x in cube z R, f x ^ 2 := by
          rw [inv_pow, inv_pow, inv_inv]
          field_simp
  have hm := memLp_sqrt_sum_sq (U := cube z R)
    (G := fun k x => R⁻¹ • R⁻¹ • D2w' k (b' + R⁻¹ • x)) fun k => (hB.2 k).2.1
  calc eLpNorm (fun x => Real.sqrt (∑ k, ∑ j, (R⁻¹ • R⁻¹ • D2w' k (b' + R⁻¹ • x)) j ^ 2)) 2
        (volume.restrict (cube z R))
      ≤ ENNReal.ofReal (Real.sqrt (2 ^ d * ∫ x in cube z R, f x ^ 2)) := by
        refine eLpNorm_two_le_of_integral_sq_le hm ?_
        have e : ∀ x, Real.sqrt (∑ k, ∑ j, (R⁻¹ • R⁻¹ • D2w' k (b' + R⁻¹ • x)) j ^ 2) ^ 2 =
            ∑ k, ∑ j, (R⁻¹ • R⁻¹ • D2w' k (b' + R⁻¹ • x)) j ^ 2 :=
          fun x => Real.sq_sqrt (by positivity)
        simp only [e]
        exact hbound
    _ = ENNReal.ofReal (Real.sqrt (2 ^ d)) * eLpNorm f 2 (volume.restrict (cube z R)) := by
        rw [Real.sqrt_mul (by positivity), ENNReal.ofReal_mul (Real.sqrt_nonneg _),
          eLpNorm_two_eq_ofReal_sqrt_integral_sq hf]

end QSH
