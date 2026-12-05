import QuantitativeStochasticHomogenization.Ch11.Sec04.DifferenceEquation

/-!
# Linearization of the nonlinear equation

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 11, ingredient of Proposition 11.14.

If `g` solves `-∇·D_p L(g, ·) = 0` weakly in `U`, the flux `D_p L(·, x)` is strongly monotone
(11.6) and Lipschitz (11.7), so `b(x) = D_p L(g(x), x) - D_p L(0, x)` satisfies `b·g ≥ |g|²` and
`|b| ≤ Λ₀|g|`. The linearization `a = linearizationFieldOf` has `a g = 2 b`, hence
`2 D_p L(g, x) = a g + 2 D_p L(0, x)`, and `g` solves a linear equation with measurable uniformly
elliptic coefficients and the divergence-form datum `2 D_p L(0, ·)`, which is bounded by `2K`
by (11.8).

* `Lagrangian.exists_linearization`: the linearization.
-/

open MeasureTheory Set Filter

noncomputable section

namespace QSH

/-- **Linearization of the nonlinear equation**: if `-∇·D_pL(g, ·) = 0` weakly in an open `U`,
there is a measurable uniformly elliptic coefficient field `a` with ellipticity
`(2 max(Λ, 1) + 1)²` such that `-∇·(a g + 2 D_pL(0, ·)) = 0` weakly in `U`; the datum
`2 D_pL(0, ·)` is bounded by `2K` almost everywhere by (11.8). -/
theorem Lagrangian.exists_linearization {d : ℕ} {Λ K : ℝ} (L : Lagrangian d Λ K)
    {U : Set (Vec d)} (hUo : IsOpen U) {g : Vec d → Vec d}
    (hg : AEStronglyMeasurable g (volume.restrict U))
    (hdiv : HasWeakDivergence U (fun x => L.flux (g x) x) (fun _ => 0)) :
    ∃ a : CoefficientField d ((2 * max Λ 1 + 1) ^ 2),
      HasWeakDivergence U (fun x => (a x).mulVec (g x) + (2 : ℝ) • L.flux 0 x) (fun _ => 0) ∧
      ∀ᵐ x ∂volume, euclideanNorm ((2 : ℝ) • L.flux 0 x) ≤ 2 * K := by
  set Λ₀ : ℝ := max Λ 1 with hΛ₀def
  have hΛ₀ : 1 ≤ Λ₀ := le_max_right _ _
  have hfl : ∀ G : Vec d → Vec d, Measurable G → Measurable (fun x => L.flux (G x) x) :=
    fun G hG => L.measurable_flux.comp (hG.prodMk measurable_id)
  set g' : Vec d → Vec d := hg.mk g with hg'def
  have hGm : Measurable g' := hg.stronglyMeasurable_mk.measurable
  set b : Vec d → Vec d := fun x => L.flux (g' x) x - L.flux 0 x with hbdef
  have hb : Measurable b := (hfl g' hGm).sub (hfl (fun _ => 0) measurable_const)
  have hb1 : ∀ x, euclideanSq (g' x) ≤ dot (b x) (g' x) := fun x => by
    have h := L.euclideanSq_le_dot_flux_sub (g' x) 0 x
    simpa using h
  have hb2 : ∀ x, euclideanNorm (b x) ≤ Λ₀ * euclideanNorm (g' x) := fun x => by
    have h := L.euclideanNorm_flux_sub_le (g' x) 0 x
    rw [sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
  refine ⟨linearizationFieldOf hΛ₀ hGm hb hb1 hb2, ?_, ?_⟩
  · have hamul := linearizationFieldOf_mulVec hΛ₀ hGm hb hb1 hb2
    have hdiv2 := hasWeakDivergence_const_smul hdiv 2
    simp only [mul_zero] at hdiv2
    refine hdiv2.congr_ae_restrict hUo ?_
    filter_upwards [hg.ae_eq_mk] with x hx
    show (2 : ℝ) • L.flux (g x) x =
      (linearizationFieldOf hΛ₀ hGm hb hb1 hb2 x).mulVec (g x) + (2 : ℝ) • L.flux 0 x
    rw [hx, hamul x]
    simp only [hbdef, smul_sub, sub_add_cancel]
    rfl
  · filter_upwards [L.ae_euclideanNorm_flux_le] with x hx
    have h0 := hx 0
    rw [euclideanNorm_smul]
    have : euclideanNorm (0 : Vec d) = 0 := by simp [euclideanNorm, euclideanSq, dot]
    rw [this, mul_zero, add_zero] at h0
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith

end QSH
