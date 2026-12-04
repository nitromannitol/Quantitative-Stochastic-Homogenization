import QuantitativeStochasticHomogenization.Ch11.Sec02.MuDerivative
import QuantitativeStochasticHomogenization.Ch11.Sec02.MuStarDerivative
import QuantitativeStochasticHomogenization.Ch11.Sec02.MinimizerCharacterization

/-!
# Lemma 11.2: the quantities `μ` and `μ*` and their minimizers

This file assembles Lemma 11.2 of Armstrong–Kuusi–Mourrat. For a Lagrangian `L` with constant `Λ`
and a bounded open convex set `U`, `lemma_11_2` collects, with one constant `C` depending only on
`Λ`:

* (11.19) and (11.20): uniform convexity and `C^{1,1}` midpoint bounds for `μ(U, ·)` and
  `μ*(U, ·)`;
* (11.21): subadditivity of `μ` and `μ*` over a partition of `U` into open cubes up to a null set;
* (11.22): existence of the maximizer, its characterization by the first variation, and its
  uniqueness up to an additive constant;
* (11.23): existence of the minimizer and its characterization as a solution up to a constant;
* (11.24) and (11.25): the quadratic responses of `μ*` and `μ`;
* (11.26) and (11.27): differentiability of `μ(U, ·)` and `μ*(U, ·)` and their gradients.
-/

open MeasureTheory
open scoped ENNReal

namespace QSH

/-- **Lemma 11.2** (properties (11.19)–(11.27) of `μ` and `μ*`).
Here `U` is a bounded open convex set, where the book takes a bounded Lipschitz domain. -/
theorem lemma_11_2 {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) (K : ℝ) (L : Lagrangian d Λ K) (U : Set (Vec d)),
      IsOpen U → Bornology.IsBounded U → Convex ℝ U → U.Nonempty →
      (∀ p₁ p₂ : Vec d, (1 / 4 : ℝ) * euclideanSq (p₁ - p₂) ≤
          L.mu U p₁ + L.mu U p₂ - 2 * L.mu U ((1 / 2 : ℝ) • (p₁ + p₂)) ∧
        L.mu U p₁ + L.mu U p₂ - 2 * L.mu U ((1 / 2 : ℝ) • (p₁ + p₂)) ≤
          C * euclideanSq (p₁ - p₂)) ∧
      (∀ q₁ q₂ : Vec d, C⁻¹ * euclideanSq (q₁ - q₂) ≤
          L.muStar U q₁ + L.muStar U q₂ - 2 * L.muStar U ((1 / 2 : ℝ) • (q₁ + q₂)) ∧
        L.muStar U q₁ + L.muStar U q₂ - 2 * L.muStar U ((1 / 2 : ℝ) • (q₁ + q₂)) ≤
          (1 / 4 : ℝ) * euclideanSq (q₁ - q₂)) ∧
      (∀ (ι : Type) [Fintype ι] (Q : ι → Set (Vec d)), (∀ k, IsOpen (Q k)) →
        Pairwise (Function.onFun Disjoint Q) → (∀ k, Q k ⊆ U) → volume (U \ ⋃ k, Q k) = 0 →
        ∀ p q : Vec d,
          L.mu U p ≤ ∑ k, (volume.real (Q k) / volume.real U) * L.mu (Q k) p ∧
          L.muStar U q ≤ ∑ k, (volume.real (Q k) / volume.real U) * L.muStar (Q k) q) ∧
      (∀ q : Vec d, (∃ (u : Vec d → ℝ) (g : Vec d → Vec d), L.IsMaximizer U q u g) ∧
        (∀ (u : Vec d → ℝ) (g : Vec d → Vec d), L.IsMaximizer U q u g ↔
          (H1 U u g ∧ L.IsSolution U u g ∧ ∀ (w : Vec d → ℝ) (h : Vec d → Vec d), H1 U w h →
            ⨍ x in U, dot (h x) (L.flux (g x) x) ∂volume =
              dot q (fun i => ⨍ x in U, h x i ∂volume))) ∧
        ∀ (u₁ u₂ : Vec d → ℝ) (g₁ g₂ : Vec d → Vec d), L.IsMaximizer U q u₁ g₁ →
          L.IsMaximizer U q u₂ g₂ → ∃ c : ℝ, ∀ᵐ x ∂(volume.restrict U), u₁ x = u₂ x + c) ∧
      (∀ p : Vec d, (∃ (v : Vec d → ℝ) (g : Vec d → Vec d), L.IsMinimizer U p v g) ∧
        ∀ (v : Vec d → ℝ) (g : Vec d → Vec d), H1 U v g →
          ((L.IsSolution U v g ∧ ∀ (w : Vec d → ℝ) (h : Vec d → Vec d), H1 U w h →
            L.IsSolution U w h →
            ⨍ x in U, dot (g x) (L.flux (h x) x) ∂volume =
              dot p (fun i => ⨍ x in U, L.flux (h x) x i ∂volume)) ↔
          ∃ (v' : Vec d → ℝ) (g' : Vec d → Vec d), L.IsMinimizer U p v' g' ∧
            ∃ c : ℝ, ∀ᵐ x ∂(volume.restrict U), v x = v' x + c)) ∧
      (∀ (q : Vec d) (u : Vec d → ℝ) (g : Vec d → Vec d), L.IsMaximizer U q u g →
        ∀ (w : Vec d → ℝ) (h : Vec d → Vec d), H1 U w h →
          (1 / 2 : ℝ) * ⨍ x in U, euclideanSq (h x - g x) ∂volume ≤
            L.muStar U q - ⨍ x in U, (-L.toFun (h x) x + dot q (h x)) ∂volume ∧
          L.muStar U q - ⨍ x in U, (-L.toFun (h x) x + dot q (h x)) ∂volume ≤
            Λ / 2 * ⨍ x in U, euclideanSq (h x - g x) ∂volume) ∧
      (∀ (p : Vec d) (v : Vec d → ℝ) (g : Vec d → Vec d), L.IsMinimizer U p v g →
        ∀ (w : Vec d → ℝ) (h : Vec d → Vec d),
          H01 U (fun x => w x - dot p x) (fun x => h x - p) →
          (1 / 2 : ℝ) * ⨍ x in U, euclideanSq (h x - g x) ∂volume ≤
            ⨍ x in U, L.toFun (h x) x ∂volume - L.mu U p ∧
          ⨍ x in U, L.toFun (h x) x ∂volume - L.mu U p ≤
            Λ / 2 * ⨍ x in U, euclideanSq (h x - g x) ∂volume) ∧
      (Differentiable ℝ (L.mu U) ∧ ∀ (p : Vec d) (v : Vec d → ℝ) (g : Vec d → Vec d),
        L.IsMinimizer U p v g →
        gradient (L.mu U) p = fun i => ⨍ x in U, L.flux (g x) x i ∂volume) ∧
      (Differentiable ℝ (L.muStar U) ∧ ∀ (q : Vec d) (u : Vec d → ℝ) (g : Vec d → Vec d),
        L.IsMaximizer U q u g →
        gradient (L.muStar U) q = fun i => ⨍ x in U, g x i ∂volume) := by
  refine ⟨4 * Λ ^ 3, by positivity, ?_⟩
  intro d K L U hUo hUb hUc hne
  have hU0 : volume U ≠ 0 := (hUo.measure_pos volume hne).ne'
  have hΛ0 : 0 < Λ := lt_of_lt_of_le one_pos hΛ
  have hΛ23 : Λ ^ 2 ≤ Λ ^ 3 := pow_le_pow_right₀ hΛ (by norm_num)
  refine ⟨fun p₁ p₂ => ?_, fun q₁ q₂ => ?_, ?_, fun q => ?_, fun p => ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := L.mu_midpoint_bounds hUb hU0 p₁ p₂
    refine ⟨h1, h2.trans ?_⟩
    exact mul_le_mul_of_nonneg_right (by nlinarith [pow_pos hΛ0 3]) (euclideanSq_nonneg _)
  · obtain ⟨h1, h2⟩ := L.muStar_midpoint_bounds hUo hUb hUc hne q₁ q₂
    refine ⟨le_trans ?_ h1, h2⟩
    refine mul_le_mul_of_nonneg_right ?_ (euclideanSq_nonneg _)
    rw [← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  · intro ι _ Q hQo hQd hQU hnull p q
    exact ⟨L.mu_le_sum_of_partition hUo hUb hne Q hQo hQd hQU hnull p,
      L.muStar_le_sum_of_partition hUo hUb hne Q hQo hQd hQU hnull q⟩
  · exact ⟨L.exists_isMaximizer hUo hUb hUc hne q,
      fun u g => Lagrangian.isMaximizer_iff hUo hUb hne q u g,
      fun u₁ u₂ g₁ g₂ h₁ h₂ => Lagrangian.IsMaximizer.exists_ae_eq_add_const hUo hUb hUc hne h₁ h₂⟩
  · exact ⟨L.exists_isMinimizer hUb hU0 p, fun v g hv =>
      Lagrangian.isSolution_and_forall_iff_exists_isMinimizer hUo hUb hUc hne p v g hv⟩
  · intro q u g hu w h hw
    exact Lagrangian.IsMaximizer.quadraticResponse hUb hU0 hu hw
  · intro p v g hv w h hw
    exact Lagrangian.IsMinimizer.quadraticResponse hUb hU0 hv hw
  · exact ⟨L.differentiable_mu hUb hU0, fun p v g hv =>
      Lagrangian.IsMinimizer.gradient_mu hUb hU0 hv⟩
  · exact ⟨L.differentiable_muStar hUo hUb hUc hne, fun q u g hu =>
      Lagrangian.IsMaximizer.gradient_muStar hUo hUb hUc hne hu⟩

end QSH
