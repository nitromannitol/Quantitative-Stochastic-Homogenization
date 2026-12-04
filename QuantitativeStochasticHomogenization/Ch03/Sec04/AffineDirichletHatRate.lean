import QuantitativeStochasticHomogenization.Ch03.Sec04.HatRestrictionRateBalance

/-!
# Hatted restriction rates for affine Dirichlet deviations

A power bound on each full-ball hatted norm transfers to the concentric half ball.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace QSH

/-- Uniform half-ball rates for the affine gradient and flux deviations. -/
theorem affine_dirichlet_deviations_hat_rate {d : ℕ} (hd : 2 ≤ d)
    {Λ : ℝ} (hΛ : 1 < Λ) :
    ∃ p B : ℝ, 2 < p ∧ 0 < 1 / 2 - 1 / p ∧ 0 ≤ B ∧
      ∀ (δ r M : ℝ), 0 < δ → 1 ≤ r → 0 ≤ M →
      ∀ (a : CoefficientField d Λ) (e : Vec d), euclideanNorm e = 1 →
      ∀ (A : Mat d), A.transpose = A → HomogenizedMatrixBounds A Λ →
      ∀ (u : Vec d → ℝ) (g : Vec d → Vec d),
      H01 (ball 0 r) (fun x => u x - dot e x) (fun x => g x - e) →
      HasWeakDivergence (ball 0 r) (fun x => (a x).mulVec (g x)) (fun _ => 0) →
      vectorHatNegativeSobolevNorm (ball 0 r) (fun x => g x - e) ≤
        ENNReal.ofReal (M * r ^ (1 - δ)) →
      vectorHatNegativeSobolevNorm (ball 0 r)
        (fun x => (a x).mulVec (g x) - A.mulVec e) ≤
        ENNReal.ofReal (M * r ^ (1 - δ)) →
      vectorHatNegativeSobolevNorm (ball 0 (r / 2)) (fun x => g x - e) ≤
        ENNReal.ofReal (B * (1 + M) * r ^ (1 - (1 / 2 - 1 / p) * δ / 2)) ∧
      vectorHatNegativeSobolevNorm (ball 0 (r / 2))
        (fun x => (a x).mulVec (g x) - A.mulVec e) ≤
        ENNReal.ofReal (B * (1 + M) * r ^ (1 - (1 / 2 - 1 / p) * δ / 2)) := by
  obtain ⟨p, C, K, hp, hC, hK, hrest⟩ := affine_dirichlet_deviations_hat_restriction hd hΛ
  have hθ : 0 < 1 / 2 - 1 / p := by
    have := one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 2) hp
    linarith
  have hθ1 : 1 / 2 - 1 / p ≤ 1 := by
    have : 0 ≤ 1 / p := by positivity
    linarith
  let B := 2 * C + C * K * ((d : ℝ) / 2) ^ (1 / 2 - 1 / p)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨p, B, hp, hθ, hB, ?_⟩
  intro δ r M hδ hr hM a e he A hsymm hA u g hu hdiv hfullg hfullf
  let t := (1 / 2 : ℝ) * r ^ (-δ / 2)
  obtain ⟨ht, ht1⟩ := hat_restriction_cutoff_bounds hr hδ
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  obtain ⟨hg, hf⟩ := hrest r t hr0 ht ht1 a e he A hsymm hA u g hu hdiv
  have hn : 0 ≤ M * r ^ (1 - δ) := by positivity
  have hc : 0 ≤ C / t := div_nonneg hC ht.le
  have hs : 0 ≤ C * r * ((d : ℝ) * t) ^ (1 / 2 - 1 / p) * K := by positivity
  have hbound : ENNReal.ofReal (M * r ^ (1 - δ)) * ENNReal.ofReal (C / t) +
      ENNReal.ofReal (C * r * ((d : ℝ) * t) ^ (1 / 2 - 1 / p) * K) ≤
      ENNReal.ofReal (B * (1 + M) * r ^ (1 - (1 / 2 - 1 / p) * δ / 2)) := by
    rw [← ENNReal.ofReal_mul hn, ← ENNReal.ofReal_add (mul_nonneg hn hc) hs]
    apply ENNReal.ofReal_le_ofReal
    exact hat_restriction_rate_balance hr hδ hθ1 hC hK hM (Nat.cast_nonneg d)
  exact ⟨hg.trans ((add_le_add (mul_le_mul_left hfullg _) le_rfl).trans hbound),
    hf.trans ((add_le_add (mul_le_mul_left hfullf _) le_rfl).trans hbound)⟩

end QSH
