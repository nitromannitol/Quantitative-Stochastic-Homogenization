import QuantitativeStochasticHomogenization.Ch03.Sec04.EuclideanNormToLp
import QuantitativeStochasticHomogenization.Ch11.Sec01.LagrangianBasic

/-!
# Flux of a convex combination of patch gradients

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 11, proof of Theorem 11.10, Steps 5–6.

For gradients `Gₙ` and weights `θₙ ≥ 0` with `Σₙ θₙ ≤ 1`, the flux `D_p L` at
`q = Σₙ θₙ Gₙ + e` is compared pointwise with `Σₙ θₙ D_p L(Gₙ) + (1 - Σₙ θₙ) F`. The proof is
the Lipschitz bound (11.7) of the flux combined with the triangle inequality for the Euclidean
norm.
-/

namespace QSH

variable {d : ℕ}

private theorem euclideanNorm_zero_eq : euclideanNorm (0 : Vec d) = 0 := by
  simp [euclideanNorm, euclideanSq, dot]

private theorem euclideanNorm_sum_le_sum {ι : Type*} (S : Finset ι) (v : ι → Vec d) :
    euclideanNorm (∑ n ∈ S, v n) ≤ ∑ n ∈ S, euclideanNorm (v n) := by
  classical
  refine Finset.induction_on S ?_ ?_
  · simp [euclideanNorm_zero_eq]
  · intro a s ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (euclideanNorm_add_le _ _).trans (add_le_add_right ih _)

private theorem euclideanNorm_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (v : Vec d) :
    euclideanNorm (c • v) = c * euclideanNorm v := by
  rw [euclideanNorm_smul_abs, abs_of_nonneg hc]

namespace Lagrangian

private theorem zero_le_of_pos {Λ K : ℝ} (L : Lagrangian d Λ K) (hd : 0 < d) : 0 ≤ Λ := by
  have h1 := L.quarter_le_midpoint (unitVector ⟨0, hd⟩) 0 0
  have h2 := L.midpoint_le (unitVector ⟨0, hd⟩) 0 0
  have e : euclideanSq (unitVector (⟨0, hd⟩ : Fin d) - 0) = 1 := by
    simp [euclideanSq, dot, unitVector, Pi.single_apply]
  rw [e] at h1 h2
  linarith

private theorem euclideanNorm_sub_finsetSum_le {ι : Type*} (S : Finset ι) {θ : ι → ℝ}
    (hθ0 : ∀ n ∈ S, 0 ≤ θ n) (G : ι → Vec d) (e : Vec d) (η : ℝ) (hη : ∑ n ∈ S, θ n = η)
    (hη1 : η ≤ 1) (n : ι) :
    euclideanNorm (∑ m ∈ S, θ m • G m + e - G n) ≤
      ∑ m ∈ S, θ m * euclideanNorm (G m - G n) + (1 - η) * euclideanNorm (G n) +
        euclideanNorm e := by
  have hs : ∑ m ∈ S, θ m • (G m - G n) = ∑ m ∈ S, θ m • G m - η • G n := by
    simp only [smul_sub, Finset.sum_sub_distrib]
    rw [← hη, Finset.sum_smul]
  have hq : ∑ m ∈ S, θ m • G m + e - G n =
      ∑ m ∈ S, θ m • (G m - G n) + (-(1 - η)) • G n + e := by
    rw [hs]
    simp only [neg_smul, sub_smul, one_smul]
    abel
  have h1 : euclideanNorm (∑ m ∈ S, θ m • (G m - G n)) ≤
      ∑ m ∈ S, θ m * euclideanNorm (G m - G n) :=
    (euclideanNorm_sum_le_sum _ _).trans <| Finset.sum_le_sum fun m hm =>
      (euclideanNorm_smul_of_nonneg (hθ0 m hm) _).le
  have h2 : euclideanNorm ((-(1 - η)) • G n) = (1 - η) * euclideanNorm (G n) := by
    rw [euclideanNorm_smul_abs, abs_neg, abs_of_nonneg (sub_nonneg.2 hη1)]
  rw [hq]
  have h3 := euclideanNorm_add_le (∑ m ∈ S, θ m • (G m - G n) + (-(1 - η)) • G n) e
  have h4 := euclideanNorm_add_le (∑ m ∈ S, θ m • (G m - G n)) ((-(1 - η)) • G n)
  linarith

/-- **Flux of a convex combination of patch gradients** (Steps 5–6 of the proof of Theorem 11.10):
with `θₙ ≥ 0`, `Σₙ θₙ ≤ 1` and `q = Σₙ θₙ Gₙ + e`, the flux at `q` differs from
`Σₙ θₙ D_pL(Gₙ) + (1 - Σₙ θₙ) F` by at most
`Λ Σₙ θₙ (Σₘ θₘ |Gₘ - Gₙ| + (1 - Σₘ θₘ) |Gₙ| + |e|) + (1 - Σₙ θₙ) |D_pL(q) - F|`. -/
theorem euclideanNorm_flux_sub_finsetSum_le {Λ K : ℝ} (L : Lagrangian d Λ K) {ι : Type*}
    (S : Finset ι) {θ : ι → ℝ} (hθ0 : ∀ n ∈ S, 0 ≤ θ n) (hθ1 : ∑ n ∈ S, θ n ≤ 1)
    (G : ι → Vec d) (e F x : Vec d) :
    euclideanNorm (L.flux (∑ n ∈ S, θ n • G n + e) x -
        (∑ n ∈ S, θ n • L.flux (G n) x + (1 - ∑ n ∈ S, θ n) • F)) ≤
      Λ * ∑ n ∈ S, θ n * (∑ m ∈ S, θ m * euclideanNorm (G m - G n) +
          (1 - ∑ m ∈ S, θ m) * euclideanNorm (G n) + euclideanNorm e) +
        (1 - ∑ n ∈ S, θ n) * euclideanNorm (L.flux (∑ n ∈ S, θ n • G n + e) x - F) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hz : ∀ v : Vec 0, euclideanNorm v = 0 := fun v => by
      simp [euclideanNorm, euclideanSq, dot]
    simp only [hz]
    simp
  have hΛ : 0 ≤ Λ := zero_le_of_pos L hd
  obtain ⟨η, hη⟩ : ∃ η, η = ∑ n ∈ S, θ n := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = ∑ n ∈ S, θ n • G n + e := ⟨_, rfl⟩
  rw [← hη] at hθ1 ⊢
  rw [← hq]
  have h1η : 0 ≤ 1 - η := sub_nonneg.2 hθ1
  have hs : ∑ n ∈ S, θ n • (L.flux q x - L.flux (G n) x) =
      η • L.flux q x - ∑ n ∈ S, θ n • L.flux (G n) x := by
    simp only [smul_sub, Finset.sum_sub_distrib]
    rw [hη, Finset.sum_smul]
  have hid : L.flux q x - (∑ n ∈ S, θ n • L.flux (G n) x + (1 - η) • F) =
      ∑ n ∈ S, θ n • (L.flux q x - L.flux (G n) x) + (1 - η) • (L.flux q x - F) := by
    rw [hs]
    simp only [smul_sub, sub_smul, one_smul]
    abel
  have hterm : ∀ n ∈ S, euclideanNorm (θ n • (L.flux q x - L.flux (G n) x)) ≤
      Λ * (θ n * (∑ m ∈ S, θ m * euclideanNorm (G m - G n) +
        (1 - η) * euclideanNorm (G n) + euclideanNorm e)) := by
    intro n hn
    rw [euclideanNorm_smul_of_nonneg (hθ0 n hn)]
    have hL := L.euclideanNorm_flux_sub_le q (G n) x
    have hB := euclideanNorm_sub_finsetSum_le S hθ0 G e η hη.symm hθ1 n
    rw [← hq] at hB
    have hθn := hθ0 n hn
    calc θ n * euclideanNorm (L.flux q x - L.flux (G n) x)
        ≤ θ n * (Λ * euclideanNorm (q - G n)) := mul_le_mul_of_nonneg_left hL hθn
      _ ≤ θ n * (Λ * (∑ m ∈ S, θ m * euclideanNorm (G m - G n) +
            (1 - η) * euclideanNorm (G n) + euclideanNorm e)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB hΛ) hθn
      _ = _ := by ring
  rw [hid]
  have hsum : euclideanNorm (∑ n ∈ S, θ n • (L.flux q x - L.flux (G n) x)) ≤
      Λ * ∑ n ∈ S, θ n * (∑ m ∈ S, θ m * euclideanNorm (G m - G n) +
        (1 - η) * euclideanNorm (G n) + euclideanNorm e) := by
    rw [Finset.mul_sum]
    exact (euclideanNorm_sum_le_sum _ _).trans (Finset.sum_le_sum hterm)
  have htri := euclideanNorm_add_le (∑ n ∈ S, θ n • (L.flux q x - L.flux (G n) x))
    ((1 - η) • (L.flux q x - F))
  rw [euclideanNorm_smul_of_nonneg h1η] at htri
  linarith

end Lagrangian

end QSH
