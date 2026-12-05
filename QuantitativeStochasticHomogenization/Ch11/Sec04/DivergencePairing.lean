import QuantitativeStochasticHomogenization.Ch01.Sec02SubadditiveQuantity
import QuantitativeStochasticHomogenization.Ch01.Sec04.DivCurlIdentity

/-!
# Weakly divergence-free fields pair to zero with gradients of `H¹₀`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 11, proof of Theorem 11.10, Step 7: a field `F ∈ L²(U)` with `∇ · F = 0` weakly in `U`
satisfies `∫_U F · ∇χ = 0` for every `χ ∈ H¹₀(U)`.

The identity holds for the smooth compactly supported approximants of `χ` by the definition of the
weak divergence, and passes to the limit by the Cauchy–Schwarz-type bound
`|∫_U F · G| ≤ (t / 2) ∫_U |F|² + (1 / (2 t)) ∫_U |G|²`.
-/

open MeasureTheory Filter
open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ}

private theorem abs_dot_le_mul_add {t : ℝ} (ht : 0 < t) (x y : Vec d) :
    |dot x y| ≤ t / 2 * euclideanSq x + t⁻¹ / 2 * euclideanSq y := by
  have key : ∀ a b : ℝ, |a * b| ≤ t / 2 * (a * a) + t⁻¹ / 2 * (b * b) := by
    intro a b
    have h1 : t / 2 * (a * a) + t⁻¹ / 2 * (b * b) - |a * b| =
        t⁻¹ / 2 * (t * |a| - |b|) ^ 2 := by
      rw [abs_mul, ← abs_mul_abs_self a, ← abs_mul_abs_self b]
      field_simp
      ring
    nlinarith [mul_nonneg (inv_nonneg.2 ht.le) (sq_nonneg (t * |a| - |b|))]
  calc |dot x y| ≤ ∑ i, |x i * y i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, (t / 2 * (x i * x i) + t⁻¹ / 2 * (y i * y i)) :=
        Finset.sum_le_sum fun i _ => key _ _
    _ = _ := by simp only [euclideanSq, dot, Finset.sum_add_distrib, Finset.mul_sum]

/-- A weakly divergence-free field in `L²(U)` is orthogonal to the gradients of `H¹₀(U)`:
`∫_U F · ∇χ = 0`. -/
theorem HasWeakDivergence.setIntegral_dot_eq_zero_of_H01 {U : Set (Vec d)} {F : Vec d → Vec d}
    (hF : MemLp F 2 (volume.restrict U)) (hdiv : HasWeakDivergence U F (fun _ => 0))
    {χ : Vec d → ℝ} {h : Vec d → Vec d} (hχ : H01 U χ h) :
    ∫ x in U, dot (F x) (h x) = 0 := by
  obtain ⟨-, hh, -, v, hv, -, hvg⟩ := hχ
  obtain ⟨g, hg⟩ : ∃ g : ℕ → Vec d → Vec d, ∀ n x, g n x = h x - gradient (v n) x :=
    ⟨fun n x => h x - gradient (v n) x, fun _ _ => rfl⟩
  have hgrad : ∀ n, MemLp (gradient (v n)) 2 (volume.restrict U) := fun n =>
    memLp_pi_iff.mpr fun i =>
      (isSpatialTest_coordinateDerivative (hv n) i).1.continuous.memLp_of_hasCompactSupport
        (isSpatialTest_coordinateDerivative (hv n) i).2.1
  have hgm : ∀ n, MemLp (g n) 2 (volume.restrict U) := fun n => by
    have : g n = fun x => h x - gradient (v n) x := funext (hg n)
    rw [this]
    exact hh.sub (hgrad n)
  have hzero : ∀ n, ∫ x in U, dot (F x) (gradient (v n) x) = 0 := fun n => by
    simpa using hdiv.2.2 (v n) (hv n)
  have hI : ∀ n, ∫ x in U, dot (F x) (h x) = ∫ x in U, dot (F x) (g n x) := fun n => by
    have e : ∀ x, dot (F x) (g n x) = dot (F x) (h x) - dot (F x) (gradient (v n) x) := by
      intro x
      simp only [hg, dot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    simp_rw [e]
    rw [integral_sub (integrable_dot_of_memLp_two hF hh)
      (integrable_dot_of_memLp_two hF (hgrad n)), hzero n, sub_zero]
  have hA : Integrable (fun x => euclideanSq (F x)) (volume.restrict U) :=
    integrable_dot_of_memLp_two hF hF
  have hB : ∀ n, Integrable (fun x => euclideanSq (g n x)) (volume.restrict U) := fun n =>
    integrable_dot_of_memLp_two (hgm n) (hgm n)
  have hbound : ∀ t : ℝ, 0 < t → ∀ n, |∫ x in U, dot (F x) (h x)| ≤
      t / 2 * (∫ x in U, euclideanSq (F x)) + t⁻¹ / 2 * (∫ x in U, euclideanSq (g n x)) := by
    intro t ht n
    have hmid : ‖∫ x in U, dot (F x) (g n x)‖ ≤
        ∫ x in U, (t / 2 * euclideanSq (F x) + t⁻¹ / 2 * euclideanSq (g n x)) :=
      norm_integral_le_of_norm_le ((hA.const_mul (t / 2)).add ((hB n).const_mul (t⁻¹ / 2)))
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs]
          exact abs_dot_le_mul_add ht (F x) (g n x))
    rw [integral_add (hA.const_mul _) ((hB n).const_mul _), integral_const_mul,
      integral_const_mul] at hmid
    rw [hI n, ← Real.norm_eq_abs]
    exact hmid
  have hlim : Tendsto (fun n => ∫ x in U, euclideanSq (g n x)) atTop (𝓝 0) := by
    refine hvg.congr fun n => integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hg, euclideanSq, dot, Pi.sub_apply]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hall : ∀ t : ℝ, 0 < t →
      |∫ x in U, dot (F x) (h x)| ≤ t / 2 * (∫ x in U, euclideanSq (F x)) := by
    intro t ht
    have hlim' : Tendsto (fun n => t / 2 * (∫ x in U, euclideanSq (F x)) +
        t⁻¹ / 2 * (∫ x in U, euclideanSq (g n x))) atTop
        (𝓝 (t / 2 * (∫ x in U, euclideanSq (F x)) + t⁻¹ / 2 * 0)) :=
      tendsto_const_nhds.add (hlim.const_mul _)
    simpa using ge_of_tendsto' hlim' (hbound t ht)
  have hA0 : 0 ≤ ∫ x in U, euclideanSq (F x) :=
    integral_nonneg fun x => by
      unfold euclideanSq dot
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  by_contra hne
  have hpos : 0 < |∫ x in U, dot (F x) (h x)| := abs_pos.2 hne
  have h1 := hall (|∫ x in U, dot (F x) (h x)| / ((∫ x in U, euclideanSq (F x)) + 1))
    (div_pos hpos (by linarith))
  have h2 : |∫ x in U, dot (F x) (h x)| / ((∫ x in U, euclideanSq (F x)) + 1) / 2 *
      (∫ x in U, euclideanSq (F x)) < |∫ x in U, dot (F x) (h x)| := by
    rw [div_div, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  exact absurd h1 (not_le.2 h2)

end QSH
