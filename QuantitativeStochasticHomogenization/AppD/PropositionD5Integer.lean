import QuantitativeStochasticHomogenization.AppD.LiftingObservation

/-!
# Appendix D: Proposition D.5 for `α ∈ ℕ`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Appendix D, Proposition D.5 (AKM.txt 29997-30017): for `q ∈ (1, ∞)`, `k ∈ ℕ` and `α ∈ ℕ` with
`α < k`,
`‖u‖_{W^{α,q}(ℝ^d)} ⩽ C ‖u‖_{L^q(ℝ^d)}
  + C (∫_{ℝ^d} (∫_0^1 (t^{(k−α)/2} |∇^k Φ(t, ·) ∗ u|(x))² dt/t)^{q/2} dx)^{1/q}`.

The book's proof (AKM.txt 30018-30036): "We simply observe that
`‖u‖_{W^{α,q}} ⩽ C ‖u‖_{L^q} + ‖∇^k u‖_{W^{α−k,q}}`" (not proved in the book; the first conjunct of
the named input `liftingObservation_statement`, AppD/LiftingObservation.lean, taken here as a
hypothesis), then "By Proposition D.1, for `α ∈ ℕ`", the first inequality of (D.1) applied to
`∇^k u` with the order `k − α` (`propositionD1_integer_lower`, the distribution `∂_w u` in the class
of Remark B.6 with `S = {w}`, `f_w = u`), and `Φ(t, ·) ∗ ∇^k u = ∇^k Φ(t, ·) ∗ u`
(`∂_w Φ(t, ·) ∗ u` for each word `w`, by the definition of `distribHeatFlow`). The last step,
`|∂_w Φ(t, ·) ∗ u| ⩽ |∇^k Φ(t, ·) ∗ u|` for each of the `d^k` words `w` and the sum over `w`, is
the passage from the components of the tensor `∇^k u` to its norm.

Filled gap: the passage from the components `∂_w` of `∇^k u` to the norm `|∇^k·|` (one word `≤`
the sum of squares, `sq_kconv_heatKernelDeriv_le_heatGradSq`, then the sum over the `d^k` words).
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **Proposition D.5 for `α ∈ ℕ`, from the observation of its proof** (AKM.txt 29997-30036): for
`q ∈ (1, ∞)` and `α, k ∈ ℕ` with `α < k`, if
`‖u‖_{W^{α,q}(ℝ^d)} ⩽ C₀ (‖u‖_{L^q(ℝ^d)} + ∑_{|w| = k} ‖∂_w u‖_{W^{α−k,q}(ℝ^d)})` for every
`u ∈ W^{α,q}(ℝ^d)` given with its weak derivatives (the book's observation, the first conjunct of
`liftingObservation_statement` at `(q, k, α)`, with `C₀` on both terms, not proved in the book; for
`u ∉ W^{α,q}(ℝ^d)` it says that the right-hand side is infinite), then
`‖u‖_{W^{α,q}(ℝ^d)} ⩽ C ‖u‖_{L^q(ℝ^d)}
  + C (∫_{ℝ^d} (∫_0^1 (t^{(k−α)/2} |∇^k Φ(t, ·) ∗ u|(x))² dt/t)^{q/2} dx)^{1/q}`.

Form: `(t^{(k−α)/2} |∇^k Φ(t, ·) ∗ u|(x))² = t^{k−α} heatGradSq k t u x`, with `heatGradSq` the
squared norm of the tensor `∇^k Φ(t, ·) ∗ u` and `t ^ (k − α)` a natural power, as in
`heatSquareFunctionDistrib`. This is the `L²(dt/t)` square function of (D.1), not the `L^q(dt/t)`
form of the case `α ∉ ℕ`. The case `α = 0` (`W^{0,q} = L^q`) is included.

Filled gap: the passage from the components `∂_w` of `∇^k u` to the norm `|∇^k·|` (one word `≤`
the sum of squares, `sq_kconv_heatKernelDeriv_le_heatGradSq`, then the sum over the `d^k` words). -/
theorem propositionD5_integer_of_lifting (α : ℕ) {k : ℕ} (hk : α < k) {q : ℝ} (hq : 1 < q)
    (hlift : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (u : Vec d → ℝ) (G : List (Fin d) → Vec d → ℝ),
      IsSobolevFamilyLp q α u G →
      integerSobolevFamilyNorm α q G ≤ ENNReal.ofReal C₀ *
        (eLpNorm u (ENNReal.ofReal q) volume +
          ∑ w : Fin k → Fin d,
            negativeIntegerSobolevNormDistrib (k - α) q {List.ofFn w} (fun _ => u))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : Vec d → ℝ) (G : List (Fin d) → Vec d → ℝ),
      IsSobolevFamilyLp q α u G →
      integerSobolevFamilyNorm α q G ≤ ENNReal.ofReal C * eLpNorm u (ENNReal.ofReal q) volume +
        ENNReal.ofReal C * (∫⁻ x, (∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ (k - α) / t) *
          ENNReal.ofReal (heatGradSq k t u x)) ^ (q / 2)) ^ (1 / q) := by
  -- the observation (hypothesis) and the first inequality of (D.1) at the order `k − α ≥ 1`
  obtain ⟨C₀, hC₀, hl⟩ := hlift
  obtain ⟨C₁, hC₁, hD1⟩ := propositionD1_integer_lower (d := d) (k - α) (by omega) q hq
  have hq0 : 0 < q := by linarith
  refine ⟨C₀ * (1 + (d : ℝ) ^ k * C₁), by positivity, fun u G hS => ?_⟩
  have hu : MemLp u (ENNReal.ofReal q) volume := by
    have h := hS.memLp [] (Nat.zero_le _)
    rwa [hS.nil] at h
  set Rr := (∫⁻ x, (∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ (k - α) / t) *
    ENNReal.ofReal (heatGradSq k t u x)) ^ (q / 2)) ^ (1 / q) with hRr
  -- `Φ(t, ·) ∗ ∂_w u = ∂_w Φ(t, ·) ∗ u`
  have hheat : ∀ (l : List (Fin d)) (t : ℝ),
      distribHeatFlow {l} (fun _ => u) t = kconv (heatKernelDeriv t l) u := fun l t => by
    funext x
    simp [distribHeatFlow]
  -- Proposition D.1 for each `∂_w u`, then `|∂_w Φ(t, ·) ∗ u| ⩽ |∇^k Φ(t, ·) ∗ u|`
  have hw : ∀ w : Fin k → Fin d,
      negativeIntegerSobolevNormDistrib (k - α) q {List.ofFn w} (fun _ => u) ≤
        ENNReal.ofReal C₁ * Rr := by
    intro w
    refine (hD1 {List.ofFn w} (fun _ => u) (fun _ _ => hu)).trans (mul_le_mul' le_rfl ?_)
    unfold heatSquareFunctionDistrib
    rw [hRr]
    refine ENNReal.rpow_le_rpow (lintegral_mono fun x => ENNReal.rpow_le_rpow
      (setLIntegral_mono' measurableSet_Ioc fun t _ => mul_le_mul' le_rfl
        (ENNReal.ofReal_le_ofReal ?_)) (by positivity)) (one_div_nonneg.mpr hq0.le)
    rw [hheat]
    have h := sq_kconv_heatKernelDeriv_le_heatGradSq t u (List.ofFn w) x
    rwa [List.length_ofFn] at h
  -- the sum over the `d^k` words
  have hsum : ∑ _w : Fin k → Fin d, ENNReal.ofReal C₁ * Rr =
      (d : ℝ≥0∞) ^ k * (ENNReal.ofReal C₁ * Rr) := by
    simp [Finset.card_univ]
  have hle1 : C₀ ≤ C₀ * (1 + (d : ℝ) ^ k * C₁) :=
    le_mul_of_one_le_right hC₀ (le_add_of_nonneg_right (by positivity))
  have hle2 : C₀ * ((d : ℝ) ^ k * C₁) ≤ C₀ * (1 + (d : ℝ) ^ k * C₁) :=
    mul_le_mul_of_nonneg_left (by linarith) hC₀
  calc integerSobolevFamilyNorm α q G
      ≤ ENNReal.ofReal C₀ * (eLpNorm u (ENNReal.ofReal q) volume +
          ∑ w : Fin k → Fin d,
            negativeIntegerSobolevNormDistrib (k - α) q {List.ofFn w} (fun _ => u)) := hl u G hS
    _ ≤ ENNReal.ofReal C₀ * (eLpNorm u (ENNReal.ofReal q) volume +
          ∑ _w : Fin k → Fin d, ENNReal.ofReal C₁ * Rr) :=
        mul_le_mul' le_rfl (add_le_add le_rfl (Finset.sum_le_sum fun w _ => hw w))
    _ = ENNReal.ofReal C₀ * eLpNorm u (ENNReal.ofReal q) volume +
          ENNReal.ofReal (C₀ * ((d : ℝ) ^ k * C₁)) * Rr := by
        rw [hsum, ENNReal.ofReal_mul hC₀, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_pow (Nat.cast_nonneg d), ENNReal.ofReal_natCast]
        ring
    _ ≤ _ := add_le_add (mul_le_mul' (ENNReal.ofReal_le_ofReal hle1) le_rfl)
        (mul_le_mul' (ENNReal.ofReal_le_ofReal hle2) le_rfl)

end QSH
