import QuantitativeStochasticHomogenization.AppD.PropositionD1Distribution

/-!
# Appendix D: Proposition D.1 for derivatives of `L^p` functions, and Proposition D.5

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Appendix D, Proposition D.5: for `q ∈ (1, ∞)`, `k ∈ ℕ` and `α ∈ (0, ∞) \ ℕ` with `α < k`,
`‖u‖_{W^{α,q}(ℝ^d)} ≤ C ‖u‖_{L^q(ℝ^d)} + C (∫_0^1 (t^{(k-α)/2} ‖∇^k Φ(t, ·) ∗ u‖_{L^q(ℝ^d)})^q dt/t)^{1/q}`.

The book's proof applies the first inequality of (D.2) to the distribution `∇^k u ∈ W^{α-k,q}(ℝ^d)`
after the observation `‖u‖_{W^{α,q}} ≤ C ‖u‖_{L^q} + ‖∇^k u‖_{W^{α-k,q}}`, which it does not prove.

This file proves the first inequality of (D.2) for a derivative `∂^l u` of `u ∈ L^p(ℝ^d)`
(`propositionD1_fractional_foldr`), with the norm `sup |∫ u ∂^l g|` of `∂^l u` in
`W^{-(m+β),p}(ℝ^d)` (`negativeFractionalSobolevNormDeriv`): it is Proposition D.1 applied to the
distribution `∂^l u` directly, as printed (AKM.txt 30024-30046), the case `S = {l}`, `f_l = u` of
`propositionD1_distribution` (`u ∗ Φ(t, ·) = ∂^l Φ(t, ·) ∗ u`). Proposition D.5 follows from the
book's observation, taken as a hypothesis (`propositionD5_fractional_of_lifting`).
-/

open MeasureTheory Filter Set
open scoped ENNReal Topology ContDiff Convolution Nat

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Proposition D.1 for `∂^l u` -/

/-- The norm of `∂^l u` in `W^{-(m+β),p}(ℝ^d)` for `u ∈ L^p(ℝ^d)`: the supremum of `|∫ u ∂^l g|`
over `g ∈ C_c^∞(ℝ^d)` with `‖g‖_{W^{m+β,p/(p-1)}(ℝ^d)} ≤ 1` (the pairing `⟨∂^l u, g⟩` is
`(-1)^{|l|} ∫ u ∂^l g`). -/
def negativeFractionalSobolevNormDeriv (m : ℕ) (β p : ℝ) (l : List (Fin d)) (u : Vec d → ℝ) :
    ℝ≥0∞ :=
  ⨆ g : {g : Vec d → ℝ // ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      fractionalSobolevNorm m β (p / (p - 1)) g ≤ 1},
    ENNReal.ofReal |∫ x, u x * l.foldr coordinateDerivative g.1 x|

/-- **Proposition D.1, the first inequality of (D.2), for `∂^l u`**: for `p ∈ (1, ∞)` and
`α = m + β`, `β ∈ (0, 1)`, there is `C` such that for every `u ∈ L^p(ℝ^d)` and every list of
coordinates `l`, `‖∂^l u‖_{W^{-α,p}(ℝ^d)} ≤ C (∫_0^1 (t^{α/2} ‖∂^l Φ(t, ·) ∗ u‖_{L^p})^p dt/t)^{1/p}`. -/
theorem propositionD1_fractional_foldr (m : ℕ) {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) {p : ℝ}
    (hp : 1 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (l : List (Fin d)) (u : Vec d → ℝ), MemLp u (ENNReal.ofReal p) volume →
      negativeFractionalSobolevNormDeriv m β p l u ≤ ENNReal.ofReal C *
        (∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ (p * (m + β) / 2) / t) *
          ∫⁻ x, ‖kconv (heatKernelDeriv t l) u x‖ₑ ^ p) ^ (1 / p) := by
  obtain ⟨C, hC, h⟩ := propositionD1_distribution (d := d) m hβ hβ1 hp
  refine ⟨C, hC, fun l u hu => ?_⟩
  have h1 := h {l} (fun _ => u) (fun _ _ => hu)
  have hpair : ∀ g, |distribPairing {l} (fun _ => u) g| =
      |∫ x, u x * l.foldr coordinateDerivative g x| := fun g => by
    simp [distribPairing, abs_mul]
  have hheat : ∀ t, distribHeatFlow {l} (fun _ => u) t = kconv (heatKernelDeriv t l) u :=
    fun t => by
      funext x
      simp [distribHeatFlow]
  unfold negativeFractionalSobolevNormDeriv
  simpa only [negativeFractionalSobolevNormDistrib, hpair, hheat] using h1

/-! ## Proposition D.5 -/

/-- The norm (B.3) of `W^{m+β,q}(ℝ^d)` of `u ∈ W^{m,q}(ℝ^d)` given with its weak derivatives `G`:
`∑_{j ≤ m} ∑_{|w| = j} ‖G w‖_{L^q(ℝ^d)} + ∑_{|w| = m} [G w]_{W^{β,q}(ℝ^d)}`. -/
def fractionalSobolevFamilyNorm (m : ℕ) (β q : ℝ) (G : List (Fin d) → Vec d → ℝ) : ℝ≥0∞ :=
  (∑ j ∈ Finset.range (m + 1), ∑ w : Fin j → Fin d,
      eLpNorm (G (List.ofFn w)) (ENNReal.ofReal q) volume) +
    fractionalSobolevSeminorm m β q G

/-- **Proposition D.5 for `α ∉ ℕ`, from the observation of its proof**: for `q ∈ (1, ∞)`,
`α = m + β` with `β ∈ (0, 1)` and `k ∈ ℕ` with `α < k`, if
`‖u‖_{W^{α,q}(ℝ^d)} ≤ C₀ (‖u‖_{L^q(ℝ^d)} + ∑_{|w| = k} ‖∂_w u‖_{W^{α-k,q}(ℝ^d)})` for every
`u ∈ W^{m,q}(ℝ^d)` given with its weak derivatives (the book's observation, with `C₀` on both terms,
not proved in the book; for `u ∉ W^{α,q}(ℝ^d)` it says that the right-hand side is infinite), then
`‖u‖_{W^{α,q}(ℝ^d)} ≤ C ‖u‖_{L^q(ℝ^d)} + C (∫_0^1 (t^{(k-α)/2} ‖∇^k Φ(t, ·) ∗ u‖_{L^q(ℝ^d)})^q dt/t)^{1/q}`.

Filled gap: the passage from the components `∂_w` of `∇^k u` to the norm `|∇^k·|` (one word `≤`
the sum of squares, `sq_kconv_heatKernelDeriv_le_heatGradSq`, then the sum over the `d^k` words). -/
theorem propositionD5_fractional_of_lifting (m : ℕ) {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) {k : ℕ}
    (hk : m < k) {q : ℝ} (hq : 1 < q)
    (hlift : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (u : Vec d → ℝ) (G : List (Fin d) → Vec d → ℝ),
      IsSobolevFamilyLp q m u G →
      fractionalSobolevFamilyNorm m β q G ≤ ENNReal.ofReal C₀ *
        (eLpNorm u (ENNReal.ofReal q) volume +
          ∑ w : Fin k → Fin d, negativeFractionalSobolevNormDeriv (k - m - 1) (1 - β) q
            (List.ofFn w) u)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : Vec d → ℝ) (G : List (Fin d) → Vec d → ℝ),
      IsSobolevFamilyLp q m u G →
      fractionalSobolevFamilyNorm m β q G ≤ ENNReal.ofReal C * eLpNorm u (ENNReal.ofReal q) volume +
        ENNReal.ofReal C * (∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ (q * (k - (m + β)) / 2) / t) *
          ∫⁻ x, ENNReal.ofReal (Real.sqrt (heatGradSq k t u x)) ^ q) ^ (1 / q) := by
  obtain ⟨C₀, hC₀, hl⟩ := hlift
  obtain ⟨C₁, hC₁, hD1⟩ := propositionD1_fractional_foldr (d := d) (k - m - 1) (sub_pos.mpr hβ1)
    (by linarith : 1 - β < 1) hq
  have hq0 : 0 < q := by linarith
  have hcast : ((k - m - 1 : ℕ) : ℝ) = (k : ℝ) - m - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k - m), Nat.cast_sub hk.le, Nat.cast_one]
  have hexp : ((k - m - 1 : ℕ) : ℝ) + (1 - β) = k - (m + β) := by
    rw [hcast]
    ring
  refine ⟨C₀ * (1 + (d : ℝ) ^ k * C₁), by positivity, fun u G hS => ?_⟩
  have hu : MemLp u (ENNReal.ofReal q) volume := by
    have h := hS.memLp [] (Nat.zero_le _)
    rwa [hS.nil] at h
  set Rr := (∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ (q * (k - (m + β)) / 2) / t) *
    ∫⁻ x, ENNReal.ofReal (Real.sqrt (heatGradSq k t u x)) ^ q) ^ (1 / q) with hRr
  have hw : ∀ w : Fin k → Fin d,
      negativeFractionalSobolevNormDeriv (k - m - 1) (1 - β) q (List.ofFn w) u ≤
        ENNReal.ofReal C₁ * Rr := by
    intro w
    refine (hD1 (List.ofFn w) u hu).trans (mul_le_mul' le_rfl
      (ENNReal.rpow_le_rpow ?_ (one_div_nonneg.mpr hq0.le)))
    rw [hexp]
    refine setLIntegral_mono' measurableSet_Ioc fun t _ => mul_le_mul' le_rfl
      (lintegral_mono fun x => ENNReal.rpow_le_rpow ?_ hq0.le)
    rw [Real.enorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    have h := sq_kconv_heatKernelDeriv_le_heatGradSq t u (List.ofFn w) x
    rwa [List.length_ofFn] at h
  have hsum : ∑ _w : Fin k → Fin d, ENNReal.ofReal C₁ * Rr =
      (d : ℝ≥0∞) ^ k * (ENNReal.ofReal C₁ * Rr) := by
    simp [Finset.card_univ]
  have hle1 : C₀ ≤ C₀ * (1 + (d : ℝ) ^ k * C₁) :=
    le_mul_of_one_le_right hC₀ (le_add_of_nonneg_right (by positivity))
  have hle2 : C₀ * ((d : ℝ) ^ k * C₁) ≤ C₀ * (1 + (d : ℝ) ^ k * C₁) :=
    mul_le_mul_of_nonneg_left (by linarith) hC₀
  calc fractionalSobolevFamilyNorm m β q G
      ≤ ENNReal.ofReal C₀ * (eLpNorm u (ENNReal.ofReal q) volume +
          ∑ w : Fin k → Fin d, negativeFractionalSobolevNormDeriv (k - m - 1) (1 - β) q
            (List.ofFn w) u) := hl u G hS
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
