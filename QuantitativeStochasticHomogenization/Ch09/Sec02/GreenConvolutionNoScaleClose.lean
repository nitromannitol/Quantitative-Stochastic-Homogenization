import QuantitativeStochasticHomogenization.Ch08.Sec05.Lemma819Far

/-!
# (8.60) without the scale: the end of Steps 3 and 4 for a general weight (FILL c95f; batch b26)

Armstrong–Kuusi–Mourrat, proof of Lemma 8.19, the end of Step 3 (AKM.txt 20458-20537: (8.64),
(8.61) again and the semigroup property) and of Step 4 ((8.66), "the same argument as in the end
of Step 3", AKM.txt 20556-20603), written once for a centre `c` and scale `τ` of the balls and the
other time `u`:

if `⨍_{B_{r√τ}(c)} H^q ≤ M u^{-(q-1)d/2} ⨍_{B_{r√τ}(c)} Φ(u/(qα), · - c')` for every `r > 1`
(the form of (8.65) and (8.67)), then
`∫ Φ(τ/β, c - z) |g(z)| H(z) dz ≤ C M^{1/q} ((τ+u)/u)^{d/(2p)} (τ + u)^{-d/2}
  exp(-α|c - c'|²/(4(τ+u))) (∫_1^∞ r^{d+1} e^{-p(β-α)r²/8} ‖g‖^p_{L̲^p(B_{r√τ}(c))} dr)^{1/p}`,
and the case `p = ∞` (Hölder with `q = 1`). Step 3 is `(τ, u, c, c') = (s, t, y, x)`, Step 4 is
`(t, s, x, y)`. The proofs are those of `lemma819_far_green_finite` and `lemma819_far_green_top`
(`Ch08/Sec05/Lemma819Far.lean`) after their pointwise step: Hölder
(`lintegral_heatKernel_mul_le_holder_far`, `lintegral_heatKernel_mul_le_sup_far`), the closing step
(`lintegral_average_le_heatKernel_far`) and the exponent bookkeeping (`rpow_closing_far`).
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **The end of Steps 3 and 4, `p < ∞`** (AKM.txt 20519-20537, 20603), for a weight `H` with the
averaged bound of (8.65)/(8.67) on the balls `B_{r√τ}(c)`, `r > 1`. -/
theorem lintegral_heatKernel_mul_le_noScale_finite (hd : 1 ≤ d) {α β p q : ℝ} (hα : 0 < α)
    (hαβ : α < β) (hpq : p.HolderConjugate q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (τ u : ℝ), 0 < τ → 0 < u → ∀ (c c' : Vec d) (g : Vec d → ℝ),
      Measurable g → ∀ H : Vec d → ℝ≥0∞, AEMeasurable H volume → ∀ M : ℝ, 0 ≤ M →
      (∀ r : ℝ, 1 < r →
        (volume (ball c (r * Real.sqrt τ)))⁻¹ * ∫⁻ w in ball c (r * Real.sqrt τ), H w ^ q ≤
          ENNReal.ofReal (M * u ^ (-((q - 1) * d) / 2)) *
            ((volume (ball c (r * Real.sqrt τ)))⁻¹ * ∫⁻ w in ball c (r * Real.sqrt τ),
              ENNReal.ofReal (euclideanHeatKernel (u / (q * α)) (w - c')))) →
      ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (τ / β) (c - z)) * (‖g z‖ₑ * H z) ≤
        ENNReal.ofReal (C * M ^ (1 / q) * ((τ + u) ^ (-(d : ℝ) / 2) *
            Real.exp (-(α * euclideanSq (c - c')) / (4 * (τ + u))))) *
          (ENNReal.ofReal (((τ + u) / u) ^ ((d : ℝ) / (2 * p))) *
            (∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (r ^ (d + 1) *
                Real.exp (-(p * (β - α) * r ^ 2) / 8)) *
              normalizedLqNorm (ball c (r * Real.sqrt τ)) p (fun z => ‖g z‖ₑ) ^ p) ^ (1 / p)) := by
  have hp := hpq.pos
  have hq := hpq.symm.pos
  have hqα : 0 < q * α := mul_pos hq hα
  obtain ⟨CA, hCA, hA⟩ := lintegral_heatKernel_mul_le_holder_far hd hα hαβ hpq
  obtain ⟨CB, hCB, hB⟩ := lintegral_average_le_heatKernel_far hd hqα
  set k : ℝ := CB * (4 * Real.pi / (q * α)) ^ (-(d : ℝ) / 2) with hk
  have hk0 : 0 < k := by positivity
  refine ⟨CA * k ^ (1 / q), by positivity, fun τ u hτ hu c c' g hg H hH M hM hball => ?_⟩
  have hτu : 0 < τ + u := by linarith
  set T := (∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (r ^ (d + 1) *
      Real.exp (-(p * (β - α) * r ^ 2) / 8)) *
    normalizedLqNorm (ball c (r * Real.sqrt τ)) p (fun z => ‖g z‖ₑ) ^ p) ^ (1 / p) with hT
  set Mu : ℝ := M * u ^ (-((q - 1) * d) / 2) with hMu
  have hMu0 : 0 ≤ Mu := by positivity
  have hX : ∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(q * α * r ^ 2) / 4)) *
        normalizedLqNorm (ball c (r * Real.sqrt τ)) q H ^ q ≤
      ENNReal.ofReal Mu * ENNReal.ofReal CB *
        ENNReal.ofReal (euclideanHeatKernel (τ / (q * α) + u / (q * α)) (c - c')) := by
    simp_rw [normalizedLqNorm_rpow_self_far _ hq H]
    exact hB τ hτ c c' (u / (q * α)) (div_pos hu hqα) (fun w => H w ^ q) (ENNReal.ofReal Mu)
      hball
  set E := Real.exp (-(α * euclideanSq (c - c')) / (4 * (τ + u))) with hE
  have hΦ : euclideanHeatKernel (τ / (q * α) + u / (q * α)) (c - c') =
      (4 * Real.pi / (q * α)) ^ (-(d : ℝ) / 2) * (τ + u) ^ (-(d : ℝ) / 2) * E ^ q := by
    rw [show τ / (q * α) + u / (q * α) = (τ + u) / (q * α) by ring,
      euclideanHeatKernel_div_eq_rpow_far hqα hτu, hE, ← Real.exp_mul]
    congr 2
    ring
  have hΦ0 : 0 ≤ euclideanHeatKernel (τ / (q * α) + u / (q * α)) (c - c') :=
    euclideanHeatKernel_nonneg (by positivity) _
  have hprod : Mu * CB * euclideanHeatKernel (τ / (q * α) + u / (q * α)) (c - c') =
      (M * k) * u ^ (-((q - 1) * d) / 2) * (τ + u) ^ (-(d : ℝ) / 2) * E ^ q := by
    rw [hΦ, hMu, hk]
    ring
  have hclose := rpow_closing_far (d := d) hpq (mul_nonneg hM hk0.le) hu hτu (Real.exp_pos _).le
    (E := E)
  have hW : (Mu * CB * euclideanHeatKernel (τ / (q * α) + u / (q * α)) (c - c')) ^ (1 / q) =
      M ^ (1 / q) * k ^ (1 / q) * ((τ + u) ^ (-(d : ℝ) / 2) * E) *
        ((τ + u) / u) ^ ((d : ℝ) / (2 * p)) := by
    rw [hprod, hclose, Real.mul_rpow hM hk0.le]
  have hpre0 : 0 ≤ ((τ + u) / u) ^ ((d : ℝ) / (2 * p)) := by positivity
  calc ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (τ / β) (c - z)) * (‖g z‖ₑ * H z)
      ≤ ENNReal.ofReal CA *
          (∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(q * α * r ^ 2) / 4)) *
            normalizedLqNorm (ball c (r * Real.sqrt τ)) q H ^ q) ^ (1 / q) * T :=
        hA τ hτ c g hg H hH
    _ ≤ ENNReal.ofReal CA * (ENNReal.ofReal Mu * ENNReal.ofReal CB *
          ENNReal.ofReal (euclideanHeatKernel (τ / (q * α) + u / (q * α)) (c - c'))) ^ (1 / q) *
          T := by
        gcongr
    _ = ENNReal.ofReal (CA * (M ^ (1 / q) * k ^ (1 / q) * ((τ + u) ^ (-(d : ℝ) / 2) * E) *
          ((τ + u) / u) ^ ((d : ℝ) / (2 * p)))) * T := by
        rw [← ENNReal.ofReal_mul hMu0, ← ENNReal.ofReal_mul (mul_nonneg hMu0 hCB.le),
          ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (mul_nonneg hMu0 hCB.le) hΦ0)
            (one_div_nonneg.2 hq.le), hW, ← ENNReal.ofReal_mul hCA.le]
    _ = _ := by
        rw [← mul_assoc (ENNReal.ofReal (CA * k ^ (1 / q) * M ^ (1 / q) *
          ((τ + u) ^ (-(d : ℝ) / 2) * E))), ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        ring

/-- **The end of Steps 3 and 4, `p = ∞`** (Hölder with `q = 1`, plan E7), for a weight `H` with
`⨍_{B_{r√τ}(c)} H ≤ M ⨍_{B_{r√τ}(c)} Φ(u/α, · - c')`, `r > 1`:
`∫ Φ(τ/β, c - z) |g(z)| H(z) dz ≤ C M (τ + u)^{-d/2} exp(-α|c - c'|²/(4(τ+u)))
  sup_{r ≥ 1} e^{-(β-α)r²/8} ‖g‖_{L^∞(B_{r√τ}(c))}`. -/
theorem lintegral_heatKernel_mul_le_noScale_top (hd : 1 ≤ d) {α β : ℝ} (hα : 0 < α)
    (hαβ : α < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ (τ u : ℝ), 0 < τ → 0 < u → ∀ (c c' : Vec d) (g : Vec d → ℝ),
      Measurable g → ∀ H : Vec d → ℝ≥0∞, AEMeasurable H volume → ∀ M : ℝ, 0 ≤ M →
      (∀ r : ℝ, 1 < r →
        (volume (ball c (r * Real.sqrt τ)))⁻¹ * ∫⁻ w in ball c (r * Real.sqrt τ), H w ≤
          ENNReal.ofReal M * ((volume (ball c (r * Real.sqrt τ)))⁻¹ *
            ∫⁻ w in ball c (r * Real.sqrt τ),
              ENNReal.ofReal (euclideanHeatKernel (u / α) (w - c')))) →
      ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (τ / β) (c - z)) * (‖g z‖ₑ * H z) ≤
        ENNReal.ofReal (C * M * ((τ + u) ^ (-(d : ℝ) / 2) *
            Real.exp (-(α * euclideanSq (c - c')) / (4 * (τ + u))))) *
          ⨆ (r : ℝ) (_ : 1 ≤ r), ENNReal.ofReal (Real.exp (-((β - α) * r ^ 2) / 8)) *
            eLpNorm g ∞ (volume.restrict (ball c (r * Real.sqrt τ))) := by
  obtain ⟨CA, hCA, hA⟩ := lintegral_heatKernel_mul_le_sup_far hd hα hαβ
  obtain ⟨CB, hCB, hB⟩ := lintegral_average_le_heatKernel_far hd hα
  refine ⟨CA * CB * (4 * Real.pi / α) ^ (-(d : ℝ) / 2), by positivity,
    fun τ u hτ hu c c' g hg H hH M hM hball => ?_⟩
  have hτu : 0 < τ + u := by linarith
  have hX := hB τ hτ c c' (u / α) (div_pos hu hα) H (ENNReal.ofReal M) hball
  have hΦ : euclideanHeatKernel (τ / α + u / α) (c - c') =
      (4 * Real.pi / α) ^ (-(d : ℝ) / 2) * (τ + u) ^ (-(d : ℝ) / 2) *
        Real.exp (-(α * euclideanSq (c - c')) / (4 * (τ + u))) := by
    rw [show τ / α + u / α = (τ + u) / α by ring, euclideanHeatKernel_div_eq_rpow_far hα hτu]
  calc ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (τ / β) (c - z)) * (‖g z‖ₑ * H z)
      ≤ ENNReal.ofReal CA *
          (∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(α * r ^ 2) / 4)) *
            ((volume (ball c (r * Real.sqrt τ)))⁻¹ * ∫⁻ w in ball c (r * Real.sqrt τ), H w)) *
          ⨆ (r : ℝ) (_ : 1 ≤ r), ENNReal.ofReal (Real.exp (-((β - α) * r ^ 2) / 8)) *
            eLpNorm g ∞ (volume.restrict (ball c (r * Real.sqrt τ))) :=
        hA τ hτ c g hg H hH
    _ ≤ ENNReal.ofReal CA * (ENNReal.ofReal M * ENNReal.ofReal CB *
          ENNReal.ofReal (euclideanHeatKernel (τ / α + u / α) (c - c'))) *
          ⨆ (r : ℝ) (_ : 1 ≤ r), ENNReal.ofReal (Real.exp (-((β - α) * r ^ 2) / 8)) *
            eLpNorm g ∞ (volume.restrict (ball c (r * Real.sqrt τ))) := by
        gcongr
    _ = _ := by
        rw [hΦ, ← ENNReal.ofReal_mul hM, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul hCA.le]
        congr 2
        ring

end QSH
