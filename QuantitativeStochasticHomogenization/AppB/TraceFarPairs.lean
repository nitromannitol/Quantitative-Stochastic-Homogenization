import QuantitativeStochasticHomogenization.AppB.TraceBoundaryLp

/-!
# Far pairs and the sum over the charts

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Appendix B, Proposition B.15 (Sobolev trace theorem, (B.10) with the Besov norm). No printed proof
(p. 470: a special case of [82, Chap. VII, Theorem 1], see also [94]; neither source
available); the proof formalized here is a standard argument, reconstructed, not compared with the
sources (no deviation row).

* `setLIntegral_le_sum_of_cover`: `∫_S F ≤ ∑_j ∫_{T_j} G_j` when every `x ∈ S` lies in some
  `T_j ⊆ S` with `F(x) ≤ G_j(x)` (the sum over the charts);
* `lintegral_lintegral_far_le`: the far pairs `|x − y| ≥ r₀`,
  `∫_S ∫_S 1_{|x − y| ≥ r₀} |f(x) − f(y)|^q |x − y|^{-s} ≤ r₀^{-s} 2^{q−1} · 2 μ(S) ∫_S |f|^q`.

Distances are those of the supremum norm of `Vec d`.
-/

open MeasureTheory Set Function
open scoped ENNReal NNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **The sum over a finite cover.** If every `x ∈ S` lies in some `T_j ⊆ S` with
`F(x) ≤ G_j(x)`, then `∫_S F ≤ ∑_j ∫_{T_j} G_j`. -/
theorem setLIntegral_le_sum_of_cover {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {S : Set X} (hS : MeasurableSet S) {J : ℕ} {T : Fin J → Set X}
    (hT : ∀ j, MeasurableSet (T j)) (hTS : ∀ j, T j ⊆ S) {F : X → ℝ≥0∞}
    {G : Fin J → X → ℝ≥0∞} (hG : ∀ j, Measurable (G j))
    (h : ∀ x ∈ S, ∃ j, x ∈ T j ∧ F x ≤ G j x) :
    ∫⁻ x in S, F x ∂μ ≤ ∑ j, ∫⁻ x in T j, G j x ∂μ := by
  calc ∫⁻ x in S, F x ∂μ ≤ ∫⁻ x in S, ∑ j, (T j).indicator (G j) x ∂μ := by
        refine setLIntegral_mono' hS fun x hx => ?_
        obtain ⟨j, hj, hle⟩ := h x hx
        refine hle.trans ?_
        rw [← indicator_of_mem hj (G j)]
        exact Finset.single_le_sum (f := fun j => (T j).indicator (G j) x) (fun _ _ => bot_le)
          (Finset.mem_univ j)
    _ = ∑ j, ∫⁻ x in S, (T j).indicator (G j) x ∂μ :=
        lintegral_finsetSum _ fun j _ => (hG j).indicator (hT j)
    _ = ∑ j, ∫⁻ x in T j, G j x ∂μ := Finset.sum_congr rfl fun j _ => by
        rw [lintegral_indicator (hT j), Measure.restrict_restrict (hT j), inter_eq_left.2 (hTS j)]

/-- **Far pairs.** For every separation threshold `r₀`, with `s ≥ 0`, `q ≥ 1`:
`∫_S ∫_S 1_{|x − y| ≥ r₀} |f(x) − f(y)|^q |x − y|^{-s} ≤ r₀^{-s} 2^{q−1} · 2 μ(S) ∫_S |f|^q`. -/
theorem lintegral_lintegral_far_le (μ : Measure (Vec d)) {S : Set (Vec d)} {r₀ : ℝ}
    {s : ℝ} (hs : 0 ≤ s) {q : ℝ} (hq : 1 ≤ q) {f : Vec d → ℝ}
    (hf : Measurable f) :
    ∫⁻ x in S, ∫⁻ y in S, {p : Vec d × Vec d | dist p.1 p.2 < r₀}ᶜ.indicator
        (fun p => ‖f p.1 - f p.2‖ₑ ^ q * ENNReal.ofReal (dist p.1 p.2) ^ (-s)) (x, y) ∂μ ∂μ ≤
      ENNReal.ofReal r₀ ^ (-s) * 2 ^ (q - 1) * (2 * (μ S * ∫⁻ x in S, ‖f x‖ₑ ^ q ∂μ)) := by
  have hq0 : 0 < q := by linarith
  set u : Vec d → ℝ≥0∞ := fun x => ‖f x‖ₑ ^ q with hu
  have hum : Measurable u := hf.enorm.pow_const q
  set c : ℝ≥0∞ := ENNReal.ofReal r₀ ^ (-s) * 2 ^ (q - 1) with hc
  have hpt : ∀ x y, {p : Vec d × Vec d | dist p.1 p.2 < r₀}ᶜ.indicator
      (fun p => ‖f p.1 - f p.2‖ₑ ^ q * ENNReal.ofReal (dist p.1 p.2) ^ (-s)) (x, y) ≤
        c * (u x + u y) := fun x y => by
    by_cases hxy : (x, y) ∈ {p : Vec d × Vec d | dist p.1 p.2 < r₀}ᶜ
    · rw [indicator_of_mem hxy]
      have hr : r₀ ≤ dist x y := not_lt.1 hxy
      calc ‖f x - f y‖ₑ ^ q * ENNReal.ofReal (dist x y) ^ (-s) ≤
            2 ^ (q - 1) * (u x + u y) * ENNReal.ofReal r₀ ^ (-s) := by
            refine mul_le_mul' ((ENNReal.rpow_le_rpow enorm_sub_le hq0.le).trans
              (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hq)) ?_
            rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
            exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hr) hs)
        _ = c * (u x + u y) := by ring
    · rw [indicator_of_notMem hxy]
      exact bot_le
  calc _ ≤ ∫⁻ x in S, ∫⁻ y in S, c * (u x + u y) ∂μ ∂μ :=
        lintegral_mono fun x => lintegral_mono fun y => hpt x y
    _ = ∫⁻ x in S, c * (u x * μ S + ∫⁻ y in S, u y ∂μ) ∂μ := by
        refine lintegral_congr fun x => ?_
        rw [lintegral_const_mul (f := fun y => u x + u y) _ (measurable_const.add hum),
          lintegral_add_left (f := fun _ => u x) measurable_const, lintegral_const,
          Measure.restrict_apply_univ]
    _ = c * (2 * (μ S * ∫⁻ x in S, u x ∂μ)) := by
        rw [lintegral_const_mul (f := fun x => u x * μ S + ∫⁻ y in S, u y ∂μ) _
            ((hum.mul_const _).add_const _),
          lintegral_add_left (f := fun x => u x * μ S) (hum.mul_const _),
          lintegral_mul_const _ hum, lintegral_const, Measure.restrict_apply_univ]
        ring

end QSH
