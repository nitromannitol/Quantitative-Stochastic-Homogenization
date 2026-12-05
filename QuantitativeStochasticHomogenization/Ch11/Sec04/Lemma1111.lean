import QuantitativeStochasticHomogenization.Ch11.Sec04.DeviationBound
import QuantitativeStochasticHomogenization.Ch11.Sec04.DeviationMeasurability
import QuantitativeStochasticHomogenization.Ch11.Sec04.ScaleBound
import QuantitativeStochasticHomogenization.Ch11.Sec04.ScaleSum

/-!
# Lemma 11.11

Armstrong–Kuusi–Mourrat, Chapter 11, Section 11.4, Lemma 11.11, (11.70): the final assembly.
The deterministic bound `exists_toReal_deviationSup_le_sum` with `η n = (K + M) 3^{-nγ}` bounds
the random variable by `C₀ W`, where `W = (K+M) 3^{-m} + ∑_{n<m} 3^{n-m} R n`;
`exists_muScaleDeviation_bound` gives the per-scale bounds on `R n` and
`exists_osBound_sum_scales` sums them.
-/

open MeasureTheory Filter Set
open scoped Topology ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **Lemma 11.11**, (11.70): there are `α(d, Λ) > 0` and, for each `s ∈ (0, d)`, `C(s, d, Λ) < ∞`
such that, for every `K ∈ [1, ∞)`, every law `P`, every `M ∈ [1, ∞)`, `m ∈ ℕ` and every choice of
the minimizers `v(·, □_m, p)` of `μ(□_m, p)`, `p ∈ B_M`,
`3^{-m} sup_{p ∈ B_M} (‖∇v(·, □_m, p) - p‖_{Ĥ⁻¹(□_m)}
    + ‖D_p L(∇v(·, □_m, p), ·) - D L̄(p)‖_{Ĥ⁻¹(□_m)})
  ≤ C (K + M) 3^{-mα(d-s)} + O_1(C (K + M) 3^{-ms})`.

Interpretations and departures:
* The left side is an `ℝ≥0∞`-valued random variable (a supremum of `ℝ≥0∞` norms, the
  `3^{-m}` is `ENNReal.ofReal`); the conclusion asserts that it is finite for every `L` and that
  its `toReal` minus `C (K+M) 3^{-mα(d-s)}` is `≤ O_1(C (K+M) 3^{-ms})` (`OsBound`, which includes
  measurability), as in `theorem_11_4`.  So no `junk` `toReal ⊤` occurs.
* The minimizers are given as families `v, g` with `∀ L, ∀ p ∈ B_M, L.IsMinimizer □_m p (v L p)
  (g L p)`, as `lemma_11_5` takes its maximizers; the left side does not depend on the
  representatives (null sets are invisible to `Ĥ⁻¹`).  `v(·, □_m, p) = ℓ_p + H¹₀`-function,
  `∇v = g L p`.
* The OCR prints the big parenthesis of (11.70) after `sup_{p ∈ B_M}`, so the supremum is read as
  that of the sum of the two norms (this is weaker than the sum of the two suprema).
* `H⁻¹` is read `Ĥ⁻¹`, the vector norm is the sum of the components, and `[NeZero d]` replaces
  `2 ≤ d` as in `theorem_11_4` and `proposition_1_10`; no `1 < Λ`.  `α ≤ ½` is not asserted.
* Proof: the exponent is `α/8`, with `α ≤ 1/(4d)` from the per-scale bound; in the sum over the
  scales `n < m`, the scales `n < θm`, for some `θ(s, d, α) ∈ (0, 1)`, are bounded
  deterministically, since the sum of the `O_1` bounds over all scales gives only
  `O_1(C (K+M) 3^{-m})` when `s > 1`. -/
theorem lemma_11_11 [NeZero d] {Λ : ℝ} :
    ∃ α : ℝ, 0 < α ∧ ∀ s : ℝ, 0 < s → s < d → ∃ C : ℝ, 0 < C ∧
      ∀ K : ℝ, 1 ≤ K → ∀ P : Measure (Lagrangian d Λ K), LagrangianLawHypotheses P →
      ∀ M : ℝ, 1 ≤ M → ∀ m : ℕ,
      ∀ (v : Lagrangian d Λ K → Vec d → Vec d → ℝ) (g : Lagrangian d Λ K → Vec d → Vec d → Vec d),
        (∀ L : Lagrangian d Λ K, ∀ p ∈ originBall d M,
          L.IsMinimizer (triadicCube d m) p (v L p) (g L p)) →
        (∀ L : Lagrangian d Λ K, ENNReal.ofReal (((3 : ℝ) ^ m)⁻¹) *
            (⨆ p : originBall d M,
              (vectorHatNegativeSobolevNorm (triadicCube d m) (fun x => g L p x - p) +
                vectorHatNegativeSobolevNorm (triadicCube d m)
                  (fun x => L.flux (g L p x) x - effFlux P p))) ≠ ⊤) ∧
        OsBound P (fun L : Lagrangian d Λ K =>
          (ENNReal.ofReal (((3 : ℝ) ^ m)⁻¹) *
            (⨆ p : originBall d M,
              (vectorHatNegativeSobolevNorm (triadicCube d m) (fun x => g L p x - p) +
                vectorHatNegativeSobolevNorm (triadicCube d m)
                  (fun x => L.flux (g L p x) x - effFlux P p)))).toReal -
            C * (K + M) * (3 : ℝ) ^ (-((m : ℝ) * α * ((d : ℝ) - s)))) 1
          (C * (K + M) * (3 : ℝ) ^ (-((m : ℝ) * s))) := by
  obtain ⟨α, hα, hαd, h1⟩ := exists_muScaleDeviation_bound (d := d) (Λ := Λ)
  obtain ⟨C₀, hC₀, h2⟩ := exists_toReal_deviationSup_le_sum (d := d) Λ
  obtain ⟨C₃, hC₃, h3⟩ := exists_deviationSup_le (d := d) Λ
  refine ⟨α / 8, by positivity, fun s hs hsd => ?_⟩
  obtain ⟨C₂, hC₂, h1'⟩ := h1 s hs hsd
  obtain ⟨C', hC', h4⟩ := exists_osBound_sum_scales hα hαd hs hsd hC₂
  refine ⟨(C₀ + 1) * C', mul_pos (by linarith) hC', fun K hK P hP M hM m v g hv => ?_⟩
  have : IsProbabilityMeasure P := hP.1
  have hB : 0 < K + M := by linarith
  have hM0 : 0 < M := by linarith
  set γ : ℝ := α * ((d : ℝ) - s) / 8 with hγ
  set R : ℕ → Lagrangian d Λ K → ℝ := fun n L =>
    Real.sqrt (muScaleDeviation P (2 * (K + M)) m n L) +
      (K + M) * (3 : ℝ) ^ (-((n : ℝ) * γ)) +
      (K + M) * Real.sqrt (muScaleDeviation P (2 * (K + M)) m n L) /
        ((K + M) * (3 : ℝ) ^ (-((n : ℝ) * γ))) with hR
  have hR0 : ∀ n < m, ∀ L, 0 ≤ R n L := fun n hn L => (h1' K hK P hP M hM m n hn.le).1 L |>.1
  have hRle : ∀ n < m, ∀ L, R n L ≤ C₂ * (K + M) * (3 : ℝ) ^ ((n : ℝ) * γ) :=
    fun n hn L => (h1' K hK P hP M hM m n hn.le).1 L |>.2
  have hRos : ∀ n < m, OsBound P (fun L => R n L - C₂ * (K + M) * (3 : ℝ) ^ (-((n : ℝ) * γ))) 1
      (C₂ * (K + M) * (3 : ℝ) ^
        (-((n : ℝ) * ((s + d) / 2 - 3 * α * ((d : ℝ) - s) / 8)))) :=
    fun n hn => (h1' K hK P hP M hM m n hn.le).2
  have hS := h4 P (K + M) hB m R hRle hRos
  set W : Lagrangian d Λ K → ℝ := fun L => (K + M) * ((3 : ℝ) ^ m)⁻¹ +
    ∑ n ∈ Finset.range m, (3 : ℝ) ^ n * ((3 : ℝ) ^ m)⁻¹ * R n L with hW
  have hW0 : ∀ L, 0 ≤ W L := fun L => by
    refine add_nonneg (by positivity) (Finset.sum_nonneg fun n hn => ?_)
    exact mul_nonneg (by positivity) (hR0 n (Finset.mem_range.1 hn) L)
  have hdev : ∀ L, (deviationSup P M m g L).toReal ≤ C₀ * W L := fun L => by
    have hη0 : ∀ n : ℕ, 0 < (K + M) * (3 : ℝ) ^ (-((n : ℝ) * γ)) := fun n => by positivity
    have hηle : ∀ n : ℕ, (K + M) * (3 : ℝ) ^ (-((n : ℝ) * γ)) ≤ K + M := fun n => by
      have hγ0 : 0 ≤ γ := by positivity
      have : (3 : ℝ) ^ (-((n : ℝ) * γ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
          (neg_nonpos.2 (mul_nonneg n.cast_nonneg hγ0))
      calc (K + M) * (3 : ℝ) ^ (-((n : ℝ) * γ)) ≤ (K + M) * 1 :=
            mul_le_mul_of_nonneg_left this hB.le
        _ = K + M := mul_one _
    refine (h2 hK hP hM m hv _ hη0 hηle L).trans (le_of_eq ?_)
    simp only [hW, hR]
    ring
  refine ⟨fun L => ?_, ?_⟩
  · exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h3 hK hP hM0 m hv L)
  · have hc : 0 < C₀ + 1 := by linarith
    have hS' := hS.const_mul hc
    have hmeas := measurable_toReal_deviationSup hK hP M m hv
    refine (hS'.of_le (hmeas.sub_const _) fun L => ?_).mono_scale (le_of_eq ?_)
    · have h1 := hdev L
      have h2 := hW0 L
      nlinarith [h1, h2]
    · ring

end QSH
