import QuantitativeStochasticHomogenization.AppB.TraceStatements
import QuantitativeStochasticHomogenization.Ch06.Sec02.Lemma68
import QuantitativeStochasticHomogenization.Ch03.Sec03.EllipsoidSmoothTransfer

/-!
# Lemma 6.14, Step 1 for all `f` and Step 2

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 6.3, proof of Lemma 6.14, Steps 1 and 2.

Step 1 of the proof (the trace bound and the coarea inequality) is available for continuous
functions (`lemma_6_14_step_one_continuous_statement`) and is taken here as a hypothesis. For a
general `f ∈ W^{α,p}(ℝ^d)` the book writes `f = (f - ζ_r ∗ f) + ζ_r ∗ f`: the first term is bounded
by (6.31), the second one is smooth, so Step 1 applies to it with the exponent `β > 1/p`, and its
`W^{β,p}` seminorm is bounded by (6.32) of Lemma 6.8.

* `hasWeakGradient_gradient_of_contDiff`: the classical gradient of a smooth function is its weak
  gradient on every set;
* `exists_eLpNorm_thickening_frontier_le_of_step_one`: for `p ∈ (1, ∞)`, `α ≤ β ≤ 1` and
  `β > 1/p`, `r ≤ t₀`:
  `‖f‖_{L^p(∂U + B_r)} ≤ C r^{α + 1/p - β} (‖f‖_{L^p(ℝ^d)} + [f]_{W^{α,p}(ℝ^d)})`.
  For `β = α > 1/p` this is Step 1 for all `f` (the exponent is `1/p`), and for `α ≤ 1/p` it is the
  book's Step 2 with `σ = β - 1/p`.
-/

open MeasureTheory Set

open scoped ENNReal NNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The classical gradient of a smooth function is its weak gradient on every set. -/
theorem hasWeakGradient_gradient_of_contDiff {G : Vec d → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (U : Set (Vec d)) : HasWeakGradient U G (gradient G) := fun i =>
  ⟨hG.continuous.locallyIntegrable.locallyIntegrableOn U,
    (continuous_coordinateDerivative (hG.of_le (by simp)) i).locallyIntegrable.locallyIntegrableOn U,
    fun φ hφ => setIntegral_mul_coordinateDerivative_of_contDiff hG hφ i⟩

/-- **Lemma 6.14, Step 1 for all `f` and Step 2, from Step 1 for continuous functions.**
For a bounded Lipschitz domain `U`, `p ∈ (1, ∞)` and `0 < α ≤ β ≤ 1` with `β > 1/p`, there are
`t₀ ∈ (0, 1]` and `C` such that for every `f ∈ L^p(ℝ^d)` (with weak gradient `Df` if `α = 1`) and
`r ∈ (0, t₀]`,
`‖f‖_{L^p(∂U + B_r)} ≤ C r^{α + 1/p - β} (‖f‖_{L^p(ℝ^d)} + [f]_{W^{α,p}(ℝ^d)})`. -/
theorem exists_eLpNorm_thickening_frontier_le_of_step_one
    (h1 : lemma_6_14_step_one_continuous_statement) (hd : 0 < d) {U : Set (Vec d)}
    (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U) {α β : ℝ} {p : ℝ≥0∞}
    (hα : 0 < α) (hαβ : α ≤ β) (hβ1 : β ≤ 1) (hp : 1 < p) (hpt : p ≠ ⊤)
    (hβp : 1 / p.toReal < β) :
    ∃ t₀ C : ℝ, 0 < t₀ ∧ t₀ ≤ 1 ∧ 0 < C ∧ ∀ (f : Vec d → ℝ) (Df : Vec d → Vec d),
      MemLp f p volume → (α = 1 → HasWeakGradient Set.univ f Df) → ∀ r : ℝ, 0 < r → r ≤ t₀ →
        eLpNorm f p (volume.restrict (Metric.thickening r (frontier U))) ≤
          ENNReal.ofReal (C * r ^ (α + 1 / p.toReal - β)) *
            (eLpNorm f p volume + sobolevSeminorm α p Set.univ f Df) := by
  obtain ⟨t₁, C₁, ht₁, hC₁, H1⟩ := h1 d U hU hUb β p hβ1 hp hpt hβp
  obtain ⟨C8, hC8, H8⟩ := lemma_6_8 d p α β hd hp.le hα hαβ hβ1
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp).ne' hpt
  have hp0' : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hβ0 : 0 < β := lt_of_le_of_lt (by positivity) hβp
  refine ⟨min t₁ 1, C8 + C₁ ^ (1 / p.toReal) * (1 + 2 * C8), lt_min ht₁ one_pos,
    min_le_right _ _, by positivity, ?_⟩
  intro f Df hf hDf r hr hrt
  have hrt₁ : r ≤ t₁ := hrt.trans (min_le_left _ _)
  have hr1 : r ≤ 1 := hrt.trans (min_le_right _ _)
  have hfb : Bornology.IsBounded (frontier U) := hUb.closure.subset frontier_subset_closure
  have hT : IsOpen (Metric.thickening 2 (frontier U)) := Metric.isOpen_thickening
  have hTb : Bornology.IsBounded (Metric.thickening 2 (frontier U)) := hfb.thickening
  have hL : IsOpen (Metric.thickening r (frontier U)) := Metric.isOpen_thickening
  have hLb : Bornology.IsBounded (Metric.thickening r (frontier U)) := hfb.thickening
  set g : Vec d → ℝ := mollifierConv r f with hg
  have hgs : ContDiff ℝ (⊤ : ℕ∞) g := contDiff_mollifierConv hr (hf.locallyIntegrable hp.le)
  have hgc : Continuous g := hgs.continuous
  set E : ℝ≥0∞ := eLpNorm f p volume with hE
  set S : ℝ≥0∞ := sobolevSeminorm α p Set.univ f Df with hS
  -- (6.31) on a bounded open set `V`
  have hdiff : ∀ V : Set (Vec d), IsOpen V → Bornology.IsBounded V →
      eLpNorm (fun x => f x - g x) p (volume.restrict V) ≤ ENNReal.ofReal (C8 * r ^ α) * S := by
    intro V hV hVb
    have h := (H8 p hp.le le_rfl V hV hVb r hr f Df (hf.restrict _)
      (fun h => (hDf h).mono (subset_univ _))).1
    simp only [sub_self, Real.rpow_zero, mul_one] at h
    exact h.trans (mul_le_mul' le_rfl (sobolevSeminorm_mono (subset_univ _) f Df))
  -- (6.32) on the neighborhood `T`
  have hsm : sobolevSeminorm β p (Metric.thickening 2 (frontier U)) g (gradient g) ≤
      ENNReal.ofReal (C8 * r ^ (α - β)) * S := by
    have h := (H8 p hp.le le_rfl _ hT hTb r hr f Df (hf.restrict _)
      (fun h => (hDf h).mono (subset_univ _))).2
    exact h.trans (mul_le_mul' le_rfl (sobolevSeminorm_mono (subset_univ _) f Df))
  -- Step 1 for the smooth function `g`
  have hH1 := H1 r hr hrt₁ g (gradient g) hgc
    (fun _ => hasWeakGradient_gradient_of_contDiff hgs _)
  set A : ℝ≥0∞ := eLpNorm g p (volume.restrict (Metric.thickening 2 (frontier U))) +
    sobolevSeminorm β p (Metric.thickening 2 (frontier U)) g (gradient g) with hA
  have hnorm : eLpNorm g p (volume.restrict (Metric.thickening r (frontier U))) ≤
      ENNReal.ofReal ((C₁ * r) ^ (1 / p.toReal)) * A := by
    rw [eLpNorm_eq_eLpNorm' hp0' hpt hgc.aestronglyMeasurable]
    have key : eLpNorm' g p.toReal (volume.restrict (Metric.thickening r (frontier U))) ^
        p.toReal ≤ ENNReal.ofReal (C₁ * r) * A ^ p.toReal := by
      rw [← lintegral_rpow_enorm_eq_rpow_eLpNorm' hp0]
      exact hH1
    have h2 := ENNReal.rpow_le_rpow key (one_div_nonneg.2 hp0.le)
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hp0.le), ← ENNReal.rpow_mul,
      mul_one_div_cancel hp0.ne', ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_nonneg.2 hp0.le)] at h2
    exact h2
  -- the size of `A`
  have hρ1 : 1 ≤ r ^ (α - β) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr hr1 (by linarith)
  have hrα : r ^ α ≤ r ^ (α - β) := Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith)
  have hAT : eLpNorm g p (volume.restrict (Metric.thickening 2 (frontier U))) ≤
      E + ENNReal.ofReal (C8 * r ^ α) * S := by
    calc eLpNorm g p (volume.restrict (Metric.thickening 2 (frontier U)))
        = eLpNorm (f - fun x => f x - g x) p (volume.restrict (Metric.thickening 2 (frontier U))) := by
          congr 1
          ext x
          simp
      _ ≤ eLpNorm f p (volume.restrict (Metric.thickening 2 (frontier U))) +
            eLpNorm (fun x => f x - g x) p (volume.restrict (Metric.thickening 2 (frontier U))) :=
          eLpNorm_sub_le hp.le
      _ ≤ E + ENNReal.ofReal (C8 * r ^ α) * S :=
          add_le_add (eLpNorm_mono_measure f Measure.restrict_le_self) (hdiff _ hT hTb)
  have hK : (1 : ℝ) ≤ (1 + 2 * C8) * r ^ (α - β) := by nlinarith
  have hcc : ENNReal.ofReal (C8 * r ^ (α - β)) + ENNReal.ofReal (C8 * r ^ (α - β)) ≤
      ENNReal.ofReal ((1 + 2 * C8) * r ^ (α - β)) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  have hAle : A ≤ ENNReal.ofReal ((1 + 2 * C8) * r ^ (α - β)) * (E + S) := by
    calc A ≤ (E + ENNReal.ofReal (C8 * r ^ α) * S) + ENNReal.ofReal (C8 * r ^ (α - β)) * S :=
          add_le_add hAT hsm
      _ ≤ (E + ENNReal.ofReal (C8 * r ^ (α - β)) * S) +
            ENNReal.ofReal (C8 * r ^ (α - β)) * S :=
          add_le_add (add_le_add le_rfl (mul_le_mul'
            (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hrα hC8.le)) le_rfl)) le_rfl
      _ = E + (ENNReal.ofReal (C8 * r ^ (α - β)) + ENNReal.ofReal (C8 * r ^ (α - β))) * S := by
          rw [add_mul, add_assoc]
      _ ≤ ENNReal.ofReal ((1 + 2 * C8) * r ^ (α - β)) * E +
            ENNReal.ofReal ((1 + 2 * C8) * r ^ (α - β)) * S := by
          refine add_le_add ?_ (mul_le_mul' hcc le_rfl)
          calc E = 1 * E := (one_mul E).symm
            _ ≤ _ := mul_le_mul' (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hK)
                le_rfl
      _ = _ := (mul_add _ _ _).symm
  -- the final bound
  have hXK : (C₁ * r) ^ (1 / p.toReal) * ((1 + 2 * C8) * r ^ (α - β)) =
      C₁ ^ (1 / p.toReal) * (1 + 2 * C8) * r ^ (α + 1 / p.toReal - β) := by
    have h : r ^ (α + 1 / p.toReal - β) = r ^ (1 / p.toReal) * r ^ (α - β) := by
      rw [← Real.rpow_add hr]
      congr 1
      ring
    rw [Real.mul_rpow hC₁.le hr.le, h]
    ring
  have hre : r ^ α ≤ r ^ (α + 1 / p.toReal - β) :=
    Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith)
  calc eLpNorm f p (volume.restrict (Metric.thickening r (frontier U)))
      = eLpNorm (g + fun x => f x - g x) p (volume.restrict (Metric.thickening r (frontier U))) := by
        congr 1
        ext x
        simp
    _ ≤ eLpNorm g p (volume.restrict (Metric.thickening r (frontier U))) +
          eLpNorm (fun x => f x - g x) p (volume.restrict (Metric.thickening r (frontier U))) :=
        eLpNorm_add_le hp.le
    _ ≤ ENNReal.ofReal ((C₁ * r) ^ (1 / p.toReal)) *
            (ENNReal.ofReal ((1 + 2 * C8) * r ^ (α - β)) * (E + S)) +
          ENNReal.ofReal (C8 * r ^ α) * S :=
        add_le_add (hnorm.trans (mul_le_mul' le_rfl hAle)) (hdiff _ hL hLb)
    _ ≤ ENNReal.ofReal (C₁ ^ (1 / p.toReal) * (1 + 2 * C8) * r ^ (α + 1 / p.toReal - β)) *
            (E + S) +
          ENNReal.ofReal (C8 * r ^ (α + 1 / p.toReal - β)) * (E + S) := by
        refine add_le_add ?_ (mul_le_mul'
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hre hC8.le)) le_add_self)
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hXK]
    _ = ENNReal.ofReal ((C8 + C₁ ^ (1 / p.toReal) * (1 + 2 * C8)) *
            r ^ (α + 1 / p.toReal - β)) * (E + S) := by
        rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 2
        ring

end QSH
