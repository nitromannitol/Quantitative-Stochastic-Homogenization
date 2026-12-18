import QuantitativeStochasticHomogenization.AppA.OsNotation

/-!
# Closure of upper stochastic estimates under a lower limit

The measurable random majorants in the bounds following Theorem 4.24 can depend
on the scale. Fatou's lemma applies to their exponential moments. At each sample
outside one null set we take a subsequence realizing the lower limit of the moments'
integrands and invert the exponential. No measurability of the subsequence is needed.
-/

open Filter MeasureTheory
open scoped Topology ENNReal

namespace QSH

/-- A lower semicontinuous quantity dominated by varying measurable majorants
inherits the same stochastic bound, including the limiting scale. The quantity
itself need not be measurable. -/
theorem exists_osBound_of_le_liminf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {s θ : ℝ} {r : ℕ → ℝ} (hθ : 0 < θ)
    (hr : Tendsto r atTop (𝓝 θ)) (hX : ∀ n, OsBound P (X n) s (r n))
    {Y : Ω → ℝ≥0∞}
    (hY : ∀ᵐ ω ∂P, Y ω ≤ liminf (fun n => ENNReal.ofReal (X n ω)) atTop) :
    ∃ Z : Ω → ℝ, Measurable Z ∧ OsBound P Z s θ ∧ ∀ᵐ ω ∂P, Y ω ≤ ENNReal.ofReal (Z ω) := by
  have hs := (hX 0).2.1
  let F : ℕ → Ω → ℝ≥0∞ := fun n ω =>
    ENNReal.ofReal (Real.exp (((r n)⁻¹ * max (X n ω) 0) ^ s))
  have hm : ∀ n, Measurable (F n) := by
    intro n
    have hx := (hX n).1
    unfold F
    fun_prop
  let L : Ω → ℝ≥0∞ := fun ω => liminf (fun n => F n ω) atTop
  have hLm : Measurable L := Measurable.liminf hm
  have hL : (∫⁻ ω, L ω ∂P) ≤ 2 :=
    (lintegral_liminf_le' (μ := P) (f := F) fun n => (hm n).aemeasurable).trans
      (Filter.liminf_le_of_frequently_le' (Frequently.of_forall fun n => (hX n).2.2.2))
  let Z : Ω → ℝ := fun ω => θ * Real.log (L ω).toReal ^ s⁻¹
  have hz : Measurable Z := measurable_const.mul (hLm.ennreal_toReal.log.pow_const _)
  have hboth : ∀ᵐ ω ∂P,
      ENNReal.ofReal (Real.exp ((θ⁻¹ * max (Z ω) 0) ^ s)) = L ω ∧
      Y ω ≤ ENNReal.ofReal (Z ω) := by
    filter_upwards [hY, ae_lt_top hLm (hL.trans_lt (by norm_num)).ne] with ω hy hω
    obtain ⟨k, hk, ht⟩ : ∃ k : ℕ → ℕ, Tendsto (fun n => F (k n) ω) atTop (𝓝 (L ω)) ∧
        Tendsto k atTop atTop :=
      exists_seq_tendsto_liminf (u := fun n => F n ω) (f := atTop)
    have he : Tendsto (fun n => Real.exp (((r (k n))⁻¹ * max (X (k n) ω) 0) ^ s))
        atTop (𝓝 (L ω).toReal) := by
      simpa only [Function.comp_def, F, ENNReal.toReal_ofReal (Real.exp_pos _).le] using
        (ENNReal.tendsto_toReal hω.ne).comp hk
    have h1 : 1 ≤ (L ω).toReal :=
      ge_of_tendsto' he fun n => Real.one_le_exp_iff.mpr (Real.rpow_nonneg
        (mul_nonneg (inv_nonneg.mpr (hX _).2.2.1.le) (le_max_right _ _)) _)
    have hlog := Real.log_nonneg h1
    constructor
    · have hpos : 0 ≤ Z ω := mul_nonneg hθ.le (Real.rpow_nonneg hlog _)
      rw [max_eq_left hpos, show θ⁻¹ * Z ω = Real.log (L ω).toReal ^ s⁻¹ from
        inv_mul_cancel_left₀ hθ.ne' _, Real.rpow_inv_rpow hlog hs.ne',
        Real.exp_log (zero_lt_one.trans_le h1), ENNReal.ofReal_toReal hω.ne]
    · have hp := (hr.comp ht).mul
        ((he.log (zero_lt_one.trans_le h1).ne').rpow_const (p := s⁻¹) (Or.inr (by positivity)))
      have hc : Tendsto (fun n => ENNReal.ofReal (X (k n) ω)) atTop
          (𝓝 (ENNReal.ofReal (Z ω))) := by
        refine (ENNReal.tendsto_ofReal hp).congr' (Eventually.of_forall fun n => ?_)
        dsimp only [Function.comp_apply]
        rw [Real.log_exp, Real.rpow_rpow_inv
          (mul_nonneg (inv_nonneg.mpr (hX _).2.2.1.le) (le_max_right _ _)) hs.ne',
          mul_inv_cancel_left₀ (hX _).2.2.1.ne', ENNReal.ofReal_max, ENNReal.ofReal_zero]
        exact max_eq_left (show (0 : ℝ≥0∞) ≤ ENNReal.ofReal (X (k n) ω) from zero_le)
      exact hy.trans ((ht.liminf_le_liminf_comp (u := fun n => ENNReal.ofReal (X n ω))).trans_eq hc.liminf_eq)
  refine ⟨Z, hz, ⟨hz, hs, hθ, ?_⟩, hboth.mono fun _ h => h.2⟩
  exact (lintegral_congr_ae (hboth.mono fun _ h => h.1)).trans_le hL

end QSH
