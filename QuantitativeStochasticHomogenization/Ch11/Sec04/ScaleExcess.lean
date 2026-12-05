import QuantitativeStochasticHomogenization.AppA.OsNotation
import QuantitativeStochasticHomogenization.Ch06.Sec01.StochasticSeries

/-!
# The random variable `X_s` of the proof of Theorem 11.10

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 11, Section 11.4, proof of Theorem 11.10, Step 3, equation (11.82).

Suppose `Y m - A 3^{-γ m} ≤ O₁(A 3^{-σ m})` for every `m` and `s < σ`. The positive parts
`(3^{ms} (Y m - A 3^{-γ m}))₊` are then `O₁(A 3^{(s-σ) m})`, with geometrically summable scales.
Their sum `X` is `O₁(C A)`, with `C = (1 - 3^{s-σ})⁻¹`, and it dominates each term, so that
`Y m ≤ A 3^{-γ m} + 3^{-ms} X` almost surely for every `m`.
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Replacing a random variable by its positive part does not change the stochastic bound. -/
theorem OsBound.max_zero {X : Ω → ℝ} {s θ : ℝ} (h : OsBound P X s θ) :
    OsBound P (fun ω => max 0 (X ω)) s θ := by
  obtain ⟨hX, hs, hθ, hint⟩ := h
  refine ⟨measurable_const.max hX, hs, hθ, ?_⟩
  have key : ∀ ω, max (max 0 (X ω)) 0 = max (X ω) 0 := fun ω => by
    rw [max_comm 0 (X ω), max_assoc, max_self]
  simpa only [key] using hint

/-- **The random variable `X_s` of (11.82)**: if `Y m - A 3^{-γ m} ≤ O₁(A 3^{-σ m})` for every `m`
with `s < σ`, then `X := Σₘ (3^{ms} (Y m - A 3^{-γ m}))₊` is `O₁(C A)`, with `C` depending only on
`s` and `σ`, and almost surely `Y m ≤ A 3^{-γ m} + 3^{-ms} X` for every `m`. -/
theorem exists_osBound_scaleExcess {s σ : ℝ} (hs : 0 ≤ s) (hsσ : s < σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (A γ : ℝ), 0 < A → ∀ Y : ℕ → Ω → ℝ,
      (∀ m : ℕ, OsBound P (fun ω => Y m ω - A * (3 : ℝ) ^ (-((m : ℝ) * γ))) 1
        (A * (3 : ℝ) ^ (-((m : ℝ) * σ)))) →
      ∃ X : Ω → ℝ, Measurable X ∧ (∀ ω, 0 ≤ X ω) ∧ OsBound P X 1 (C * A) ∧
        ∀ᵐ ω ∂P, ∀ m : ℕ,
          Y m ω ≤ A * (3 : ℝ) ^ (-((m : ℝ) * γ)) + (3 : ℝ) ^ (-((m : ℝ) * s)) * X ω := by
  have _ := hs
  have hr0 : 0 < (3 : ℝ) ^ (s - σ) := Real.rpow_pos_of_pos (by norm_num) _
  have hr1 : (3 : ℝ) ^ (s - σ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hgap : 0 < 1 - (3 : ℝ) ^ (s - σ) := sub_pos.mpr hr1
  refine ⟨(1 - (3 : ℝ) ^ (s - σ))⁻¹, inv_pos.mpr hgap, ?_⟩
  intro Ω _ P _ A γ hA Y hY
  set r : ℝ := (3 : ℝ) ^ (s - σ) with hr
  have hpow : ∀ m : ℕ, (3 : ℝ) ^ ((m : ℝ) * s) * (3 : ℝ) ^ (-((m : ℝ) * σ)) = r ^ m := by
    intro m
    rw [← Real.rpow_add (by norm_num), hr, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  set Z : ℕ → Ω → ℝ := fun m ω =>
    max 0 ((3 : ℝ) ^ ((m : ℝ) * s) * (Y m ω - A * (3 : ℝ) ^ (-((m : ℝ) * γ)))) with hZ
  have hZ0 : ∀ m ω, 0 ≤ Z m ω := fun m ω => le_max_left _ _
  have hZb : ∀ m, OsBound P (Z m) 1 (A * r ^ m) := by
    intro m
    have h1 := ((hY m).const_mul (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3)
      ((m : ℝ) * s))).max_zero
    have h2 : (3 : ℝ) ^ ((m : ℝ) * s) * (A * (3 : ℝ) ^ (-((m : ℝ) * σ))) = A * r ^ m := by
      rw [← hpow m]
      ring
    rwa [h2] at h1
  have hsum : Summable fun m : ℕ => A * r ^ m :=
    (summable_geometric_of_lt_one hr0.le hr1).mul_left A
  have hsumval : ∑' m : ℕ, A * r ^ m = (1 - r)⁻¹ * A := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr0.le hr1]
    ring
  have hpos : 0 < ∑' m : ℕ, A * r ^ m := by
    rw [hsumval]
    exact mul_pos (inv_pos.mpr hgap) hA
  obtain ⟨hae, hX⟩ := osBound_tsum_of_summable_scale (P := P) (X := Z) (θ := fun m => A * r ^ m)
    (s := 1) le_rfl hZ0 hsum hpos hZb
  rw [hsumval] at hX
  refine ⟨fun ω => ∑' m, Z m ω, hX.1, fun ω => tsum_nonneg fun m => hZ0 m ω, hX, ?_⟩
  filter_upwards [hae] with ω hω m
  have hle : Z m ω ≤ ∑' k, Z k ω := hω.le_tsum m fun k _ => hZ0 k ω
  have h3 : (3 : ℝ) ^ ((m : ℝ) * s) * (Y m ω - A * (3 : ℝ) ^ (-((m : ℝ) * γ))) ≤
      ∑' k, Z k ω := (le_max_right _ _).trans hle
  have h4 : (3 : ℝ) ^ (-((m : ℝ) * s)) * (3 : ℝ) ^ ((m : ℝ) * s) = 1 := by
    rw [← Real.rpow_add (by norm_num)]
    simp
  have h5 : 0 < (3 : ℝ) ^ (-((m : ℝ) * s)) := Real.rpow_pos_of_pos (by norm_num) _
  have h6 := mul_le_mul_of_nonneg_left h3 h5.le
  rw [← mul_assoc, h4, one_mul] at h6
  linarith

end QSH
