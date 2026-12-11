import QuantitativeStochasticHomogenization.Ch08.Sec05.Theorem815RandomScale

/-!
# Section 9.2: the scale `X_σ` of Remark 8.14 for Lemma 8.19 (b25, Step B)

Armstrong–Kuusi–Mourrat, Remark 8.14 (AKM.txt 19935-20010): for `σ ∈ (0, d)`,
`X_σ(x) := sup_{z ∈ ℤ^d} (2d X_{(σ+d)/2}(z) − |x − z|)`, 1-Lipschitz, with `X_σ(x) ≤ O_σ(C)`, and the
estimates of the minimal scale hold above `X_σ(x)` at every `x`. Lemma 8.19 (AKM.txt 20338-20375)
uses it through (8.24) of Theorem 8.7 (AKM.txt 19483-19499) above `X_σ(x)` (in the proof, by (8.52)
of Theorem 8.15). This is the scale `X` asked for in `greenConvolution_8_19`
(`Ch09/Sec02/GreenConvolutionStatement.lean`).

`exists_scale_8_19_of_one_lt` (`1 < Λ`) follows `theorem87Scale_of_one_lt`
(`Ch08/Sec05/Theorem815RandomScale.lean`) with the power `1` in place of `d/2`:
* the lattice family `Y ≥ 1` of the scales of Theorem 8.7 at the points of `ℤ^d`,
  `Y(z) ≤ O_{(σ+d)/2}(C₁)`, with (8.24) at every centre above `latticeSupScale Y`
  (`exists_lattice_parabolicLipschitzEstimateAbove theorem_8_7`);
* Remark 8.14 (`remark_8_14`): the supremum is finite almost surely and `X_σ(y) ≤ O_σ(C)`
  (`osBound_theorem820Scale` at `p = 1`, `σ' = σ`);
* `X_σ` is 1-Lipschitz (`abs_latticeSupScale_sub_le`) and jointly measurable
  (`measurable_latticeSupScale`).

Only the Theorem 8.7 component of Remark 8.14's maximum is needed: `greenConvolution_8_19` asks
only for some scale above which (8.60) holds.

Filled gaps:
* (i) the statement wants a real scale `≥ 1` everywhere, jointly measurable and 1-Lipschitz for every
  field (not only almost surely); the scale is `max 1 (latticeSupScale Y x)`, which equals Remark
  8.14's `X_σ(x)` where the supremum is finite, so almost surely;
* (ii) `Λ = 1` (the print fixes `Λ ≥ 1`, AKM 523, and does not single it out;
  `theorem_8_7_statement` is stated for `1 < Λ`): the fields with `Λ = 1` are fields with `Λ = 2`
  (`coefficientFieldWiden`, the same matrix field), the law is carried over
  (`lawHypotheses_map_widen`) and the scale for `Λ = 2` is pulled back; (8.24) for a field does not
  depend on the ellipticity bound in its type. (The docstring of `greenConvolution_8_19` mentions
  `X ≡ 1` for `Λ = 1`; that would need (8.24) for the heat equation above scale 1, which is not on
  main. The statement asks only for some scale, and the widened one is a valid one.)
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

open Theorem815RandomScale

variable {d : ℕ}

/-- **The scale of Remark 8.14 for Lemma 8.19, `1 < Λ`** (AKM 19935-20010, with Theorem 8.7,
AKM 19483-19499): with the lattice family `Y ≥ 1` of the scales of Theorem 8.7,
`Y(z) ≤ O_{(σ+d)/2}(C₁)`, the scale is `X(x) = max 1 (latticeSupScale Y x)`. It is 1-Lipschitz
(Remark 8.14), `X(y) ≤ O_σ(C₀)` (Remark 8.14, `osBound_theorem820Scale` at `p = 1`), and (8.24)
holds above it almost surely. Filled gap (i): the `max 1` makes `X` real, `≥ 1`, jointly measurable
and 1-Lipschitz for every field; it equals Remark 8.14's `X_σ` almost surely. -/
theorem exists_scale_8_19_of_one_lt {Λ σ : ℝ} (hd : 2 ≤ d) (hΛ : 1 < Λ) (hσ : 0 < σ)
    (hσd : σ < d) :
    ∃ CL C₀ : ℝ, 0 < CL ∧ 0 < C₀ ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∃ X : Vec d → CoefficientField d Λ → ℝ,
        Measurable (fun q : Vec d × CoefficientField d Λ => X q.1 q.2) ∧
        (∀ a x, 1 ≤ X x a) ∧ (∀ a x z, |X x a - X z a| ≤ euclideanNorm (x - z)) ∧
        (∀ y, OsBound P (X y) σ C₀) ∧
        ∀ᵐ a ∂P, ParabolicLipschitzEstimateAbove a (fun x => X x a) CL := by
  have hd0 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs0 : 0 < (σ + d) / 2 := by linarith
  have hsd : (σ + d) / 2 < d := by linarith
  obtain ⟨C₁, C', hC₁, hC', hlat⟩ :=
    exists_lattice_parabolicLipschitzEstimateAbove theorem_8_7 hd hΛ hs0 hsd
  obtain ⟨Cr, -, hrem⟩ := remark_8_14 d σ C₁ (by omega) hσ hσd hC₁
  obtain ⟨C₂, hC₂, hpow⟩ := osBound_theorem820Scale (d := d) (σ := σ) (σ' := σ)
    (C₀ := C₁) (p := 1) (by omega) hσ hσ hσd hC₁ le_rfl (le_of_eq (one_mul σ))
  refine ⟨C', C₂, hC', hC₂, fun P hP => ?_⟩
  obtain ⟨Y, hY1, hYos, hYae⟩ := hlat P hP
  obtain ⟨hbdd, -, -, -, -⟩ := hrem P hP.1 Y (fun a z => zero_le_one.trans (hY1 a z)) hYos
  have hL : Measurable fun q : Vec d × CoefficientField d Λ => latticeSupScale (Y q.2) q.1 :=
    measurable_latticeSupScale fun z => (hYos z).1
  have hX : Measurable fun q : Vec d × CoefficientField d Λ =>
      max 1 (latticeSupScale (Y q.2) q.1) :=
    measurable_const.max hL
  have heq : ∀ a, BddAbove (range fun z => 2 * d * Y a z - euclideanNorm (latticeShift z)) →
      ∀ x, max 1 (latticeSupScale (Y a) x) = latticeSupScale (Y a) x := fun a h x =>
    max_eq_right (one_le_latticeSupScale (by omega) h (hY1 a) x)
  refine ⟨fun x a => max 1 (latticeSupScale (Y a) x), hX, fun a x => le_max_left _ _,
    fun a x z => ?_, fun y => ?_, ?_⟩
  · show |max 1 (latticeSupScale (Y a) x) - max 1 (latticeSupScale (Y a) z)| ≤ _
    rw [max_comm 1, max_comm 1]
    exact (abs_max_sub_max_le_abs _ _ _).trans (abs_latticeSupScale_sub_le _ _ _)
  · have hm : Measurable fun a => max 1 (latticeSupScale (Y a) y) :=
      hX.comp (measurable_const.prodMk measurable_id)
    refine (hpow P hP.1 Y hY1 hYos y).of_le_ae hm ?_
    filter_upwards [hbdd] with a h2
    rw [heq a h2 y, theorem820Scale, Real.rpow_one]
  · filter_upwards [hYae, hbdd] with a h1 h2
    have he : (fun x => max 1 (latticeSupScale (Y a) x)) = latticeSupScale (Y a) :=
      funext (heq a h2)
    rw [he]
    exact h1 h2

/-- **The scale `X_σ` of Remark 8.14 for Lemma 8.19** (AKM 19935-20010; b25, Step B): for `d ≥ 2`,
`Λ ≥ 1` and `σ ∈ (0, d)` there are `CL, C₀ > 0` such that every law satisfying (0.10)-(0.11) has a
jointly measurable random scale `X ≥ 1`, 1-Lipschitz in `x` for every field, with
`X(y) ≤ O_σ(C₀)` for every `y`, above which (8.24) holds with constant `CL` almost surely. For
`1 < Λ` it is `exists_scale_8_19_of_one_lt`. Filled gap (ii), `Λ = 1`: the law is carried to fields
with `Λ = 2` (`lawHypotheses_map_widen`), the scale of `exists_scale_8_19_of_one_lt` at `Λ = 2` is
pulled back, and (8.24) for `a` is (8.24) for the same field read with `Λ = 2`. -/
theorem exists_scale_8_19 {Λ σ : ℝ} (hd : 2 ≤ d) (hΛ : 1 ≤ Λ) (hσ : 0 < σ) (hσd : σ < d) :
    ∃ CL C₀ : ℝ, 0 < CL ∧ 0 < C₀ ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∃ X : Vec d → CoefficientField d Λ → ℝ,
        Measurable (fun q : Vec d × CoefficientField d Λ => X q.1 q.2) ∧
        (∀ a x, 1 ≤ X x a) ∧ (∀ a x z, |X x a - X z a| ≤ euclideanNorm (x - z)) ∧
        (∀ y, OsBound P (X y) σ C₀) ∧
        ∀ᵐ a ∂P, ParabolicLipschitzEstimateAbove a (fun x => X x a) CL := by
  rcases hΛ.lt_or_eq with hΛ1 | hΛ1
  · exact exists_scale_8_19_of_one_lt hd hΛ1 hσ hσd
  subst hΛ1
  have h12 : (1 : ℝ) ≤ 2 := one_le_two
  obtain ⟨CL, C₀, hCL, hC₀, h⟩ := exists_scale_8_19_of_one_lt (Λ := 2) hd one_lt_two hσ hσd
  refine ⟨CL, C₀, hCL, hC₀, fun P hP => ?_⟩
  have hm := measurable_coefficientFieldWiden (d := d) h12
  obtain ⟨X, hXm, hX1, hXL, hXos, hXae⟩ := h _ (lawHypotheses_map_widen h12 hP)
  refine ⟨fun x a => X x (coefficientFieldWiden h12 a),
    hXm.comp (measurable_fst.prodMk (hm.comp measurable_snd)), fun a x => hX1 _ x,
    fun a x z => hXL _ x z, fun y => osBound_comp_of_map hm (hXos y),
    (ae_of_ae_map hm.aemeasurable hXae).mono fun a ha => ha⟩

end QSH
