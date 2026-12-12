import QuantitativeStochasticHomogenization.Ch08.Sec06.Theorem820CorrectorScale
import QuantitativeStochasticHomogenization.Ch08.Sec06.Theorem820Random

/-!
# Lemma 9.9: the scale `X_σ` of Lemma 3.17 and Proposition 6.2 at every centre

Armstrong–Kuusi–Mourrat, Lemma 9.9 (AKM.txt 22427-22434): "`X_σ` the maximum of the two random
variables of Lemma 3.17 and Proposition 6.2 … its stationary extension, see Remark 3.13", used in
Step 1 at the centre `y` above `Y_σ(y) ≥ X_σ(y)`.

Difference of form (ruling L99-Q, Q2, coord-check-L99-Q123): 'its stationary extension, see Remark
3.13' (AKM 22430-22432) is taken in the book's lattice-supremum form of Remark 8.14 (AKM
19935-19945); the library has no Remark 3.13 form of the (3.85) bound at every centre.

* the lattice families of Lemma 3.17 and Proposition 6.2 at the points of `ℤ^d`
  (`exists_lattice_correctorL2Above`, `exists_lattice_fluxCorrectorL2Above`) at the exponent
  `(σ + d)/2`, and their maximum (`osBound_max`);
* Remark 8.14 (`remark_8_14`): the lattice supremum is finite almost surely, which discharges the
  almost sure hypothesis `BddAbove …` of the two lattice lemmas (condition 2 of Q2; in
  `exists_scale_X_sigma`, the `filter_upwards [hbdd, …]`), and `X_σ(y) ≤ O_σ(C)` by Remark 8.14's
  argument (`osBound_theorem820Scale` at `p = 1`, condition 1 of Q2);
* only the two lattice families (condition 3 of Q2): Theorem 8.20's variable enters through
  `Lemma99Of.scale`.

Filled gap (not printed): the scale is `max 1 (latticeSupScale Y x)`, real and `≥ 1` for every
field, equal to Remark 8.14's `X_σ(x)` where the supremum is finite, so almost surely.
-/

open MeasureTheory Set Filter

noncomputable section

namespace QSH

namespace Lemma99Scale

variable {d : ℕ}

/-- **The scale `X_σ` of Lemma 9.9** (AKM 22427-22434), for `1 < Λ`: there are `β, K > 0` such
that, for `σ ∈ (0, d)`, there is `C` such that for every law and homogenization data `S` there
is a random scale `X ≥ 1`, `X(y) ≤ O_σ(C)` at every `y`, and almost surely a `CorrectorData` with
the potentials and gradients of `S` at the unit slopes for which (3.85) (Lemma 3.17) and (6.8)
(Proposition 6.2) hold at every centre `y` above `X(y)`, with exponent `β(d − σ)`.

Marked: difference of form: 'its stationary extension, see Remark 3.13' (AKM 22430-22432) is taken
in the book's lattice-supremum form of Remark 8.14 (AKM 19935-19945); the library has no Remark 3.13
form of the (3.85) bound at every centre. The almost sure finiteness of the lattice supremum (Remark
8.14, first point) discharges the hypothesis `BddAbove …` of the lattice lemmas. -/
theorem exists_scale_X_sigma (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) :
    ∃ β K : ℝ, 0 < β ∧ 0 < K ∧ ∀ σ : ℝ, 0 < σ → σ < d → ∃ C : ℝ, 0 < C ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P → ∀ S : HomogenizationData P,
      ∃ X : Vec d → CoefficientField d Λ → ℝ, (∀ x a, 1 ≤ X x a) ∧
        (∀ x, OsBound P (X x) σ C) ∧
        ∀ᵐ a ∂P, ∃ cd : CorrectorData a (homogenizedMatrix P),
          (∀ k : Fin d, cd.φ (unitVector k) = (S.corrector (unitVector k)).potential a) ∧
          (∀ k : Fin d, cd.Dφ (unitVector k) = (S.corrector (unitVector k)).grad a) ∧
          ∀ y, CorrectorL2Above cd.φ y (X y a) (β * ((d : ℝ) - σ)) K ∧
            FluxCorrectorL2Above cd.S y (X y a) (β * ((d : ℝ) - σ)) K := by
  obtain ⟨β₁, K₁, hβ₁, hK₁, hL2⟩ := exists_lattice_correctorL2Above (Λ := Λ) hd hΛ
  obtain ⟨β₂, K₂, hβ₂, hK₂, hFl⟩ := exists_lattice_fluxCorrectorL2Above (Λ := Λ) hd hΛ
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : 1 ≤ d := by omega
  set β := min β₁ β₂ / 2 with hβdef
  have hβ0 : 0 < β := by positivity
  set K := max K₁ K₂ with hKdef
  refine ⟨β, K, hβ0, lt_max_of_lt_left hK₁, fun σ hσ hσd => ?_⟩
  set s := (σ + d) / 2 with hsdef
  have hs : 0 < s := by linarith
  have hsd : s < d := by linarith
  have hds : (d : ℝ) - s = ((d : ℝ) - σ) / 2 := by rw [hsdef]; ring
  have hσ0 : 0 ≤ (d : ℝ) - σ := by linarith
  have hθ1 : β * ((d : ℝ) - σ) ≤ β₁ * ((d : ℝ) - s) := by
    rw [hds]
    have : β ≤ β₁ / 2 := by rw [hβdef]; linarith [min_le_left β₁ β₂]
    nlinarith
  have hθ2 : β * ((d : ℝ) - σ) ≤ β₂ * ((d : ℝ) - s) := by
    rw [hds]
    have : β ≤ β₂ / 2 := by rw [hβdef]; linarith [min_le_right β₁ β₂]
    nlinarith
  have hK1 : max K₁ 0 ≤ K := max_le (le_max_left _ _) (hK₁.le.trans (le_max_left _ _))
  have hK2 : max K₂ 0 ≤ K := max_le (le_max_right _ _) (hK₁.le.trans (le_max_left _ _))
  obtain ⟨C₁, hC₁, hL2'⟩ := hL2 s hs hsd
  obtain ⟨C₂, hC₂, hFl'⟩ := hFl s hs hsd
  set C₀ := (2 : ℝ) ^ s⁻¹ * max C₁ C₂ with hC₀def
  have hC₀ : 0 < C₀ := mul_pos (by positivity) (lt_max_of_lt_left hC₁)
  obtain ⟨Cr, -, hrem⟩ := remark_8_14 d σ C₀ hd1 hσ hσd hC₀
  obtain ⟨C, hC, hpow⟩ := osBound_theorem820Scale (d := d) (σ := σ) (σ' := σ)
    (C₀ := C₀) (p := 1) hd1 hσ hσ hσd hC₀ le_rfl (le_of_eq (one_mul σ))
  refine ⟨C, hC, fun P hP S => ?_⟩
  obtain ⟨Y₁, hY₁1, hY₁os, hY₁ae⟩ := hL2' P hP S
  have hunit (i : Fin d) : euclideanNorm (unitVector i) = 1 := by
    simp [euclideanNorm, euclideanSq, dot, unitVector, Pi.single_apply]
  let T : ∀ i : Fin d, FluxCorrector (S.corrector (unitVector i)) := fun i =>
    Classical.choice (nonempty_fluxCorrector hd hΛ hP (hunit i) (S.corrector (unitVector i)))
  obtain ⟨Y₂, hY₂1, hY₂os, hY₂ae⟩ := hFl' P hP S T
  set Y : CoefficientField d Λ → LatticeIndex d → ℝ := fun a z => max (Y₁ a z) (Y₂ a z) with hY
  have hY1 : ∀ a z, 1 ≤ Y a z := fun a z => (hY₁1 a z).trans (le_max_left _ _)
  have hYos : ∀ z, OsBound P (fun a => Y a z) s C₀ := fun z => osBound_max (hY₁os z) (hY₂os z)
  obtain ⟨hbdd, -⟩ := hrem P hP.1 Y (fun a z => zero_le_one.trans (hY1 a z)) hYos
  have hL : Measurable fun q : Vec d × CoefficientField d Λ => latticeSupScale (Y q.2) q.1 :=
    measurable_latticeSupScale fun z => (hYos z).1
  have heq : ∀ a, BddAbove (range fun z => 2 * d * Y a z - euclideanNorm (latticeShift z)) →
      ∀ x, max 1 (latticeSupScale (Y a) x) = latticeSupScale (Y a) x := fun a h x =>
    max_eq_right (one_le_latticeSupScale hd1 h (hY1 a) x)
  refine ⟨fun x a => max 1 (latticeSupScale (Y a) x), fun x a => le_max_left _ _,
    fun y => ?_, ?_⟩
  · have hm : Measurable fun a => max 1 (latticeSupScale (Y a) y) :=
      (measurable_const.max hL).comp (measurable_const.prodMk measurable_id)
    refine (hpow P hP.1 Y hY1 (fun z => ?_) y).of_le_ae hm ?_
    · rw [show (σ + d) / 2 = s from rfl]
      exact hYos z
    filter_upwards [hbdd] with a h2
    rw [heq a h2 y, theorem820Scale, Real.rpow_one]
  -- condition 2 of Q2: the hypothesis `BddAbove …` of the lattice lemmas, almost surely
  filter_upwards [hbdd, hY₁ae, hY₂ae, ae_exists_correctorData_of_fluxCorrectors hd hΛ hP S T]
    with a hb ha1 ha2 hcd
  have h1le : ∀ z, Y₁ a z ≤ Y a z := fun z => le_max_left _ _
  have h2le : ∀ z, Y₂ a z ≤ Y a z := fun z => le_max_right _ _
  have hL2a := ha1 (bddAbove_supTerm_mono h1le hb)
  obtain ⟨cd, hφk, hSk, hDk⟩ := hcd
  have hFla := ha2 (bddAbove_supTerm_mono h2le hb) cd.S hSk
  refine ⟨cd, hφk, hDk, fun y => ⟨?_, ?_⟩⟩
  · have h0 := (hL2a y).mono' (one_le_latticeSupScale hd1 (bddAbove_supTerm_mono h1le hb)
      (hY₁1 a) y) ((latticeSupScale_mono h1le hb y).trans (le_max_right 1 _)) hθ1 hK1
    intro r hr k
    rw [hφk k]
    exact h0 r hr k
  · exact (hFla y).mono' (one_le_latticeSupScale hd1 (bddAbove_supTerm_mono h2le hb)
      (hY₂1 a) y) ((latticeSupScale_mono h2le hb y).trans (le_max_right 1 _)) hθ2 hK2

end Lemma99Scale

end QSH
