import QuantitativeStochasticHomogenization.AppE.PropositionE3Inputs
import QuantitativeStochasticHomogenization.AppE.PropositionE3Initial

/-!
# Proposition E.3: the local `L^∞` bound, unconditionally

Armstrong–Kuusi–Mourrat, Appendix E, Proposition E.3 (AKM.txt 30267–30289). Filled gap: the book
proves E.3 in one sentence by the parabolic De Giorgi–Nash–Moser theory. The local `L^∞` bound
`LocalLinftyBound` (one of the inputs `PropositionE3Inputs`) was proved in
`localLinftyBound_of_crossingEnergy` from the energy inequalities on the cylinders crossing the
initial time, the hook `CrossingTruncationEnergy`. Those are
`E3.crossingTruncationEnergy_posPart` and `E3.crossingTruncationEnergy_negPart`, for a bounded
`ψ`; a `ψ ∈ C^{0,β}_par` is bounded, since the norm `parabolicHolderNorm` contains the supremum.

* `exists_abs_le_of_isParabolicHolder`: `|ψ| ≤ M` on `V` for `ψ ∈ C^{0,β}_par(V)`;
* `localLinftyBound_holds`: the local `L^∞` bound for every `ψ`, `u` as in Proposition E.3.

CORRESPONDENCE: no line of AKM states these lemmas; they are the local boundedness step of the
De Giorgi–Nash–Moser theory behind AKM.txt 30288–30289.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- A function of `C^{0,β}_par(V)` is bounded on `V`: the norm contains the supremum. -/
theorem exists_abs_le_of_isParabolicHolder {β : ℝ} {V : Set (Vec d × ℝ)} {ψ : Vec d × ℝ → ℝ}
    (h : IsParabolicHolder β V ψ) : ∃ M : ℝ, ∀ z ∈ V, |ψ z| ≤ M := by
  have hfin : (⨆ z ∈ V, ENNReal.ofReal |ψ z|) ≠ ⊤ :=
    ne_top_of_le_ne_top h.2.ne (le_self_add (a := ⨆ z ∈ V, ENNReal.ofReal |ψ z|))
  refine ⟨(⨆ z ∈ V, ENNReal.ofReal |ψ z|).toReal, fun z hz => ?_⟩
  have hle : ENNReal.ofReal |ψ z| ≤ ⨆ z ∈ V, ENNReal.ofReal |ψ z| :=
    le_iSup₂ (f := fun z (_ : z ∈ V) => ENNReal.ofReal |ψ z|) z hz
  calc |ψ z| = (ENNReal.ofReal |ψ z|).toReal := (ENNReal.toReal_ofReal (abs_nonneg _)).symm
    _ ≤ _ := ENNReal.toReal_mono hfin hle

/-- **The local `L^∞` bound for Proposition E.3** (input of `PropositionE3Inputs`), with no
hypothesis on the cylinders crossing `t₀`: `localLinftyBound_of_crossingEnergy` with the hooks
discharged by `E3.crossingTruncationEnergy_posPart` and `E3.crossingTruncationEnergy_negPart`
(`ψ` is bounded). The constant depends only on `d` and `Λ`. -/
theorem localLinftyBound_holds (hd : 1 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ (a : CoefficientField d Λ) (U : Set (Vec d)), IsLipschitzDomain U →
      Bornology.IsBounded U → ∀ (t₀ t₁ β : ℝ) (ψ u : PDE.ParH1Function U (Ioo t₀ t₁)),
      IsParabolicHolder β (U ×ˢ Ioo t₀ t₁) ψ.toFun →
      IsParabolicSolution a U (Ioo t₀ t₁) u (fun _ => 0) →
      IsParabolicDirichletZero U t₀ t₁ (fun z => u.toFun z - ψ.toFun z)
        (fun z => u.grad z - ψ.grad z) →
      ∀ ρ₀ : ℝ, LocalLinftyBound (U ×ˢ Ioo t₀ t₁) u.toFun ψ.toFun t₁ ρ₀ C₂ := by
  obtain ⟨C₂, hC₂, hL⟩ := localLinftyBound_of_crossingEnergy hd hΛ
  refine ⟨C₂, hC₂, fun a U hUL hb t₀ t₁ β ψ u hψ hu hD ρ₀ => ?_⟩
  obtain ⟨M, hM⟩ := exists_abs_le_of_isParabolicHolder hψ
  exact hL a U hUL hb t₀ t₁ ψ u hu hD
    (E3.crossingTruncationEnergy_posPart hd hΛ a hUL hb ψ u hu hD hM)
    (E3.crossingTruncationEnergy_negPart hd hΛ a hUL hb ψ u hu hD hM) ρ₀

end QSH
