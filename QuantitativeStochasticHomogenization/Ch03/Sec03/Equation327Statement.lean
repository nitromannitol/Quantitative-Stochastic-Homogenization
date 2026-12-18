import QuantitativeStochasticHomogenization.Ch03.Sec03.HomogeneousParts

/-!
# Statements of (3.7) and of (3.27) in the book's setting

Book text and reading choices are in CORRESPONDENCE.md (Section 3.3, (3.7) and (3.27)).

* (3.7), p. 71: interior bound `‖∇^k u‖_{L^∞(B_{R/2})} ⩽ C R^{-k} ‖u‖_{L̲²(B_R)}` for
  `ā`-harmonic `u`, `ā` symmetric with `Id ⩽ ā ⩽ Λ Id`, `C(k, d, Λ)`.
* (3.25)-(3.27), p. 77: the equivalence of `‖p‖_{L̲²(B_r(y))}` and the sum of the norms of
  the Taylor parts of `p ∈ Ā_k` at `y`, with `C(k, d, Λ)` chosen before `ā`.
-/

open MeasureTheory

noncomputable section

namespace QSH

/-- The statement of **(3.7)** (p. 71), for every `k`, with `d ⩾ 2` and `1 ⩽ Λ`. -/
def Equation37Statement (d : ℕ) : Prop :=
  2 ≤ d → ∀ {Λ : ℝ}, 1 ≤ Λ → ∀ k : ℕ,
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A : Mat d, A.transpose = A → HomogenizedMatrixBounds A Λ →
      ∀ R : ℝ, 0 < R → ∀ u : Vec d → ℝ, IsL2HarmonicOn A (ball 0 R) u →
        ∃ v : Vec d → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) v (ball 0 R) ∧
          (∀ᵐ x ∂(volume.restrict (ball (0 : Vec d) R)), v x = u x) ∧
          ∀ x ∈ ball (0 : Vec d) (R / 2),
            Real.sqrt (∑ ι : Fin k → Fin d,
                (iteratedFDeriv ℝ k v x (fun l => Pi.single (ι l) 1)) ^ 2) ≤
              C * R ^ (-(k : ℤ)) * scalarRms volume (ball 0 R) u

/-- The statement of **(3.27)** (p. 77) in the book's setting, for every `k`, with
`d ⩾ 2` and `1 ⩽ Λ`. -/
def Equation327Statement (d : ℕ) : Prop :=
  2 ≤ d → ∀ {Λ : ℝ}, 1 ≤ Λ → ∀ k : ℕ,
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A : Mat d, A.transpose = A → HomogenizedMatrixBounds A Λ →
      ∀ p ∈ harmonicPolys A k, ∀ (y : Vec d) (r : ℝ), 0 < r →
        scalarRms volume (ball y r) p ≤
          ∑ m ∈ Finset.range (k + 1), scalarRms volume (ball y r)
            (fun x => (m.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ m p y (fun _ => x - y)) ∧
        ∑ m ∈ Finset.range (k + 1), scalarRms volume (ball y r)
            (fun x => (m.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ m p y (fun _ => x - y)) ≤
          C * scalarRms volume (ball y r) p

end QSH
