import QuantitativeStochasticHomogenization.AppD.PropositionD1FractionalUpperStatement

/-!
# Appendix D: the estimate (D.25) of the proof of Proposition D.1 (`α ∉ ℕ`)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Appendix D. Statement only (batch st-d2u), no proof. UNDER ERRATUM CHECK E-D.25, not frozen.

* `laplacianLift_statement`: the estimate (D.25) of the printed proof, Step 2 (AKM.txt 29967-29973),
  cited from [128, Lemma 5.3.1] (AKM.txt 29974, 29146-29147). A named input.
* `IsSobolevFamilyLpLoc`: `f ∈ W^{n,p}_loc(ℝ^d)` with its weak derivatives, the class of the `f`
  of (D.25).
-/

open MeasureTheory Set
open scoped ENNReal ContDiff

noncomputable section

namespace QSH

/-- `F ∈ W^{n,q}_loc(ℝ^d)` with its weak derivatives `G l = ∂_{l₁} ⋯ ∂_{l_j} F` along the lists of
coordinates of length `j ≤ n`: `G [] = F`, every `G l` is in `L^q(K)` for every compact `K`, and
`G (i :: l)` is the weak `i`-th derivative of `G l` on `ℝ^d` (the local version of
`IsSobolevFamilyLp`). -/
structure IsSobolevFamilyLpLoc {d : ℕ} (q : ℝ) (n : ℕ) (F : Vec d → ℝ)
    (G : List (Fin d) → Vec d → ℝ) : Prop where
  nil : G [] = F
  memLp : ∀ l : List (Fin d), l.length ≤ n → ∀ K : Set (Vec d), IsCompact K →
    MemLp (G l) (ENNReal.ofReal q) (volume.restrict K)
  weak : ∀ (l : List (Fin d)) (i : Fin d), l.length < n →
    HasWeakPartialDerivative univ i (G l) (G (i :: l))

/-- Open input: the estimate (D.25) cited from [128] (Triebel, *Interpolation Theory, Function
Spaces, Differential Operators*, Lemma 5.3.1; AKM.txt 29974, 29146-29147, 31095).

**(D.25)** (AKM.txt 29967-29973, Proof of Proposition D.1 for `α ∉ ℕ`, Step 2): for `p ∈ (1, ∞)`,
`α = m + β ∈ (0, ∞) \ ℕ` (`m ∈ ℕ`, `β ∈ (0, 1)`), `k ∈ ℕ` with `k > α` and `M ∈ ℕ` (the book's
`m`) with `k ≤ 2M < k + 2`, there is `C` such that every `u ∈ W^{-α,p}(ℝ^d)`, given as
`u = ∑_{l ∈ S} ∂^l f_l` with `f_l ∈ L^p(ℝ^d)` and `‖u‖_{W^{-α,p}(ℝ^d)} < ∞`, is `Δ^M F` for some
`F ∈ W^{2M−α,p}_loc(ℝ^d)` with `[F]_{W^{2M−α,p}(ℝ^d)} ≤ C ‖u‖_{W^{-α,p}(ℝ^d)}`. Here
`2M − α = n + γ` with `n = 2M − m − 1 ∈ ℕ` and `γ = 1 − β ∈ (0, 1)`: `F` is given with its weak
derivatives `G` up to the order `n` (`IsSobolevFamilyLpLoc`), `Δ^M F = u` is tested against
`g ∈ C_c^∞(ℝ^d)` (`∫ F Δ^M g = ⟨u, g⟩`), and `[F]_{W^{n+γ,p}} = ∑_{|w| = n} [∂_w F]_{W^{γ,p}}` is
the seminorm (B.3) (`fractionalSobolevSeminorm`). `α < k` is written `m < k`; `d ≥ 1`. -/
def laplacianLift_statement (d : ℕ) : Prop :=
  0 < d → ∀ p : ℝ, 1 < p → ∀ m : ℕ, ∀ β : ℝ, 0 < β → β < 1 → ∀ k : ℕ, m < k →
    ∀ M : ℕ, k ≤ 2 * M → 2 * M < k + 2 →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Finset (List (Fin d))) (f : List (Fin d) → Vec d → ℝ),
        (∀ l ∈ S, MemLp (f l) (ENNReal.ofReal p) volume) →
        negativeFractionalSobolevNormDistrib m β p S f < ⊤ →
          ∃ (F : Vec d → ℝ) (G : List (Fin d) → Vec d → ℝ),
            IsSobolevFamilyLpLoc p (2 * M - m - 1) F G ∧
            (∀ g : Vec d → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
              ∫ x, F x * iterLaplacian M g x = distribPairing S f g) ∧
            fractionalSobolevSeminorm (2 * M - m - 1) (1 - β) p G ≤
              ENNReal.ofReal C * negativeFractionalSobolevNormDistrib m β p S f

end QSH
