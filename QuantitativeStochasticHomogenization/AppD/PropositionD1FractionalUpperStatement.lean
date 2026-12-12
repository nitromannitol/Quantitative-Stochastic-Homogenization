import QuantitativeStochasticHomogenization.AppD.PropositionD1Distribution

/-!
# Appendix D: Proposition D.1 (`α ∉ ℕ`), the second inequality of (D.2), and the estimate (D.25)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Appendix D. Statements only (batch st-d2u), no proofs.

* `propositionD1_fractional_upper_statement`: the second inequality of (D.2) (AKM.txt 29099-29106),
  for `p ∈ (1, ∞)` and `α = m + β ∉ ℕ`,
  `(∫_0^1 (t^{α/2} ‖u ∗ Φ(t, ·)‖_{L^p(ℝ^d)})^p dt/t)^{1/p} ≤ C ‖u‖_{W^{-α,p}(ℝ^d)}`, on the class
  of `propositionD1_distribution` (the first inequality of (D.2)): `u = ∑_{l ∈ S} ∂^l f_l`,
  `f_l ∈ L^p(ℝ^d)`.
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

/-- **Proposition D.1, the second inequality of (D.2)** (AKM.txt 29086-29106; proof, Step 2,
AKM.txt 29967-29991): for `p ∈ (1, ∞)` and `α = m + β` with `m ∈ ℕ` and `β ∈ (0, 1)`, there is
`C(α, p, d)` such that, for every `u = ∑_{l ∈ S} ∂^l f_l ∈ W^{-α,p}(ℝ^d)` with `f_l ∈ L^p(ℝ^d)`
(Remark B.6),
`(∫_0^1 (t^{α/2} ‖u ∗ Φ(t, ·)‖_{L^p(ℝ^d)})^p dt/t)^{1/p} ≤ C ‖u‖_{W^{-α,p}(ℝ^d)}`.
Both sides depend only on the distribution `u`; for `‖u‖_{W^{-α,p}} = ∞` the inequality is
trivially true. The left-hand side is the right-hand side of `propositionD1_distribution`. -/
def propositionD1_fractional_upper_statement (d : ℕ) : Prop :=
  ∀ p : ℝ, 1 < p → ∀ m : ℕ, ∀ β : ℝ, 0 < β → β < 1 →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Finset (List (Fin d))) (f : List (Fin d) → Vec d → ℝ),
      (∀ l ∈ S, MemLp (f l) (ENNReal.ofReal p) volume) →
        (∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ (p * (m + β) / 2) / t) *
            ∫⁻ x, ‖distribHeatFlow S f t x‖ₑ ^ p) ^ (1 / p) ≤
          ENNReal.ofReal C * negativeFractionalSobolevNormDistrib m β p S f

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
