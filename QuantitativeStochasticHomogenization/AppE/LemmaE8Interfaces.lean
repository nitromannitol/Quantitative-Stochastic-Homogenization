import QuantitativeStochasticHomogenization.AppE.Statements

/-!
# Appendix E: the library inputs of the limit `δ → 0` in the proof of Lemma E.8

Library statements (no book statement), the compactness behind AKM.txt 30672-30676 of the proof
of Lemma E.8:

"This implies that there is a u satisfying (E.28) such that u_δ converges uniformly to u away from
(0, y) and, for any ε > 0, u_δ → u weakly in H¹par((ε², ∞) × Rd), and hence u, extended as zero in
(−∞, 0) is a continuous weak solution outside of (0, y)."

They are stated here as `Prop`s so that `lemma_E_8_of` (AppE/LemmaE8Of.lean) can take them as
hypotheses while their proofs are written separately:
* `localArzelaAscoli_statement` (proof: AppE/LocalArzelaAscoli.lean): a sequence of functions with
  uniform bounds and uniform parabolic Hölder bounds on the compacts of an open set has a
  subsequence converging uniformly on every compact to a function continuous on the set
  (Arzelà–Ascoli on each compact, diagonal extraction over an exhaustion);
* `weakL2Compactness_statement` (proof: AppE/WeakL2CompactnessAssembly.lean): a locally uniform
  limit of solutions in `(0, ∞) × ℝ^d` with locally bounded energy is a solution in
  `(0, ∞) × ℝ^d`, with a gradient obtained as a weak `L²` limit, whose energy on each cylinder is
  at most the `liminf`;
* `weakGradient_limit_statement` (proof: AppE/WeakGradientLimit.lean): weak gradients bounded in
  `L²` on every ball pass to an `L¹_loc` limit.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

/-- **Local Arzelà–Ascoli** on an open set `Ω ⊆ ℝ^d × ℝ` with the parabolic distance: if on every
compact `K ⊆ Ω` the functions `f k` are, for `k` large, bounded by `M` and parabolic `β`-Hölder with
constant `M`, then a subsequence converges uniformly on every compact of `Ω` to a function
continuous on `Ω`. -/
def localArzelaAscoli_statement (d : ℕ) : Prop :=
  ∀ Ω : Set (Vec d × ℝ), IsOpen Ω → ∀ β : ℝ, 0 < β → ∀ f : ℕ → Vec d × ℝ → ℝ,
    (∀ K ⊆ Ω, IsCompact K → ∃ M : ℝ, ∃ k₀ : ℕ, ∀ k, k₀ ≤ k → ∀ z ∈ K, ∀ w ∈ K,
      |f k z| ≤ M ∧ |f k z - f k w| ≤ M * parabolicDist z w ^ β) →
    ∃ (φ : ℕ → ℕ) (g : Vec d × ℝ → ℝ), StrictMono φ ∧ ContinuousOn g Ω ∧
      ∀ K ⊆ Ω, IsCompact K → TendstoUniformlyOn (fun k => f (φ k)) g atTop K

/-- **The limit of solutions in `(0, ∞) × ℝ^d`**: let `w k` (with spatial gradients `Dw k`) be, on
every cylinder `B_R × [t₀, t₁]` with `0 < t₀ < t₁` and for `k` large, almost everywhere equal to a
weak solution of `H¹_par` whose gradient is `Dw k`, with energy on the cylinder bounded uniformly in
`k`; and let `w k → u` uniformly on the compacts of `(0, ∞) × ℝ^d`, `u` continuous there. Then `u`
solves the equation in `(0, ∞) × ℝ^d` with a gradient `Du`, which is the weak gradient of
`u(t, ·)` on `ℝ^d` for almost every `t > 0` (the slice gradient a.e. in t, as for ParH1Function:
`∀ᵐ t ∂(volume.restrict (Ioi 0))`, the form of `PDE.ParH1Function.sliceWeakGradient` with
`I = Ioi 0`), and the energy of `Du` on each cylinder is at most the `liminf` of the energies of
`Dw k`. -/
def weakL2Compactness_statement (d : ℕ) (Λ : ℝ) : Prop :=
  ∀ (a : CoefficientField d Λ) (w : ℕ → Vec d × ℝ → ℝ) (Dw : ℕ → Vec d × ℝ → Vec d)
    (u : Vec d × ℝ → ℝ),
    (∀ R : ℝ, 0 < R → ∀ t₀ t₁ : ℝ, 0 < t₀ → t₀ < t₁ → ∀ᶠ k in atTop,
      ∃ v : PDE.ParH1Function (ball (0 : Vec d) R) (Icc t₀ t₁),
        v.toFun =ᵐ[volume.restrict (ball (0 : Vec d) R ×ˢ Icc t₀ t₁)] w k ∧
        (∀ z ∈ ball (0 : Vec d) R ×ˢ Icc t₀ t₁, v.grad z = Dw k z) ∧
        IsParabolicSolution a (ball (0 : Vec d) R) (Icc t₀ t₁) v (fun _ => 0)) →
    (∀ R : ℝ, 0 < R → ∀ t₀ t₁ : ℝ, 0 < t₀ → t₀ < t₁ → ∃ M : ℝ, ∀ᶠ k in atTop,
      ∫⁻ z in ball (0 : Vec d) R ×ˢ Icc t₀ t₁, ENNReal.ofReal (euclideanSq (Dw k z)) ≤
        ENNReal.ofReal M) →
    ContinuousOn u (univ ×ˢ Ioi 0) →
    (∀ K ⊆ univ ×ˢ Ioi (0 : ℝ), IsCompact K → TendstoUniformlyOn w u atTop K) →
    ∃ Du : Vec d × ℝ → Vec d,
      IsHalfSpaceParabolicSolution a u Du ∧
      (∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
        HasWeakGradient univ (PDE.parSlice u t) (PDE.parSlice Du t)) ∧
      ∀ U : Set (Vec d), IsOpen U → Bornology.IsBounded U → ∀ t₀ t₁ : ℝ, 0 < t₀ →
        ∫⁻ z in U ×ˢ Icc t₀ t₁, ENNReal.ofReal (euclideanSq (Du z)) ≤
          liminf (fun k => ∫⁻ z in U ×ˢ Icc t₀ t₁, ENNReal.ofReal (euclideanSq (Dw k z))) atTop

/-- **Weak gradients pass to the limit under a local `L²` bound** (library lemma, behind the
step "a.e. t → every t > 0" of the assembly of Lemma E.8, AKM.txt 30671-30676): if `f n` has weak
gradient `G n` on `ℝ^d`, `∫_{B_R} |G n|² ⩽ M R` for every `n` and every `R > 0`, and `f n → g`
in `L¹(B_R)` for every `R > 0`, with `g` locally integrable, then `g` has a weak gradient `Dg` on
`ℝ^d` with `∫_{B_R} |Dg|² ⩽ M R` for every `R > 0`. (`B_R` is the book's Euclidean ball `QSH.ball`.) -/
def weakGradient_limit_statement (d : ℕ) : Prop :=
  ∀ (f : ℕ → Vec d → ℝ) (G : ℕ → Vec d → Vec d) (g : Vec d → ℝ) (M : ℝ → ℝ),
    (∀ n, HasWeakGradient univ (f n) (G n)) →
    (∀ R : ℝ, 0 < R → ∀ n,
      ∫⁻ x in ball (0 : Vec d) R, ENNReal.ofReal (euclideanSq (G n x)) ≤ ENNReal.ofReal (M R)) →
    LocallyIntegrable g volume →
    (∀ R : ℝ, 0 < R →
      Tendsto (fun n => ∫⁻ x in ball (0 : Vec d) R, ENNReal.ofReal |f n x - g x|) atTop (𝓝 0)) →
    ∃ Dg : Vec d → Vec d, HasWeakGradient univ g Dg ∧
      ∀ R : ℝ, 0 < R →
        ∫⁻ x in ball (0 : Vec d) R, ENNReal.ofReal (euclideanSq (Dg x)) ≤ ENNReal.ofReal (M R)

end QSH
