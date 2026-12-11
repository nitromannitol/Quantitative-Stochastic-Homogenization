import QuantitativeStochasticHomogenization.Ch09.Sec02.Statements

/-!
# The Duhamel identity of Section 9.2: (9.74) and (9.84) (statement draft, batch b20)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 9.2. Two uses of the same integration by parts:

* (9.74), AKM.txt 23340–23353, used as (9.103) in the proof of (9.73) (AKM.txt 24111–24122):
  "The proof of (9.73) is based on the Duhamel formula. For every s, t ∈ (0, ∞) and x, y ∈ Rd, we
  write (P − K)(t + s, x, y) = ∫_{Rd} (P − K)(t, z, y) P(s, x, z) dz
  − ∫_t^{t+s} ∫_{Rd} (∂t − ∇z · a∇z) K(t′, z, y) P(t + s − t′, x, z) dz dt′. (9.74)"
* (9.84), AKM.txt 23676–23693, in the proof of Lemma 9.19, for the modification
  `K̃ = τK + (1 − τ)K̄` of (9.83): "If K̃ satisfies (9.83), then by an integration by parts—passing
  the parabolic operator from K̃ to P and using that P is a solution—we find that
  ∫_t^{t+s} ∫_{Rd} (∂t − ∇z · a∇z) K̃(t′, z) P(t + s − t′, x, z) dz dt′
  = K̃(t + s, x) − ∫_{Rd} K̃(t, z) P(s, x, z) dz ... (9.84)"

`duhamelTwoScale_statement` is the identity for every function of the two-scale class
`W(t′, z) = A(t′, z) + ∑_k B_k(t′, z) φ_{e_k}(z)` on `[t, t + s]`; `K` (9.59) (with
`A = Q − ∑_k (φ_{e_k} ∗ Φ(t′, ·))(y) ∂_{x_k}Q`, `B_k = ∂_{x_k}Q`) and `K̃` (with the Lipschitz cut-off
`τ`) are in the class. `duhamel_9_74_statement` is the case `W = K` written as (9.74), with the
integrand of `lemma_9_19_statement` character for character.

No proof here (statement card c93).
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-- **A function of the two-scale class**, `W(t′, z) = A(t′, z) + ∑_k B_k(t′, z) φ_k(z)`. -/
def twoScaleClass (A : ℝ → Vec d → ℝ) (B : Fin d → ℝ → Vec d → ℝ) (φ : Fin d → Vec d → ℝ)
    (t' : ℝ) (z : Vec d) : ℝ :=
  A t' z + ∑ k : Fin d, B k t' z * φ k z

/-- **Its time derivative** `∂ₜW = A′ + ∑_k B′_k φ_k`, from given time derivatives `A′`, `B′_k`
(densities of `A`, `B_k` in time, see `IsTwoScaleCoefficients`). -/
def twoScaleClassTime (A' : ℝ → Vec d → ℝ) (B' : Fin d → ℝ → Vec d → ℝ)
    (φ : Fin d → Vec d → ℝ) (t' : ℝ) (z : Vec d) : ℝ :=
  A' t' z + ∑ k : Fin d, B' k t' z * φ k z

/-- **Its spatial gradient** `∇W = ∇A + ∑_k (φ_k ∇B_k + B_k ∇φ_k)`, with the weak gradients `Dφ k`
of the potentials. -/
def twoScaleClassGrad (A : ℝ → Vec d → ℝ) (B : Fin d → ℝ → Vec d → ℝ) (φ : Fin d → Vec d → ℝ)
    (Dφ : Fin d → Vec d → Vec d) (t' : ℝ) (z : Vec d) : Vec d :=
  gradient (A t') z + ∑ k : Fin d, (φ k z • gradient (B k t') z + B k t' z • Dφ k z)

/-- **The coefficients of the two-scale class on `[t₀, t₁]`**: for `F = A` and `F = B_k`,
* `z ↦ F(t′, z)` is `C¹` for `t′ ∈ [t₀, t₁]`, and `F`, `∇F` are jointly continuous on
  `[t₀, t₁] × ℝ^d`;
* `F` is absolutely continuous in time with density `F′`:
  `F(t′, z) = F(t₀, z) + ∫_{t₀}^{t′} F′(r, z) dr`, `F′` jointly measurable (a Lipschitz cut-off in
  time, as `τ` of (9.83), is allowed: its derivative exists only almost everywhere);
* `|F| + |∇F| + |F′| ≤ M(1 + |z|)^N` on `[t₀, t₁] × ℝ^d`. -/
structure IsTwoScaleCoefficients (t₀ t₁ : ℝ) (A A' : ℝ → Vec d → ℝ)
    (B B' : Fin d → ℝ → Vec d → ℝ) : Prop where
  contDiff : ∀ t' ∈ Icc t₀ t₁, ContDiff ℝ 1 (A t') ∧ ∀ k, ContDiff ℝ 1 (B k t')
  continuousOn : ContinuousOn (fun p : ℝ × Vec d => A p.1 p.2) (Icc t₀ t₁ ×ˢ univ) ∧
    ContinuousOn (fun p : ℝ × Vec d => gradient (A p.1) p.2) (Icc t₀ t₁ ×ˢ univ) ∧
    ∀ k, ContinuousOn (fun p : ℝ × Vec d => B k p.1 p.2) (Icc t₀ t₁ ×ˢ univ) ∧
      ContinuousOn (fun p : ℝ × Vec d => gradient (B k p.1) p.2) (Icc t₀ t₁ ×ˢ univ)
  measurable_time : Measurable (fun p : ℝ × Vec d => A' p.1 p.2) ∧
    ∀ k, Measurable (fun p : ℝ × Vec d => B' k p.1 p.2)
  absCont : ∀ z, ∀ t' ∈ Icc t₀ t₁, A t' z = A t₀ z + (∫ r in t₀..t', A' r z) ∧
    ∀ k, B k t' z = B k t₀ z + ∫ r in t₀..t', B' k r z
  growth : ∃ M : ℝ, ∃ N : ℕ, ∀ t' ∈ Icc t₀ t₁, ∀ z,
    |A t' z| + euclideanNorm (gradient (A t') z) + |A' t' z| ≤ M * (1 + euclideanNorm z) ^ N ∧
      ∀ k, |B k t' z| + euclideanNorm (gradient (B k t') z) + |B' k t' z| ≤
        M * (1 + euclideanNorm z) ^ N

/-- **The Duhamel identity for the two-scale class**, (9.84), AKM.txt 23676–23693 (and (9.74),
AKM.txt 23340–23353, for `W = K`):

"by an integration by parts—passing the parabolic operator from K̃ to P and using that P is a
solution—we find that ∫_t^{t+s} ∫_{Rd} (∂t − ∇z · a∇z) K̃(t′, z) P(t + s − t′, x, z) dz dt′
= K̃(t + s, x) − ∫_{Rd} K̃(t, z) P(s, x, z) dz"

for every `W = A + ∑_k B_k φ_{e_k}` of the two-scale class on `[t, t + s]` (`IsTwoScaleCoefficients`).

As in `lemma_9_19_statement`, `∇z · a∇z W` is a distribution (`φ_{e_k} ∈ H¹_loc`), so the space
integral is in weak form: `∫ (∂ₜW(t′, z) P(t + s − t′, x, z) + a(z)∇W(t′, z) · ∇zP(t + s − t′, x, z)) dz`,
`∇zP(t + s − t′, x, z) = DyG a (t + s − t′) x z`.

The conclusion asserts that the space integrand is integrable for every `t′ ∈ [t, t + s)` and the
time integrand is interval integrable on `[t, t + s]`, so neither Bochner integral is a junk `0`.

Hypotheses:
* `∀ᵐ a ∂P`: the corrector equations hold `P`-a.s. (`Corrector.harmonic`, `weak_gradient`);
  `A`, `B` may depend on `a` (they are quantified after `a`).
* FILL: the potentials are continuous (as in `lemma_9_15_statement`, ruling L915-cont): `W` is
  evaluated at the point `x`, the limit of `∫ W(t′, z) P(t + s − t′, x, z) dz` as `t′ → t + s`. -/
def duhamelTwoScale_statement : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ Λ : ℝ, 1 ≤ Λ →
    ∀ (P : Measure (CoefficientField d Λ)) (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
      (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d)
      (φ : (k : Fin d) → Corrector P (unitVector k)),
      IsGreenFunctionData P G DxG DyG →
      ∀ᵐ a ∂P, (∀ k : Fin d, Continuous ((φ k).potential a)) →
        ∀ t s : ℝ, 0 < t → 0 < s → ∀ x : Vec d,
        ∀ (A A' : ℝ → Vec d → ℝ) (B B' : Fin d → ℝ → Vec d → ℝ),
          IsTwoScaleCoefficients t (t + s) A A' B B' →
          (∀ t' ∈ Ico t (t + s), Integrable (fun z =>
              twoScaleClassTime A' B' (fun k => (φ k).potential a) t' z * G a (t + s - t') x z +
                dot ((a z).mulVec (twoScaleClassGrad A B (fun k => (φ k).potential a)
                    (fun k => (φ k).grad a) t' z))
                  (DyG a (t + s - t') x z))) ∧
          IntervalIntegrable (fun t' => ∫ z,
              twoScaleClassTime A' B' (fun k => (φ k).potential a) t' z * G a (t + s - t') x z +
                dot ((a z).mulVec (twoScaleClassGrad A B (fun k => (φ k).potential a)
                    (fun k => (φ k).grad a) t' z))
                  (DyG a (t + s - t') x z)) volume t (t + s) ∧
          (∫ t' in t..(t + s), ∫ z,
              twoScaleClassTime A' B' (fun k => (φ k).potential a) t' z * G a (t + s - t') x z +
                dot ((a z).mulVec (twoScaleClassGrad A B (fun k => (φ k).potential a)
                    (fun k => (φ k).grad a) t' z))
                  (DyG a (t + s - t') x z)) =
            twoScaleClass A B (fun k => (φ k).potential a) (t + s) x -
              ∫ z, twoScaleClass A B (fun k => (φ k).potential a) t z * G a s x z

/-- **The Duhamel formula (9.74)**, AKM.txt 23340–23353 (used as (9.103), AKM.txt 24111–24122):

"The proof of (9.73) is based on the Duhamel formula. For every s, t ∈ (0, ∞) and x, y ∈ Rd, we
write (P − K)(t + s, x, y) = ∫_{Rd} (P − K)(t, z, y) P(s, x, z) dz
− ∫_t^{t+s} ∫_{Rd} (∂t − ∇z · a∇z) K(t′, z, y) P(t + s − t′, x, z) dz dt′. (9.74)"

The space integral of `(∂t − ∇z · a∇z)K` is in the weak form of `lemma_9_19_statement` ((9.84)), whose
integrand is repeated here character for character. The time integral over `(t, t + s)` is part of
the conclusion (`IntervalIntegrable`), so the Bochner integral is not a junk `0`. FILL: the potentials
are continuous (ruling L915-cont), because (9.74) is evaluated at the point `x`, where `K(t + s, x, y)`
contains `φ_{e_k}(x)`. The case `W = K` of `duhamelTwoScale_statement` together with the semigroup
property `P(t + s, x, y) = ∫ P(t, z, y) P(s, x, z) dz` (text of b20-draft §2). -/
def duhamel_9_74_statement : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ Λ : ℝ, 1 ≤ Λ →
    ∀ (P : Measure (CoefficientField d Λ)) (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
      (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d)
      (φ : (k : Fin d) → Corrector P (unitVector k)),
      IsGreenFunctionData P G DxG DyG →
      ∀ᵐ a ∂P, (∀ k : Fin d, Continuous ((φ k).potential a)) →
        ∀ t s : ℝ, 0 < t → 0 < s → ∀ x y : Vec d,
          IntervalIntegrable (fun t' => ∫ z,
              (deriv (fun τ => twoScaleFirstMoment (homogenizedMatrix P) (G a)
                  (fun k => (φ k).potential a) τ z y) t' * G a (t + s - t') x z +
                dot ((a z).mulVec (twoScaleFirstMomentGrad (homogenizedMatrix P) (G a)
                    (fun k => (φ k).potential a) (fun k => (φ k).grad a) t' z y))
                  (DyG a (t + s - t') x z))) volume t (t + s) ∧
          G a (t + s) x y - twoScaleFirstMoment (homogenizedMatrix P) (G a)
              (fun k => (φ k).potential a) (t + s) x y =
            (∫ z, (G a t z y - twoScaleFirstMoment (homogenizedMatrix P) (G a)
                (fun k => (φ k).potential a) t z y) * G a s x z) -
              ∫ t' in t..(t + s), ∫ z,
                (deriv (fun τ => twoScaleFirstMoment (homogenizedMatrix P) (G a)
                    (fun k => (φ k).potential a) τ z y) t' * G a (t + s - t') x z +
                  dot ((a z).mulVec (twoScaleFirstMomentGrad (homogenizedMatrix P) (G a)
                      (fun k => (φ k).potential a) (fun k => (φ k).grad a) t' z y))
                    (DyG a (t + s - t') x z))

end QSH
