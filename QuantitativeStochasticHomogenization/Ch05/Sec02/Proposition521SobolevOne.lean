import QuantitativeStochasticHomogenization.Ch05.Sec02.Proposition521GFF
import QuantitativeStochasticHomogenization.Ch05.Sec02.WhiteNoiseSobolevOneEval

import QuantitativeStochasticHomogenization.Ch05.Sec02.Proposition521Loc

/-!
# Proposition 5.21 on `W^{α,1}(ℝ^d; ℝ^d)` tests with compact support: the statement

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Proposition 5.21 (p. 211): "There exists a random element ∇Ψ of
`W^{−α,∞}_{pot,loc}(ℝ^d)` such that the evaluation of ∇Ψ against `f ∈ W^{α,1}(ℝ^d; ℝ^d)` with
compact support, denoted by ∇Ψ(f), is a centered Gaussian with variance
`∫_{ℝ^d} (P_ā f) · Q (P_ā f)`. Moreover, there exists a constant `C(d) < ∞` such that
`sup {∇Ψ(f) : ‖f‖_{W^{α,1}(ℝ^d;ℝ^d)} ≤ 1 and supp f ⊆ B₁} ≤ O₂(C|Q|^{1/2})` (5.48)."
The proof (pp. 211–214) defines `∇Ψ(f) := W(P_ā f)` (5.49) on smooth tests and proves
the convergence of the cutoffs in `W^{−α,∞}_loc`; it does not return to the evaluation on
`W^{α,1}` tests.

## Reading choices

* `W^{α,1}(ℝ^d)` and "with compact support", "supp f ⊆ B₁": as for Proposition 5.14
  (`IsWAlphaOne`, `wAlphaOneNorm`, `HasCompactSupport`, `tsupport f ⊆ ball 0 1`), componentwise.
* `‖f‖_{W^{α,1}(ℝ^d; ℝ^d)}`: the sum `Σᵢ ‖fᵢ‖_{W^{α,1}(ℝ^d)}` of the norms of the components (the
  print fixes no norm on `ℝ^d`; any other is equivalent up to `C(d)`), as `vecSmoothSobolevOneNorm`
  on smooth tests.
* "the evaluation of ∇Ψ against f": an evaluation map `E`, existential, extending
  `∇Ψ(f) = Σᵢ ∇Ψᵢ(fᵢ)` from the smooth tests and bounded on the tests supported in each ball; with
  the density of smooth tests in `W^{α,1}` (p. 466) these determine `E ∇Ψ f`.
* Linearity of `E ∇Ψ` on compactly supported `W^{α,1}` tests: not printed for Proposition 5.21; it
  is read from "random element of `W^{−α,∞}`" (a linear functional), as (5.21) for Proposition 5.14.
* The law: "centered Gaussian with variance `∫ P_ā f · Q P_ā f`" in the form of `IsGradientGFF`
  (the push-forward of `P` is `gaussianReal 0 v`, `P_ā f` a field `G` with
  `IsHelmholtzProjection ā f G`); with the linearity this gives the joint Gaussian law.
* (5.48) on `W^{α,1}` tests in the reading of Remark 5.15, with the same majorant `X` as on the
  smooth tests.
* One random element: (i) is stated on the same law `P` as `∇Ψ ∈ W^{−α,∞}_{pot,loc}`, as the print
  asks for one `∇Ψ` with both properties.

## Evaluation on Sobolev tests

* The vector ball bounds give the component ball bounds (`abs_eval_component_le_of_vecBound`,
  the test `ψ eᵢ`), and the bound on `B₁` can be taken to be `X` (`abs_eval_component_le_update`).
* `vecMollifiedEval ∇Ψ f = Σᵢ mollifiedEval ∇Ψᵢ fᵢ`, the evaluation of Proposition 5.14 on
  each component; on a sample with every-ball bounds it satisfies `GradientGFFEvaluation`
  (`gradientGFFEvaluation_of_ballBounds`).
* A compactly supported `f ∈ W^{α,1}(ℝ^d; ℝ^d)` is in `L²` (`memLp_vecTest`), with its
  `L²(ℝ^d; ℝ^d)` class (`exists_lp_ae_eq`).
* For a gradient GFF `W` that agrees with the pairing on smooth tests,
  `vecMollifiedEval ∇Ψ f = W(F)` almost surely (`vecMollifiedEval_ae_eq_gffLimit`, with (5.47) on
  `L²`, `IsGradientGFF.memLp_and_integral_sq_le`), so its law is that of `W(F)`
  (`map_vecMollifiedEval`).
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal

noncomputable section

namespace QSH.WhiteNoise

variable {d : ℕ}

/-- **The norm (B.4) of `W^{-α,∞}(U; ℝ^d)`** of a vector sample (p. 467): the supremum of
`∇Ψ(f) = Σᵢ ∇Ψᵢ(fᵢ)` over smooth `f` with components in `C_c^∞(U)` and
`Σᵢ ‖fᵢ‖_{W^{α,1}(U)} ≤ 1` (the norm (B.3) on `U`, `sobolevNormOn`). -/
def vecNegSobolevInftyNormOn (α : ℝ) (U : Set (Vec d)) (w : VecNoiseSample d) : ℝ≥0∞ :=
  ⨆ f : {f : Fin d → NoiseTest d //
      (∀ i, tsupport (f i : Vec d → ℝ) ⊆ U) ∧ ∑ i, sobolevNormOn α 1 U (f i) ≤ 1},
    ENNReal.ofReal (vecPairing w f.1)

/-- **`∇Ψ ∈ W^{-α,∞}_loc(ℝ^d; ℝ^d)`** (p. 496): `‖∇Ψ‖_{W^{-α,∞}(B_r)} < ∞` for every
`r > 0`. -/
def IsVecLocNegSobolevInfty (α : ℝ) (w : VecNoiseSample d) : Prop :=
  ∀ r : ℝ, 0 < r → vecNegSobolevInftyNormOn α (ball 0 r) w ≠ ⊤

/-- **The almost sure part of Proposition 5.21 on `W^{α,1}(ℝ^d; ℝ^d)` tests with compact
support** (p. 211), for a sample `w = (∇Ψ, X)` and an evaluation map `E` (`E ∇Ψ f` is
"the evaluation of ∇Ψ against f, denoted by ∇Ψ(f)"); a test is `f = (f₁, …, f_d)` with each
`fᵢ ∈ W^{α,1}(ℝ^d)` given with its weak derivatives `g i` (`IsWAlphaOne`), and
`‖f‖_{W^{α,1}(ℝ^d; ℝ^d)}` is read as `Σᵢ ‖fᵢ‖_{W^{α,1}(ℝ^d)}`:
* `E ∇Ψ` extends `∇Ψ(f) = Σᵢ ∇Ψᵢ(fᵢ)` from the smooth tests;
* `E ∇Ψ` is continuous on the tests supported in each ball `B_r`, in `‖·‖_{W^{α,1}(ℝ^d; ℝ^d)}`
  (with the density of smooth tests, p. 466, these two items determine `E ∇Ψ f`);
* linearity, `E ∇Ψ (c f + h) = c E ∇Ψ f + E ∇Ψ h` for compactly supported `W^{α,1}` tests: a
  reading of "random element of `W^{−α,∞}`" (not printed for 5.21; (5.21) for Proposition 5.14);
* (5.48) in the reading of Remark 5.15: `|E ∇Ψ f| ≤ X` for `‖f‖_{W^{α,1}(ℝ^d; ℝ^d)} ≤ 1` and
  `supp fᵢ ⊆ B₁` for every `i`. -/
def GradientGFFEvaluation (α : ℝ) (E : VecNoiseSample d → (Fin d → Vec d → ℝ) → ℝ)
    (w : VecNoiseSample d × ℝ) : Prop :=
  (∀ φ : Fin d → NoiseTest d, E w.1 (fun i => (φ i : Vec d → ℝ)) = vecPairing w.1 φ) ∧
  (∀ r : ℝ, 0 < r → ∃ M : ℝ, ∀ (f : Fin d → Vec d → ℝ) (g : Fin d → List (Fin d) → Vec d → ℝ),
    (∀ i, IsWAlphaOne α (f i) (g i)) → (∀ i, tsupport (f i) ⊆ ball 0 r) →
      |E w.1 f| ≤ M * ∑ i, (wAlphaOneNorm α (g i)).toReal) ∧
  (∀ (f h : Fin d → Vec d → ℝ) (gf gh : Fin d → List (Fin d) → Vec d → ℝ) (c : ℝ),
    (∀ i, IsWAlphaOne α (f i) (gf i)) → (∀ i, HasCompactSupport (f i)) →
    (∀ i, IsWAlphaOne α (h i) (gh i)) → (∀ i, HasCompactSupport (h i)) →
      E w.1 (c • f + h) = c * E w.1 f + E w.1 h) ∧
  ∀ (f : Fin d → Vec d → ℝ) (g : Fin d → List (Fin d) → Vec d → ℝ),
    (∀ i, IsWAlphaOne α (f i) (g i)) → (∀ i, tsupport (f i) ⊆ ball 0 1) →
      ∑ i, wAlphaOneNorm α (g i) ≤ 1 → |E w.1 f| ≤ w.2

/-- **Proposition 5.21** (p. 211): for `α > d/2` there is `C(d, α)` such that, for
every `ā` symmetric with (5.46) and every nonnegative symmetric `Q`, there is a law `P` of a vector
sample `∇Ψ` and a real majorant `X` with all the items of `GradientGFFLocNegSobolev` (a random
element of `W^{−α,∞}_{pot,loc}(ℝ^d)`, the gradient GFF on smooth tests, and (5.48) on smooth tests),
and, on the same `P`, an evaluation map `E` with:
* almost surely `GradientGFFEvaluation α E (∇Ψ, X)`: `E ∇Ψ` extends `∇Ψ` from the smooth tests, is
  continuous on the tests supported in each ball, is linear, and (5.48) holds on compactly
  supported `W^{α,1}(ℝ^d; ℝ^d)` tests with the same `X`;
* for every `f ∈ W^{α,1}(ℝ^d; ℝ^d)` with compact support, `E ∇Ψ f` is a centered Gaussian with
  variance `∫ (P_ā f) · Q (P_ā f)`, where `P_ā f` is a field `G` with
  `IsHelmholtzProjection ā f G` (the law in the form of `IsGradientGFF`).
The norm `‖f‖_{W^{α,1}(ℝ^d; ℝ^d)}` is read as the sum of the norms of the components, and the
linearity of `E ∇Ψ` as part of "random element of `W^{−α,∞}`"; see `GradientGFFEvaluation`. -/
def GradientGFFSobolevOneTests : Prop :=
  ∀ (d : ℕ) (α : ℝ) (hα : (d : ℝ) / 2 < α), ∃ C : ℝ, 0 < C ∧
    ∀ A : Mat d, A.transpose = A → (∀ ξ : Vec d, dot ξ ξ ≤ dot ξ (A.mulVec ξ)) →
    ∀ Q : Mat d, Q.PosSemidef →
      ∃ (P : Measure (VecNoiseSample d × ℝ)) (_ : IsProbabilityMeasure P),
        (∃ W : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d)) →
            VecNoiseSample d × ℝ → ℝ,
          IsGradientGFF d P A Q W ∧
          ∀ (f : Fin d → NoiseTest d)
            (F : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))),
            (∀ᵐ x ∂volume, ∀ i, (F x).ofLp i = f i x) →
            W F =ᵐ[P] fun w => vecPairing w.1 f) ∧
        (∀ᵐ w ∂P, ∀ f : Fin d → NoiseTest d, testDivergence f = 0 → vecPairing w.1 f = 0) ∧
        (∀ θ : ℝ, C * Real.sqrt (matrixSize Q) < θ → OsBound P Prod.snd 2 θ) ∧
        (∀ᵐ w ∂P, ∀ f : Fin d → NoiseTest d,
          (∀ i, tsupport (f i : Vec d → ℝ) ⊆ ball 0 1) →
          vecSmoothSobolevOneNorm ⟨α, (by positivity : 0 ≤ (d : ℝ) / 2).trans hα.le⟩ f ≤ 1 →
          |vecPairing w.1 f| ≤ w.2) ∧
        (∀ᵐ w ∂P, IsVecLocNegSobolevInfty α w.1) ∧
        ∃ E : VecNoiseSample d → (Fin d → Vec d → ℝ) → ℝ,
          (∀ᵐ w ∂P, GradientGFFEvaluation α E w) ∧
          ∀ (f : Fin d → Vec d → ℝ) (g : Fin d → List (Fin d) → Vec d → ℝ),
            (∀ i, IsWAlphaOne α (f i) (g i)) → (∀ i, HasCompactSupport (f i)) →
            ∃ G : Vec d → Vec d, IsHelmholtzProjection A (fun x i => f i x) G ∧
              P.map (fun w => E w.1 f) =
                gaussianReal 0 (∫ x, dot (G x) (Q.mulVec (G x))).toNNReal

/-! ### Ball bounds of the components -/

/-- `‖0‖_{W^{α,1}(ℝ^d)} = 0`. -/
theorem smoothSobolevOneNorm_zero_test (α : ℝ≥0) :
    smoothSobolevOneNorm α (0 : NoiseTest d) = 0 := by
  simpa using smoothSobolevOneNorm_smul α 0 (0 : NoiseTest d)

/-- `∇Ψ(ψ eᵢ) = ∇Ψᵢ(ψ)`. -/
theorem vecPairing_single (w : VecNoiseSample d) (i : Fin d) (ψ : NoiseTest d) :
    vecPairing w (Pi.single i ψ) = w i ψ := by
  unfold vecPairing
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, map_zero]
  · exact fun h => absurd (Finset.mem_univ i) h

/-- `‖ψ eᵢ‖_{W^{α,1}(ℝ^d; ℝ^d)} = ‖ψ‖_{W^{α,1}(ℝ^d)}`. -/
theorem vecSmoothSobolevOneNorm_single (α : ℝ≥0) (i : Fin d) (ψ : NoiseTest d) :
    vecSmoothSobolevOneNorm α (Pi.single i ψ) = smoothSobolevOneNorm α ψ := by
  unfold vecSmoothSobolevOneNorm
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, smoothSobolevOneNorm_zero_test]
  · exact fun h => absurd (Finset.mem_univ i) h

/-- The components of `ψ eᵢ` are supported where `ψ` is. -/
theorem tsupport_single_subset {i : Fin d} {ψ : NoiseTest d} {U : Set (Vec d)}
    (hψ : tsupport (ψ : Vec d → ℝ) ⊆ U) (j : Fin d) :
    tsupport (((Pi.single i ψ : Fin d → NoiseTest d) j) : Vec d → ℝ) ⊆ U := by
  by_cases hj : j = i
  · rw [hj, Pi.single_eq_same]
    exact hψ
  · rw [Pi.single_eq_of_ne hj]
    simp

/-- **The vector ball bound gives the component ball bound**: if `|∇Ψ(f)| ≤ X` for the smooth
vector tests `f` with components supported in `B_r` and `‖f‖_{W^{α,1}(ℝ^d; ℝ^d)} ≤ 1`, then
`|∇Ψᵢ(ψ)| ≤ X` for every component `i` and every smooth `ψ` supported in `B_r` with
`‖ψ‖_{W^{α,1}(ℝ^d)} ≤ 1` (the test `f = ψ eᵢ`). -/
theorem abs_eval_component_le_of_vecBound {α : ℝ≥0} {w : VecNoiseSample d} {r X : ℝ}
    (hv : ∀ f : Fin d → NoiseTest d, (∀ i, tsupport (f i : Vec d → ℝ) ⊆ ball 0 r) →
      vecSmoothSobolevOneNorm α f ≤ 1 → |vecPairing w f| ≤ X)
    (i : Fin d) (ψ : NoiseTest d) (hψ : tsupport (ψ : Vec d → ℝ) ⊆ ball 0 r)
    (hn : smoothSobolevOneNorm α ψ ≤ 1) : |w i ψ| ≤ X := by
  have h := hv (Pi.single i ψ) (tsupport_single_subset hψ)
    ((vecSmoothSobolevOneNorm_single α i ψ).trans_le hn)
  rwa [vecPairing_single] at h

/-- **The component ball bounds with the bound `X` of (5.48) on `B₁`**: from ball bounds `M_R`
of the components on every `B_{R+1}` and the bound `X` of (5.48) on the smooth vector tests in
`B₁`, the components have the ball bounds `M'_R` with `M'_0 = X` and `M'_R = M_R` for `R ≥ 1`. -/
theorem abs_eval_component_le_update {α : ℝ≥0} {w : VecNoiseSample d × ℝ} {M : ℕ → ℝ}
    (hw : ∀ (i : Fin d) (R : ℕ) (ψ : NoiseTest d), tsupport (ψ : Vec d → ℝ) ⊆ ball 0 (R + 1) →
      smoothSobolevOneNorm α ψ ≤ 1 → |w.1 i ψ| ≤ M R)
    (h1 : ∀ f : Fin d → NoiseTest d, (∀ i, tsupport (f i : Vec d → ℝ) ⊆ ball 0 1) →
      vecSmoothSobolevOneNorm α f ≤ 1 → |vecPairing w.1 f| ≤ w.2)
    (i : Fin d) (R : ℕ) (ψ : NoiseTest d) (hψ : tsupport (ψ : Vec d → ℝ) ⊆ ball 0 (R + 1))
    (hn : smoothSobolevOneNorm α ψ ≤ 1) : |w.1 i ψ| ≤ Function.update M 0 w.2 R := by
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · rw [Function.update_self]
    exact abs_eval_component_le_of_vecBound h1 i ψ (by simpa using hψ) hn
  · rw [Function.update_of_ne hR.ne']
    exact hw i R ψ hψ hn

/-! ### Evaluation by smooth approximation -/

/-- **The evaluation of `∇Ψ` against `f = (f₁, …, f_d)`**: `Σᵢ mollifiedEval ∇Ψᵢ fᵢ`, each term
`lim_n ∇Ψᵢ(ζ_{1/(n+1)} ∗ fᵢ)`. -/
def vecMollifiedEval (w : VecNoiseSample d) (f : Fin d → Vec d → ℝ) : ℝ :=
  ∑ i, mollifiedEval (w i) (f i)

/-- A support in `B_r` is a support in `B_{⌈r⌉ + 1}`. -/
theorem tsupport_subset_ball_ceil {u : Vec d → ℝ} {r : ℝ} (h : tsupport u ⊆ ball 0 r) :
    tsupport u ⊆ ball 0 ((⌈r⌉₊ : ℝ) + 1) := h.trans fun x hx => by
  have hx' : euclideanNorm (x - 0) < r := hx
  show euclideanNorm (x - 0) < ⌈r⌉₊ + 1
  linarith [Nat.le_ceil r]

/-- **The mollified pairings converge to the evaluation**: on a sample whose components have
ball bounds on every `B_{R+1}`, `∇Ψ(ζ_{1/(n+1)} ∗ f) → vecMollifiedEval ∇Ψ f` for every `f` with
components in `W^{α,1}(ℝ^d)` with compact support (`tendsto_mollifiedEval`, componentwise). -/
theorem tendsto_vecMollifiedEval {α : ℝ≥0} {w : VecNoiseSample d} {M : ℕ → ℝ}
    (hw : ∀ (i : Fin d) (R : ℕ) (ψ : NoiseTest d), tsupport (ψ : Vec d → ℝ) ⊆ ball 0 (R + 1) →
      smoothSobolevOneNorm α ψ ≤ 1 → |w i ψ| ≤ M R)
    {f : Fin d → Vec d → ℝ} {g : Fin d → List (Fin d) → Vec d → ℝ}
    (hg : ∀ i, IsWAlphaOne α (f i) (g i)) (hfc : ∀ i, HasCompactSupport (f i)) :
    Tendsto (fun n : ℕ => vecPairing w fun i => mollifiedTest (1 / ((n : ℝ) + 1)) (f i)) atTop
      (𝓝 (vecMollifiedEval w f)) := by
  simp only [vecPairing, vecMollifiedEval]
  exact tendsto_finsetSum _ fun i _ => tendsto_mollifiedEval (hw i) (hg i) (hfc i)

/-- **The evaluation on a sample with ball bounds**: `vecMollifiedEval` satisfies
`GradientGFFEvaluation` at `(∇Ψ, X)` when the components of `∇Ψ` have ball bounds `M_R` on every
`B_{R+1}` and `|∇Ψ(f)| ≤ X` for the smooth vector tests `f` in `B₁` with
`‖f‖_{W^{α,1}(ℝ^d; ℝ^d)} ≤ 1` ((5.48) on smooth tests).

Filled gap (Proposition 5.21 (i), p. 211: the evaluation of `∇Ψ` against compactly
supported `f ∈ W^{α,1}(ℝ^d; ℝ^d)`, and (5.48) for such `f`, are stated but not constructed in the
proof). Componentwise, the evaluation by density of Proposition 5.14 (`mollifiedEval`; Filled gap
on `tendsto_wkpNorm_mollifierConv_sub`), on the almost sure event of the every-ball bounds; (5.48)
by the contraction `wAlphaOneNorm_mollifiedTest_le` with the same `X`. -/
theorem gradientGFFEvaluation_of_ballBounds {α : ℝ≥0} {w : VecNoiseSample d × ℝ} {M : ℕ → ℝ}
    (hw : ∀ (i : Fin d) (R : ℕ) (ψ : NoiseTest d), tsupport (ψ : Vec d → ℝ) ⊆ ball 0 (R + 1) →
      smoothSobolevOneNorm α ψ ≤ 1 → |w.1 i ψ| ≤ M R)
    (h1 : ∀ f : Fin d → NoiseTest d, (∀ i, tsupport (f i : Vec d → ℝ) ⊆ ball 0 1) →
      vecSmoothSobolevOneNorm α f ≤ 1 → |vecPairing w.1 f| ≤ w.2) :
    GradientGFFEvaluation (α : ℝ) vecMollifiedEval w := by
  have hw' : ∀ (i : Fin d) (R : ℕ) (ψ : NoiseTest d),
      tsupport (ψ : Vec d → ℝ) ⊆ ball 0 (R + 1) → smoothSobolevOneNorm α ψ ≤ 1 →
        |w.1 i ψ| ≤ Function.update M 0 w.2 R :=
    abs_eval_component_le_update hw h1
  -- `0 ≤ X`: (5.48) at the zero test (this also covers `d = 0`)
  have hX : 0 ≤ w.2 := by
    have h := h1 (fun _ => 0) (fun _ => by simp)
      (by simp [vecSmoothSobolevOneNorm, smoothSobolevOneNorm_zero_test])
    simpa [vecPairing] using h
  refine ⟨fun φ => ?_, fun r _ => ⟨Function.update M 0 w.2 ⌈r⌉₊, fun f g hg hf => ?_⟩,
    fun f h gf gh c hgf hfc hgh hhc => ?_, fun f g hg hf hn => ?_⟩
  · -- the extension
    simp only [vecMollifiedEval, vecPairing]
    exact Finset.sum_congr rfl fun i _ => mollifiedEval_eq (hw' i) (φ i)
  · -- the bound on each ball
    simp only [vecMollifiedEval]
    calc |∑ i, mollifiedEval (w.1 i) (f i)| ≤ ∑ i, |mollifiedEval (w.1 i) (f i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, Function.update M 0 w.2 ⌈r⌉₊ * (wAlphaOneNorm α (g i)).toReal :=
          Finset.sum_le_sum fun i _ =>
            abs_mollifiedEval_le (hw' i) (hg i) (tsupport_subset_ball_ceil (hf i))
      _ = Function.update M 0 w.2 ⌈r⌉₊ * ∑ i, (wAlphaOneNorm α (g i)).toReal := by
          rw [Finset.mul_sum]
  · -- the linearity
    simp only [vecMollifiedEval, Pi.add_apply, Pi.smul_apply, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ =>
      mollifiedEval_smul_add (hw' i) (hgf i) (hfc i) (hgh i) (hhc i) c
  · -- (5.48) on `W^{α,1}` tests, with the same `X`
    simp only [vecMollifiedEval]
    calc |∑ i, mollifiedEval (w.1 i) (f i)| ≤ ∑ i, |mollifiedEval (w.1 i) (f i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, w.2 * (wAlphaOneNorm α (g i)).toReal := Finset.sum_le_sum fun i _ => by
          have h := abs_mollifiedEval_le (hw' i) (hg i) (R := 0) (by simpa using hf i)
          rwa [Function.update_self] at h
      _ = w.2 * (∑ i, wAlphaOneNorm α (g i)).toReal := by
          rw [ENNReal.toReal_sum fun i _ => wAlphaOneNorm_ne_top (hg i), Finset.mul_sum]
      _ ≤ w.2 * 1 := mul_le_mul_of_nonneg_left
          (ENNReal.toReal_le_of_le_ofReal zero_le_one (by rwa [ENNReal.ofReal_one])) hX
      _ = w.2 := mul_one _

/-! ### The `L²` class of a test -/

/-- The field `x ↦ (u₁ x, …, u_d x)` of a family of real functions, with values in the Euclidean
space `ℝ^d` (the values of the `L²(ℝ^d; ℝ^d)` fields). -/
def euclideanField (u : Fin d → Vec d → ℝ) (x : Vec d) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i => u i x

/-- A field with components in `L²` is in `L²(ℝ^d; ℝ^d)`. -/
theorem memLp_euclideanField {u : Fin d → Vec d → ℝ} (hu : ∀ i, MemLp (u i) 2 volume) :
    MemLp (euclideanField u) 2 volume :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap.comp_memLp'
    (memLp_pi_iff.2 hu : MemLp (fun x i => u i x) 2 volume)

/-- The `L²(ℝ^d; ℝ^d)` class of `euclideanField u` has the components `uᵢ` almost everywhere. -/
theorem exists_lp_ae_eq {u : Fin d → Vec d → ℝ} (hu : MemLp (euclideanField u) 2 volume) :
    ∃ F : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d)),
      ∀ᵐ x ∂volume, ∀ i, (F x).ofLp i = u i x := by
  refine ⟨hu.toLp _, ?_⟩
  filter_upwards [hu.coeFn_toLp] with x hx i
  rw [hx]
  rfl

/-- **A compactly supported `f ∈ W^{α,1}(ℝ^d; ℝ^d)` is in `L²` for `α > d/2`.**

Filled gap (Proposition 5.21 (i): the variance `∫ P_ā f · Q P_ā f` needs `f ∈ L²`):
componentwise, the Filled gap of Proposition 5.14
(`memLp_two_and_tendsto_eLpNorm_mollifiedTest_sub`). -/
theorem memLp_vecTest {α : ℝ} (hα : (d : ℝ) / 2 < α) {f : Fin d → Vec d → ℝ}
    {g : Fin d → List (Fin d) → Vec d → ℝ} (hg : ∀ i, IsWAlphaOne α (f i) (g i))
    (hfc : ∀ i, HasCompactSupport (f i)) :
    MemLp (euclideanField f) 2 volume :=
  memLp_euclideanField fun i => (memLp_two_and_tendsto_eLpNorm_mollifiedTest_sub hα (hg i)
    (hfc i) (fun _ => Nat.one_div_pos_of_nat) tendsto_one_div_add_atTop_nhds_zero_nat).1

/-! ### Identification with `W(F)` and its law -/

/-- **`P_ā f` does not see a change of `f` on a null set**: in the weak divergence identity `f`
is integrated against smooth tests, and local integrability holds up to null sets. (The library's
`isHelmholtzProjection_congr_ae` changes `G`, not `f`.) -/
theorem isHelmholtzProjection_congr_ae_field {a : Mat d} {f f' G : Vec d → Vec d}
    (hff : f =ᵐ[volume] f') (h : IsHelmholtzProjection a f G) :
    IsHelmholtzProjection a f' G := by
  obtain ⟨u, hu, hG, hdi, hdh, hdφ⟩ := h
  refine ⟨u, hu, hG, fun i => locallyIntegrableOn_univ.2
    ((locallyIntegrableOn_univ.1 (hdi i)).congr ?_), hdh, fun φ hφ =>
      (integral_congr_ae (ae_restrict_of_ae ?_)).trans (hdφ φ hφ)⟩
  · filter_upwards [hff] with x hx
    simp [hx]
  · filter_upwards [hff] with x hx
    simp [hx]

/-- **(5.47) in `L²(P)`**: for a gradient GFF `W`, `E[W(H)²] = ∫ P_ā H · Q P_ā H ≤ |Q| ∫ |H|²`
for every `H ∈ L²(ℝ^d; ℝ^d)`. -/
theorem IsGradientGFF.memLp_and_integral_sq_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {a Q : Mat d} (hd : 0 < d) (hsym : a.IsSymm)
    (ha : ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (a.mulVec ξ)) (hQ : Q.PosSemidef)
    {W : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d)) → Ω → ℝ}
    (hW : IsGradientGFF d P a Q W)
    (H : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))) :
    MemLp (W H) 2 P ∧ ∫ ω, W H ω ^ 2 ∂P ≤ matrixSize Q * ∑ i, ∫ x, (H x).ofLp i ^ 2 := by
  obtain ⟨G, hG, hlaw⟩ := hW.2.2 H
  have hm := hW.1 H
  set v := ∫ x, dot (G x) (Q.mulVec (G x))
  have hv0 : 0 ≤ v := integral_nonneg fun x => dot_mulVec_nonneg hQ _
  have hmem : MemLp id 2 (P.map (W H)) := by
    rw [hlaw]
    exact memLp_id_gaussianReal' 2 (by norm_num)
  refine ⟨(memLp_map_measure_iff aestronglyMeasurable_id hm.aemeasurable).1 hmem, ?_⟩
  have h2 : ∫ ω, W H ω ^ 2 ∂P = v := by
    have e := integral_map (μ := P) hm.aemeasurable (f := fun x : ℝ => x ^ 2)
      (by fun_prop : Continuous fun x : ℝ => x ^ 2).aestronglyMeasurable
    rw [← e, hlaw]
    have hvar := variance_id_gaussianReal (μ := (0 : ℝ)) (v := v.toNNReal)
    rw [variance_of_integral_eq_zero aemeasurable_id (by simp [integral_id_gaussianReal])]
      at hvar
    simp only [id] at hvar
    rw [hvar, Real.coe_toNNReal _ hv0]
  -- (5.47) on `L²`, with the uniqueness of `P_ā H`
  have hfi : ∀ i, MemLp (fun x => (H x).ofLp i) 2 volume := memLp_lp_apply H
  obtain ⟨G', hG', hle⟩ :=
    exists_isHelmholtzProjection_of_memLp hd hsym ha (memLp_pi_iff.2 hfi)
  have hae : G =ᵐ[volume] G' := ae_eq_of_isHelmholtzProjection hd hsym ha hG hG'
  obtain ⟨_, _, hGL, _⟩ := id hG
  have hGi : ∀ i, MemLp (fun x => G x i) 2 volume := fun i => memLp_pi_iff.1 hGL i
  have hsq : Integrable fun x => ∑ i, G x i ^ 2 :=
    integrable_finsetSum _ fun i _ => (hGi i).integrable_sq
  have hQ0 : 0 ≤ matrixSize Q := Real.sqrt_nonneg _
  rw [h2]
  calc v ≤ ∫ x, matrixSize Q * ∑ i, G x i ^ 2 :=
        integral_mono (integrable_dot_mulVec_of_components Q hGi) (hsq.const_mul _) fun x => by
          rw [dot_mulVec_eq_sum_mul_mul]
          exact sum_mul_mul_le_matrixSize_mul Q (G x)
    _ = matrixSize Q * ∫ x, euclideanSq (G' x) := by
        rw [integral_const_mul]
        congr 1
        refine integral_congr_ae ?_
        filter_upwards [hae] with x hx
        simp [euclideanSq, dot, sq, hx]
    _ ≤ matrixSize Q * ∫ x, euclideanSq (fun i => (H x).ofLp i) :=
        mul_le_mul_of_nonneg_left hle hQ0
    _ = matrixSize Q * ∑ i, ∫ x, (H x).ofLp i ^ 2 := by
        rw [integral_euclideanSq_eq_sum hfi]

section Evaluation

variable {α : ℝ≥0} (hα : (d : ℝ) / 2 < α) {P : Measure (VecNoiseSample d × ℝ)}
  [IsProbabilityMeasure P] {a Q : Mat d} (hd : 0 < d) (hsym : a.IsSymm)
  (ha : ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (a.mulVec ξ)) (hQ : Q.PosSemidef)
  {W : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d)) → VecNoiseSample d × ℝ → ℝ}
  (hW : IsGradientGFF d P a Q W)
  (hWf : ∀ (φ : Fin d → NoiseTest d)
    (F : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))),
    (∀ᵐ x ∂volume, ∀ i, (F x).ofLp i = φ i x) → W F =ᵐ[P] fun w => vecPairing w.1 φ)
  (hM : ∀ᵐ w ∂P, ∃ M : ℕ → ℝ, ∀ (i : Fin d) (R : ℕ) (ψ : NoiseTest d),
    tsupport (ψ : Vec d → ℝ) ⊆ ball 0 (R + 1) → smoothSobolevOneNorm α ψ ≤ 1 →
      |w.1 i ψ| ≤ M R)
include hα hd hsym ha hQ hW hWf hM

/-- **The evaluation of `∇Ψ` against `f` is `W(F)` almost surely**, where `F` is the `L²` class
of `f`.

Filled gap (Proposition 5.21 (i), p. 211, with (5.49): the proof defines
`∇Ψ(f) := W(P_ā f)` but does not show that the evaluation of the constructed element of
`W^{−α,∞}_loc` on a non-smooth compactly supported `f ∈ W^{α,1}` is `W(P_ā f)`). Here
`E ∇Ψ f = W(F)` almost surely, with `W = gffLimit` and `F` the `L²` class of `f`:
`W(ζ_n ∗ f) = ∇Ψ(ζ_n ∗ f)` a.s., `E|W(F_n) − W(F)|² ≤ |Q| ‖F_n − F‖²_{L²} → 0` by (5.47),
`∇Ψ(ζ_n ∗ f) → E ∇Ψ f` on the event of the every-ball bounds, and Fatou. The printed law follows
from that of `W(F)` (`map_gffLimit`). -/
theorem vecMollifiedEval_ae_eq_gffLimit {f : Fin d → Vec d → ℝ}
    {g : Fin d → List (Fin d) → Vec d → ℝ} (hg : ∀ i, IsWAlphaOne α (f i) (g i))
    (hfc : ∀ i, HasCompactSupport (f i))
    (F : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d)))
    (hF : ∀ᵐ x ∂volume, ∀ i, (F x).ofLp i = f i x) :
    (fun w => vecMollifiedEval w.1 f) =ᵐ[P] W F := by
  have hL2 : ∀ i, MemLp (f i) 2 volume ∧ Tendsto (fun n : ℕ => eLpNorm (fun x =>
      mollifiedTest (1 / ((n : ℝ) + 1)) (f i) x - f i x) 2 volume) atTop (𝓝 0) := fun i =>
    memLp_two_and_tendsto_eLpNorm_mollifiedTest_sub hα (hg i) (hfc i)
      (fun _ => Nat.one_div_pos_of_nat) tendsto_one_div_add_atTop_nhds_zero_nat
  set φ : ℕ → Fin d → NoiseTest d := fun n i => mollifiedTest (1 / ((n : ℝ) + 1)) (f i)
  -- the `L²` classes `F_n` of the mollified tests, and `F_n − F`
  have hFn' : ∀ n, ∃ Fn : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d)),
      ∀ᵐ x ∂volume, ∀ i, (Fn x).ofLp i = φ n i x := fun n =>
    exists_lp_ae_eq (memLp_euclideanField fun i => memLp_noiseTest (φ n i))
  choose Fn hFn using hFn'
  have hdiff : ∀ n, ∀ᵐ x ∂volume, ∀ i,
      (((-1 : ℝ) • F + Fn n) x).ofLp i = φ n i x - f i x := fun n => by
    filter_upwards [Lp.coeFn_add ((-1 : ℝ) • F) (Fn n), Lp.coeFn_smul (-1 : ℝ) F, hF, hFn n]
      with x h1 h2 h3 h4 i
    rw [h1, Pi.add_apply, h2, Pi.smul_apply]
    have e : ((-1 : ℝ) • F x + Fn n x).ofLp i = -1 * (F x).ofLp i + (Fn n x).ofLp i := by
      simp
    rw [e, h3 i, h4 i]
    ring
  -- the `L²(P)` bounds (5.47) for `W(F_n) − W(F) = W(F_n − F)`
  have hZ : ∀ n, MemLp (W ((-1 : ℝ) • F + Fn n)) 2 P := fun n =>
    (IsGradientGFF.memLp_and_integral_sq_le hd hsym ha hQ hW ((-1 : ℝ) • F + Fn n)).1
  have hm : ∀ n i, MemLp (fun x => φ n i x - f i x) 2 volume := fun n i =>
    (memLp_noiseTest (φ n i)).sub (hL2 i).1
  have he : ∀ n i, ∫ x, (φ n i x - f i x) ^ 2 =
      (eLpNorm (fun x => φ n i x - f i x) 2 volume).toReal ^ 2 := fun n i => by
    rw [eLpNorm_two_eq_sqrt_integral_sq_of_memLp (hm n i),
      ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
      Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  have hb : ∀ n, ∫ w, W ((-1 : ℝ) • F + Fn n) w ^ 2 ∂P ≤
      matrixSize Q * ∑ i, (eLpNorm (fun x => φ n i x - f i x) 2 volume).toReal ^ 2 := by
    intro n
    refine (IsGradientGFF.memLp_and_integral_sq_le hd hsym ha hQ hW
      ((-1 : ℝ) • F + Fn n)).2.trans_eq ?_
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← he n i]
    refine integral_congr_ae ?_
    filter_upwards [hdiff n] with x hx
    rw [hx i]
  have ht : ∀ i, Tendsto (fun n => (eLpNorm (fun x => φ n i x - f i x) 2 volume).toReal ^ 2)
      atTop (𝓝 0) := fun i => by
    have h := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hL2 i).2).pow 2
    rw [ENNReal.toReal_zero, zero_pow two_ne_zero] at h
    exact h
  have hb0 : Tendsto (fun n => matrixSize Q *
      ∑ i, (eLpNorm (fun x => φ n i x - f i x) 2 volume).toReal ^ 2) atTop (𝓝 0) := by
    have h := (tendsto_finsetSum Finset.univ fun i _ => ht i).const_mul (matrixSize Q)
    rw [Finset.sum_const_zero, mul_zero] at h
    exact h
  -- `∇Ψ(ζ_n ∗ f) → E ∇Ψ f` on the event of the ball bounds
  have hlim : ∀ᵐ w ∂P, Tendsto (fun n => W ((-1 : ℝ) • F + Fn n) w) atTop
      (𝓝 (vecMollifiedEval w.1 f - W F w)) := by
    filter_upwards [ae_all_iff.2 fun n => hW.2.1 (-1) F (Fn n),
      ae_all_iff.2 fun n => hWf (φ n) (Fn n) (hFn n), hM] with w hlin hpair hball
    obtain ⟨M, hMi⟩ := hball
    have hsum : Tendsto (fun n => vecPairing w.1 (φ n)) atTop
        (𝓝 (vecMollifiedEval w.1 f)) := tendsto_vecMollifiedEval hMi hg hfc
    show Tendsto _ atTop (𝓝 (vecMollifiedEval w.1 f - W F w))
    refine (hsum.sub_const (W F w)).congr fun n => ?_
    have h1 : W ((-1 : ℝ) • F + Fn n) w = (-1 : ℝ) * W F w + W (Fn n) w := hlin n
    have h2 : W (Fn n) w = vecPairing w.1 (φ n) := hpair n
    show vecPairing w.1 (φ n) - W F w = W ((-1 : ℝ) • F + Fn n) w
    rw [h1, h2]
    ring
  -- Fatou
  have h0 := ae_eq_zero_of_tendsto_of_integral_sq_le hZ hb hb0 hlim
  filter_upwards [h0] with w hw
  simpa [sub_eq_zero] using hw

/-- **The evaluation is almost everywhere measurable**: it agrees almost surely with the
measurable `W(F)`. -/
theorem aemeasurable_vecMollifiedEval {f : Fin d → Vec d → ℝ}
    {g : Fin d → List (Fin d) → Vec d → ℝ} (hg : ∀ i, IsWAlphaOne α (f i) (g i))
    (hfc : ∀ i, HasCompactSupport (f i)) :
    AEMeasurable (fun w => vecMollifiedEval w.1 f) P := by
  obtain ⟨F, hF⟩ := exists_lp_ae_eq (memLp_vecTest hα hg hfc)
  exact (hW.1 F).aemeasurable.congr
    (vecMollifiedEval_ae_eq_gffLimit hα hd hsym ha hQ hW hWf hM hg hfc F hF).symm

/-- **The law of the evaluation** (Proposition 5.21, p. 211): for compactly supported
`f ∈ W^{α,1}(ℝ^d; ℝ^d)`, `vecMollifiedEval ∇Ψ f` is a centred Gaussian of variance
`∫ P_ā f · Q P_ā f`, the law of `W(F)` for the `L²` class `F` of `f`. -/
theorem map_vecMollifiedEval {f : Fin d → Vec d → ℝ}
    {g : Fin d → List (Fin d) → Vec d → ℝ} (hg : ∀ i, IsWAlphaOne α (f i) (g i))
    (hfc : ∀ i, HasCompactSupport (f i)) :
    ∃ G : Vec d → Vec d, IsHelmholtzProjection a (fun x i => f i x) G ∧
      P.map (fun w => vecMollifiedEval w.1 f) =
        gaussianReal 0 (∫ x, dot (G x) (Q.mulVec (G x))).toNNReal := by
  obtain ⟨F, hF⟩ := exists_lp_ae_eq (memLp_vecTest hα hg hfc)
  obtain ⟨G, hG, hlaw⟩ := hW.2.2 F
  refine ⟨G, isHelmholtzProjection_congr_ae_field ?_ hG, ?_⟩
  · filter_upwards [hF] with x hx
    funext i
    exact hx i
  · rw [← hlaw]
    exact Measure.map_congr
      (vecMollifiedEval_ae_eq_gffLimit hα hd hsym ha hQ hW hWf hM hg hfc F hF)

end Evaluation

/-- Bounds on global Sobolev test balls imply finiteness of the local norms of (B.4).
The comparison between the global and local test norms is componentwise. -/
theorem isVecLocNegSobolevInfty_of_ballBounds {α : ℝ≥0} {w : VecNoiseSample d}
    (hM : ∀ R : ℕ, ∃ M : ℝ, ∀ f : Fin d → NoiseTest d,
      (∀ i, tsupport (f i : Vec d → ℝ) ⊆ ball 0 ((R : ℝ) + 1)) →
      vecSmoothSobolevOneNorm α f ≤ 1 → |vecPairing w f| ≤ M) :
    IsVecLocNegSobolevInfty α w := by
  intro r hr
  obtain ⟨C, hC, htest⟩ := smoothSobolevOneNorm_le_sobolevNormOn (d := d) α hr
  obtain ⟨R, hR⟩ := exists_nat_ge r
  obtain ⟨M, hM⟩ := hM R
  let c := C.toReal + 1
  have hc : 0 < c := by dsimp [c]; positivity
  have hCc : C ≤ ENNReal.ofReal c := by
    rw [← ENNReal.ofReal_toReal hC]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := c * M)) (iSup_le fun v => ?_)
  obtain ⟨f, hfs, hfn⟩ := v
  have hglobal : vecSmoothSobolevOneNorm α f ≤ ENNReal.ofReal c := by
    calc
      _ ≤ ∑ i, C * sobolevNormOn α 1 (ball 0 r) (f i) :=
        Finset.sum_le_sum fun i _ => htest (f i) (hfs i)
      _ ≤ C := by
        rw [← Finset.mul_sum]
        exact (mul_le_mul' (le_refl C) hfn).trans_eq (mul_one C)
      _ ≤ _ := hCc
  have hn : vecSmoothSobolevOneNorm α (c⁻¹ • f) ≤ 1 := by
    rw [vecSmoothSobolevOneNorm_smul, Real.enorm_eq_ofReal_abs, abs_of_pos (inv_pos.2 hc)]
    refine (mul_le_mul' le_rfl hglobal).trans_eq ?_
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hc.le), inv_mul_cancel₀ hc.ne', ENNReal.ofReal_one]
  have hs (i : Fin d) :
      tsupport ((c⁻¹ • f) i : Vec d → ℝ) ⊆ ball 0 ((R : ℝ) + 1) :=
    (tsupport_smul_subset_right (fun _ => c⁻¹) (f i : Vec d → ℝ)).trans
      ((hfs i).trans fun x (hx : euclideanNorm (x - 0) < r) =>
        show euclideanNorm (x - 0) < (R : ℝ) + 1 by linarith)
  have h := hM (c⁻¹ • f) hs hn
  rw [vecPairing_smul, abs_mul, abs_of_pos (inv_pos.2 hc), inv_mul_le_iff₀ hc] at h
  exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (by simpa [mul_comm] using h))

/-- The sample of an (L²)-indexed gradient GFF agreeing on smooth tests has the smooth-test law. -/
theorem IsGradientGFF.isGradientGFFLaw_map_fst {P : Measure (VecNoiseSample d × ℝ)}
    [IsProbabilityMeasure P] {a Q : Mat d} (hd : 0 < d) (hsym : a.IsSymm)
    (ha : ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (a.mulVec ξ))
    {W : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d)) → VecNoiseSample d × ℝ → ℝ}
    (hW : IsGradientGFF d P a Q W)
    (hWf : ∀ (f : Fin d → NoiseTest d)
      (F : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))),
      (∀ᵐ x ∂volume, ∀ i, (F x).ofLp i = f i x) →
      W F =ᵐ[P] fun w => vecPairing w.1 f) :
    IsGradientGFFLaw a Q (P.map Prod.fst) := by
  refine ⟨inferInstance, fun f => ?_⟩
  obtain ⟨F, hF⟩ := exists_lp_ae_eq (memLp_euclideanField fun i => memLp_noiseTest (f i))
  obtain ⟨G, hG, hlaw⟩ := hW.2.2 F
  have hf : (fun x => (F x).ofLp) =ᵐ[volume] (fun x i => f i x) := hF.mono fun x hx =>
    funext (hx)
  have hg := isHelmholtzProjection_congr_ae_field hf hG
  have hp := isHelmholtzProjection_gradient_constantCoefficientPotential hd hsym ha
    (contDiff_testField f) (hasCompactSupport_testField f)
  rw [Measure.map_map (measurable_vecPairing f) measurable_fst]
  change Measure.map (fun w : VecNoiseSample d × ℝ => vecPairing w.1 f) P = _
  rw [← Measure.map_congr (hWf f F hF), hlaw]
  congr 2
  exact integral_congr_ae ((ae_eq_of_isHelmholtzProjection hd hsym ha hg hp).mono
    fun x hx => by dsimp only; rw [hx])

/-- At dimension zero there is no vector component to extend. -/
private theorem gradientGFFSobolevOne_dim_zero {P : Measure (VecNoiseSample 0 × ℝ)}
    [IsProbabilityMeasure P] (A Q : Mat 0) (α : ℝ≥0)
    (hunit : ∀ᵐ w ∂P, ∀ f : Fin 0 → NoiseTest 0,
      (∀ i, tsupport (f i : Vec 0 → ℝ) ⊆ ball 0 1) →
      vecSmoothSobolevOneNorm α f ≤ 1 → |vecPairing w.1 f| ≤ w.2) :
    (∀ᵐ w ∂P, IsVecLocNegSobolevInfty (α : ℝ) w.1) ∧
      ∃ E : VecNoiseSample 0 → (Fin 0 → Vec 0 → ℝ) → ℝ,
        (∀ᵐ w ∂P, GradientGFFEvaluation (α : ℝ) E w) ∧
        ∀ (f : Fin 0 → Vec 0 → ℝ) (g : Fin 0 → List (Fin 0) → Vec 0 → ℝ),
          (∀ i, IsWAlphaOne α (f i) (g i)) → (∀ i, HasCompactSupport (f i)) →
          ∃ G : Vec 0 → Vec 0, IsHelmholtzProjection A (fun x i => f i x) G ∧
            P.map (fun w => E w.1 f) =
              gaussianReal 0 (∫ x, dot (G x) (Q.mulVec (G x))).toNNReal := by
  refine ⟨Eventually.of_forall fun w => isVecLocNegSobolevInfty_of_ballBounds (α := α)
    (fun R => ⟨0, fun f _ _ => by simp [vecPairing]⟩), vecMollifiedEval, ?_, ?_⟩
  · filter_upwards [hunit] with w hw
    exact gradientGFFEvaluation_of_ballBounds (α := α) (M := fun _ => 0)
      (fun i => i.elim0) hw
  · intro f g hg hfc
    refine ⟨0, isHelmholtzProjection_dim_zero A _ _, ?_⟩
    simp [vecMollifiedEval, dot, gaussianReal_zero_var]

/-- Extend the smooth-test law at positive dimension. -/
private theorem gradientGFFSobolevOne_of_law {d : ℕ} (hd : 0 < d) (α : ℝ≥0)
    (hα : (d : ℝ) / 2 < α) {P : Measure (VecNoiseSample d × ℝ)} [IsProbabilityMeasure P]
    {A Q : Mat d} (hA : A.IsSymm) (hEll : ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (A.mulVec ξ))
    (hQ : Q.PosSemidef)
    {W : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d)) → VecNoiseSample d × ℝ → ℝ}
    (hW : IsGradientGFF d P A Q W)
    (hWf : ∀ (f : Fin d → NoiseTest d) (F : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))),
      (∀ᵐ x ∂volume, ∀ i, (F x).ofLp i = f i x) → W F =ᵐ[P] fun w => vecPairing w.1 f)
    (hunit : ∀ᵐ w ∂P, ∀ f : Fin d → NoiseTest d,
      (∀ i, tsupport (f i : Vec d → ℝ) ⊆ ball 0 1) →
      vecSmoothSobolevOneNorm α f ≤ 1 → |vecPairing w.1 f| ≤ w.2) :
    (∀ᵐ w ∂P, IsVecLocNegSobolevInfty (α : ℝ) w.1) ∧
      ∃ E : VecNoiseSample d → (Fin d → Vec d → ℝ) → ℝ,
        (∀ᵐ w ∂P, GradientGFFEvaluation (α : ℝ) E w) ∧
        ∀ (f : Fin d → Vec d → ℝ) (g : Fin d → List (Fin d) → Vec d → ℝ),
          (∀ i, IsWAlphaOne α (f i) (g i)) → (∀ i, HasCompactSupport (f i)) →
          ∃ G : Vec d → Vec d, IsHelmholtzProjection A (fun x i => f i x) G ∧
            P.map (fun w => E w.1 f) =
              gaussianReal 0 (∫ x, dot (G x) (Q.mulVec (G x))).toNNReal := by
  have hμ := hW.isGradientGFFLaw_map_fst hd hA hEll hWf
  have hball : ∀ᵐ w ∂P, ∀ R : ℕ, ∃ M : ℝ, ∀ f : Fin d → NoiseTest d,
      (∀ i, tsupport (f i : Vec d → ℝ) ⊆ ball 0 ((R : ℝ) + 1)) →
      vecSmoothSobolevOneNorm α f ≤ 1 → |vecPairing w.1 f| ≤ M :=
    ae_of_ae_map measurable_fst.aemeasurable (hμ.ae_forall_ball_bound hd hA hEll hQ α hα)
  have hcomp : ∀ᵐ w ∂P, ∃ M : ℕ → ℝ, ∀ (i : Fin d) (R : ℕ) (ψ : NoiseTest d),
      tsupport (ψ : Vec d → ℝ) ⊆ ball 0 (R + 1) → smoothSobolevOneNorm α ψ ≤ 1 →
        |w.1 i ψ| ≤ M R := by
    classical
    filter_upwards [hball] with w hw
    choose M hM using hw
    exact ⟨M, fun i R => abs_eval_component_le_of_vecBound (hM R) i⟩
  refine ⟨hball.mono fun _ hw => isVecLocNegSobolevInfty_of_ballBounds hw,
    vecMollifiedEval, ?_, ?_⟩
  · filter_upwards [hcomp, hunit] with w ⟨M, hw⟩ hu
    exact gradientGFFEvaluation_of_ballBounds hw hu
  · intro f g hg hfc
    exact map_vecMollifiedEval (α := α) hα hd hA hEll hQ hW hWf hcomp hg hfc

/-- **Proposition 5.21** (p. 211). The smooth-test majorant, local distribution and
evaluation on compactly supported Sobolev tests use one law. -/
theorem gradientGFFSobolevOneTests : GradientGFFSobolevOneTests := by
  intro d α hα
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · obtain ⟨C, hC, hsmooth⟩ := smoothUnitBallGradientGFFMajorant 0 α hα
    refine ⟨C, hC, fun A hA hEll Q hQ => ?_⟩
    obtain ⟨P, hP, ⟨W, hW, hWf⟩, hdiv, hOs, hunit⟩ := hsmooth A hA hEll Q hQ
    let := hP
    have hα0 : 0 ≤ α := by
      have h : (0 : ℝ) < α := by simpa using hα
      exact h.le
    exact ⟨P, hP, ⟨W, hW, hWf⟩, hdiv, hOs, hunit, gradientGFFSobolevOne_dim_zero A Q
      ⟨α, hα0⟩ hunit⟩
  · obtain ⟨C, hC, hsmooth⟩ := smoothUnitBallGradientGFFMajorant d α hα
    refine ⟨C, hC, fun A hA hEll Q hQ => ?_⟩
    obtain ⟨P, hP, ⟨W, hW, hWf⟩, hdiv, hOs, hunit⟩ := hsmooth A hA hEll Q hQ
    let := hP
    exact ⟨P, hP, ⟨W, hW, hWf⟩, hdiv, hOs, hunit, gradientGFFSobolevOne_of_law hd
      ⟨α, (by positivity : 0 ≤ (d : ℝ) / 2).trans hα.le⟩ hα hA hEll hQ hW hWf hunit⟩

end QSH.WhiteNoise
