import QuantitativeStochasticHomogenization.AppD.RemarkD6Statements
import QuantitativeStochasticHomogenization.AppD.LiftingFractionalSeminorm
import QuantitativeStochasticHomogenization.AppD.RemarkD6Integer
import QuantitativeStochasticHomogenization.AppC.NegativeSobolevPairing
import QuantitativeStochasticHomogenization.Ch06.Sec02.CubeLattice

/-!
# Lemma 6.1, (6.11): the normalized `H^{-1}(B₁)` norm against the norm (B.4) of `W^{-α,2}(B₁)`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Lemma 6.1, Step 1 (AKM 15426-15433): (6.11) "according to Theorem 4.24". For `d = 2` the
`O_{2+δ}` branch uses Theorem 4.24 at `α = 3/4`, whose bound is in the norm (B.4) of
`W^{-3/4,2}(B₁)` (`negativeSobolevNormBall`), while the pairing with the test pieces of the
heat Hessian is in the normalized `H^{-1}(B₁)` norm (0.29) (`negativeIntegerSobolevNorm`).

Filled gap between (4.126) and (6.11), inside the one existing mark of that step
(`CorrectorFluxHessianBound.lean`): the print never pairs the bound in the norm (B.4) with the
test pieces. For `α ∈ (0, 1)` and a test `g` of `B₁`,
`|∫_{B₁} u g| ⩽ ‖u‖_{(B.4)} ‖g‖_{W^{α,2}(B₁)} ⩽ C ‖u‖_{(B.4)} ‖g‖_{H¹}`
(`H¹₀(B₁) ⊆ W^{α,2}(B₁)`; what is proved is the inequality on `C_c^∞(B₁)` tests, and that is all
that is used).

* `sobolevNormOn_le_fractionalSobolevNorm_zero`: for `α ∈ (0, 1)` the norm (B.3) on `U` is at
  most the norm (B.3) on `ℝ^d` (`fractionalSobolevNorm 0 α q`);
* `integerSobolevNormLp_one_le_of_integerSobolevTestNorm_le_one`: a test in the unit ball of the
  normalized `H¹(B₁)` norm (0.26) has `W^{1,2}(ℝ^d)` norm (B.1) at most `C(d)`;
* `sobolevNormOn_const_mul_le_of_integerSobolevTestNorm_le_one`: with the bound of the
  `W^{α,2}(ℝ^d)` norm by the `W^{1,2}(ℝ^d)` norm (`exists_fractionalSobolevNorm_le_integer`),
  `‖c g‖_{W^{α,2}(B₁)} ⩽ c C` for such a test and `c ⩾ 0`;
* `negativeIntegerSobolevNorm_one_le_negativeSobolevNormBall`:
  `‖u‖_{H̲^{-1}(B₁)} ⩽ C ‖u‖_{W^{-α,2}(B₁)}` for every `u`.
-/

open MeasureTheory Set
open scoped ENNReal ContDiff

noncomputable section

namespace QSH

variable {d : ℕ}

/-- For `α ∈ (0, 1)` the norm (B.3) of `W^{α,q}(U)` is at most the norm (B.3) of `W^{α,q}(ℝ^d)`:
`‖g‖_{L^q(U)} + [g]_{W^{α,q}(U)} ⩽ ‖g‖_{L^q(ℝ^d)} + [g]_{W^{α,q}(ℝ^d)}`. -/
theorem sobolevNormOn_le_fractionalSobolevNorm_zero {α q : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hq : 0 < q) (U : Set (Vec d)) (g : Vec d → ℝ) :
    sobolevNormOn α q U g ≤ fractionalSobolevNorm 0 α q g := by
  have hfl : ⌊α⌋₊ = 0 := Nat.floor_eq_zero.mpr hα1
  have hne : α ≠ ((⌊α⌋₊ : ℕ) : ℝ) := by rw [hfl, Nat.cast_zero]; exact hα0.ne'
  unfold sobolevNormOn fractionalSobolevNorm fractionalSobolevSeminorm
  rw [ite_eq_right_of_eq_false _ _ (eq_false hne)]
  generalize ⌊α⌋₊ = n at hfl
  subst hfl
  refine add_le_add (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun w _ =>
    eLpNorm_mono_measure _ Measure.restrict_le_self) (Finset.sum_le_sum fun w _ => ?_)
  rw [Nat.cast_zero, sub_zero]
  refine (fractionalSeminormOn_mono (subset_univ U) _).trans (le_of_eq ?_)
  rw [fractionalSeminormOn_of_ne_top ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hq.le,
    Measure.restrict_univ]
  rfl

/-- A test of `B₁` in the unit ball of the normalized `H¹(B₁)` norm (0.26) has
`W^{1,2}(ℝ^d)` norm (B.1) at most `|{β}| C(d)`, `C(d) = unitBallTestConstant d 1`. -/
theorem integerSobolevNormLp_one_le_of_integerSobolevTestNorm_le_one (hd : 0 < d)
    {ψ : Vec d → ℝ} (hψ : IsSpatialTest (originBall d 1) ψ)
    (hψn : integerSobolevTestNorm 1 (originBall d 1) ψ ≤ 1) :
    integerSobolevNormLp 1 2 ψ ≤
      ENNReal.ofReal (Fintype.card (Fin d → Fin 2) * unitBallTestConstant d 1) := by
  unfold integerSobolevNormLp
  calc (∑ β : Fin d → Fin (1 + 1), if (∑ j : Fin d, (β j).val) ≤ 1 then
        eLpNorm (multiIndexDerivative β ψ) (ENNReal.ofReal 2) volume else 0)
      ≤ ∑ _β : Fin d → Fin (1 + 1), ENNReal.ofReal (unitBallTestConstant d 1) := by
        refine Finset.sum_le_sum fun β _ => ?_
        split_ifs with h
        · rw [ENNReal.ofReal_ofNat]
          exact eLpNorm_multiIndexDerivative_le_global hd hψ hψn β h
        · exact zero_le
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-- **The test norms on `B₁`** (`H¹₀(B₁) ⊆ W^{α,2}(B₁)` on tests): for `α ∈ (0, 1)` there is
`C(d, α)` with `‖c ψ‖_{W^{α,2}(B₁)} ⩽ c C` (norm (B.3)) for every test `ψ` of `B₁` in the unit
ball of the normalized `H¹(B₁)` norm (0.26) and every `c ⩾ 0`. -/
theorem sobolevNormOn_const_mul_le_of_integerSobolevTestNorm_le_one (hd : 0 < d) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ ψ : Vec d → ℝ, IsSpatialTest (originBall d 1) ψ →
      integerSobolevTestNorm 1 (originBall d 1) ψ ≤ 1 → ∀ c : ℝ, 0 ≤ c →
        sobolevNormOn α 2 (originBall d 1) (fun x => c * ψ x) ≤ ENNReal.ofReal (c * C) := by
  obtain ⟨C₀, hC₀, hL⟩ := exists_fractionalSobolevNorm_le_integer (d := d) 0 hα0 hα1 one_lt_two
  set K : ℝ := Fintype.card (Fin d → Fin 2) * unitBallTestConstant d 1 with hK
  have hK0 : 0 < K := mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (unitBallTestConstant_pos d 1)
  refine ⟨(C₀ + 1) * K, by positivity, fun ψ hψ hψn c hc => ?_⟩
  calc sobolevNormOn α 2 (originBall d 1) (fun x => c * ψ x)
      ≤ fractionalSobolevNorm 0 α 2 (fun x => c * ψ x) :=
        sobolevNormOn_le_fractionalSobolevNorm_zero hα0 hα1 two_pos _ _
    _ = ENNReal.ofReal c * fractionalSobolevNorm 0 α 2 ψ := by
        rw [fractionalSobolevNorm_const_mul two_pos hψ.1 c, abs_of_nonneg hc]
    _ ≤ ENNReal.ofReal c * (ENNReal.ofReal C₀ * ENNReal.ofReal K) := by
        gcongr
        refine (hL ψ hψ.1).trans ?_
        gcongr
        exact integerSobolevNormLp_one_le_of_integerSobolevTestNorm_le_one hd hψ hψn
    _ = ENNReal.ofReal (c * (C₀ * K)) := by
        rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_mul hC₀]
    _ ≤ ENNReal.ofReal (c * ((C₀ + 1) * K)) := by
        gcongr
        linarith

/-- **The comparison of the negative norms on `B₁`**: for `α ∈ (0, 1)`,
`‖u‖_{H̲^{-1}(B₁)} ⩽ C ‖u‖_{W^{-α,2}(B₁)}` (normalized norm (0.29) against the norm (B.4)) for
every `u`, with `C(d, α)`. For a test `ψ` in the unit ball of (0.26), `ψ / C₁` is admissible in
(B.4) (`sobolevNormOn_const_mul_le_of_integerSobolevTestNorm_le_one`), and
`|⨍_{B₁} u ψ| = |B₁|⁻¹ C₁ |∫_{B₁} u ψ / C₁|`; both sides use the same integral `∫_{B₁} u ψ`. -/
theorem negativeIntegerSobolevNorm_one_le_negativeSobolevNormBall (hd : 0 < d) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : Vec d → ℝ,
      negativeIntegerSobolevNorm 1 (originBall d 1) u ≤
        ENNReal.ofReal C * negativeSobolevNormBall α 2 u := by
  obtain ⟨C₁, hC₁, h5⟩ := sobolevNormOn_const_mul_le_of_integerSobolevTestNorm_le_one hd hα0 hα1
  set V : ℝ := volume.real (originBall d 1) with hVdef
  have hV : 0 < V := ENNReal.toReal_pos volume_originBall_pos.ne' volume_originBall_lt_top.ne
  refine ⟨V⁻¹ * C₁, by positivity, fun u => iSup_le fun ψ => ?_⟩
  have hg : IsSpatialTest (originBall d 1) (fun x => C₁⁻¹ * ψ.1 x) ∧
      sobolevNormOn α (2 / (2 - 1)) (originBall d 1) (fun x => C₁⁻¹ * ψ.1 x) ≤ 1 := by
    refine ⟨isSpatialTest_const_mul ψ.2.1 _, ?_⟩
    rw [show (2 : ℝ) / (2 - 1) = 2 by norm_num]
    refine (h5 ψ.1 ψ.2.1 ψ.2.2 _ (inv_nonneg.mpr hC₁.le)).trans ?_
    rw [inv_mul_cancel₀ hC₁.ne', ENNReal.ofReal_one]
  have hle : ENNReal.ofReal |∫ x in originBall d 1, u x * (C₁⁻¹ * ψ.1 x)| ≤
      negativeSobolevNormBall α 2 u :=
    le_iSup (f := fun g : {g : Vec d → ℝ // IsSpatialTest (originBall d 1) g ∧
      sobolevNormOn α (2 / (2 - 1)) (originBall d 1) g ≤ 1} =>
        ENNReal.ofReal |∫ x in originBall d 1, u x * g.1 x|) ⟨_, hg⟩
  have key : |⨍ x in originBall d 1, u x * ψ.1 x ∂volume| =
      V⁻¹ * C₁ * |∫ x in originBall d 1, u x * (C₁⁻¹ * ψ.1 x)| := by
    have e : (fun x => u x * (C₁⁻¹ * ψ.1 x)) = fun x => C₁⁻¹ * (u x * ψ.1 x) :=
      funext fun x => by ring
    rw [setAverage_eq, smul_eq_mul, e, integral_const_mul, abs_mul, abs_mul,
      abs_of_pos (inv_pos.mpr hC₁), abs_of_pos (inv_pos.mpr hV), mul_assoc V⁻¹ C₁,
      ← mul_assoc C₁, mul_inv_cancel₀ hC₁.ne', one_mul]
  rw [key, ENNReal.ofReal_mul (by positivity)]
  gcongr
