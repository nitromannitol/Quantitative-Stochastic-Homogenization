import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma919Step2B
import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma919Step1

/-!
# Lemma 9.19 for `s ∈ [1, 2)`: erratum L919-tau

Armstrong–Kuusi–Mourrat, proof of Lemma 9.19, AKM.txt 23667-23729: "For t′ ∈ [t, t + s] and
z ∈ ℝ^d we define τ(t′) := 1 ∧ (t + s − 1 − t′) ∨ 0 and
K̃(t′, z) := τ(t′)K(t′, z, y) + (1 − τ(t′))K̄(z).
Notice that (9.83) is indeed satisfied, so that (9.84) is valid." (AKM.txt 23712-23717.)

ROUTE DEVIATION (erratum L919-tau, approved by lc-coord2, 11 Dec 2026, on lc-chk2's
`tasks/coord-check-L919-tau.md`; `teams/C/errata/L919-tau.md`; DEVIATIONS.md): for
`1 ≤ t ≤ s < 2` the printed `τ` has `τ(t) = 1 ∧ (s − 1) = s − 1 < 1`, so (9.83) fails and the
printed chain (9.84)-(9.85) bounds only `(s − 1)L`, `L` the left side of (9.82). The repair
(R1)-(R5):
* (R1) (9.84)'s outer equality for `K` (AKM.txt 23686-23694):
  `L = K(t + s, x, y) − ∫K(t, z, y)P(s, x, z) dz`;
* (R2) the same integration by parts for `K̄`, independent of `t′` with `∇ · a∇K̄ = 0`
  (AKM.txt 23717-23718): `∫K̄(z)P(s, x, z) dz = K̄(x) = K(t + s, x, y)`;
* (R3) hence `L = ∫(K̄(z) − K(t, z, y))P(s, x, z) dz` (`display_9_85_short`);
* (R4) at `t′ = t`: (9.70), (9.90), (9.94), the semigroup property and Lemma A.4 (lc-chk2's
  amendment; Step 2's first display is used only as the decomposition `K − K̄ = A + B − B̄`):
  `A` by (9.70) with the Nash–Aronson bound and the semigroup property, without the near/far split
  and without (8.63) (`integral_A_abs_le`, N7′), `B` and `B̄` by (9.70) and (9.94) with Lemma A.4
  (`integral_B_le`, `integral_Bbar_le`); all times lie in `[1, 4)` (`step2_det_short`,
  `step2_pointwise_short`);
* (R5) `(t + s)^{−1/2} ≤ t^{−1/2}`: (9.82) (`lemma_9_19_short`).
No time integral remains: `τ`, Step 1 and the flux correctors are not used for `s < 2`.
For `s ≥ 2` the printed route stands (`Lemma919.cutoff`, `display_9_85`, Steps 1-2).
-/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace QSH

namespace Lemma919

variable {d : ℕ}

/-! ## (R1)-(R3): the identity at the instant `t′ = t` -/

/-- ROUTE DEVIATION (erratum L919-tau): **(9.85) for `s ∈ [1, 2)`, the cut-off moved to the
instant `t′ = t`**. Book location AKM.txt 23712-23717, (9.83)-(9.85): the printed
`τ(t′) = 1 ∧ (t + s − 1 − t′) ∨ 0` has `τ(t) = s − 1 < 1` for `s ∈ [1, 2)`, so (9.83) fails and the
printed chain bounds only `(s − 1)L`. Replacement: (9.84) for `K` (`duhamel_kernel`, (R1)) and for
`K̄` ((R2): b20 for the time-independent coefficients of `K̄`, whose integrand vanishes at almost
every time, `ae_terminal_classIntegrand_eq_zero`, and `K̄(x) = K(t + s, x, y)`,
`terminalExpansion_self`), giving (R3)
`L = ∫(K̄(z) − K(t, z, y))P(s, x, z) dz`. Approved by lc-coord2, 11 Dec 2026
(`teams/C/errata/L919-tau.md`, on lc-chk2's `tasks/coord-check-L919-tau.md`).

Statement: almost surely, for continuous potentials, every `y` at which `m(·, y)` is differentiable
at positive times, `0 < t`, `0 < s` with `∂ₜm(·, y)` bounded on `[t, t + s]`, every `x`, if
`K(t, ·, y)P(s, x, ·)` and `K̄P(s, x, ·)` are integrable, the left side of (9.82) (without the
absolute value) equals `∫(K̄(z) − K(t, z, y))P(s, x, z) dz`. -/
theorem display_9_85_short (hb20 : duhamelTwoScale_statement) {d : ℕ} (hd : 2 ≤ d) {Λ : ℝ}
    (hΛ : 1 ≤ Λ) (hE1 : propositionE1_statement d Λ) (P : Measure (CoefficientField d Λ))
    (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
    (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d)
    (φ : (k : Fin d) → Corrector P (unitVector k)) (hG : IsGreenFunctionData P G DxG DyG)
    (hsymm : (homogenizedMatrix P).transpose = homogenizedMatrix P)
    (hA : HomogenizedMatrixBounds (homogenizedMatrix P) Λ) :
    ∀ᵐ a ∂P, (∀ k : Fin d, Continuous ((φ k).potential a)) → ∀ y : Vec d,
      (∀ t, 0 < t → DifferentiableAt ℝ (fun τ => greenFirstMoment (G a) τ y) t) →
      ∀ t s : ℝ, 0 < t → 0 < s → ∀ M : ℝ,
      (∀ r ∈ Icc t (t + s), euclideanNorm (deriv (fun τ => greenFirstMoment (G a) τ y) r) ≤ M) →
      ∀ x : Vec d,
        Integrable (fun z => twoScaleFirstMoment (homogenizedMatrix P) (G a)
          (fun k => (φ k).potential a) t z y * G a s x z) →
        Integrable (fun z => terminalExpansion (homogenizedMatrix P) (G a)
          (fun k => (φ k).potential a) (t + s) x y z * G a s x z) →
        ∫ t' in t..(t + s), ∫ z,
            (deriv (fun τ => twoScaleFirstMoment (homogenizedMatrix P) (G a)
                (fun k => (φ k).potential a) τ z y) t' * G a (t + s - t') x z +
              dot ((a z).mulVec (twoScaleFirstMomentGrad (homogenizedMatrix P) (G a)
                  (fun k => (φ k).potential a) (fun k => (φ k).grad a) t' z y))
                (DyG a (t + s - t') x z)) =
          ∫ z, (terminalExpansion (homogenizedMatrix P) (G a) (fun k => (φ k).potential a)
              (t + s) x y z -
            twoScaleFirstMoment (homogenizedMatrix P) (G a) (fun k => (φ k).potential a) t z y) *
              G a s x z := by
  filter_upwards [hb20 d hd Λ hΛ P G DxG DyG φ hG,
    duhamel_kernel hb20 hd hΛ P G DxG DyG φ hG hsymm hA,
    ae_terminal_classIntegrand_eq_zero hb20 hd hΛ hE1 P G DxG DyG φ hG]
    with a hD hK hz0 hcont y hm t s ht hs M hmb x hKi hKbi
  -- (R1): (9.84) for `K`
  rw [(hK hcont y hm t s ht hs M hmb x).2]
  -- (R2): (9.84) for `K̄`
  obtain ⟨ha₀, hb₀, hg₀⟩ := terminalCoeff_hyps (homogenizedMatrix P) (G a)
    (fun k => (φ k).potential a) (t + s) x y
  have hKb := isTwoScaleCoefficients_const (t₀ := t) (t₁ := t + s) ha₀ hb₀ hg₀
  have bKb := (hD hcont t s ht hs x _ _ _ _ hKb).2.2
  have hzero := hz0 hcont y x t s ht hs
  have h0 : (∫ t' in t..(t + s), ∫ z, classIntegrand a (G a) (DyG a) (fun k => (φ k).potential a)
      (fun k => (φ k).grad a)
      (fun _ => terminalCoeffA (homogenizedMatrix P) (G a) (fun k => (φ k).potential a)
        (t + s) x y) (fun _ _ => 0)
      (fun k _ => terminalCoeffB (homogenizedMatrix P) (G a) (t + s) x y k) (fun _ _ _ => 0)
      (t + s) x t' z) = 0 := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine integral_eq_zero_of_ae ?_
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hzero, ae_ne_real (t + s)] with t' h hne ht'
    exact h ⟨ht'.1, lt_of_le_of_ne ht'.2 hne⟩
  have e := sub_eq_zero.1 (bKb.symm.trans h0)
  have e2 : ∫ z, terminalExpansion (homogenizedMatrix P) (G a) (fun k => (φ k).potential a)
      (t + s) x y z * G a s x z = twoScaleFirstMoment (homogenizedMatrix P) (G a)
        (fun k => (φ k).potential a) (t + s) x y := by
    rw [← terminalExpansion_self, terminalExpansion_eq_twoScaleClass _ _ _ _ _ _ (t + s)]
    refine Eq.trans ?_ e.symm
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only
    rw [terminalExpansion_eq_twoScaleClass _ _ _ _ _ _ t]
  -- (R3)
  rw [show (fun z => (terminalExpansion (homogenizedMatrix P) (G a) (fun k => (φ k).potential a)
        (t + s) x y z -
      twoScaleFirstMoment (homogenizedMatrix P) (G a) (fun k => (φ k).potential a) t z y) *
        G a s x z) = fun z => terminalExpansion (homogenizedMatrix P) (G a)
          (fun k => (φ k).potential a) (t + s) x y z * G a s x z -
        twoScaleFirstMoment (homogenizedMatrix P) (G a) (fun k => (φ k).potential a) t z y *
          G a s x z from funext fun z => sub_mul _ _ _,
    integral_sub hKbi hKi, e2]

/-! ## (R4): the bound at `t′ = t`: (9.70), (9.90), (9.94), the semigroup property, Lemma A.4 -/

/-- ROUTE DEVIATION (erratum L919-tau): **the bound at one time `t′` with `t′ + r ≤ 4`,
deterministic part**, the variant of `step2_det` for the branch `s ∈ [1, 2)` (R4 of erratum
L919-tau as amended by lc-chk2: (9.70), (9.90), (9.94), the semigroup property and Lemma A.4 at
`t′ = t`). Book location AKM.txt 23712-23717 (the cut-off; see `display_9_85_short`). It differs
from `step2_det` only in the `A`-part: `integral_A_abs_le` (N7′: `|Q| ≤ CΦ` and `√τ|∇Q| ≤ CΦ` by
(9.70), the Nash–Aronson bound at `β = (α + Λ⁻¹)/2` and the semigroup property, no near/far split,
no (8.63)), then `Φ(T/α) ≤ 2T^{−1/2}Φ(T/α)` for `T = t′ + r ≤ 4`. The `B`- and `B̄`-parts are
those of `step2_det` ((9.70) for `∂_{x_k}Q(t′, z, y)` and `∂_{x_k}Q(T, x, y)`, `integral_step2_le`).
Also: `K̄P(r, x, ·)` is integrable (the affine part of `K̄` against the Gaussian moments, the
corrector part as `B̄`). Approved by lc-coord2, 11 Dec 2026 (`teams/C/errata/L919-tau.md`; route
(b) of ra-L919S2 (O2), director's choice in card c95tauL). -/
theorem step2_det_short (h914 : lemma_9_14_statement) (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hE1 : propositionE1_statement d Λ) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) Λ⁻¹) :
    ∃ KAp c₀ : ℝ, 0 < KAp ∧ 0 < c₀ ∧ ∀ (P : Measure (CoefficientField d Λ))
      (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
      (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d),
      IsGreenFunctionData P G DxG DyG →
      ∀ (a : CoefficientField d Λ) (f : Fin d → Vec d → ℝ) (x y : Vec d) (t' r : ℝ),
        (∀ τ, 0 < τ → DifferentiableAt ℝ (fun τ' => greenFirstMoment (G a) τ' y) τ) →
        (∀ k, Continuous (f k)) → 1 ≤ t' → 0 < r → r ≤ 2 → t' + r ≤ 4 →
        (∀ k, Integrable (fun z => |f k z - correctorHeatAverage (f k) t' y| *
          (phiShort ((α + Λ⁻¹) / 2) t' (z - y) * greenGauss α r x z))) →
        (∀ k, Integrable (fun z => |f k z - correctorHeatAverage (f k) (t' + r) y| *
          greenGauss α r x z)) →
        Integrable (fun z => terminalExpansion (homogenizedMatrix P) (G a) f (t' + r) x y z *
            G a r x z) ∧
        Integrable (fun z => (twoScaleFirstMoment (homogenizedMatrix P) (G a) f t' z y -
            terminalExpansion (homogenizedMatrix P) (G a) f (t' + r) x y z) * G a r x z) ∧
          ∫ z, |(twoScaleFirstMoment (homogenizedMatrix P) (G a) f t' z y -
            terminalExpansion (homogenizedMatrix P) (G a) f (t' + r) x y z) * G a r x z| ≤
          KAp * ((Real.sqrt (t' + r))⁻¹ * phiShort α (t' + r) (x - y)) +
            c₀ * (Real.sqrt t')⁻¹ * (∑ k : Fin d, ∫ z, |f k z - correctorHeatAverage (f k) t' y| *
              (phiShort ((α + Λ⁻¹) / 2) t' (z - y) * greenGauss α r x z)) +
            c₀ * (Real.sqrt (t' + r))⁻¹ * phiShort ((α + Λ⁻¹) / 2) (t' + r) (x - y) *
              ∑ k : Fin d, ∫ z, |f k z - correctorHeatAverage (f k) (t' + r) y| *
                greenGauss α r x z := by
  set β := (α + Λ⁻¹) / 2 with hβdef
  have hα0 : 0 < α := hα.1
  have hαβ : α < β := by rw [hβdef]; linarith [hα.2]
  have hβΛ : β < Λ⁻¹ := by rw [hβdef]; linarith [hα.2]
  have hβ0 : 0 < β := hα0.trans hαβ
  obtain ⟨C9, hC90, hC9⟩ := display_9_90_Q h914 hd hΛ ⟨hβ0, hβΛ⟩
  obtain ⟨C7, hC7⟩ := estimate_9_70_of_lemma_9_14 h914 d hd Λ hΛ β ⟨hβ0, hβΛ⟩
  obtain ⟨CNa, hCNa0, hCNa⟩ := abs_green_le_greenGauss hE1 hα
  obtain ⟨CNb, hCNb0, hCNb⟩ := abs_green_le_greenGauss hE1 ⟨hβ0, hβΛ⟩
  set C₀ := C9 + |C7| + 1 with hC₀
  have hC₀0 : 0 < C₀ := by rw [hC₀]; positivity
  have hC9C₀ : C9 ≤ C₀ := by rw [hC₀]; linarith [abs_nonneg C7]
  have hC7C₀ : C7 ≤ C₀ := by rw [hC₀]; linarith [le_abs_self C7]
  set CA' := CNa + 1 with hCA'
  have hCA'0 : 0 < CA' := by rw [hCA']; linarith
  set mA := max (constA' d α β C₀ CNb) 0 with hmA
  have hmA0 : 0 ≤ mA := le_max_right _ _
  set KAp := 2 * mA + 1 with hKAp
  have hKAp0 : 0 < KAp := by rw [hKAp]; linarith
  refine ⟨KAp, C₀ * CA', hKAp0, by positivity,
    fun P G DxG DyG hG a f x y t' r hm hc ht' hr hr2 hT4 h8 h9 => ?_⟩
  have := hG.law.1
  set A := homogenizedMatrix P with hAdef
  set T := t' + r with hTdef
  have ht'0 : 0 < t' := by linarith
  have hT0 : 0 < T := by rw [hTdef]; linarith
  have hst : 0 < Real.sqrt t' := Real.sqrt_pos.2 ht'0
  have hsT : 0 < Real.sqrt T := Real.sqrt_pos.2 hT0
  set iT := (Real.sqrt T)⁻¹ with hiT
  have hiT0 : 0 < iT := inv_pos.2 hsT
  set Φα := phiShort α T (x - y) with hΦα
  set Φβ := phiShort β T (x - y) with hΦβ
  have hΦα0 : 0 < Φα := phiShort_pos α hT0 _
  have hΦβ0 : 0 < Φβ := phiShort_pos β hT0 _
  set cB := C₀ * CA' * (Real.sqrt t')⁻¹ with hcB
  set cBb := C₀ * CA' * iT * Φβ with hcBb
  set KA := KAp * (iT * Φα) with hKA
  set Qf : ℝ → Vec d → ℝ := fun τ w => firstMomentHeatKernel A (G a) τ w y with hQf
  have hQcd : ∀ τ, 0 < τ → ContDiff ℝ (⊤ : ℕ∞) (Qf τ) := fun τ hτ => by
    have e : Qf τ = combFun (qCoeff (G a) y) (qFun A) y τ :=
      funext fun x' => firstMomentHeatKernel_eq_combFun A (G a) τ x' y
    rw [e]
    exact contDiff_combFun (contDiffOn_qFun A) hτ y
  have hcont : Continuous (Qf t') := (hQcd t' ht'0).continuous
  have h70 : ∀ τ ∈ Icc t' T, ∀ w, |Qf τ w| + Real.sqrt τ * euclideanNorm (gradient (Qf τ) w) ≤
      C₀ * phiShort β τ (w - y) := by
    intro τ hτ w
    have hτ0 : 0 < τ := by linarith [hτ.1]
    have h : τ * |deriv (fun τ' => Qf τ' w) τ| + τ * hessianNorm (Qf τ) w +
        Real.sqrt τ * euclideanNorm (gradient (Qf τ) w) + |Qf τ w| ≤
        C7 * τ ^ (-(d : ℝ) / 2) * Real.exp (-β * euclideanSq (w - y) / (4 * τ)) :=
      hC7 P G DxG DyG hG a τ hτ0 w y
    have e : C7 * τ ^ (-(d : ℝ) / 2) * Real.exp (-β * euclideanSq (w - y) / (4 * τ)) =
        C7 * phiShort β τ (w - y) := by unfold phiShort; ring
    have h2 : C7 * phiShort β τ (w - y) ≤ C₀ * phiShort β τ (w - y) :=
      mul_le_mul_of_nonneg_right hC7C₀ (phiShort_nonneg β hτ0 _)
    have hh0 : 0 ≤ hessianNorm (Qf τ) w := Real.sqrt_nonneg _
    have h3 := mul_nonneg hτ0.le hh0
    have h4 := mul_nonneg hτ0.le (abs_nonneg (deriv (fun τ' => Qf τ' w) τ))
    linarith
  have hPm : AEStronglyMeasurable (G a r x) :=
    (SemigroupRegularity.integrable_green_snd (hG.family.green a) hr x).aestronglyMeasurable
  have hPb : ∀ z, |G a r x z| ≤ CNb * greenGauss β r x z :=
    fun z => hCNb a (G a) (DxG a) (DyG a) (hG.family.green a) r hr x z
  have hGa : ∀ z, |G a r x z| ≤ CA' * greenGauss α r x z := fun z =>
    (hCNa a (G a) (DxG a) (DyG a) (hG.family.green a) r hr x z).trans
      (mul_le_mul_of_nonneg_right (by rw [hCA']; linarith) (greenGauss_pos α hr x z).le)
  obtain ⟨hAi, hA⟩ := integral_A_abs_le hα0 hαβ hC₀0.le hCNb0 Qf (G a r x) x y ht'0 hr hr2
    (by linarith) hcont h70 hPm hPb
  -- `T ≤ 4`: `Φ(T/α) ≤ 2T^{−1/2}Φ(T/α)`
  have hsT2 : Real.sqrt T ≤ 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by rw [hTdef]; exact hT4)
  have hiT2 : 2⁻¹ ≤ iT := inv_anti₀ hsT hsT2
  have hA' : ∫ z, |Qf t' z - Qf T x - dot (gradient (Qf T) x) (z - x)| * |G a r x z| ≤ KA := by
    refine hA.trans ?_
    calc constA' d α β C₀ CNb * Φα ≤ mA * Φα :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hΦα0.le
      _ ≤ KAp * (2⁻¹ * Φα) := by rw [hKAp]; nlinarith
      _ ≤ KA := by
          rw [hKA]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hiT2 hΦα0.le) hKAp0.le
  have hBc : ∀ k, Continuous (kernelCoeffB A (G a) y k t') := fun k => by
    rw [funext (kernelCoeffB_eq_combFun A (G a) y k ht'0)]
    exact (contDiff_combFun (fun l => contDiffOn_sliceD (contDiffOn_qFun A l) k) ht'0 y).continuous
  have hB : ∀ k z, |kernelCoeffB A (G a) y k t' z| * |G a r x z| ≤
      cB * (phiShort β t' (z - y) * greenGauss α r x z) := by
    intro k z
    have h1 : Real.sqrt t' * |kernelCoeffB A (G a) y k t' z| ≤ C9 * phiShort β t' (z - y) :=
      ((hC9 P G DxG DyG hG a t' ht'0 y z).2 k).1
    have hφ := phiShort_nonneg β ht'0 (z - y)
    have h2 : |kernelCoeffB A (G a) y k t' z| ≤
        (Real.sqrt t')⁻¹ * (C₀ * phiShort β t' (z - y)) := by
      rw [← div_eq_inv_mul, le_div_iff₀ hst, mul_comm]
      exact h1.trans (mul_le_mul_of_nonneg_right hC9C₀ hφ)
    calc |kernelCoeffB A (G a) y k t' z| * |G a r x z|
        ≤ ((Real.sqrt t')⁻¹ * (C₀ * phiShort β t' (z - y))) * (CA' * greenGauss α r x z) :=
          mul_le_mul h2 (hGa z) (abs_nonneg _) (by positivity)
      _ = cB * (phiShort β t' (z - y) * greenGauss α r x z) := by rw [hcB]; ring
  have hBb : ∀ k z, |terminalCoeffB A (G a) T x y k z| * |G a r x z| ≤
      cBb * greenGauss α r x z := by
    intro k z
    have h1 : Real.sqrt T * |kernelCoeffB A (G a) y k T x| ≤ C9 * phiShort β T (x - y) :=
      ((hC9 P G DxG DyG hG a T hT0 y x).2 k).1
    have h2 : |kernelCoeffB A (G a) y k T x| ≤ iT * (C₀ * Φβ) := by
      rw [hiT, ← div_eq_inv_mul, le_div_iff₀ hsT, mul_comm]
      exact h1.trans (mul_le_mul_of_nonneg_right hC9C₀ hΦβ0.le)
    show |kernelCoeffB A (G a) y k T x| * |G a r x z| ≤ cBb * greenGauss α r x z
    calc |kernelCoeffB A (G a) y k T x| * |G a r x z|
        ≤ (iT * (C₀ * Φβ)) * (CA' * greenGauss α r x z) :=
          mul_le_mul h2 (hGa z) (abs_nonneg _) (by positivity)
      _ = cBb * greenGauss α r x z := by rw [hcBb]; ring
  -- `K̄P(r, x, ·)` is integrable: the affine part by the Gaussian moments, the corrector part
  -- as `B̄`
  have hKbI : Integrable (fun z => terminalExpansion A (G a) f T x y z * G a r x z) := by
    set c1 := |Qf T x| + euclideanNorm (gradient (Qf T) x) with hc1
    have hn2 : 0 ≤ euclideanNorm (gradient (Qf T) x) := Real.sqrt_nonneg _
    have hc10 : 0 ≤ c1 := add_nonneg (abs_nonneg _) hn2
    obtain ⟨hgα, -⟩ := integral_greenGauss (d := d) hα0 hr x
    have haff : Integrable (fun z => (Qf T x + dot (gradient (Qf T) x) (z - x)) * G a r x z) := by
      refine (hgα.const_mul (c1 * CNb * 2 * (1 + 8 / (β - α)))).mono'
        ((continuous_const.add (continuous_dot_sub_s2 _ x)).aestronglyMeasurable.mul hPm)
        (Eventually.of_forall fun z => ?_)
      have hgb := greenGauss_pos β hr x z
      have hn : 0 ≤ euclideanNorm (z - x) := Real.sqrt_nonneg _
      have h1 : |Qf T x + dot (gradient (Qf T) x) (z - x)| ≤ c1 * (1 + euclideanNorm (z - x)) := by
        have hd := abs_dot_le (gradient (Qf T) x) (z - x)
        have hab := abs_add_le (Qf T x) (dot (gradient (Qf T) x) (z - x))
        rw [hc1]
        nlinarith [abs_nonneg (Qf T x)]
      have h2 := one_add_sq_mul_greenGauss_le hαβ hr hr2 x z
      have h3 := one_add_norm_le_two_mul (z - x)
      rw [Real.norm_eq_abs, abs_mul]
      calc |Qf T x + dot (gradient (Qf T) x) (z - x)| * |G a r x z|
          ≤ (c1 * (1 + euclideanNorm (z - x))) * (CNb * greenGauss β r x z) :=
            mul_le_mul h1 (hPb z) (abs_nonneg _) (mul_nonneg hc10 (by linarith))
        _ = c1 * CNb * ((1 + euclideanNorm (z - x)) * greenGauss β r x z) := by ring
        _ ≤ c1 * CNb * (2 * (1 + euclideanSq (z - x)) * greenGauss β r x z) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 hgb.le)
              (mul_nonneg hc10 hCNb0)
        _ = c1 * CNb * 2 * ((1 + euclideanSq (z - x)) * greenGauss β r x z) := by ring
        _ ≤ c1 * CNb * 2 * ((1 + 8 / (β - α)) * greenGauss α r x z) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = c1 * CNb * 2 * (1 + 8 / (β - α)) * greenGauss α r x z := by ring
    have hcorr : ∀ k, Integrable (fun z => (f k z - correctorHeatAverage (f k) T y) *
        terminalCoeffB A (G a) T x y k z * G a r x z) := fun k => by
      refine ((h9 k).const_mul cBb).mono'
        ((((hc k).sub continuous_const).mul continuous_const).aestronglyMeasurable.mul hPm)
        (Eventually.of_forall fun z => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      calc |f k z - correctorHeatAverage (f k) T y| * |terminalCoeffB A (G a) T x y k z| *
            |G a r x z|
          = |f k z - correctorHeatAverage (f k) T y| *
              (|terminalCoeffB A (G a) T x y k z| * |G a r x z|) := by ring
        _ ≤ |f k z - correctorHeatAverage (f k) T y| * (cBb * greenGauss α r x z) :=
            mul_le_mul_of_nonneg_left (hBb k z) (abs_nonneg _)
        _ = cBb * (|f k z - correctorHeatAverage (f k) T y| * greenGauss α r x z) := by ring
    have e : (fun z => terminalExpansion A (G a) f T x y z * G a r x z) = fun z =>
        (Qf T x + dot (gradient (Qf T) x) (z - x)) * G a r x z +
          ∑ k : Fin d, (f k z - correctorHeatAverage (f k) T y) *
            terminalCoeffB A (G a) T x y k z * G a r x z := by
      funext z
      simp only [terminalExpansion, terminalCoeffB, hQf, add_mul, Finset.sum_mul]
    rw [e]
    exact haff.add (integrable_finsetSum _ fun k _ => hcorr k)
  refine ⟨hKbI, ?_⟩
  exact integral_step2_le (A := A) (G := G a) (φ := f)
    (wB := fun z => phiShort β t' (z - y) * greenGauss α r x z) (wBb := greenGauss α r x)
    hc hcont hBc hPm hAi hA' h8 h9 hB hBb

/-- ROUTE DEVIATION (erratum L919-tau): **the bound at one time with `t′ + r ≤ 4`**, the variant of
`step2_pointwise` (N10) for the branch `s ∈ [1, 2)`: for `1 ≤ t′`, `0 < r ≤ 2`, `T = t′ + r ≤ 4`,
there is `X` with, almost surely (where `m(·, y)` is differentiable), `K̄P(r, x, ·)` and
`(K(t′, ·, y) − K̄)P(r, x, ·)` integrable, `∫|(K(t′, z, y) − K̄(z))P(r, x, z)| dz ≤ X`, and
`X ≤ O_σ(C dimLog(1 + T)T^{−1/2}Φ(T/α, x − y))`. Book location AKM.txt 23712-23717 (see
`display_9_85_short`); the route is R4 of erratum L919-tau as amended: (9.70), (9.90), (9.94), the
semigroup property and Lemma A.4 at one time (`step2_det_short`, with `integral_A_abs_le` in place
of the near/far `integral_A_le`; `integral_B_le`, `integral_Bbar_le` for the corrector factors,
Lemma A.4 in `z`). The `O`-bounds are added at `max σ 1` and lowered to `σ` (RULING c95h Q2).
Approved by lc-coord2, 11 Dec 2026 (`teams/C/errata/L919-tau.md`). -/
theorem step2_pointwise_short (h914 : lemma_9_14_statement)
    (h427 : ∀ Λ : ℝ, 1 < Λ → ∀ s : ℝ, 0 < s → s < 2 →
      ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P →
        ∀ S : HomogenizationData P, ∀ e : Vec 2, euclideanNorm e < 1 →
        ∀ (r R : ℝ), 2 ≤ r → 2 * r ≤ R →
          (∀ᵐ a ∂P, Integrable (fun z => heatKernel 0 r z * (S.corrector e).potential a z)
              volume ∧
            Integrable (fun z => heatKernel 0 R z * (S.corrector e).potential a z) volume) ∧
          AEOsBound P (fun a => |(∫ z, heatKernel 0 r z * (S.corrector e).potential a z) -
              ∫ z, heatKernel 0 R z * (S.corrector e).potential a z|)
            s (C * Real.sqrt (Real.log (R / r))))
    (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) (hE1 : propositionE1_statement d Λ) {σ : ℝ}
    (hσ : σ ∈ Ioo (0 : ℝ) 2) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) Λ⁻¹) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Measure (CoefficientField d Λ))
      (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
      (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d)
      (φ : (k : Fin d) → Corrector P (unitVector k)),
      IsGreenFunctionData P G DxG DyG →
      (∀ k : Fin d, Measurable
        (fun p : CoefficientField d Λ × Vec d => (φ k).potential p.1 p.2)) →
      (∀ k : Fin d, ∀ᵐ a ∂P, Continuous ((φ k).potential a)) →
      ∀ (x y : Vec d) (t' r : ℝ), 1 ≤ t' → 0 < r → r ≤ 2 → t' + r ≤ 4 →
        ∃ X : CoefficientField d Λ → ℝ,
          (∀ᵐ a ∂P, (∀ τ, 0 < τ → DifferentiableAt ℝ (fun τ' => greenFirstMoment (G a) τ' y) τ) →
            Integrable (fun z => terminalExpansion (homogenizedMatrix P) (G a)
                (fun k => (φ k).potential a) (t' + r) x y z * G a r x z) ∧
            Integrable (fun z => (twoScaleFirstMoment (homogenizedMatrix P) (G a)
                (fun k => (φ k).potential a) t' z y -
              terminalExpansion (homogenizedMatrix P) (G a) (fun k => (φ k).potential a)
                (t' + r) x y z) * G a r x z) ∧
            ∫ z, |(twoScaleFirstMoment (homogenizedMatrix P) (G a)
                (fun k => (φ k).potential a) t' z y -
              terminalExpansion (homogenizedMatrix P) (G a) (fun k => (φ k).potential a)
                (t' + r) x y z) * G a r x z| ≤ X a) ∧
          AEOsBound P X σ (C * dimLog d (1 + (t' + r)) * (t' + r) ^ (-(1 / 2 : ℝ)) *
            (t' + r) ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq (x - y) / (4 * (t' + r)))) := by
  -- the exponents
  set s := max σ 1 with hsdef
  have hs1 : 1 ≤ s := le_max_right _ _
  have hs0 : 0 < s := by linarith
  set β := (α + Λ⁻¹) / 2 with hβdef
  have hα0 : 0 < α := hα.1
  have hαβ : α < β := by rw [hβdef]; linarith [hα.2]
  -- the inputs
  obtain ⟨KAp, c₀, hKAp0, hc₀, hdet⟩ := step2_det_short h914 hd hΛ hE1 hα
  obtain ⟨CB, hCB0, hB8⟩ := integral_B_le h427 hd hΛ hσ hα0 hαβ
  obtain ⟨CBb, hCBb0, hB9⟩ := integral_Bbar_le h427 hd hΛ hσ hα0
  -- the constants
  set lg := Real.log 2 ^ s⁻¹ with hlg
  have hlg0 : 0 < lg := Real.rpow_pos_of_pos (Real.log_pos one_lt_two) _
  set l₀ := Real.sqrt (Real.log 2) with hl₀
  have hl₀0 : 0 < l₀ := Real.sqrt_pos.2 (Real.log_pos one_lt_two)
  set mx := max 2 (β - α)⁻¹ with hmx
  have hmx0 : 0 < mx := lt_max_of_lt_left two_pos
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  set κ := (2 * Real.exp 1 - 1) ^ σ⁻¹ with hκ
  have hκ0 : 0 < κ := Real.rpow_pos_of_pos (by linarith [Real.add_one_le_exp (1 : ℝ)]) _
  set Ctot := KAp / lg / l₀ + c₀ * Real.sqrt 3 * CB + c₀ * CBb * mx with hCtot
  have hCtot0 : 0 < Ctot := by rw [hCtot]; positivity
  refine ⟨κ * Ctot, mul_pos hκ0 hCtot0,
    fun P G DxG DyG φ hG hφm hφc x y t' r ht' hr hr2 hT4 => ?_⟩
  have := hG.law.1
  set A := homogenizedMatrix P with hAdef
  set T := t' + r with hTdef
  have ht'0 : 0 < t' := by linarith
  have hT1 : 1 ≤ T := by rw [hTdef]; linarith
  have hT0 : 0 < T := by linarith
  have hrt : r + t' = T := by rw [hTdef]; ring
  set L := dimLog d (1 + T) with hLdef
  have hL : 0 < L := dimLog_one_add_pos hT1
  have hlL : l₀ ≤ L := sqrt_log_two_le_dimLog hT1
  have hLt : dimLog d (1 + t') ≤ L :=
    Induction973.dimLog_mono (by linarith) (by rw [hTdef]; linarith)
  have hLt0 : 0 < dimLog d (1 + t') := dimLog_one_add_pos ht'
  have hst : 0 < Real.sqrt t' := Real.sqrt_pos.2 ht'0
  have hsT : 0 < Real.sqrt T := Real.sqrt_pos.2 hT0
  set iT := (Real.sqrt T)⁻¹ with hiT
  have hiT0 : 0 < iT := inv_pos.2 hsT
  have hsq : (Real.sqrt t')⁻¹ ≤ Real.sqrt 3 * iT := by
    have h1 : Real.sqrt T ≤ Real.sqrt 3 * Real.sqrt t' := by
      rw [← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt (by rw [hTdef]; linarith)
    rw [hiT, ← div_eq_mul_inv, le_div_iff₀ hsT, inv_mul_le_iff₀ hst]
    linarith
  set Φα := phiShort α T (x - y) with hΦα
  set Φβ := phiShort β T (x - y) with hΦβ
  have hΦα0 : 0 < Φα := phiShort_pos α hT0 _
  have hΦβ0 : 0 < Φβ := phiShort_pos β hT0 _
  set cB := c₀ * (Real.sqrt t')⁻¹ with hcB
  have hcB0 : 0 < cB := by rw [hcB]; positivity
  set cBb := c₀ * iT * Φβ with hcBb
  have hcBb0 : 0 < cBb := by rw [hcBb]; positivity
  set KA := KAp * (iT * Φα) with hKA
  have hKA0 : 0 < KA := by rw [hKA]; positivity
  obtain ⟨hB8ae, hB8os⟩ := hB8 P hG.law φ hφm hφc x y r t' hr ht'
  obtain ⟨hB9ae, hB9os⟩ := hB9 P hG.law φ hφm hφc x y r T hr hr2 hT1
  rw [hrt] at hB8os
  refine ⟨fun a => KA + cB * (∑ k : Fin d, ∫ z, |(φ k).potential a z -
      correctorHeatAverage ((φ k).potential a) t' y| *
        (phiShort β t' (z - y) * greenGauss α r x z)) +
    cBb * ∑ k : Fin d, ∫ z, |(φ k).potential a z -
      correctorHeatAverage ((φ k).potential a) T y| * greenGauss α r x z, ?_, ?_⟩
  · -- the pathwise bound
    filter_upwards [hB8ae, hB9ae, ae_all_iff.2 hφc] with a h8 h9 hc hm
    exact hdet P G DxG DyG hG a (fun k => (φ k).potential a) x y t' r hm hc ht' hr hr2 hT4 h8 h9
  · -- the stochastic bound
    have bA : AEOsBound P (fun _ => KA) s (KA / lg) :=
      (osBound_of_le_const measurable_const hs0 hKA0
        (Eventually.of_forall fun _ => le_rfl)).aeOsBound_of_ae_eq
        (Eventually.of_forall fun _ => rfl)
    have bB := hB8os.const_mul hcB0
    have bBb := hB9os.const_mul hcBb0
    have htot := ((bA.add bB hs1).add bBb hs1).mono_exponent hσ.1 (le_max_left σ 1)
    refine htot.mono_scale ?_
    have t1 : KA / lg ≤ KAp / lg / l₀ * L * iT * Φα := by
      have h1 : 1 ≤ L / l₀ := (one_le_div hl₀0).2 hlL
      have h0 : 0 ≤ KAp / lg * iT * Φα := by positivity
      calc KA / lg = KAp / lg * iT * Φα * 1 := by rw [hKA]; ring
        _ ≤ KAp / lg * iT * Φα * (L / l₀) := mul_le_mul_of_nonneg_left h1 h0
        _ = _ := by field_simp
    have t2 : cB * (CB * dimLog d (1 + t') * Φα) ≤ c₀ * Real.sqrt 3 * CB * L * iT * Φα := by
      calc cB * (CB * dimLog d (1 + t') * Φα)
          = c₀ * CB * Φα * ((Real.sqrt t')⁻¹ * dimLog d (1 + t')) := by rw [hcB]; ring
        _ ≤ c₀ * CB * Φα * ((Real.sqrt 3 * iT) * L) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hsq hLt hLt0.le (by positivity)) (by positivity)
        _ = _ := by ring
    have t3 : cBb * (CBb * L * (1 + euclideanNorm (x - y) / Real.sqrt T)) ≤
        c₀ * CBb * mx * L * iT * Φα := by
      have h := one_add_mul_phiShort_le (d := d) hαβ hT0 (x - y)
      calc cBb * (CBb * L * (1 + euclideanNorm (x - y) / Real.sqrt T))
          = c₀ * CBb * L * iT *
              ((1 + euclideanNorm (x - y) / Real.sqrt T) * Φβ) := by rw [hcBb]; ring
        _ ≤ c₀ * CBb * L * iT * (mx * Φα) :=
            mul_le_mul_of_nonneg_left h (by positivity)
        _ = _ := by ring
    have hθ : KA / lg + cB * (CB * dimLog d (1 + t') * Φα) +
        cBb * (CBb * L * (1 + euclideanNorm (x - y) / Real.sqrt T)) ≤ Ctot * L * iT * Φα := by
      have t5 : Ctot * L * iT * Φα = KAp / lg / l₀ * L * iT * Φα +
          c₀ * Real.sqrt 3 * CB * L * iT * Φα + c₀ * CBb * mx * L * iT * Φα := by
        rw [hCtot]; ring
      linarith
    have eT : T ^ (-(1 / 2 : ℝ)) = iT := by
      rw [hiT, Real.rpow_neg hT0.le, ← Real.sqrt_eq_rpow]
    calc κ * (KA / lg + cB * (CB * dimLog d (1 + t') * Φα) +
          cBb * (CBb * L * (1 + euclideanNorm (x - y) / Real.sqrt T)))
        ≤ κ * (Ctot * L * iT * Φα) := mul_le_mul_of_nonneg_left hθ hκ0.le
      _ = κ * Ctot * L * T ^ (-(1 / 2 : ℝ)) * T ^ (-(d : ℝ) / 2) *
            Real.exp (-α * euclideanSq (x - y) / (4 * T)) := by
          rw [eT, hΦα]; unfold phiShort; ring

/-- **The random variable of `lemma_9_19_statement` is measurable** for correctors with jointly
measurable potentials: almost surely the space integral agrees, at every `t′ ∈ (0, t + s)`, with
the measurable version of `exists_measurable_integrand_9_19` (`m(·, y)` differentiable by (9.63),
the heat averages of the correctors a.s. differentiable), whose time integral is measurable. -/
theorem aemeasurable_integral_9_19 {Λ : ℝ} (hΛ : 1 ≤ Λ) (hE1 : propositionE1_statement d Λ)
    {P : Measure (CoefficientField d Λ)} (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
    (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d)
    (ψ : (k : Fin d) → Corrector P (unitVector k)) (hG : IsGreenFunctionData P G DxG DyG)
    (hψm : ∀ k : Fin d, Measurable
      (fun p : CoefficientField d Λ × Vec d => (ψ k).potential p.1 p.2))
    (x y : Vec d) {t s : ℝ} (ht0 : 0 < t) (hs0 : 0 ≤ s) :
    AEMeasurable (fun a => |∫ t' in t..(t + s), ∫ z,
      (deriv (fun τ => twoScaleFirstMoment (homogenizedMatrix P) (G a)
          (fun k => (ψ k).potential a) τ z y) t' * G a (t + s - t') x z +
        dot ((a z).mulVec (twoScaleFirstMomentGrad (homogenizedMatrix P) (G a)
            (fun k => (ψ k).potential a) (fun k => (ψ k).grad a) t' z y))
          (DyG a (t + s - t') x z))|) P := by
  obtain ⟨Cm, hCm⟩ := Lemma914.estimate_9_63_of hE1 hΛ
  have hm : ∀ a, ∀ τ, 0 < τ → DifferentiableAt ℝ (fun τ' => greenFirstMoment (G a) τ' y) τ :=
    fun a τ hτ => (hCm G DxG DyG hG.family a τ hτ y).1
  obtain ⟨It, hItm, hIt⟩ := exists_measurable_integrand_9_19 (homogenizedMatrix P) hG.family
    (u := fun k a z => (ψ k).potential a z) hψm (Du := fun k a z => (ψ k).grad a z)
    (fun k => (ψ k).measurable_grad) x y (t + s)
  have hF : Measurable (fun a => ∫ t' in t..(t + s), It (a, t')) := by
    have h1 : Measurable (fun a => ∫ t' in Ioc t (t + s), It (a, t')) :=
      (hItm.stronglyMeasurable.integral_prod_right'
        (ν := (volume : Measure ℝ).restrict (Ioc t (t + s)))).measurable
    have e : (fun a => ∫ t' in t..(t + s), It (a, t')) =
        fun a => ∫ t' in Ioc t (t + s), It (a, t') :=
      funext fun a => intervalIntegral.integral_of_le (by linarith)
    rw [e]
    exact h1
  refine (measurable_abs.comp hF).aemeasurable.congr ?_
  filter_upwards [ae_all_iff.2 fun k => (ψ k).ae_heatCalculusData hΛ] with a hH
  simp only [Function.comp_apply]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_ne_real (t + s)] with t' hne ht'
  rw [uIoc_of_le (by linarith)] at ht'
  exact (hIt a (hm a)
    (fun k τ hτ => ((hasDerivAt_correctorHeatAverage (hH k) y).1 τ hτ).differentiableAt) t'
    ⟨by linarith [ht'.1], lt_of_le_of_ne ht'.2 hne⟩).symm

/-! ## (R5): (9.82) for `1 ≤ t ≤ s < 2` -/

/-- ROUTE DEVIATION (erratum L919-tau): **Lemma 9.19, (9.82), for `1 ≤ t ≤ s < 2`**, in the objects
of `lemma_9_19_statement` (no continuity hypothesis on the potentials). Book location
AKM.txt 23712-23717 and 24101 (Step 3): the printed cut-off fails for `s < 2`, so (9.84)-(9.85) and
Steps 1-3 do not give (9.82) there. Replacement (R1)-(R5) of erratum L919-tau:
`L = ∫(K̄ − K(t, ·, y))P(s, x, ·)` (`display_9_85_short`), bounded by
`∫|(K(t, ·, y) − K̄)P(s, x, ·)| ≤ O_σ(C dimLog(1 + t + s)(t + s)^{−1/2}Φ((t + s)/α, x − y))`
(`step2_pointwise_short` at `t′ = t`, `r = s`: (9.70), (9.90), (9.94), the semigroup property and
Lemma A.4), and `(t + s)^{−1/2} ≤ t^{−1/2}`. The correctors are replaced by correctors with
continuous, jointly measurable potentials (`exists_continuous_transfer`, FILL c95g); `m(·, y)` is
differentiable with `|∂ₜm| ≤ C` on `[1, ∞)` by (9.63) (`Lemma914.estimate_9_63_of`); the random
variable is measurable by `exists_measurable_integrand_9_19`. Approved by lc-coord2, 11 Dec 2026
(`teams/C/errata/L919-tau.md`, on lc-chk2's `tasks/coord-check-L919-tau.md`). -/
theorem lemma_9_19_short (h914 : lemma_9_14_statement) (hb20 : duhamelTwoScale_statement)
    (h427 : ∀ Λ : ℝ, 1 < Λ → ∀ s : ℝ, 0 < s → s < 2 →
      ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P →
        ∀ S : HomogenizationData P, ∀ e : Vec 2, euclideanNorm e < 1 →
        ∀ (r R : ℝ), 2 ≤ r → 2 * r ≤ R →
          (∀ᵐ a ∂P, Integrable (fun z => heatKernel 0 r z * (S.corrector e).potential a z)
              volume ∧
            Integrable (fun z => heatKernel 0 R z * (S.corrector e).potential a z) volume) ∧
          AEOsBound P (fun a => |(∫ z, heatKernel 0 r z * (S.corrector e).potential a z) -
              ∫ z, heatKernel 0 R z * (S.corrector e).potential a z|)
            s (C * Real.sqrt (Real.log (R / r))))
    (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) (hE1 : propositionE1_statement d Λ) {σ : ℝ}
    (hσ : σ ∈ Ioo (0 : ℝ) 2) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) Λ⁻¹) :
    ∃ C : ℝ, ∀ (P : Measure (CoefficientField d Λ))
      (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
      (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d)
      (φ : (k : Fin d) → Corrector P (unitVector k)),
      IsGreenFunctionData P G DxG DyG →
      ∀ x y : Vec d, ∀ t : ℝ, 1 ≤ t → ∀ s : ℝ, t ≤ s → s < 2 →
        AEOsBound P (fun a => |∫ t' in t..(t + s), ∫ z,
            (deriv (fun τ => twoScaleFirstMoment (homogenizedMatrix P) (G a)
                (fun k => (φ k).potential a) τ z y) t' * G a (t + s - t') x z +
              dot ((a z).mulVec (twoScaleFirstMomentGrad (homogenizedMatrix P) (G a)
                  (fun k => (φ k).potential a) (fun k => (φ k).grad a) t' z y))
                (DyG a (t + s - t') x z))|) σ
          (C * dimLog d (1 + t + s) * t ^ (-(1 / 2 : ℝ)) * (t + s) ^ (-(d : ℝ) / 2) *
            Real.exp (-α * euclideanSq (x - y) / (4 * (t + s)))) := by
  obtain ⟨C, hC0, hC⟩ := step2_pointwise_short h914 h427 hd hΛ hE1 hσ hα
  obtain ⟨Cm, hCm⟩ := Lemma914.estimate_9_63_of hE1 hΛ
  refine ⟨C, fun P G DxG DyG φ hG x y t ht s hts hs2 => ?_⟩
  have hP := hG.law
  have := hP.1
  have ht0 : 0 < t := by linarith
  have hs0 : 0 < s := by linarith
  obtain ⟨hsymm, hA⟩ := Estimate970.homogenizedMatrix_symm_bounds hP hΛ
  obtain ⟨ψ, hψm, hψc, htr⟩ := exists_continuous_transfer hd hΛ hP G DyG φ
  obtain ⟨X, hXae, hXos⟩ := hC P G DxG DyG ψ hG hψm hψc x y t s ht hs0 (by linarith)
    (by linarith)
  -- `m(·, y)` by (9.63)
  have hm : ∀ a, ∀ τ, 0 < τ → DifferentiableAt ℝ (fun τ' => greenFirstMoment (G a) τ' y) τ :=
    fun a τ hτ => (hCm G DxG DyG hG.family a τ hτ y).1
  have hmb : ∀ a, ∀ r ∈ Icc t (t + s),
      euclideanNorm (deriv (fun τ => greenFirstMoment (G a) τ y) r) ≤ |Cm| := by
    intro a r hr
    have hr1 : 1 ≤ r := by linarith [hr.1]
    have h := (hCm G DxG DyG hG.family a r (by linarith) y).2
    have hn0 : 0 ≤ euclideanNorm (greenFirstMoment (G a) r y) := Real.sqrt_nonneg _
    have hsq : r ^ (1 / 2 : ℝ) ≤ r := by
      calc r ^ (1 / 2 : ℝ) ≤ r ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num)
        _ = r := Real.rpow_one r
    have hp : 0 ≤ r ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
    have h1 : r * euclideanNorm (deriv (fun τ => greenFirstMoment (G a) τ y) r) ≤ r * |Cm| := by
      calc r * euclideanNorm (deriv (fun τ => greenFirstMoment (G a) τ y) r)
          ≤ Cm * r ^ (1 / 2 : ℝ) := by linarith
        _ ≤ |Cm| * r ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right (le_abs_self _) hp
        _ ≤ |Cm| * r := mul_le_mul_of_nonneg_left hsq (abs_nonneg _)
        _ = r * |Cm| := mul_comm _ _
    exact le_of_mul_le_mul_left h1 (by linarith)
  -- the pathwise bound for `ψ`: (R3) and (R4)
  have hpath : ∀ᵐ a ∂P, |∫ t' in t..(t + s), ∫ z,
      (deriv (fun τ => twoScaleFirstMoment (homogenizedMatrix P) (G a)
          (fun k => (ψ k).potential a) τ z y) t' * G a (t + s - t') x z +
        dot ((a z).mulVec (twoScaleFirstMomentGrad (homogenizedMatrix P) (G a)
            (fun k => (ψ k).potential a) (fun k => (ψ k).grad a) t' z y))
          (DyG a (t + s - t') x z))| ≤ X a := by
    filter_upwards [display_9_85_short hb20 hd hΛ hE1 P G DxG DyG ψ hG hsymm hA, hXae,
      ae_all_iff.2 hψc] with a h85 hX hc
    obtain ⟨hKbI, hDI, hDle⟩ := hX (hm a)
    have hKI : Integrable (fun z => twoScaleFirstMoment (homogenizedMatrix P) (G a)
        (fun k => (ψ k).potential a) t z y * G a s x z) := by
      refine (hKbI.add hDI).congr (Eventually.of_forall fun z => ?_)
      simp only [Pi.add_apply]
      ring
    rw [h85 hc y (hm a) t s ht0 hs0 |Cm| (hmb a) x hKI hKbI]
    refine (abs_integral_le_integral_abs).trans (le_trans (le_of_eq ?_) hDle)
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only
    rw [abs_mul, abs_mul, abs_sub_comm]
  -- the random variable is measurable (the measurable version of the integrand)
  have hmeasψ := aemeasurable_integral_9_19 hΛ hE1 G DxG DyG ψ hG hψm x y ht0 hs0.le
  -- the transfer back to `φ`, and (R5)
  have htr' := htr x y t s ht0 hs0.le
  refine (hXos.of_le_ae (hmeasψ.congr htr'.symm) ?_).mono_scale ?_
  · filter_upwards [hpath, htr'] with a h1 h2
    exact (le_of_eq h2).trans h1
  · have hL : 0 < dimLog d (1 + t + s) := by
      rw [add_assoc]; exact dimLog_one_add_pos (by linarith)
    have hr : (t + s) ^ (-(1 / 2 : ℝ)) ≤ t ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg (by linarith), Real.rpow_neg ht0.le, ← Real.sqrt_eq_rpow,
        ← Real.sqrt_eq_rpow]
      exact inv_anti₀ (Real.sqrt_pos.2 ht0) (Real.sqrt_le_sqrt (by linarith))
    have h0 : 0 ≤ (t + s) ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq (x - y) / (4 * (t + s))) :=
      mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.exp_pos _).le
    rw [← add_assoc]
    calc C * dimLog d (1 + t + s) * (t + s) ^ (-(1 / 2 : ℝ)) * (t + s) ^ (-(d : ℝ) / 2) *
          Real.exp (-α * euclideanSq (x - y) / (4 * (t + s)))
        = C * dimLog d (1 + t + s) * (t + s) ^ (-(1 / 2 : ℝ)) * ((t + s) ^ (-(d : ℝ) / 2) *
            Real.exp (-α * euclideanSq (x - y) / (4 * (t + s)))) := by ring
      _ ≤ C * dimLog d (1 + t + s) * t ^ (-(1 / 2 : ℝ)) * ((t + s) ^ (-(d : ℝ) / 2) *
            Real.exp (-α * euclideanSq (x - y) / (4 * (t + s)))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr (mul_pos hC0 hL).le) h0
      _ = _ := by ring

end Lemma919

end QSH
