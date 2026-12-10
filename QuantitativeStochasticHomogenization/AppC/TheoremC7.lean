import QuantitativeStochasticHomogenization.AppC.LipschitzMeyersFunction
import QuantitativeStochasticHomogenization.AppB.DivergenceRepresentation

/-!
# Theorem C.7: the global Meyers estimate for dual forcing

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Appendix C, Theorem C.7. The forcing `h ∈ W^{-1,p}(U)` is a distribution on `U`, that is a linear
functional on the smooth compactly supported tests of `U`
(`PDE.WeakTestFunction U →ₗ[ℝ] ℝ`), and its norm is the normalized norm of Definition B.4
(`negativeSobolevNorm`): the supremum of `|⨍_U h ψ|` over the tests with
`‖ψ‖_{W̲^{1,p/(p-1)}(U)} ≤ 1`. The equation `-∇·(a∇u) = h` in `U` is tested against the tests of
`U`: `∫_U a∇u · ∇φ = ⟨h, φ⟩`.

The proof represents `h = ∇·H` with `H ∈ L^p(U; ℝ^d)` (Remark B.6,
`exists_divergence_representation_of_functional`) and applies the represented-data estimate
`theorem_C_7_isW1p_of_isLipschitzDomain`.
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The normalized `W^{-1,p}(U)` norm of a distribution `h` on `U` (Definition B.4 for `α = 1`):
the supremum of `|⨍_U h ψ|` over the tests `ψ` of `U` with `‖ψ‖_{W̲^{1,p/(p-1)}(U)} ≤ 1`. -/
def negativeSobolevNorm (p : ℝ) (U : Set (Vec d)) (h : PDE.WeakTestFunction U →ₗ[ℝ] ℝ) :
    ℝ≥0∞ :=
  ⨆ ψ : {ψ : PDE.WeakTestFunction U //
      sobolevOneTestNorm (ENNReal.ofReal (p / (p - 1))) U ψ.toFun ≤ 1},
    ENNReal.ofReal |(volume.real U)⁻¹ * h ψ.1|

/-- The defining bound of the norm: `|⨍_U h ψ| ≤ N ‖ψ‖_{W̲^{1,p'}(U)}` when
`‖h‖_{W̲^{-1,p}(U)} ≤ N`. -/
theorem abs_mul_le_of_negativeSobolevNorm_le {p : ℝ} {U : Set (Vec d)}
    {h : PDE.WeakTestFunction U →ₗ[ℝ] ℝ} {N : ℝ} (hN0 : 0 ≤ N)
    (hN : negativeSobolevNorm p U h ≤ ENNReal.ofReal N) (φ : PDE.WeakTestFunction U) :
    |(volume.real U)⁻¹ * h φ| ≤
      N * sobolevOneTestNorm (ENNReal.ofReal (p / (p - 1))) U φ.toFun := by
  set q := ENNReal.ofReal (p / (p - 1))
  set T := sobolevOneTestNorm q U φ.toFun
  have hT : 0 ≤ T := sobolevOneTestNorm_nonneg q U φ.toFun
  have key : ∀ ε : ℝ, 0 < ε → |(volume.real U)⁻¹ * h φ| ≤ N * (T + ε) := by
    intro ε hε
    set c := (T + ε)⁻¹
    have hc : 0 < c := inv_pos.mpr (by linarith)
    have hnorm : sobolevOneTestNorm q U (c • φ).toFun ≤ 1 := by
      change sobolevOneTestNorm q U (fun x => c * φ.toFun x) ≤ 1
      rw [sobolevOneTestNorm_const_mul φ.contDiff q U hc.le]
      rw [inv_mul_le_iff₀ (by linarith)]
      linarith
    have hle : ENNReal.ofReal |(volume.real U)⁻¹ * h (c • φ)| ≤ negativeSobolevNorm p U h :=
      le_iSup (fun ψ : {ψ : PDE.WeakTestFunction U //
        sobolevOneTestNorm q U ψ.toFun ≤ 1} =>
          ENNReal.ofReal |(volume.real U)⁻¹ * h ψ.1|) ⟨c • φ, hnorm⟩
    have h2 := (ENNReal.ofReal_le_ofReal_iff hN0).mp (hle.trans hN)
    rw [map_smul, smul_eq_mul, mul_left_comm, abs_mul, abs_of_pos hc] at h2
    have h3 : |(volume.real U)⁻¹ * h φ| ≤ N / c := by
      rw [le_div_iff₀ hc]
      linarith
    calc |(volume.real U)⁻¹ * h φ| ≤ N / c := h3
      _ = N * (T + ε) := by rw [div_eq_mul_inv, inv_inv]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h := key (ε / (N + 1)) (div_pos hε (by linarith))
  have hNε : N * (ε / (N + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  linarith [mul_add N T (ε / (N + 1))]

/-- A bounded set lies in a ball `B_R` centered at the origin. -/
private theorem exists_ball_zero_of_isBounded {U : Set (Vec d)} (hUb : Bornology.IsBounded U) :
    ∃ R : ℝ, 0 < R ∧ U ⊆ ball 0 R := by
  obtain ⟨R, hR⟩ := hUb.subset_closedBall 0
  refine ⟨d * max R 0 + 1, by positivity, fun x hx => ?_⟩
  have hx' : ‖x‖ ≤ max R 0 := (by simpa using hR hx : ‖x‖ ≤ R).trans (le_max_left _ _)
  change euclideanNorm (x - 0) < _
  rw [sub_zero]
  have := euclideanNorm_le_mul_norm x
  have : (d : ℝ) * ‖x‖ ≤ d * max R 0 := mul_le_mul_of_nonneg_left hx' (Nat.cast_nonneg d)
  linarith

/-- **Theorem C.7** (global Meyers estimate): for `d ≥ 2`, a bounded Lipschitz domain `U` and
`Λ ≥ 1` there are `δ(U, d, Λ) > 0` and `C(U, d, Λ) < ∞` such that, for `p ∈ (2, ∞)`, every
coefficient field `a`, `w ∈ W^{1,p}(U)` with gradient `G`, every distribution `h` on `U` with
finite `W^{-1,p}(U)` norm and every `u ∈ w + H¹₀(U)` with gradient `g` solving
`-∇·(a∇u) = h` in `U`, in the sense `∫_U a∇u · ∇φ = ⟨h, φ⟩` for every test `φ` of `U`, one has
`u ∈ W^{1,(2+δ)∧p}(U)` and
`‖∇u‖_{L̲^{(2+δ)∧p}(U)} ≤ C (‖∇w‖_{L̲^{(2+δ)∧p}(U)} + ‖h‖_{W̲^{-1,(2+δ)∧p}(U)})`.

ROUTE DEVIATION (erratum E-1.62-delta0, approved 2026-12-10T03:54Z): (1.62) (AKM 3083-3086)
cites this theorem for a Meyers exponent `δ₀(d, Λ)` independent of `U`; the theorem (AKM 29007)
and this statement give `δ(U, d, Λ)`, which Theorems 1.17 and 2.18 use with `β` chosen after
`U`. -/
theorem theorem_C_7 (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) {U : Set (Vec d)}
    (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ p : ℝ, 2 < p → ∀ (a : CoefficientField d Λ)
      (u w : Vec d → ℝ) (g G : Vec d → Vec d) (h : PDE.WeakTestFunction U →ₗ[ℝ] ℝ),
      IsW1p U (ENNReal.ofReal p) w G →
      H01 U (fun x => u x - w x) (fun x => g x - G x) →
      negativeSobolevNorm p U h ≠ ⊤ →
      (∀ φ : PDE.WeakTestFunction U,
        ∫ x in U, dot ((a x).mulVec (g x)) (gradient φ.toFun x) = h φ) →
      IsW1p U (ENNReal.ofReal (min (2 + δ) p)) u g ∧
      PDE.eLpMeanNormOn U (ENNReal.ofReal (min (2 + δ) p)) (fun x => euclideanNorm (g x)) ≤
        ENNReal.ofReal C * (PDE.eLpMeanNormOn U (ENNReal.ofReal (min (2 + δ) p))
            (fun x => euclideanNorm (G x)) +
          negativeSobolevNorm (min (2 + δ) p) U h) := by
  have hd0 : 0 < d := by omega
  obtain ⟨R, hR, hUR⟩ := exists_ball_zero_of_isBounded hUb
  obtain ⟨δ, C, hδ, hC, hmain⟩ := theorem_C_7_isW1p_of_isLipschitzDomain hd hΛ hU hR hUR
  refine ⟨δ, C, hδ, hC, ?_⟩
  intro p hp a u w g G h hw hv hfin hdiv
  have hU0 : volume U ≠ 0 := (hU.1.measure_pos volume hU.2.1.nonempty).ne'
  have hUt : volume U ≠ ⊤ := ((isBounded_ball (0 : Vec d) R).subset hUR).measure_lt_top.ne
  have hs1 : 1 < p := by linarith
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUt
  have hp2 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
    exact ENNReal.ofReal_le_ofReal hp.le
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.2 hs1.le
  set N := (negativeSobolevNorm p U h).toReal with hNdef
  have hN0 : 0 ≤ N := ENNReal.toReal_nonneg
  have hN : negativeSobolevNorm p U h ≤ ENNReal.ofReal N := (ENNReal.ofReal_toReal hfin).ge
  obtain ⟨H, hHm, hrep, -⟩ := exists_divergence_representation_of_functional hd0 hs1 hU.1 hU0 0 hR
    hUR (((volume.real U)⁻¹) • h) hN0 (fun φ => by
      simpa only [LinearMap.smul_apply, smul_eq_mul] using
        abs_mul_le_of_negativeSobolevNorm_le hN0 hN φ)
  have hvr : (volume.real U)⁻¹ ≠ 0 := by
    rw [measureReal_def]
    exact inv_ne_zero (ENNReal.toReal_pos hU0 hUt).ne'
  have hrep' : ∀ φ : PDE.WeakTestFunction U,
      h φ = -∫ x in U, dot (H x) (gradient φ.toFun x) := by
    intro φ
    have h3 := hrep φ
    rw [LinearMap.smul_apply, smul_eq_mul, ← mul_neg] at h3
    exact mul_left_cancel₀ hvr h3
  have hH2 : ∀ i, MemLp (fun x => H x i) 2 (volume.restrict U) := fun i =>
    (hHm i).mono_exponent hp2
  have hG : ∀ i, MemLp (fun x => G x i) 2 (volume.restrict U) := fun i =>
    (hw.2.1.eval i).mono_exponent hp2
  have hg2 : ∀ i, MemLp (fun x => g x i) 2 (volume.restrict U) := fun i => by
    have h' := (hv.2.1.eval i).add (hG i)
    have heq : ((fun x => (g x - G x) i) + fun x => G x i) = (fun x => g x i) := by
      funext x
      simp only [Pi.add_apply, Pi.sub_apply, sub_add_cancel]
    rw [heq] at h'
    exact h'
  have hgm : MemLp g 2 (volume.restrict U) := memLp_pi_iff.2 hg2
  have hA : ∀ i, MemLp (fun x => (a x).mulVec (g x) i) 2 (volume.restrict U) := fun i =>
    memLp_coefficient_mulVec_apply_of_coord (by linarith) a hg2 i
  have hHfin : negativeSobolevOneNorm p U (fun _ => 0) H ≠ ⊤ :=
    ne_top_of_le_ne_top (eLpMeanNormOn_ne_top hU0 (memLp_euclideanNorm_of_coord hHm))
      (negativeSobolevOneNorm_zero_le hU0 hs1 hHm)
  have hweak : HasWeakDivergence U (fun x => (a x).mulVec (g x) + H x)
      (fun x => -(fun _ : Vec d => (0 : ℝ)) x) := by
    refine ⟨fun i => ?_, locallyIntegrableOn_zero.neg, fun ψ hψ => ?_⟩
    · have hi : IntegrableOn (fun x => ((a x).mulVec (g x) + H x) i) U :=
        ((hA i).integrable one_le_two).add ((hHm i).integrable hp1)
      exact hi.locallyIntegrableOn
    · have iA := integrableOn_dot_gradient hUt one_le_two hA hψ
      have iH := integrableOn_dot_gradient hUt hp1 hHm hψ
      have hadd : ∀ x, dot ((a x).mulVec (g x) + H x) (gradient ψ x) =
          dot ((a x).mulVec (g x)) (gradient ψ x) + dot (H x) (gradient ψ x) := by
        intro x
        simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      simp_rw [hadd]
      rw [integral_add iA iH]
      have e1 := hdiv ⟨ψ, hψ.1, hψ.2.1, hψ.2.2⟩
      have e2 := hrep' ⟨ψ, hψ.1, hψ.2.1, hψ.2.2⟩
      simp only [neg_zero, zero_mul, integral_zero]
      linarith
  have hpair : ∀ φ : PDE.WeakTestFunction U,
      distributionPairing U (fun _ => 0) H φ.toFun = (volume.real U)⁻¹ * h φ := by
    intro φ
    have e : ∫ x in U, ((fun _ : Vec d => (0 : ℝ)) x * φ.toFun x -
        dot (H x) (gradient φ.toFun x)) = -∫ x in U, dot (H x) (gradient φ.toFun x) := by
      simp only [zero_mul, zero_sub]
      exact integral_neg _
    rw [distributionPairing, setAverage_eq, smul_eq_mul, e, hrep' φ]
  have hnormeq : ∀ s : ℝ,
      negativeSobolevOneNorm s U (fun _ => 0) H = negativeSobolevNorm s U h := by
    intro s
    unfold negativeSobolevOneNorm negativeSobolevNorm
    refine le_antisymm (iSup_le fun ψ => ?_) (iSup_le fun ψ => ?_)
    · obtain ⟨ψ, htest, hT⟩ := ψ
      refine le_iSup_of_le ⟨⟨ψ, htest.1, htest.2.1, htest.2.2⟩, hT⟩ (le_of_eq ?_)
      rw [← hpair ⟨ψ, htest.1, htest.2.1, htest.2.2⟩]
    · obtain ⟨φ, hT⟩ := ψ
      refine le_iSup_of_le ⟨φ.toFun, ⟨φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset⟩, hT⟩
        (le_of_eq ?_)
      rw [hpair φ]
  rw [← hnormeq]
  exact hmain p hp a u w g G (fun _ => 0) H hw hv MeasureTheory.MemLp.zero hH2 hHfin hweak

end QSH
