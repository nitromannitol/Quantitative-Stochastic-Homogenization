import QuantitativeStochasticHomogenization.Ch03.Sec05.Lemma329to332Statements
import QuantitativeStochasticHomogenization.Ch03.Sec05.Lemma332Large
import QuantitativeStochasticHomogenization.AppB.InteriorH2
import QuantitativeStochasticHomogenization.AppB.LipschitzDirichlet
import QuantitativeStochasticHomogenization.AppB.W2pBasic
import QuantitativeStochasticHomogenization.AppB.TheoremB10
import QuantitativeStochasticHomogenization.AppB.SobolevSpaces
import QuantitativeStochasticHomogenization.AppC.VitaliCovering
import QuantitativeStochasticHomogenization.Ch01.Sec02.TestPoincare
import QuantitativeStochasticHomogenization.Ch01.Sec04.CubePoincare
import QuantitativeStochasticHomogenization.Ch01.Sec04.DivCurlIdentity
import QuantitativeStochasticHomogenization.Ch01.Sec04.FluxAverage
import QuantitativeStochasticHomogenization.Ch01.Sec05.TwoScaleSetup
import QuantitativeStochasticHomogenization.Ch01.Sec05.TwoScaleIdentity
import QuantitativeStochasticHomogenization.Ch02.Sec01.DefectTrials
import QuantitativeStochasticHomogenization.Ch02.Sec01.Theorem24
import QuantitativeStochasticHomogenization.Ch02.Sec03.HomogenizedInverse
import QuantitativeStochasticHomogenization.Ch03.Sec01.BallScaling
import QuantitativeStochasticHomogenization.Ch03.Sec02.Lemma34
import QuantitativeStochasticHomogenization.Ch03.Sec03.CorrectedAffine
import QuantitativeStochasticHomogenization.Ch03.Sec03.ExcessIteration
import QuantitativeStochasticHomogenization.Ch04.Sec04.CompactTestFluxBound

/-!
# Theorem 3.26: the assembly from Lemmas 3.31 and 3.32

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 3.5, pp. 106–107 (statement) and p. 114: "Theorem 3.26 is now a consequence of
Lemmas 3.31 and 3.32."

`theorem_3_26_statement` is the statement.
`theorem_3_26_of` proves it from `lemma_3_31_statement` and `lemma_3_32_statement`
(Lemma329to332Statements.lean, errata E3-31-large and E3-32-ball);
`theorem_3_26_of_lemma_3_29_3_31` proves it from the statements of Lemmas 3.29 and 3.31,
with Lemma 3.32 from `Lemma332.lemma_3_32_of` and the `H¹₀` membership from
`H01_of_vanishesOnFrontierWithin` (AppB/LipschitzDirichlet.lean).

Filled gap: p. 114 ("is now a consequence") with the following chain. With `T` the scale of Lemma 3.31
(E3-31-large), `E(r) = r⁻¹‖u − g(0)‖_{L̲²(B_r ∩ U)}`:
* (A) `r < T`: Lemma 3.32 at `R' = min(R, 2T)`, its hypothesis (3.137)-(3.138) given by Lemma 3.31
  at `εR₁ = ρ` (`α' = min(α(d−s), 1)`, `K = max(C₃.₃₁, 1)`, `w_ρ = ū`);
* (B) `T ≤ r ≤ R ≤ D` (`U ⊆ B_D`): the volume ratio `|U| / |B_T ∩ U|`;
* (C) `R > D`: `B_R ∩ U = U`, `u − g ∈ H¹₀(U)` (`H01_of_vanishesOnFrontierWithin`), the energy estimate (testing the equation
  with `u − g`), the Poincaré inequality in `H¹₀(U)` and the bound
  `‖g − g(0)‖_{L̲²(U)} ≤ C(U) sup_U |∇g|` (`Lemma332.exists_scalarRms_sub_zero_le`) give
  `‖u − g(0)‖_{L̲²(U)} ≤ C(U, Λ) sup_U |∇g|`. The chain bounds the oscillation of `g` by paths in
  the closure of `U`; here it is bounded in `L̲²(U)` by the Sobolev–Poincaré inequality on `U` and
  the chart of `U` at `0`, a choice inside the same filled gap (as in Lemma332Large.lean).
`X = X₃.₃₁`; `C(s, γ, U, d, Λ)` is chosen before `P`.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal

noncomputable section

namespace QSH

/-- **Theorem 3.26** (3.112)-(3.114), statement.

Departure from the printed proof (erratum E-3.26-bounded, Theorem 3.26: U bounded): the print does not say
that `U` is bounded; for unbounded `U` the estimate fails (`R ≥ 2εX` has no upper bound; a smooth
domain with a reentrant sector at large scale), so `U` is assumed
bounded, as in every use
(`boundaryLipschitzScale_exists`, Theorems 7.7 and 7.15). -/
def theorem_3_26_statement : Prop :=
  ∀ (d : ℕ) (Λ s : ℝ) (γ : ℝ≥0) (U : Set (Vec d)), 2 ≤ d → 1 < Λ → 0 < s → s < d → 0 < γ →
    γ ≤ 1 → IsCkAlphaDomain 1 γ U → Bornology.IsBounded U → (0 : Vec d) ∈ frontier U →
  ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
    ∃ X : CoefficientField d Λ → ℝ, OsBound P X s C ∧ (∀ a, 1 ≤ X a) ∧ ∀ᵐ a ∂P,
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ R : ℝ, 2 * ε * X a ≤ R →
      ∀ g : Vec d → ℝ, ContDiff ℝ 1 g →
      ∀ (u : Vec d → ℝ) (G : Vec d → Vec d),
        H1 (ball 0 R ∩ U) u G →
        HasWeakDivergence (ball 0 R ∩ U) (fun x => (a.field (ε⁻¹ • x)).mulVec (G x))
          (fun _ => 0) →
        VanishesOnFrontierWithin (ball 0 R) U (fun x => u x - g x)
          (fun x => G x - gradient g x) →
        ∀ r : ℝ, ε * X a ≤ r → r ≤ R / 2 →
          ENNReal.ofReal (1 / r * scalarRms volume (ball 0 r ∩ U) (fun x => u x - g 0)) ≤
            ENNReal.ofReal (C / R * scalarRms volume (ball 0 R ∩ U) (fun x => u x - g 0)) +
            ENNReal.ofReal (C * R ^ (γ : ℝ)) *
              holderSeminorm (γ : ℝ) (ball 0 R ∩ U) (gradient g) +
            ENNReal.ofReal C *
              ⨆ x ∈ ball (0 : Vec d) R ∩ U, ENNReal.ofReal (euclideanNorm (gradient g x))

variable {d : ℕ}

/-! ## Elementary facts -/

private theorem dot_comm_326 (x y : Vec d) : dot x y = dot y x := by
  unfold dot
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private theorem euclideanSq_sub_le_326 (x y : Vec d) :
    euclideanSq (x - y) ≤ 2 * euclideanSq x + 2 * euclideanSq y := by
  unfold euclideanSq dot
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Pi.sub_apply]
  nlinarith [sq_nonneg (x i + y i)]

/-- The supremum of `|∇g|` over a smaller set is smaller. -/
private theorem supGrad_mono {S T : Set (Vec d)} (hST : S ⊆ T) (g : Vec d → ℝ) :
    (⨆ x ∈ S, ENNReal.ofReal (euclideanNorm (gradient g x))) ≤
      ⨆ x ∈ T, ENNReal.ofReal (euclideanNorm (gradient g x)) :=
  iSup₂_le fun x hx => le_iSup₂_of_le (f := fun x _ => ENNReal.ofReal
    (euclideanNorm (gradient g x))) x (hST hx) le_rfl

/-- `B_r ∩ U` has positive measure when `0 ∈ ∂U`, `U` open, `r > 0`. -/
private theorem volume_ball_inter_pos {U : Set (Vec d)} (hUo : IsOpen U)
    (h0 : (0 : Vec d) ∈ frontier U) {r : ℝ} (hr : 0 < r) : 0 < volume (ball (0 : Vec d) r ∩ U) := by
  have hcl : (0 : Vec d) ∈ closure U := frontier_subset_closure h0
  have h0b : (0 : Vec d) ∈ ball (0 : Vec d) r := by
    show euclideanNorm ((0 : Vec d) - 0) < r
    simp only [sub_zero]
    unfold euclideanNorm euclideanSq dot
    simpa using hr
  obtain ⟨y, hy⟩ := mem_closure_iff.1 hcl _ (isOpen_ball_vitali 0 r) h0b
  exact ((isOpen_ball_vitali 0 r).inter hUo).measure_pos volume ⟨y, hy⟩

/-! ## Step (C): the solution of the Dirichlet problem in all of `U` -/

private theorem euclideanSq_single_326 [NeZero d] :
    euclideanSq (Pi.single (0 : Fin d) (1 : ℝ) : Vec d) = 1 := by
  unfold euclideanSq dot
  rw [Finset.sum_eq_single (0 : Fin d)]
  · simp
  · intro i _ hi; simp [hi]
  · simp

/-- The constant of step (C). -/
def constant326C (d : ℕ) [NeZero d] (Λ Rc L : ℝ) : ℝ :=
  Real.sqrt (4 * testPoincareConstant d * Rc ^ 2 * (Λ + 1) + 2 * L ^ 2) + 1

theorem constant326C_pos [NeZero d] (Λ Rc L : ℝ) : 0 < constant326C d Λ Rc L := by
  unfold constant326C; positivity

/-- **Step (C)**: `‖u − g(0)‖_{L̲²(U)} ≤ C(U, Λ) sup_U |∇g|` for the solution of
`−∇·b∇u = 0` in `U`, `u = g` on `∂U` (energy estimate, Poincaré in `H¹₀(U)`, and
`‖g − g(0)‖_{L̲²(U)} ≤ L sup_U |∇g|`, given by `Lemma332.exists_scalarRms_sub_zero_le`). -/
theorem scalarRms_sub_le_of_dirichlet [NeZero d] {Λ : ℝ} {γ : ℝ≥0} {U : Set (Vec d)}
    (hU : IsCkAlphaDomain 1 γ U) (hUb : Bornology.IsBounded U) {L : ℝ}
    (hosc : ∀ f : Vec d → ℝ, ContDiff ℝ 1 f → ∀ S : ℝ, 0 ≤ S →
      (∀ y ∈ U, euclideanNorm (gradient f y) ≤ S) → scalarRms volume U (fun x => f x - f 0) ≤ L * S)
    {Rc : ℝ} (hRc : 0 < Rc) (hcube : U ⊆ cube 0 Rc) (b : CoefficientField d Λ) {V : Set (Vec d)}
    (hV : IsOpen V) (hclV : closure U ⊆ V) {g : Vec d → ℝ} (hg : ContDiff ℝ 1 g) {u : Vec d → ℝ}
    {G : Vec d → Vec d} (hu : H1 U u G)
    (hdiv : HasWeakDivergence U (fun x => (b x).mulVec (G x)) (fun _ => 0))
    (hbc : VanishesOnFrontierWithin V U (fun x => u x - g x) (fun x => G x - gradient g x)) :
    ENNReal.ofReal (scalarRms volume U (fun x => u x - g 0)) ≤
      ENNReal.ofReal (constant326C d Λ Rc L) *
        ⨆ y ∈ U, ENNReal.ofReal (euclideanNorm (gradient g y)) := by
  set S := ⨆ y ∈ U, ENNReal.ofReal (euclideanNorm (gradient g y)) with hS
  by_cases hStop : S = ⊤
  · rw [hStop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (constant326C_pos Λ Rc L)).ne']
    exact le_top
  set s := S.toReal with hs
  have hs0 : 0 ≤ s := ENNReal.toReal_nonneg
  have hUm : MeasurableSet U := hU.1.measurableSet
  have hUfin : volume U < ⊤ := hUb.measure_lt_top
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hUfin.ne
  set m := volume.real U with hm
  have hm0 : 0 ≤ m := measureReal_nonneg
  -- pointwise bounds on `U`
  have hgrad : ∀ y ∈ U, euclideanNorm (gradient g y) ≤ s := fun y hy =>
    (ENNReal.ofReal_le_iff_le_toReal hStop).1 (le_iSup₂_of_le (f := fun y _ =>
      ENNReal.ofReal (euclideanNorm (gradient g y))) y hy le_rfl)
  have hgc : Continuous g := hg.continuous
  have hDgc : Continuous fun x => gradient g x := continuous_gradient_of_contDiff hg
  -- `L²(U)` membership
  have hgL : MemLp g 2 (volume.restrict U) := (Lemma332.h1_of_contDiff hU.1 hUb hg hgrad).1
  have hDgL : MemLp (fun x => gradient g x) 2 (volume.restrict U) := by
    refine MemLp.of_bound hDgc.aestronglyMeasurable s
      ((ae_restrict_iff' hUm).2 (Eventually.of_forall fun y hy => ?_))
    exact TwoScale.euclideanNorm_le_of_norm.trans (hgrad y hy)
  have hwL : MemLp (fun x => u x - g x) 2 (volume.restrict U) := hu.1.sub hgL
  have hDwL : MemLp (fun x => G x - gradient g x) 2 (volume.restrict U) := hu.2.1.sub hDgL
  have hwU : HasWeakGradient U (fun x => u x - g x) (fun x => G x - gradient g x) :=
    (HasWeakGradient.mono (subset_closure.trans hclV) hbc).congr_ae
      ((ae_restrict_iff' hUm).2 (Eventually.of_forall fun x hx => indicator_of_mem hx _))
      ((ae_restrict_iff' hUm).2 (Eventually.of_forall fun x hx => indicator_of_mem hx _))
  have hH : H01 U (fun x => u x - g x) (fun x => G x - gradient g x) :=
    LipschitzDirichlet.H01_of_isCkAlphaDomain_of_vanishesOnFrontierWithin hU hUb hV hclV
      (by rw [inter_eq_right.2 (subset_closure.trans hclV)]; exact ⟨hwL, hDwL, hwU⟩) hbc
  -- the energy estimate `∫ G·bG ≤ ∫ ∇g·b∇g ≤ Λ s² m`
  have hbG : MemLp (fun x => (b x).mulVec (G x)) 2 (volume.restrict U) :=
    memLp_mulVec_of_memLp b hu.2.1
  have hbDg : MemLp (fun x => (b x).mulVec (gradient g x)) 2 (volume.restrict U) :=
    memLp_mulVec_of_memLp b hDgL
  have htest : ∫ x in U, dot ((b x).mulVec (G x)) (G x - gradient g x) = 0 := by
    rw [hdiv.setIntegral_dot_eq_neg_of_H01 hbG MemLp.zero hH]
    simp
  have i1 : Integrable (fun x => dot ((b x).mulVec (G x)) (G x)) (volume.restrict U) :=
    integrable_dot_of_memLp_two hbG hu.2.1
  have i2 : Integrable (fun x => dot ((b x).mulVec (G x)) (gradient g x)) (volume.restrict U) :=
    integrable_dot_of_memLp_two hbG hDgL
  have i3 : Integrable (fun x => dot (gradient g x) ((b x).mulVec (gradient g x)))
      (volume.restrict U) := integrable_dot_of_memLp_two hDgL hbDg
  have iG : Integrable (fun x => euclideanSq (G x)) (volume.restrict U) :=
    integrable_dot_of_memLp_two hu.2.1 hu.2.1
  have iDg : Integrable (fun x => euclideanSq (gradient g x)) (volume.restrict U) :=
    integrable_dot_of_memLp_two hDgL hDgL
  have hsplit : ∫ x in U, dot ((b x).mulVec (G x)) (G x) =
      ∫ x in U, dot ((b x).mulVec (G x)) (gradient g x) := by
    have e : (fun x => dot ((b x).mulVec (G x)) (G x - gradient g x)) =
        fun x => dot ((b x).mulVec (G x)) (G x) - dot ((b x).mulVec (G x)) (gradient g x) := by
      funext x; unfold dot; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring
    rw [e, integral_sub i1 i2] at htest
    linarith
  have hpw : ∀ x, dot ((b x).mulVec (G x)) (gradient g x) ≤
      dot ((b x).mulVec (G x)) (G x) / 2 +
        dot (gradient g x) ((b x).mulVec (gradient g x)) / 2 := by
    intro x
    have hpos : ∀ v : Vec d, 0 ≤ dot v ((b x).mulVec v) := fun v =>
      (euclideanSq_nonneg v).trans (b.elliptic x v).1
    have hcs := sq_dot_mulVec_le (b.symmetric x) hpos (G x) (gradient g x)
    have hA := hpos (G x)
    have hB := hpos (gradient g x)
    rw [dot_comm_326 ((b x).mulVec (G x)) (gradient g x), dot_comm_326 ((b x).mulVec (G x)) (G x)]
    nlinarith [sq_nonneg (dot (G x) ((b x).mulVec (G x)) -
      dot (gradient g x) ((b x).mulVec (gradient g x)))]
  have hE : ∫ x in U, dot ((b x).mulVec (G x)) (G x) ≤
      ∫ x in U, dot (gradient g x) ((b x).mulVec (gradient g x)) := by
    have h := integral_mono i2 ((i1.div_const 2).add (i3.div_const 2)) hpw
    simp only [Pi.add_apply] at h
    rw [integral_add (i1.div_const 2) (i3.div_const 2), integral_div, integral_div,
      ← hsplit] at h
    linarith
  have hDgint : ∫ x in U, euclideanSq (gradient g x) ≤ s ^ 2 * m := by
    have h := setIntegral_mono_on iDg (integrableOn_const hUfin.ne) hUm fun y hy =>
      (show euclideanSq (gradient g y) ≤ s ^ 2 by
        have := hgrad y hy
        have e : euclideanNorm (gradient g y) ^ 2 = euclideanSq (gradient g y) :=
          Real.sq_sqrt (euclideanSq_nonneg _)
        rw [← e]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) this 2)
    rw [setIntegral_const, smul_eq_mul] at h
    linarith
  have hGint : ∫ x in U, euclideanSq (G x) ≤ Λ * s ^ 2 * m := by
    have h1 : ∫ x in U, euclideanSq (G x) ≤ ∫ x in U, dot ((b x).mulVec (G x)) (G x) :=
      integral_mono iG i1 fun x => by
        rw [dot_comm_326]; exact (b.elliptic x (G x)).1
    have h2 : ∫ x in U, dot (gradient g x) ((b x).mulVec (gradient g x)) ≤
        ∫ x in U, Λ * euclideanSq (gradient g x) :=
      integral_mono i3 (iDg.const_mul Λ) fun x => (b.elliptic x _).2
    rw [integral_const_mul] at h2
    have hΛ : 0 ≤ Λ := by
      have h := (b.elliptic 0 (Pi.single (0 : Fin d) 1)).1.trans (b.elliptic 0 _).2
      have hp : 0 < euclideanSq (Pi.single (0 : Fin d) (1 : ℝ) : Vec d) := by
        rw [euclideanSq_single_326]; exact one_pos
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hDgint hΛ]
  -- Poincaré in `H¹₀(U)`
  have iDw : Integrable (fun x => euclideanSq (G x - gradient g x)) (volume.restrict U) :=
    integrable_dot_of_memLp_two hDwL hDwL
  have hDwint : ∫ x in U, euclideanSq (G x - gradient g x) ≤ 2 * (Λ + 1) * s ^ 2 * m := by
    have h := integral_mono iDw ((iG.const_mul 2).add (iDg.const_mul 2))
      fun x => euclideanSq_sub_le_326 (G x) (gradient g x)
    simp only [Pi.add_apply] at h
    rw [integral_add (iG.const_mul 2) (iDg.const_mul 2), integral_const_mul,
      integral_const_mul] at h
    nlinarith
  have hP := setIntegral_sq_le_of_H01 0 hRc hcube hH
  have hTc := testPoincareConstant_nonneg d
  -- the oscillation of `g`
  have iw : Integrable (fun x => (u x - g x) ^ 2) (volume.restrict U) := hwL.integrable_sq
  have ig : Integrable (fun x => (g x - g 0) ^ 2) (volume.restrict U) :=
    (hgL.sub (memLp_const (g 0))).integrable_sq
  have iu : Integrable (fun x => (u x - g 0) ^ 2) (volume.restrict U) :=
    (hu.1.sub (memLp_const (g 0))).integrable_sq
  have hgint : ∫ x in U, (g x - g 0) ^ 2 ≤ L ^ 2 * s ^ 2 * m := by
    have hr := hosc g hg s hs0 hgrad
    have hI0 : 0 ≤ ∫ x in U, (g x - g 0) ^ 2 := setIntegral_nonneg hUm fun _ _ => sq_nonneg _
    rcases eq_or_lt_of_le hm0 with h0 | hpos
    · have hU0 : volume U = 0 := (measureReal_eq_zero_iff hUfin.ne).1 h0.symm
      rw [Measure.restrict_eq_zero.2 hU0, integral_zero_measure, ← h0, mul_zero]
    · unfold scalarRms at hr
      rw [setAverage_eq, smul_eq_mul] at hr
      have hnn : 0 ≤ (volume.real U)⁻¹ * ∫ x in U, (g x - g 0) ^ 2 :=
        mul_nonneg (inv_nonneg.2 hm0) hI0
      have hsq : (volume.real U)⁻¹ * ∫ x in U, (g x - g 0) ^ 2 ≤ (L * s) ^ 2 := by
        rw [← Real.sq_sqrt hnn]
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hr 2
      rw [← hm] at hsq
      have e : ∫ x in U, (g x - g 0) ^ 2 = m * (m⁻¹ * ∫ x in U, (g x - g 0) ^ 2) := by
        field_simp
      rw [e]
      nlinarith [mul_le_mul_of_nonneg_left hsq hm0]
  have hpw2 : ∀ x, (u x - g 0) ^ 2 ≤ 2 * (u x - g x) ^ 2 + 2 * (g x - g 0) ^ 2 := fun x => by
    nlinarith [sq_nonneg (u x - g x - (g x - g 0))]
  have hint : ∫ x in U, (u x - g 0) ^ 2 ≤
      (4 * testPoincareConstant d * Rc ^ 2 * (Λ + 1) + 2 * L ^ 2) * s ^ 2 * m := by
    have h := integral_mono iu ((iw.const_mul 2).add (ig.const_mul 2)) hpw2
    simp only [Pi.add_apply] at h
    rw [integral_add (iw.const_mul 2) (ig.const_mul 2), integral_const_mul,
      integral_const_mul] at h
    have h3 := mul_le_mul_of_nonneg_left hDwint (mul_nonneg hTc (sq_nonneg Rc))
    nlinarith
  -- conclusion
  set Cq := 4 * testPoincareConstant d * Rc ^ 2 * (Λ + 1) + 2 * L ^ 2 with hCq
  have hCq0 : 0 ≤ Cq := by
    have : 0 ≤ Λ + 1 := by
      have h := (b.elliptic 0 (Pi.single (0 : Fin d) 1)).1.trans (b.elliptic 0 _).2
      have hp : 0 < euclideanSq (Pi.single (0 : Fin d) (1 : ℝ) : Vec d) := by
        rw [euclideanSq_single_326]; exact one_pos
      nlinarith
    positivity
  have hrms : scalarRms volume U (fun x => u x - g 0) ≤ Real.sqrt Cq * s := by
    unfold scalarRms
    rw [← Real.sqrt_sq hs0, ← Real.sqrt_mul hCq0]
    refine Real.sqrt_le_sqrt ?_
    rw [setAverage_eq, smul_eq_mul]
    rcases eq_or_lt_of_le hm0 with h0 | hpos
    · rw [← hm, ← h0, inv_zero, zero_mul]; positivity
    · calc (volume.real U)⁻¹ * ∫ x in U, (u x - g 0) ^ 2 ≤ m⁻¹ * (Cq * s ^ 2 * m) :=
            mul_le_mul_of_nonneg_left hint (inv_nonneg.2 hm0)
        _ = Cq * s ^ 2 := by field_simp
  calc ENNReal.ofReal (scalarRms volume U (fun x => u x - g 0))
      ≤ ENNReal.ofReal (constant326C d Λ Rc L * s) := by
        refine ENNReal.ofReal_le_ofReal (hrms.trans ?_)
        unfold constant326C
        rw [← hCq]
        nlinarith
    _ = ENNReal.ofReal (constant326C d Λ Rc L) * S := by
        rw [ENNReal.ofReal_mul (constant326C_pos Λ Rc L).le, hs, ENNReal.ofReal_toReal hStop]

/-! ## Steps (B) and (C): radii `r ≥ T` -/

/-- The volume ratio `|U| / |B_T ∩ U|`. -/
def volRatio326 (U : Set (Vec d)) (T : ℝ) : ℝ :=
  volume.real U / volume.real (ball (0 : Vec d) T ∩ U)

/-- **Steps (B) and (C)** at a radius `r ∈ [T, R]`: below `D` by the volume ratio, above `D` by
step (C) (`B_R ∩ U = U`). -/
theorem estimate_326_upper [NeZero d] {Λ : ℝ} {γ : ℝ≥0} {U : Set (Vec d)}
    (hU : IsCkAlphaDomain 1 γ U) (hUb : Bornology.IsBounded U) (h0 : (0 : Vec d) ∈ frontier U)
    {L : ℝ} (hosc : ∀ f : Vec d → ℝ, ContDiff ℝ 1 f → ∀ S : ℝ, 0 ≤ S →
      (∀ y ∈ U, euclideanNorm (gradient f y) ≤ S) → scalarRms volume U (fun x => f x - f 0) ≤ L * S)
    {Rc : ℝ} (hRc : 0 < Rc) (hcube : U ⊆ cube 0 Rc) {D : ℝ} (hD : 0 < D)
    (hclD : closure U ⊆ ball 0 D) {T₀ : ℝ} (hT₀ : 0 < T₀) (b : CoefficientField d Λ)
    {R r : ℝ} (hTr : T₀ ≤ r) (hrR : r ≤ R) {g : Vec d → ℝ} (hg : ContDiff ℝ 1 g)
    {u : Vec d → ℝ} {G : Vec d → Vec d} (hu : H1 (ball 0 R ∩ U) u G)
    (hdiv : HasWeakDivergence (ball 0 R ∩ U) (fun x => (b x).mulVec (G x)) (fun _ => 0))
    (hbc : VanishesOnFrontierWithin (ball 0 R) U (fun x => u x - g x)
      (fun x => G x - gradient g x)) :
    ENNReal.ofReal (1 / r * scalarRms volume (ball 0 r ∩ U) (fun x => u x - g 0)) ≤
      ENNReal.ofReal ((D + constant326C d Λ Rc L) * Real.sqrt (volRatio326 U T₀) / T₀ / R *
        scalarRms volume (ball 0 R ∩ U) (fun x => u x - g 0)) +
      ENNReal.ofReal ((D + constant326C d Λ Rc L) * Real.sqrt (volRatio326 U T₀) / T₀) *
        ⨆ x ∈ ball (0 : Vec d) R ∩ U, ENNReal.ofReal (euclideanNorm (gradient g x)) := by
  have hr : 0 < r := hT₀.trans_le hTr
  have hR : 0 < R := hr.trans_le hrR
  have hUfin : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  set ρ := volRatio326 U T₀ with hρ
  have hfin : ∀ t : ℝ, volume (ball (0 : Vec d) t ∩ U) ≠ ⊤ := fun t =>
    ne_top_of_le_ne_top hUfin (measure_mono inter_subset_right)
  have hT0pos : 0 < volume.real (ball (0 : Vec d) T₀ ∩ U) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (volume_ball_inter_pos hU.1 h0 hT₀).ne' (hfin T₀)
  have hρ0 : 0 ≤ ρ := div_nonneg measureReal_nonneg hT0pos.le
  have hsubr : ball (0 : Vec d) r ∩ U ⊆ ball 0 R ∩ U :=
    inter_subset_inter_left _ (ball_zero_subset_ball_zero hrR)
  have : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) R ∩ U)) :=
    isFiniteMeasure_restrict.2 (hfin R)
  have hint : IntegrableOn (fun x => (u x - g 0) ^ 2) (ball 0 R ∩ U) :=
    (hu.1.sub (memLp_const (g 0))).integrable_sq
  have hratio : scalarRms volume (ball 0 r ∩ U) (fun x => u x - g 0) ≤
      Real.sqrt ρ * scalarRms volume (ball 0 R ∩ U) (fun x => u x - g 0) := by
    refine scalarRms_le_sqrt_mul_of_subset hsubr (volume_ball_inter_pos hU.1 h0 hr).ne' (hfin R)
      ?_ hρ0 hint
    calc volume.real (ball (0 : Vec d) R ∩ U) ≤ volume.real U :=
          measureReal_mono inter_subset_right hUfin
      _ = ρ * volume.real (ball (0 : Vec d) T₀ ∩ U) := by
          rw [hρ, volRatio326]; field_simp
      _ ≤ ρ * volume.real (ball (0 : Vec d) r ∩ U) :=
          mul_le_mul_of_nonneg_left (measureReal_mono
            (inter_subset_inter_left _ (ball_zero_subset_ball_zero hTr)) (hfin r)) hρ0
  set M := scalarRms volume (ball 0 R ∩ U) (fun x => u x - g 0) with hM
  have hM0 : 0 ≤ M := Real.sqrt_nonneg _
  have hE : 1 / r * scalarRms volume (ball 0 r ∩ U) (fun x => u x - g 0) ≤
      Real.sqrt ρ / T₀ * M := by
    calc 1 / r * scalarRms volume (ball 0 r ∩ U) (fun x => u x - g 0)
        ≤ 1 / r * (Real.sqrt ρ * M) := mul_le_mul_of_nonneg_left hratio (by positivity)
      _ ≤ 1 / T₀ * (Real.sqrt ρ * M) :=
          mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hT₀ hTr) (by positivity)
      _ = Real.sqrt ρ / T₀ * M := by ring
  set cC := constant326C d Λ Rc L with hcC
  have hcC0 : 0 < cC := constant326C_pos Λ Rc L
  rcases le_or_gt R D with hRD | hDR
  · refine le_trans ?_ le_self_add
    refine ENNReal.ofReal_le_ofReal (hE.trans ?_)
    have h1 : 1 ≤ (D + cC) / R := (one_le_div hR).2 (by linarith)
    calc Real.sqrt ρ / T₀ * M = Real.sqrt ρ / T₀ * 1 * M := by ring
      _ ≤ Real.sqrt ρ / T₀ * ((D + cC) / R) * M := by gcongr
      _ = (D + cC) * Real.sqrt ρ / T₀ / R * M := by ring
  · have hUR : U ⊆ ball 0 R :=
      subset_closure.trans (hclD.trans (ball_zero_subset_ball_zero hDR.le))
    have hinter : ball (0 : Vec d) R ∩ U = U := inter_eq_right.2 hUR
    have hMU : M = scalarRms volume U (fun x => u x - g 0) := by rw [hM, hinter]
    rw [hinter] at hu hdiv
    have hC := scalarRms_sub_le_of_dirichlet hU hUb hosc hRc hcube b
      (isOpen_ball_vitali 0 R) (hclD.trans (ball_zero_subset_ball_zero hDR.le)) hg hu hdiv hbc
    refine le_trans ?_ le_add_self
    rw [hinter]
    calc ENNReal.ofReal (1 / r * scalarRms volume (ball 0 r ∩ U) (fun x => u x - g 0))
        ≤ ENNReal.ofReal (Real.sqrt ρ / T₀ * M) := ENNReal.ofReal_le_ofReal hE
      _ = ENNReal.ofReal (Real.sqrt ρ / T₀) * ENNReal.ofReal M :=
          ENNReal.ofReal_mul (by positivity)
      _ ≤ ENNReal.ofReal (Real.sqrt ρ / T₀) * (ENNReal.ofReal cC *
            ⨆ y ∈ U, ENNReal.ofReal (euclideanNorm (gradient g y))) := by
          rw [hMU]; exact mul_le_mul_right hC _
      _ = ENNReal.ofReal (Real.sqrt ρ / T₀ * cC) *
            ⨆ y ∈ U, ENNReal.ofReal (euclideanNorm (gradient g y)) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal ((D + cC) * Real.sqrt ρ / T₀) *
            ⨆ y ∈ U, ENNReal.ofReal (euclideanNorm (gradient g y)) := by
          refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
          have : 0 ≤ Real.sqrt ρ / T₀ := by positivity
          calc Real.sqrt ρ / T₀ * cC ≤ Real.sqrt ρ / T₀ * (D + cC) := by gcongr; linarith
            _ = (D + cC) * Real.sqrt ρ / T₀ := by ring

/-! ## Step (A): Lemma 3.31 gives the hypothesis of Lemma 3.32 -/

/-- `C₁ (ρ/ε)^{−α(d−s)} ≤ K (ε/ρ)^{α'}` for `ε ≤ ρ`, `α' ≤ α(d−s)`, `C₁ ≤ K`. -/
private theorem factor_326 {C₁ K a a' ε ρ : ℝ} (hC : C₁ ≤ K) (hK : 0 ≤ K) (ha : a' ≤ a)
    (hε : 0 < ε) (hερ : ε ≤ ρ) :
    C₁ * (ρ / ε) ^ (-a) ≤ K * (ε / ρ) ^ a' := by
  have hρ : 0 < ρ := hε.trans_le hερ
  have hx0 : 0 < ε / ρ := div_pos hε hρ
  have hx1 : ε / ρ ≤ 1 := (div_le_one hρ).2 hερ
  rw [Real.rpow_neg (div_pos hρ hε).le, ← Real.inv_rpow (div_pos hρ hε).le, inv_div]
  exact mul_le_mul hC (Real.rpow_le_rpow_of_exponent_ge hx0 hx1 ha)
    (Real.rpow_nonneg hx0.le _) hK

/-- The boundary condition of `ū` from those of `ū − u` and `u − g`. -/
private theorem vanishes_trans {V U : Set (Vec d)} {ub u g : Vec d → ℝ}
    {Gb G Dg : Vec d → Vec d}
    (h1 : VanishesOnFrontierWithin V U (fun x => ub x - u x) (fun x => Gb x - G x))
    (h2 : VanishesOnFrontierWithin V U (fun x => u x - g x) (fun x => G x - Dg x)) :
    VanishesOnFrontierWithin V U (fun x => ub x - g x) (fun x => Gb x - Dg x) := by
  have h := hasWeakGradient_add h1 h2
  have e1 : (U.indicator fun x => ub x - g x) = fun x =>
      U.indicator (fun x => ub x - u x) x + U.indicator (fun x => u x - g x) x := by
    funext x
    by_cases hx : x ∈ U
    · simp only [indicator_of_mem hx]; ring
    · simp only [indicator_of_notMem hx, add_zero]
  have e2 : (U.indicator fun x => Gb x - Dg x) = fun x =>
      U.indicator (fun x => Gb x - G x) x + U.indicator (fun x => G x - Dg x) x := by
    funext x
    by_cases hx : x ∈ U
    · simp only [indicator_of_mem hx, sub_add_sub_cancel]
    · simp only [indicator_of_notMem hx, add_zero]
  show HasWeakGradient V (U.indicator _) (U.indicator _)
  rw [e1, e2]
  exact h

/-! ## The assembly -/

/-- **Theorem 3.26** from Lemmas 3.31 and 3.32 (frozen statements, errata E3-31-large and
E3-32-ball).

Filled gap: p. 114 says "Theorem 3.26 is now a consequence of Lemmas 3.31 and 3.32"; with the
cap `T` of Lemma 3.31 this holds for `r < T` (step (A): Lemma 3.32 at `R' = min(R, 2T)` with
`α' = min(α(d−s), 1)`, `K = max(C₃.₃₁, 1)`, `w_ρ = ū` of Lemma 3.31 at `εR₁ = ρ`); the radii
`r ≥ T` are filled by the volume ratio (`R ≤ D`) and by the energy estimate in `U` (`R > D`),
`estimate_326_upper`.

Form with the constants: `C = C₁ + C₂ + C₃ + C₂C₃ + 1`, `C₃ = (D + C_{(C)}) √V_r / T₀`, from the
constants `(α, C₁, T₀)` of Lemma 3.31 and `C₂` of Lemma 3.32 on `U` (their conclusions, as
hypotheses), the constant `L` of `‖g − g(0)‖_{L̲²(U)} ≤ L sup_U |∇g|`, a cube `□_{Rc} ⊇ U`, `D`
(`Ū ⊆ B_D`) and a bound `V_r` of the volume ratio `|U| / |B_{T₀} ∩ U|`, all before `U`. -/
theorem theorem_3_26_of_bounds (hd : 2 ≤ d) {Λ s : ℝ} {γ : ℝ≥0} {α C₁ T₀ C₂ L Rc D Vr : ℝ}
    (hΛ : 1 < Λ) (hC₁ : 0 < C₁) (hT₀ : 0 < T₀) (hC₂ : 0 ≤ C₂) (hRc : 0 < Rc) (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ U : Set (Vec d), IsCkAlphaDomain 1 γ U → Bornology.IsBounded U →
      (0 : Vec d) ∈ frontier U →
      (∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
        ∃ X : CoefficientField d Λ → ℝ, OsBound P X s C₁ ∧ (∀ a, 1 ≤ X a) ∧ ∀ᵐ a ∂P,
          ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ R : ℝ, X a ≤ R → ε * R ≤ T₀ →
          ∀ g : Vec d → ℝ, ContDiff ℝ 1 g →
          ∀ (u : Vec d → ℝ) (G : Vec d → Vec d),
            H1 (ball 0 (ε * R) ∩ U) u G →
            HasWeakDivergence (ball 0 (ε * R) ∩ U) (fun x => (a.field (ε⁻¹ • x)).mulVec (G x))
              (fun _ => 0) →
            VanishesOnFrontierWithin (ball 0 (ε * R)) U (fun x => u x - g x)
              (fun x => G x - gradient g x) →
            ∃ (ubar : Vec d → ℝ) (Gbar : Vec d → Vec d),
              H1 (ball 0 (ε * R / 2) ∩ U) ubar Gbar ∧
              HasWeakDivergence (ball 0 (ε * R / 2) ∩ U)
                (fun x => (homogenizedMatrix P).mulVec (Gbar x)) (fun _ => 0) ∧
              VanishesOnFrontierWithin (ball 0 (ε * R / 2)) U (fun x => ubar x - u x)
                (fun x => Gbar x - G x) ∧
              ENNReal.ofReal (scalarRms volume (ball 0 (ε * R / 2) ∩ U)
                  (fun x => u x - ubar x)) ≤
                ENNReal.ofReal (C₁ * R ^ (-(α * (d - s)))) *
                  (ENNReal.ofReal (scalarRms volume (ball 0 (ε * R) ∩ U) (fun x => u x - g 0)) +
                    ENNReal.ofReal (ε * R) *
                      ⨆ x ∈ ball (0 : Vec d) (ε * R) ∩ frontier U,
                        ENNReal.ofReal (euclideanNorm (gradient g x)))) →
      (∀ A : Mat d, A.transpose = A → HomogenizedMatrixBounds A Λ →
        ∀ X ε R : ℝ, 1 ≤ X → 0 < ε → ε < 1 → 2 * ε * X ≤ R →
        ∀ g : Vec d → ℝ, ContDiff ℝ 1 g →
        ∀ u : Vec d → ℝ, MemLp u 2 (volume.restrict (ball 0 R ∩ U)) →
        (∀ r : ℝ, X * ε ≤ r → r ≤ R / 2 → ∃ (w : Vec d → ℝ) (W : Vec d → Vec d),
            H1 (ball 0 (r / 2) ∩ U) w W ∧
            HasWeakDivergence (ball 0 (r / 2) ∩ U) (fun x => A.mulVec (W x)) (fun _ => 0) ∧
            VanishesOnFrontierWithin (ball 0 (r / 2)) U (fun x => w x - g x)
              (fun x => W x - gradient g x) ∧
            ENNReal.ofReal (scalarRms volume (ball 0 (r / 2) ∩ U) (fun x => u x - w x)) ≤
              ENNReal.ofReal (max C₁ 1 * (ε / r) ^ min (α * (d - s)) 1) *
                (ENNReal.ofReal (scalarRms volume (ball 0 r ∩ U) (fun x => u x - g 0)) +
                  ENNReal.ofReal r *
                    ⨆ x ∈ ball (0 : Vec d) r ∩ frontier U,
                      ENNReal.ofReal (euclideanNorm (gradient g x)))) →
        ∀ r : ℝ, ε * X ≤ r → r ≤ R →
          ENNReal.ofReal (1 / r * scalarRms volume (ball 0 r ∩ U) (fun x => u x - g 0)) ≤
            ENNReal.ofReal (C₂ / R * scalarRms volume (ball 0 R ∩ U) (fun x => u x - g 0)) +
            ENNReal.ofReal (C₂ * R ^ (γ : ℝ)) *
              holderSeminorm (γ : ℝ) (ball 0 R ∩ U) (gradient g) +
            ENNReal.ofReal C₂ *
              ⨆ x ∈ ball (0 : Vec d) R ∩ U, ENNReal.ofReal (euclideanNorm (gradient g x))) →
      (∀ f : Vec d → ℝ, ContDiff ℝ 1 f → ∀ S : ℝ, 0 ≤ S →
        (∀ y ∈ U, euclideanNorm (gradient f y) ≤ S) →
        scalarRms volume U (fun x => f x - f 0) ≤ L * S) →
      U ⊆ cube 0 Rc → closure U ⊆ ball 0 D → volRatio326 U T₀ ≤ Vr →
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∃ X : CoefficientField d Λ → ℝ, OsBound P X s C ∧ (∀ a, 1 ≤ X a) ∧ ∀ᵐ a ∂P,
        ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ R : ℝ, 2 * ε * X a ≤ R →
        ∀ g : Vec d → ℝ, ContDiff ℝ 1 g →
        ∀ (u : Vec d → ℝ) (G : Vec d → Vec d),
          H1 (ball 0 R ∩ U) u G →
          HasWeakDivergence (ball 0 R ∩ U) (fun x => (a.field (ε⁻¹ • x)).mulVec (G x))
            (fun _ => 0) →
          VanishesOnFrontierWithin (ball 0 R) U (fun x => u x - g x)
            (fun x => G x - gradient g x) →
          ∀ r : ℝ, ε * X a ≤ r → r ≤ R / 2 →
            ENNReal.ofReal (1 / r * scalarRms volume (ball 0 r ∩ U) (fun x => u x - g 0)) ≤
              ENNReal.ofReal (C / R * scalarRms volume (ball 0 R ∩ U) (fun x => u x - g 0)) +
              ENNReal.ofReal (C * R ^ (γ : ℝ)) *
                holderSeminorm (γ : ℝ) (ball 0 R ∩ U) (gradient g) +
              ENNReal.ofReal C *
                ⨆ x ∈ ball (0 : Vec d) R ∩ U, ENNReal.ofReal (euclideanNorm (gradient g x)) := by
  have : NeZero d := ⟨by omega⟩
  set α' := min (α * (d - s)) 1 with hα'
  set K := max C₁ 1 with hK
  have hK0 : 0 ≤ K := zero_le_one.trans (le_max_right _ _)
  set C₃ := (D + constant326C d Λ Rc L) * Real.sqrt Vr / T₀ with hC₃
  have hC₃0 : 0 ≤ C₃ := by
    have := constant326C_pos (d := d) Λ Rc L
    positivity
  set C := C₁ + C₂ + C₃ + C₂ * C₃ + 1 with hC
  have hCpos : 0 < C := by positivity
  have hC2C : C₂ ≤ C := by nlinarith
  have hC3C : C₃ ≤ C := by nlinarith
  have hC23C : C₂ * C₃ + C₂ ≤ C := by nlinarith
  refine ⟨C, hCpos, fun U hU hUb h0 h31U h32U hoscU hcube hclD hVr P hP => ?_⟩
  have hC₃U : (D + constant326C d Λ Rc L) * Real.sqrt (volRatio326 U T₀) / T₀ ≤ C₃ := by
    have := constant326C_pos (d := d) Λ Rc L
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hVr)
      (by linarith)) hT₀.le
  obtain ⟨X, hXos, hX1, hae⟩ := h31U P hP
  refine ⟨X, hXos.mono_scale (by nlinarith), hX1, ?_⟩
  have hΛ0 : 0 ≤ Λ := by linarith
  have hsym := homogenizedMatrix_transpose hP hΛ0
  have hbd : HomogenizedMatrixBounds (homogenizedMatrix P) Λ := fun ξ =>
    ⟨euclideanSq_le_dot_homogenizedMatrix hP hΛ0 ξ, (homogenizedMatrix_dot_bounds hP hΛ0 ξ).2⟩
  have h32A := h32U (homogenizedMatrix P) hsym hbd
  filter_upwards [hae] with a ha
  intro ε hε hε2 R hXR g hg u G hu hdiv hbc r hεr hrR
  have hX1a := hX1 a
  have hε1 : ε < 1 := by linarith
  have hεX : 0 < ε * X a := mul_pos hε (zero_lt_one.trans_le hX1a)
  have hr : 0 < r := hεX.trans_le hεr
  have hR : 0 < R := by linarith
  have hdivb : HasWeakDivergence (ball 0 R ∩ U)
      (fun x => (rescaledCoefficientField a hε.ne' x).mulVec (G x)) (fun _ => 0) := hdiv
  set M := scalarRms volume (ball 0 R ∩ U) (fun x => u x - g 0) with hM
  have hM0 : 0 ≤ M := Real.sqrt_nonneg _
  set H := holderSeminorm (γ : ℝ) (ball 0 R ∩ U) (gradient g) with hH
  set S := ⨆ x ∈ ball (0 : Vec d) R ∩ U, ENNReal.ofReal (euclideanNorm (gradient g x)) with hS
  have hup : ∀ t : ℝ, T₀ ≤ t → t ≤ R →
      ENNReal.ofReal (1 / t * scalarRms volume (ball 0 t ∩ U) (fun x => u x - g 0)) ≤
        ENNReal.ofReal (C₃ / R * M) + ENNReal.ofReal C₃ * S := fun t h1 h2 =>
    (estimate_326_upper hU hUb h0 hoscU hRc hcube hD hclD hT₀ _ h1 h2 hg hu hdivb hbc).trans
      (add_le_add (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hC₃U hR.le) hM0))
        (mul_le_mul_left (ENNReal.ofReal_le_ofReal hC₃U) _))
  rcases le_or_gt T₀ r with hTr | hrT
  · -- steps (B), (C)
    refine (hup r hTr (by linarith)).trans ?_
    refine add_le_add (le_trans (ENNReal.ofReal_le_ofReal ?_) le_self_add)
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal hC3C) _)
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hC3C hR.le) hM0
  · -- step (A)
    set R' := min R (2 * T₀) with hR'
    have hR'R : R' ≤ R := min_le_left _ _
    have hXR' : 2 * ε * X a ≤ R' := le_min hXR (by nlinarith)
    have hrR' : r ≤ R' := le_min (by linarith) (by linarith)
    have hsub' : ball (0 : Vec d) R' ∩ U ⊆ ball 0 R ∩ U :=
      inter_subset_inter_left _ (ball_zero_subset_ball_zero hR'R)
    have hw : ∀ ρ : ℝ, X a * ε ≤ ρ → ρ ≤ R' / 2 → ∃ (w : Vec d → ℝ) (W : Vec d → Vec d),
        H1 (ball 0 (ρ / 2) ∩ U) w W ∧
        HasWeakDivergence (ball 0 (ρ / 2) ∩ U) (fun x => (homogenizedMatrix P).mulVec (W x))
          (fun _ => 0) ∧
        VanishesOnFrontierWithin (ball 0 (ρ / 2)) U (fun x => w x - g x)
          (fun x => W x - gradient g x) ∧
        ENNReal.ofReal (scalarRms volume (ball 0 (ρ / 2) ∩ U) (fun x => u x - w x)) ≤
          ENNReal.ofReal (K * (ε / ρ) ^ α') *
            (ENNReal.ofReal (scalarRms volume (ball 0 ρ ∩ U) (fun x => u x - g 0)) +
              ENNReal.ofReal ρ *
                ⨆ x ∈ ball (0 : Vec d) ρ ∩ frontier U,
                  ENNReal.ofReal (euclideanNorm (gradient g x))) := by
      intro ρ hρ1 hρ2
      have hερ : ε ≤ ρ := by nlinarith
      have hρR : ρ ≤ R := by linarith [min_le_left R (2 * T₀)]
      have hXρ : X a ≤ ρ / ε := by rw [le_div_iff₀ hε]; linarith
      have he : ε * (ρ / ε) = ρ := mul_div_cancel₀ ρ hε.ne'
      have hT : ε * (ρ / ε) ≤ T₀ := by rw [he]; linarith [min_le_right R (2 * T₀)]
      have h := ha ε hε hε1 (ρ / ε) hXρ hT g hg u G
      rw [he] at h
      have hsubρ : ball (0 : Vec d) ρ ⊆ ball 0 R := ball_zero_subset_ball_zero hρR
      obtain ⟨ub, Gb, hub, hdivub, hbcub, hest⟩ :=
        h (hu.mono (inter_subset_inter_left _ hsubρ))
          (hdiv.mono' (inter_subset_inter_left _ hsubρ)) (HasWeakGradient.mono hsubρ hbc)
      refine ⟨ub, Gb, hub, hdivub, vanishes_trans hbcub
        (HasWeakGradient.mono (ball_zero_subset_ball_zero (by linarith : ρ / 2 ≤ R)) hbc), ?_⟩
      refine hest.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
      exact factor_326 (le_max_left _ _) hK0 (min_le_left _ _) hε hερ
    have h32r := h32A (X a) ε R' hX1a hε hε1 hXR' g hg u
      (hu.1.mono_measure (Measure.restrict_mono hsub' le_rfl)) hw r hεr hrR'
    rcases le_or_gt R (2 * T₀) with hR2 | hR2
    · rw [show R' = R from min_eq_left hR2] at h32r
      refine h32r.trans (add_le_add (add_le_add ?_ ?_) ?_)
      · exact ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hC2C hR.le) hM0)
      · exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right hC2C (Real.rpow_nonneg hR.le _))) _
      · exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hC2C) _
    · rw [show R' = 2 * T₀ from min_eq_right hR2.le] at h32r
      have h2T := hup (2 * T₀) (by linarith) hR2.le
      have hT2 : 0 < 2 * T₀ := by linarith
      set M2 := scalarRms volume (ball 0 (2 * T₀) ∩ U) (fun x => u x - g 0) with hM2
      have hfirst : ENNReal.ofReal (C₂ / (2 * T₀) * M2) ≤
          ENNReal.ofReal (C₂ * C₃ / R * M) + ENNReal.ofReal (C₂ * C₃) * S := by
        rw [show C₂ / (2 * T₀) * M2 = C₂ * (1 / (2 * T₀) * M2) by ring,
          ENNReal.ofReal_mul hC₂]
        calc ENNReal.ofReal C₂ * ENNReal.ofReal (1 / (2 * T₀) * M2)
            ≤ ENNReal.ofReal C₂ * (ENNReal.ofReal (C₃ / R * M) + ENNReal.ofReal C₃ * S) :=
              mul_le_mul_right h2T _
          _ = ENNReal.ofReal (C₂ * C₃ / R * M) + ENNReal.ofReal (C₂ * C₃) * S := by
              rw [mul_add, ← ENNReal.ofReal_mul hC₂, ← mul_assoc (ENNReal.ofReal C₂),
                ← ENNReal.ofReal_mul hC₂, show C₂ * (C₃ / R * M) = C₂ * C₃ / R * M by ring]
      have hHm : holderSeminorm (γ : ℝ) (ball 0 (2 * T₀) ∩ U) (gradient g) ≤ H :=
        Lemma332.holderSeminorm_mono
          (inter_subset_inter_left _ (ball_zero_subset_ball_zero hR2.le)) _
      have hSm : (⨆ x ∈ ball (0 : Vec d) (2 * T₀) ∩ U,
          ENNReal.ofReal (euclideanNorm (gradient g x))) ≤ S :=
        supGrad_mono (inter_subset_inter_left _ (ball_zero_subset_ball_zero hR2.le)) g
      have hpow : (2 * T₀) ^ (γ : ℝ) ≤ R ^ (γ : ℝ) :=
        Real.rpow_le_rpow hT2.le hR2.le (by positivity)
      refine h32r.trans ?_
      calc ENNReal.ofReal (C₂ / (2 * T₀) * M2) +
            ENNReal.ofReal (C₂ * (2 * T₀) ^ (γ : ℝ)) *
              holderSeminorm (γ : ℝ) (ball 0 (2 * T₀) ∩ U) (gradient g) +
            ENNReal.ofReal C₂ * ⨆ x ∈ ball (0 : Vec d) (2 * T₀) ∩ U,
              ENNReal.ofReal (euclideanNorm (gradient g x))
          ≤ (ENNReal.ofReal (C₂ * C₃ / R * M) + ENNReal.ofReal (C₂ * C₃) * S) +
              ENNReal.ofReal (C * R ^ (γ : ℝ)) * H + ENNReal.ofReal C₂ * S := by
            refine add_le_add (add_le_add hfirst (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) hHm))
              (mul_le_mul_right hSm _)
            exact mul_le_mul hC2C hpow (Real.rpow_nonneg hT2.le _) hCpos.le
        _ = ENNReal.ofReal (C₂ * C₃ / R * M) + ENNReal.ofReal (C * R ^ (γ : ℝ)) * H +
              (ENNReal.ofReal (C₂ * C₃) + ENNReal.ofReal C₂) * S := by ring
        _ ≤ ENNReal.ofReal (C / R * M) + ENNReal.ofReal (C * R ^ (γ : ℝ)) * H +
              ENNReal.ofReal C * S := by
            refine add_le_add (add_le_add_left (ENNReal.ofReal_le_ofReal ?_) _)
              (mul_le_mul_left ?_ _)
            · exact mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right (by nlinarith) hR.le) hM0
            · rw [← ENNReal.ofReal_add (by positivity) hC₂]
              exact ENNReal.ofReal_le_ofReal hC23C

/-- **Theorem 3.26** from Lemmas 3.31 and 3.32 (frozen statements, errata E3-31-large and
E3-32-ball): `theorem_3_26_of_bounds` with the constants of `U`. -/
theorem theorem_3_26_of (h31 : lemma_3_31_statement) (h32 : lemma_3_32_statement) :
    theorem_3_26_statement := by
  intro d Λ s γ U hd hΛ hs hsd hγ hγ1 hU hUb h0
  obtain ⟨α, hα, h31d⟩ := h31 d Λ hd hΛ
  obtain ⟨C₁, T₀, hC₁, hT₀, h31U⟩ := h31d s γ U hs hsd hγ hγ1 hU h0
  have hds : 0 < (d : ℝ) - s := sub_pos.2 hsd
  obtain ⟨C₂, hC₂, h32U⟩ := h32 d Λ (min (α * (d - s)) 1) (max C₁ 1) γ U hd hΛ.le
    (lt_min (mul_pos hα hds) one_pos) (min_le_right _ _) (le_max_right _ _) hγ hγ1 hU hUb h0
  obtain ⟨L, -, hoscU⟩ := Lemma332.exists_scalarRms_sub_zero_le hd hU hUb h0
  obtain ⟨Rc, hRc, hcube⟩ := exists_subset_cube_of_isBounded hUb
  obtain ⟨D, hD, hclD'⟩ := Lemma332.exists_closure_subset_ball (d := d) hUb
  have hclD : closure U ⊆ ball 0 D := fun x hx => by
    show euclideanNorm (x - 0) < D
    rw [sub_zero]
    exact hclD' x hx
  obtain ⟨C, hC, h⟩ := theorem_3_26_of_bounds (s := s) (γ := γ) (α := α) (L := L)
    (Vr := volRatio326 U T₀) hd hΛ hC₁ hT₀ hC₂ hRc hD
  exact ⟨C, hC, h U hU hUb h0 h31U h32U hoscU hcube hclD le_rfl⟩

/-- **Theorem 3.26** from the frozen statements of Lemmas 3.29 and 3.31: Lemma 3.32 is
`Lemma332.lemma_3_32_of`, whose `H¹₀` fact is `H01_of_vanishesOnFrontierWithin`. -/
theorem theorem_3_26_of_lemma_3_29_3_31 (h329 : lemma_3_29_statement)
    (h31 : lemma_3_31_statement) : theorem_3_26_statement :=
  theorem_3_26_of h31 (Lemma332.lemma_3_32_of h329 fun _ _ hU hUb V _ _ hV hUV hu hv =>
    LipschitzDirichlet.H01_of_vanishesOnFrontierWithin hU hUb hV hUV
      (by rwa [inter_eq_right.2 (subset_closure.trans hUV)]) hv)

end QSH
