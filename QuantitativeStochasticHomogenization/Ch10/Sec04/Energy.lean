import QuantitativeStochasticHomogenization.AppC.GlobalCaccioppoli
import QuantitativeStochasticHomogenization.Ch10.Sec01.GeneralCoefficients

/-!
# The energy estimate for a nonsymmetric coefficient field

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Appendix C, Lemma C.8, the estimate (C.17), for the fields of Chapter 10: for a bounded open set
`U` of positive measure, `h ∈ H^{-1}(U)` and `u ∈ H¹₀(U)` solving `-∇·(a∇u) = h` in `U`,
`‖∇u‖_{L̲²(U)} ≤ C ‖h‖_{H̲^{-1}(U)}`, where `a` is a (not necessarily symmetric) matrix field with
`|ξ|² ≤ ξ·a(x)ξ` and `|a(x)ξ| ≤ Λ|ξ|`. The proof is that of `lemma_C_8_energy`: test the equation
with `u`, which is admissible by the extension of the weak formulation to `H¹₀(U)` tests of the
elliptic regularity library, and use the coercivity `|ξ|² ≤ ξ·a(x)ξ` and the Poincaré inequality
in `H¹₀(U)`; neither symmetry nor the upper bound enters except through the integrability of the flux.

* `generalEllipticFieldOf`: a measurable representative of a field with almost everywhere
  measurable entries which is `(1, Λ²)`-elliptic in the convention of the elliptic regularity
  library (`|ξ|² ≤ ξ·aξ` and `Λ⁻² |ξ|² ≤ ξ·a⁻¹ξ`) at every point.
* `energy_estimate_of_matrixField`: the estimate for a matrix field.
* `lemma_C_8_energy_general`: the estimate for `a : GeneralCoefficientField d Λ`, in the form of
  `lemma_C_8_energy`.
-/

open MeasureTheory Filter Set
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The matrix field of the measurable representatives of the entries of `b`. -/
def aeEntryField {b : Vec d → Mat d} (hb : ∀ i j, AEStronglyMeasurable (fun x => b x i j) volume)
    (x : Vec d) : Mat d :=
  Matrix.of fun i j => (hb i j).mk (fun y => b y i j) x

theorem measurable_aeEntryField {b : Vec d → Mat d}
    (hb : ∀ i j, AEStronglyMeasurable (fun x => b x i j) volume) (i j : Fin d) :
    Measurable (fun x => aeEntryField hb x i j) :=
  (hb i j).stronglyMeasurable_mk.measurable

/-- The `(1, Λ²)`-elliptic matrices of the elliptic regularity library satisfy the bounds
`|ξ|² ≤ ξ·Bξ` and `|Bξ| ≤ Λ|ξ|` when `1 ≤ Λ`. -/
theorem isEllipticMatrix_of_bounds {Λ : ℝ} (hΛ : 1 ≤ Λ) {B : Mat d}
    (h : ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (B.mulVec ξ) ∧
      euclideanNorm (B.mulVec ξ) ≤ Λ * euclideanNorm ξ) :
    _root_.Homogenization.IsEllipticMatrix 1 (Λ ^ 2) B := by
  rw [_root_.Homogenization.isEllipticMatrix_one_iff]
  refine ⟨by nlinarith, fun ξ => (h ξ).1, fun η => ?_⟩
  change euclideanSq (B.mulVec η) ≤ Λ ^ 2 * dot η (B.mulVec η)
  have h2 := (h η).2
  have h0 : 0 ≤ euclideanNorm (B.mulVec η) := Real.sqrt_nonneg _
  have e1 : euclideanSq (B.mulVec η) ≤ Λ ^ 2 * euclideanSq η := by
    rw [← euclideanNorm_mul_self, ← euclideanNorm_mul_self]
    calc euclideanNorm (B.mulVec η) * euclideanNorm (B.mulVec η)
        ≤ (Λ * euclideanNorm η) * (Λ * euclideanNorm η) := mul_self_le_mul_self h0 h2
      _ = Λ ^ 2 * (euclideanNorm η * euclideanNorm η) := by ring
  exact e1.trans (mul_le_mul_of_nonneg_left (h η).1 (sq_nonneg Λ))

/-- The measurable `(1, Λ²)`-elliptic representative of a matrix field with almost everywhere
measurable entries. -/
def generalEllipticFieldOf (Λ : ℝ) {b : Vec d → Mat d}
    (hb : ∀ i j, AEStronglyMeasurable (fun x => b x i j) volume) : Vec d → Mat d := fun x =>
  open Classical in
  if _root_.Homogenization.IsEllipticMatrix 1 (Λ ^ 2) (aeEntryField hb x) then aeEntryField hb x
  else 1

theorem measurableSet_isEllipticMatrix_aeEntryField (Λ : ℝ) {b : Vec d → Mat d}
    (hb : ∀ i j, AEStronglyMeasurable (fun x => b x i j) volume) :
    MeasurableSet {x | _root_.Homogenization.IsEllipticMatrix 1 (Λ ^ 2) (aeEntryField hb x)} := by
  classical
  have hm : Measurable (fun x : Vec d => fun i j =>
      if x ∈ (Set.univ : Set (Vec d)) then aeEntryField hb x i j else 0) := by
    refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => ?_
    exact Measurable.ite MeasurableSet.univ (measurable_aeEntryField hb i j) measurable_const
  have h := _root_.Homogenization.measurableSet_isEllipticMatrix_inter
    (a := aeEntryField hb) (Θ := Λ ^ 2) MeasurableSet.univ (by convert hm)
  rwa [Set.univ_inter] at h

theorem measurable_generalEllipticFieldOf (Λ : ℝ) {b : Vec d → Mat d}
    (hb : ∀ i j, AEStronglyMeasurable (fun x => b x i j) volume) :
    Measurable (fun x i j => generalEllipticFieldOf Λ hb x i j) := by
  classical
  refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => ?_
  have heq : (fun x => generalEllipticFieldOf Λ hb x i j) = fun x =>
      if _root_.Homogenization.IsEllipticMatrix 1 (Λ ^ 2) (aeEntryField hb x) then
        aeEntryField hb x i j else (1 : Mat d) i j := by
    funext x
    unfold generalEllipticFieldOf
    split_ifs <;> rfl
  rw [heq]
  exact Measurable.ite (measurableSet_isEllipticMatrix_aeEntryField Λ hb)
    (measurable_aeEntryField hb i j) measurable_const

theorem isEllipticMatrix_generalEllipticFieldOf {Λ : ℝ} (hΛ : 1 ≤ Λ) {b : Vec d → Mat d}
    (hb : ∀ i j, AEStronglyMeasurable (fun x => b x i j) volume) (x : Vec d) :
    PDE.IsEllipticMatrix 1 (Λ ^ 2) (generalEllipticFieldOf Λ hb x) := by
  unfold generalEllipticFieldOf
  split_ifs with h
  · exact h
  · exact _root_.Homogenization.HighContrast.isEllipticMatrix_one_le (by nlinarith)

theorem generalEllipticFieldOf_ae_eq {Λ : ℝ} (hΛ : 1 ≤ Λ) {b : Vec d → Mat d}
    (hb : ∀ i j, AEStronglyMeasurable (fun x => b x i j) volume)
    (hbe : ∀ x ξ, euclideanSq ξ ≤ dot ξ ((b x).mulVec ξ) ∧
      euclideanNorm ((b x).mulVec ξ) ≤ Λ * euclideanNorm ξ) :
    ∀ᵐ x ∂(volume : Measure (Vec d)), generalEllipticFieldOf Λ hb x = b x := by
  have hall : ∀ᵐ x ∂(volume : Measure (Vec d)),
      ∀ i j, b x i j = (hb i j).mk (fun y => b y i j) x :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun j => (hb i j).ae_eq_mk
  filter_upwards [hall] with x hx
  have hxe : aeEntryField hb x = b x := by
    ext i j
    exact (hx i j).symm
  have hell : _root_.Homogenization.IsEllipticMatrix 1 (Λ ^ 2) (aeEntryField hb x) := by
    rw [hxe]
    exact isEllipticMatrix_of_bounds hΛ (hbe x)
  unfold generalEllipticFieldOf
  simp only [hell, ↓reduceIte]
  exact hxe

theorem isEllipticFieldOn_generalEllipticFieldOf {Λ : ℝ} (hΛ : 1 ≤ Λ) {b : Vec d → Mat d}
    (hb : ∀ i j, AEStronglyMeasurable (fun x => b x i j) volume) {U : Set (Vec d)}
    (hU : MeasurableSet U) : PDE.IsEllipticFieldOn 1 (Λ ^ 2) U (generalEllipticFieldOf Λ hb) := by
  classical
  refine ⟨?_, fun x _ => isEllipticMatrix_generalEllipticFieldOf hΛ hb x⟩
  refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => ?_
  exact Measurable.ite hU ((measurable_pi_iff.1 (measurable_pi_iff.1
    (measurable_generalEllipticFieldOf Λ hb) i) j)) measurable_const

/-- The weak equation `∇·(b∇u + F) = -f` of a matrix field is the elliptic library's weak
formulation of `-∇·(b∇u) = f + ∇·F` for the measurable elliptic representative of `b`. -/
theorem isWeakDivergenceFormSolutionOn_toH1FunctionOn_general {Λ : ℝ} (hΛ : 1 ≤ Λ)
    {b : Vec d → Mat d} (hb : ∀ i j, AEStronglyMeasurable (fun x => b x i j) volume)
    (hbe : ∀ x ξ, euclideanSq ξ ≤ dot ξ ((b x).mulVec ξ) ∧
      euclideanNorm ((b x).mulVec ξ) ≤ Λ * euclideanNorm ξ)
    {U : Set (Vec d)} (hU : MeasurableSet U) {u : Vec d → ℝ}
    {g : Vec d → Vec d} (hu : MemLp u 2 (volume.restrict U))
    (hg : ∀ i, MemLp (fun x => g x i) 2 (volume.restrict U)) (hw : HasWeakGradient U u g)
    {f : Vec d → ℝ} {F : Vec d → Vec d} (hf : MemLp f 2 (volume.restrict U))
    (hF : ∀ i, MemLp (fun x => F x i) 2 (volume.restrict U))
    (hdiv : HasWeakDivergence U (fun x => (b x).mulVec (g x) + F x) (fun x => -f x)) :
    PDE.IsWeakDivergenceFormSolutionOn (generalEllipticFieldOf Λ hb) U
      (toH1FunctionOn hu hg hw) f F := by
  intro φ
  have hdata : PDE.DivergenceFormL2DataOn (generalEllipticFieldOf Λ hb) U
      (toH1FunctionOn hu hg hw) f F :=
    PDE.DivergenceFormL2DataOn.of_isEllipticFieldOn
      (isEllipticFieldOn_generalEllipticFieldOf hΛ hb hU) hf hF
  have ht := hdata.testable φ
  refine ⟨ht, ?_⟩
  have htest : IsSpatialTest U φ.toFun := ⟨φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset⟩
  have h := hdiv.2.2 φ.toFun htest
  have hae : (fun x => PDE.vecDot (PDE.matVecMul (generalEllipticFieldOf Λ hb x)
      ((toH1FunctionOn hu hg hw).grad x)) (φ.grad x)) =ᵐ[volume.restrict U]
      fun x => dot ((b x).mulVec (g x)) (gradient φ.toFun x) := by
    filter_upwards [ae_restrict_of_ae (generalEllipticFieldOf_ae_eq hΛ hb hbe)] with x hx
    change dot ((generalEllipticFieldOf Λ hb x).mulVec (g x)) (gradient φ.toFun x) = _
    rw [hx]
  have i1 : Integrable (fun x => dot ((b x).mulVec (g x)) (gradient φ.toFun x))
      (volume.restrict U) := (integrable_congr hae).mp ht.flux_integrable
  have i2 : Integrable (fun x => dot (F x) (gradient φ.toFun x)) (volume.restrict U) :=
    ht.forcing_integrable
  have hsplit : ∫ x in U, dot ((b x).mulVec (g x) + F x) (gradient φ.toFun x) =
      (∫ x in U, dot ((b x).mulVec (g x)) (gradient φ.toFun x)) +
        ∫ x in U, dot (F x) (gradient φ.toFun x) := by
    rw [← integral_add i1 i2]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  have hneg : ∫ x in U, (-f x) * φ.toFun x = -∫ x in U, f x * φ.toFun x := by
    rw [← integral_neg]
    simp only [neg_mul]
  rw [integral_congr_ae hae]
  change _ = (∫ x in U, f x * φ.toFun x) - ∫ x in U, dot (F x) (gradient φ.toFun x)
  rw [hsplit, hneg, neg_neg] at h
  linarith

/-- **Lemma C.8, the energy estimate (C.17), for a matrix field.** For a bounded open set `U` of
positive measure there is `C(U, d) < ∞` such that, for every matrix field `b` with measurable
entries, `|ξ|² ≤ ξ·b(x)ξ` and `|b(x)ξ| ≤ Λ|ξ|`, `h = f + ∇·F ∈ H^{-1}(U)` with `f ∈ L²(U)`,
`F ∈ L²(U; ℝ^d)` and `u ∈ H¹₀(U)` solving `-∇·(b∇u) = h` in `U`,
`‖∇u‖_{L̲²(U)} ≤ C ‖h‖_{H̲^{-1}(U)}`. -/
theorem energy_estimate_of_matrixField {Λ : ℝ} (hΛ : 1 ≤ Λ) {U : Set (Vec d)} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (hU0 : volume U ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (b : Vec d → Mat d),
      (∀ i j, AEStronglyMeasurable (fun x => b x i j) volume) →
      (∀ x ξ, euclideanSq ξ ≤ dot ξ ((b x).mulVec ξ) ∧
        euclideanNorm ((b x).mulVec ξ) ≤ Λ * euclideanNorm ξ) →
      ∀ (u : Vec d → ℝ) (g : Vec d → Vec d) (f : Vec d → ℝ) (F : Vec d → Vec d), H01 U u g →
      MemLp f 2 (volume.restrict U) →
      (∀ i, MemLp (fun x => F x i) 2 (volume.restrict U)) →
      HasWeakDivergence U (fun x => (b x).mulVec (g x) + F x) (fun x => -f x) →
      ENNReal.ofReal (vectorRms volume U g) ≤
        ENNReal.ofReal C * negativeSobolevOneNorm 2 U f F := by
  rcases Nat.eq_zero_or_pos d with hd0 | hd
  · subst hd0
    refine ⟨1, one_pos, fun b hb hbe u g f F _ _ _ _ => ?_⟩
    have h0 : vectorRms volume U g = 0 := by
      simp [vectorRms, euclideanSq, dot]
    rw [h0, ENNReal.ofReal_zero]
    exact bot_le
  have : NeZero d := ⟨hd.ne'⟩
  obtain ⟨R, hR, hUR⟩ := exists_subset_cube_of_isBounded hUb
  have hUt : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have hUm : MeasurableSet U := hUo.measurableSet
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUt
  set P := testPoincareConstant d with hPdef
  have hP : 0 ≤ P := testPoincareConstant_nonneg d
  set V := (volume U).toReal ^ (-(1 : ℝ) / d) with hVdef
  have hV : 0 ≤ V := Real.rpow_nonneg ENNReal.toReal_nonneg _
  set K := V * Real.sqrt (P * R ^ 2) + d with hKdef
  have hK : 0 < K := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    have : 0 ≤ V * Real.sqrt (P * R ^ 2) := mul_nonneg hV (Real.sqrt_nonneg _)
    linarith
  refine ⟨K, hK, fun b hb hbe u g f F hu hf hF hdiv => ?_⟩
  by_cases hHtop : negativeSobolevOneNorm 2 U f F = ⊤
  · rw [hHtop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hK).ne']
    exact le_top
  obtain ⟨H, hHdef⟩ : ∃ H, H = (negativeSobolevOneNorm 2 U f F).toReal := ⟨_, rfl⟩
  have hH0 : 0 ≤ H := hHdef ▸ ENNReal.toReal_nonneg
  have hHeq : negativeSobolevOneNorm 2 U f F = ENNReal.ofReal H := by
    rw [hHdef, ENNReal.ofReal_toReal hHtop]
  have hg : ∀ i, MemLp (fun x => g x i) 2 (volume.restrict U) := fun i => MemLp.eval hu.2.1 i
  have hg' : PDE.MemVectorL2On U g := hg
  -- the elliptic library's objects
  obtain ⟨A, hAdef⟩ : ∃ A, A = generalEllipticFieldOf Λ hb := ⟨_, rfl⟩
  have hEll : PDE.IsEllipticFieldOn 1 (Λ ^ 2) U A :=
    hAdef ▸ isEllipticFieldOn_generalEllipticFieldOf hΛ hb hUm
  have hAx : ∀ x, PDE.IsEllipticMatrix 1 (Λ ^ 2) (A x) :=
    hAdef ▸ isEllipticMatrix_generalEllipticFieldOf hΛ hb
  have hsol : PDE.IsWeakDivergenceFormSolutionOn A U (toH1FunctionOn hu.1 hg hu.2.2.1) f F :=
    hAdef ▸ isWeakDivergenceFormSolutionOn_toH1FunctionOn_general hΛ hb hbe hUm hu.1 hg
      hu.2.2.1 hf hF hdiv
  have hsol10 := hsol.toH10SolutionOn_of_isEllipticFieldOn hEll hf hF
  set v := hu.toH10Function with hvdef
  have hid := (hsol10 v).2
  have hpair := abs_integral_pairing_le_of_h10 hUt hf hF hH0 hHeq.le v
  -- the energy
  set G := vectorRms volume U g with hGdef
  have hG0 : 0 ≤ G := Real.sqrt_nonneg _
  have hUreal : 0 < volume.real U := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos hU0 hUt
  have hsq_int : IntegrableOn (fun x => euclideanSq (g x)) U :=
    PDE.integrableOn_vecDot_of_memVectorL2On hg' hg'
  have hflux_int : IntegrableOn
      (fun x => PDE.vecDot (PDE.matVecMul (A x) (g x)) (g x)) U :=
    PDE.integrableOn_vecDot_of_memVectorL2On
      (PDE.memVectorL2On_matVecMul_of_isEllipticFieldOn hEll hg') hg'
  have hGsq : volume.real U * G ^ 2 = ∫ x in U, euclideanSq (g x) := by
    have havg : ⨍ x in U, euclideanSq (g x) ∂volume =
        (volume.real U)⁻¹ * ∫ x in U, euclideanSq (g x) := by
      rw [setAverage_eq, smul_eq_mul]
    have hnn : 0 ≤ ⨍ x in U, euclideanSq (g x) ∂volume := by
      rw [havg]
      exact mul_nonneg (inv_nonneg.mpr hUreal.le)
        (integral_nonneg fun x => euclideanSq_nonneg' (g x))
    rw [hGdef, vectorRms, Real.sq_sqrt hnn, havg, ← mul_assoc, mul_inv_cancel₀ hUreal.ne',
      one_mul]
  have hlow : volume.real U * G ^ 2 ≤
      ∫ x in U, PDE.vecDot (PDE.matVecMul (A x) (g x)) (g x) := by
    rw [hGsq]
    refine setIntegral_mono hsq_int hflux_int fun x => ?_
    have h1 := (hAx x).2.2.1 (g x)
    rw [one_mul, PDE.vecDot_comm] at h1
    exact h1
  -- the normalized `H¹` norm of `u`
  have hT : h10TestNorm U v ≤ K * G := by
    have hu2 : (PDE.eLpMeanNormOn U 2 v.toH1Function.toFun).toReal ≤ Real.sqrt (P * R ^ 2) * G := by
      have e := eLpMeanNormOn_two_eq_ofReal_scalarRms hU0 hu.1
      change (PDE.eLpMeanNormOn U 2 u).toReal ≤ _
      rw [e, scalarRms, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), hGdef, vectorRms,
        ← Real.sqrt_mul (mul_nonneg hP (sq_nonneg R))]
      refine Real.sqrt_le_sqrt ?_
      have hpo := setIntegral_sq_le_of_H01 0 hR hUR hu
      rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
      have hinv : 0 ≤ (volume.real U)⁻¹ := inv_nonneg.mpr hUreal.le
      calc (volume.real U)⁻¹ * ∫ x in U, u x ^ 2
          ≤ (volume.real U)⁻¹ * (P * R ^ 2 * ∫ x in U, euclideanSq (g x)) :=
            mul_le_mul_of_nonneg_left hpo hinv
        _ = P * R ^ 2 * ((volume.real U)⁻¹ * ∫ x in U, euclideanSq (g x)) := by ring
    have hgi : ∀ i : Fin d, (PDE.eLpMeanNormOn U 2
        (fun x => v.toH1Function.grad x i)).toReal ≤ G := by
      intro i
      have h := eLpMeanNormOn_two_le_ofReal_sqrt hU0 (hg i).aestronglyMeasurable
        (G := fun x => euclideanSq (g x)) hsq_int
        (Eventually.of_forall fun x => sq_apply_le_vecNormSq (g x) i)
      refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans ?_
      rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
      exact le_rfl
    unfold h10TestNorm
    calc V * (PDE.eLpMeanNormOn U 2 v.toH1Function.toFun).toReal +
          ∑ i : Fin d, (PDE.eLpMeanNormOn U 2 (fun x => v.toH1Function.grad x i)).toReal
        ≤ V * (Real.sqrt (P * R ^ 2) * G) + ∑ _i : Fin d, G :=
          add_le_add (mul_le_mul_of_nonneg_left hu2 hV) (Finset.sum_le_sum fun i _ => hgi i)
      _ = K * G := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hKdef]
          ring
  -- the tested equation
  have hflux_eq : ∫ x in U, PDE.vecDot (PDE.matVecMul (A x) (g x)) (g x) =
      (∫ x in U, f x * v.toH1Function x) -
        ∫ x in U, PDE.vecDot (F x) (v.toH1Function.grad x) := hid
  have hmain : volume.real U * G ^ 2 ≤ volume.real U * (H * (K * G)) := by
    calc volume.real U * G ^ 2
        ≤ ∫ x in U, PDE.vecDot (PDE.matVecMul (A x) (g x)) (g x) := hlow
      _ ≤ |(∫ x in U, f x * v.toH1Function x) -
            ∫ x in U, PDE.vecDot (F x) (v.toH1Function.grad x)| := by
          rw [hflux_eq]
          exact le_abs_self _
      _ ≤ volume.real U * (H * h10TestNorm U v) := hpair
      _ ≤ volume.real U * (H * (K * G)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hT hH0) measureReal_nonneg
  have hGle : G ≤ K * H := by
    have h2 : G ^ 2 ≤ H * (K * G) := le_of_mul_le_mul_left hmain hUreal
    rcases hG0.eq_or_lt with hG | hG
    · rw [← hG]
      exact mul_nonneg hK.le hH0
    · nlinarith [h2, hG]
  rw [hHeq, ← ENNReal.ofReal_mul hK.le]
  exact ENNReal.ofReal_le_ofReal hGle

/-- **Lemma C.8, the energy estimate (C.17), for the fields of Chapter 10**: the statement of
`lemma_C_8_energy` for `a : GeneralCoefficientField d Λ`. -/
theorem lemma_C_8_energy_general {Λ : ℝ} (hΛ : 1 ≤ Λ) {U : Set (Vec d)} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (hU0 : volume U ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : GeneralCoefficientField d Λ) (u : Vec d → ℝ) (g : Vec d → Vec d)
      (f : Vec d → ℝ) (F : Vec d → Vec d), H01 U u g →
      MemLp f 2 (volume.restrict U) →
      (∀ i, MemLp (fun x => F x i) 2 (volume.restrict U)) →
      HasWeakDivergence U (fun x => (a x).mulVec (g x) + F x) (fun x => -f x) →
      ENNReal.ofReal (vectorRms volume U g) ≤
        ENNReal.ofReal C * negativeSobolevOneNorm 2 U f F := by
  obtain ⟨C, hC, h⟩ := energy_estimate_of_matrixField hΛ hUo hUb hU0
  exact ⟨C, hC, fun a u g f F => h a.field a.aestronglyMeasurable a.elliptic u g f F⟩

end QSH
