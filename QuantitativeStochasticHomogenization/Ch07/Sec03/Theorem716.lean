import QuantitativeStochasticHomogenization.Ch07.Sec03.Statements
import QuantitativeStochasticHomogenization.Ch07.Sec03.ScaleComparison
import QuantitativeStochasticHomogenization.Ch07.Sec03.LocalTwoScaleBounds
import QuantitativeStochasticHomogenization.Ch07.Sec02.TheoremGlobal
import QuantitativeStochasticHomogenization.Ch07.Sec01.Theorem71Deterministic
import QuantitativeStochasticHomogenization.Ch07.Sec01.Lemma76Approx
import QuantitativeStochasticHomogenization.Ch07.Sec01.Lemma76Setup
import QuantitativeStochasticHomogenization.Ch07.Sec01.CoarsenedMaximal
import QuantitativeStochasticHomogenization.Ch06.Sec03.Estimate656
import QuantitativeStochasticHomogenization.Ch06.Sec03.Estimate652
import QuantitativeStochasticHomogenization.Ch06.Sec03.BoundaryLayerSolution
import QuantitativeStochasticHomogenization.Ch06.Sec02.Theorem64
import QuantitativeStochasticHomogenization.Ch01.Sec05.TwoScaleIdentity

/-!
# Section 7.3: Theorem 7.16 from Proposition 7.17 and Lemma 7.18

Armstrong-Kuusi-Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 7, Section 7.3, the proof of Theorem 7.16.

`theorem_7_16_of_proposition_7_17_lemma_7_18` is `theorem_7_16_statement`, assuming
`proposition_7_17_statement` and `lemma_7_18_statement`. With `v^ε` the boundary layer solution
(`exists_boundaryLayerSolution`, (7.53)), `T_ε` the test function of (6.41) with weak gradient `DT`,
`z^ε = u^ε - w^ε + v^ε ∈ H¹₀(U)` and `a^ε = a(·/ε)` (`rescaledCoefficientField`):

* (7.55): `a^ε ∇z^ε + F^ε` is weakly divergence free in `U` (the equations of `u^ε`, `v^ε` and the
  identity (6.27) of Lemma 6.7); (7.54): `a^ε ∇(v^ε - T_ε) + a^ε DT` is weakly divergence free;
* (7.56), (7.57): the global Theorem 7.7 (`theorem_7_7_global`) for `z^ε` and `v^ε - T_ε`;
* the energy bounds `∫_U |∇z^ε|² ≤ ∫_U |F^ε|²` and `∫_U |∇(v^ε - T_ε)|² ≤ Λ² ∫_U |DT|²` (testing
  the equations with the solutions);
* (7.58'), (7.59'), (7.60') in the printed grouping with the two energy terms kept (ROUTE DEVIATION,
  erratum 7.16-(7.58)-(7.59), see `exists_maximal_le_t716`): (7.58') from (7.56) and the energy
  bound; (7.59') for `∇v^ε = ∇(v^ε - T_ε) + DT` from (7.57), the energy bound and `ζ_ρ ∗ f ≤ C M_ρ f`;
  (7.60') by the split `∇(u^ε - w^ε) = ∇z^ε - ∇v^ε`;
* then the passage from the scale `ρ ≥ ε` to the scale `ε`, with norms on `U`
  (`exists_scaleComparison_of_isLipschitzDomain`), for all four terms;
* Proposition 7.17 on `V = U` (its corrector norms on `U + B_1` are at most those on `U + B_2`)
  and Lemma 7.18.

Theorem 7.7 needs `F^ε ∈ L²(U)`. When the right side of (7.41) is finite, the bound (6.35) on
`U + B_1` with the exponent `q` (`eLpNorm_twoScaleFlux_le_twoScaleXOn`) gives `F^ε ∈ L²(U + B_1)`:
the corrector norm with exponent `q` on `U + B_1` is finite when the one with exponent `p'` on
`U + B_2` is (finitely many lattice points, larger exponent). The square integrability on `U + B_1`
also gives `ζ_ε ∗ (1_U |F^ε|²) ≤ ζ_ε ∗ |F^ε|²` on `U`.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Measurability and square integrability -/

private theorem aesm_vec_iff_t716 {μ : Measure (Vec d)} {v : Vec d → Vec d} :
    AEStronglyMeasurable v μ ↔ ∀ i, AEStronglyMeasurable (fun x => v x i) μ := by
  rw [aestronglyMeasurable_iff_aemeasurable, aemeasurable_pi_iff]
  simp only [aestronglyMeasurable_iff_aemeasurable]

private theorem aesm_mulVec_t716 {μ : Measure (Vec d)} {A : Vec d → Mat d} {v : Vec d → Vec d}
    (hA : ∀ i j, AEStronglyMeasurable (fun x => A x i j) μ) (hv : AEStronglyMeasurable v μ) :
    AEStronglyMeasurable (fun x => (A x).mulVec (v x)) μ := by
  refine aesm_vec_iff_t716.2 fun i => ?_
  have e : (fun x => (A x).mulVec (v x) i) = fun x => ∑ j, A x i j * v x j := by
    funext x
    simp [Matrix.mulVec, dotProduct]
  rw [e]
  exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ =>
    (hA i j).mul (aesm_vec_iff_t716.1 hv j)

/-- The flux `b h` of an `L²(U)` field `h` is in `L²(U)`. -/
private theorem memLp_coefficient_mulVec_t716 {Λ : ℝ} (b : CoefficientField d Λ)
    {U : Set (Vec d)} {h : Vec d → Vec d} (hh : MemLp h 2 (volume.restrict U)) :
    MemLp (fun x => (b x).mulVec (h x)) 2 (volume.restrict U) := by
  have hmeasv : AEStronglyMeasurable (fun x => (b x).mulVec (h x)) (volume.restrict U) :=
    aesm_mulVec_t716 (fun i j => (b.locally_integrable i j).aestronglyMeasurable.restrict)
      hh.aestronglyMeasurable
  refine memLp_pi_iff.mpr fun i => ?_
  have hmeas := aesm_vec_iff_t716.1 hmeasv i
  have hg : MemLp (fun x => |Λ| * ∑ j, ‖h x j‖) 2 (volume.restrict U) :=
    (memLp_finsetSum Finset.univ fun j _ => (hh.eval j).norm).const_mul |Λ|
  refine hg.of_le hmeas (Filter.Eventually.of_forall fun x => ?_)
  have hn : 0 ≤ |Λ| * ∑ j, ‖h x j‖ :=
    mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun j _ => norm_nonneg _)
  rw [Real.norm_of_nonneg hn, Real.norm_eq_abs]
  have e1 := abs_coord_le_euclideanNorm ((b x).mulVec (h x)) i
  have e2 : euclideanNorm ((b x).mulVec (h x)) ≤ |Λ| * euclideanNorm (h x) := by
    rw [euclideanNorm, euclideanNorm, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt (euclideanSq_coefficient_mulVec_le_sq b x (h x))
  have e3 := euclideanNorm_le_sum_abs_apply (h x)
  simp only [Real.norm_eq_abs]
  calc |(b x).mulVec (h x) i| ≤ euclideanNorm ((b x).mulVec (h x)) := e1
    _ ≤ |Λ| * euclideanNorm (h x) := e2
    _ ≤ |Λ| * ∑ j, |h x j| := mul_le_mul_of_nonneg_left e3 (abs_nonneg _)

private theorem aesm_indicatorSqNorm_t716 {U : Set (Vec d)} (hUm : MeasurableSet U)
    {G : Vec d → Vec d} (hG : MemLp G 2 (volume.restrict U)) :
    AEStronglyMeasurable (indicatorSqNorm U G) volume :=
  (aestronglyMeasurable_indicator_iff hUm).2 (integrable_euclideanSq_of_memLp hG).aestronglyMeasurable

/-! ## The energy bound and the normalized `L²` norm -/

/-- **The energy bound**: if `z ∈ H¹₀(U)` has weak gradient `h`, `F ∈ L²(U)` and `b h + F` is
weakly divergence free in `U`, then `∫_U |h|² ≤ ∫_U |F|²`. -/
private theorem lintegral_sq_le_of_pairing_t716 {Λ : ℝ} (b : CoefficientField d Λ)
    {U : Set (Vec d)} {z : Vec d → ℝ} {h F : Vec d → Vec d} (hz : H01 U z h)
    (hF : MemLp F 2 (volume.restrict U))
    (hdiv : HasWeakDivergence U (fun x => (b x).mulVec (h x) + F x) (fun _ => 0)) :
    ∫⁻ x in U, ENNReal.ofReal (euclideanSq (h x)) ≤
      ∫⁻ x in U, ENNReal.ofReal (euclideanSq (F x)) := by
  have hh : MemLp h 2 (volume.restrict U) := hz.2.1
  have hAh := memLp_coefficient_mulVec_t716 b hh
  have hpair : ∫ x in U, dot ((b x).mulVec (h x) + F x) (h x) = 0 :=
    HasWeakDivergence.setIntegral_dot_eq_zero_of_H01 (hAh.add hF) hdiv hz
  have i1 := integrable_dot_of_memLp_two hAh hh
  have i2 := integrable_dot_of_memLp_two hF hh
  have hSh := integrable_euclideanSq_of_memLp hh
  have hSF := integrable_euclideanSq_of_memLp hF
  have hsplit : ∫ x in U, dot ((b x).mulVec (h x) + F x) (h x) =
      (∫ x in U, dot ((b x).mulVec (h x)) (h x)) + ∫ x in U, dot (F x) (h x) := by
    rw [← integral_add i1 i2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  have p1 : ∀ x, euclideanSq (h x) ≤ dot ((b x).mulVec (h x)) (h x) := fun x => by
    have hc : dot ((b x).mulVec (h x)) (h x) = dot (h x) ((b x).mulVec (h x)) :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hc]
    exact (b.elliptic x (h x)).1
  have p2 : ∀ x, -dot (F x) (h x) ≤ 1 / 2 * euclideanSq (h x) + 1 / 2 * euclideanSq (F x) :=
    fun x => by
      have hs := Finset.sum_le_sum (s := Finset.univ)
        (fun i _ => (show -(F x i * h x i) ≤ 1 / 2 * (h x i * h x i) + 1 / 2 * (F x i * F x i) by
          nlinarith [sq_nonneg (F x i + h x i)]))
      simp only [dot, euclideanSq]
      simpa only [Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] using hs
  have c1 : ∫ x in U, euclideanSq (h x) ≤ ∫ x in U, dot ((b x).mulVec (h x)) (h x) :=
    integral_mono hSh i1 p1
  have c2 : ∫ x in U, -dot (F x) (h x) ≤
      ∫ x in U, (1 / 2 * euclideanSq (h x) + 1 / 2 * euclideanSq (F x)) :=
    integral_mono i2.neg ((hSh.const_mul _).add (hSF.const_mul _)) p2
  rw [integral_neg, integral_add (hSh.const_mul _) (hSF.const_mul _), integral_const_mul,
    integral_const_mul] at c2
  have hST : ∫ x in U, euclideanSq (h x) ≤ ∫ x in U, euclideanSq (F x) := by linarith
  rw [← ofReal_integral_eq_lintegral_ofReal hSh
      (Filter.Eventually.of_forall fun x => euclideanSq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hSF
      (Filter.Eventually.of_forall fun x => euclideanSq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hST

/-- `‖|g|‖²_{L̲²(U)} = |U|⁻¹ ∫_U |g|²`. -/
private theorem eLpMeanNormOn_sq_t716 {U : Set (Vec d)} {g : Vec d → Vec d}
    (hg : MemLp g 2 (volume.restrict U)) :
    PDE.eLpMeanNormOn U 2 (fun x => euclideanNorm (g x)) ^ 2 =
      (volume U)⁻¹ * ∫⁻ x in U, ENNReal.ofReal (euclideanSq (g x)) := by
  rw [eLpMeanNormOn_two_eq_lintegral (memLp_euclideanNorm_of_memLp_two hg).aestronglyMeasurable]
  have e : (1 : ℝ) / 2 * ((2 : ℕ) : ℝ) = 1 := by norm_num
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, e, ENNReal.rpow_one]
  congr 1
  refine lintegral_congr fun x => ?_
  have hn : 0 ≤ euclideanNorm (g x) := Real.sqrt_nonneg _
  rw [Real.enorm_of_nonneg hn, ENNReal.ofReal_rpow_of_nonneg hn (by norm_num), Real.rpow_two]
  exact congrArg ENNReal.ofReal (Real.sq_sqrt (euclideanSq_nonneg _))

/-! ## Sublinearity of the maximal function and of the normalized norm -/

private theorem euclideanSq_add_le_t716 (a b : Vec d) :
    euclideanSq (a + b) ≤ 2 * (euclideanSq a + euclideanSq b) := by
  unfold euclideanSq dot
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (a i - b i)]

private theorem euclideanSq_sub_le_t716 (a b : Vec d) :
    euclideanSq (a - b) ≤ 2 * (euclideanSq a + euclideanSq b) := by
  unfold euclideanSq dot
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Pi.sub_apply]
  nlinarith [sq_nonneg (a i + b i)]

private theorem coarsenedMaximalFunction_le_two_t716 (δ : Vec d → ℝ) {f f₁ f₂ : Vec d → ℝ}
    (h₁ : AEMeasurable f₁ volume) (hf : ∀ y, ‖f y‖ₑ ≤ 2 * (‖f₁ y‖ₑ + ‖f₂ y‖ₑ)) (x : Vec d) :
    coarsenedMaximalFunction δ f x ≤
      2 * (coarsenedMaximalFunction δ f₁ x + coarsenedMaximalFunction δ f₂ x) := by
  refine iSup₂_le fun r hr => ?_
  have hint : ∫⁻ y in ball x r, ‖f y‖ₑ ≤
      2 * ((∫⁻ y in ball x r, ‖f₁ y‖ₑ) + ∫⁻ y in ball x r, ‖f₂ y‖ₑ) := by
    calc ∫⁻ y in ball x r, ‖f y‖ₑ
        ≤ ∫⁻ y in ball x r, 2 * (‖f₁ y‖ₑ + ‖f₂ y‖ₑ) := lintegral_mono hf
      _ = _ := by
        rw [lintegral_const_mul' _ _ (by norm_num),
          lintegral_add_left' (f := fun y => ‖f₁ y‖ₑ) h₁.enorm.restrict]
  have a₁ := average_ball_le_coarsenedMaximalFunction δ f₁ x hr.1 hr.2
  have a₂ := average_ball_le_coarsenedMaximalFunction δ f₂ x hr.1 hr.2
  calc (volume (ball x r))⁻¹ * ∫⁻ y in ball x r, ‖f y‖ₑ
      ≤ (volume (ball x r))⁻¹ * (2 * ((∫⁻ y in ball x r, ‖f₁ y‖ₑ) +
        ∫⁻ y in ball x r, ‖f₂ y‖ₑ)) := mul_le_mul' le_rfl hint
    _ = 2 * ((volume (ball x r))⁻¹ * (∫⁻ y in ball x r, ‖f₁ y‖ₑ) +
        (volume (ball x r))⁻¹ * ∫⁻ y in ball x r, ‖f₂ y‖ₑ) := by ring
    _ ≤ _ := mul_le_mul' le_rfl (add_le_add a₁ a₂)

private theorem normalizedLqNorm_add_le_t716 {U : Set (Vec d)} {s : ℝ} (hs : 1 ≤ s)
    {h k : Vec d → ℝ≥0∞} (hh : AEMeasurable h (volume.restrict U))
    (hk : AEMeasurable k (volume.restrict U)) :
    normalizedLqNorm U s (fun x => h x + k x) ≤ normalizedLqNorm U s h + normalizedLqNorm U s k := by
  have hs0 : (0 : ℝ) ≤ 1 / s := one_div_nonneg.2 (by linarith)
  unfold normalizedLqNorm
  rw [ENNReal.mul_rpow_of_nonneg _ _ hs0, ENNReal.mul_rpow_of_nonneg _ _ hs0,
    ENNReal.mul_rpow_of_nonneg _ _ hs0, ← mul_add]
  exact mul_le_mul' le_rfl (ENNReal.lintegral_Lp_add_le hh hk hs)

/-- The splitting of a maximal function: if `|G|² ≤ 2(|G₁|² + |G₂|²)` pointwise, then
`‖M_ρ(1_U|G|²)‖_{L̲^s(U)} ≤ 2(‖M_ρ(1_U|G₁|²)‖_{L̲^s(U)} + ‖M_ρ(1_U|G₂|²)‖_{L̲^s(U)})`. -/
private theorem normalizedLqNorm_maximal_split_t716 {U : Set (Vec d)} (hUm : MeasurableSet U)
    {ρ : Vec d → ℝ} (hcont : Continuous ρ) {s : ℝ} (hs1 : 1 ≤ s) {G G₁ G₂ : Vec d → Vec d}
    (hG₁ : MemLp G₁ 2 (volume.restrict U))
    (hG : ∀ y, euclideanSq (G y) ≤ 2 * (euclideanSq (G₁ y) + euclideanSq (G₂ y))) :
    normalizedLqNorm U s (coarsenedMaximalFunction ρ (indicatorSqNorm U G)) ≤
      2 * (normalizedLqNorm U s (coarsenedMaximalFunction ρ (indicatorSqNorm U G₁)) +
        normalizedLqNorm U s (coarsenedMaximalFunction ρ (indicatorSqNorm U G₂))) := by
  have hs0 : 0 < s := by linarith
  have hpt : ∀ y, ‖indicatorSqNorm U G y‖ₑ ≤
      2 * (‖indicatorSqNorm U G₁ y‖ₑ + ‖indicatorSqNorm U G₂ y‖ₑ) := by
    intro y
    have h1 := indicatorSqNorm_nonneg U G₁ y
    have h2 := indicatorSqNorm_nonneg U G₂ y
    have hreal : indicatorSqNorm U G y ≤
        2 * (indicatorSqNorm U G₁ y + indicatorSqNorm U G₂ y) := by
      unfold indicatorSqNorm
      by_cases hy : y ∈ U
      · simp only [Set.indicator_of_mem hy]
        exact hG y
      · simp only [Set.indicator_of_notMem hy]
        norm_num
    calc ‖indicatorSqNorm U G y‖ₑ = ENNReal.ofReal (indicatorSqNorm U G y) :=
          Real.enorm_of_nonneg (indicatorSqNorm_nonneg U G y)
      _ ≤ ENNReal.ofReal (2 * (indicatorSqNorm U G₁ y + indicatorSqNorm U G₂ y)) :=
          ENNReal.ofReal_le_ofReal hreal
      _ = _ := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add h1 h2, Real.enorm_of_nonneg h1,
            Real.enorm_of_nonneg h2, ENNReal.ofReal_ofNat]
  have hM := coarsenedMaximalFunction_le_two_t716 ρ
    (aesm_indicatorSqNorm_t716 hUm hG₁).aemeasurable hpt
  have hmeas : ∀ f : Vec d → ℝ, AEMeasurable (coarsenedMaximalFunction ρ f) (volume.restrict U) :=
    fun f => (measurable_coarsenedMaximalFunction hcont f).aemeasurable
  refine (normalizedLqNorm_mono hs0 hM).trans ?_
  rw [normalizedLqNorm_const_mul hs0 (by norm_num)]
  exact mul_le_mul' le_rfl (normalizedLqNorm_add_le_t716 hs1 (hmeas _) (hmeas _))

/-! ## Mollification -/

private theorem mollifierConv_nonneg_t716 {ε : ℝ} (hε : 0 < ε) {f : Vec d → ℝ}
    (hf : ∀ y, 0 ≤ f y) (x : Vec d) : 0 ≤ mollifierConv ε f x :=
  integral_nonneg fun y => mul_nonneg (scaledMollifier_nonneg hε _) (hf y)

private theorem mollifierConv_le_t716 {ε : ℝ} (hε : 0 < ε) {f g : Vec d → ℝ}
    (hf : ∀ y, 0 ≤ f y) (hfg : ∀ y, f y ≤ g y) (x : Vec d) (hg : IntegrableOn g (ball x ε)) :
    mollifierConv ε f x ≤ mollifierConv ε g x :=
  integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun y => mul_nonneg (scaledMollifier_nonneg hε _) (hf y))
    (integrable_scaledMollifier_sub_mul hε hg)
    (Filter.Eventually.of_forall fun y => mul_le_mul_of_nonneg_left (hfg y)
      (scaledMollifier_nonneg hε _))

/-! ## Lattice norms on bounded sets -/

private theorem finite_latticePoints_t716 {ε : ℝ} (hε : 0 < ε) {W : Set (Vec d)}
    (hW : Bornology.IsBounded W) : {n : LatticeIndex d | ε • latticeShift n ∈ W}.Finite := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Vec d)).1 hW
  refine (Set.Finite.pi (t := fun _ : Fin d => Set.Icc (-⌈R / ε⌉) ⌈R / ε⌉)
    fun _ => Set.finite_Icc _ _).subset fun n hn => Set.mem_univ_pi.2 fun i => ?_
  have h1 : ‖ε • latticeShift n‖ ≤ R := mem_closedBall_zero_iff.1 (hR hn)
  have h2 : |ε * (n i : ℝ)| ≤ R := by
    have := (norm_le_pi_norm (ε • latticeShift n) i).trans h1
    simpa [latticeShift, Real.norm_eq_abs] using this
  rw [abs_mul, abs_of_pos hε] at h2
  have h3 : |(n i : ℝ)| ≤ R / ε := by
    rw [le_div_iff₀ hε]
    linarith
  have h4 : R / ε ≤ ((⌈R / ε⌉ : ℤ) : ℝ) := Int.le_ceil _
  have h5 := neg_abs_le (n i : ℝ)
  have h6 := le_abs_self (n i : ℝ)
  constructor
  · have : -((⌈R / ε⌉ : ℤ) : ℝ) ≤ (n i : ℝ) := by linarith
    exact_mod_cast this
  · have : (n i : ℝ) ≤ ((⌈R / ε⌉ : ℤ) : ℝ) := by linarith
    exact_mod_cast this

/-- A family of lattice norms bounded with the exponent `m'` on a bounded set is bounded with any
smaller exponent `m` on a subset (finitely many lattice points). -/
private theorem iSup_latticeLqNorm_ne_top_t716 {ε : ℝ} (hε : 0 < ε) {V W : Set (Vec d)}
    (hVW : V ⊆ W) (hW : Bornology.IsBounded W) {m m' : ℝ} (hm : 0 < m) (hmm : m ≤ m')
    {ι : Type*} (A : ι → Vec d → ℝ≥0∞) (h : ⨆ e, latticeLqNorm ε W m' (A e) ≠ ⊤) :
    ⨆ e, latticeLqNorm ε V m (A e) ≠ ⊤ := by
  have hm' : 0 < m' := hm.trans_le hmm
  have hc0 : ENNReal.ofReal (ε ^ d) ≠ 0 := (ENNReal.ofReal_pos.2 (pow_pos hε d)).ne'
  have hct : ENNReal.ofReal (ε ^ d) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hBt : ((ENNReal.ofReal (ε ^ d))⁻¹ * (⨆ e, latticeLqNorm ε W m' (A e)) ^ m') ^ (1 / m') ≠
      ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (one_div_pos.2 hm').le
      (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hc0) (ENNReal.rpow_ne_top_of_nonneg hm'.le h))
  have hpt : ∀ e (n : LatticeIndex d), ε • latticeShift n ∈ W → A e (ε • latticeShift n) ≤
      ((ENNReal.ofReal (ε ^ d))⁻¹ * (⨆ e, latticeLqNorm ε W m' (A e)) ^ m') ^ (1 / m') := by
    intro e n hn
    have hL : latticeLqNorm ε W m' (A e) ≤ ⨆ e, latticeLqNorm ε W m' (A e) :=
      le_iSup (fun e => latticeLqNorm ε W m' (A e)) e
    have hL' : ENNReal.ofReal (ε ^ d) * ∑' z : {n : LatticeIndex d // ε • latticeShift n ∈ W},
        A e (ε • latticeShift z.1) ^ m' = latticeLqNorm ε W m' (A e) ^ m' := by
      unfold latticeLqNorm
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hm'.ne', ENNReal.rpow_one]
    have hT : ∑' z : {n : LatticeIndex d // ε • latticeShift n ∈ W},
        A e (ε • latticeShift z.1) ^ m' ≤
          (ENNReal.ofReal (ε ^ d))⁻¹ * (⨆ e, latticeLqNorm ε W m' (A e)) ^ m' := by
      calc ∑' z : {n : LatticeIndex d // ε • latticeShift n ∈ W}, A e (ε • latticeShift z.1) ^ m'
          = (ENNReal.ofReal (ε ^ d))⁻¹ * (ENNReal.ofReal (ε ^ d) *
            ∑' z : {n : LatticeIndex d // ε • latticeShift n ∈ W},
              A e (ε • latticeShift z.1) ^ m') := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hct, one_mul]
        _ ≤ _ := by
            rw [hL']
            exact mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hL hm'.le)
    have hle : A e (ε • latticeShift n) ^ m' ≤
        (ENNReal.ofReal (ε ^ d))⁻¹ * (⨆ e, latticeLqNorm ε W m' (A e)) ^ m' :=
      (ENNReal.le_tsum (f := fun z : {n : LatticeIndex d // ε • latticeShift n ∈ W} =>
        A e (ε • latticeShift z.1) ^ m') ⟨n, hn⟩).trans hT
    calc A e (ε • latticeShift n) = (A e (ε • latticeShift n) ^ m') ^ (1 / m') := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hm'.ne', ENNReal.rpow_one]
      _ ≤ _ := ENNReal.rpow_le_rpow hle (one_div_pos.2 hm').le
  have hfin := (finite_latticePoints_t716 (d := d) hε hW).subset
    (t := {n : LatticeIndex d | ε • latticeShift n ∈ V}) fun n hn => hVW hn
  have _ : Finite {n : LatticeIndex d // ε • latticeShift n ∈ V} := hfin.to_subtype
  let _ : Fintype {n : LatticeIndex d // ε • latticeShift n ∈ V} := Fintype.ofFinite _
  refine ne_top_of_le_ne_top (b := (ENNReal.ofReal (ε ^ d) *
    ((Fintype.card {n : LatticeIndex d // ε • latticeShift n ∈ V} : ℝ≥0∞) *
      (((ENNReal.ofReal (ε ^ d))⁻¹ * (⨆ e, latticeLqNorm ε W m' (A e)) ^ m') ^ (1 / m')) ^ m)) ^
        (1 / m)) ?_ (iSup_le fun e => ?_)
  · exact ENNReal.rpow_ne_top_of_nonneg (one_div_pos.2 hm).le (ENNReal.mul_ne_top hct
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.rpow_ne_top_of_nonneg hm.le hBt)))
  · unfold latticeLqNorm
    refine ENNReal.rpow_le_rpow (mul_le_mul' le_rfl ?_) (one_div_pos.2 hm).le
    rw [tsum_fintype]
    calc ∑ z : {n : LatticeIndex d // ε • latticeShift n ∈ V}, A e (ε • latticeShift z.1) ^ m
        ≤ ∑ _z : {n : LatticeIndex d // ε • latticeShift n ∈ V},
          (((ENNReal.ofReal (ε ^ d))⁻¹ * (⨆ e, latticeLqNorm ε W m' (A e)) ^ m') ^ (1 / m')) ^ m :=
          Finset.sum_le_sum fun z _ => ENNReal.rpow_le_rpow (hpt e z.1 (hVW z.2)) hm.le
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          rfl

private theorem isBounded_cubeThickening_t716 {ε : ℝ} (hε : 0 < ε) {W : Set (Vec d)}
    (hW : Bornology.IsBounded W) : Bornology.IsBounded (cubeThickening W ε) := by
  refine (hW.thickening (δ := ε)).subset fun x hx => ?_
  obtain ⟨y, hy, hxy⟩ := hx
  refine Metric.mem_thickening_iff.2 ⟨y, hy, (dist_pi_lt_iff hε).2 fun i => ?_⟩
  rw [Real.dist_eq]
  have := (show ∀ i, |x i - y i| < ε / 2 from hxy) i
  linarith

/-- The corrector norm with a smaller exponent on a subset is finite if the one with the larger
exponent on a bounded set is. -/
private theorem twoScaleXOn_ne_top_t716 {ε : ℝ} (hε : 0 < ε) {V W : Set (Vec d)} (hVW : V ⊆ W)
    (hW : Bornology.IsBounded W) {p q : ℝ≥0∞} (hq : 0 < dualExponent q)
    (hqp : dualExponent q ≤ dualExponent p) (φ : Vec d → Vec d → ℝ) (S : Vec d → Vec d → Mat d)
    (h : twoScaleXOn W ε p φ S ≠ ⊤) : twoScaleXOn V ε q φ S ≠ ⊤ :=
  iSup_latticeLqNorm_ne_top_t716 hε (cubeThickening_mono_set hVW)
    (isBounded_cubeThickening_t716 hε hW) hq hqp _ h

private theorem twoScaleXOn_mono_t716 {V W : Set (Vec d)} (hVW : V ⊆ W) (ε : ℝ) {p : ℝ≥0∞}
    (hp : 0 ≤ dualExponent p) (φ : Vec d → Vec d → ℝ) (S : Vec d → Vec d → Mat d) :
    twoScaleXOn V ε p φ S ≤ twoScaleXOn W ε p φ S := by
  unfold twoScaleXOn
  refine iSup_mono fun e => ?_
  unfold latticeLqNorm
  refine ENNReal.rpow_le_rpow (mul_le_mul' le_rfl ?_) (one_div_nonneg.2 hp)
  exact ENNReal.tsum_mono_subtype (fun n : LatticeIndex d =>
    (cubeMeanL2Matrix ε (rescaledFluxCorrector ε (S e.1)) (ε • latticeShift n) +
      cubeMeanL2 ε (rescaledCorrector ε (φ e.1)) (ε • latticeShift n)) ^ dualExponent p)
    (s := {n | ε • latticeShift n ∈ cubeThickening V ε})
    (t := {n | ε • latticeShift n ∈ cubeThickening W ε}) fun n hn => cubeThickening_mono_set hVW hn

/-- For `2 < p` and `p < q`: `0 < dualExponent q ≤ dualExponent p'`, `p' = lpTwoScaleExponent p q`
(`2q/(q-2) ≤ pq/(q-p)`). -/
private theorem dualExponent_le_t716 {p : ℝ} (hp : 2 < p) {q : ℝ≥0∞}
    (hq : ENNReal.ofReal p < q) :
    0 < dualExponent q ∧ dualExponent q ≤ dualExponent (lpTwoScaleExponent p q) := by
  rw [dualExponent_lpTwoScaleExponent hp hq]
  have hp0 : 0 < p := by linarith
  unfold dualExponent
  split_ifs with htop
  · rw [htop, ENNReal.toReal_top, div_zero, sub_zero, one_div, inv_inv]
    exact ⟨two_pos, hp.le⟩
  · have hqp : p < q.toReal := (ENNReal.ofReal_lt_iff_lt_toReal hp0.le htop).1 hq
    have hq0 : 0 < q.toReal := by linarith
    refine ⟨div_pos (by linarith) (by linarith), ?_⟩
    rw [div_sub_div _ _ hp0.ne' hq0.ne', inv_div, one_mul, mul_one,
      div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.2 hp.le) (sq_nonneg q.toReal)]

/-! ## The core estimate: (7.56)-(7.60) -/

/-- ROUTE DEVIATION (erratum 7.16-(7.58)-(7.59)): AKM 18614-18650. The print derives (7.58) and
(7.59) by "combining" (7.56), (7.57), the energy bounds and the passage from `ζ_{εX(·/ε)}` to `ζ_ε`;
this needs `‖F^ε‖²_{L²(U)} ≤ C ‖ζ_{εX(·/ε)} ∗ 1_U |F^ε|²‖_{L^{p/2}(U)}` and
`‖∇T^ε‖²_{L²(U)} ≤ C ‖M_{εX(·/ε)} |∇T^ε|²‖_{L^{p/2}(U)}`, which fail when `εX ≫ diam U` (for
`ρ ≡ R ≥ diam U` the ratio grows like `R^d`). Replacement (lc-coord ruling, 8 Dec): the two energy
terms are kept in the printed grouping,
* (7.58'): `‖M_ρ|∇z|²‖ ≤ C (‖F‖²_{L̲²(U)} + ‖ζ_ρ ∗ 1_U|F|²‖)` ((7.56) and the energy bound);
* (7.59'): `‖M_ρ|∇v^ε|²‖ ≤ C (‖DT‖²_{L̲²(U)} + ‖M_ρ(1_U|DT|²)‖)` ((7.57), the energy bound,
  `ζ_ρ ∗ f ≤ C M_ρ f` and `∇v^ε = ∇(v^ε - T_ε) + DT`);
* (7.60'): the split `∇(u^ε - w^ε) = ∇z - ∇v^ε` with (7.58') and (7.59');

and all four terms are sent to the scale `ε` at the end (`exists_scaleComparison_of_isLipschitzDomain`:
its first conjunct for `M_ρ(1_U|DT|²)`, its second for `ζ_ρ ∗ 1_U|F|²`, its third for the two energy
terms), as needed by Proposition 7.17 and Lemma 7.18.

Here `z ∈ H¹₀(U)` (gradient `gz`) solves `-∇·(b ∇z) = ∇·F` in `U`, `v ∈ H¹₀(U)` (gradient `hv`, the
book's `v^ε - T_ε`) solves `-∇·(b ∇v) = ∇·(b DT)` in `U` and `gw = gz - hv - DT`; then
`‖M_ρ(1_U |gw|²)‖_{L̲^{p/2}(U)}` is at most
`κ (‖ζ_ε ∗ 1_U|F|²‖_{L^{p/2}(U)} + ‖ζ_ε ∗ 1_U|DT|²‖_{L^{p/2}(U)})`.

Difference of form (lc-chk3, 8 Dec, ra01 item 1): AKM 18593-18613 applies "the global Calderón–Zygmund
estimate, Theorem 7.7" to (7.55) and (7.54), a global form printed nowhere (the printed (7.29) is local); Theorem
7.7 is cited in its global deterministic form, as quoted at 18593 (`theorem_7_7_global`, scale `ρ`), twice, in the
printed order, giving (7.56) and (7.57). -/
private theorem exists_maximal_le_t716 {Λ CL p : ℝ} (hd : 1 ≤ d) (hΛ : 1 ≤ Λ) (hCL : 0 < CL)
    (hp : 2 < p) {U : Set (Vec d)} (hUl : IsLipschitzDomain U) (hUb : Bornology.IsBounded U) :
    ∃ κ : ℝ≥0∞, κ ≠ ⊤ ∧ ∀ (b : CoefficientField d Λ) (ρ : Vec d → ℝ) (ε : ℝ), 0 < ε → ε ≤ 2 →
      (∀ x, ε ≤ ρ x) → (∀ x y, |ρ x - ρ y| ≤ 2 * euclideanNorm (x - y)) →
      LipschitzEstimateAbove b.field ρ CL → BoundaryLipschitzEstimateAbove b.field U ρ CL →
      ∀ (z v : Vec d → ℝ) (gz hv DT F gw : Vec d → Vec d), H01 U z gz → H01 U v hv →
      MemLp F 2 (volume.restrict U) → MemLp DT 2 (volume.restrict U) →
      HasWeakDivergence U (fun x => (b x).mulVec (gz x) + F x) (fun _ => 0) →
      HasWeakDivergence U (fun x => (b x).mulVec (hv x) + (b x).mulVec (DT x)) (fun _ => 0) →
      (∀ x, gw x = gz x - hv x - DT x) →
      normalizedLqNorm U (p / 2) (coarsenedMaximalFunction ρ (indicatorSqNorm U gw)) ≤
        κ * (eLpNorm (mollifierConv ε (indicatorSqNorm U F)) (ENNReal.ofReal (p / 2))
            (volume.restrict U) +
          eLpNorm (mollifierConv ε (indicatorSqNorm U DT)) (ENNReal.ofReal (p / 2))
            (volume.restrict U)) := by
  have hUo : IsOpen U := hUl.1
  have hUm : MeasurableSet U := hUo.measurableSet
  obtain ⟨C₇, -, h77⟩ := theorem_7_7_global d Λ CL p U hd hΛ hCL hp hUl hUb
  obtain ⟨CM, -, hζM⟩ := exists_ofReal_variableMollifierConv_le_coarsenedMaximalFunction (d := d)
  obtain ⟨Cs, -, hsc⟩ := exists_scaleComparison_of_isLipschitzDomain hUl hUb hp
  refine ⟨4 * ENNReal.ofReal C₇ * ENNReal.ofReal Cs + (4 * ENNReal.ofReal C₇ *
    ENNReal.ofReal (Λ ^ 2) * ENNReal.ofReal Cs + 4 * ENNReal.ofReal C₇ * ENNReal.ofReal (Λ ^ 2) *
      ENNReal.ofReal CM * ENNReal.ofReal Cs + 4 * ENNReal.ofReal Cs), by finiteness, ?_⟩
  intro b ρ ε hε hε2 hρε hρL hLip hBLip z v gz hv DT F gw hz hvH hF2 hDT2 hdz hdv hgw
  have hs0 : 0 < p / 2 := by linarith
  have hs1 : 1 ≤ p / 2 := by linarith
  have hcont := continuous_of_lipschitz_two hρL
  have hρpos : ∀ x, 0 < ρ x := fun x => hε.trans_le (hρε x)
  have hG2 : MemLp (fun x => (b x).mulVec (DT x)) 2 (volume.restrict U) :=
    memLp_coefficient_mulVec_t716 b hDT2
  -- the two applications of Theorem 7.7, (7.56) and (7.57)
  have hMz := h77 b ρ hρpos hρL hLip hBLip z gz F
    ⟨⟨hz.1, hz.2.1, hz.2.2.1⟩, fun i => hF2.eval i, hdz⟩ hz
  have hMv := h77 b ρ hρpos hρL hLip hBLip v hv (fun x => (b x).mulVec (DT x))
    ⟨⟨hvH.1, hvH.2.1, hvH.2.2.1⟩, fun i => hG2.eval i, hdv⟩ hvH
  -- the energy bounds, from testing (7.55) and (7.54)
  have hEz : PDE.eLpMeanNormOn U 2 (fun x => euclideanNorm (gz x)) ^ 2 ≤
      (volume U)⁻¹ * ∫⁻ x in U, ENNReal.ofReal (euclideanSq (F x)) := by
    rw [eLpMeanNormOn_sq_t716 hz.2.1]
    exact mul_le_mul' le_rfl (lintegral_sq_le_of_pairing_t716 b hz hF2 hdz)
  have hEv : PDE.eLpMeanNormOn U 2 (fun x => euclideanNorm (hv x)) ^ 2 ≤
      ENNReal.ofReal (Λ ^ 2) *
        ((volume U)⁻¹ * ∫⁻ x in U, ENNReal.ofReal (euclideanSq (DT x))) := by
    rw [eLpMeanNormOn_sq_t716 hvH.2.1]
    calc (volume U)⁻¹ * ∫⁻ x in U, ENNReal.ofReal (euclideanSq (hv x))
        ≤ (volume U)⁻¹ * ∫⁻ x in U, ENNReal.ofReal (euclideanSq ((b x).mulVec (DT x))) :=
          mul_le_mul' le_rfl (lintegral_sq_le_of_pairing_t716 b hvH hG2 hdv)
      _ ≤ (volume U)⁻¹ * ∫⁻ x in U, ENNReal.ofReal (Λ ^ 2) * ENNReal.ofReal (euclideanSq (DT x)) := by
          refine mul_le_mul' le_rfl (lintegral_mono fun x => ?_)
          rw [← ENNReal.ofReal_mul (sq_nonneg Λ)]
          exact ENNReal.ofReal_le_ofReal (euclideanSq_coefficient_mulVec_le_sq b x (DT x))
      _ = _ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          ring
  -- (7.58'): the energy term of (7.56) is kept
  have h758 : normalizedLqNorm U (p / 2) (coarsenedMaximalFunction ρ (indicatorSqNorm U gz)) ≤
      ENNReal.ofReal C₇ * (((volume U)⁻¹ * ∫⁻ x in U, ENNReal.ofReal (euclideanSq (F x))) +
        normalizedLqNorm U (p / 2)
          (fun x => ENNReal.ofReal (variableMollifierConv ρ (indicatorSqNorm U F) x))) :=
    hMz.trans (mul_le_mul' le_rfl (add_le_add hEz le_rfl))
  -- the mollified term of (7.57): `ζ_ρ ∗ 1_U |b DT|² ≤ Λ² ζ_ρ ∗ 1_U |DT|² ≤ Λ² C M_ρ(1_U |DT|²)`
  have hDTi : Integrable (indicatorSqNorm U DT) :=
    IntegrableOn.integrable_indicator (integrable_euclideanSq_of_memLp hDT2) hUm
  have hptG : ∀ y, indicatorSqNorm U (fun x => (b x).mulVec (DT x)) y ≤
      Λ ^ 2 * indicatorSqNorm U DT y := fun y => by
    unfold indicatorSqNorm
    by_cases hy : y ∈ U
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
      exact euclideanSq_coefficient_mulVec_le_sq b y (DT y)
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, mul_zero]
  have hGT : ∀ x, variableMollifierConv ρ (indicatorSqNorm U fun y => (b y).mulVec (DT y)) x ≤
      Λ ^ 2 * variableMollifierConv ρ (indicatorSqNorm U DT) x := by
    intro x
    unfold variableMollifierConv
    calc _ ≤ mollifierConv (ρ x) (fun y => Λ ^ 2 * indicatorSqNorm U DT y) x :=
          mollifierConv_le_t716 (hρpos x) (indicatorSqNorm_nonneg U _) hptG x
            (hDTi.const_mul (Λ ^ 2)).integrableOn
      _ = _ := by
          unfold mollifierConv
          rw [← integral_const_mul]
          congr 1
          funext y
          ring
  have hζT : normalizedLqNorm U (p / 2) (fun x => ENNReal.ofReal (variableMollifierConv ρ
      (indicatorSqNorm U fun y => (b y).mulVec (DT y)) x)) ≤
      ENNReal.ofReal (Λ ^ 2) * (ENNReal.ofReal CM *
        normalizedLqNorm U (p / 2) (coarsenedMaximalFunction ρ (indicatorSqNorm U DT))) := by
    refine (normalizedLqNorm_mono hs0 fun x => ?_).trans_eq (by
      rw [normalizedLqNorm_const_mul hs0 ENNReal.ofReal_ne_top,
        normalizedLqNorm_const_mul hs0 ENNReal.ofReal_ne_top])
    calc ENNReal.ofReal (variableMollifierConv ρ
          (indicatorSqNorm U fun y => (b y).mulVec (DT y)) x)
        ≤ ENNReal.ofReal (Λ ^ 2 * variableMollifierConv ρ (indicatorSqNorm U DT) x) :=
          ENNReal.ofReal_le_ofReal (hGT x)
      _ = ENNReal.ofReal (Λ ^ 2) * ENNReal.ofReal (variableMollifierConv ρ (indicatorSqNorm U DT) x) :=
          ENNReal.ofReal_mul (sq_nonneg Λ)
      _ ≤ ENNReal.ofReal (Λ ^ 2) * (ENNReal.ofReal CM *
          coarsenedMaximalFunction ρ (indicatorSqNorm U DT) x) :=
          mul_le_mul' le_rfl (hζM ρ _ (indicatorSqNorm_nonneg U DT) x (hρpos x))
  -- (7.59'): `∇v^ε = ∇(v^ε - T_ε) + DT`, the energy term of (7.57) is kept
  have h757 : normalizedLqNorm U (p / 2) (coarsenedMaximalFunction ρ (indicatorSqNorm U hv)) ≤
      ENNReal.ofReal C₇ * (ENNReal.ofReal (Λ ^ 2) *
        ((volume U)⁻¹ * ∫⁻ x in U, ENNReal.ofReal (euclideanSq (DT x))) +
        ENNReal.ofReal (Λ ^ 2) * (ENNReal.ofReal CM *
          normalizedLqNorm U (p / 2) (coarsenedMaximalFunction ρ (indicatorSqNorm U DT)))) :=
    hMv.trans (mul_le_mul' le_rfl (add_le_add hEv hζT))
  have h759 : normalizedLqNorm U (p / 2)
      (coarsenedMaximalFunction ρ (indicatorSqNorm U fun x => hv x + DT x)) ≤
      2 * (ENNReal.ofReal C₇ * (ENNReal.ofReal (Λ ^ 2) *
        ((volume U)⁻¹ * ∫⁻ x in U, ENNReal.ofReal (euclideanSq (DT x))) +
        ENNReal.ofReal (Λ ^ 2) * (ENNReal.ofReal CM *
          normalizedLqNorm U (p / 2) (coarsenedMaximalFunction ρ (indicatorSqNorm U DT)))) +
        normalizedLqNorm U (p / 2) (coarsenedMaximalFunction ρ (indicatorSqNorm U DT))) :=
    (normalizedLqNorm_maximal_split_t716 hUm hcont hs1 hvH.2.1
      fun y => euclideanSq_add_le_t716 (hv y) (DT y)).trans
      (mul_le_mul' le_rfl (add_le_add h757 le_rfl))
  -- (7.60'): `∇(u^ε - w^ε) = ∇z - ∇v^ε`
  have h760 : normalizedLqNorm U (p / 2) (coarsenedMaximalFunction ρ (indicatorSqNorm U gw)) ≤
      2 * (ENNReal.ofReal C₇ * (((volume U)⁻¹ * ∫⁻ x in U, ENNReal.ofReal (euclideanSq (F x))) +
        normalizedLqNorm U (p / 2)
          (fun x => ENNReal.ofReal (variableMollifierConv ρ (indicatorSqNorm U F) x))) +
      2 * (ENNReal.ofReal C₇ * (ENNReal.ofReal (Λ ^ 2) *
        ((volume U)⁻¹ * ∫⁻ x in U, ENNReal.ofReal (euclideanSq (DT x))) +
        ENNReal.ofReal (Λ ^ 2) * (ENNReal.ofReal CM *
          normalizedLqNorm U (p / 2) (coarsenedMaximalFunction ρ (indicatorSqNorm U DT)))) +
        normalizedLqNorm U (p / 2) (coarsenedMaximalFunction ρ (indicatorSqNorm U DT)))) :=
    (normalizedLqNorm_maximal_split_t716 (G₂ := fun x => hv x + DT x) hUm hcont hs1 hz.2.1
      fun y => by
        rw [hgw y, sub_sub]
        exact euclideanSq_sub_le_t716 (gz y) (hv y + DT y)).trans
      (mul_le_mul' le_rfl (add_le_add h758 h759))
  -- the passage to the scale `ε` (the scale comparison), then the algebra
  have hscF := hsc ε hε hε2 ρ (fun x => euclideanSq (F x)) (fun x _ => hρε x)
    (fun y _ => euclideanSq_nonneg _) (integrable_euclideanSq_of_memLp hF2)
  have hscT := hsc ε hε hε2 ρ (fun x => euclideanSq (DT x)) (fun x _ => hρε x)
    (fun y _ => euclideanSq_nonneg _) (integrable_euclideanSq_of_memLp hDT2)
  have hEF : (volume U)⁻¹ * ∫⁻ x in U, ENNReal.ofReal (euclideanSq (F x)) ≤
      ENNReal.ofReal Cs * eLpNorm (mollifierConv ε (indicatorSqNorm U F))
        (ENNReal.ofReal (p / 2)) (volume.restrict U) := hscF.2.2
  have hZF : normalizedLqNorm U (p / 2)
      (fun x => ENNReal.ofReal (variableMollifierConv ρ (indicatorSqNorm U F) x)) ≤
      ENNReal.ofReal Cs * eLpNorm (mollifierConv ε (indicatorSqNorm U F))
        (ENNReal.ofReal (p / 2)) (volume.restrict U) := hscF.2.1
  have hET : (volume U)⁻¹ * ∫⁻ x in U, ENNReal.ofReal (euclideanSq (DT x)) ≤
      ENNReal.ofReal Cs * eLpNorm (mollifierConv ε (indicatorSqNorm U DT))
        (ENNReal.ofReal (p / 2)) (volume.restrict U) := hscT.2.2
  have hMT : normalizedLqNorm U (p / 2) (coarsenedMaximalFunction ρ (indicatorSqNorm U DT)) ≤
      ENNReal.ofReal Cs * eLpNorm (mollifierConv ε (indicatorSqNorm U DT))
        (ENNReal.ofReal (p / 2)) (volume.restrict U) := hscT.1
  refine h760.trans ?_
  generalize (volume U)⁻¹ * ∫⁻ x in U, ENNReal.ofReal (euclideanSq (F x)) = EF at hEF ⊢
  generalize normalizedLqNorm U (p / 2)
    (fun x => ENNReal.ofReal (variableMollifierConv ρ (indicatorSqNorm U F) x)) = ZF at hZF ⊢
  generalize (volume U)⁻¹ * ∫⁻ x in U, ENNReal.ofReal (euclideanSq (DT x)) = ET at hET ⊢
  generalize normalizedLqNorm U (p / 2)
    (coarsenedMaximalFunction ρ (indicatorSqNorm U DT)) = MT at hMT ⊢
  generalize eLpNorm (mollifierConv ε (indicatorSqNorm U F)) (ENNReal.ofReal (p / 2))
    (volume.restrict U) = P at hEF hZF ⊢
  generalize eLpNorm (mollifierConv ε (indicatorSqNorm U DT)) (ENNReal.ofReal (p / 2))
    (volume.restrict U) = PT at hET hMT ⊢
  generalize ENNReal.ofReal C₇ = c7
  generalize ENNReal.ofReal Cs = cs at hEF hZF hET hMT ⊢
  generalize ENNReal.ofReal (Λ ^ 2) = l
  generalize ENNReal.ofReal CM = cm
  calc 2 * (c7 * (EF + ZF) + 2 * (c7 * (l * ET + l * (cm * MT)) + MT))
      ≤ 2 * (c7 * (cs * P + cs * P) + 2 * (c7 * (l * (cs * PT) + l * (cm * (cs * PT))) +
        cs * PT)) := by gcongr
    _ = 4 * c7 * cs * P + (4 * c7 * l * cs + 4 * c7 * l * cm * cs + 4 * cs) * PT := by ring
    _ ≤ (4 * c7 * cs + (4 * c7 * l * cs + 4 * c7 * l * cm * cs + 4 * cs)) * P +
        (4 * c7 * cs + (4 * c7 * l * cs + 4 * c7 * l * cm * cs + 4 * cs)) * PT :=
        add_le_add (mul_le_mul' le_self_add le_rfl) (mul_le_mul' le_add_self le_rfl)
    _ = _ := (mul_add _ _ _).symm

/-! ## The final algebra -/

private theorem final_le_t716 {κ L P P' PT X1 X2 Z N : ℝ≥0∞} {C₁ C₂ e : ℝ} (hκ : κ ≠ ⊤)
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hL : L ≤ κ * (P + PT)) (hPP : P ≤ P')
    (h17 : P' ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (C₁ * e) * (1 + X1) * N)
    (h18 : PT ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal C₂ * Z * N) (hX : X1 ≤ X2) :
    L ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal ((Real.sqrt κ.toReal + 1) * (C₁ + C₂)) *
      (ENNReal.ofReal e * (1 + X2) + Z) * N := by
  have h12 : (0 : ℝ) < 1 / 2 := by norm_num
  have hsq : κ ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (Real.sqrt κ.toReal + 1) := by
    calc κ ^ (1 / 2 : ℝ) = ENNReal.ofReal (Real.sqrt κ.toReal) := by
          rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg h12.le,
            ENNReal.ofReal_toReal hκ]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)
  calc L ^ (1 / 2 : ℝ) ≤ (κ * (P + PT)) ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow hL h12.le
    _ = κ ^ (1 / 2 : ℝ) * (P + PT) ^ (1 / 2 : ℝ) := ENNReal.mul_rpow_of_nonneg _ _ h12.le
    _ ≤ ENNReal.ofReal (Real.sqrt κ.toReal + 1) * (P' ^ (1 / 2 : ℝ) + PT ^ (1 / 2 : ℝ)) :=
        mul_le_mul' hsq ((ENNReal.rpow_add_le_add_rpow P PT h12.le (by norm_num)).trans
          (add_le_add (ENNReal.rpow_le_rpow hPP h12.le) le_rfl))
    _ ≤ ENNReal.ofReal (Real.sqrt κ.toReal + 1) *
        (ENNReal.ofReal (C₁ + C₂) * (ENNReal.ofReal e * (1 + X2)) * N +
          ENNReal.ofReal (C₁ + C₂) * Z * N) := by
        refine mul_le_mul' le_rfl (add_le_add (h17.trans ?_) (h18.trans ?_))
        · rw [ENNReal.ofReal_mul hC₁.le, mul_assoc (ENNReal.ofReal C₁)]
          exact mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith))
            (mul_le_mul' le_rfl (add_le_add le_rfl hX))) le_rfl
        · exact mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl) le_rfl
    _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity)]
        ring

/-! ## Theorem 7.16 -/

/-- **Theorem 7.16** (7.41) from Proposition 7.17 and Lemma 7.18: the boundary layer solution
`v^ε`, the equations (7.54)-(7.55), the global Theorem 7.7 for `u^ε - w^ε + v^ε` and `v^ε - T_ε`,
the energy bounds, (7.58')-(7.60') (erratum 7.16-(7.58)-(7.59)), the passage to the scale `ε` on
`U`, then Proposition 7.17 on `U` and Lemma 7.18.

Difference of form (lc-chk3, 8 Dec, ra01 item 3): AKM 18651-18652 "apply Proposition 7.17 and Lemma 7.18",
where the printed Proposition 7.17 bounds `‖|F^ε|² ∗ ζ_ε‖_{L^{p/2}(B_2)}` and (7.60) needs the norm on `U`; the
approved Proposition 7.17 (any bounded open `V`) is applied with `V = U` in place of the printed `B_2`, after
`ζ_ε ∗ 1_U|F|² ≤ ζ_ε ∗ |F|²` on `U` (`hPP`) and `X(U + B_1) ≤ X(U + B_2)` (`hX`). -/
theorem theorem_7_16_of_proposition_7_17_lemma_7_18 (h717 : proposition_7_17_statement)
    (h718 : lemma_7_18_statement) : theorem_7_16_statement := by
  intro d Λ CL α γ p q hd hΛ hCL hα hα1 hp hpq hγ0 hγq hγα U hUl hUb
  have hUo : IsOpen U := hUl.1
  have hUm : MeasurableSet U := hUo.measurableSet
  have hp0 : 0 < p := by linarith
  have h2p : (2 : ℝ≥0∞) < ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_ofNat 2]
    exact (ENNReal.ofReal_lt_ofReal_iff hp0).2 hp
  have hq2 : (2 : ℝ≥0∞) < q := h2p.trans hpq
  obtain ⟨hm0, hmm⟩ := dualExponent_le_t716 hp hpq
  obtain ⟨C₁, hC₁, h17⟩ := h717 d Λ α p q hd hα hα1 hp hpq U hUo hUb
  obtain ⟨C₂, hC₂, h18⟩ := h718 d p α γ q hd hp hpq hα hα1 hγ0 hγq hγα U hUl hUb
  obtain ⟨κ, hκt, hcore⟩ := exists_maximal_le_t716 (by omega) hΛ hCL hp hUl hUb
  obtain ⟨Cq, -, hflux⟩ := eLpNorm_twoScaleFlux_le_twoScaleXOn Λ α q hd hα hα1 hq2
    (Metric.thickening 1 U) Metric.isOpen_thickening hUb.thickening
  refine ⟨(Real.sqrt κ.toReal + 1) * (C₁ + C₂), by positivity, ?_⟩
  intro a aBar hsym hell D ε hε hε2 ρ hρε hρL hLip hBLip u Du D2u hW hW2 uε gε hH1 hdiv1 Dw hDw
  unfold lpDirichletTwoScaleY
  have hu : IsH1Loc u Du := hW.isH1Loc hq2.le
  have hu1 : HasWeakGradient U u Du := hW.2.2.mono (Set.subset_univ U)
  have hεα : 0 < ε ^ α := Real.rpow_pos_of_pos hε α
  -- the boundary layer solution `v^ε` and the test function `T_ε`
  obtain ⟨hwu2, hDw2⟩ := memLp_twoScaleExpansion_sub_of_isBounded D hε hu hUo hUb hDw
  have hDw2' : MemLp (fun x => Dw x - Du x) 2 (volume.restrict U) := memLp_pi_iff.mpr hDw2
  have hG : H1 U (fun x => twoScaleExpansion ε u Du D.φ x - u x) (fun x => Dw x - Du x) :=
    ⟨hwu2, hDw2', hasWeakGradient_sub hDw hu1⟩
  obtain ⟨vε, gv, hH, -, hdivv⟩ := exists_boundaryLayerSolution hΛ a hε hUo hUb hG
  obtain ⟨DT, hDTu⟩ : ∃ DT, HasWeakGradient Set.univ (boundaryLayerTest U ε u Du D.φ) DT :=
    ⟨_, hasWeakGradient_boundaryLayerTest_of_isW1p hUm D hε hε2 hq2.le hW⟩
  have hDT : HasWeakGradient U (boundaryLayerTest U ε u Du D.φ) DT :=
    hDTu.mono (Set.subset_univ U)
  have hTH := h01_boundaryLayerTest_sub hUo hUb hε hε2 hu1 hDw hwu2 hDw2 hDT
  have hvT : H01 U (fun x => vε x - boundaryLayerTest U ε u Du D.φ x) (fun x => gv x - DT x) :=
    (hH.sub hTH).congr (fun x => by ring) fun x => by
      funext i
      simp only [Pi.sub_apply]
      ring
  have hz : H01 U (fun x => (uε x - u x) + 1 * (vε x - (twoScaleExpansion ε u Du D.φ x - u x)))
      (fun x => gε x + gv x - Dw x) :=
    (hH1.add_smul hH 1).congr (fun _ => rfl) fun x => by
      funext i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, one_mul]
      ring
  have hDT2 : MemLp DT 2 (volume.restrict U) := by
    refine (hTH.2.1.add hDw2').ae_eq (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply, sub_add_cancel]
  -- Lemma 7.18
  have hB18 := h18 Λ a aBar D ε hε hε2 u Du D2u hW hW2 DT hDT
  -- the flux `F^ε`
  obtain ⟨F, hF⟩ : ∃ F, F = twoScaleFlux a aBar ε u Du D.φ D.S := ⟨_, rfl⟩
  have hexp := hasWeakDivergence_twoScale_explicit D hε hu
  have hB17 := h17 a aBar hsym hell D ε hε hε2 u Du D2u hW hW2
  have hFL := hflux a aBar hsym hell D ε hε hε2 u Du D2u hW hW2
  rw [← hF] at hexp hB17 hFL
  have hEm : AEStronglyMeasurable (twoScaleExpansionGradient ε Du D.φ D.Dφ) volume :=
    aesm_vec_iff_t716.2 fun i => (locallyIntegrableOn_univ.1
      ((hasWeakGradient_twoScaleExpansion D hε hu) i).2.1).aestronglyMeasurable
  have hDum : AEStronglyMeasurable Du volume :=
    aesm_vec_iff_t716.2 fun i => (locallyIntegrableOn_univ.1 (hW.2.2 i).2.1).aestronglyMeasurable
  have hAent : ∀ i j, AEStronglyMeasurable (fun x => a (ε⁻¹ • x) i j) volume := fun i j =>
    ((rescaledCoefficientField a hε.ne').locally_integrable i j).aestronglyMeasurable
  have hFm : ∀ i, AEStronglyMeasurable (fun x => F x i) volume := by
    intro i
    have hR := (locallyIntegrableOn_univ.1 (hexp.1 i)).aestronglyMeasurable
    have hA := aesm_vec_iff_t716.1 (aesm_mulVec_t716 hAent hEm) i
    have hB := aesm_vec_iff_t716.1
      (aesm_mulVec_t716 (A := fun _ => aBar) (fun _ _ => aestronglyMeasurable_const) hDum) i
    have e : (fun x => F x i) = fun x =>
        (a (ε⁻¹ • x)).mulVec (twoScaleExpansionGradient ε Du D.φ D.Dφ x) i -
          aBar.mulVec (Du x) i - ((a (ε⁻¹ • x)).mulVec
            (twoScaleExpansionGradient ε Du D.φ D.Dφ x) - aBar.mulVec (Du x) - F x) i := by
      funext x
      simp only [Pi.sub_apply]
      ring
    rw [e]
    exact (hA.sub hB).sub hR
  -- the trivial case: the right side is infinite
  by_cases htop : ENNReal.ofReal ((Real.sqrt κ.toReal + 1) * (C₁ + C₂)) *
      (ENNReal.ofReal (ε ^ α) * (1 + twoScaleXOn (Metric.thickening 2 U) ε
        (lpTwoScaleExponent p q) D.φ D.S) + lpBoundaryLayerZ U ε p q α γ D.φ D.Dφ) *
      sobolevOnePlusNorm α q u Du D2u = ⊤
  · rw [htop]
    exact le_top
  -- `F^ε ∈ L²(U + B_1)`
  have hcpos : ENNReal.ofReal ((Real.sqrt κ.toReal + 1) * (C₁ + C₂)) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hY0 : ENNReal.ofReal (ε ^ α) * (1 + twoScaleXOn (Metric.thickening 2 U) ε
      (lpTwoScaleExponent p q) D.φ D.S) + lpBoundaryLayerZ U ε p q α γ D.φ D.Dφ ≠ 0 :=
    (lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.2 hεα).ne' (by simp)) le_self_add).ne'
  have hFfin : ENNReal.ofReal (Cq * ε ^ α) *
      (1 + twoScaleXOn (Metric.thickening 1 U) ε q D.φ D.S) *
        sobolevOnePlusNorm α q u Du D2u ≠ ⊤ := by
    by_cases hN0 : sobolevOnePlusNorm α q u Du D2u = 0
    · rw [hN0, mul_zero]
      exact ENNReal.zero_ne_top
    have hYt : ENNReal.ofReal (ε ^ α) * (1 + twoScaleXOn (Metric.thickening 2 U) ε
        (lpTwoScaleExponent p q) D.φ D.S) + lpBoundaryLayerZ U ε p q α γ D.φ D.Dφ ≠ ⊤ := by
      intro hY
      apply htop
      rw [hY, ENNReal.mul_top hcpos, ENNReal.top_mul hN0]
    have hNt : sobolevOnePlusNorm α q u Du D2u ≠ ⊤ := by
      intro hN
      apply htop
      rw [hN, ENNReal.mul_top (mul_ne_zero hcpos hY0)]
    have hX2t : twoScaleXOn (Metric.thickening 2 U) ε (lpTwoScaleExponent p q) D.φ D.S ≠ ⊤ := by
      intro hX
      apply hYt
      rw [hX, add_top, ENNReal.mul_top (ENNReal.ofReal_pos.2 hεα).ne', top_add]
    have hXq := twoScaleXOn_ne_top_t716 hε (Metric.thickening_mono (by norm_num : (1 : ℝ) ≤ 2) U)
      hUb.thickening hm0 hmm D.φ D.S hX2t
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hXq⟩)) hNt
  have hF2' : MemLp F 2 (volume.restrict (Metric.thickening 1 U)) :=
    memLp_two_of_eLpNorm_euclideanNorm_lt_top (fun i => (hFm i).restrict)
      (lt_of_le_of_lt hFL (lt_top_iff_ne_top.2 hFfin))
  have hUU' : U ⊆ Metric.thickening 1 U := Metric.self_subset_thickening one_pos U
  have hF2 : MemLp F 2 (volume.restrict U) := hF2'.mono_measure (Measure.restrict_mono hUU' le_rfl)
  -- (7.55): `a^ε ∇z^ε + F^ε` is weakly divergence free in `U`
  have hae : Dw =ᵐ[volume.restrict U] twoScaleExpansionGradient ε Du D.φ D.Dφ :=
    hasWeakGradient_ae_eq_of_isOpen hUo hDw (hasWeakGradient_twoScaleExpansion D hε hu).mono_univ
  have hA3 : HasWeakDivergence U (fun x => (a (ε⁻¹ • x)).mulVec (Dw x) - aBar.mulVec (Du x) -
      F x) (fun _ => 0) := by
    refine (hexp.mono_univ (U := U)).congr_ae_restrict hUo ?_
    filter_upwards [hae] with x hx
    rw [hx]
  have hsum := hasWeakDivergence_add (hasWeakDivergence_add hdiv1 hdivv)
    (hasWeakDivergence_const_smul hA3 (-1))
  simp only [add_zero, mul_zero] at hsum
  have hdivz : HasWeakDivergence U (fun x => (a (ε⁻¹ • x)).mulVec (gε x + gv x - Dw x) +
      F x) (fun _ => 0) := by
    refine hsum.congr_ae_restrict hUo (Filter.Eventually.of_forall fun x => ?_)
    funext i
    simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  -- (7.54): `a^ε ∇(v^ε - T_ε) + a^ε DT` is weakly divergence free in `U`
  have hdivvT : HasWeakDivergence U (fun x => (a (ε⁻¹ • x)).mulVec (gv x - DT x) +
      (a (ε⁻¹ • x)).mulVec (DT x)) (fun _ => 0) :=
    hdivv.congr_ae_restrict hUo (Filter.Eventually.of_forall fun x => by
      rw [Matrix.mulVec_sub, sub_add_cancel])
  -- (7.56)-(7.60)
  have hL := hcore (rescaledCoefficientField a hε.ne') ρ ε hε (by linarith) hρε hρL hLip hBLip _ _
    _ _ DT F (fun x => gε x - Dw x) hz hvT hF2 hDT2 hdivz hdivvT (fun x => by abel)
  -- `ζ_ε ∗ (1_U |F^ε|²) ≤ ζ_ε ∗ |F^ε|²` on `U`
  have hFint : IntegrableOn (fun x => euclideanSq (F x)) (Metric.thickening 1 U) :=
    integrable_euclideanSq_of_memLp hF2'
  have hPP : eLpNorm (mollifierConv ε (indicatorSqNorm U F)) (ENNReal.ofReal (p / 2))
      (volume.restrict U) ≤ eLpNorm (mollifierConv ε fun x => euclideanSq (F x))
        (ENNReal.ofReal (p / 2)) (volume.restrict U) := by
    refine eLpNorm_mono_ae (aestronglyMeasurable_mollifierConv_of_aestronglyMeasurable
      (aesm_indicatorSqNorm_t716 hUm hF2)).restrict
      ((ae_restrict_iff' hUm).2 (Filter.Eventually.of_forall fun x hx => ?_))
    have hball : ball x ε ⊆ Metric.thickening 1 U := fun y hy => by
      refine Metric.mem_thickening_iff.2 ⟨x, hx, ?_⟩
      have hn : ‖y - x‖ ≤ euclideanNorm (y - x) :=
        (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => by
          rw [Real.norm_eq_abs]
          exact abs_coord_le_euclideanNorm (y - x) i
      have hy' : euclideanNorm (y - x) < ε := hy
      rw [dist_eq_norm]
      linarith
    have hle : ∀ y, indicatorSqNorm U F y ≤ euclideanSq (F y) := fun y => by
      unfold indicatorSqNorm
      by_cases hy : y ∈ U
      · rw [Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem hy]
        exact euclideanSq_nonneg _
    have h1 := mollifierConv_le_t716 hε (indicatorSqNorm_nonneg U F) hle x
      (hFint.mono_set hball)
    have h0 := mollifierConv_nonneg_t716 hε (indicatorSqNorm_nonneg U F) x
    rw [Real.norm_of_nonneg h0, Real.norm_of_nonneg (h0.trans h1)]
    exact h1
  have hX : twoScaleXOn (Metric.thickening 1 U) ε (lpTwoScaleExponent p q) D.φ D.S ≤
      twoScaleXOn (Metric.thickening 2 U) ε (lpTwoScaleExponent p q) D.φ D.S :=
    twoScaleXOn_mono_t716 (Metric.thickening_mono (by norm_num : (1 : ℝ) ≤ 2) U) ε (hm0.le.trans hmm) D.φ D.S
  exact final_le_t716 hκt hC₁ hC₂ hL hPP hB17 hB18 hX

end QSH
