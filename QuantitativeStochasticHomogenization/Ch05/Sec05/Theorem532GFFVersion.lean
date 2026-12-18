import QuantitativeStochasticHomogenization.Ch05.Sec05.CorrectorGFFCovariance
import QuantitativeStochasticHomogenization.Ch05.Sec05.Theorem532Versions
import QuantitativeStochasticHomogenization.Ch05.Sec02.Proposition521SobolevOne
import QuantitativeStochasticHomogenization.AppB.DefinitionB4Agreement
import QuantitativeStochasticHomogenization.AppB.PropositionB13
import QuantitativeStochasticHomogenization.Ch11.Sec05.BallLipschitzDomain

/-!
# Transfer of the gradient GFF version

A gradient GFF with covariance `Lₑᵀ K Lₑ` supplies the law of the corrector
limit. Its finite test laws determine the version on the given noise space
once the model is realized in `H^{-γ}_loc`.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Distributions

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-- The scalar coordinate tests of a compactly supported smooth vector field. -/
def testVecNoiseTests (G : TestVecField d) (i : Fin d) : WhiteNoise.NoiseTest d :=
  WhiteNoise.noiseTestOf (fun x => G x i) (contDiff_pi.1 G.contDiff i)
    (G.hasCompactSupport.comp_left (g := fun v : Vec d => v i) rfl)

/-- A sample acts linearly on smooth compactly supported vector fields. -/
def vecSampleTestPairing (w : WhiteNoise.VecNoiseSample d) : TestVecField d →ₗ[ℝ] ℝ where
  toFun G := WhiteNoise.vecPairing w (testVecNoiseTests G)
  map_add' G H := by
    have h (i : Fin d) :
        testVecNoiseTests (G + H) i = testVecNoiseTests G i + testVecNoiseTests H i :=
      TestFunction.ext fun _ => rfl
    simp [WhiteNoise.vecPairing, h, Finset.sum_add_distrib]
  map_smul' c G := by
    have h (i : Fin d) : testVecNoiseTests (c • G) i = c • testVecNoiseTests G i :=
      TestFunction.ext fun _ => rfl
    simp [WhiteNoise.vecPairing, h, Finset.mul_sum]

private theorem testVecNoiseTests_weakTestVecField {U : Set (Vec d)}
    (i : Fin d) (g : PDE.WeakTestFunction U) :
    testVecNoiseTests (weakTestVecField i g) =
      Pi.single i (WhiteNoise.noiseTestOf g.toFun g.contDiff g.hasCompactSupport) := by
  funext j
  apply TestFunction.ext
  intro x
  by_cases h : j = i
  · subst j
    rw [Pi.single_eq_same]
    change g x * (Pi.single i 1 : Vec d) i = g x
    simp
  · rw [Pi.single_eq_of_ne h]
    change g x * (Pi.single i 1 : Vec d) j = 0
    simp [Pi.single_eq_of_ne h]

private theorem negSobolevBallNorm_vecSampleTestPairing_ne_top
    {α : ℝ≥0} {γ : ℝ} {w : WhiteNoise.VecNoiseSample d} {R : ℕ} {M : ℝ}
    (hM : ∀ f : Fin d → WhiteNoise.NoiseTest d,
      (∀ i, tsupport (f i : Vec d → ℝ) ⊆ ball 0 ((R : ℝ) + 1)) →
      WhiteNoise.vecSmoothSobolevOneNorm α f ≤ 1 → |WhiteNoise.vecPairing w f| ≤ M)
    {C : ℝ} (hC : 0 < C)
    (hcomp : ∀ g : PDE.WeakTestFunction (ball (0 : Vec d) ((R : ℝ) + 1)),
      sobolevTestNormOn γ 2 (ball (0 : Vec d) ((R : ℝ) + 1)) g.toFun ≤ 1 →
      WhiteNoise.smoothSobolevOneNorm α
        (WhiteNoise.noiseTestOf g.toFun g.contDiff g.hasCompactSupport) ≤ ENNReal.ofReal C) :
    negSobolevBallNorm γ ((R : ℝ) + 1) (vecSampleTestPairing w) ≠ ⊤ := by
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal (C * M)) ENNReal.ofReal_ne_top ?_
  refine iSup_le fun i => iSup_le fun ⟨g, hg⟩ => ?_
  rw [conjExponent_two_eq_two] at hg
  let ψ := WhiteNoise.noiseTestOf g.toFun g.contDiff g.hasCompactSupport
  have hψ : tsupport (ψ : Vec d → ℝ) ⊆ ball 0 ((R : ℝ) + 1) := g.tsupport_subset
  have hψ' : tsupport ((C⁻¹ • ψ : WhiteNoise.NoiseTest d) : Vec d → ℝ) ⊆
      ball 0 ((R : ℝ) + 1) :=
    (tsupport_smul_subset_right (fun _ => C⁻¹) (ψ : Vec d → ℝ)).trans hψ
  have hn : WhiteNoise.smoothSobolevOneNorm α (C⁻¹ • ψ) ≤ 1 := by
    rw [WhiteNoise.smoothSobolevOneNorm_smul, Real.enorm_eq_ofReal_abs,
      abs_of_pos (inv_pos.2 hC)]
    refine (mul_le_mul' le_rfl (hcomp g hg)).trans_eq ?_
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hC.le), inv_mul_cancel₀ hC.ne', ENNReal.ofReal_one]
  have h := WhiteNoise.abs_eval_component_le_of_vecBound hM i (C⁻¹ • ψ) hψ' hn
  rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hC)] at h
  change ENNReal.ofReal |WhiteNoise.vecPairing w (testVecNoiseTests (weakTestVecField i g))| ≤ _
  rw [testVecNoiseTests_weakTestVecField, WhiteNoise.vecPairing_single]
  exact ENNReal.ofReal_le_ofReal (by
    change |w i ψ| ≤ C * M
    calc |w i ψ| = C * (C⁻¹ * |w i ψ|) := by
          rw [← mul_assoc, mul_inv_cancel₀ hC.ne', one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left h hC.le)

/-- The every-ball estimate of Proposition 5.21 gives an `H^{-γ}_loc` model once the
scalar Sobolev comparison on each ball is supplied. -/
theorem exists_hMinusLoc_model_of_test_norm (hd : 0 < d) {γ : ℝ} (hγ : 0 ≤ γ)
    {a Q : Mat d} (hsym : a.IsSymm) (ha : ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (a.mulVec ξ))
    (hQ : Q.PosSemidef) {μ : Measure (WhiteNoise.VecNoiseSample d)}
    (hμ : WhiteNoise.IsGradientGFFLaw a Q μ) {α : ℝ≥0} (hα : (d : ℝ) / 2 < (α : ℝ))
    (hcomp : ∀ R : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ g : PDE.WeakTestFunction (ball (0 : Vec d) ((R : ℝ) + 1)),
        sobolevTestNormOn γ 2 (ball (0 : Vec d) ((R : ℝ) + 1)) g.toFun ≤ 1 →
        WhiteNoise.smoothSobolevOneNorm α
          (WhiteNoise.noiseTestOf g.toFun g.contDiff g.hasCompactSupport) ≤ ENNReal.ofReal C) :
    ∃ Y : WhiteNoise.VecNoiseSample d → HMinusLoc γ d, AEMeasurable Y μ ∧
      ∀ᵐ w ∂μ, ∀ G : TestVecField d,
        (Y w).1 G = WhiteNoise.vecPairing w (testVecNoiseTests G) := by
  classical
  let E : Set (WhiteNoise.VecNoiseSample d) := {w | ∀ R : ℕ, negSobolevBallNorm γ ((R : ℝ) + 1) (vecSampleTestPairing w) ≠ ⊤}
  have hE : ∀ᵐ w ∂μ, w ∈ E := by
    filter_upwards [WhiteNoise.IsGradientGFFLaw.ae_forall_ball_bound hd hsym ha hQ hμ α hα]
      with w hw R
    obtain ⟨M, hM⟩ := hw R
    obtain ⟨C, hC, h⟩ := hcomp R
    exact negSobolevBallNorm_vecSampleTestPairing_ne_top hM hC h
  let Y : WhiteNoise.VecNoiseSample d → HMinusLoc γ d := fun w =>
    if hw : w ∈ E then ⟨vecSampleTestPairing w, hw⟩
    else ⟨0, fun n => by rw [negSobolevBallNorm_zero]; exact ENNReal.zero_ne_top⟩
  have hY : ∀ᵐ w ∂μ, ∀ G : TestVecField d,
      (Y w).1 G = WhiteNoise.vecPairing w (testVecNoiseTests G) := by
    filter_upwards [hE] with w hw G
    exact congrArg (fun y : HMinusLoc γ d => y.1 G) (dite_eq_left hw)
  refine ⟨Y, aemeasurable_of_forall_aemeasurable_apply hd hγ fun G => ?_, hY⟩
  exact (WhiteNoise.measurable_vecPairing (testVecNoiseTests G)).aemeasurable.congr
    (hY.mono fun _ h => (h G).symm)

private theorem wkpNorm_one_le_two {U : Set (Vec d)} (m : ℕ)
    (g : List (Fin d) → Vec d → ℝ) :
    wkpNorm U 1 m g ≤ volume U ^ (1 / 2 : ℝ) * wkpNorm U 2 m g := by
  unfold wkpNorm
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun w _ => ?_
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos
    (μ := volume.restrict U) (f := g (List.ofFn w)) (p := 1) (q := 2)
    (by norm_num) one_pos
  simpa [Measure.restrict_apply_univ, mul_comm, show (1 : ℝ) - (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
    using h

/-- At an integer order the local `L²` norms of the derivatives control the
global `W^{m,1}` norm of tests supported in the ball. -/
theorem smoothSobolevOneNorm_nat_le_two_testBall (m R : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ g : PDE.WeakTestFunction (ball (0 : Vec d) ((R : ℝ) + 1)),
        sobolevTestNormOn m 2 (ball (0 : Vec d) ((R : ℝ) + 1)) g.toFun ≤ 1 →
        WhiteNoise.smoothSobolevOneNorm (m : ℝ≥0)
          (WhiteNoise.noiseTestOf g.toFun g.contDiff g.hasCompactSupport) ≤ ENNReal.ofReal C := by
  let U := ball (0 : Vec d) ((R : ℝ) + 1)
  let B := volume U ^ (1 / 2 : ℝ)
  have hB : B ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) (volume_ball_ne_top' 0 _)
  obtain ⟨A, hA, htest⟩ := WhiteNoise.smoothSobolevOneNorm_le_sobolevNormOn (d := d)
    (m : ℝ≥0) (r := (R : ℝ) + 1) (by positivity)
  have hAB : A * B ≠ ⊤ := ENNReal.mul_ne_top hA hB
  refine ⟨(A * B).toReal + 1, by positivity, fun g hg => ?_⟩
  let ψ := WhiteNoise.noiseTestOf g.toFun g.contDiff g.hasCompactSupport
  have hcomparison : sobolevNormOn (m : ℝ) 1 U g.toFun ≤ B * sobolevTestNormOn m 2 U g.toFun := by
    rw [← sobolevTestNormOn_eq_sobolevNormOn]
    simpa [sobolevTestNormOn, B] using wkpNorm_one_le_two (U := U) m
      (fun l => listDerivative l g.toFun)
  calc WhiteNoise.smoothSobolevOneNorm (m : ℝ≥0) ψ
      ≤ A * sobolevNormOn (m : ℝ) 1 U g.toFun := by
        exact htest ψ g.tsupport_subset
    _ ≤ A * (B * sobolevTestNormOn m 2 U g.toFun) := mul_le_mul' le_rfl hcomparison
    _ ≤ A * B := by rw [← mul_assoc]; exact mul_le_of_le_one_right' hg
    _ ≤ _ := by
      exact (ENNReal.ofReal_toReal hAB).symm.le.trans
        (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one))

private theorem fractional_testNorm_one_le_two {U : Set (Vec d)}
    (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U) (m : ℕ)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ g : PDE.WeakTestFunction U,
      fractionalSobolevNormOn m a 1 U (fun l => listDerivative l g.toFun) ≤
        C * fractionalSobolevNormOn m b 2 U (fun l => listDerivative l g.toFun) := by
  obtain ⟨A, _, hA⟩ := proposition_B_13_of_le_statement (p := 2) (q := 1) hU hUb
    hb ha hab le_rfl (by norm_num)
  let B := volume U ^ (1 / 2 : ℝ)
  let C := max (ENNReal.ofReal A) B
  have hB : B ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hUb.measure_lt_top.ne
  refine ⟨C, max_lt (lt_top_iff_ne_top.2 ENNReal.ofReal_ne_top) (lt_top_iff_ne_top.2 hB) |>.ne,
    fun g => ?_⟩
  have hsmooth (l : List (Fin d)) : ContDiff ℝ (⊤ : ℕ∞) (listDerivative l g.toFun) := by
    induction l with
    | nil => simpa [listDerivative] using g.contDiff
    | cons i l ih =>
      simpa [listDerivative] using contDiff_coordinateDerivative ih i
  unfold fractionalSobolevNormOn
  rw [mul_add, Finset.mul_sum]
  apply add_le_add
  · exact (wkpNorm_one_le_two m _).trans (mul_le_mul' (le_max_right _ _) le_rfl)
  · refine Finset.sum_le_sum fun w _ => ?_
    have h := hA (listDerivative (List.ofFn w) g.toFun) (hsmooth _).continuous.measurable
    simp only [ENNReal.ofReal_ofNat] at h
    exact h.trans (mul_le_mul' (le_max_left _ _) le_rfl)

/-- For any real `γ > d/2` there is an `α > d/2` whose global `W^{α,1}` norm on
compactly supported tests is controlled by their local `W^{γ,2}` norm.
For fractional orders, choose `α` with the same integer part as `γ` and apply
the `q ≤ p` case of Proposition B.13 to the top derivatives. -/
theorem exists_smoothSobolevOneNorm_le_two_testBall {γ : ℝ} (hγ : (d : ℝ) / 2 < γ) :
    ∃ α : ℝ≥0, (d : ℝ) / 2 < (α : ℝ) ∧ ∀ R : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ g : PDE.WeakTestFunction (ball (0 : Vec d) ((R : ℝ) + 1)),
        sobolevTestNormOn γ 2 (ball (0 : Vec d) ((R : ℝ) + 1)) g.toFun ≤ 1 →
        WhiteNoise.smoothSobolevOneNorm α
          (WhiteNoise.noiseTestOf g.toFun g.contDiff g.hasCompactSupport) ≤ ENNReal.ofReal C := by
  have hγ0 : 0 ≤ γ := by linarith [Nat.cast_nonneg (α := ℝ) d]
  let m := ⌊γ⌋₊
  by_cases hγeq : γ = (m : ℝ)
  · rw [hγeq] at hγ ⊢
    exact ⟨m, hγ, smoothSobolevOneNorm_nat_le_two_testBall m⟩
  have hmγ : (m : ℝ) < γ := lt_of_le_of_ne (Nat.floor_le hγ0) (Ne.symm hγeq)
  have hγm : γ < (m : ℝ) + 1 := Nat.lt_floor_add_one γ
  let a := (max (m : ℝ) ((d : ℝ) / 2) + γ) / 2
  have hmax : max (m : ℝ) ((d : ℝ) / 2) < γ := max_lt hmγ hγ
  have hma : (m : ℝ) < a := by dsimp [a]; linarith [le_max_left (m : ℝ) ((d : ℝ) / 2)]
  have had : (d : ℝ) / 2 < a := by dsimp [a]; linarith [le_max_right (m : ℝ) ((d : ℝ) / 2)]
  have haγ : a < γ := by dsimp [a]; linarith
  have ha0 : 0 ≤ a := (Nat.cast_nonneg m).trans hma.le
  have hfloor : ⌊a⌋₊ = m := (Nat.floor_eq_iff ha0).2 ⟨hma.le, haγ.trans hγm⟩
  let α : ℝ≥0 := ⟨a, ha0⟩
  refine ⟨α, had, fun R => ?_⟩
  let r : ℝ := R + 1
  let U := ball (0 : Vec d) r
  have hr : 0 < r := by dsimp [r]; positivity
  obtain ⟨B, hB, hBtest⟩ := fractional_testNorm_one_le_two (isLipschitzDomain_ball (0 : Vec d) hr)
    (isBounded_ball_of_pos 0 hr) m (a := a - m) (b := γ - m)
    (by linarith) (by linarith) (by linarith)
  obtain ⟨A, hA, hAtest⟩ := WhiteNoise.smoothSobolevOneNorm_le_sobolevNormOn (d := d) α hr
  have hAB : A * B ≠ ⊤ := ENNReal.mul_ne_top hA hB
  refine ⟨(A * B).toReal + 1, by positivity, fun g hg => ?_⟩
  let ψ := WhiteNoise.noiseTestOf g.toFun g.contDiff g.hasCompactSupport
  have hn : sobolevNormOn a 1 U g.toFun ≤ B * sobolevTestNormOn γ 2 U g.toFun := by
    rw [← sobolevTestNormOn_eq_sobolevNormOn, sobolevTestNormOn, sobolevTestNormOn, hfloor,
      ite_eq_right hma.ne', ite_eq_right hγeq, ENNReal.ofReal_one]
    exact hBtest g
  calc WhiteNoise.smoothSobolevOneNorm α ψ ≤ A * sobolevNormOn a 1 U g.toFun :=
        hAtest ψ g.tsupport_subset
    _ ≤ A * (B * sobolevTestNormOn γ 2 U g.toFun) := mul_le_mul' le_rfl hn
    _ ≤ A * B := by rw [← mul_assoc]; exact mul_le_of_le_one_right' hg
    _ ≤ _ := by
      exact (ENNReal.ofReal_toReal hAB).symm.le.trans
        (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one))

/-- Transfer an `H^{-γ}_loc` model of the gradient GFF to the actual probability space of
the white noise in Theorem 5.32. The model only needs the gradient GFF law of
Proposition 5.21 and the usual sample pairings. -/
theorem exists_correctorGFFField_of_model (hd : 0 < d) {γ : ℝ} (hγ : 0 ≤ γ)
    {P : Measure (CoefficientField d Λ)} (S : HomogenizationData P)
    (ha : ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (S.homogenized.mulVec ξ))
    {Ω : Type*} [MeasurableSpace Ω] {Pw : Measure Ω} [IsProbabilityMeasure Pw]
    {K : Matrix (Fin ((d + d) * (d + d))) (Fin ((d + d) * (d + d))) ℝ}
    {W : Lp (EuclideanSpace ℝ (Fin ((d + d) * (d + d)))) 2
      (volume : Measure (Vec d)) → Ω → ℝ}
    (hW : WhiteNoise.IsVectorWhiteNoise d _ Pw K W) (hK : K.PosSemidef) (e : Vec d)
    {μ : Measure (WhiteNoise.VecNoiseSample d)}
    (hμ : WhiteNoise.IsGradientGFFLaw S.homogenized (correctorNoiseCovariance S.homogenized e K) μ)
    {Y' : WhiteNoise.VecNoiseSample d → HMinusLoc γ d} (hY' : Measurable Y')
    (hY'eval : ∀ G : TestVecField d,
      (fun w => (Y' w).1 G) =ᵐ[μ] fun w => WhiteNoise.vecPairing w (testVecNoiseTests G)) :
    ∃ Y : Ω → HMinusLoc γ d, IsCorrectorGFFField S γ Pw W e Y ∧ Measurable Y := by
  have := hμ.1
  choose H hH using fun G => exists_lp_isHelmholtzProjection hd S.symmetric ha G
  let X := fun G => correctorGFFPairing W S.homogenized e (H G)
  have hX (G : TestVecField d) : Measurable (X G) :=
    measurable_correctorGFFPairing hW S.homogenized e (H G)
  have hlaw (n : ℕ) (F : Fin n → TestVecField d) :
      μ.map (fun w j => (Y' w).1 (F j)) = Pw.map (fun o j => X (F j) o) := by
    let E := fun k => testVecNoiseTests (F k)
    have hE (k : Fin n) : (fun x i => E k i x) = (F k : Vec d → Vec d) := rfl
    let U := fun k => gradient (WhiteNoise.constantCoefficientPotential S.homogenized
      (F k : Vec d → Vec d))
    have hU (k : Fin n) : U k =ᵐ[volume] fun x => (H (F k) x).ofLp :=
      WhiteNoise.ae_eq_of_isHelmholtzProjection hd S.symmetric ha
        (WhiteNoise.isHelmholtzProjection_gradient_constantCoefficientPotential hd
          S.symmetric ha (F k).contDiff (F k).hasCompactSupport) (hH (F k))
    have hQ := correctorNoiseCovariance_posSemidef S.homogenized e hK
    have hmodel := WhiteNoise.IsGradientGFFLaw.map_toLp_vecPairing hd S.symmetric ha hQ hμ E
    simp only [hE] at hmodel
    have hcov : WhiteNoise.fieldCovMatrix (correctorNoiseCovariance S.homogenized e K) U =
        WhiteNoise.fieldCovMatrix (correctorNoiseCovariance S.homogenized e K)
          (fun k x => (H (F k) x).ofLp) := by
      ext k l
      refine integral_congr_ae ?_
      filter_upwards [hU k, hU l] with x hk hl
      rw [hk, hl]
    change _ = multivariateGaussian 0
      (WhiteNoise.fieldCovMatrix (correctorNoiseCovariance S.homogenized e K) U) at hmodel
    rw [hcov] at hmodel
    have hactual := map_correctorGFFPairing_eq_multivariateGaussian hW hK S.homogenized e (fun k => H (F k))
    have hmodel' := hmodel.trans hactual.symm
    have hYe :
        (fun w => WithLp.toLp 2 fun j => (Y' w).1 (F j)) =ᵐ[μ]
          (fun w => WithLp.toLp 2 fun j => WhiteNoise.vecPairing w (E j)) := by
      filter_upwards [ae_all_iff.2 fun j => hY'eval (F j)] with w hw
      exact congrArg (WithLp.toLp 2) (funext hw)
    have h := (Measure.map_congr hYe).trans hmodel'
    have hpush := congrArg (fun m : Measure (EuclideanSpace ℝ (Fin n)) =>
      m.map WithLp.ofLp) h
    have hmY : Measurable (fun w : WhiteNoise.VecNoiseSample d =>
        WithLp.toLp 2 fun j => (Y' w).1 (F j)) :=
      (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun j =>
        (continuous_hMinusLoc_apply hγ (F j)).measurable.comp hY')
    have hmX : Measurable (fun o : Ω => WithLp.toLp 2 fun j => X (F j) o) :=
      (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun j => hX (F j))
    rwa [Measure.map_map (PiLp.continuous_ofLp 2 _).measurable hmY,
      Measure.map_map (PiLp.continuous_ofLp 2 _).measurable hmX] at hpush
  obtain ⟨Y, hY, hYe⟩ := exists_hMinusLoc_version_of_map_fin_eq hd hγ hX hY' hlaw
  refine ⟨Y, fun G G' hG' => ?_, hY⟩
  have hGG' : H G = G' := by
    apply Lp.ext
    filter_upwards [WhiteNoise.ae_eq_of_isHelmholtzProjection hd S.symmetric ha (hH G) hG']
      with x hx
    exact congrArg (WithLp.toLp 2) hx
  have hh := hYe G
  change (fun o => (Y o).1 G) =ᵐ[Pw] correctorGFFPairing W S.homogenized e (H G) at hh
  rw [hGG'] at hh
  exact hh

/-- Existence of the gradient GFF version in Theorem 5.32 for every real `γ > d/2`.
The model is obtained from the every-ball estimate of Proposition 5.21. -/
theorem exists_correctorGFFField_version (hd : 0 < d) {γ : ℝ} (hγ : (d : ℝ) / 2 < γ)
    {P : Measure (CoefficientField d Λ)} (S : HomogenizationData P)
    (ha : ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (S.homogenized.mulVec ξ))
    {Ω : Type*} [MeasurableSpace Ω] {Pw : Measure Ω} [IsProbabilityMeasure Pw]
    {K : Matrix (Fin ((d + d) * (d + d))) (Fin ((d + d) * (d + d))) ℝ}
    {W : Lp (EuclideanSpace ℝ (Fin ((d + d) * (d + d)))) 2
      (volume : Measure (Vec d)) → Ω → ℝ}
    (hW : WhiteNoise.IsVectorWhiteNoise d _ Pw K W) (hK : K.PosSemidef) (e : Vec d) :
    ∃ Y : Ω → HMinusLoc γ d, IsCorrectorGFFField S γ Pw W e Y ∧ Measurable Y := by
  have hγ0 : 0 ≤ γ := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have hQ := correctorNoiseCovariance_posSemidef S.homogenized e hK
  obtain ⟨μ, hμ⟩ := WhiteNoise.exists_isGradientGFFLaw_of_posSemidef hd S.symmetric ha hQ
  obtain ⟨α, hα, hcomp⟩ := exists_smoothSobolevOneNorm_le_two_testBall (d := d) hγ
  obtain ⟨Y, hYm, hYe⟩ := exists_hMinusLoc_model_of_test_norm hd hγ0
    S.symmetric ha hQ hμ hα hcomp
  refine exists_correctorGFFField_of_model hd hγ0 S ha hW hK e hμ
    hYm.measurable_mk fun G => ?_
  filter_upwards [hYe, hYm.ae_eq_mk] with w hw he
  rw [← he]
  exact hw G

end QSH
