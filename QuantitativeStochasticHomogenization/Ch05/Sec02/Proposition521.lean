import QuantitativeStochasticHomogenization.Ch05.Sec02.Proposition521GFF

/-!
# Proposition 5.21 with (5.48)

Armstrong–Kuusi–Mourrat, Section 5.2, Proposition 5.21: `SmoothUnitBallGradientGFFMajorant`.

Departure from the printed proof (erratum E-5.21-U): the constant of (5.48) is uniform in `ā`. The printed proof
gives it through (5.53), whose estimates (5.54) and (5.57) depend on `ā`. Here (5.48) is proved
by comparison with a white noise `W′` of covariance `|Q| I`: by (5.47), the covariance of
`(∇Ψ(f_k))_k` is at most that of `(W′(f_k))_k` for every finite family
(`integral_dot_mulVec_gradient_le`, `IsGradientGFFLaw.lintegral_exp_sq_iSup_le`); convex
moments of Gaussian vectors are monotone in the covariance
(`lintegral_exp_sq_le_of_covariance_le`); the supremum is taken along a countable dense family;
and Exercise 5.20 ((5.44), `smoothUnitBallVectorWhiteNoiseMajorant`) is applied to `W′`.
Steps 1-3 of the printed proof (with `ā`-dependent constants) give the sample `∇Ψ` as a random
distribution (`exists_measurable_gradientSample`), and (5.49) its law (`exists_isGradientGFFLaw`).
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal RealInnerProductSpace Matrix

noncomputable section

namespace QSH.WhiteNoise

variable {d : ℕ}

/-! ## Bilinear algebra of the covariances -/

theorem dot_mulVec_eq_sum_mul_mul₂ (Q : Mat d) (u v : Vec d) :
    dot u (Q.mulVec v) = ∑ i, ∑ j, Q i j * (u i * v j) := by
  simp only [dot, Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem integrable_dot_mulVec₂ (Q : Mat d) {G H : Vec d → Vec d}
    (hG : ∀ i, MemLp (fun x => G x i) 2 volume) (hH : ∀ i, MemLp (fun x => H x i) 2 volume) :
    Integrable fun x => dot (G x) (Q.mulVec (H x)) := by
  simp only [dot_mulVec_eq_sum_mul_mul₂]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (by simpa [Pi.mul_def] using (hG i).integrable_mul (hH j) :
      Integrable fun x => G x i * H x j).const_mul _

theorem dot_finsetSum_smul_left {n : ℕ} (t : Fin n → ℝ) (u : Fin n → Vec d) (w : Vec d) :
    dot (∑ k, t k • u k) w = ∑ k, t k * dot (u k) w := by
  simp only [dot, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring

theorem dot_finsetSum_smul_right {n : ℕ} (t : Fin n → ℝ) (w : Vec d) (u : Fin n → Vec d) :
    dot w (∑ k, t k • u k) = ∑ k, t k * dot w (u k) := by
  simp only [dot, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring

theorem dot_sum_smul_mulVec_sum_smul (Q : Mat d) {n : ℕ} (t : Fin n → ℝ) (G : Fin n → Vec d) :
    dot (∑ k, t k • G k) (Q.mulVec (∑ l, t l • G l)) =
      ∑ k, ∑ l, t k * t l * dot (G k) (Q.mulVec (G l)) := by
  rw [dot_finsetSum_smul_left, Matrix.mulVec_sum]
  simp only [Matrix.mulVec_smul, dot_finsetSum_smul_right, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

/-- The covariance matrix `(∫ G_k · Q G_l)_{k,l}` of finitely many `L²` fields. -/
def fieldCovMatrix {n : ℕ} (Q : Mat d) (G : Fin n → Vec d → Vec d) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun k l => ∫ x, dot (G k x) (Q.mulVec (G l x))

theorem dotProduct_mulVec_fieldCovMatrix {n : ℕ} (Q : Mat d) {G : Fin n → Vec d → Vec d}
    (hG : ∀ k i, MemLp (fun x => G k x i) 2 volume) (t : Fin n → ℝ) :
    t ⬝ᵥ fieldCovMatrix Q G *ᵥ t =
      ∫ x, dot (∑ k, t k • G k x) (Q.mulVec (∑ l, t l • G l x)) := by
  simp only [dot_sum_smul_mulVec_sum_smul]
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
    (integrable_dot_mulVec₂ Q (hG k) (hG l)).const_mul _]
  simp only [dotProduct, Matrix.mulVec, fieldCovMatrix, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ fun l _ => (integrable_dot_mulVec₂ Q (hG k) (hG l)).const_mul _]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_const_mul]
  ring

theorem fieldCovMatrix_isHermitian {n : ℕ} {Q : Mat d} (hQ : Q.PosSemidef)
    (G : Fin n → Vec d → Vec d) : (fieldCovMatrix Q G).IsHermitian := by
  ext k l
  simp only [Matrix.conjTranspose_apply, star_trivial, fieldCovMatrix, Matrix.of_apply]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [dot_mulVec_eq_sum_mul_mul₂]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have : Q j i = Q i j := by
    have := congrFun (congrFun hQ.1 i) j
    simpa [Matrix.conjTranspose_apply] using this
  rw [this]
  ring

/-! ## Finite families of pairings -/

section Joint

variable {a : Mat d} (hd : 0 < d) (hsym : a.IsSymm)
  (ha : ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (a.mulVec ξ))

include hd hsym ha in
/-- `P_ā(Σ t_k f_k) = Σ t_k P_ā f_k` almost everywhere. -/
theorem gradient_constantCoefficientPotential_sum_ae {n : ℕ} (t : Fin n → ℝ)
    (E : Fin n → Fin d → NoiseTest d) :
    gradient (constantCoefficientPotential a fun y i => (∑ k, t k • E k) i y) =ᵐ[volume]
      ∑ k, t k • gradient (constantCoefficientPotential a fun y i => E k i y) := by
  have hPk : ∀ k, IsHelmholtzProjection a (fun y i => E k i y)
      (gradient (constantCoefficientPotential a fun y i => E k i y)) := fun k =>
    isHelmholtzProjection_gradient_constantCoefficientPotential hd hsym ha
      (contDiff_testField (E k)) (hasCompactSupport_testField (E k))
  have hP0 := isHelmholtzProjection_gradient_constantCoefficientPotential hd hsym ha
    (f := 0) contDiff_const HasCompactSupport.zero
  have h0 : IsHelmholtzProjection a 0 0 := by
    simpa using isHelmholtzProjection_smul hP0 0
  have hsum := isHelmholtzProjection_finset_sum Finset.univ
    (fun k _ => isHelmholtzProjection_smul (hPk k) (t k)) h0
  have e : (∑ k, t k • fun y (i : Fin d) => E k i y) = fun y i => (∑ k, t k • E k) i y := by
    funext y i
    simp [Finset.sum_apply]
  rw [e] at hsum
  exact ae_eq_of_isHelmholtzProjection hd hsym ha
    (isHelmholtzProjection_gradient_constantCoefficientPotential hd hsym ha
      (contDiff_testField _) (hasCompactSupport_testField _)) hsum

include hd hsym ha in
/-- **The finite-dimensional laws of `∇Ψ`**: under a gradient GFF law, `(∇Ψ(E_k))_{k<n}` is a
centred Gaussian vector of covariance `(∫ P_ā E_k · Q P_ā E_l)_{k,l}`. -/
theorem IsGradientGFFLaw.map_toLp_vecPairing {Q : Mat d} (hQ : Q.PosSemidef)
    {μ : Measure (VecNoiseSample d)} (hμ : IsGradientGFFLaw a Q μ) {n : ℕ}
    (E : Fin n → Fin d → NoiseTest d) :
    μ.map (fun s => WithLp.toLp 2 fun k => vecPairing s (E k)) = multivariateGaussian 0
      (fieldCovMatrix Q fun k => gradient (constantCoefficientPotential a fun y i => E k i y)) := by
  have := hμ.1
  set G : Fin n → Vec d → Vec d := fun k =>
    gradient (constantCoefficientPotential a fun y i => E k i y) with hGdef
  have hG : ∀ k i, MemLp (fun x => G k x i) 2 volume := fun k i =>
    memLp_pi_iff.1 (memLp_gradient_constantCoefficientPotential hd hsym ha
      (contDiff_testField (E k)) (hasCompactSupport_testField (E k))) i
  have hS : (fieldCovMatrix Q G).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (fieldCovMatrix_isHermitian hQ G)
      fun t => ?_
    simp only [star_trivial]
    rw [dotProduct_mulVec_fieldCovMatrix Q hG]
    exact integral_nonneg fun x => dot_mulVec_nonneg hQ _
  refine map_eq_multivariateGaussian (X := fun s => WithLp.toLp 2 fun k => vecPairing s (E k))
    ((WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun k => measurable_vecPairing _))
    hS fun t => ?_
  have e : (fun s : VecNoiseSample d => ⟪WithLp.toLp 2 fun k => vecPairing s (E k), t⟫) =
      fun s => vecPairing s (∑ k, t k • E k) := by
    funext s
    rw [vecPairing_sum_smul, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [mul_comm]
  rw [e, hμ.2, dotProduct_mulVec_fieldCovMatrix Q hG]
  congr 2
  refine integral_congr_ae ?_
  filter_upwards [gradient_constantCoefficientPotential_sum_ae hd hsym ha t.ofLp E]
    with x hx
  rw [hx]
  simp [Finset.sum_apply, G]

omit hd hsym ha in
theorem posSemidef_fieldCovMatrix {n : ℕ} {Q : Mat d} (hQ : Q.PosSemidef)
    {G : Fin n → Vec d → Vec d} (hG : ∀ k i, MemLp (fun x => G k x i) 2 volume) :
    (fieldCovMatrix Q G).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (fieldCovMatrix_isHermitian hQ G)
    fun t => ?_
  simp only [star_trivial]
  rw [dotProduct_mulVec_fieldCovMatrix Q hG]
  exact integral_nonneg fun x => dot_mulVec_nonneg hQ _

omit hd hsym ha in
theorem vecTestVariance_smul_one (c : ℝ) (g : Fin d → NoiseTest d) :
    vecTestVariance (c • (1 : Mat d)) g = c * ∫ y, ∑ i, g i y ^ 2 := by
  rw [vecTestVariance, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

include hd hsym ha in
/-- **Departure from the printed proof (erratum E-5.21-U): the comparison.** If a white noise `W′` of covariance
`|Q| I` has `max_k |W′(E_k)| ≤ X′ ≤ O₂(θ)`, then the finite maxima of `|∇Ψ(E_k)|` satisfy the
moment bound of `O₂(θ)`: the covariance of `(∇Ψ(E_k))_{k<n}` is at most that of `(W′(E_k))_{k<n}`
by (5.47) (`integral_dot_mulVec_gradient_le`), and convex moments of Gaussian vectors are monotone
in the covariance. -/
theorem IsGradientGFFLaw.lintegral_exp_sq_iSup_le {Q : Mat d} (hQ : Q.PosSemidef)
    {μ : Measure (VecNoiseSample d)} (hμ : IsGradientGFFLaw a Q μ)
    {P' : Measure (VecNoiseSample d × ℝ)} [IsProbabilityMeasure P']
    (hlaw' : IsVectorWhiteNoiseLaw (matrixSize Q • (1 : Mat d)) (P'.map Prod.fst))
    (E : ℕ → Fin d → NoiseTest d) (hbd : ∀ᵐ w ∂P', ∀ k, |vecPairing w.1 (E k)| ≤ w.2)
    {θ : ℝ} (hθ : OsBound P' Prod.snd 2 θ) (n : ℕ) :
    ∫⁻ s, ENNReal.ofReal (Real.exp ((θ⁻¹ * ⨆ k : Fin n, |vecPairing s (E k)|) ^ 2)) ∂μ ≤ 2 := by
  have := hμ.1
  obtain ⟨-, -, hθ0, hint⟩ := hθ
  set c := matrixSize Q with hcdef
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hQ₁ : (c • (1 : Mat d)).PosSemidef := Matrix.PosSemidef.one.smul hc0
  set En : Fin n → Fin d → NoiseTest d := fun k => E k with hEn
  set G : Fin n → Vec d → Vec d := fun k =>
    gradient (constantCoefficientPotential a fun y i => En k i y) with hGdef
  have hG : ∀ k i, MemLp (fun x => G k x i) 2 volume := fun k i =>
    memLp_pi_iff.1 (memLp_gradient_constantCoefficientPotential hd hsym ha
      (contDiff_testField (En k)) (hasCompactSupport_testField (En k))) i
  have hS := posSemidef_fieldCovMatrix hQ hG
  have hT := posSemidef_vecTestCovMatrix hQ₁ En
  have hX := hμ.map_toLp_vecPairing hd hsym ha hQ En
  have hXm : Measurable fun s : VecNoiseSample d => WithLp.toLp 2 fun k => vecPairing s (En k) :=
    (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun k => measurable_vecPairing _)
  have hYm : Measurable fun w : VecNoiseSample d × ℝ =>
      WithLp.toLp 2 fun k => vecPairing w.1 (En k) := hXm.comp measurable_fst
  have hY : P'.map (fun w : VecNoiseSample d × ℝ => WithLp.toLp 2 fun k => vecPairing w.1 (En k))
      = multivariateGaussian 0 (vecTestCovMatrix (c • (1 : Mat d)) En) := by
    have h1 := map_vecPairing_eq_multivariateGaussian hQ₁ hlaw' En
    rwa [Measure.map_map hXm measurable_fst] at h1
  have hTS : (vecTestCovMatrix (c • (1 : Mat d)) En - fieldCovMatrix Q G).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hT.1.sub hS.1) fun t => ?_
    simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg]
    rw [dotProduct_mulVec_vecTestCovMatrix, dotProduct_mulVec_fieldCovMatrix Q hG,
      vecTestVariance_smul_one]
    have hae := gradient_constantCoefficientPotential_sum_ae hd hsym ha t En
    calc ∫ x, dot (∑ k, t k • G k x) (Q.mulVec (∑ l, t l • G l x))
        = ∫ x, dot (gradient (constantCoefficientPotential a
            fun y i => (∑ k, t k • En k) i y) x) (Q.mulVec (gradient
              (constantCoefficientPotential a fun y i => (∑ k, t k • En k) i y) x)) := by
          refine integral_congr_ae ?_
          filter_upwards [hae] with x hx
          rw [hx]
          simp [Finset.sum_apply, G]
      _ ≤ c * ∫ y, ∑ i, (∑ k, t k • En k) i y ^ 2 :=
          integral_dot_mulVec_gradient_le hd hsym ha Q _
  have key := lintegral_exp_sq_le_of_covariance_le hXm hYm hS hTS hX hY hθ0
  refine le_trans (lintegral_mono fun s => ?_) (key.trans (le_trans (lintegral_mono_ae ?_) hint))
  · refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (pow_le_pow_left₀ ?_ ?_ 2))
    · exact mul_nonneg (inv_nonneg.2 hθ0.le) (Real.iSup_nonneg fun _ => abs_nonneg _)
    · refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hθ0.le)
      refine Real.iSup_le (fun k => ?_) (norm_nonneg _)
      have := norm_le_pi_norm (fun k => vecPairing s (En k)) k
      simpa [Real.norm_eq_abs] using this
  · filter_upwards [hbd] with w hw
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    rw [Real.rpow_two]
    refine pow_le_pow_left₀ (mul_nonneg (inv_nonneg.2 hθ0.le) (norm_nonneg _)) ?_ 2
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hθ0.le)
    refine (pi_norm_le_iff_of_nonneg (le_max_right _ _)).2 fun k => ?_
    rw [Real.norm_eq_abs]
    exact (hw k).trans (le_max_left _ _)

/-! ## Scaling and the law for every `Q` -/

theorem matrixSize_smul (t : ℝ) (M : Mat d) : matrixSize (t • M) = |t| * matrixSize M := by
  unfold matrixSize
  simp only [Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq_eq_abs]

theorem dot_smul_mulVec (t : ℝ) (Q : Mat d) (u v : Vec d) :
    dot u ((t • Q).mulVec v) = t * dot u (Q.mulVec v) := by
  simp only [dot, Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem measurable_smul_vecNoiseSample (r : ℝ) :
    Measurable fun s : VecNoiseSample d => r • s :=
  measurable_pi_iff.2 fun i => measurable_noiseSample_of_eval fun g => by
    simpa [Function.comp_def] using
      ((measurable_noiseSample_eval g).comp (measurable_pi_apply i)).const_mul r

theorem vecPairing_smul_sample (r : ℝ) (s : VecNoiseSample d) (f : Fin d → NoiseTest d) :
    vecPairing (r • s) f = r * vecPairing s f := by
  simp [vecPairing, Finset.mul_sum]

/-- Scaling the sample by `r` scales `Q` by `r²`. -/
theorem IsGradientGFFLaw.map_smul {Q : Mat d} {μ : Measure (VecNoiseSample d)}
    (hμ : IsGradientGFFLaw a Q μ) (r : ℝ) :
    IsGradientGFFLaw a (r ^ 2 • Q) (μ.map fun s => r • s) := by
  have := hμ.1
  have hS := measurable_smul_vecNoiseSample (d := d) r
  refine ⟨(Measure.isProbabilityMeasure_map_iff hS.aemeasurable).2 inferInstance, fun f => ?_⟩
  rw [Measure.map_map (measurable_vecPairing f) hS]
  have e : (fun s : VecNoiseSample d => vecPairing s f) ∘ (fun s => r • s) =
      (r * ·) ∘ (fun s => vecPairing s f) := funext fun s => vecPairing_smul_sample r s f
  rw [e, ← Measure.map_map (measurable_const_mul r) (measurable_vecPairing f), hμ.2 f,
    gaussianReal_map_const_mul, mul_zero]
  congr 1
  ext
  simp only [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal', dot_smul_mulVec, integral_const_mul]
  rw [mul_max_of_nonneg _ _ (sq_nonneg r), mul_zero]

include hd hsym ha in
/-- (5.49) for every nonnegative `Q`: a gradient GFF law exists (for `|Q| > 1` by scaling). -/
theorem exists_isGradientGFFLaw_of_posSemidef {Q : Mat d} (hQ : Q.PosSemidef) :
    ∃ μ : Measure (VecNoiseSample d), IsGradientGFFLaw a Q μ := by
  by_cases h1 : matrixSize Q ≤ 1
  · exact exists_isGradientGFFLaw hd hsym ha hQ h1
  push Not at h1
  set c := matrixSize Q with hcdef
  have hc : 0 < c := by linarith
  obtain ⟨μ₁, h⟩ := exists_isGradientGFFLaw hd hsym ha (hQ.smul (inv_nonneg.2 hc.le))
    (by rw [matrixSize_smul, abs_of_pos (inv_pos.2 hc), ← hcdef, inv_mul_cancel₀ hc.ne'])
  have e : Real.sqrt c ^ 2 • (c⁻¹ • Q) = Q := by
    rw [Real.sq_sqrt hc.le, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  have h2 := h.map_smul (Real.sqrt c)
  rw [e] at h2
  exact ⟨_, h2⟩

/-! ## (5.48) uniform in `ā` -/

include hd hsym ha in
/-- **(5.48) on every ball `B_R`** (the sibling of `IsGradientGFFLaw.exists_majorant`, for
`∇Ψ ∈ W^{-α,∞}_loc`). Departure from the printed proof (minor), DEVIATIONS row RD-5.21-ball: the print extends the
bound on `B₁` to every ball by translation invariance and a covering (p. 212); here the
comparison of erratum E-5.21-U runs on `B_R` directly: given a white noise `W′` of covariance
`|Q| I` with a majorant on the tests supported in `B_R` (Exercise 5.20 on `B_R`,
`exists_vecWhiteNoise_normBall_majorant`), a gradient GFF law has a majorant with the same `O₂`
bounds there. -/
theorem IsGradientGFFLaw.exists_majorant_ball {Q : Mat d} (hQ : Q.PosSemidef)
    {μ : Measure (VecNoiseSample d)} (hμ : IsGradientGFFLaw a Q μ) {α : ℝ≥0} {θ₀ R : ℝ}
    (hwn : ∃ P' : Measure (VecNoiseSample d × ℝ),
      IsVectorWhiteNoiseLaw (matrixSize Q • (1 : Mat d)) (P'.map Prod.fst) ∧
      (∀ θ : ℝ, θ₀ < θ → OsBound P' Prod.snd 2 θ) ∧
      ∀ᵐ w ∂P', ∀ f : Fin d → NoiseTest d,
        (∀ i, tsupport (f i : Vec d → ℝ) ⊆ ball 0 R) →
        vecSmoothSobolevOneNorm α f ≤ 1 → |vecPairing w.1 f| ≤ w.2) :
    ∃ X : VecNoiseSample d → ℝ, Measurable X ∧ (∀ θ : ℝ, θ₀ < θ → OsBound μ X 2 θ) ∧
      ∀ᵐ s ∂μ, ∀ f : Fin d → NoiseTest d,
        (∀ i, tsupport (f i : Vec d → ℝ) ⊆ ball 0 R) →
        vecSmoothSobolevOneNorm α f ≤ 1 → |vecPairing s f| ≤ X s := by
  classical
  have := hμ.1
  obtain ⟨P', hlaw', hos', hae'⟩ := hwn
  have : IsProbabilityMeasure P' :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).1 hlaw'.1
  let K : TopologicalSpace.Compacts (Vec d) :=
    ⟨Metric.closedBall 0 R, isCompact_closedBall 0 R⟩
  have hKΩ : (K : Set (Vec d)) ⊆ (⊤ : TopologicalSpace.Opens (Vec d)) := fun _ _ => trivial
  let ι := TestFunction.ofSupportedInCLM ℝ (n := (⊤ : ℕ∞)) (F := ℝ) hKΩ
  let S : Set (Fin d → ContDiffMapSupportedIn (Vec d) ℝ (⊤ : ℕ∞) K) :=
    {g | (∀ i, tsupport (ι (g i) : Vec d → ℝ) ⊆ ball 0 R) ∧
      vecSmoothSobolevOneNorm α (fun i => ι (g i)) ≤ 1}
  obtain ⟨D, hDS, hDc, hD⟩ := exists_countable_seq_dense_vec K S
  have h0S : (0 : Fin d → ContDiffMapSupportedIn (Vec d) ℝ (⊤ : ℕ∞) K) ∈ S := by
    have h0 : (fun i => ι ((0 : Fin d → ContDiffMapSupportedIn (Vec d) ℝ (⊤ : ℕ∞) K) i)) =
        fun _ => (0 : ℝ) • (0 : NoiseTest d) := by
      funext i
      simp
    refine ⟨fun i => ?_, ?_⟩
    · rw [show ι ((0 : Fin d → ContDiffMapSupportedIn (Vec d) ℝ (⊤ : ℕ∞) K) i) =
        (0 : ℝ) • (0 : NoiseTest d) from congrFun h0 i, zero_smul]
      simp
    · rw [h0, vecSmoothSobolevOneNorm]
      simp only [smoothSobolevOneNorm_smul]
      simp
  obtain ⟨u0, hu0, -⟩ := hD 0 h0S
  obtain ⟨e, rfl⟩ := hDc.exists_eq_range ⟨u0 0, hu0 0⟩
  set E : ℕ → Fin d → NoiseTest d := fun k i => ι (e k i) with hEdef
  have hEU : ∀ k, (∀ i, tsupport (E k i : Vec d → ℝ) ⊆ ball 0 R) ∧
      vecSmoothSobolevOneNorm α (E k) ≤ 1 := fun k => hDS ⟨k, rfl⟩
  have hbd : ∀ᵐ w ∂P', ∀ k, |vecPairing w.1 (E k)| ≤ w.2 := by
    filter_upwards [hae'] with w hw k
    exact hw _ (hEU k).1 (hEU k).2
  have hM : ∀ θ, θ₀ < θ → ∃ M : VecNoiseSample d → ℝ, OsBound μ M 2 θ ∧
      ∀ᵐ s ∂μ, ∀ k, |vecPairing s (E k)| ≤ M s := fun θ hθ => by
    have hθ' := hos' θ hθ
    exact exists_osBound_majorant_of_forall_lintegral_le (X := fun k s => vecPairing s (E k))
      (fun k => measurable_vecPairing _) hθ'.2.2.1
      (fun n => hμ.lintegral_exp_sq_iSup_le hd hsym ha hQ hlaw' E hbd hθ' n)
  set X : VecNoiseSample d → ℝ := fun s => ⨆ k, |vecPairing s (E k)| with hXdef
  have hXm : Measurable X := Measurable.iSup fun k => (measurable_vecPairing _).abs
  have hXge : ∀ s M, (∀ k, |vecPairing s (E k)| ≤ M) → ∀ k, |vecPairing s (E k)| ≤ X s :=
    fun s M h k => le_ciSup (f := fun k => |vecPairing s (E k)|) ⟨M, by
      rintro _ ⟨j, rfl⟩
      exact h j⟩ k
  refine ⟨X, hXm, fun θ hθ => ?_, ?_⟩
  · obtain ⟨M, hMo, hMb⟩ := hM θ hθ
    refine hMo.of_le_ae hXm ?_
    filter_upwards [hMb] with s hs
    exact ciSup_le hs
  · obtain ⟨M, -, hMb⟩ := hM (θ₀ + 1) (lt_add_one _)
    filter_upwards [hMb] with s hs f hf hfn
    have hsupp : ∀ i, Function.support (f i : Vec d → ℝ) ⊆ K := fun i x hx => by
      have h1 : euclideanNorm (x - 0) < R := hf i (subset_tsupport _ hx)
      rw [sub_zero] at h1
      change x ∈ Metric.closedBall (0 : Vec d) R
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (norm_le_euclideanNorm x).trans h1.le
    let g : Fin d → ContDiffMapSupportedIn (Vec d) ℝ (⊤ : ℕ∞) K := fun i =>
      ContDiffMapSupportedIn.of_support_subset (f i).contDiff (hsupp i)
    have hg : (fun i => ι (g i)) = f := funext fun i => TestFunction.ext fun x => rfl
    obtain ⟨u, huD, hu⟩ := hD g ⟨fun i => by
      rw [show ι (g i) = f i from congrFun hg i]
      exact hf i, by rw [hg]; exact hfn⟩
    have hcont : Continuous fun h : Fin d → ContDiffMapSupportedIn (Vec d) ℝ (⊤ : ℕ∞) K =>
        vecPairing s fun i => ι (h i) :=
      continuous_finsetSum _ fun i _ =>
        (s i).continuous.comp (ι.continuous.comp (continuous_apply i))
    have hlim : Tendsto (fun k => |vecPairing s fun i => ι (u k i)|) atTop
        (𝓝 |vecPairing s fun i => ι (g i)|) :=
      ((continuous_abs.comp hcont).tendsto g).comp hu
    rw [hg] at hlim
    refine le_of_tendsto' hlim fun k => ?_
    obtain ⟨m, hm⟩ := huD k
    rw [← hm]
    exact hXge s (M s) hs m

include hd hsym ha in
/-- **Departure from the printed proof (erratum E-5.21-U): (5.48) with a constant uniform in `ā`.** Given a white
noise `W′` of covariance `|Q| I` with its majorant (Exercise 5.20), a gradient GFF law has a
majorant `X` with the same `O₂` bounds: `X = sup_k |∇Ψ(E_k)|` along a countable dense family
`(E_k)` of the unit ball of `W^{α,1}` (tests supported in `B₁`), by the comparison
`IsGradientGFFLaw.lintegral_exp_sq_iSup_le` and monotone convergence. -/
theorem IsGradientGFFLaw.exists_majorant {Q : Mat d} (hQ : Q.PosSemidef)
    {μ : Measure (VecNoiseSample d)} (hμ : IsGradientGFFLaw a Q μ) {α : ℝ≥0} {θ₀ : ℝ}
    (hwn : ∃ P' : Measure (VecNoiseSample d × ℝ),
      IsVectorWhiteNoiseLaw (matrixSize Q • (1 : Mat d)) (P'.map Prod.fst) ∧
      (∀ θ : ℝ, θ₀ < θ → OsBound P' Prod.snd 2 θ) ∧
      ∀ᵐ w ∂P', ∀ f : Fin d → NoiseTest d,
        (∀ i, tsupport (f i : Vec d → ℝ) ⊆ ball 0 1) →
        vecSmoothSobolevOneNorm α f ≤ 1 → |vecPairing w.1 f| ≤ w.2) :
    ∃ X : VecNoiseSample d → ℝ, Measurable X ∧ (∀ θ : ℝ, θ₀ < θ → OsBound μ X 2 θ) ∧
      ∀ᵐ s ∂μ, ∀ f : Fin d → NoiseTest d,
        (∀ i, tsupport (f i : Vec d → ℝ) ⊆ ball 0 1) →
        vecSmoothSobolevOneNorm α f ≤ 1 → |vecPairing s f| ≤ X s :=
  hμ.exists_majorant_ball hd hsym ha hQ hwn

end Joint

/-! ## Assembly -/

/-- A property almost sure for `s ↦ (s, X s)` holds almost surely for the law of `(s, X s)`. -/
theorem ae_map_graph {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}
    (hX : Measurable X) {q : Ω × ℝ → Prop} (h : ∀ᵐ s ∂μ, q (s, X s)) :
    ∀ᵐ w ∂μ.map (fun s => (s, X s)), q w := by
  obtain ⟨T, hT, hTm, hTq⟩ := h.exists_measurable_mem
  have hφ : Measurable fun s => (s, X s) := measurable_id.prodMk hX
  have hS : MeasurableSet {w : Ω × ℝ | w.1 ∈ T ∧ w.2 = X w.1} :=
    (measurable_fst hTm).inter (measurableSet_eq_fun measurable_snd (hX.comp measurable_fst))
  have hSae : {w : Ω × ℝ | w.1 ∈ T ∧ w.2 = X w.1} ∈ ae (μ.map fun s => (s, X s)) := by
    rw [mem_ae_iff, Measure.map_apply hφ hS.compl]
    have e : (fun s => (s, X s)) ⁻¹' {w : Ω × ℝ | w.1 ∈ T ∧ w.2 = X w.1}ᶜ = Tᶜ := by
      ext s
      simp
    rw [e]
    exact mem_ae_iff.1 hT
  filter_upwards [hSae] with w hw
  have : w = (w.1, X w.1) := Prod.ext rfl hw.2
  rw [this]
  exact hTq _ hw.1

theorem isHelmholtzProjection_dim_zero (a : Mat 0) (f G : Vec 0 → Vec 0) :
    IsHelmholtzProjection a f G := by
  have hG : G = 0 := Subsingleton.elim _ _
  refine ⟨0, fun i => i.elim0, by rw [hG]; exact MemLp.zero, fun i => i.elim0,
    (integrable_zero _ _ _).locallyIntegrable.locallyIntegrableOn _, fun φ _ => ?_⟩
  simp [dot]

/-- **Proposition 5.21 with (5.48), on smooth tests**: `SmoothUnitBallGradientGFFMajorant`. The
law `P` is that of `(∇Ψ, X)`, with `∇Ψ` the sample of (5.49)
(`exists_isGradientGFFLaw_of_posSemidef`) and `X` its majorant; `W(F)` is the `L²` limit of the
pairings (`gffLimit`, Definition 5.8). The constant is `C₀ (|I|^{1/2} + 1)` with `C₀` that of
Exercise 5.20: departure from the printed proof (erratum E-5.21-U), (5.48) by comparison with a white noise of
covariance `|Q| I` (`IsGradientGFFLaw.exists_majorant`). The case `d = 0` is trivial. -/
theorem smoothUnitBallGradientGFFMajorant : SmoothUnitBallGradientGFFMajorant := by
  intro d α hα
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨1, one_pos, fun A _ _ Q _ => ?_⟩
    have hP2 : ∀ᵐ w ∂Measure.dirac ((0 : VecNoiseSample 0), (0 : ℝ)), w.2 = 0 :=
      (ae_dirac_iff (measurableSet_eq_fun measurable_snd measurable_const)).2 rfl
    refine ⟨Measure.dirac ((0 : VecNoiseSample 0), (0 : ℝ)), inferInstance,
      ⟨fun _ _ => 0, ⟨fun _ => measurable_const, fun c F G => Eventually.of_forall fun w => by
        simp, fun F => ⟨0, isHelmholtzProjection_dim_zero A _ _, ?_⟩⟩,
        fun f F _ => Eventually.of_forall fun w => by simp [vecPairing]⟩,
      Eventually.of_forall fun w f _ => by simp [vecPairing], fun θ hθ => ?_, ?_⟩
    · simp [dot, gaussianReal_zero_var]
    · have hθ0 : 0 < θ := lt_of_le_of_lt (by positivity) hθ
      refine ⟨measurable_snd, two_pos, hθ0, ?_⟩
      have hmeas : Measurable fun ω : VecNoiseSample 0 × ℝ =>
          ENNReal.ofReal (Real.exp ((θ⁻¹ * max ω.2 0) ^ (2 : ℝ))) := by fun_prop
      rw [lintegral_dirac' _ hmeas]
      simp
    · filter_upwards [hP2] with w hw f _ _
      simp [vecPairing, hw]
  obtain ⟨C₀, hC₀, hwn⟩ := smoothUnitBallVectorWhiteNoiseMajorant d α hα
  refine ⟨C₀ * (Real.sqrt (matrixSize (1 : Mat d)) + 1), by positivity, fun A hA hell Q hQ => ?_⟩
  have hsym : A.IsSymm := hA
  have ha : ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (A.mulVec ξ) := hell
  obtain ⟨μ, hμ⟩ := exists_isGradientGFFLaw_of_posSemidef hd hsym ha hQ
  set c := matrixSize Q with hcdef
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  obtain ⟨X, hXm, hXos, hXb⟩ :=
    hμ.exists_majorant hd hsym ha hQ (hwn (c • 1) (Matrix.PosSemidef.one.smul hc0))
  have := hμ.1
  set φ : VecNoiseSample d → VecNoiseSample d × ℝ := fun s => (s, X s) with hφdef
  have hφ : Measurable φ := measurable_id.prodMk hXm
  have hP : IsProbabilityMeasure (μ.map φ) :=
    (Measure.isProbabilityMeasure_map_iff hφ.aemeasurable).2 inferInstance
  have hfst : (μ.map φ).map Prod.fst = μ := by
    rw [Measure.map_map measurable_fst hφ]
    exact Measure.map_id
  have tr : ∀ {p : VecNoiseSample d → Prop}, (∀ᵐ s ∂μ, p s) → ∀ᵐ w ∂μ.map φ, p w.1 :=
    fun {p} h => ae_of_ae_map (p := p) measurable_fst.aemeasurable (by rw [hfst]; exact h)
  refine ⟨μ.map φ, hP, ⟨fun F w => gffLimit F w.1, ⟨fun F => (measurable_gffLimit F).comp
    measurable_fst, fun c' F G => ?_, fun F => ?_⟩, fun f F hF => ?_⟩, ?_, fun θ hθ => ?_, ?_⟩
  · filter_upwards [tr (hμ.gffLimit_smul_add hd hsym ha hQ c' F G)] with w hw
    simpa using hw
  · obtain ⟨G, hG, hlaw⟩ := hμ.map_gffLimit hd hsym ha hQ F
    refine ⟨G, hG, ?_⟩
    calc (μ.map φ).map (fun w => gffLimit F w.1)
        = ((μ.map φ).map Prod.fst).map (gffLimit F) := by
          rw [Measure.map_map (measurable_gffLimit F) measurable_fst]
          rfl
      _ = _ := by rw [hfst, hlaw]
  · filter_upwards [tr (hμ.gffLimit_ae_eq hd hsym ha hQ f F hF)] with w hw
    exact hw
  · exact tr (hμ.ae_forall_eq_zero_of_div hd hsym ha)
  · have hm : matrixSize (c • (1 : Mat d)) = c * matrixSize (1 : Mat d) := by
      rw [matrixSize_smul, abs_of_nonneg hc0]
    have hlt : C₀ * Real.sqrt (matrixSize (c • (1 : Mat d))) < θ := by
      rw [hm, Real.sqrt_mul hc0]
      refine lt_of_le_of_lt ?_ hθ
      have h1 : 0 ≤ C₀ * Real.sqrt c := mul_nonneg hC₀.le (Real.sqrt_nonneg _)
      nlinarith
    obtain ⟨-, hs, hθ0, hint⟩ := hXos θ hlt
    refine ⟨measurable_snd, hs, hθ0, ?_⟩
    have hmeas : Measurable fun ω : VecNoiseSample d × ℝ =>
        ENNReal.ofReal (Real.exp ((θ⁻¹ * max ω.2 0) ^ (2 : ℝ))) := by fun_prop
    rw [lintegral_map hmeas hφ]
    exact hint
  · exact ae_map_graph hXm hXb

end QSH.WhiteNoise
