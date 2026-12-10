import QuantitativeStochasticHomogenization.Ch03.Sec02.HarmonicPolynomials
import QuantitativeStochasticHomogenization.Ch03.Sec03.HarmonicPolyDimension

/-!
# The `A`-harmonic polynomials as functions and as algebraic polynomials

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
(3.42) of Theorem 3.8, the dimension of `Ā_k`. The book cites [6, Corollary 2.1.4] for
`dim Ā_k = C(d+k-1, k) + C(d+k-2, k-1)` and does not print a proof. The repository has two forms of
`Ā_k`: the functions `harmonicPolys A k` (polynomials of degree at most `k`, weakly `A`-harmonic on
every ball) and the algebraic space `harmonicPolySpace A k` (the kernel of `∇ · A∇` on the
polynomials of degree at most `k`), whose dimension is the printed count
(`finrank_harmonicPolySpace_eq_choose_add`). This file links the two:

* `coordinateDerivative_eval`: `∂ᵢ (x ↦ P(x)) = (∂ᵢ P)(x)`, so `∇ · A∇ (x ↦ P(x))` is the evaluation
  of `polyDivGrad A P` (`divGrad_eval`);
* a smooth function with classical `∇ · B∇ H = 0` on a bounded open set is weakly `B`-harmonic there
  (`isL2HarmonicOn_of_contDiff`), and conversely a smooth weakly `B`-harmonic function has
  `∇ · B∇ H = 0` almost everywhere (`ae_divGrad_eq_zero_of_isL2HarmonicOn`, through the
  uniqueness of weak derivatives `HasWeakPartialDerivative.ae_eq`);
* hence `x ↦ P(x)` lies in `harmonicPolys A k` exactly when `P ∈ harmonicPolySpace A k`
  (`mem_harmonicPolys_iff`); the evaluation map is injective, and injective modulo almost
  everywhere equality (`eq_zero_of_eval_ae_eq_zero`), so `harmonicPolys A k` is the image of
  `harmonicPolySpace A k` under a linear embedding (`harmonicPolys_eq_image`);
* `dim span Ā_k = C(d+k-1, k) + C(d+k-2, k-1)` for `k ≥ 1` and `= 1` for `k = 0`
  (`finrank_span_harmonicPolys`).
-/

open MeasureTheory Filter Set Module

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ### Derivatives of polynomials -/

/-- The derivative of `x ↦ P(x)` at `x` is `v ↦ ∑ⱼ (∂ⱼ P)(x) vⱼ`. -/
theorem hasFDerivAt_eval_mvPolynomial (P : MvPolynomial (Fin d) ℝ) (x : Vec d) :
    HasFDerivAt (fun y : Vec d => MvPolynomial.eval y P)
      (∑ j, MvPolynomial.eval x (MvPolynomial.pderiv j P) •
        (ContinuousLinearMap.proj j : Vec d →L[ℝ] ℝ)) x := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C, MvPolynomial.pderiv_C, map_zero, zero_smul,
      Finset.sum_const_zero]
    exact hasFDerivAt_const a x
  | add P Q hP hQ =>
    have e : (fun y : Vec d => MvPolynomial.eval y (P + Q)) =
        fun y => MvPolynomial.eval y P + MvPolynomial.eval y Q := funext fun y => map_add _ _ _
    rw [e]
    refine (hP.add hQ).congr_fderiv ?_
    simp only [map_add, add_smul, Finset.sum_add_distrib]
  | mul_X P j hP =>
    have e : (fun y : Vec d => MvPolynomial.eval y (P * MvPolynomial.X j)) =
        fun y => MvPolynomial.eval y P * y j := funext fun y => by simp
    rw [e]
    refine (hP.mul (hasFDerivAt_apply j x)).congr_fderiv ?_
    have hrhs : ∀ i, MvPolynomial.eval x (MvPolynomial.pderiv i (P * MvPolynomial.X j)) =
        MvPolynomial.eval x (MvPolynomial.pderiv i P) * x j +
          if i = j then MvPolynomial.eval x P else 0 := by
      intro i
      rw [Derivation.leibniz, MvPolynomial.pderiv_X]
      by_cases h : i = j
      · subst h; simp only [Pi.single_eq_same, map_add, map_mul, MvPolynomial.eval_X,
          smul_eq_mul, mul_one, ite_true]; ring
      · simp [h, Ne.symm h, mul_comm]
    ext v
    simp only [hrhs]
    simp [add_mul, Finset.sum_add_distrib, Finset.mul_sum, ite_mul]
    ring_nf

/-- `∂ᵢ (x ↦ P(x)) = (∂ᵢ P)(x)`. -/
theorem coordinateDerivative_eval (i : Fin d) (P : MvPolynomial (Fin d) ℝ) (x : Vec d) :
    coordinateDerivative i (fun y => MvPolynomial.eval y P) x =
      MvPolynomial.eval x (MvPolynomial.pderiv i P) := by
  rw [coordinateDerivative, (hasFDerivAt_eval_mvPolynomial P x).fderiv]
  simp [unitVector, Pi.single_apply]

theorem gradient_eval (P : MvPolynomial (Fin d) ℝ) (x : Vec d) :
    gradient (fun y => MvPolynomial.eval y P) x =
      fun i => MvPolynomial.eval x (MvPolynomial.pderiv i P) :=
  funext fun i => coordinateDerivative_eval i P x

/-- `∇ · B∇ (x ↦ P(x))` is the evaluation of `polyDivGrad B P`. -/
theorem divGrad_eval (B : Mat d) (P : MvPolynomial (Fin d) ℝ) (x : Vec d) :
    ∑ j, coordinateDerivative j
        (fun y => B.mulVec (gradient (fun z => MvPolynomial.eval z P) y) j) x =
      MvPolynomial.eval x (polyDivGrad B P) := by
  have e : ∀ j, (fun y => B.mulVec (gradient (fun z => MvPolynomial.eval z P) y) j) =
      fun y => MvPolynomial.eval y (∑ i, B j i • MvPolynomial.pderiv i P) := by
    intro j
    funext y
    simp [gradient_eval, Matrix.mulVec, dotProduct, MvPolynomial.smul_eval]
  simp_rw [e, coordinateDerivative_eval, polyDivGrad_apply]
  simp only [map_sum, Derivation.map_smul, MvPolynomial.smul_eval]

/-! ### Classical and weak `B`-harmonicity of smooth functions -/

theorem contDiff_coordinateDerivative' {f : Vec d → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (i : Fin d) : ContDiff ℝ (⊤ : ℕ∞) (coordinateDerivative i f) :=
  ((contDiff_infty_iff_fderiv.mp hf).2).clm_apply contDiff_const

/-- The classical gradient of a smooth `H` is its weak gradient on every set. -/
theorem hasWeakGradient_of_contDiff {U : Set (Vec d)} {H : Vec d → ℝ}
    (hH : ContDiff ℝ (⊤ : ℕ∞) H) : HasWeakGradient U H (gradient H) := by
  intro i
  refine ⟨hH.continuous.locallyIntegrable.locallyIntegrableOn _,
    (contDiff_coordinateDerivative' hH i).continuous.locallyIntegrable.locallyIntegrableOn _,
    fun ψ hψ => ?_⟩
  exact setIntegral_mul_coordinateDerivative_of_contDiff hH hψ i

/-- `∫_U (B∇H) · ∇ψ = -∫_U (∇ · B∇H) ψ` for a smooth `H` and a test `ψ` in `U`. -/
theorem setIntegral_dot_mulVec_gradient {U : Set (Vec d)} (B : Mat d) {H ψ : Vec d → ℝ}
    (hH : ContDiff ℝ (⊤ : ℕ∞) H) (hψ : IsSpatialTest U ψ) :
    ∫ x in U, dot (B.mulVec (gradient H x)) (gradient ψ x) =
      -∫ x in U, (∑ j, coordinateDerivative j (fun y => B.mulVec (gradient H y) j) x) * ψ x := by
  have hFc : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (fun x => B.mulVec (gradient H x) j) := fun j => by
    simp only [Matrix.mulVec, dotProduct]
    exact ContDiff.sum fun i _ => contDiff_const.mul (contDiff_coordinateDerivative' hH i)
  have hi : ∀ j, Integrable (fun x => B.mulVec (gradient H x) j * coordinateDerivative j ψ x)
      (volume.restrict U) := fun j =>
    (((hFc j).continuous.mul (continuous_coordinateDerivative (hψ.1.of_le (by simp)) j))
      |>.integrable_of_hasCompactSupport (hasCompactSupport_mul_of_right
        (PDE.hasCompactSupport_euclideanCoordDeriv hψ.2.1 j))).integrableOn
  have i1 : ∀ j, Integrable
      (fun x => coordinateDerivative j (fun x => B.mulVec (gradient H x) j) x * ψ x)
      (volume.restrict U) := fun j =>
    (((continuous_coordinateDerivative ((hFc j).of_le (by simp)) j).mul hψ.1.continuous)
      |>.integrable_of_hasCompactSupport (hasCompactSupport_mul_of_right hψ.2.1)).integrableOn
  have hsplit : ∫ x in U, dot (B.mulVec (gradient H x)) (gradient ψ x) =
      ∑ j, ∫ x in U, B.mulVec (gradient H x) j * coordinateDerivative j ψ x := by
    rw [← integral_finsetSum _ fun j _ => hi j]
    rfl
  rw [hsplit, Finset.sum_congr rfl fun j _ =>
    setIntegral_mul_coordinateDerivative_of_contDiff (hFc j) hψ j, Finset.sum_neg_distrib,
    ← integral_finsetSum _ fun j _ => i1 j]
  congr 2
  funext x
  rw [Finset.sum_mul]

/-- **Classical ⇒ weak**: a smooth `H` with `∇ · B∇H = 0` on a measurable `U` contained in a
compact set is weakly `B`-harmonic on `U`. -/
theorem isL2HarmonicOn_of_contDiff {B : Mat d} {U K : Set (Vec d)} (hU : MeasurableSet U)
    (hK : IsCompact K) (hUK : U ⊆ K) {H : Vec d → ℝ} (hH : ContDiff ℝ (⊤ : ℕ∞) H)
    (hdiv : ∀ x ∈ U, ∑ j, coordinateDerivative j (fun y => B.mulVec (gradient H y) j) x = 0) :
    IsL2HarmonicOn B U H := by
  have hgc : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => gradient H x i) := fun i =>
    contDiff_coordinateDerivative' hH i
  refine ⟨memLp_restrict_of_continuous hH.continuous hK hUK hU, gradient H,
    fun i => memLp_restrict_of_continuous (hgc i).continuous hK hUK hU,
    hasWeakGradient_of_contDiff hH, ?_⟩
  have hFc : ∀ j, Continuous (fun x => B.mulVec (gradient H x) j) := fun j => by
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_finsetSum _ fun i _ => continuous_const.mul (hgc i).continuous
  refine ⟨fun j => (hFc j).locallyIntegrable.locallyIntegrableOn _,
    locallyIntegrableOn_const _, fun ψ hψ => ?_⟩
  rw [setIntegral_dot_mulVec_gradient B hH hψ]
  simp only [zero_mul, integral_zero, neg_zero, neg_eq_zero]
  rw [← integral_zero (Vec d) ℝ]
  refine setIntegral_congr_fun hU fun x hx => ?_
  simp only [hdiv x hx, zero_mul]

/-- **Uniqueness of weak derivatives** on an open set: two weak `∂ᵢ` of `f` agree almost
everywhere on `U`. -/
theorem HasWeakPartialDerivative.ae_eq {U : Set (Vec d)} (hU : IsOpen U) {i : Fin d}
    {f g g' : Vec d → ℝ} (hg : HasWeakPartialDerivative U i f g)
    (hg' : HasWeakPartialDerivative U i f g') : ∀ᵐ x, x ∈ U → g x = g' x := by
  have hloc : LocallyIntegrableOn (fun x => g x - g' x) U volume := hg.2.1.sub hg'.2.1
  have h := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun ψ hψs hψc hψU => ?_
  · filter_upwards [h] with x hx hxU
    exact sub_eq_zero.mp (hx hxU)
  have hψ : IsSpatialTest U ψ := ⟨hψs, hψc, hψU⟩
  have e1 := hg.2.2 ψ hψ
  have e2 := hg'.2.2 ψ hψ
  have hint : ∀ {k : Vec d → ℝ}, LocallyIntegrableOn k U volume →
      Integrable (fun x => k x * ψ x) (volume.restrict U) := fun {k} hk => by
    have := hk.integrableOn_compact_subset hψU hψc.isCompact
    have h2 : IntegrableOn (fun x => k x * ψ x) (tsupport ψ) volume :=
      this.mul_continuousOn hψs.continuous.continuousOn hψc.isCompact
    refine (h2.integrable_indicator (isClosed_tsupport ψ).measurableSet).congr ?_ |>.mono_measure
      Measure.restrict_le_self
    refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ tsupport ψ
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx]
      show 0 = k x * ψ x
      rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  have hsupp : ∫ x, ψ x • (g x - g' x) = ∫ x in U, (g x * ψ x - g' x * ψ x) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hψU h)), zero_smul]]
    refine setIntegral_congr_fun hU.measurableSet fun x _ => ?_
    simp only [smul_eq_mul]
    ring
  rw [hsupp, integral_sub (hint hg.2.1) (hint hg'.2.1)]
  linarith

/-- **Weak ⇒ classical**: a smooth weakly `B`-harmonic `H` on an open `U` has `∇ · B∇H = 0`
almost everywhere on `U`. -/
theorem ae_divGrad_eq_zero_of_isL2HarmonicOn {B : Mat d} {U : Set (Vec d)} (hU : IsOpen U)
    {H : Vec d → ℝ} (hH : ContDiff ℝ (⊤ : ℕ∞) H) (hh : IsL2HarmonicOn B U H) :
    ∀ᵐ x, x ∈ U →
      ∑ j, coordinateDerivative j (fun y => B.mulVec (gradient H y) j) x = 0 := by
  obtain ⟨-, gh, -, hgh, hdiv⟩ := hh
  have hae : ∀ᵐ x, x ∈ U → gh x = gradient H x := by
    have h := fun i => (hgh i).ae_eq hU (hasWeakGradient_of_contDiff hH i)
    rw [← ae_all_iff] at h
    filter_upwards [h] with x hx hxU
    exact funext fun i => hx i hxU
  set D : Vec d → ℝ :=
    fun x => ∑ j, coordinateDerivative j (fun y => B.mulVec (gradient H y) j) x with hDdef
  have hDc : Continuous D := by
    refine continuous_finsetSum _ fun j _ => continuous_coordinateDerivative ?_ j
    simp only [Matrix.mulVec, dotProduct]
    exact (ContDiff.sum fun i _ => contDiff_const.mul (contDiff_coordinateDerivative' hH i)).of_le
      (by simp)
  have h := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (f := D)
    ((hDc.locallyIntegrable (μ := volume)).locallyIntegrableOn _) fun ψ hψs hψc hψU => ?_
  · exact h
  have hψ : IsSpatialTest U ψ := ⟨hψs, hψc, hψU⟩
  have h1 := hdiv.2.2 ψ hψ
  simp only [zero_mul, integral_zero, neg_zero] at h1
  have h2 : ∫ x in U, dot (B.mulVec (gh x)) (gradient ψ x) =
      ∫ x in U, dot (B.mulVec (gradient H x)) (gradient ψ x) := by
    refine setIntegral_congr_ae hU.measurableSet ?_
    filter_upwards [hae] with x hx hxU
    rw [hx hxU]
  rw [h2, setIntegral_dot_mulVec_gradient B hH hψ, neg_eq_zero] at h1
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hψU h)), zero_smul]]
  simp only [smul_eq_mul]
  rw [← h1]
  congr 1
  funext x
  ring

/-! ### The two forms of `Ā_k` -/

theorem ball_zero_subset_closedBall (ρ : ℝ) :
    ball (0 : Vec d) ρ ⊆ Metric.closedBall (0 : Vec d) ρ := by
  intro x hx
  have h' : euclideanNorm (x - 0) < ρ := hx
  rw [sub_zero] at h'
  rw [Metric.mem_closedBall, dist_zero_right]
  have hn : ‖x‖ ≤ euclideanNorm x := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    rw [Real.norm_eq_abs]
    exact coordinate_abs_le_euclideanNorm x i
  linarith

/-- A polynomial vanishing almost everywhere is zero. -/
theorem eq_zero_of_eval_ae_eq_zero {P : MvPolynomial (Fin d) ℝ}
    (h : ∀ᵐ x ∂(volume : Measure (Vec d)), MvPolynomial.eval x P = 0) : P = 0 := by
  have hc : Continuous fun x : Vec d => MvPolynomial.eval x P :=
    (PDE.contDiff_eval_mvPolynomial P (n := 0)).continuous
  have h' : (fun x : Vec d => MvPolynomial.eval x P) = fun _ => (0 : ℝ) :=
    (hc.ae_eq_iff_eq volume continuous_const).mp h
  exact MvPolynomial.funext fun x => by simpa using congrFun h' x

/-- **The link**: for `P` of degree at most `k`, `x ↦ P(x)` is in `harmonicPolys A k` exactly when
`P ∈ harmonicPolySpace A k`, that is, `∇ · A∇ P = 0`. -/
theorem mem_harmonicPolys_iff (A : Mat d) {k : ℕ} {P : MvPolynomial (Fin d) ℝ}
    (hP : P.totalDegree ≤ k) :
    (fun x => MvPolynomial.eval x P) ∈ harmonicPolys A k ↔ P ∈ harmonicPolySpace A k := by
  have hPs : ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec d => MvPolynomial.eval x P) :=
    PDE.contDiff_eval_mvPolynomial P
  have hdeg : P ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ k :=
    (MvPolynomial.mem_restrictTotalDegree (Fin d) k P).mpr hP
  constructor
  · rintro ⟨-, hh⟩
    refine ⟨hdeg, ?_⟩
    show polyDivGrad A P = 0
    apply eq_zero_of_eval_ae_eq_zero
    have hn : ∀ n : ℕ, ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ ball (0 : Vec d) ((n : ℝ) + 1) →
        MvPolynomial.eval x (polyDivGrad A P) = 0 := by
      intro n
      filter_upwards [ae_divGrad_eq_zero_of_isL2HarmonicOn (isOpen_ball_zero _) hPs
        (hh ((n : ℝ) + 1) (by positivity))] with x hx hxn
      rw [← divGrad_eval]
      exact hx hxn
    rw [← ae_all_iff] at hn
    filter_upwards [hn] with x hx
    obtain ⟨n, hn'⟩ := exists_nat_gt (euclideanNorm x)
    refine hx n ?_
    show euclideanNorm (x - 0) < (n : ℝ) + 1
    rw [sub_zero]
    linarith
  · rintro ⟨-, hker⟩
    have hker' : polyDivGrad A P = 0 := hker
    refine ⟨⟨P, hP, fun x => rfl⟩, fun ρ hρ => ?_⟩
    refine isL2HarmonicOn_of_contDiff (isOpen_ball_zero ρ).measurableSet (isCompact_closedBall _ _)
      (ball_zero_subset_closedBall ρ) hPs fun x _ => ?_
    rw [divGrad_eval, hker', map_zero]

/-- The evaluation of polynomials as functions on `ℝ^d`, a linear embedding. -/
def polyEvalₗ (d : ℕ) : MvPolynomial (Fin d) ℝ →ₗ[ℝ] (Vec d → ℝ) where
  toFun P := fun x => MvPolynomial.eval x P
  map_add' P Q := funext fun x => by simp
  map_smul' c P := funext fun x => by simp [MvPolynomial.smul_eval]

theorem polyEvalₗ_injective (d : ℕ) : Function.Injective (polyEvalₗ d) := by
  intro P Q h
  exact MvPolynomial.funext fun x => congrFun h x

/-- `harmonicPolys A k` is the image of `harmonicPolySpace A k` under the evaluation. -/
theorem harmonicPolys_eq_image (A : Mat d) (k : ℕ) :
    harmonicPolys A k = (harmonicPolySpace A k).map (polyEvalₗ d) := by
  ext p
  constructor
  · intro hp
    obtain ⟨P, hP, hPe⟩ := hp.1
    have hp' : p = fun x => MvPolynomial.eval x P := funext hPe
    refine ⟨P, ?_, hp'.symm⟩
    rw [hp'] at hp
    exact (mem_harmonicPolys_iff A hP).mp hp
  · rintro ⟨P, hPm, rfl⟩
    have hP : P.totalDegree ≤ k := (MvPolynomial.mem_restrictTotalDegree (Fin d) k P).mp hPm.1
    exact (mem_harmonicPolys_iff A hP).mpr hPm

/-- `dim span Ā_k = dim` of the algebraic `Ā_k`. -/
theorem finrank_span_harmonicPolys_eq (A : Mat d) (k : ℕ) :
    finrank ℝ (Submodule.span ℝ (harmonicPolys A k)) = finrank ℝ (harmonicPolySpace A k) := by
  rw [harmonicPolys_eq_image, Submodule.span_eq]
  exact LinearEquiv.finrank_eq
    (Submodule.equivMapOfInjective (polyEvalₗ d) (polyEvalₗ_injective d) _).symm

/-- **The dimension of `Ā_k`**, the `ā` half of (3.42) for the functions `harmonicPolys`: for `A`
positive definite, `dim span Ā_k = C(d+k-1, k) + C(d+k-2, k-1)` for `k ≥ 1`, and `= 1` for
`k = 0`. -/
theorem finrank_span_harmonicPolys {A : Mat d} (hA : A.PosDef) (hd : 0 < d) (k : ℕ) :
    finrank ℝ (Submodule.span ℝ (harmonicPolys A k)) =
      if k = 0 then 1 else (d + k - 1).choose k + (d + k - 2).choose (k - 1) := by
  rw [finrank_span_harmonicPolys_eq]
  split_ifs with hk
  · subst hk
    rw [harmonicPolySpace_eq_of_le_one A (Nat.zero_le 1), finrank_restrictTotalDegree]
    simp
  · exact finrank_harmonicPolySpace_eq_choose_add hA hd (Nat.one_le_iff_ne_zero.mpr hk)

end QSH
