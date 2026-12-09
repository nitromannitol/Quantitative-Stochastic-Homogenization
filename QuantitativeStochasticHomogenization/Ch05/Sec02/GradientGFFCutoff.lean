import QuantitativeStochasticHomogenization.Ch05.Sec02.ConstantCoefficientGreenSteps
import QuantitativeStochasticHomogenization.Ch05.Sec02.VectorWhiteNoiseMajorant
import QuantitativeStochasticHomogenization.Ch03.Sec04.EuclideanNormToLp
import QuantitativeStochasticHomogenization.Ch03.Sec04.CoordinateNormBound

/-!
# Proposition 5.21: the cut-off projection `χ_r P_ā` on tests

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Proposition 5.21, (5.49)–(5.50). For `f ∈ C_c^∞(ℝ^d; ℝ^d)`, `P_ā f = ∇u_f` with
`u_f = constantCoefficientPotential ā f`, and the book sets `∇_r(f) := W(χ_r P_ā f)`. This file
makes `f ↦ χ_r P_ā f` a continuous linear map of vector tests and `∇_r` a potential field.

* (fill) Iterated coordinate derivatives `iterCoordDeriv m s h = ∂_{s_0} ⋯ ∂_{s_{m-1}} h`, with
  `iteratedFDeriv ℝ m h x (e_{s_0}, …, e_{s_{m-1}}) = iterCoordDeriv m s h x` and
  `‖iteratedFDeriv ℝ m h x‖ ≤ Σ_s |iterCoordDeriv m s h x|`.
* (fill) The derivatives commute with the potential: `∂^s u_F = u_{∂^s F}`.
* (fill) The near-field bound `|u_F(x)| ≤ c(R, S) sup |F|` for `F` supported in `‖y‖ ≤ R` and
  `‖x‖ ≤ S`, from the local integrability of the kernel `∇Γ_ā`.
  These three are the "standard estimates for the Poisson equation" behind
  `f ∈ C_c^∞ ⟹ P_ā f ∈ C^∞`.
* `euclideanCutoff r = χ_r`: the Euclidean cutoff (`χ ≡ 1` on `B₁`, `χ ≡ 0` outside `B₂`,
  Euclidean balls), from Mathlib's `ContDiffBump` on `EuclideanSpace ℝ (Fin d)`.
* `cutoffPotentialGradCLM`: `g ↦ χ_r ∂_i u_{g e_j}` as a continuous linear map of tests;
  `cutoffProjection`: `f ↦ χ_r P_ā f` on vector tests (`cutoffProjection_apply`);
  `cutoffGradientField w f = W(χ_r P_ā f)`, the field `∇_r`, and
  `cutoffGradientField_eq_zero_of_div_eq_zero`: `∇·f = 0 ⟹ ∇_r(f) = 0` for every sample.
-/

open MeasureTheory Filter Set
open scoped Topology Distributions

noncomputable section

namespace QSH.WhiteNoise

variable {d : ℕ}

/-! ## The Euclidean cutoff `χ` -/

/-- Mathlib's smooth bump on `EuclideanSpace ℝ (Fin d)`, equal to `1` on the Euclidean ball of
radius `1` and to `0` outside the Euclidean ball of radius `2`. -/
def euclideanCutoffBump (d : ℕ) : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
  ⟨1, 2, one_pos, one_lt_two⟩

/-- **The cutoff of the proof of Proposition 5.21**: `χ ∈ C_c^∞(ℝ^d)`, `0 ≤ χ ≤ 1`, `χ ≡ 1` on
`B₁`, `χ ≡ 0` outside `B₂` (Euclidean balls), and `χ_r = χ(r⁻¹ ·)`. -/
def euclideanCutoff (r : ℝ) (x : Vec d) : ℝ :=
  euclideanCutoffBump d ((EuclideanSpace.equiv (Fin d) ℝ).symm (r⁻¹ • x))

private theorem norm_equiv_symm_eq (x : Vec d) :
    ‖(EuclideanSpace.equiv (Fin d) ℝ).symm x‖ = euclideanNorm x := by
  rw [euclideanNorm_eq_norm_toLp]
  rfl

private theorem norm_le_euclideanNorm' (v : Vec d) : ‖v‖ ≤ euclideanNorm v :=
  (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => by
    rw [Real.norm_eq_abs]
    exact coordinate_abs_le_euclideanNorm v i

theorem contDiff_euclideanCutoff (r : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (euclideanCutoff (d := d) r) :=
  (euclideanCutoffBump d).contDiff.comp
    ((EuclideanSpace.equiv (Fin d) ℝ).symm.contDiff.comp (contDiff_const_smul r⁻¹))

theorem euclideanCutoff_nonneg (r : ℝ) (x : Vec d) : 0 ≤ euclideanCutoff r x :=
  (euclideanCutoffBump d).nonneg

theorem euclideanCutoff_le_one (r : ℝ) (x : Vec d) : euclideanCutoff r x ≤ 1 :=
  (euclideanCutoffBump d).le_one

private theorem norm_equiv_symm_smul {r : ℝ} (hr : 0 < r) (x : Vec d) :
    ‖(EuclideanSpace.equiv (Fin d) ℝ).symm (r⁻¹ • x)‖ = r⁻¹ * euclideanNorm x := by
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr), norm_equiv_symm_eq]

/-- `χ_r ≡ 1` on the Euclidean ball `|x| ≤ r`. -/
theorem euclideanCutoff_eq_one {r : ℝ} (hr : 0 < r) {x : Vec d} (hx : euclideanNorm x ≤ r) :
    euclideanCutoff r x = 1 := by
  refine (euclideanCutoffBump d).one_of_mem_closedBall ?_
  rw [Metric.mem_closedBall, dist_zero_right, norm_equiv_symm_smul hr]
  change r⁻¹ * euclideanNorm x ≤ 1
  rw [inv_mul_le_iff₀ hr, mul_one]
  exact hx

/-- `χ_r ≡ 0` outside the Euclidean ball `|x| < 2r`. -/
theorem euclideanCutoff_eq_zero {r : ℝ} (hr : 0 < r) {x : Vec d} (hx : 2 * r ≤ euclideanNorm x) :
    euclideanCutoff r x = 0 := by
  refine (euclideanCutoffBump d).zero_of_le_dist ?_
  rw [dist_zero_right, norm_equiv_symm_smul hr]
  change 2 ≤ r⁻¹ * euclideanNorm x
  rw [le_inv_mul_iff₀ hr]
  linarith

/-- `χ_r ≡ 0` where `‖x‖ ≥ 2r` for the sup norm of `Vec d`, since `‖x‖ ≤ |x|`. -/
theorem euclideanCutoff_eq_zero_of_norm {r : ℝ} (hr : 0 < r) {x : Vec d} (hx : 2 * r ≤ ‖x‖) :
    euclideanCutoff r x = 0 :=
  euclideanCutoff_eq_zero hr (hx.trans (norm_le_euclideanNorm' x))

theorem hasCompactSupport_euclideanCutoff {r : ℝ} (hr : 0 < r) :
    HasCompactSupport (euclideanCutoff (d := d) r) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Vec d) (2 * r)) fun x hx => ?_
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
  exact euclideanCutoff_eq_zero_of_norm hr hx.le

/-! ## Iterated coordinate derivatives (fill) -/

/-- `iterCoordDeriv m s h = ∂_{s_0} ⋯ ∂_{s_{m-1}} h` (the last coordinate is applied first). -/
def iterCoordDeriv : (m : ℕ) → (Fin m → Fin d) → (Vec d → ℝ) → Vec d → ℝ
  | 0, _, h => h
  | m + 1, s, h => iterCoordDeriv m (Fin.init s) (coordinateDerivative (s (Fin.last m)) h)

theorem contDiff_iterCoordDeriv (m : ℕ) : ∀ (s : Fin m → Fin d) {h : Vec d → ℝ},
    ContDiff ℝ (⊤ : ℕ∞) h → ContDiff ℝ (⊤ : ℕ∞) (iterCoordDeriv m s h) := by
  induction m with
  | zero => exact fun _ _ hh => hh
  | succ m ih => exact fun s _ hh => ih _ (contDiff_coordinateDerivative hh _)

theorem tsupport_iterCoordDeriv_subset (m : ℕ) : ∀ (s : Fin m → Fin d) (h : Vec d → ℝ),
    tsupport (iterCoordDeriv m s h) ⊆ tsupport h := by
  induction m with
  | zero => exact fun _ _ => subset_rfl
  | succ m ih =>
    exact fun s h => (ih _ _).trans (tsupport_coordinateDerivative_subset h _)

theorem iterCoordDeriv_eq_zero_of_notMem (m : ℕ) (s : Fin m → Fin d) {h : Vec d → ℝ} {y : Vec d}
    (hy : y ∉ tsupport h) : iterCoordDeriv m s h y = 0 :=
  image_eq_zero_of_notMem_tsupport fun h' => hy (tsupport_iterCoordDeriv_subset m s h h')

/-- `∂_i (c h) = c ∂_i h` for smooth `h`. -/
theorem coordinateDerivative_const_mul_of_contDiff {h : Vec d → ℝ}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (c : ℝ) (i : Fin d) :
    coordinateDerivative i (fun z => c * h z) = fun y => c * coordinateDerivative i h y := by
  funext y
  simp only [coordinateDerivative]
  rw [fderiv_const_mul ((hh.differentiable (by simp)) y)]
  rfl

theorem iterCoordDeriv_const_mul (c : ℝ) (m : ℕ) : ∀ (s : Fin m → Fin d) {h : Vec d → ℝ},
    ContDiff ℝ (⊤ : ℕ∞) h →
      iterCoordDeriv m s (fun z => c * h z) = fun y => c * iterCoordDeriv m s h y := by
  induction m with
  | zero => exact fun _ _ _ => rfl
  | succ m ih =>
    intro s h hh
    change iterCoordDeriv m _ (coordinateDerivative _ fun z => c * h z) = _
    rw [coordinateDerivative_const_mul_of_contDiff hh]
    exact ih _ (contDiff_coordinateDerivative hh _)

/-- `∂^s ∂_i g = ∂^{(s, i)} g`. -/
theorem iterCoordDeriv_coordinateDerivative (m : ℕ) (s : Fin m → Fin d) (i : Fin d)
    (h : Vec d → ℝ) :
    iterCoordDeriv m s (coordinateDerivative i h) =
      iterCoordDeriv (m + 1) (Fin.snoc (α := fun _ => Fin d) s i) h := by
  simp only [iterCoordDeriv, Fin.init_snoc, Fin.snoc_last]

private theorem norm_unitVector_le (i : Fin d) : ‖unitVector (d := d) i‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_
  by_cases h : j = i
  · subst h; simp [unitVector]
  · simp [unitVector, h]

/-- The iterated derivative on unit vectors is the iterated coordinate derivative. -/
theorem iteratedFDeriv_apply_unitVector (m : ℕ) : ∀ (s : Fin m → Fin d) {h : Vec d → ℝ},
    ContDiff ℝ (⊤ : ℕ∞) h → ∀ x : Vec d,
      iteratedFDeriv ℝ m h x (fun k => unitVector (s k)) = iterCoordDeriv m s h x := by
  induction m with
  | zero => intro s h hh x; simp [iterCoordDeriv]
  | succ m ih =>
    intro s h hh x
    rw [iteratedFDeriv_succ_apply_right]
    have hf : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ h) := hh.fderiv_right (by simp)
    have key := (ContinuousLinearMap.apply ℝ ℝ (unitVector (d := d) (s (Fin.last m)))
      ).iteratedFDeriv_comp_left (hf.contDiffAt (x := x)) (i := m) (by exact_mod_cast le_top)
    have e : (ContinuousLinearMap.apply ℝ ℝ (unitVector (d := d) (s (Fin.last m)))) ∘
        fderiv ℝ h = coordinateDerivative (s (Fin.last m)) h := rfl
    rw [e] at key
    change _ = iterCoordDeriv m (Fin.init s) (coordinateDerivative (s (Fin.last m)) h) x
    rw [← ih (Fin.init s) (contDiff_coordinateDerivative hh _) x, key]
    rfl

theorem abs_iterCoordDeriv_le (m : ℕ) (s : Fin m → Fin d) {h : Vec d → ℝ}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (x : Vec d) :
    |iterCoordDeriv m s h x| ≤ ‖iteratedFDeriv ℝ m h x‖ := by
  rw [← iteratedFDeriv_apply_unitVector m s hh x, ← Real.norm_eq_abs]
  refine ((iteratedFDeriv ℝ m h x).le_opNorm _).trans ?_
  have : ∏ k, ‖unitVector (d := d) (s k)‖ ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun k _ => norm_unitVector_le _
  simpa using mul_le_mul_of_nonneg_left this (norm_nonneg (iteratedFDeriv ℝ m h x))

/-- `‖D^m h(x)‖ ≤ Σ_s |∂^s h(x)|`. -/
theorem norm_iteratedFDeriv_le_sum (m : ℕ) {h : Vec d → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    (x : Vec d) :
    ‖iteratedFDeriv ℝ m h x‖ ≤ ∑ s : Fin m → Fin d, |iterCoordDeriv m s h x| := by
  refine ContinuousMultilinearMap.opNorm_le_bound
    (Finset.sum_nonneg fun _ _ => abs_nonneg _) fun v => ?_
  have hv : v = fun k => ∑ j, v k j • unitVector (d := d) j := funext fun k => by
    funext i
    simp [unitVector, Finset.sum_apply, Pi.single_apply]
  calc ‖iteratedFDeriv ℝ m h x v‖ = ‖∑ r : Fin m → Fin d, (∏ k, v k (r k)) •
        iteratedFDeriv ℝ m h x (fun k => unitVector (r k))‖ := by
        conv_lhs => rw [hv, ContinuousMultilinearMap.map_sum]
        simp only [ContinuousMultilinearMap.map_smul_univ]
    _ ≤ ∑ r : Fin m → Fin d, ‖(∏ k, v k (r k)) •
        iteratedFDeriv ℝ m h x (fun k => unitVector (r k))‖ := norm_sum_le _ _
    _ ≤ ∑ r : Fin m → Fin d, |iterCoordDeriv m r h x| * ∏ k, ‖v k‖ :=
        Finset.sum_le_sum fun r _ => by
          rw [norm_smul, iteratedFDeriv_apply_unitVector m r hh x, Real.norm_eq_abs,
            Real.norm_eq_abs, mul_comm, Finset.abs_prod]
          exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
            fun k _ => by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (v k) (r k))
            (abs_nonneg _)
    _ = _ := (Finset.sum_mul _ _ _).symm

/-! ## Commutation with the potential (fill) -/

/-- The field of iterated coordinate derivatives `∂^s F`. -/
def iterCoordDerivField (m : ℕ) (s : Fin m → Fin d) (F : Vec d → Vec d) : Vec d → Vec d :=
  fun y k => iterCoordDeriv m s (fun z => F z k) y

theorem contDiff_iterCoordDerivField (m : ℕ) (s : Fin m → Fin d) {F : Vec d → Vec d}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) : ContDiff ℝ (⊤ : ℕ∞) (iterCoordDerivField m s F) :=
  contDiff_pi.2 fun k => contDiff_iterCoordDeriv m s (contDiff_pi.1 hF k)

private theorem tsupport_apply_subset (F : Vec d → Vec d) (k : Fin d) :
    tsupport (fun z => F z k) ⊆ tsupport F :=
  closure_mono fun z hz h => hz (by simp only [h]; rfl)

theorem hasCompactSupport_iterCoordDerivField (m : ℕ) (s : Fin m → Fin d) {F : Vec d → Vec d}
    (hFc : HasCompactSupport F) : HasCompactSupport (iterCoordDerivField m s F) :=
  HasCompactSupport.intro hFc.isCompact fun _y hy => funext fun k =>
    iterCoordDeriv_eq_zero_of_notMem m s fun h => hy (tsupport_apply_subset F k h)

section Potential

variable {a : Mat d} (hd : 0 < d) (hsym : a.IsSymm)
  (ha : ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (a.mulVec ξ))
include hd hsym ha

/-- `∂^s u_F = u_{∂^s F}` for `F ∈ C_c^∞`. -/
theorem iterCoordDeriv_constantCoefficientPotential (m : ℕ) : ∀ (s : Fin m → Fin d)
    {F : Vec d → Vec d}, ContDiff ℝ (⊤ : ℕ∞) F → HasCompactSupport F →
      iterCoordDeriv m s (constantCoefficientPotential a F) =
        constantCoefficientPotential a (iterCoordDerivField m s F) := by
  induction m with
  | zero => exact fun _ _ _ _ => rfl
  | succ m ih =>
    intro s F hF hFc
    change iterCoordDeriv m _ (coordinateDerivative _ (constantCoefficientPotential a F)) = _
    rw [coordinateDerivative_constantCoefficientPotential hd hsym ha hF hFc,
      ih _ (contDiff_coordDerivField hF _) (hasCompactSupport_coordDerivField hFc _)]
    rfl

omit hd in
/-- (5.46) makes `ā` positive definite. -/
theorem posDef_of_ellipticity : a.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.2 hsym)
    fun x hx => ?_
  have h0 : 0 ≤ euclideanSq x := euclideanSq_nonneg x
  have h1 : 0 < euclideanSq x :=
    lt_of_le_of_ne h0 fun h => hx (PDE.vecNormSq_eq_zero h.symm)
  have h2 := h1.trans_le (ha x)
  simpa [dot, dotProduct, Matrix.mulVec] using h2

/-- **The near-field bound** (fill): `|u_F(x)| ≤ c sup |F|` for `F` supported in `‖y‖ ≤ R` and
`‖x‖ ≤ S`, by the local integrability of the kernel `∇Γ_ā`. -/
theorem exists_abs_constantCoefficientPotential_le_near (R S : ℝ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ F : Vec d → Vec d, Continuous F → HasCompactSupport F →
      (∀ y, F y ≠ 0 → ‖y‖ ≤ R) → ∀ M : ℝ, (∀ y k, |F y k| ≤ M) →
        ∀ x : Vec d, ‖x‖ ≤ S → |constantCoefficientPotential a F x| ≤ c * M := by
  obtain ⟨T, hT, hdet⟩ := PDE.MatChange.exists_factor (posDef_of_ellipticity hsym ha)
  set ρ := |R| + |S| + 1 with hρ
  let ψ : ContDiffBump (0 : Vec d) := ⟨ρ, ρ + 1, by positivity, by linarith⟩
  set E : Fin d → Vec d → ℝ := fun k z => PDE.newtonKernelMat a z k with hE
  have hint : ∀ k, Integrable fun z => |E k z| * ψ (-z) := by
    intro k
    have h := PDE.MatChange.integrable_vecDot_newtonKernelMat_sub hd hT hdet
      (F := fun y => ψ y • unitVector k) (ψ.continuous.smul continuous_const)
      (ψ.hasCompactSupport.smul_right (f' := fun _ => unitVector k)) 0
    have h2 : Integrable fun y => E k (-y) * ψ y := by
      refine h.congr (Eventually.of_forall fun y => ?_)
      simp [PDE.vecDot, unitVector, Pi.single_apply, E, mul_comm]
    have h3 := (h2.comp_neg).abs
    refine h3.congr (Eventually.of_forall fun z => ?_)
    simp only [neg_neg]
    rw [abs_mul, abs_of_nonneg (ψ.nonneg' _)]
  refine ⟨∑ k, ∫ z, |E k z| * ψ (-z), Finset.sum_nonneg fun k _ =>
    integral_nonneg fun z => mul_nonneg (abs_nonneg _) (ψ.nonneg' _), ?_⟩
  intro F hF hFc hFR M hM x hx
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 ⟨0, hd⟩)
  have hgi : Integrable fun y => (∑ k, |E k (x - y)| * ψ (-(x - y))) * M :=
    (integrable_finsetSum _ fun k _ => (hint k).comp_sub_left x).mul_const M
  unfold constantCoefficientPotential PDE.newtonPotentialMat
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hgi (Eventually.of_forall fun y => ?_)).trans_eq ?_
  · rw [Real.norm_eq_abs, PDE.vecDot, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [abs_mul]
    by_cases hy : F y = 0
    · simp only [hy, Pi.zero_apply, abs_zero, mul_zero]
      exact mul_nonneg (mul_nonneg (abs_nonneg _) (ψ.nonneg' _)) hM0
    · have hyR := hFR y hy
      have hψ : ψ (-(x - y)) = 1 := by
        refine ψ.one_of_mem_closedBall ?_
        rw [Metric.mem_closedBall, dist_zero_right, norm_neg]
        calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le _ _
          _ ≤ ρ := by rw [hρ]; linarith [le_abs_self R, le_abs_self S]
      rw [hψ, mul_one]
      exact mul_le_mul_of_nonneg_left (hM y k) (abs_nonneg _)
  · rw [integral_mul_const, integral_finsetSum _ fun k _ => (hint k).comp_sub_left x]
    congr 1
    exact Finset.sum_congr rfl fun k _ =>
      integral_sub_left_eq_self (fun z => |E k z| * ψ (-z)) volume x

/-! ## The map `g ↦ χ_r ∂_i u_{g e_j}` -/

omit hd hsym ha in
/-- `χ_r ∂_i u_{g e_j}`. -/
def cutoffPotentialGrad (a : Mat d) (r : ℝ) (i j : Fin d) (g : Vec d → ℝ) : Vec d → ℝ :=
  fun x => euclideanCutoff r x *
    coordinateDerivative i (constantCoefficientPotential a fun y => g y • unitVector j) x

omit hd hsym ha in
theorem contDiff_smul_unitVector {g : Vec d → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (j : Fin d) :
    ContDiff ℝ (⊤ : ℕ∞) fun y => g y • unitVector (d := d) j :=
  hg.smul contDiff_const

omit hd hsym ha in
theorem hasCompactSupport_smul_unitVector {g : Vec d → ℝ} (hgc : HasCompactSupport g)
    (j : Fin d) : HasCompactSupport fun y => g y • unitVector (d := d) j :=
  hgc.smul_right (f' := fun _ => unitVector j)

theorem contDiff_cutoffPotentialGrad (r : ℝ) (i j : Fin d) {g : Vec d → ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hgc : HasCompactSupport g) :
    ContDiff ℝ (⊤ : ℕ∞) (cutoffPotentialGrad a r i j g) :=
  (contDiff_euclideanCutoff r).mul (contDiff_coordinateDerivative
    (contDiff_constantCoefficientPotential hd hsym ha (contDiff_smul_unitVector hg j)
      (hasCompactSupport_smul_unitVector hgc j)) i)

omit hd hsym ha in
theorem cutoffPotentialGrad_eq_zero {r : ℝ} (hr : 0 < r) (i j : Fin d) (g : Vec d → ℝ)
    {x : Vec d} (hx : x ∉ Metric.closedBall (0 : Vec d) (2 * r)) :
    cutoffPotentialGrad a r i j g x = 0 := by
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
  simp [cutoffPotentialGrad, euclideanCutoff_eq_zero_of_norm hr hx.le]

theorem cutoffPotentialGrad_add (r : ℝ) (i j : Fin d) {f g : Vec d → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hgc : HasCompactSupport g) (x : Vec d) :
    cutoffPotentialGrad a r i j (f + g) x =
      cutoffPotentialGrad a r i j f x + cutoffPotentialGrad a r i j g x := by
  have e : (fun y => (f + g) y • unitVector (d := d) j) =
      (fun y => f y • unitVector j) + fun y => g y • unitVector j := by
    funext y; simp [add_smul]
  have hu := constantCoefficientPotential_add hd hsym ha (contDiff_smul_unitVector hf j)
    (hasCompactSupport_smul_unitVector hfc j) (contDiff_smul_unitVector hg j)
    (hasCompactSupport_smul_unitVector hgc j)
  have hdf := (contDiff_constantCoefficientPotential hd hsym ha (contDiff_smul_unitVector hf j)
    (hasCompactSupport_smul_unitVector hfc j)).differentiable (by simp)
  have hdg := (contDiff_constantCoefficientPotential hd hsym ha (contDiff_smul_unitVector hg j)
    (hasCompactSupport_smul_unitVector hgc j)).differentiable (by simp)
  simp only [cutoffPotentialGrad, e, hu, coordinateDerivative]
  rw [fderiv_add (hdf x) (hdg x)]
  simp only [add_apply]
  ring

theorem cutoffPotentialGrad_smul (r : ℝ) (i j : Fin d) (c : ℝ) {g : Vec d → ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hgc : HasCompactSupport g) (x : Vec d) :
    cutoffPotentialGrad a r i j (c • g) x = c * cutoffPotentialGrad a r i j g x := by
  have e : (fun y => (c • g) y • unitVector (d := d) j) = c • fun y => g y • unitVector j := by
    funext y; simp [smul_smul]
  have hdg := (contDiff_constantCoefficientPotential hd hsym ha (contDiff_smul_unitVector hg j)
    (hasCompactSupport_smul_unitVector hgc j)).differentiable (by simp)
  simp only [cutoffPotentialGrad, e, constantCoefficientPotential,
    PDE.MatChange.newtonPotentialMat_smul, coordinateDerivative]
  have hdg' : DifferentiableAt ℝ (PDE.newtonPotentialMat a fun y => g y • unitVector j) x :=
    hdg x
  rw [fderiv_const_smul hdg']
  simp only [smul_apply, smul_eq_mul]
  ring

/-- **The bound on the derivatives** of `χ_r ∂_i u_{g e_j}` on `‖x‖ ≤ 2r` by those of `g`, for
`g` supported in `‖y‖ ≤ R`: Leibniz's rule, `∂^s ∂_i u_{g e_j} = u_{(∂^{(s, i)} g) e_j}` and the
near-field bound. -/
theorem exists_norm_iteratedFDeriv_cutoffPotentialGrad_le {r : ℝ} (hr : 0 < r) (R : ℝ)
    (i j : Fin d) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g →
      tsupport g ⊆ Metric.closedBall 0 R →
      ∀ B : ℝ, (∀ l ≤ k + 1, ∀ y, ‖iteratedFDeriv ℝ l g y‖ ≤ B) →
        ∀ x : Vec d, ‖x‖ ≤ 2 * r →
          ‖iteratedFDeriv ℝ k (cutoffPotentialGrad a r i j g) x‖ ≤ C * B := by
  obtain ⟨c, hc0, hc⟩ := exists_abs_constantCoefficientPotential_le_near hd hsym ha R (2 * r)
  have hχb : ∀ l : ℕ, ∃ b, ∀ x, ‖iteratedFDeriv ℝ l (euclideanCutoff (d := d) r) x‖ ≤ b :=
    fun l => ((contDiff_euclideanCutoff r).continuous_iteratedFDeriv
      (by exact_mod_cast le_top)).bounded_above_of_compact_support
        ((hasCompactSupport_euclideanCutoff hr).iteratedFDeriv l)
  choose b hb using hχb
  refine ⟨∑ l ∈ Finset.range (k + 1), (k.choose l : ℝ) * |b l| * ((d : ℝ) ^ (k - l) * c),
    Finset.sum_nonneg fun l _ => by positivity, ?_⟩
  intro g hg hgc hgR B hB x hx
  have hF₀ := contDiff_smul_unitVector hg j
  have hF₀c := hasCompactSupport_smul_unitVector hgc j
  have hD : ContDiff ℝ (⊤ : ℕ∞) (coordinateDerivative i
      (constantCoefficientPotential a fun y => g y • unitVector j)) :=
    contDiff_coordinateDerivative (contDiff_constantCoefficientPotential hd hsym ha hF₀ hF₀c) i
  have hDb : ∀ m ≤ k, ‖iteratedFDeriv ℝ m (coordinateDerivative i
      (constantCoefficientPotential a fun y => g y • unitVector j)) x‖ ≤ (d : ℝ) ^ m * c * B := by
    intro m hm
    refine (norm_iteratedFDeriv_le_sum m hD x).trans ?_
    have hs : ∀ s : Fin m → Fin d, |iterCoordDeriv m s (coordinateDerivative i
        (constantCoefficientPotential a fun y => g y • unitVector j)) x| ≤ c * B := by
      intro s
      rw [iterCoordDeriv_coordinateDerivative,
        iterCoordDeriv_constantCoefficientPotential hd hsym ha (m + 1) _ hF₀ hF₀c]
      refine hc _ (contDiff_iterCoordDerivField _ _ hF₀).continuous
        (hasCompactSupport_iterCoordDerivField _ _ hF₀c) ?_ B ?_ x hx
      · intro y hy
        by_contra hyR
        apply hy
        funext k'
        refine iterCoordDeriv_eq_zero_of_notMem _ _ fun hmem => hyR ?_
        have hsub : tsupport (fun z => (g z • unitVector (d := d) j) k') ⊆ tsupport g :=
          closure_mono fun z hz h => hz (by simp [h])
        have := hgR (hsub hmem)
        rwa [Metric.mem_closedBall, dist_zero_right] at this
      · intro y k'
        have e : (fun z => (g z • unitVector (d := d) j) k') = fun z => unitVector j k' * g z :=
          funext fun z => by simp [mul_comm]
        change |iterCoordDeriv (m + 1) _ (fun z => (g z • unitVector (d := d) j) k') y| ≤ B
        rw [e, iterCoordDeriv_const_mul _ _ _ hg, abs_mul]
        have hu : |unitVector (d := d) j k'| ≤ 1 := by
          rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm _ k').trans (norm_unitVector_le j)
        calc |unitVector (d := d) j k'| * |iterCoordDeriv (m + 1) _ g y| ≤ 1 * B :=
              mul_le_mul hu ((abs_iterCoordDeriv_le _ _ hg y).trans (hB _ (by omega) y))
                (abs_nonneg _) zero_le_one
          _ = B := one_mul B
    calc ∑ s : Fin m → Fin d, |iterCoordDeriv m s (coordinateDerivative i
          (constantCoefficientPotential a fun y => g y • unitVector j)) x|
        ≤ ∑ _s : Fin m → Fin d, c * B := Finset.sum_le_sum fun s _ => hs s
      _ = (d : ℝ) ^ m * c * B := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          nsmul_eq_mul, Fintype.card_fin]
        push_cast
        ring
  calc ‖iteratedFDeriv ℝ k (cutoffPotentialGrad a r i j g) x‖
      ≤ ∑ l ∈ Finset.range (k + 1), (k.choose l : ℝ) *
          ‖iteratedFDeriv ℝ l (euclideanCutoff (d := d) r) x‖ * ‖iteratedFDeriv ℝ (k - l)
            (coordinateDerivative i (constantCoefficientPotential a fun y => g y • unitVector j))
              x‖ :=
        norm_iteratedFDeriv_mul_le (contDiff_euclideanCutoff r) hD x (by exact_mod_cast le_top)
    _ ≤ ∑ l ∈ Finset.range (k + 1), (k.choose l : ℝ) * |b l| * ((d : ℝ) ^ (k - l) * c * B) :=
        Finset.sum_le_sum fun l _ => mul_le_mul (mul_le_mul_of_nonneg_left
          ((hb l x).trans (le_abs_self _)) (Nat.cast_nonneg _)) (hDb (k - l) (by omega))
          (norm_nonneg _) (by positivity)
    _ = _ := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ => by ring

omit hd hsym ha in
/-- The closed ball `‖x‖ ≤ ρ` as a compact set. -/
def closedBallCompacts (ρ : ℝ) : TopologicalSpace.Compacts (Vec d) :=
  ⟨Metric.closedBall 0 ρ, isCompact_closedBall _ _⟩

/-- `χ_r ∂_i u_{g e_j}` as a test. -/
def cutoffPotentialGradTest {r : ℝ} (hr : 0 < r) (i j : Fin d) (g : NoiseTest d) :
    NoiseTest d where
  toFun := cutoffPotentialGrad a r i j g
  contDiff' := contDiff_cutoffPotentialGrad hd hsym ha r i j g.contDiff g.hasCompactSupport
  hasCompactSupport' := HasCompactSupport.intro (isCompact_closedBall (0 : Vec d) (2 * r))
    fun _ hx => cutoffPotentialGrad_eq_zero hr i j g hx
  tsupport_subset' := by simp

/-- **`g ↦ χ_r ∂_i u_{g e_j}`, a continuous linear map of tests.** On each `𝓓_K` it factors
through `𝓓_{B_{2r}}`, with the bound `exists_norm_iteratedFDeriv_cutoffPotentialGrad_le`. -/
def cutoffPotentialGradCLM {r : ℝ} (hr : 0 < r) (i j : Fin d) : NoiseTest d →L[ℝ] NoiseTest d :=
  TestFunction.mkCLM ℝ (cutoffPotentialGradTest hd hsym ha hr i j)
    (fun f g => TestFunction.ext fun x => by
      change cutoffPotentialGrad a r i j ⇑(f + g) x = _
      rw [FunLike.coe_add]
      exact cutoffPotentialGrad_add hd hsym ha r i j f.contDiff f.hasCompactSupport g.contDiff
        g.hasCompactSupport x)
    (fun c f => TestFunction.ext fun x => by
      change cutoffPotentialGrad a r i j ⇑(c • f) x = c • cutoffPotentialGrad a r i j f x
      rw [FunLike.coe_smul, smul_eq_mul]
      exact cutoffPotentialGrad_smul hd hsym ha r i j c f.contDiff f.hasCompactSupport x)
    fun K hK => by
      obtain ⟨R, hR⟩ :=
        (Metric.isBounded_iff_subset_closedBall (0 : Vec d)).1 K.isCompact.isBounded
      let L : 𝓓_{K}(Vec d, ℝ) →L[ℝ] 𝓓_{closedBallCompacts (2 * r)}(Vec d, ℝ) :=
        ContDiffMapSupportedIn.mkCLM ℝ (fun f => cutoffPotentialGrad a r i j f)
          (fun f g x => by
            rw [FunLike.coe_add]
            exact cutoffPotentialGrad_add hd hsym ha r i j f.contDiff f.compact_supp g.contDiff
              g.compact_supp x)
          (fun c f x => by
            rw [FunLike.coe_smul, smul_eq_mul]
            exact cutoffPotentialGrad_smul hd hsym ha r i j c f.contDiff f.compact_supp x)
          (fun f => contDiff_cutoffPotentialGrad hd hsym ha r i j f.contDiff f.compact_supp)
          (fun f x hx => cutoffPotentialGrad_eq_zero hr i j f hx)
          fun l _ => by
            obtain ⟨C, hC0, hC⟩ :=
              exists_norm_iteratedFDeriv_cutoffPotentialGrad_le hd hsym ha hr R i j l
            refine ⟨Finset.range (l + 2), C, hC0, fun f x hx => ?_⟩
            refine hC f f.contDiff f.compact_supp (f.tsupport_subset.trans hR) _
              (fun l' hl' y => ?_) x ?_
            · exact (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℝ).trans
                (Seminorm.le_finset_sup_apply (Finset.mem_range.2 (by omega)))
            · have hx' : x ∈ Metric.closedBall (0 : Vec d) (2 * r) := hx
              rwa [Metric.mem_closedBall, dist_zero_right] at hx'
      have e : cutoffPotentialGradTest hd hsym ha hr i j ∘ TestFunction.ofSupportedIn hK =
          TestFunction.ofSupportedInCLM ℝ (K := closedBallCompacts (2 * r))
            (by simp) ∘ L :=
        funext fun f => TestFunction.ext fun x => rfl
      rw [e]
      exact (TestFunction.ofSupportedInCLM ℝ _).continuous.comp L.continuous

theorem cutoffPotentialGradCLM_apply {r : ℝ} (hr : 0 < r) (i j : Fin d) (g : NoiseTest d)
    (x : Vec d) : cutoffPotentialGradCLM hd hsym ha hr i j g x = cutoffPotentialGrad a r i j g x :=
  rfl

/-! ## The cut-off projection on vector tests and the field `∇_r` -/

/-- **`f ↦ χ_r P_ā f` on vector tests**: `(T_r f)_i = Σ_j χ_r ∂_i u_{f_j e_j} = χ_r ∂_i u_f`
(`cutoffProjection_apply`). -/
def cutoffProjection {r : ℝ} (hr : 0 < r) :
    (Fin d → NoiseTest d) →L[ℝ] (Fin d → NoiseTest d) :=
  ContinuousLinearMap.pi fun i => ∑ j, (cutoffPotentialGradCLM hd hsym ha hr i j).comp
    (ContinuousLinearMap.proj j)

omit hd hsym ha in
private theorem testFunction_finsetSum_apply {ι : Type*} (s : Finset ι) (φ : ι → NoiseTest d)
    (x : Vec d) :
    (∑ j ∈ s, φ j) x = ∑ j ∈ s, φ j x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hjs ih => rw [Finset.sum_insert hjs, Finset.sum_insert hjs, add_apply, ih]

theorem cutoffProjection_apply {r : ℝ} (hr : 0 < r) (f : Fin d → NoiseTest d) (i : Fin d)
    (x : Vec d) :
    cutoffProjection hd hsym ha hr f i x = euclideanCutoff r x *
      coordinateDerivative i (constantCoefficientPotential a fun y k => f k y) x := by
  have hF : ∀ j, ContDiff ℝ (⊤ : ℕ∞) fun y => f j y • unitVector (d := d) j := fun j =>
    contDiff_smul_unitVector (f j).contDiff j
  have hFc : ∀ j, HasCompactSupport fun y => f j y • unitVector (d := d) j := fun j =>
    hasCompactSupport_smul_unitVector (f j).hasCompactSupport j
  have e : (fun y k => f k y) = ∑ j, (1 : ℝ) • fun y => f j y • unitVector (d := d) j := by
    funext y k
    simp [Finset.sum_apply, unitVector, Pi.single_apply]
  have hu := constantCoefficientPotential_sum hd hsym ha (a := a) Finset.univ (fun _ => 1) hF hFc
  have hdiff : ∀ j, Differentiable ℝ (constantCoefficientPotential a
      fun y => f j y • unitVector (d := d) j) := fun j =>
    (contDiff_constantCoefficientPotential hd hsym ha (hF j) (hFc j)).differentiable (by simp)
  change (∑ j, (cutoffPotentialGradCLM hd hsym ha hr i j).comp (ContinuousLinearMap.proj j)) f x
    = _
  rw [sum_apply, testFunction_finsetSum_apply, e, hu]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    cutoffPotentialGradCLM_apply, cutoffPotentialGrad, one_smul, coordinateDerivative]
  rw [← Finset.mul_sum]
  congr 1
  have hsum : (∑ j, constantCoefficientPotential a fun y => f j y • unitVector (d := d) j) =
      fun z => ∑ j, constantCoefficientPotential a (fun y => f j y • unitVector (d := d) j) z :=
    funext fun z => Finset.sum_apply _ _ _
  rw [hsum, fderiv_fun_sum fun j _ => (hdiff j) x]
  simp

/-- The field `∇_r(f) = W(χ_r P_ā f)` of a vector sample `W`. -/
def cutoffGradientField {r : ℝ} (hr : 0 < r) (w : VecNoiseSample d) (f : Fin d → NoiseTest d) :
    ℝ :=
  vecPairing w (cutoffProjection hd hsym ha hr f)

/-- **`∇_r` is a potential field** (AKM, after (5.49)): for every sample, `∇·f = 0` gives
`∇_r(f) = 0`, since then `u_f = 0`. -/
theorem cutoffGradientField_eq_zero_of_div_eq_zero {r : ℝ} (hr : 0 < r) (w : VecNoiseSample d)
    (f : Fin d → NoiseTest d)
    (hdiv : ∀ x, ∑ j, coordinateDerivative j (f j : Vec d → ℝ) x = 0) :
    cutoffGradientField hd hsym ha hr w f = 0 := by
  have hF : ContDiff ℝ (⊤ : ℕ∞) fun y (k : Fin d) => f k y :=
    contDiff_pi.2 fun k => (f k).contDiff
  have hFc : HasCompactSupport fun y (k : Fin d) => f k y :=
    HasCompactSupport.intro (Finset.univ.isCompact_biUnion fun k _ =>
      (f k).hasCompactSupport.isCompact) fun y hy => funext fun k =>
        image_eq_zero_of_notMem_tsupport fun h => hy (Set.mem_iUnion₂.2 ⟨k, Finset.mem_univ k, h⟩)
  have hz : ∀ y, gradient (0 : Vec d → ℝ) y = 0 := fun y => funext fun i => by
    simp [gradient, coordinateDerivative]
  have h0 : (0 : Vec d → ℝ) = constantCoefficientPotential a fun y k => f k y := by
    refine eq_constantCoefficientPotential hd hsym ha contDiff_const HasCompactSupport.zero hF
      hFc fun x => ?_
    rw [hdiv x]
    simp [hz, coordinateDerivative]
  have hT : cutoffProjection hd hsym ha hr f = 0 := by
    funext i
    refine TestFunction.ext fun x => ?_
    rw [cutoffProjection_apply, ← h0]
    simp [coordinateDerivative]
  simp [cutoffGradientField, hT, vecPairing]

end Potential

end QSH.WhiteNoise
