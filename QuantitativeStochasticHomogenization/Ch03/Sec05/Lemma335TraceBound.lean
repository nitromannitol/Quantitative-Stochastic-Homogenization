import QuantitativeStochasticHomogenization.Ch03.Sec05.Lemma335Duality

/-!
# The bound on the trace of `q` (erratum E-3.35-q of Lemma 3.35)

`exists_traceBound`: for a symmetric `S` with `|ξ|² ⩽ ξ·Sξ ⩽ Λ|ξ|²`, an `S`-harmonic polynomial
`q` with trace `τ` on `∂H_e` (`deg τ ⩽ k`) and `w` vanishing on `B_r ∩ ∂H_e` with
`−∇·(S∇w) = 0` in `E_r`,
`∑_u |τ_u| r^{|u|} ⩽ C(d, k, Λ) ‖q + w‖_{L̲²(E_r)}`.
By `setIntegral_eval_mul_testOp` and `setIntegral_mul_testOp_eq_zero`,
`∫_{E_r} (q + w) L*Φ_ι = −r^{d−2} (Se·e) (G a)_ι` with `a = gramCoeff r τ`, while
`|L*Φ_ι| ⩽ C r⁻²` and `|E_r| ⩽ (2r)^d`; then `sum_abs_le_gramConst_mul`.
-/

open Set Filter Topology MvPolynomial MeasureTheory

noncomputable section

namespace QSH

variable {n k : ℕ}

theorem continuous_testOp_traceTestFn {e : Vec (n + 1)} (he : euclideanNorm e = 1)
    (S : Mat (n + 1)) (r : ℝ) (ι : GramIndex n k) :
    Continuous (testOp S (traceTestFn he r ι)) := by
  have hΦ : ContDiff ℝ (⊤ : ℕ∞) (traceTestFn he r ι) := contDiff_traceTestFn he r ι
  unfold testOp
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    continuous_const.mul ?_
  exact (contDiff_coordinateDerivative' (contDiff_coordinateDerivative' hΦ j) i).continuous

theorem hasCompactSupport_testOp_traceTestFn {e : Vec (n + 1)} (he : euclideanNorm e = 1)
    (S : Mat (n + 1)) {r : ℝ} (hr : 0 < r) (ι : GramIndex n k) :
    HasCompactSupport (testOp S (traceTestFn he r ι)) :=
  HasCompactSupport.intro (hasCompactSupport_traceTestFn he hr ι) fun _ hx =>
    testOp_eq_zero_of_notMem S hx

/-- The constant of the trace bound. -/
def traceBoundConst (n k : ℕ) (Λ : ℝ) : ℝ :=
  gramConst n k * (((n + 1 : ℕ) : ℝ) ^ 2 * Λ * (∑ ι : GramIndex n k, testHessBound ι) *
    2 ^ (n + 1))

/-- **The trace bound** (filled gap for the erratum E-3.35-q, by duality with Green's identity on
`H_e`). -/
theorem traceBound {Λ : ℝ} (hΛ : 1 ≤ Λ) {S : Mat (n + 1)} (hSs : S.transpose = S)
    (hS : HomogenizedMatrixBounds S Λ) {e : Vec (n + 1)} (he : euclideanNorm e = 1) {r : ℝ}
    (hr : 0 < r) {τ : MvPolynomial (Fin n) ℝ} (hτ : τ.totalDegree ≤ k)
    {q : MvPolynomial (Fin (n + 1)) ℝ} (hq : polyDivGrad S q = 0)
    (hqτ : ∀ y, eval (halfSpaceChart he (y, 0)) q = eval y τ)
    {w : Vec (n + 1) → ℝ} {Gw : Vec (n + 1) → Vec (n + 1)}
    (hw : MemLp w 2 (volume.restrict (ball 0 r ∩ halfSpace e)))
    (hG : MemLp Gw 2 (volume.restrict (ball 0 r ∩ halfSpace e)))
    (hvan : VanishesOnFrontierWithin (ball 0 r) (halfSpace e) w Gw)
    (hdiv : HasWeakDivergence (ball 0 r ∩ halfSpace e) (fun x => S.mulVec (Gw x)) (fun _ => 0)) :
    polyWeightedL1 r τ ≤ traceBoundConst n k Λ *
      scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => eval x q + w x) := by
  set U := ball (0 : Vec (n + 1)) r ∩ halfSpace e with hUdef
  set V : Vec (n + 1) → ℝ := fun x => eval x q + w x with hVdef
  have hΛ0 : 0 ≤ Λ := by linarith
  have hUo : IsOpen U := (isOpen_ball 0 r).inter (halfSpace_isOpen e)
  have hUb : Bornology.IsBounded U := (isBounded_ball 0 r).subset inter_subset_left
  have hUt : volume U < ⊤ := hUb.measure_lt_top
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hUt.ne
  have hU0 : 0 < volume.real U := ENNReal.toReal_pos
    (hUo.measure_pos volume ⟨_, smul_mem_ball_halfSpace he hr⟩).ne' hUt.ne
  -- `|U| ⩽ (2r)^{n+1}`
  have hUvol : volume.real U ≤ (2 * r) ^ (n + 1) := by
    have hsub : U ⊆ Metric.ball (0 : Vec (n + 1)) r := fun x hx => by
      rw [Metric.mem_ball, dist_zero_right]
      have h1 : euclideanNorm (x - 0) < r := hx.1
      rw [sub_zero] at h1
      exact lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => by
        rw [Real.norm_eq_abs]; exact abs_apply_le_euclideanNorm x i) h1
    have h := measureReal_mono hsub (measure_ne_top_of_subset subset_rfl
      (by rw [Real.volume_pi_ball 0 hr]; exact ENNReal.ofReal_ne_top))
    simp only [Measure.real] at h
    rwa [Real.volume_pi_ball 0 hr, Fintype.card_fin,
      ENNReal.toReal_ofReal (by positivity)] at h
  -- the matrix
  have hSent : ∀ i j, |S i j| ≤ Λ := by
    have h := (symmPart_entries_of_bounds hS).2
    have e1 : (1 / 2 : ℝ) • (S + S.transpose) = S := by
      rw [hSs, ← two_smul ℝ S, smul_smul]; norm_num
    rwa [e1] at h
  have hSn : ∀ ξ, euclideanNorm (S.mulVec ξ) ≤ Λ * euclideanNorm ξ :=
    euclideanNorm_mulVec_le_of_abs_dot_le hSs hΛ0 fun η => by
      rw [abs_of_nonneg ((euclideanSq_nonneg η).trans (hS η).1)]; exact (hS η).2
  have hSe : 1 ≤ dot (S.mulVec e) e := by
    have hee : euclideanSq e = 1 := by
      have h := he; unfold euclideanNorm at h; rwa [Real.sqrt_eq_one] at h
    rw [dot_comm', ← hee]; exact (hS e).1
  -- `V ∈ L²(U)`
  have hq2 : MemLp (fun x => eval x q) 2 (volume.restrict U) := by
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Vec (n + 1)) r).exists_bound_of_continuousOn
      (contDiff_eval_mvPolynomial q (n := 0)).continuous.continuousOn
    refine MemLp.of_bound (contDiff_eval_mvPolynomial q (n := 0)).continuous.aestronglyMeasurable
      M ((ae_restrict_iff' hUo.measurableSet).2 (Eventually.of_forall fun x hx => hM x ?_))
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : euclideanNorm (x - 0) < r := hx.1
    rw [sub_zero] at h1
    exact ((pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => by
      rw [Real.norm_eq_abs]; exact abs_apply_le_euclideanNorm x i).trans h1.le
  have hV2 : MemLp V 2 (volume.restrict U) := hq2.add hw
  set B : ℝ := ((n + 1 : ℕ) : ℝ) ^ 2 * Λ * (∑ ι : GramIndex n k, testHessBound ι) *
    2 ^ (n + 1) * scalarRms volume U V
  -- each pairing
  have hpair : ∀ ι : GramIndex n k, |(gramMatrix n k).mulVec (gramCoeff r τ) ι| ≤ B := by
    intro ι
    set Φ := traceTestFn he r ι
    set T := testOp S Φ
    have hTc : Continuous T := continuous_testOp_traceTestFn he S r ι
    have hTcs : HasCompactSupport T := hasCompactSupport_testOp_traceTestFn he S hr ι
    have hTb := abs_testOp_traceTestFn_le he hSent hr ι
    -- the identity
    have hI1 : Integrable (fun x => eval x q * T x) (volume.restrict U) :=
      (((contDiff_eval_mvPolynomial q (n := 0)).continuous.mul hTc).integrable_of_hasCompactSupport
        hTcs.mul_left).integrableOn
    have hI2 : Integrable (fun x => w x * T x) (volume.restrict U) := by
      obtain ⟨C, hC⟩ := hTc.bounded_above_of_compact_support hTcs
      exact ((hw.integrable one_le_two).bdd_mul (c := C) hTc.aestronglyMeasurable
        (Eventually.of_forall hC)).congr (Eventually.of_forall fun x => mul_comm _ _)
    have hJ : ∫ x in U, V x * T x = -(r⁻¹ * dot (S.mulVec e) e) * (r ^ n *
        (gramMatrix n k).mulVec (gramCoeff r τ) ι) := by
      have e1 : ∫ x in U, V x * T x = (∫ x in U, eval x q * T x) + ∫ x in U, w x * T x := by
        rw [← integral_add hI1 hI2]
        exact integral_congr_ae (Eventually.of_forall fun x => by simp only [V]; ring)
      rw [e1, setIntegral_mul_testOp_eq_zero he hSs hΛ0 hSn hr ι hw hG hvan hdiv, add_zero,
        setIntegral_eval_mul_testOp he hSs hq hr ι, gramMatrix_mulVec_gramCoeff r hτ]
      congr 1
      have hs := Measure.integral_comp_inv_smul_of_nonneg (μ := (volume : Measure (Fin n → ℝ)))
        (fun z => hyperplaneBump z * gramMono ι z * eval (r • z) τ) hr.le
      rw [Module.finrank_fin_fun, smul_eq_mul] at hs
      rw [← hs]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [hqτ, smul_inv_smul₀ hr.ne']
      ring
    -- the bound
    set c : ℝ := ((n + 1 : ℕ) : ℝ) ^ 2 * Λ * testHessBound ι * (r⁻¹) ^ 2
    have hc0 : 0 ≤ c := by
      have := testHessBound_nonneg ι
      positivity
    have hVT : Integrable (fun x => V x * T x) (volume.restrict U) :=
      (hI1.add hI2).congr (Eventually.of_forall fun x => by
        show eval x q * T x + w x * T x = (eval x q + w x) * T x
        ring)
    have hVa : Integrable (fun x => |V x|) (volume.restrict U) :=
      (hV2.integrable one_le_two).abs
    have hrms0 : 0 ≤ scalarRms volume U V := Real.sqrt_nonneg _
    have hJb : |∫ x in U, V x * T x| ≤ c * ((2 * r) ^ (n + 1) * scalarRms volume U V) :=
      calc |∫ x in U, V x * T x| ≤ ∫ x in U, |V x * T x| := abs_integral_le_integral_abs
        _ ≤ ∫ x in U, c * |V x| := integral_mono hVT.abs (hVa.const_mul c) fun x => by
            simp only
            rw [abs_mul, mul_comm c]
            exact mul_le_mul_of_nonneg_left (hTb x) (abs_nonneg _)
        _ = c * ∫ x in U, |V x| := integral_const_mul c _
        _ ≤ c * (volume.real U * scalarRms volume U V) := mul_le_mul_of_nonneg_left
            (setIntegral_abs_le_measureReal_mul_scalarRms hU0 hUt hV2) hc0
        _ ≤ c * ((2 * r) ^ (n + 1) * scalarRms volume U V) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hUvol hrms0) hc0
    set G := (gramMatrix n k).mulVec (gramCoeff r τ) ι
    set X : ℝ := ((n + 1 : ℕ) : ℝ) ^ 2 * Λ * testHessBound ι * 2 ^ (n + 1) *
      scalarRms volume U V
    have hrn : 0 < r⁻¹ * r ^ n := by positivity
    have hkey : r⁻¹ * r ^ n * |G| ≤ r⁻¹ * r ^ n * X := by
      have hs0 : 0 ≤ r⁻¹ * r ^ n * |G| := mul_nonneg hrn.le (abs_nonneg _)
      calc r⁻¹ * r ^ n * |G| ≤ dot (S.mulVec e) e * (r⁻¹ * r ^ n * |G|) :=
            le_mul_of_one_le_left hs0 hSe
        _ = |∫ x in U, V x * T x| := by
            rw [hJ, abs_mul, abs_neg, abs_mul, abs_mul, abs_of_pos (inv_pos.2 hr),
              abs_of_pos (pow_pos hr n), abs_of_pos (by linarith : 0 < dot (S.mulVec e) e)]
            ring
        _ ≤ c * ((2 * r) ^ (n + 1) * scalarRms volume U V) := hJb
        _ = r⁻¹ * r ^ n * X := by
            simp only [c, X]
            field_simp
            ring
    have hGX := le_of_mul_le_mul_left hkey hrn
    refine hGX.trans ?_
    simp only [X, B]
    have hK : testHessBound ι ≤ ∑ ι' : GramIndex n k, testHessBound ι' :=
      Finset.single_le_sum (f := fun ι' => testHessBound ι') (fun ι' _ => testHessBound_nonneg ι')
        (Finset.mem_univ ι)
    have h2 : (0 : ℝ) ≤ 2 ^ (n + 1) := by positivity
    have hn2 : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 * Λ := by positivity
    calc ((n + 1 : ℕ) : ℝ) ^ 2 * Λ * testHessBound ι * 2 ^ (n + 1) * scalarRms volume U V
        = ((n + 1 : ℕ) : ℝ) ^ 2 * Λ * testHessBound ι * (2 ^ (n + 1) *
          scalarRms volume U V) := by ring
      _ ≤ ((n + 1 : ℕ) : ℝ) ^ 2 * Λ * (∑ ι' : GramIndex n k, testHessBound ι') *
          (2 ^ (n + 1) * scalarRms volume U V) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK hn2)
            (mul_nonneg h2 hrms0)
      _ = _ := by ring
  calc polyWeightedL1 r τ ≤ ∑ ι : GramIndex n k, |gramCoeff r τ ι| :=
        polyWeightedL1_le_sum_abs_gramCoeff hr.le hτ
    _ ≤ gramConst n k * B := sum_abs_le_gramConst_mul _ hpair
    _ = traceBoundConst n k Λ * scalarRms volume U V := by
        simp only [B, traceBoundConst]; ring

end QSH
