import QuantitativeStochasticHomogenization.Ch11.Sec03.Lemma115
import QuantitativeStochasticHomogenization.Ch11.Sec03.CoarseLagrangian

/-!
# Comparison of the coarse Lagrangians across scales

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 11.3, for a law `P` of Lagrangians satisfying `LagrangianLawHypotheses`. With
`fₙ(q) = E[μ*(□ₙ, q)]`, so that `D fₙ(q) = E[⨍_{□ₙ} ∇u(·, □ₙ, q)]` by (11.33) and
`τₙ*(q) = fₙ(q) - fₙ₊₁(q)`, the elementary comparisons across scales used for Lemma 11.6 are:

* `euclideanSq_integral_gradient_muStar_succ_sub_le`: `|D fₙ₊₁(q) - D fₙ(q)|² ≤ 2 τₙ*(q)`, from
  (11.44) by stationarity and Jensen's inequality;
* `euclideanSq_gradient_coarseLagrangian_succ_sub_le`:
  `|D L̄_{□ₙ₊₁}(p) - D L̄_{□ₙ}(p)|² ≤ 2 Λ⁴ τₙ*(D L̄_{□ₙ}(p))`, by the strong monotonicity of
  `D fₙ₊₁` coming from (11.29);
* `tauStar_le_two_mul_add`: `τₙ*(q') ≤ 2 τₙ*(q) + |q' - q|²`;
* `euclideanNorm_gradient_coarseLagrangian_le`: `|D L̄_{□ₙ}(p)| ≤ Λ² (|p| + 2K)`.
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ} {Λ K : ℝ}

/-- `Λ ≥ 1` as soon as `d ≥ 1`, by (11.10). -/
private theorem one_le_of_pos_scales (L : Lagrangian d Λ K) (hd : 0 < d) : 1 ≤ Λ := by
  have h1 := L.quarter_le_midpoint (unitVector ⟨0, hd⟩) 0 0
  have h2 := L.midpoint_le (unitVector ⟨0, hd⟩) 0 0
  have e : euclideanSq (unitVector (⟨0, hd⟩ : Fin d) - 0) = 1 := by
    simp [euclideanSq, dot, unitVector, Pi.single_apply]
  rw [e] at h1 h2
  linarith

/-- Under the law hypotheses and `d ≥ 1`, `Λ ≠ 0`. -/
private theorem ne_zero_of_lawHypotheses [NeZero d] {P : Measure (Lagrangian d Λ K)}
    (hP : LagrangianLawHypotheses P) : Λ ≠ 0 := by
  have := hP.1
  obtain ⟨L⟩ := nonempty_of_isProbabilityMeasure P
  have := one_le_of_pos_scales L (Nat.pos_of_neZero d)
  positivity

/-- The Cauchy–Schwarz inequality for `dot`, in squared form. -/
private theorem dot_sq_le (a b : Vec d) : dot a b ^ 2 ≤ euclideanSq a * euclideanSq b := by
  simpa only [dot, euclideanSq, sq] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b

/-- `-2 a·b ≤ |a|² + |b|²`. -/
private theorem neg_two_mul_dot_le (a b : Vec d) :
    -2 * dot a b ≤ euclideanSq a + euclideanSq b := by
  have h : 0 ≤ ∑ i, (a i + b i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have e : ∑ i, (a i + b i) ^ 2 = euclideanSq a + 2 * dot a b + euclideanSq b := by
    simp only [euclideanSq, dot, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  linarith

/-- `(q - q')·v = -((q' - q)·v)`. -/
private theorem dot_sub_comm_left (q q' v : Vec d) : dot (q - q') v = -dot (q' - q) v := by
  simp only [dot, ← Finset.sum_neg_distrib, Pi.sub_apply]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- `|q - q'|² = |q' - q|²`. -/
private theorem euclideanSq_sub_comm_scales (q q' : Vec d) :
    euclideanSq (q - q') = euclideanSq (q' - q) := by
  simp only [euclideanSq, dot, Pi.sub_apply]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Strong monotonicity: a function with the quadratic lower bound of (11.29) at every point, with
constant `1 / (2 Λ²)`, has a gradient `D` with `|q' - q|² ≤ Λ⁴ |D q' - D q|²`. -/
private theorem euclideanSq_sub_le_of_lower {f : Vec d → ℝ} {D : Vec d → Vec d} (hΛ : Λ ≠ 0)
    (h : ∀ q q' : Vec d,
      1 / (2 * Λ ^ 2) * euclideanSq (q' - q) ≤ f q' - f q - dot (q' - q) (D q))
    (q q' : Vec d) : euclideanSq (q' - q) ≤ Λ ^ 4 * euclideanSq (D q' - D q) := by
  have h1 := h q q'
  have h2 := h q' q
  rw [euclideanSq_sub_comm_scales, dot_sub_comm_left] at h2
  have hS := euclideanSq_nonneg (q' - q)
  have hT := euclideanSq_nonneg (D q' - D q)
  set S := euclideanSq (q' - q) with hSdef
  set T := euclideanSq (D q' - D q) with hTdef
  have hcs := dot_sq_le (q' - q) (D q' - D q)
  rw [dot_sub_right_eq, ← hSdef, ← hTdef] at hcs
  have hΛ2 : 0 < Λ ^ 2 := by positivity
  have hlow : S / Λ ^ 2 ≤ dot (q' - q) (D q') - dot (q' - q) (D q) := by
    have e : S / Λ ^ 2 = 2 * (1 / (2 * Λ ^ 2) * S) := by
      field_simp
    linarith
  rcases hS.eq_or_lt with h0 | hpos
  · rw [← h0]
    positivity
  · have ha : 0 ≤ S / Λ ^ 2 := by positivity
    have hsq : (S / Λ ^ 2) ^ 2 ≤ S * T :=
      (pow_le_pow_left₀ ha hlow 2).trans hcs
    have e : (S / Λ ^ 2) ^ 2 = S * (S / Λ ^ 4) := by
      field_simp
    rw [e] at hsq
    have := le_of_mul_le_mul_left hsq hpos
    rw [div_le_iff₀ (by positivity)] at this
    linarith

/-- Jensen's inequality for random vectors with square integrable components:
`|E X|² ≤ E|X|²`. -/
private theorem euclideanSq_integral_le_of_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → Vec d} (hX : ∀ i, MemLp (fun ω => X ω i) 2 P) :
    euclideanSq (fun i => ∫ ω, X ω i ∂P) ≤ ∫ ω, euclideanSq (X ω) ∂P := by
  have e : ∫ ω, euclideanSq (X ω) ∂P = ∑ i, ∫ ω, X ω i ^ 2 ∂P := by
    simp only [euclideanSq, dot, ← sq]
    exact integral_finsetSum _ fun i _ => (hX i).integrable_sq
  rw [e]
  unfold euclideanSq dot
  refine Finset.sum_le_sum fun i _ => ?_
  have h0 : 0 ≤ ∫ ω, (X ω i - ∫ ω', X ω' i ∂P) ^ 2 ∂P :=
    integral_nonneg fun _ => sq_nonneg _
  rw [integral_sq_sub_integral _ (hX i)] at h0
  rw [← sq]
  linarith

/-- The mean gradient on `□ₙ` is measurable in `L`. -/
private theorem measurable_gradient_muStar_scales (n : ℕ) (q : Vec d) (i : Fin d) :
    Measurable (fun L : Lagrangian d Λ K => gradient (L.muStar (triadicCube d n)) q i) :=
  (measurable_gradient_muStar_localSigma (isOpen_triadicCube n) (isBounded_triadicCube n)
    (convex_triadicCube n) q i).mono (lagrangianLocalSigma_le _) le_rfl

/-- `L ↦ μ*(□ₙ, q)` is measurable. -/
private theorem measurable_muStar_scales (n : ℕ) (q : Vec d) :
    Measurable (fun L : Lagrangian d Λ K => L.muStar (triadicCube d n) q) :=
  (measurable_muStar (Λ := Λ) (K := K) (isOpen_triadicCube n) (isBounded_triadicCube n)
    (convex_triadicCube n) q).mono (lagrangianLocalSigma_le _) le_rfl

/-- Stationarity of the expectation of a measurable function of `L`. -/
private theorem integral_comp_translate_lagrangian {P : Measure (Lagrangian d Λ K)}
    (hP : LagrangianLawHypotheses P) {G : Lagrangian d Λ K → ℝ} (hG : Measurable G)
    (z : LatticeIndex d) : ∫ L, G (L.translate (latticeShift z)) ∂P = ∫ L, G L ∂P := by
  rw [← integral_map (Lagrangian.measurable_translate _).aemeasurable hG.aestronglyMeasurable,
    hP.2.1 z]

/-- Stationarity of the integrability of a measurable function of `L`. -/
private theorem integrable_comp_translate {P : Measure (Lagrangian d Λ K)}
    (hP : LagrangianLawHypotheses P) {G : Lagrangian d Λ K → ℝ} (hG : Measurable G)
    (hi : Integrable G P) (z : LatticeIndex d) :
    Integrable (fun L => G (L.translate (latticeShift z))) P := by
  have h : Integrable G (Measure.map (Lagrangian.translate (latticeShift z)) P) := by
    rw [hP.2.1 z]
    exact hi
  exact (integrable_map_measure hG.aestronglyMeasurable
    (Lagrangian.measurable_translate _).aemeasurable).mp h

/-- The mean gradient on a subcube `z + □ₙ` is that of `□ₙ` at the translated Lagrangian. -/
private theorem gradient_muStar_partitionCube_eq_scales (n : ℕ) (k : Fin d → Fin (3 ^ 1))
    (q : Vec d) (L : Lagrangian d Λ K) :
    gradient (L.muStar (partitionCube n 1 k)) q =
      gradient ((L.translate (latticeShift (partitionCenter n 1 k))).muStar
        (triadicCube d n)) q := by
  congr 1
  funext q'
  exact (L.muStar_translate _ _ q').symm

/-- **`|Df_{n+1}(q) - Df_n(q)|² ≤ 2 τₙ*(q)`**, from (11.44) by stationarity and Jensen's
inequality. -/
theorem euclideanSq_integral_gradient_muStar_succ_sub_le [NeZero d]
    {P : Measure (Lagrangian d Λ K)} (hP : LagrangianLawHypotheses P) (n : ℕ) (q : Vec d) :
    euclideanSq ((fun i => ∫ L, gradient (L.muStar (triadicCube d (n + 1))) q i ∂P) -
        fun i => ∫ L, gradient (L.muStar (triadicCube d n)) q i ∂P) ≤ 2 * tauStar P n q := by
  have := hP.1
  set w : ℝ := ((3 : ℝ) ^ d)⁻¹ with hw
  set Z : (Fin d → Fin (3 ^ 1)) → Lagrangian d Λ K → Vec d := fun k L =>
    gradient (L.muStar (partitionCube n 1 k)) q with hZdef
  set X : Lagrangian d Λ K → Vec d := fun L =>
    gradient (L.muStar (triadicCube d (n + 1))) q - w • ∑ k, Z k L with hXdef
  have hZeq : ∀ k i, (fun L => Z k L i) = fun L : Lagrangian d Λ K =>
      (fun L' : Lagrangian d Λ K => gradient (L'.muStar (triadicCube d n)) q i)
        (L.translate (latticeShift (partitionCenter n 1 k))) := fun k i => by
    funext L
    exact congrFun (gradient_muStar_partitionCube_eq_scales n k q L) i
  have hJeq : ∀ k, (fun L : Lagrangian d Λ K => L.muStar (partitionCube n 1 k) q) =
      fun L : Lagrangian d Λ K => (fun L' : Lagrangian d Λ K => L'.muStar (triadicCube d n) q)
        (L.translate (latticeShift (partitionCenter n 1 k))) := fun k => by
    funext L
    exact (L.muStar_translate _ _ q).symm
  have hZm : ∀ k i, Measurable fun L => Z k L i := fun k i => by
    rw [hZeq]
    exact (measurable_gradient_muStar_scales n q i).comp (Lagrangian.measurable_translate _)
  have hZi : ∀ k i, Integrable (fun L => Z k L i) P := fun k i => by
    rw [hZeq]
    exact integrable_comp_translate hP (measurable_gradient_muStar_scales n q i)
      (integrable_gradient_muStar_triadicCube hP n q i) _
  have hZint : ∀ k i, ∫ L, Z k L i ∂P = ∫ L, gradient (L.muStar (triadicCube d n)) q i ∂P :=
    fun k i => by
      rw [hZeq]
      exact integral_comp_translate_lagrangian hP (measurable_gradient_muStar_scales n q i) _
  have hJk : ∀ k, Integrable (fun L : Lagrangian d Λ K => L.muStar (partitionCube n 1 k) q) P :=
    fun k => by
      rw [hJeq]
      exact integrable_comp_translate hP (measurable_muStar_scales n q)
        (integrable_muStar_triadicCube hP n q) _
  have hJn := integrable_muStar_triadicCube hP (n + 1) q
  have hB : Integrable (fun L : Lagrangian d Λ K => 2 * (w *
      ∑ k : Fin d → Fin (3 ^ 1), L.muStar (partitionCube n 1 k) q -
        L.muStar (triadicCube d (n + 1)) q)) P :=
    (((integrable_finsetSum _ fun k _ => hJk k).const_mul w).sub hJn).const_mul 2
  have hXi : ∀ i, MemLp (fun L => X L i) 2 P := fun i => by
    have hm : Measurable fun L => X L i := by
      have e : (fun L => X L i) = fun L => gradient (L.muStar (triadicCube d (n + 1))) q i -
          w * ∑ k, Z k L i := by
        funext L
        simp [hXdef, Finset.sum_apply]
      rw [e]
      exact (measurable_gradient_muStar_scales (n + 1) q i).sub
        ((Finset.measurable_sum _ fun k _ => hZm k i).const_mul w)
    refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 ?_
    refine hB.mono' (hm.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun L => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact (sq_apply_le_euclideanSq _ i).trans (L.euclideanSq_gradient_muStar_succ_sub_le n q)
  have hmean : ((fun i => ∫ L, gradient (L.muStar (triadicCube d (n + 1))) q i ∂P) -
      fun i => ∫ L, gradient (L.muStar (triadicCube d n)) q i ∂P) =
        fun i => ∫ L, X L i ∂P := by
    funext i
    have e : (fun L => X L i) = fun L => gradient (L.muStar (triadicCube d (n + 1))) q i -
        w * ∑ k, Z k L i := by
      funext L
      simp [hXdef, Finset.sum_apply]
    rw [e, integral_sub (integrable_gradient_muStar_triadicCube hP (n + 1) q i)
      ((integrable_finsetSum _ fun k _ => hZi k i).const_mul w), integral_const_mul,
      integral_finsetSum _ fun k _ => hZi k i]
    simp only [hZint, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul, Pi.sub_apply]
    have h3 : w * (((3 ^ 1) ^ d : ℕ) * ∫ L, gradient (L.muStar (triadicCube d n)) q i ∂P) =
        ∫ L, gradient (L.muStar (triadicCube d n)) q i ∂P := by
      rw [← mul_assoc, hw]
      push_cast
      rw [inv_mul_cancel₀ (by positivity), one_mul]
    rw [h3]
  rw [hmean]
  exact (euclideanSq_integral_le_of_memLp hXi).trans
    (integral_euclideanSq_gradient_muStar_succ_sub_le hP n q)

/-- `|D L̄_{□ₙ₊₁}(p) - D L̄_{□ₙ}(p)|² ≤ 2 Λ⁴ τₙ*(D L̄_{□ₙ}(p))`. -/
theorem euclideanSq_gradient_coarseLagrangian_succ_sub_le [NeZero d]
    {P : Measure (Lagrangian d Λ K)} (hP : LagrangianLawHypotheses P) (n : ℕ) (p : Vec d) :
    euclideanSq (gradient (coarseLagrangian P (triadicCube d (n + 1))) p -
        gradient (coarseLagrangian P (triadicCube d n)) p) ≤
      2 * Λ ^ 4 * tauStar P n (gradient (coarseLagrangian P (triadicCube d n)) p) := by
  have hΛ := ne_zero_of_lawHypotheses hP
  set q := gradient (coarseLagrangian P (triadicCube d n)) p with hq
  set q' := gradient (coarseLagrangian P (triadicCube d (n + 1))) p with hq'
  have h1 := euclideanSq_sub_le_of_lower
    (f := fun q => ∫ L, L.muStar (triadicCube d (n + 1)) q ∂P)
    (D := fun q i => ∫ L, gradient (L.muStar (triadicCube d (n + 1))) q i ∂P) hΛ
    (fun q q' => (integral_muStar_quadratic_bounds hP (n + 1) q q').1) q q'
  have e1 : (fun i => ∫ L, gradient (L.muStar (triadicCube d (n + 1))) q' i ∂P) = p :=
    integral_gradient_muStar_gradient_coarseLagrangian hP (n + 1) p
  have e0 : (fun i => ∫ L, gradient (L.muStar (triadicCube d n)) q i ∂P) = p :=
    integral_gradient_muStar_gradient_coarseLagrangian hP n p
  have h2 := euclideanSq_integral_gradient_muStar_succ_sub_le hP n q
  have key : euclideanSq (p - fun i => ∫ L, gradient (L.muStar (triadicCube d (n + 1))) q i ∂P) =
      euclideanSq ((fun i => ∫ L, gradient (L.muStar (triadicCube d (n + 1))) q i ∂P) -
        fun i => ∫ L, gradient (L.muStar (triadicCube d n)) q i ∂P) := by
    rw [e0, euclideanSq_sub_comm_scales]
  rw [e1, key] at h1
  have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ Λ ^ 4)
  linarith

/-- `τₙ*(q') ≤ 2 τₙ*(q) + |q' - q|²`. -/
theorem tauStar_le_two_mul_add [NeZero d] {P : Measure (Lagrangian d Λ K)}
    (hP : LagrangianLawHypotheses P) (n : ℕ) (q q' : Vec d) :
    tauStar P n q' ≤ 2 * tauStar P n q + euclideanSq (q' - q) := by
  have hb := (integral_muStar_quadratic_bounds hP n q q').2
  have hb1 := (integral_muStar_quadratic_bounds hP (n + 1) q q').1
  have hE := euclideanSq_integral_gradient_muStar_succ_sub_le hP n q
  have hnn : 0 ≤ 1 / (2 * Λ ^ 2) * euclideanSq (q' - q) := by
    have := euclideanSq_nonneg (q' - q)
    positivity
  have hα := neg_two_mul_dot_le (q' - q)
    ((fun i => ∫ L, gradient (L.muStar (triadicCube d (n + 1))) q i ∂P) -
      fun i => ∫ L, gradient (L.muStar (triadicCube d n)) q i ∂P)
  rw [dot_sub_right_eq] at hα
  unfold tauStar at hE ⊢
  linarith

/-- `|D L̄_{□ₙ}(p)| ≤ Λ² (|p| + 2K)`. -/
theorem euclideanNorm_gradient_coarseLagrangian_le [NeZero d] {P : Measure (Lagrangian d Λ K)}
    (hP : LagrangianLawHypotheses P) (hK : 0 < K) (n : ℕ) (p : Vec d) :
    euclideanNorm (gradient (coarseLagrangian P (triadicCube d n)) p) ≤
      Λ ^ 2 * (euclideanNorm p + 2 * K) := by
  have := hP.1
  have hΛ := ne_zero_of_lawHypotheses hP
  set q := gradient (coarseLagrangian P (triadicCube d n)) p with hq
  set D0 : Vec d := fun i => ∫ L, gradient (L.muStar (triadicCube d n)) 0 i ∂P with hD0
  have h1 := euclideanSq_sub_le_of_lower
    (f := fun q => ∫ L, L.muStar (triadicCube d n) q ∂P)
    (D := fun q i => ∫ L, gradient (L.muStar (triadicCube d n)) q i ∂P) hΛ
    (fun q q' => (integral_muStar_quadratic_bounds hP n q q').1) 0 q
  have e0 : (fun i => ∫ L, gradient (L.muStar (triadicCube d n)) q i ∂P) = p :=
    integral_gradient_muStar_gradient_coarseLagrangian hP n p
  rw [e0, sub_zero] at h1
  have hD : euclideanNorm D0 ≤ 2 * K := by
    have hJ := euclideanSq_integral_le_of_memLp (P := P)
      (X := fun L : Lagrangian d Λ K => gradient (L.muStar (triadicCube d n)) 0)
      fun i => memLp_two_of_bound (measurable_gradient_muStar_scales n 0 i) fun L =>
        (sq_apply_le_euclideanSq _ i).trans (L.euclideanSq_gradient_muStar_le hK
          (isOpen_triadicCube n) (isBounded_triadicCube n) (convex_triadicCube n)
          (triadicCube_nonempty n) 0)
    have hint := integral_mono_of_nonneg (μ := P)
      (Filter.Eventually.of_forall fun L => euclideanSq_nonneg _)
      (integrable_const (4 * (K + euclideanNorm (0 : Vec d)) ^ 2))
      (Filter.Eventually.of_forall fun L => L.euclideanSq_gradient_muStar_le hK
        (isOpen_triadicCube n) (isBounded_triadicCube n) (convex_triadicCube n)
        (triadicCube_nonempty n) 0)
    rw [integral_const, probReal_univ, one_smul] at hint
    have h0 : euclideanNorm (0 : Vec d) = 0 := by simp [euclideanNorm, euclideanSq, dot]
    rw [h0] at hint
    refine (Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩)
    nlinarith [hJ.trans hint]
  have hq2 : euclideanNorm q ≤ Λ ^ 2 * euclideanNorm (p - D0) := by
    have := Real.sqrt_le_sqrt h1
    rw [show Λ ^ 4 = (Λ ^ 2) ^ 2 by ring, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (sq_nonneg _)] at this
    exact this
  have hneg : euclideanNorm (-D0) = euclideanNorm D0 := by
    simp [euclideanNorm, euclideanSq, dot]
  have hsub : euclideanNorm (p - D0) ≤ euclideanNorm p + 2 * K := by
    have := euclideanNorm_add_le p (-D0)
    rw [hneg, ← sub_eq_add_neg] at this
    linarith
  exact hq2.trans (mul_le_mul_of_nonneg_left hsub (sq_nonneg _))

end QSH
