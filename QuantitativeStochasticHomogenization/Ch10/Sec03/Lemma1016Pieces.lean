import QuantitativeStochasticHomogenization.Ch10.Sec03.Lemma1014
import QuantitativeStochasticHomogenization.Ch10.Sec02.Lemma108
import QuantitativeStochasticHomogenization.Ch10.Sec03.Lemma1013

/-!
# Lemma 10.16: the parts of the proof that do not use the `Ĥ⁻¹` estimate

Armstrong–Kuusi–Mourrat, Chapter 10, Section 10.3, proof of Lemma 10.16 (the analogue of
Lemma 2.16, with `S = (S₁, S₂)` the maximizer of (10.20) in place of the pair `(∇v, g)`).

For `X, X*` and the maximizers `S(·, □_m) = S(·, □_m, X, X*)` of (10.20), the book bounds
`J(□_n, X, X*)` by the three quantities of (2.19), (2.20) and (2.55). Three of the four steps do not
need the `Ĥ⁻¹` estimate of `S(·, □_{n+1})`, and are proved here for every `Λ`, field and load:

* (i) **quadratic response** (`doubleJ_eq_half_setAverage_pairing`,
  `doubleJ_le_setAverage_euclideanSq`, `blockJ_triadicCube_le_setAverage_euclideanSq`): the value of
  `J(D, X, X*)` is `⨍_D ½ S·AS`, hence `J(D, X, X*) ≤ (2 + Λ²) ⨍_D |S|²`. This holds for every
  `X*`; the first variation (10.45) is tested against `S` itself.
* (ii) **Caccioppoli on a field of `S(□_{n+1})`**
  (`setAverage_euclideanSq_le_hatNegativeSobolev`, `setAverage_euclideanSq_le_of_ne_top`): from
  Lemma 10.8 (`lemma_10_8_scale`), `⨍_{□_n} |S|² ≤ C 3^{-2n} ‖S‖²_{Ĥ⁻¹(□_{n+1})}` for every
  `S ∈ S(□_{n+1})`, pointwise in the field.
* (iii) **comparison of the maximizers on `□_n` and `□_{n+1}`**
  (`setAverage_euclideanSq_sub_le_defect`, `integrable_blockDefectDensity`,
  `integral_blockDefectDensity`, `integral_blockDefectDensity_le`,
  `integral_setAverage_euclideanSq_sub_le`): from Lemma 10.13 on the partition of `□_{n+1}` into the
  cells `z + □_n`, with `S(·, □_n)` the maximizer on the centre cell,
  `⨍_{□_n} |S(□_n) - S(□_{n+1})|² ≤ C D_n`, where `D_n = 3^{-d} Σ_z (J(z + □_n) - J(□_{n+1}))` is
  integrable with `E D_n = E J(□_n) - E J(□_{n+1}) ≤ t² τ_n` for `X, X*` in the ball of radius `t`
  (stationarity, Lemma 10.12 and the homogeneity of degree two of `E J(□_n) - E J(□_{n+1})`).
-/

open MeasureTheory Filter
open scoped ENNReal

noncomputable section

namespace QSH

open _root_.Homogenization (BlockVec blockVecDot blockMatVecMul)
open _root_.Homogenization.Book.Ch02 (Domain)

variable {d : ℕ} {Λ : ℝ}

/-! ## Elementary facts on the cubes -/

/-- The centre cell of the triadic partition of `□_{n+1}` is `□_n`. -/
theorem triadicSubcube_centre_eq (n : ℕ) :
    triadicSubcube (d := d) n (fun _ => 1) = triadicCube d n := by
  ext x
  show x - latticeShift (subcubeOffset (d := d) n (fun _ => 1)) ∈ triadicCube d n ↔
    x ∈ triadicCube d n
  have e : latticeShift (subcubeOffset (d := d) n (fun _ => 1)) = 0 := by
    funext i
    simp [latticeShift, subcubeOffset]
  rw [e, sub_zero]

theorem triadicCube_subset_triadicCube_succ (n : ℕ) :
    triadicCube d n ⊆ triadicCube d (n + 1) := by
  rw [← triadicSubcube_centre_eq]
  exact triadicSubcube_subset n _

theorem setAverage_euclideanSq_nonneg (U : Set (Vec d)) (f : Vec d → Vec d) :
    0 ≤ ⨍ x in U, euclideanSq (f x) := by
  rw [setAverage_eq, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr measureReal_nonneg) (integral_nonneg fun _ => euclideanSq_nonneg _)

private theorem euclideanSq_smul_scale (t : ℝ) (v : Vec d) :
    euclideanSq (t • v) = t ^ 2 * euclideanSq v := by
  simp only [euclideanSq, dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-! ## (i) The quadratic response -/

namespace GeneralCoefficientField

variable (a : GeneralCoefficientField d Λ)

private theorem integrable_dot_const_fin (D : Domain d) (e : Vec d) {T : Vec d → Vec d}
    (hT : MemLp T 2 (volume.restrict (D : Set (Vec d)))) :
    Integrable (fun x => dot e (T x)) (volume.restrict (D : Set (Vec d))) := by
  unfold dot
  exact integrable_finsetSum _ fun i _ =>
    ((_root_.Homogenization.memScalarL2_coord_of_memVectorL2 hT i).integrable
      (by norm_num)).const_mul (e i)

/-- **(10.20) at the maximizer**: `J(D, X, X*) = ⨍_D ½ S·AS` for the maximizer
`S = S(·, D, X, X*)` and every `X, X*`. This is the first variation (10.45) tested against `S`. -/
theorem doubleJ_eq_half_setAverage_pairing (D : Domain d) {p q qs ps : Vec d}
    {S₁ S₂ : Vec d → Vec d} (hS : a.IsResponseMaximizer (D : Set (Vec d)) p q qs ps S₁ S₂) :
    a.doubleJ (D : Set (Vec d)) p q qs ps =
      ⨍ x in (D : Set (Vec d)), (1 / 2 : ℝ) *
        representativePairing (a x) (S₁ x) (S₂ x) (S₁ x) (S₂ x) := by
  have hS₁ : MemLp S₁ 2 (volume.restrict (D : Set (Vec d))) := hS.1.1.1
  have hS₂ : MemLp S₂ 2 (volume.restrict (D : Set (Vec d))) := hS.1.2.1.1
  have iSS := a.integrable_representativePairing hS₁ hS₂ hS₁ hS₂
  have iPS := a.integrable_representativePairing (memLp_const p) (memLp_const q) hS₁ hS₂
  have iL := (integrable_dot_const_fin D qs hS₁).add (integrable_dot_const_fin D ps hS₂)
  have iG : Integrable (fun x => -representativePairing (a x) p q (S₁ x) (S₂ x) +
      (dot qs (S₁ x) + dot ps (S₂ x))) (volume.restrict (D : Set (Vec d))) := iPS.neg.add iL
  have hfv := a.lemma_10_10_firstVariation D hS hS.1
  have hrv : a.responseValue (D : Set (Vec d)) p q qs ps S₁ S₂ =
      ⨍ x in (D : Set (Vec d)), ((-(1 / 2 : ℝ)) *
        representativePairing (a x) (S₁ x) (S₂ x) (S₁ x) (S₂ x) +
        (-representativePairing (a x) p q (S₁ x) (S₂ x) + (dot qs (S₁ x) + dot ps (S₂ x)))) := by
    unfold responseValue
    congr 1
    funext x
    ring
  rw [a.doubleJ_eq_responseValue D hS, hrv]
  simp only [setAverage_eq, smul_eq_mul] at hfv ⊢
  rw [integral_add (iSS.const_mul _) iG, integral_const_mul, integral_const_mul]
  linarith

/-- **Lemma 10.16, (i)**: `J(D, X, X*) ≤ (2 + Λ²) ⨍_D |S|²` for the maximizer
`S = (S₁, S₂) = S(·, D, X, X*)`, the analogue of (2.19). -/
theorem doubleJ_le_setAverage_euclideanSq (D : Domain d) {p q qs ps : Vec d}
    {S₁ S₂ : Vec d → Vec d} (hS : a.IsResponseMaximizer (D : Set (Vec d)) p q qs ps S₁ S₂) :
    a.doubleJ (D : Set (Vec d)) p q qs ps ≤
      (2 + Λ ^ 2) * ⨍ x in (D : Set (Vec d)), (euclideanSq (S₁ x) + euclideanSq (S₂ x)) := by
  have hS₁ : MemLp S₁ 2 (volume.restrict (D : Set (Vec d))) := hS.1.1.1
  have hS₂ : MemLp S₂ 2 (volume.restrict (D : Set (Vec d))) := hS.1.2.1.1
  have iSS := a.integrable_representativePairing hS₁ hS₂ hS₁ hS₂
  have iE : Integrable (fun x => (2 + Λ ^ 2) * (euclideanSq (S₁ x) + euclideanSq (S₂ x)))
      (volume.restrict (D : Set (Vec d))) :=
    ((integrable_euclideanSq_of_memLp hS₁).add (integrable_euclideanSq_of_memLp hS₂)).const_mul _
  rw [a.doubleJ_eq_half_setAverage_pairing D hS]
  have hmono : ∫ x in (D : Set (Vec d)), (1 / 2 : ℝ) *
      representativePairing (a x) (S₁ x) (S₂ x) (S₁ x) (S₂ x) ≤
      ∫ x in (D : Set (Vec d)), (2 + Λ ^ 2) * (euclideanSq (S₁ x) + euclideanSq (S₂ x)) :=
    integral_mono (iSS.const_mul _) iE fun x => by
      have h := a.representativePairing_self_le x (S₁ x) (S₂ x)
      have h1 := euclideanSq_nonneg (S₁ x)
      have h2 := euclideanSq_nonneg (S₂ x)
      have hΛ := sq_nonneg Λ
      nlinarith [mul_nonneg hΛ h1, mul_nonneg hΛ h2]
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  have hm := mul_le_mul_of_nonneg_left hmono
    (inv_nonneg.mpr (measureReal_nonneg : 0 ≤ volume.real (D : Set (Vec d))))
  rw [integral_const_mul (2 + Λ ^ 2)] at hm
  exact hm.trans_eq (by ring)

/-- **Lemma 10.16, (i)** on the cubes: `J(□_n, X, X*) ≤ (2 + Λ²) ⨍_{□_n} |S(·, □_n, X, X*)|²`. -/
theorem blockJ_triadicCube_le_setAverage_euclideanSq (n : ℕ) {X Xs : BlockVec d}
    {S₁ S₂ : Vec d → Vec d}
    (hS : a.IsResponseMaximizer (triadicCube d n) X.1 X.2 Xs.1 Xs.2 S₁ S₂) :
    a.blockJ (triadicCube d n) X Xs ≤
      (2 + Λ ^ 2) * ⨍ x in triadicCube d n, (euclideanSq (S₁ x) + euclideanSq (S₂ x)) :=
  a.doubleJ_le_setAverage_euclideanSq (triadicCubeDomain d n) hS

end GeneralCoefficientField

/-! ## (ii) Lemma 10.8 on a field of `S(□_{n+1})` -/

/-- **Lemma 10.16, (ii)**: there is `C(d, Λ) < ∞` with, for every field, every `n` and every
`S = (S₁, S₂) ∈ S(□_{n+1})`, `⨍_{□_n} |S|² ≤ C 3^{-2n} ‖S‖²_{Ĥ⁻¹(□_{n+1})}`, where
`‖S‖_{Ĥ⁻¹} = ‖S₁‖_{Ĥ⁻¹} + ‖S₂‖_{Ĥ⁻¹}` (an identity in `[0, ∞]`). -/
theorem setAverage_euclideanSq_le_hatNegativeSobolev (d : ℕ) (Λ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : GeneralCoefficientField d Λ) (n : ℕ) (S₁ S₂ : Vec d → Vec d),
      a.IsResponseField (triadicCube d (n + 1)) S₁ S₂ →
        ENNReal.ofReal (⨍ x in triadicCube d n, (euclideanSq (S₁ x) + euclideanSq (S₂ x))) ≤
          ENNReal.ofReal (C * ((3 : ℝ) ^ (2 * n))⁻¹) *
            (vectorHatNegativeSobolevNorm (triadicCube d (n + 1)) S₁ +
              vectorHatNegativeSobolevNorm (triadicCube d (n + 1)) S₂) ^ 2 := by
  obtain ⟨C₈, hC₈, h8⟩ := lemma_10_8_scale d Λ
  refine ⟨C₈ ^ 2, sq_nonneg _, fun a n S₁ S₂ hS => ?_⟩
  have h := h8 a n S₁ S₂ hS
  have hsub := triadicCube_subset_triadicCube_succ (d := d) n
  have h₁ : Integrable (fun x => euclideanSq (S₁ x)) (volume.restrict (triadicCube d n)) :=
    integrable_euclideanSq_of_memLp (hS.1.1.mono_measure (Measure.restrict_mono hsub le_rfl))
  have h₂ : Integrable (fun x => euclideanSq (S₂ x)) (volume.restrict (triadicCube d n)) :=
    integrable_euclideanSq_of_memLp (hS.2.1.1.mono_measure (Measure.restrict_mono hsub le_rfl))
  have hr₁ : 0 ≤ vectorRms volume (triadicCube d n) S₁ := Real.sqrt_nonneg _
  have hr₂ : 0 ≤ vectorRms volume (triadicCube d n) S₂ := Real.sqrt_nonneg _
  have hs₁ : vectorRms volume (triadicCube d n) S₁ ^ 2 =
      ⨍ x in triadicCube d n, euclideanSq (S₁ x) := by
    unfold vectorRms
    exact Real.sq_sqrt (setAverage_euclideanSq_nonneg _ _)
  have hs₂ : vectorRms volume (triadicCube d n) S₂ ^ 2 =
      ⨍ x in triadicCube d n, euclideanSq (S₂ x) := by
    unfold vectorRms
    exact Real.sq_sqrt (setAverage_euclideanSq_nonneg _ _)
  have hsum : ⨍ x in triadicCube d n, (euclideanSq (S₁ x) + euclideanSq (S₂ x)) =
      vectorRms volume (triadicCube d n) S₁ ^ 2 + vectorRms volume (triadicCube d n) S₂ ^ 2 := by
    rw [hs₁, hs₂]
    simp only [setAverage_eq, smul_eq_mul]
    rw [integral_add h₁ h₂, mul_add]
  have hc : 0 ≤ C₈ * ((3 : ℝ) ^ n)⁻¹ := by positivity
  have e : (C₈ * ((3 : ℝ) ^ n)⁻¹) ^ 2 = C₈ ^ 2 * ((3 : ℝ) ^ (2 * n))⁻¹ := by
    rw [mul_pow, inv_pow, ← pow_mul, mul_comm n 2]
  rw [hsum, ← e]
  calc ENNReal.ofReal (vectorRms volume (triadicCube d n) S₁ ^ 2 +
        vectorRms volume (triadicCube d n) S₂ ^ 2)
      ≤ ENNReal.ofReal ((vectorRms volume (triadicCube d n) S₁ +
          vectorRms volume (triadicCube d n) S₂) ^ 2) :=
        ENNReal.ofReal_le_ofReal (by nlinarith [mul_nonneg hr₁ hr₂])
    _ = ENNReal.ofReal (vectorRms volume (triadicCube d n) S₁ +
          vectorRms volume (triadicCube d n) S₂) ^ 2 := ENNReal.ofReal_pow (add_nonneg hr₁ hr₂) 2
    _ ≤ (ENNReal.ofReal (C₈ * ((3 : ℝ) ^ n)⁻¹) *
          (vectorHatNegativeSobolevNorm (triadicCube d (n + 1)) S₁ +
            vectorHatNegativeSobolevNorm (triadicCube d (n + 1)) S₂)) ^ 2 := by gcongr
    _ = ENNReal.ofReal (C₈ * ((3 : ℝ) ^ n)⁻¹) ^ 2 *
          (vectorHatNegativeSobolevNorm (triadicCube d (n + 1)) S₁ +
            vectorHatNegativeSobolevNorm (triadicCube d (n + 1)) S₂) ^ 2 := mul_pow _ _ _
    _ = ENNReal.ofReal ((C₈ * ((3 : ℝ) ^ n)⁻¹) ^ 2) *
          (vectorHatNegativeSobolevNorm (triadicCube d (n + 1)) S₁ +
            vectorHatNegativeSobolevNorm (triadicCube d (n + 1)) S₂) ^ 2 := by
        rw [ENNReal.ofReal_pow hc]

/-- **Lemma 10.16, (ii)**, real form: if `‖S‖_{Ĥ⁻¹(□_{n+1})} < ∞`, then
`⨍_{□_n} |S|² ≤ C 3^{-2n} ‖S‖²_{Ĥ⁻¹(□_{n+1})}`. -/
theorem setAverage_euclideanSq_le_of_ne_top (d : ℕ) (Λ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : GeneralCoefficientField d Λ) (n : ℕ) (S₁ S₂ : Vec d → Vec d),
      a.IsResponseField (triadicCube d (n + 1)) S₁ S₂ →
      vectorHatNegativeSobolevNorm (triadicCube d (n + 1)) S₁ +
        vectorHatNegativeSobolevNorm (triadicCube d (n + 1)) S₂ ≠ ⊤ →
        ⨍ x in triadicCube d n, (euclideanSq (S₁ x) + euclideanSq (S₂ x)) ≤
          C * ((3 : ℝ) ^ (2 * n))⁻¹ * (vectorHatNegativeSobolevNorm (triadicCube d (n + 1)) S₁ +
            vectorHatNegativeSobolevNorm (triadicCube d (n + 1)) S₂).toReal ^ 2 := by
  obtain ⟨C, hC, h⟩ := setAverage_euclideanSq_le_hatNegativeSobolev d Λ
  refine ⟨C, hC, fun a n S₁ S₂ hS hfin => ?_⟩
  have h1 := h a n S₁ S₂ hS
  set H := vectorHatNegativeSobolevNorm (triadicCube d (n + 1)) S₁ +
    vectorHatNegativeSobolevNorm (triadicCube d (n + 1)) S₂ with hH
  have hc : 0 ≤ C * ((3 : ℝ) ^ (2 * n))⁻¹ := by positivity
  have e : ENNReal.ofReal (C * ((3 : ℝ) ^ (2 * n))⁻¹) * H ^ 2 =
      ENNReal.ofReal (C * ((3 : ℝ) ^ (2 * n))⁻¹ * H.toReal ^ 2) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hfin]
    rw [← ENNReal.ofReal_pow ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul hc]
  rw [e] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1

/-! ## (iii) Comparison of the maximizers on `□_n` and `□_{n+1}` -/

namespace GeneralCoefficientField

variable (a : GeneralCoefficientField d Λ)

/-- **Lemma 10.16, (iii), pointwise in the field**: for the maximizers `S` on `□_{n+1}` and `T` on
`□_n` of the same `(X, X*)`,
`⨍_{□_n} |S - T|² ≤ 2 C 3^d · 3^{-d} Σ_z (J(z + □_n) - J(□_{n+1}))`, with
`C = 1 + 2Λ² + 2 max(Λ, 1)`. -/
theorem setAverage_euclideanSq_sub_le_defect (n : ℕ) {p q qs ps : Vec d}
    {S₁ S₂ T₁ T₂ : Vec d → Vec d}
    (hS : a.IsResponseMaximizer (triadicCube d (n + 1)) p q qs ps S₁ S₂)
    (hT : a.IsResponseMaximizer (triadicCube d n) p q qs ps T₁ T₂) :
    ⨍ x in triadicCube d n, (euclideanSq (S₁ x - T₁ x) + euclideanSq (S₂ x - T₂ x)) ≤
      2 * (1 + 2 * Λ ^ 2 + 2 * max Λ 1) * 3 ^ d *
        ∑ k : Fin d → Fin 3, (1 / 3 ^ d : ℝ) *
          (a.doubleJ (triadicSubcube n k) p q qs ps -
            a.doubleJ (triadicCube d (n + 1)) p q qs ps) := by
  classical
  have hdisj : Pairwise (Function.onFun Disjoint fun k : Fin d → Fin 3 =>
      ((subcubeDomain d n k : Domain d) : Set (Vec d))) := by
    intro k k' hkk'
    have h := pairwise_disjoint_triadicSubcube (d := d) n hkk'
    simpa only [Function.onFun, coe_subcubeDomain] using h
  have hsub : ∀ k : Fin d → Fin 3, ((subcubeDomain d n k : Domain d) : Set (Vec d)) ⊆
      ((triadicCubeDomain d (n + 1) : Domain d) : Set (Vec d)) := fun k => by
    rw [coe_subcubeDomain, coe_triadicCubeDomain]
    exact triadicSubcube_subset n k
  have hcover : volume (((triadicCubeDomain d (n + 1) : Domain d) : Set (Vec d)) \
      ⋃ k : Fin d → Fin 3, ((subcubeDomain d n k : Domain d) : Set (Vec d))) = 0 := by
    simp only [coe_subcubeDomain, coe_triadicCubeDomain]
    exact volume_triadicCube_diff n
  choose T₁' T₂' hT' using fun k : Fin d → Fin 3 =>
    a.exists_isResponseMaximizer (subcubeDomain d n k) p q qs ps
  have h13 := a.lemma_10_13 (triadicCubeDomain d (n + 1)) (subcubeDomain d n) hdisj hsub hcover
    hS hT'
  simp only [coe_subcubeDomain, coe_triadicCubeDomain, volumeReal_triadicSubcube_div] at h13
  -- the centre cell
  obtain ⟨k0, hk0⟩ : ∃ k0 : Fin d → Fin 3, k0 = fun _ => 1 := ⟨_, rfl⟩
  have hk0set : triadicSubcube (d := d) n k0 = triadicCube d n := by
    rw [hk0]
    exact triadicSubcube_centre_eq n
  have hnn : ∀ k ∈ (Finset.univ : Finset (Fin d → Fin 3)), 0 ≤ (1 / 3 ^ d : ℝ) *
      ⨍ x in triadicSubcube n k, (1 / 2 : ℝ) * representativePairing (a x)
        (S₁ x - T₁' k x) (S₂ x - T₂' k x) (S₁ x - T₁' k x) (S₂ x - T₂' k x) := fun k _ => by
    refine mul_nonneg (by positivity) ?_
    rw [setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr measureReal_nonneg) (integral_nonneg fun x =>
      mul_nonneg (by norm_num) (a.representativePairing_self_nonneg x _ _))
  have hcentre := (Finset.single_le_sum hnn (Finset.mem_univ k0)).trans_eq h13
  have hT0 : a.IsResponseMaximizer (triadicCube d n) p q qs ps (T₁' k0) (T₂' k0) := by
    have h := hT' k0
    rwa [coe_subcubeDomain, hk0set] at h
  have hu := a.isResponseMaximizer_unique (triadicCubeDomain d n) hT0 hT
  have hae₁ : T₁' k0 =ᵐ[volume.restrict (triadicCube d n)] T₁ := hu.1
  have hae₂ : T₂' k0 =ᵐ[volume.restrict (triadicCube d n)] T₂ := hu.2
  have hcongr : ⨍ x in triadicCube d n, (1 / 2 : ℝ) * representativePairing (a x)
      (S₁ x - T₁ x) (S₂ x - T₂ x) (S₁ x - T₁ x) (S₂ x - T₂ x) =
      ⨍ x in triadicSubcube n k0, (1 / 2 : ℝ) * representativePairing (a x)
        (S₁ x - T₁' k0 x) (S₂ x - T₂' k0 x) (S₁ x - T₁' k0 x) (S₂ x - T₂' k0 x) := by
    rw [hk0set]
    refine average_congr ?_
    filter_upwards [hae₁, hae₂] with x h1 h2
    rw [h1, h2]
  rw [← hcongr] at hcentre
  -- the coercivity of the pairing
  have hsub1 := triadicCube_subset_triadicCube_succ (d := d) n
  have hSr : a.IsResponseField (triadicCube d n) S₁ S₂ :=
    hS.1.restrict a (isOpen_triadicCube' (n + 1)) (isOpen_triadicCube' n) hsub1
  have hv₁ : MemLp (fun x => S₁ x - T₁ x) 2 (volume.restrict (triadicCube d n)) :=
    hSr.1.1.sub hT.1.1.1
  have hv₂ : MemLp (fun x => S₂ x - T₂ x) 2 (volume.restrict (triadicCube d n)) :=
    hSr.2.1.1.sub hT.1.2.1.1
  have hI : Integrable (fun x => representativePairing (a x) (S₁ x - T₁ x) (S₂ x - T₂ x)
      (S₁ x - T₁ x) (S₂ x - T₂ x)) (volume.restrict (triadicCube d n)) :=
    a.integrable_representativePairing hv₁ hv₂ hv₁ hv₂
  have hM : 0 ≤ 2 * (1 + 2 * Λ ^ 2 + 2 * max Λ 1) := by positivity
  have hint : ∫ x in triadicCube d n, (euclideanSq (S₁ x - T₁ x) + euclideanSq (S₂ x - T₂ x)) ≤
      ∫ x in triadicCube d n, (2 * (1 + 2 * Λ ^ 2 + 2 * max Λ 1)) * ((1 / 2 : ℝ) *
        representativePairing (a x) (S₁ x - T₁ x) (S₂ x - T₂ x) (S₁ x - T₁ x) (S₂ x - T₂ x)) :=
    integral_mono_of_nonneg
      (Eventually.of_forall fun x => add_nonneg (euclideanSq_nonneg _) (euclideanSq_nonneg _))
      ((hI.const_mul (1 / 2 : ℝ)).const_mul _)
      (Eventually.of_forall fun x => by
        have h := a.euclideanSq_add_le_mul_representativePairing x (S₁ x - T₁ x) (S₂ x - T₂ x)
        linarith)
  have h1 : ⨍ x in triadicCube d n, (euclideanSq (S₁ x - T₁ x) + euclideanSq (S₂ x - T₂ x)) ≤
      2 * (1 + 2 * Λ ^ 2 + 2 * max Λ 1) * ⨍ x in triadicCube d n, (1 / 2 : ℝ) *
        representativePairing (a x) (S₁ x - T₁ x) (S₂ x - T₂ x) (S₁ x - T₁ x) (S₂ x - T₂ x) := by
    rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
    have h := mul_le_mul_of_nonneg_left hint
      (inv_nonneg.mpr (measureReal_nonneg : 0 ≤ volume.real (triadicCube d n)))
    rw [integral_const_mul] at h
    exact h.trans_eq (by ring)
  have h3 : (0 : ℝ) < 3 ^ d := by positivity
  have h2 : ⨍ x in triadicCube d n, (1 / 2 : ℝ) * representativePairing (a x)
      (S₁ x - T₁ x) (S₂ x - T₂ x) (S₁ x - T₁ x) (S₂ x - T₂ x) ≤
      3 ^ d * ∑ k : Fin d → Fin 3, (1 / 3 ^ d : ℝ) *
        (a.doubleJ (triadicSubcube n k) p q qs ps -
          a.doubleJ (triadicCube d (n + 1)) p q qs ps) := by
    have h4 := mul_le_mul_of_nonneg_left hcentre h3.le
    refine le_of_eq_of_le ?_ h4
    field_simp
  refine h1.trans ((mul_le_mul_of_nonneg_left h2 hM).trans_eq ?_)
  ring

/-- **The density `D_n`**: `3^{-d} Σ_z (J(z + □_n, X, X*) - J(□_{n+1}, X, X*))` over the `3^d` cells
of the partition of `□_{n+1}`. It is the sum of the weights times the defects of subadditivity
(10.44), and its expectation is `E J(□_n) - E J(□_{n+1})`. -/
def blockDefectDensity (n : ℕ) (X Xs : BlockVec d) : ℝ :=
  ∑ k : Fin d → Fin 3, (1 / 3 ^ d : ℝ) *
    (a.blockJ (triadicSubcube n k) X Xs - a.blockJ (triadicCube d (n + 1)) X Xs)

/-- **Lemma 10.16, (iii), pointwise in the field**, in the notation of Section 10.3:
`⨍_{□_n} |S(□_n) - S(□_{n+1})|² ≤ 2 C 3^d D_n`. -/
theorem setAverage_euclideanSq_sub_le_blockDefectDensity (n : ℕ) {X Xs : BlockVec d}
    {S₁ S₂ T₁ T₂ : Vec d → Vec d}
    (hS : a.IsResponseMaximizer (triadicCube d (n + 1)) X.1 X.2 Xs.1 Xs.2 S₁ S₂)
    (hT : a.IsResponseMaximizer (triadicCube d n) X.1 X.2 Xs.1 Xs.2 T₁ T₂) :
    ⨍ x in triadicCube d n, (euclideanSq (S₁ x - T₁ x) + euclideanSq (S₂ x - T₂ x)) ≤
      2 * (1 + 2 * Λ ^ 2 + 2 * max Λ 1) * 3 ^ d * a.blockDefectDensity n X Xs := by
  unfold blockDefectDensity
  exact a.setAverage_euclideanSq_sub_le_defect n hS hT

end GeneralCoefficientField

section Expectation

variable {P : Measure (GeneralCoefficientField d Λ)}

/-- `D_n` is integrable. -/
theorem integrable_blockDefectDensity [IsFiniteMeasure P] (n : ℕ) (X Xs : BlockVec d) :
    Integrable (fun a : GeneralCoefficientField d Λ => a.blockDefectDensity n X Xs) P := by
  have hint : ∀ D : Domain d, Integrable
      (fun a : GeneralCoefficientField d Λ => a.blockJ (D : Set (Vec d)) X Xs) P :=
    fun D => integrable_blockJ D X Xs
  have hintS : ∀ k : Fin d → Fin 3,
      Integrable (fun a : GeneralCoefficientField d Λ => a.blockJ (triadicSubcube n k) X Xs) P :=
    fun k => by simpa only [coe_subcubeDomain] using hint (subcubeDomain d n k)
  have hJ1 : Integrable
      (fun a : GeneralCoefficientField d Λ => a.blockJ (triadicCube d (n + 1)) X Xs) P :=
    hint (triadicCubeDomain d (n + 1))
  have hintK : ∀ k : Fin d → Fin 3, Integrable (fun a : GeneralCoefficientField d Λ =>
      (1 / 3 ^ d : ℝ) *
        (a.blockJ (triadicSubcube n k) X Xs - a.blockJ (triadicCube d (n + 1)) X Xs)) P :=
    fun k => ((hintS k).sub hJ1).const_mul _
  show Integrable (fun a : GeneralCoefficientField d Λ => ∑ k : Fin d → Fin 3, (1 / 3 ^ d : ℝ) *
    (a.blockJ (triadicSubcube n k) X Xs - a.blockJ (triadicCube d (n + 1)) X Xs)) P
  exact integrable_finsetSum _ fun k _ => hintK k

/-- **Stationarity**: `E[D_n] = E[J(□_n, X, X*)] - E[J(□_{n+1}, X, X*)]`. -/
theorem integral_blockDefectDensity (hP : GeneralLawHypotheses P) (n : ℕ) (X Xs : BlockVec d) :
    ∫ a, a.blockDefectDensity n X Xs ∂P =
      ∫ a, a.blockJ (triadicCube d n) X Xs ∂P -
        ∫ a, a.blockJ (triadicCube d (n + 1)) X Xs ∂P := by
  have : IsProbabilityMeasure P := hP.1
  have hint : ∀ D : Domain d, Integrable
      (fun a : GeneralCoefficientField d Λ => a.blockJ (D : Set (Vec d)) X Xs) P :=
    fun D => integrable_blockJ D X Xs
  have hintS : ∀ k : Fin d → Fin 3,
      Integrable (fun a : GeneralCoefficientField d Λ => a.blockJ (triadicSubcube n k) X Xs) P :=
    fun k => by simpa only [coe_subcubeDomain] using hint (subcubeDomain d n k)
  have hJ1 : Integrable
      (fun a : GeneralCoefficientField d Λ => a.blockJ (triadicCube d (n + 1)) X Xs) P :=
    hint (triadicCubeDomain d (n + 1))
  have hsub : ∀ k : Fin d → Fin 3, ∫ a, a.blockJ (triadicSubcube n k) X Xs ∂P =
      ∫ a, a.blockJ (triadicCube d n) X Xs ∂P := fun k => by
    have h := integral_blockJ_shiftDomain (triadicCubeDomain d n) hP (subcubeOffset n k) X Xs
    have e : (triadicSubcube n k : Set (Vec d)) =
        ((subcubeDomain d n k : Domain d) : Set (Vec d)) := (coe_subcubeDomain n k).symm
    rw [e]
    exact h
  have hk : ∀ k : Fin d → Fin 3, ∫ a, (1 / 3 ^ d : ℝ) *
      (a.blockJ (triadicSubcube n k) X Xs - a.blockJ (triadicCube d (n + 1)) X Xs) ∂P =
      (1 / 3 ^ d : ℝ) * (∫ a, a.blockJ (triadicCube d n) X Xs ∂P -
        ∫ a, a.blockJ (triadicCube d (n + 1)) X Xs ∂P) := fun k => by
    rw [integral_const_mul, integral_sub (hintS k) hJ1, hsub k]
  have hintK : ∀ k : Fin d → Fin 3, Integrable (fun a : GeneralCoefficientField d Λ =>
      (1 / 3 ^ d : ℝ) *
        (a.blockJ (triadicSubcube n k) X Xs - a.blockJ (triadicCube d (n + 1)) X Xs)) P :=
    fun k => ((hintS k).sub hJ1).const_mul _
  show ∫ a, ∑ k : Fin d → Fin 3, (1 / 3 ^ d : ℝ) *
    (a.blockJ (triadicSubcube n k) X Xs - a.blockJ (triadicCube d (n + 1)) X Xs) ∂P = _
  rw [integral_finsetSum _ fun k _ => hintK k]
  simp only [hk, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  rw [← mul_assoc, mul_one_div_cancel (by positivity), one_mul]

/-- The decrease `E J(□_n) - E J(□_{n+1})` is homogeneous of degree two in `(X, X*)`. -/
theorem integral_blockJ_sub_smul [IsProbabilityMeasure P] (n : ℕ) (c : ℝ) (X Xs : BlockVec d) :
    ∫ a, a.blockJ (triadicCube d n) (c • X) (c • Xs) ∂P -
        ∫ a, a.blockJ (triadicCube d (n + 1)) (c • X) (c • Xs) ∂P =
      c ^ 2 * (∫ a, a.blockJ (triadicCube d n) X Xs ∂P -
        ∫ a, a.blockJ (triadicCube d (n + 1)) X Xs ∂P) := by
  rw [integral_blockJ_triadicCube_sub_eq, integral_blockJ_triadicCube_sub_eq]
  simp only [_root_.Homogenization.blockMatVecMul_smul,
    _root_.Homogenization.blockVecDot_smul_left, _root_.Homogenization.blockVecDot_smul_right]
  ring

/-- **Lemma 10.16, (iii)**, expectation of `D_n`: for `X, X*` in the ball of radius `t`,
`E[D_n] ≤ t² τ_n`. -/
theorem integral_blockDefectDensity_le (hP : GeneralLawHypotheses P) (n : ℕ) {t : ℝ} (ht : 0 < t)
    {X Xs : BlockVec d} (hX : euclideanSq X.1 + euclideanSq X.2 < t ^ 2)
    (hXs : euclideanSq Xs.1 + euclideanSq Xs.2 < t ^ 2) :
    ∫ a, a.blockDefectDensity n X Xs ∂P ≤ t ^ 2 * blockSubadditivityDefect P n := by
  have : IsProbabilityMeasure P := hP.1
  rw [integral_blockDefectDensity hP]
  have ht2 : 0 < t ^ 2 := by positivity
  have hscale : ∀ Y : BlockVec d, euclideanSq Y.1 + euclideanSq Y.2 < t ^ 2 →
      t⁻¹ • Y ∈ blockUnitBall d := fun Y hY => by
    show euclideanSq (t⁻¹ • Y).1 + euclideanSq (t⁻¹ • Y).2 < 1
    have e1 : (t⁻¹ • Y).1 = t⁻¹ • Y.1 := rfl
    have e2 : (t⁻¹ • Y).2 = t⁻¹ • Y.2 := rfl
    rw [e1, e2, euclideanSq_smul_scale, euclideanSq_smul_scale, ← mul_add]
    calc t⁻¹ ^ 2 * (euclideanSq Y.1 + euclideanSq Y.2) < t⁻¹ ^ 2 * t ^ 2 :=
          mul_lt_mul_of_pos_left hY (by positivity)
      _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ ht.ne', one_pow]
  have hτ : ∫ a, a.blockJ (triadicCube d n) (t⁻¹ • X) (t⁻¹ • Xs) ∂P -
      ∫ a, a.blockJ (triadicCube d (n + 1)) (t⁻¹ • X) (t⁻¹ • Xs) ∂P ≤
      blockSubadditivityDefect P n := by
    unfold blockSubadditivityDefect
    exact le_ciSup (bddAbove_blockSubadditivityDefect hP n)
      ((⟨t⁻¹ • X, hscale X hX⟩, ⟨t⁻¹ • Xs, hscale Xs hXs⟩) :
        blockUnitBall d × blockUnitBall d)
  have key := integral_blockJ_sub_smul (P := P) n t (t⁻¹ • X) (t⁻¹ • Xs)
  rw [smul_inv_smul₀ ht.ne', smul_inv_smul₀ ht.ne'] at key
  rw [key]
  exact mul_le_mul_of_nonneg_left hτ ht2.le

/-- **Lemma 10.16, (iii)**: for every choice of the maximizers on `□_{n+1}` and `□_n` of `(X, X*)`
in the ball of radius `t`, `E ⨍_{□_n} |S(□_n) - S(□_{n+1})|² ≤ 2 C 3^d t² τ_n`, with
`C = 1 + 2Λ² + 2 max(Λ, 1)`. The integrand is nonnegative and bounded by the integrable function
`2 C 3^d D_n`, so no measurability of the choice of the maximizers is used. -/
theorem integral_setAverage_euclideanSq_sub_le (hP : GeneralLawHypotheses P) (n : ℕ) {t : ℝ}
    (ht : 0 < t) {X Xs : BlockVec d} (hX : euclideanSq X.1 + euclideanSq X.2 < t ^ 2)
    (hXs : euclideanSq Xs.1 + euclideanSq Xs.2 < t ^ 2)
    {S₁ S₂ T₁ T₂ : GeneralCoefficientField d Λ → Vec d → Vec d}
    (hS : ∀ a : GeneralCoefficientField d Λ,
      a.IsResponseMaximizer (triadicCube d (n + 1)) X.1 X.2 Xs.1 Xs.2 (S₁ a) (S₂ a))
    (hT : ∀ a : GeneralCoefficientField d Λ,
      a.IsResponseMaximizer (triadicCube d n) X.1 X.2 Xs.1 Xs.2 (T₁ a) (T₂ a)) :
    ∫ a, (⨍ x in triadicCube d n,
        (euclideanSq (S₁ a x - T₁ a x) + euclideanSq (S₂ a x - T₂ a x))) ∂P ≤
      2 * (1 + 2 * Λ ^ 2 + 2 * max Λ 1) * 3 ^ d * (t ^ 2 * blockSubadditivityDefect P n) := by
  have : IsProbabilityMeasure P := hP.1
  have hnn : ∀ a : GeneralCoefficientField d Λ, 0 ≤ ⨍ x in triadicCube d n,
      (euclideanSq (S₁ a x - T₁ a x) + euclideanSq (S₂ a x - T₂ a x)) := fun a => by
    rw [setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr measureReal_nonneg) (integral_nonneg fun x =>
      add_nonneg (euclideanSq_nonneg _) (euclideanSq_nonneg _))
  have h1 : ∫ a, (⨍ x in triadicCube d n,
        (euclideanSq (S₁ a x - T₁ a x) + euclideanSq (S₂ a x - T₂ a x))) ∂P ≤
      ∫ a, (2 * (1 + 2 * Λ ^ 2 + 2 * max Λ 1) * 3 ^ d) * a.blockDefectDensity n X Xs ∂P :=
    integral_mono_of_nonneg (Eventually.of_forall hnn)
      ((integrable_blockDefectDensity (P := P) n X Xs).const_mul
        (2 * (1 + 2 * Λ ^ 2 + 2 * max Λ 1) * 3 ^ d))
      (Eventually.of_forall fun a => a.setAverage_euclideanSq_sub_le_blockDefectDensity n (hS a)
        (hT a))
  rw [integral_const_mul] at h1
  have h2 := integral_blockDefectDensity_le hP n ht hX hXs
  have h0 : 0 ≤ 2 * (1 + 2 * Λ ^ 2 + 2 * max Λ 1) * 3 ^ d := by positivity
  exact h1.trans (mul_le_mul_of_nonneg_left h2 h0)

end Expectation

end QSH
