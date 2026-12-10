import QuantitativeStochasticHomogenization.Ch02.Sec02.Proposition211
import QuantitativeStochasticHomogenization.Ch02.Sec02.DualEnergyLocal
import QuantitativeStochasticHomogenization.Ch02.Sec02.DualEnergyTranslation
import QuantitativeStochasticHomogenization.Ch02.Sec02.DualityDefectMeasurable
import QuantitativeStochasticHomogenization.Ch01.Sec03.TriadicPartition
import QuantitativeStochasticHomogenization.Ch01.Sec03.LocalMeasurability

/-!
# Theorem 2.4 by the printed proof

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 2.2, the proof of Theorem 2.4 (AKM 4795-4819), from Proposition 2.11.

Step 1 (AKM 4795-4799): `J(U, p, ā p)` is `F(U)`-measurable, subadditive and bounded by (2.11),
so Lemma A.7 (`osBound_triadicCube_sub_two_integral`) gives, for `m ≤ n` and `p ∈ B₁`,
`J(□_n, p, ā p) ≤ 2 E[J(□_m, p, ā p)] + O₁(C 3^{-d(n-m)})`
(`osBound_dualityDefect_sub_two_integral`). The variable `ρ(U)` of Lemma A.7 is `J(U, p, ā p)` on
nonempty sets and `0` on the empty set (`cubeDefect`), since Lemma A.7 quantifies over all cubes,
including those of nonpositive side.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

open BaseExponent

/-! ## The local σ-algebras `F(U)` -/

/-- The assumption (0.11) of `LawHypotheses` is the unit range of dependence of the local
σ-algebras `F(U)` in the sense of Appendix A. -/
theorem hasUnitRange_localSigma {P : Measure (CoefficientField d Λ)} (hP : LawHypotheses P) :
    HasUnitRange P (localSigma (d := d) (Λ := Λ)) :=
  fun U W hU hW hUW => hP.2.2 U W hU hW hUW

theorem monotone_localSigma_t24 : Monotone (localSigma (d := d) (Λ := Λ)) := by
  intro U W hUW
  refine iSup_le fun φ => ?_
  exact le_iSup_of_le (⟨φ.1, φ.2.trans hUW⟩ :
    {φ : SmoothCompactTest d // tsupport φ.toFun ⊆ W}) le_rfl

theorem localSigma_le_measurableSpace_t24 (U : Set (Vec d)) :
    localSigma (Λ := Λ) U ≤ (inferInstance : MeasurableSpace (CoefficientField d Λ)) :=
  iSup_le fun u => le_iSup_of_le u.1 le_rfl

theorem zero_le_of_lawHypotheses [NeZero d] {P : Measure (CoefficientField d Λ)}
    (hP : LawHypotheses P) : 0 ≤ Λ := by
  have := hP.1
  obtain ⟨a₀⟩ := nonempty_of_isProbabilityMeasure P
  exact zero_le_one.trans (one_le_of_coefficientField a₀)

/-- Stationarity (0.10): `X ∘ T_z` and `X` have the same law for `z ∈ ℤ^d`. -/
theorem identDistrib_comp_translate_latticeShift {P : Measure (CoefficientField d Λ)}
    (hP : LawHypotheses P) {g : CoefficientField d Λ → ℝ} (hg : Measurable g)
    (z : LatticeIndex d) :
    IdentDistrib (fun a => g (translate (latticeShift z) a)) g P P := by
  have hmap := hP.2.1 z
  have hT : AEMeasurable (translate (d := d) (Λ := Λ) (latticeShift z)) P :=
    (measurable_translateCoefficient _).aemeasurable
  have hg' : AEMeasurable g (Measure.map (translate (latticeShift z)) P) := by
    rw [hmap]
    exact hg.aemeasurable
  refine ⟨hg.comp_aemeasurable hT, hg.aemeasurable, ?_⟩
  calc Measure.map (fun a => g (translate (latticeShift z) a)) P
      = Measure.map (g ∘ translate (latticeShift z)) P := rfl
    _ = Measure.map g (Measure.map (translate (latticeShift z)) P) :=
        (AEMeasurable.map_map_of_aemeasurable hg' hT).symm
    _ = Measure.map g P := by rw [hmap]

/-! ## Cubes -/

private theorem isOpen_cube_aux (c : Vec d) (R : ℝ) : IsOpen (cube c R) := by
  have e : cube c R = ⋂ i, {x : Vec d | |x i - c i| < R / 2} := by
    ext x
    simp [cube]
  rw [e]
  exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const

private theorem isBounded_cube_aux (c : Vec d) (R : ℝ) : Bornology.IsBounded (cube c R) := by
  refine (Metric.isBounded_closedBall (x := c) (r := max (R / 2) 0)).subset fun x hx => ?_
  rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg (le_max_right _ _)]
  intro i
  rw [Real.norm_eq_abs]
  exact (show |x i - c i| < R / 2 from hx i).le.trans (le_max_left _ _)

private theorem convex_cube_aux (c : Vec d) (R : ℝ) : Convex ℝ (cube c R) := by
  have e : cube c R =
      ⋂ i, (LinearMap.proj i : (Vec d) →ₗ[ℝ] ℝ) ⁻¹' Metric.ball (c i) (R / 2) := by
    ext x
    simp [cube, Real.dist_eq]
  rw [e]
  exact convex_iInter fun i => (convex_ball _ _).linear_preimage _

private theorem preimage_sub_cube_aux (c y : Vec d) (R : ℝ) :
    {x | x - y ∈ cube c R} = cube (c + y) R := by
  ext x
  simp only [cube, Set.mem_ofPred_eq, Pi.sub_apply, Pi.add_apply]
  refine forall_congr' fun i => ?_
  rw [show x i - y i - c i = x i - (c i + y i) by ring]

private theorem cube_nonempty_aux (c : Vec d) {R : ℝ} (hR : 0 < R) : (cube c R).Nonempty :=
  ⟨c, show ∀ i, |c i - c i| < R / 2 from fun i => by
    rw [sub_self, abs_zero]
    exact half_pos hR⟩

private theorem compl_cube_nonempty_aux [NeZero d] (c : Vec d) (R : ℝ) :
    (cube c R)ᶜ.Nonempty := by
  refine ⟨fun i => c i + (|R| + 1), Set.mem_compl fun hx => ?_⟩
  have h : |(c ⟨0, Nat.pos_of_neZero d⟩ + (|R| + 1)) - c ⟨0, Nat.pos_of_neZero d⟩| < R / 2 :=
    hx ⟨0, Nat.pos_of_neZero d⟩
  rw [add_sub_cancel_left, abs_of_pos (by positivity)] at h
  have := le_abs_self R
  have := abs_nonneg R
  linarith

private theorem latticeShift_partitionCenter_eq (N k : ℕ) (j : Fin d → Fin (3 ^ k)) :
    latticeShift (partitionCenter N k j) = (3 : ℝ) ^ N • triadicOffset k j := by
  funext i
  rw [latticeShift_partitionCenter_apply]
  simp [triadicOffset]

private theorem partitionCube_eq_cube_offset (N k : ℕ) (j : Fin d → Fin (3 ^ k)) :
    partitionCube N k j = cube ((3 : ℝ) ^ N • triadicOffset k j) ((3 : ℝ) ^ N) := by
  rw [partitionCube_eq_cube, latticeShift_partitionCenter_eq]

/-! ## Step 1: `J(U, p, ā p)` as the variable of Lemma A.7 -/

/-- The bound `½ (1 + C) C + 1` of `J(U, p, ā p)` for `p ∈ B₁`, by (2.11), with
`C = structuralMatrixConst d Λ`. -/
def cubeDefectBound (d : ℕ) (Λ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (1 + structuralMatrixConst d Λ) * structuralMatrixConst d Λ + 1

theorem cubeDefectBound_pos (d : ℕ) (Λ : ℝ) : 0 < cubeDefectBound d Λ := by
  have h := structuralMatrixConst_nonneg d Λ
  unfold cubeDefectBound
  exact add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) h) one_pos

/-- (2.11): `0 ≤ J(U, p, ā p) ≤ ½ (1 + C) C + 1` for `p ∈ B₁`. -/
theorem dualityDefect_homogenizedMatrix_le_bound [NeZero d] {P : Measure (CoefficientField d Λ)}
    (hP : LawHypotheses P) (a : CoefficientField d Λ) {U : Set (Vec d)} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (hUc : Convex ℝ U) (hne : U.Nonempty) {p : Vec d}
    (hp : p ∈ originBall d 1) :
    0 ≤ dualityDefect a U p ((homogenizedMatrix P).mulVec p) ∧
      dualityDefect a U p ((homogenizedMatrix P).mulVec p) ≤ cubeDefectBound d Λ := by
  have hJ := dualityDefect_homogenizedMatrix_le hP a hUo hUb hUc hne hp
  have hst := frobeniusNorm_sub_homogenizedMatrix_add_le hP a hUo hUb hUc hne
  have hC := structuralMatrixConst_nonneg d Λ
  have h1 : 0 ≤ (1 / 2 : ℝ) * (1 + structuralMatrixConst d Λ) :=
    mul_nonneg (by norm_num) (by linarith)
  have h2 := mul_le_mul_of_nonneg_left hst h1
  refine ⟨hJ.1, ?_⟩
  unfold cubeDefectBound
  linarith [hJ.2]

open Classical in
/-- The variable `ρ(U)` of Lemma A.7: `J(U, p, ā p)` if `U` is nonempty, `0` otherwise. -/
def cubeDefect (P : Measure (CoefficientField d Λ)) (p : Vec d) (U : Set (Vec d))
    (a : CoefficientField d Λ) : ℝ :=
  if U.Nonempty then dualityDefect a U p ((homogenizedMatrix P).mulVec p) else 0

theorem cubeDefect_of_nonempty {P : Measure (CoefficientField d Λ)} {p : Vec d}
    {U : Set (Vec d)} {a : CoefficientField d Λ} (h : U.Nonempty) :
    cubeDefect P p U a = dualityDefect a U p ((homogenizedMatrix P).mulVec p) := by
  unfold cubeDefect
  simp only [h, ↓reduceIte]

theorem cubeDefect_of_not_nonempty {P : Measure (CoefficientField d Λ)} {p : Vec d}
    {U : Set (Vec d)} {a : CoefficientField d Λ} (h : ¬ U.Nonempty) :
    cubeDefect P p U a = 0 := by
  unfold cubeDefect
  simp only [h, ↓reduceIte]

theorem cubeDefect_triadicCube {P : Measure (CoefficientField d Λ)} {p : Vec d} (n : ℕ)
    (a : CoefficientField d Λ) :
    cubeDefect P p (triadicCube d n) a =
      dualityDefect a (triadicCube d n) p ((homogenizedMatrix P).mulVec p) :=
  cubeDefect_of_nonempty (triadicCube_nonempty n)

theorem cubeDefect_cube_pow {P : Measure (CoefficientField d Λ)} {p : Vec d} (c : Vec d)
    (N : ℕ) (a : CoefficientField d Λ) :
    cubeDefect P p (cube c ((3 : ℝ) ^ N)) a =
      dualityDefect a (cube c ((3 : ℝ) ^ N)) p ((homogenizedMatrix P).mulVec p) :=
  cubeDefect_of_nonempty (cube_nonempty_aux c (by positivity))

/-- `ρ(U) ∈ [0, K]` with `K = ½ (1 + C) C + 1`, by (2.11). -/
theorem cubeDefect_bounds [NeZero d] {P : Measure (CoefficientField d Λ)} (hP : LawHypotheses P)
    {p : Vec d} (hp : p ∈ originBall d 1) (c : Vec d) (R : ℝ) (a : CoefficientField d Λ) :
    0 ≤ cubeDefect P p (cube c R) a ∧ cubeDefect P p (cube c R) a ≤ cubeDefectBound d Λ := by
  by_cases h : (cube c R).Nonempty
  · rw [cubeDefect_of_nonempty h]
    exact dualityDefect_homogenizedMatrix_le_bound hP a (isOpen_cube_aux c R)
      (isBounded_cube_aux c R) (convex_cube_aux c R) h hp
  · rw [cubeDefect_of_not_nonempty h]
    exact ⟨le_rfl, (cubeDefectBound_pos d Λ).le⟩

/-- `ρ(U)` is `F(U)`-measurable: `μ(U, p)` and `μ*(U, q)` are
(`measurable_dirichletEnergy_localSigma`, `measurable_dualEnergy_localSigma`). -/
theorem measurable_cubeDefect_localSigma [NeZero d] (hΛ : 0 ≤ Λ)
    (P : Measure (CoefficientField d Λ)) (p : Vec d) (c : Vec d) (R : ℝ) :
    Measurable[localSigma (cube c R)] (cubeDefect P p (cube c R)) := by
  by_cases h : (cube c R).Nonempty
  · have e : cubeDefect P p (cube c R) =
        fun a => dualityDefect a (cube c R) p ((homogenizedMatrix P).mulVec p) :=
      funext fun a => cubeDefect_of_nonempty h
    rw [e]
    have hU0 : volume (cube c R) ≠ 0 := ((isOpen_cube_aux c R).measure_pos volume h).ne'
    have hUt : volume (cube c R) ≠ ⊤ := (isBounded_cube_aux c R).measure_lt_top.ne
    exact ((measurable_dirichletEnergy_localSigma (isOpen_cube_aux c R)
      (compl_cube_nonempty_aux c R) hUt hΛ p).add
      (measurable_dualEnergy_localSigma (isOpen_cube_aux c R) (compl_cube_nonempty_aux c R) hU0
        hUt hΛ _)).sub_const _
  · have e : cubeDefect P p (cube c R) = fun _ => 0 :=
      funext fun a => cubeDefect_of_not_nonempty h
    rw [e]
    exact measurable_const

/-- Translation: `ρ(y + □)(a) = ρ(□)(T_y a)`, by `dualityDefect_preimage_sub`. -/
theorem cubeDefect_cube_add (P : Measure (CoefficientField d Λ)) (p y c : Vec d) (R : ℝ)
    (a : CoefficientField d Λ) :
    cubeDefect P p (cube (c + y) R) a = cubeDefect P p (cube c R) (translate y a) := by
  by_cases h : (cube c R).Nonempty
  · have h' : (cube (c + y) R).Nonempty := by
      obtain ⟨x, hx⟩ := h
      refine ⟨x + y, ?_⟩
      rw [← preimage_sub_cube_aux]
      show x + y - y ∈ cube c R
      rwa [add_sub_cancel_right]
    rw [cubeDefect_of_nonempty h, cubeDefect_of_nonempty h', ← preimage_sub_cube_aux,
      dualityDefect_preimage_sub y a (isOpen_cube_aux c R)
        (isBounded_cube_aux c R).measure_lt_top.ne]
  · have h' : ¬ (cube (c + y) R).Nonempty := by
      rintro ⟨x, hx⟩
      rw [← preimage_sub_cube_aux] at hx
      exact h ⟨x - y, hx⟩
    rw [cubeDefect_of_not_nonempty h, cubeDefect_of_not_nonempty h']

/-- The law of `ρ(z + □)` is that of `ρ(□)` for `z ∈ ℤ^d`, by (0.10). -/
theorem identDistrib_cubeDefect [NeZero d] {P : Measure (CoefficientField d Λ)}
    (hP : LawHypotheses P) (p : Vec d) (z : LatticeIndex d) (c : Vec d) (R : ℝ) :
    IdentDistrib (cubeDefect P p (cube (c + latticeShift z) R)) (cubeDefect P p (cube c R))
      P P := by
  have hg : Measurable (cubeDefect P p (cube c R)) :=
    (measurable_cubeDefect_localSigma (zero_le_of_lawHypotheses hP) P p c R).mono
      (localSigma_le_measurableSpace_t24 _) le_rfl
  have e : cubeDefect P p (cube (c + latticeShift z) R) =
      fun a => cubeDefect P p (cube c R) (translate (latticeShift z) a) :=
    funext fun a => cubeDefect_cube_add P p (latticeShift z) c R a
  rw [e]
  exact identDistrib_comp_translate_latticeShift hP hg z

/-- Subadditivity of `J` along the triadic subdivision, (2.15)
(`dualityDefect_le_sum_of_partition`) on the partition of `c + □_{N+k}` into `3^{kd}` cubes of
side `3^N`. -/
theorem dualityDefect_cube_le_sum [NeZero d] (a : CoefficientField d Λ) (c : Vec d) (N k : ℕ)
    (p q : Vec d) :
    dualityDefect a (cube c ((3 : ℝ) ^ (N + k))) p q ≤ ((3 : ℝ) ^ (k * d))⁻¹ *
      ∑ j : Fin d → Fin (3 ^ k),
        dualityDefect a (cube (c + (3 : ℝ) ^ N • triadicOffset k j) ((3 : ℝ) ^ N)) p q := by
  have e0 : dualityDefect a (cube c ((3 : ℝ) ^ (N + k))) p q =
      dualityDefect (translate c a) (triadicCube d (N + k)) p q := by
    rw [← dualityDefect_preimage_sub c a (isOpen_triadicCube (N + k))
      (volume_triadicCube_ne_top d (N + k)), triadicCube_eq_cube, preimage_sub_cube_aux,
      zero_add]
  have ej : ∀ j : Fin d → Fin (3 ^ k),
      dualityDefect a (cube (c + (3 : ℝ) ^ N • triadicOffset k j) ((3 : ℝ) ^ N)) p q =
        dualityDefect (translate c a) (partitionCube N k j) p q := fun j => by
    rw [partitionCube_eq_cube_offset, ← dualityDefect_preimage_sub c a
      (isOpen_cube_aux ((3 : ℝ) ^ N • triadicOffset k j) ((3 : ℝ) ^ N))
      (isBounded_cube_aux ((3 : ℝ) ^ N • triadicOffset k j) ((3 : ℝ) ^ N)).measure_lt_top.ne,
      preimage_sub_cube_aux, add_comm]
  have h := dualityDefect_le_sum_of_partition (translate c a) (isOpen_triadicCube (N + k))
    (isBounded_triadicCube (N + k)) (convex_triadicCube (N + k)) (triadicCube_nonempty (N + k))
    (isOpen_partitionCube N k) (pairwise_disjoint_partitionCube N k) (partitionCube_subset N k)
    (volume_triadicCube_diff_partitionCube N k) p q
  rw [e0, Finset.mul_sum]
  simp_rw [ej]
  refine h.trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
  rw [volumeReal_partitionCube_div, one_div, ← pow_mul]

/-- (A.8) for `ρ`: subadditivity along the triadic subdivision. -/
theorem cubeDefect_cube_le_sum [NeZero d] (P : Measure (CoefficientField d Λ)) (p c : Vec d)
    (N k : ℕ) (a : CoefficientField d Λ) :
    cubeDefect P p (cube c ((3 : ℝ) ^ (N + k))) a ≤ ((3 : ℝ) ^ (k * d))⁻¹ *
      ∑ j : Fin d → Fin (3 ^ k),
        cubeDefect P p (cube (c + (3 : ℝ) ^ N • triadicOffset k j) ((3 : ℝ) ^ N)) a := by
  simp only [cubeDefect_cube_pow]
  exact dualityDefect_cube_le_sum a c N k p _

/-- **Step 1 of the proof of Theorem 2.4** (AKM 4795-4799): by Lemma A.7, for `m ≤ n` and
`p ∈ B₁`, `J(□_n, p, ā p) ≤ 2 E[J(□_m, p, ā p)] + O₁(2 · 3^d K 3^{-d(n-m)})` with
`K = cubeDefectBound d Λ`. For `m < n` this is (A.9) with `n = m + j + 1`; for `m = n` the
variable is at most `K` (fill). -/
theorem osBound_dualityDefect_sub_two_integral [NeZero d] {P : Measure (CoefficientField d Λ)}
    (hP : LawHypotheses P) {p : Vec d} (hp : p ∈ originBall d 1) {m n : ℕ} (hmn : m ≤ n) :
    OsBound P (fun a => dualityDefect a (triadicCube d n) p ((homogenizedMatrix P).mulVec p) -
        2 * ∫ a', dualityDefect a' (triadicCube d m) p ((homogenizedMatrix P).mulVec p) ∂P) 1
      (2 * 3 ^ d * cubeDefectBound d Λ / 3 ^ ((n - m) * d)) := by
  have := hP.1
  have hΛ := zero_le_of_lawHypotheses hP
  have hK := cubeDefectBound_pos d Λ
  rcases Nat.eq_or_lt_of_le hmn with h | h
  · subst h
    have hmeas : Measurable (fun a =>
        dualityDefect a (triadicCube d m) p ((homogenizedMatrix P).mulVec p) -
          2 * ∫ a', dualityDefect a' (triadicCube d m) p ((homogenizedMatrix P).mulVec p) ∂P) :=
      (measurable_dualityDefect (volume_triadicCube_ne_zero d m) (volume_triadicCube_ne_top d m)
        hΛ p _).sub_const _
    have hb := fun a => dualityDefect_homogenizedMatrix_le_bound hP a (isOpen_triadicCube' m)
      (isBounded_triadicCube m) (convex_triadicCube m) (triadicCube_nonempty m) hp
    have hE : 0 ≤
        ∫ a', dualityDefect a' (triadicCube d m) p ((homogenizedMatrix P).mulVec p) ∂P :=
      integral_nonneg fun a' => (hb a').1
    have hle : ∀ a, dualityDefect a (triadicCube d m) p ((homogenizedMatrix P).mulVec p) -
        2 * ∫ a', dualityDefect a' (triadicCube d m) p ((homogenizedMatrix P).mulVec p) ∂P ≤
          cubeDefectBound d Λ := fun a => by
      have := (hb a).2
      linarith
    have h0 := osBound_of_le_const hmeas one_pos hK (ae_of_all P hle)
    refine h0.mono_scale ?_
    rw [inv_one, Real.rpow_one, Nat.sub_self, zero_mul, pow_zero, div_one]
    have hl := Real.log_two_gt_d9
    have hl0 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have h3 : (1 : ℝ) ≤ 3 ^ d := one_le_pow₀ (by norm_num)
    rw [div_le_iff₀ hl0]
    have h1 : cubeDefectBound d Λ ≤ 2 * cubeDefectBound d Λ * Real.log 2 := by nlinarith
    have h2 : 0 ≤ 2 * cubeDefectBound d Λ * Real.log 2 :=
      mul_nonneg (mul_nonneg zero_le_two hK.le) hl0.le
    nlinarith [mul_nonneg (sub_nonneg.2 h3) h2]
  · obtain ⟨j, rfl⟩ : ∃ j, n = m + j + 1 := ⟨n - m - 1, by omega⟩
    have hA7 := osBound_triadicCube_sub_two_integral (P := P) (F := localSigma)
      (hasUnitRange_localSigma hP) monotone_localSigma_t24 localSigma_le_measurableSpace_t24
      (ρ := cubeDefect P p) hK (measurable_cubeDefect_localSigma hΛ P p)
      (fun c R a => cubeDefect_bounds hP hp c R a) (identDistrib_cubeDefect hP p)
      (fun c N k a => cubeDefect_cube_le_sum P p c N k a) j m
    simp only [cubeDefect_triadicCube] at hA7
    have e : m + j + 1 - m = j + 1 := by omega
    rw [e]
    refine hA7.mono_scale ?_
    have h3 : (0 : ℝ) < 3 ^ (j * d) := by positivity
    have h3d : (1 : ℝ) ≤ 3 ^ d := one_le_pow₀ (by norm_num)
    have e3 : (3 : ℝ) ^ ((j + 1) * d) = 3 ^ (j * d) * 3 ^ d := by rw [add_mul, one_mul, pow_add]
    rw [e3, div_le_div_iff₀ h3 (by positivity)]
    have := mul_nonneg (mul_nonneg hK.le h3.le) (zero_le_one.trans h3d)
    nlinarith

/-! ## Step 2: (2.64) -/

/-- **Step 2 of the proof of Theorem 2.4**, (2.64) (AKM 4801-4804): with `α`, `C` of
Proposition 2.11, for `p ∈ B₁` and `m ≤ n`,
`J(□_n, p, ā p) ≤ 2 C 3^{-mα} + O₁(2 · 3^d K 3^{-d(n-m)})`. -/
theorem estimate_2_64 (hd : 2 ≤ d) (hΛ : 1 < Λ) :
    ∃ α C : ℝ, 0 < α ∧ α ≤ 1 / 2 ∧ 0 ≤ C ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P → ∀ p ∈ originBall d 1,
        ∀ m n : ℕ, m ≤ n →
          OsBound P (fun a =>
            dualityDefect a (triadicCube d n) p ((homogenizedMatrix P).mulVec p) -
              2 * (C * (3 : ℝ) ^ (-((m : ℝ) * α)))) 1
            (2 * 3 ^ d * cubeDefectBound d Λ / 3 ^ ((n - m) * d)) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨α, C, hα, hα2, hC, h211⟩ := proposition_2_11 hd hΛ
  refine ⟨α, C, hα, hα2, hC, fun P hP p hp m n hmn => ?_⟩
  have hΛ0 := zero_le_of_lawHypotheses hP
  have h1 := osBound_dualityDefect_sub_two_integral hP hp hmn
  obtain ⟨-, hbdd, hsup⟩ := h211 P hP m
  have hE : ∫ a, dualityDefect a (triadicCube d m) p ((homogenizedMatrix P).mulVec p) ∂P ≤
      C * (3 : ℝ) ^ (-((m : ℝ) * α)) :=
    (le_ciSup hbdd ⟨p, hp⟩).trans hsup
  refine h1.of_le ((measurable_dualityDefect (volume_triadicCube_ne_zero d n)
    (volume_triadicCube_ne_top d n) hΛ0 p _).sub_const _) fun a => ?_
  linarith

end QSH
