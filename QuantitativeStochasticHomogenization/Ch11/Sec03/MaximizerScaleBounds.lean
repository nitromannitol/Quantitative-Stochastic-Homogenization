import QuantitativeStochasticHomogenization.Ch02.Sec02.PartitionMeanGradient
import QuantitativeStochasticHomogenization.Ch11.Sec03.Lemma115

/-!
# Expectation identities for the maximizer on subcubes

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 11.3, Lemma 11.6, (11.49): the deterministic inequality of
`exists_centeredMeanSq_sub_dot_le_of_isMaximizer` is integrated against the law `P`, using

* `Lagrangian.IsMaximizer.setAverage_euclideanSq_le`: the energy bound
  `⨍_U |∇u|² ≤ 4 (K + |q|)²` for the maximizer of `μ*(U, q)`;
* `integral_sum_muStar_partitionCube_sub`: the expected subadditivity defect of `μ*` over the
  subcubes of `□_{k+r}` is the sum `Σ_{j=k}^{k+r-1} τⱼ*(q)`;
* `integral_sum_euclideanSq_gradient_muStar_partitionCube_sub`: the expected deviation of the
  subcube mean gradients from `E M_k` is the variance of `M_k = D_q μ*(□_k, q)`;
* `vecVariance_gradient_muStar_succ_le_two_mul`: one step up in scale, `σ²ₙ₊₁ ≤ 2 σ²ₙ + 4 τₙ*`.
-/

open MeasureTheory Filter Set

noncomputable section

namespace QSH

variable {d : ℕ} {Λ K : ℝ}

/-- `L(0, x) = 0`, by (11.11) at `p = 0`. -/
private theorem toFun_zero_eq (L : Lagrangian d Λ K) (x : Vec d) : L.toFun 0 x = 0 := by
  have h1 := L.growth_lower 0 x
  have h2 := L.growth_upper 0 x
  have h0 : euclideanSq (0 : Vec d) = 0 := by simp [euclideanSq, dot]
  have h3 : euclideanNorm (0 : Vec d) = 0 := by simp [euclideanNorm, h0]
  rw [h0, h3] at h1 h2
  linarith

/-- **Energy bound for the maximizer of `μ*(U, q)`**: `⨍_U |∇u|² ≤ 4 (K + |q|)²`. -/
theorem Lagrangian.IsMaximizer.setAverage_euclideanSq_le {L : Lagrangian d Λ K} (_hK : 0 ≤ K)
    {U : Set (Vec d)} (hU0 : volume U ≠ 0) (hU : volume U ≠ ⊤) {q : Vec d} {u : Vec d → ℝ}
    {g : Vec d → Vec d} (hu : L.IsMaximizer U q u g) :
    ⨍ x in U, euclideanSq (g x) ≤ 4 * (K + euclideanNorm q) ^ 2 := by
  have hfin : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hU
  have hg : MemLp g 2 (volume.restrict U) := hu.1.2.1
  have hV : 0 < volume.real U := ENNReal.toReal_pos hU0 hU
  set S := K + euclideanNorm q with hS
  have hμ : 0 ≤ L.muStar U q := by
    have h := L.le_muStar_of_H1 hU (u := fun _ => 0) (g := fun _ => 0)
      ⟨(H01_zero U).1, (H01_zero U).2.1, (H01_zero U).2.2.1⟩ q
    simpa [toFun_zero_eq, dot] using h
  have hint1 : Integrable (fun x => -L.toFun (g x) x + dot q (g x)) (volume.restrict U) :=
    (L.integrable_toFun_comp hU hg).neg.add (integrable_dot_comp hU q hg)
  have hint2 := integrable_euclideanSq_of_memLp hg
  have hle : ∫ x in U, (-L.toFun (g x) x + dot q (g x)) ≤
      ∫ x in U, (S ^ 2 - 1 / 4 * euclideanSq (g x)) := by
    refine integral_mono hint1 ((integrable_const _).sub (hint2.const_mul _)) fun x => ?_
    have h1 := L.growth_lower (g x) x
    have h2 := BaseExponent.euclideanNorm_sq (g x)
    have h3 : dot q (g x) ≤ euclideanNorm q * euclideanNorm (g x) := BaseExponent.dot_le q (g x)
    nlinarith [sq_nonneg (euclideanNorm (g x) / 2 - S)]
  rw [integral_sub (integrable_const _) (hint2.const_mul _), integral_const,
    integral_const_mul, Measure.real, Measure.restrict_apply_univ] at hle
  have hμ' : 0 ≤ ∫ x in U, (-L.toFun (g x) x + dot q (g x)) := by
    have h := hu.2
    rw [setAverage_eq, smul_eq_mul] at h
    have : 0 ≤ (volume.real U)⁻¹ * ∫ x in U, (-L.toFun (g x) x + dot q (g x)) := by
      rw [h]; exact hμ
    exact nonneg_of_mul_nonneg_right this (inv_pos.mpr hV)
  rw [setAverage_eq, smul_eq_mul, inv_mul_le_iff₀ hV]
  simp only [smul_eq_mul] at hle
  simp only [Measure.real]
  nlinarith

/-- Every Lagrangian has `K ≥ 0`, by (11.8) at `p = 0`. -/
private theorem zero_le_of_lagrangian (L : Lagrangian d Λ K) : 0 ≤ K := by
  obtain ⟨x, hx⟩ := (L.flux_le 0).exists
  have h0 : euclideanNorm (0 : Vec d) = 0 := by simp [euclideanNorm, euclideanSq, dot]
  have := euclideanNorm_nonneg (gradient (fun q => L.toFun q x) 0)
  rw [h0] at hx
  linarith

/-- The mean gradient `D_q μ*(U, q)` satisfies `|D_q μ*(U, q)|² ≤ 4 (K + |q|)²`. -/
private theorem euclideanSq_gradient_muStar_le_aux (L : Lagrangian d Λ K) {U : Set (Vec d)}
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U) (hUc : Convex ℝ U) (hne : U.Nonempty)
    (q : Vec d) :
    euclideanSq (gradient (L.muStar U) q) ≤ 4 * (K + euclideanNorm q) ^ 2 := by
  obtain ⟨u, g, hu⟩ := L.exists_isMaximizer hUo hUb hUc hne q
  have hU : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have hU0 : volume U ≠ 0 := (hUo.measure_pos volume hne).ne'
  have hfin : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hU
  have hg : MemLp g 2 (volume.restrict U) := hu.1.2.1
  have hV : 0 < volume.real U := ENNReal.toReal_pos hU0 hU
  rw [hu.gradient_muStar hUo hUb hUc hne]
  refine le_trans ?_ (hu.setAverage_euclideanSq_le (zero_le_of_lagrangian L) hU0 hU)
  have hμ : (volume.restrict U).real univ ≠ 0 := by
    rw [measureReal_restrict_apply_univ]
    exact hV.ne'
  have e : ⨍ x in U, ∑ i, g x i ^ 2 = ∑ i, ⨍ x in U, g x i ^ 2 := by
    simp only [setAverage_eq, smul_eq_mul]
    rw [integral_finsetSum _ fun i _ => (MemLp.eval hg i).integrable_sq, Finset.mul_sum]
  simp only [euclideanSq, dot, ← sq]
  rw [e]
  exact Finset.sum_le_sum fun i _ => sq_average_le_average_sq (volume.restrict U) hμ
    (MemLp.eval hg i)

/-- The components of the mean gradient `D_q μ*(U, q)` are measurable. -/
private theorem measurable_gradient_muStar_aux {U : Set (Vec d)} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (hUc : Convex ℝ U) (q : Vec d) (i : Fin d) :
    Measurable (fun L : Lagrangian d Λ K => gradient (L.muStar U) q i) :=
  (measurable_gradient_muStar_localSigma hUo hUb hUc q i).mono (lagrangianLocalSigma_le _) le_rfl

/-- The components of the mean gradient `D_q μ*(U, q)` are square integrable. -/
private theorem memLp_gradient_muStar_aux {P : Measure (Lagrangian d Λ K)}
    [IsProbabilityMeasure P] {U : Set (Vec d)} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    (hUc : Convex ℝ U) (hne : U.Nonempty) (q : Vec d) (i : Fin d) :
    MemLp (fun L : Lagrangian d Λ K => gradient (L.muStar U) q i) 2 P :=
  memLp_two_of_bound (measurable_gradient_muStar_aux hUo hUb hUc q i) fun L =>
    (sq_apply_le_euclideanSq _ i).trans (euclideanSq_gradient_muStar_le_aux L hUo hUb hUc hne q)

/-- `L ↦ μ*(z + □ₖ, q)` is integrable. -/
private theorem integrable_muStar_partitionCube_aux {P : Measure (Lagrangian d Λ K)}
    [IsProbabilityMeasure P] (k r : ℕ) (z : Fin d → Fin (3 ^ r)) (q : Vec d) :
    Integrable (fun L : Lagrangian d Λ K => L.muStar (partitionCube k r z) q) P :=
  Integrable.of_bound ((measurable_muStar (isOpen_partitionCube k r z)
    (isBounded_partitionCube k r z) (convex_partitionCube k r z) q).mono
    (lagrangianLocalSigma_le _) le_rfl).aestronglyMeasurable ((|K| + euclideanNorm q) ^ 2 / 2)
    (Eventually.of_forall fun L => by
      rw [Real.norm_eq_abs, abs_of_nonneg (L.muStar_nonneg (isBounded_partitionCube k r z) q)]
      exact L.muStar_le_sq_div_two (isBounded_partitionCube k r z).measure_lt_top.ne q)

/-- Telescoping of `Σ_{j=k}^{k+r-1} (aⱼ - aⱼ₊₁)`. -/
private theorem sum_Ico_sub_succ (a : ℕ → ℝ) (k r : ℕ) :
    ∑ j ∈ Finset.Ico k (k + r), (a j - a (j + 1)) = a k - a (k + r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [← add_assoc, Finset.sum_Ico_succ_top (by omega), ih]
    ring

/-- **Expected subadditivity defect** of `μ*` over the subcubes `z + □ₖ` of `□_{k+r}`. -/
theorem integral_sum_muStar_partitionCube_sub {P : Measure (Lagrangian d Λ K)}
    (hP : LagrangianLawHypotheses P) (k r : ℕ) (q : Vec d) :
    Integrable (fun L : Lagrangian d Λ K => (((3 : ℝ) ^ r) ^ d)⁻¹ *
      ∑ z : Fin d → Fin (3 ^ r), L.muStar (partitionCube k r z) q -
        L.muStar (triadicCube d (k + r)) q) P ∧
    ∫ L, ((((3 : ℝ) ^ r) ^ d)⁻¹ * ∑ z : Fin d → Fin (3 ^ r), L.muStar (partitionCube k r z) q -
        L.muStar (triadicCube d (k + r)) q) ∂P =
      ∑ j ∈ Finset.Ico k (k + r), tauStar P j q := by
  have := hP.1
  have hJ := fun z : Fin d → Fin (3 ^ r) => integrable_muStar_partitionCube_aux (P := P) k r z q
  have hsum : Integrable (fun L : Lagrangian d Λ K => (((3 : ℝ) ^ r) ^ d)⁻¹ *
      ∑ z : Fin d → Fin (3 ^ r), L.muStar (partitionCube k r z) q) P :=
    (integrable_finsetSum _ fun z _ => hJ z).const_mul _
  have hJn := integrable_muStar_triadicCube hP (k + r) q
  refine ⟨hsum.sub hJn, ?_⟩
  rw [integral_sub hsum hJn, integral_const_mul, integral_finsetSum _ fun z _ => hJ z]
  simp only [integral_muStar_partitionCube hP k _ q, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
  have h3 : (((3 : ℝ) ^ r) ^ d)⁻¹ * (((3 ^ r : ℕ) ^ d : ℕ) * ∫ L, L.muStar (triadicCube d k) q ∂P)
      = ∫ L, L.muStar (triadicCube d k) q ∂P := by
    rw [← mul_assoc]
    push_cast
    rw [inv_mul_cancel₀ (by positivity), one_mul]
  rw [h3]
  exact (sum_Ico_sub_succ (fun j => ∫ L, L.muStar (triadicCube d j) q ∂P) k r).symm

/-- The mean gradient on a subcube `z + □ₙ ⊆ □_{n+r}` is that of `□ₙ` at the translated
Lagrangian. -/
private theorem gradient_muStar_partitionCube_eq_aux (n : ℕ) {r : ℕ} (k : Fin d → Fin (3 ^ r))
    (q : Vec d) (L : Lagrangian d Λ K) :
    gradient (L.muStar (partitionCube n r k)) q =
      gradient ((L.translate (latticeShift (partitionCenter n r k))).muStar
        (triadicCube d n)) q := by
  congr 1
  funext q'
  exact (L.muStar_translate _ _ q').symm

/-- **Expected deviation of the subcube mean gradients** from `E M_k`: the variance of `M_k`. -/
theorem integral_sum_euclideanSq_gradient_muStar_partitionCube_sub [NeZero d]
    {P : Measure (Lagrangian d Λ K)} (hP : LagrangianLawHypotheses P) (k r : ℕ) (q : Vec d) :
    Integrable (fun L : Lagrangian d Λ K => (((3 : ℝ) ^ r) ^ d)⁻¹ *
      ∑ z : Fin d → Fin (3 ^ r), euclideanSq (gradient (L.muStar (partitionCube k r z)) q -
        fun i => ∫ L', gradient (L'.muStar (triadicCube d k)) q i ∂P)) P ∧
    ∫ L, (((3 : ℝ) ^ r) ^ d)⁻¹ * ∑ z : Fin d → Fin (3 ^ r),
        euclideanSq (gradient (L.muStar (partitionCube k r z)) q -
          fun i => ∫ L', gradient (L'.muStar (triadicCube d k)) q i ∂P) ∂P =
      vecVariance P (fun L : Lagrangian d Λ K => gradient (L.muStar (triadicCube d k)) q) := by
  have := hP.1
  set m : Vec d := fun i => ∫ L', gradient (L'.muStar (triadicCube d k)) q i ∂P with hm
  have hMi : ∀ i, Measurable fun L : Lagrangian d Λ K =>
      gradient (L.muStar (triadicCube d k)) q i := fun i =>
    measurable_gradient_muStar_aux (isOpen_triadicCube k) (isBounded_triadicCube k)
      (convex_triadicCube k) q i
  have hZl : ∀ (z : Fin d → Fin (3 ^ r)) (i : Fin d), MemLp (fun L : Lagrangian d Λ K =>
      gradient (L.muStar (partitionCube k r z)) q i) 2 P := fun z i =>
    memLp_gradient_muStar_aux (isOpen_partitionCube k r z) (isBounded_partitionCube k r z)
      (convex_partitionCube k r z) (partitionCube_nonempty k r z) q i
  have hZint : ∀ z : Fin d → Fin (3 ^ r), Integrable (fun L : Lagrangian d Λ K =>
      euclideanSq (gradient (L.muStar (partitionCube k r z)) q - m)) P := fun z => by
    simp only [euclideanSq, dot, ← sq, Pi.sub_apply]
    exact integrable_finsetSum _ fun i _ => ((hZl z i).sub (memLp_const _)).integrable_sq
  have hmeas : Measurable fun L : Lagrangian d Λ K =>
      euclideanSq (gradient (L.muStar (triadicCube d k)) q - m) := by
    simp only [euclideanSq, dot, Pi.sub_apply]
    exact Finset.measurable_sum _ fun i _ => ((hMi i).sub_const _).mul ((hMi i).sub_const _)
  have hZeq : ∀ z : Fin d → Fin (3 ^ r), ∫ L, euclideanSq
      (gradient (L.muStar (partitionCube k r z)) q - m) ∂P =
      vecVariance P (fun L : Lagrangian d Λ K => gradient (L.muStar (triadicCube d k)) q) :=
    fun z => by
    simp_rw [gradient_muStar_partitionCube_eq_aux k z q]
    have hT : AEMeasurable (Lagrangian.translate (latticeShift (partitionCenter k r z))) P :=
      (Lagrangian.measurable_translate (Λ := Λ) (K := K) _).aemeasurable
    have h := integral_map hT hmeas.aestronglyMeasurable
    rw [hP.2.1 (partitionCenter k r z)] at h
    refine h.symm.trans ?_
    unfold vecVariance
    simp only [euclideanSq, dot, ← sq, Pi.sub_apply, hm]
    exact integral_finsetSum _ fun i _ =>
      (((memLp_gradient_muStar_aux (P := P) (isOpen_triadicCube k) (isBounded_triadicCube k)
        (convex_triadicCube k) (triadicCube_nonempty k) q i).sub (memLp_const _)).integrable_sq)
  refine ⟨(integrable_finsetSum _ fun z _ => hZint z).const_mul _, ?_⟩
  rw [integral_const_mul, integral_finsetSum _ fun z _ => hZint z]
  simp only [hZeq, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

/-- **One step up in scale**: `σ²ₙ₊₁ ≤ 2 σ²ₙ + 4 τₙ*`. -/
theorem vecVariance_gradient_muStar_succ_le_two_mul [NeZero d] {P : Measure (Lagrangian d Λ K)}
    (hP : LagrangianLawHypotheses P) (n : ℕ) (q : Vec d) :
    vecVariance P (fun L : Lagrangian d Λ K => gradient (L.muStar (triadicCube d (n + 1))) q) ≤
      2 * vecVariance P (fun L : Lagrangian d Λ K => gradient (L.muStar (triadicCube d n)) q) +
        4 * tauStar P n q := by
  have : IsProbabilityMeasure P := hP.1
  set w : ℝ := ((3 : ℝ) ^ d)⁻¹ with hw
  set Z : (Fin d → Fin (3 ^ 1)) → Lagrangian d Λ K → Vec d := fun k L =>
    gradient (L.muStar (partitionCube n 1 k)) q with hZdef
  set Y : Lagrangian d Λ K → Vec d := fun L => w • ∑ k, Z k L with hYdef
  set X : Lagrangian d Λ K → Vec d := fun L =>
    gradient (L.muStar (triadicCube d (n + 1))) q - Y L with hXdef
  set σ2 := vecVariance P (fun L : Lagrangian d Λ K =>
    gradient (L.muStar (triadicCube d n)) q) with hσ2
  have hZ : ∀ k i, MemLp (fun L => Z k L i) 2 P := fun k i =>
    memLp_gradient_muStar_aux (isOpen_partitionCube n 1 k) (isBounded_partitionCube n 1 k)
      (convex_partitionCube n 1 k) (partitionCube_nonempty n 1 k) q i
  have hM : ∀ i, MemLp (fun L : Lagrangian d Λ K =>
      gradient (L.muStar (triadicCube d (n + 1))) q i) 2 P := fun i =>
    memLp_gradient_muStar_aux (isOpen_triadicCube (n + 1)) (isBounded_triadicCube (n + 1))
      (convex_triadicCube (n + 1)) (triadicCube_nonempty (n + 1)) q i
  have hY : ∀ i, MemLp (fun L => Y L i) 2 P := memLp_smul_sum_apply w hZ
  have hX : ∀ i, MemLp (fun L => X L i) 2 P := fun i => (hM i).sub (hY i)
  have hvar : ∀ k, vecVariance P (Z k) = σ2 := fun k =>
    vecVariance_gradient_muStar_partitionCube hP n k q
  have hYvar := vecVariance_smul_sum_le w hZ hvar
  have hcard : (Fintype.card (Fin d → Fin (3 ^ 1)) : ℝ) = 3 ^ d := by
    simp
  rw [hcard] at hYvar
  have hY' : vecVariance P Y ≤ σ2 := by
    refine hYvar.trans (le_of_eq ?_)
    rw [hw]
    have h3 : (0 : ℝ) < 3 ^ d := by positivity
    field_simp
  have hXvar : vecVariance P X ≤ 2 * tauStar P n q :=
    (vecVariance_le_integral_euclideanSq hX).trans
      (integral_euclideanSq_gradient_muStar_succ_sub_le hP n q)
  have hsplit : (fun L : Lagrangian d Λ K => gradient (L.muStar (triadicCube d (n + 1))) q) =
      fun L => X L + Y L := funext fun L => (sub_add_cancel _ _).symm
  rw [hsplit]
  have h := vecVariance_add_le hX hY one_pos
  norm_num at h
  linarith

end QSH
