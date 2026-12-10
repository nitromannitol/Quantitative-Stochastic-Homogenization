import QuantitativeStochasticHomogenization.Ch02.Sec01.CubeCorrectorDefect
import QuantitativeStochasticHomogenization.Ch02.Sec01.Lemma27
import QuantitativeStochasticHomogenization.Ch02.Sec02.Definition214
import QuantitativeStochasticHomogenization.Ch01.Sec04.Proposition111
import QuantitativeStochasticHomogenization.Ch04.Sec04.CompactTestRandomFamily

/-!
# Lemmas for Theorem 2.4 and Proposition 2.11

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Sections 2.1-2.2. The elementary lemmas used by Proposition 2.11 and by the printed proof of
Theorem 2.4 (`Ch02/Sec02/Theorem24Printed.lean`, `Theorem24Printed2.lean`), in a module below both,
so that `theorem_2_4` (`Ch02/Sec01/Theorem24.lean`) can be proved from the printed proof:

* the measurability of `a*(U)` and of `|a*(U) - A|` (`measurable_coarseDualMatrix_apply`,
  `measurable_frobeniusNorm_coarseDualMatrix_sub`);
* elementary facts on matrices, powers of `3` and the triadic cubes;
* the structural bound `|a(U) - ā| + |a*(U) - ā| ≤ C(d, Λ)`
  (`frobeniusNorm_sub_homogenizedMatrix_add_le`);
* for a family of correctors with matrix `D` above a random scale, the bound
  `|a(□_n) - D| + |a*(□_n) - D| ≤ C 3^{-μn/3}` (`frobeniusNorm_sub_add_le_of_family`) and the
  identification `D = ā` (`eq_homogenizedMatrix_of_ae_family`).
-/

open MeasureTheory Filter Set
open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

open BaseExponent

/-! ## Measurability of `a*(U)` -/

theorem measurable_det_of_apply {Ω : Type*} [MeasurableSpace Ω] {M : Ω → Mat d}
    (hM : ∀ i j, Measurable fun ω => M ω i j) : Measurable fun ω => (M ω).det := by
  simp only [Matrix.det_apply']
  exact Finset.measurable_sum _ fun σ _ =>
    measurable_const.mul (Finset.measurable_prod _ fun i _ => hM _ _)

theorem measurable_inv_apply_of_apply {Ω : Type*} [MeasurableSpace Ω] {M : Ω → Mat d}
    (hM : ∀ i j, Measurable fun ω => M ω i j) (i j : Fin d) :
    Measurable fun ω => (M ω)⁻¹ i j := by
  have hdet := measurable_det_of_apply hM
  have hadj : Measurable fun ω => (M ω).adjugate i j := by
    simp only [Matrix.adjugate_apply]
    refine measurable_det_of_apply fun k l => ?_
    simp only [Matrix.updateRow_apply]
    by_cases h : k = j
    · simp only [h, ↓reduceIte]
      exact measurable_const
    · simp only [h, ↓reduceIte]
      exact hM k l
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  exact hdet.inv.mul hadj

/-- **The entries of `a*(U)` are measurable** in the coefficient field. -/
theorem measurable_coarseDualMatrix_apply {U : Set (Vec d)} (hU0 : volume U ≠ 0)
    (hU : volume U ≠ ⊤) (hΛ : 0 ≤ Λ) (i j : Fin d) :
    Measurable fun a : CoefficientField d Λ => coarseDualMatrix a U i j :=
  measurable_inv_apply_of_apply (fun k l => measurable_coarseDualInvMatrix_apply hU0 hU hΛ k l) i j

theorem measurable_frobeniusNorm_coarseDualMatrix_sub (hΛ : 0 ≤ Λ) {U : Set (Vec d)}
    (hU0 : volume U ≠ 0) (hU : volume U ≠ ⊤) (A : Mat d) :
    Measurable fun a : CoefficientField d Λ => frobeniusNorm (coarseDualMatrix a U - A) := by
  unfold frobeniusNorm frobeniusSq
  refine Measurable.sqrt (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_)
  simp only [Matrix.sub_apply]
  exact ((measurable_coarseDualMatrix_apply hU0 hU hΛ i j).sub_const _).mul
    ((measurable_coarseDualMatrix_apply hU0 hU hΛ i j).sub_const _)

/-! ## Elementary facts -/

theorem abs_apply_le_frobeniusNorm (A : Mat d) (i j : Fin d) : |A i j| ≤ frobeniusNorm A := by
  rw [← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  unfold frobeniusSq
  have h1 : A i j ^ 2 ≤ ∑ l, A i l * A i l := by
    rw [sq]
    exact Finset.single_le_sum (f := fun l => A i l * A i l) (fun l _ => mul_self_nonneg _)
      (Finset.mem_univ j)
  exact h1.trans (Finset.single_le_sum (f := fun k => ∑ l, A k l * A k l)
    (fun k _ => Finset.sum_nonneg fun l _ => mul_self_nonneg _) (Finset.mem_univ i))

theorem three_pow_rpow_eq (n : ℕ) (x : ℝ) : ((3 : ℝ) ^ n) ^ x = ((3 : ℝ) ^ x) ^ n := by
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
    ← Real.rpow_mul (by norm_num), mul_comm]

theorem tendsto_three_pow_rpow_neg {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => ((3 : ℝ) ^ n) ^ (-x)) atTop (𝓝 0) := by
  simp only [three_pow_rpow_eq]
  refine tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg (by norm_num) _) ?_
  exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)

theorem isOpen_triadicCube' (n : ℕ) : IsOpen (triadicCube d n) :=
  (isOpenBoundedConvexDomain_triadicCube (d := d) n).1

theorem convex_triadicCube (n : ℕ) : Convex ℝ (triadicCube d n) :=
  (isOpenBoundedConvexDomain_triadicCube (d := d) n).2.2

theorem triadicCube_nonempty (n : ℕ) : (triadicCube d n).Nonempty :=
  ⟨0, mem_triadicCube_iff.mpr fun i => by simp⟩

theorem three_pow_le_cubeBallRadius (hd : 1 ≤ d) (n : ℕ) : (3 : ℝ) ^ n ≤ cubeBallRadius d n := by
  rw [cubeBallRadius]
  exact le_mul_of_one_le_left (by positivity) (Real.one_le_sqrt.mpr (by exact_mod_cast hd))

/-! ## The matrices on a cube from a family of correctors -/

/-- **The matrices `a(□_n)` and `a*(□_n)` from a family of correctors**: under the hypotheses of
`dualityDefect_triadicCube_le_of_family`, `|a(□_n) - D| + |a*(□_n) - D| ≤ C √K (3ⁿ)^{-μ/3}` with
`C = 3 d² √(32 Λ)`. -/
theorem frobeniusNorm_sub_add_le_of_family (hd : 1 ≤ d) (a : CoefficientField d Λ)
    {D : Mat d} {μ C₁ R₀ : ℝ} (F : SublinearCorrectorFamily a D μ C₁ R₀) (hμ : 0 < μ)
    (hC₁ : 0 ≤ C₁) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ v : Vec d, euclideanSq (D.mulVec v) ≤ B * euclideanSq v) {n : ℕ}
    (hn : R₀ ≤ cubeBallRadius d n) :
    frobeniusNorm (coarseMatrix a (triadicCube d n) - D) +
        frobeniusNorm (coarseDualMatrix a (triadicCube d n) - D) ≤
      3 * (d : ℝ) ^ 2 * Real.sqrt (32 * Λ) *
        (Real.sqrt (cubeCorrectorConst d Λ C₁ B) * ((3 : ℝ) ^ n) ^ (-(μ / 3))) := by
  have : NeZero d := ⟨by omega⟩
  have hK0 : 0 ≤ cubeCorrectorConst d Λ C₁ B := by
    have := cubeBallRatio_nonneg d
    have : 0 ≤ cutoffGradConst d := by unfold cutoffGradConst; positivity
    unfold cubeCorrectorConst
    positivity
  have hρ0 : 0 ≤ ((3 : ℝ) ^ n) ^ (-(μ / 3)) := Real.rpow_nonneg (by positivity) _
  refine frobeniusNorm_sub_add_le_of_dualityDefect_le a (isOpen_triadicCube' n)
    (isBounded_triadicCube n) (convex_triadicCube n) (triadicCube_nonempty n) D
    (mul_nonneg (Real.sqrt_nonneg _) hρ0) fun p hp => ?_
  have h := dualityDefect_triadicCube_le_of_family hd a F hμ hC₁ hB hn p
  have hp1 := euclideanSq_le_one_of_mem_originBall hp
  rw [mul_pow, Real.sq_sqrt hK0]
  refine h.trans ?_
  have hρ2 : 0 ≤ (((3 : ℝ) ^ n) ^ (-(μ / 3))) ^ 2 := sq_nonneg _
  calc cubeCorrectorConst d Λ C₁ B * euclideanSq p * (((3 : ℝ) ^ n) ^ (-(μ / 3))) ^ 2
      ≤ cubeCorrectorConst d Λ C₁ B * 1 * (((3 : ℝ) ^ n) ^ (-(μ / 3))) ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp1 hK0) hρ2
    _ = _ := by ring

/-! ## The structural bound -/

theorem homogenizedMatrix_dot_bounds {P : Measure (CoefficientField d Λ)} (hP : LawHypotheses P)
    (hΛ : 0 ≤ Λ) (v : Vec d) :
    0 ≤ dot v ((homogenizedMatrix P).mulVec v) ∧
      dot v ((homogenizedMatrix P).mulVec v) ≤ Λ * euclideanSq v := by
  have h := limitDirichletEnergy_eq_homogenizedMatrix hP hΛ v
  have h0 := limitDirichletEnergy_nonneg P v
  have h1 := limitDirichletEnergy_le hP hΛ v
  constructor <;> linarith

/-- The constant `3 d² √(32 Λ) √(½ Λ + ½ Λ²)` of `frobeniusNorm_sub_homogenizedMatrix_add_le`. -/
def structuralMatrixConst (d : ℕ) (Λ : ℝ) : ℝ :=
  3 * (d : ℝ) ^ 2 * Real.sqrt (32 * Λ) * Real.sqrt ((1 / 2 : ℝ) * Λ + (1 / 2 : ℝ) * Λ ^ 2)

theorem structuralMatrixConst_nonneg (d : ℕ) (Λ : ℝ) : 0 ≤ structuralMatrixConst d Λ := by
  unfold structuralMatrixConst
  positivity

/-- **The structural bound** `|a(U) - ā| + |a*(U) - ā| ≤ C(d, Λ)`. -/
theorem frobeniusNorm_sub_homogenizedMatrix_add_le [NeZero d] {P : Measure (CoefficientField d Λ)}
    (hP : LawHypotheses P) (a : CoefficientField d Λ) {U : Set (Vec d)} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (hUc : Convex ℝ U) (hne : U.Nonempty) :
    frobeniusNorm (coarseMatrix a U - homogenizedMatrix P) +
        frobeniusNorm (coarseDualMatrix a U - homogenizedMatrix P) ≤ structuralMatrixConst d Λ := by
  have hΛ1 : 1 ≤ Λ := one_le_of_coefficientField a
  have hΛ : 0 ≤ Λ := zero_le_one.trans hΛ1
  have hb := homogenizedMatrix_dot_bounds hP hΛ
  have hδ0 : 0 ≤ Real.sqrt ((1 / 2 : ℝ) * Λ + (1 / 2 : ℝ) * Λ ^ 2) := Real.sqrt_nonneg _
  have h := frobeniusNorm_sub_add_le_of_dualityDefect_le a hUo hUb hUc hne
    (homogenizedMatrix P) hδ0 fun p hp => by
      rw [Real.sq_sqrt (by positivity)]
      exact dualityDefect_le_of_bounds a hUo hUb hUc hne (homogenizedMatrix_transpose hP hΛ)
        (fun v => (hb v).1) (fun v => (hb v).2) hp
  refine h.trans (le_of_eq ?_)
  unfold structuralMatrixConst
  ring

/-! ## The identification of the homogenized matrix -/

/-- **The matrix of the correctors is `ā`**: if almost surely there is a family of correctors with
matrix `D` above a random scale `R ≤ O_s(θ)`, then `D = ā`. -/
theorem eq_homogenizedMatrix_of_ae_family (hd : 1 ≤ d) {P : Measure (CoefficientField d Λ)}
    (hP : LawHypotheses P) {D : Mat d} {μ C₁ : ℝ} (hμ : 0 < μ) (hC₁ : 0 ≤ C₁)
    {R : CoefficientField d Λ → ℝ} {s θ : ℝ} (hR : OsBound P R s θ) (hR0 : ∀ a, 0 ≤ R a)
    (hF : ∀ᵐ a ∂P, Nonempty (SublinearCorrectorFamily a D μ C₁ (R a))) :
    D = homogenizedMatrix P := by
  have : NeZero d := ⟨by omega⟩
  have : IsProbabilityMeasure P := hP.1
  have hΛ1 : 1 ≤ Λ := by
    obtain ⟨a, -⟩ := hF.exists
    exact one_le_of_coefficientField a
  have hΛ : 0 ≤ Λ := zero_le_one.trans hΛ1
  set A := homogenizedMatrix P with hA
  set B := frobeniusSq D with hBdef
  have hB0 : 0 ≤ B := frobeniusSq_nonneg D
  have hB : ∀ v : Vec d, euclideanSq (D.mulVec v) ≤ B * euclideanSq v :=
    euclideanSq_mulVec_le_frobeniusSq D
  set Kf := 3 * (d : ℝ) ^ 2 * Real.sqrt (32 * Λ) * Real.sqrt (cubeCorrectorConst d Λ C₁ B)
    with hKf
  obtain ⟨C7, hC7, h17⟩ := proposition_1_7 (d := d) (Λ := Λ)
  have hs := hR.exponent_pos
  have hθ := hR.scale_pos
  have hs1 : s / s = 1 := div_self hs.ne'
  -- the probability of `{R ≥ 3ⁿ}`
  set ind : ℕ → CoefficientField d Λ → ℝ := fun n =>
    Set.indicator {a | (3 : ℝ) ^ n ≤ R a} (fun _ => (1 : ℝ)) with hind
  have hindOs : ∀ n : ℕ, OsBound P (ind n) 1 ((θ / (3 : ℝ) ^ n) ^ s) := fun n => by
    have h := hR.indicator_le_of hR0 (by positivity : (0 : ℝ) < (3 : ℝ) ^ n) hs
    rw [hs1] at h
    exact h
  have hind0 : ∀ n a, 0 ≤ ind n a := fun n a =>
    Set.indicator_nonneg (fun _ _ => zero_le_one) a
  have hindE : ∀ n, Integrable (ind n) P ∧ ∫ a, ind n a ∂P ≤ 2 * (θ / (3 : ℝ) ^ n) ^ s :=
    fun n => (hindOs n).integrable_and_integral_le le_rfl (hind0 n)
  have htθ : Tendsto (fun n : ℕ => 2 * (θ / (3 : ℝ) ^ n) ^ s) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => θ / (3 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    have h2 := h1.rpow_const (Or.inr hs.le)
    rw [Real.zero_rpow hs.ne'] at h2
    have h3 := h2.const_mul 2
    rw [mul_zero] at h3
    exact h3
  -- the expectation of `|a(□_n) - ā|`
  set Z : ℕ → CoefficientField d Λ → ℝ := fun n a =>
    frobeniusNorm (coarseMatrix a (triadicCube d n) - A) with hZ
  have hZE : ∀ n, Integrable (Z n) P ∧ ∫ a, Z n a ∂P ≤
      C7 * (3 : ℝ) ^ (-((d : ℝ) * n) / 4) + C7 * omegaModulus P ((n + 1) / 2) := fun n =>
    h17 P hP n
  have htZ : Tendsto (fun n : ℕ => C7 * (3 : ℝ) ^ (-((d : ℝ) * n) / 4) +
      C7 * omegaModulus P ((n + 1) / 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (3 : ℝ) ^ (-((d : ℝ) * n) / 4)) atTop (𝓝 0) := by
      have hd0 : (0 : ℝ) < d / 4 := by
        have : (1 : ℝ) ≤ d := by exact_mod_cast hd
        linarith
      have h := tendsto_three_pow_rpow_neg hd0
      refine h.congr fun n => ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1
      ring
    have h2 : Tendsto (fun n : ℕ => omegaModulus P ((n + 1) / 2)) atTop (𝓝 0) :=
      (tendsto_omegaModulus hP hΛ).comp
        (tendsto_atTop_atTop.mpr fun b => ⟨2 * b, fun n hn => by omega⟩)
    have h3 := (h1.const_mul C7).add (h2.const_mul C7)
    rw [mul_zero, add_zero] at h3
    exact h3
  have hρ : Tendsto (fun n : ℕ => Kf * ((3 : ℝ) ^ n) ^ (-(μ / 3))) atTop (𝓝 0) := by
    have h := (tendsto_three_pow_rpow_neg (by positivity : (0 : ℝ) < μ / 3)).const_mul Kf
    rw [mul_zero] at h
    exact h
  -- every entry
  ext i j
  set c := |D i j - A i j| with hc
  have hc0 : 0 ≤ c := abs_nonneg _
  have hle : ∀ n : ℕ, c ≤ Kf * ((3 : ℝ) ^ n) ^ (-(μ / 3)) +
      (C7 * (3 : ℝ) ^ (-((d : ℝ) * n) / 4) + C7 * omegaModulus P ((n + 1) / 2)) +
      c * (2 * (θ / (3 : ℝ) ^ n) ^ s) := fun n => by
    have hae : ∀ᵐ a ∂P, c ≤ Kf * ((3 : ℝ) ^ n) ^ (-(μ / 3)) + Z n a + c * ind n a := by
      filter_upwards [hF] with a ⟨F⟩
      have hZ0 : 0 ≤ Z n a := Real.sqrt_nonneg _
      by_cases h : (3 : ℝ) ^ n ≤ R a
      · have h1 : ind n a = 1 := Set.indicator_of_mem (show a ∈ {a | (3 : ℝ) ^ n ≤ R a} from h) _
        rw [h1, mul_one]
        have : 0 ≤ Kf * ((3 : ℝ) ^ n) ^ (-(μ / 3)) := by
          have := Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ n) (-(μ / 3))
          rw [hKf]
          positivity
        linarith
      · have hRn : R a ≤ cubeBallRadius d n :=
          (le_of_lt (not_le.mp h)).trans (three_pow_le_cubeBallRadius hd n)
        have hfam := frobeniusNorm_sub_add_le_of_family hd a F hμ hC₁ hB0 hB hRn
        have hD := abs_apply_le_frobeniusNorm (coarseMatrix a (triadicCube d n) - D) i j
        have hA' := abs_apply_le_frobeniusNorm (coarseMatrix a (triadicCube d n) - A) i j
        have hdual := Real.sqrt_nonneg (frobeniusSq (coarseDualMatrix a (triadicCube d n) - D))
        have hind := hind0 n a
        have htri : c ≤ |(coarseMatrix a (triadicCube d n) - D) i j| +
            |(coarseMatrix a (triadicCube d n) - A) i j| := by
          rw [hc]
          simp only [Matrix.sub_apply]
          calc |D i j - A i j| = |(coarseMatrix a (triadicCube d n) i j - A i j) -
                (coarseMatrix a (triadicCube d n) i j - D i j)| := by congr 1; ring
            _ ≤ |coarseMatrix a (triadicCube d n) i j - A i j| +
                |coarseMatrix a (triadicCube d n) i j - D i j| := abs_sub _ _
            _ = _ := add_comm _ _
        have e : 3 * (d : ℝ) ^ 2 * Real.sqrt (32 * Λ) *
            (Real.sqrt (cubeCorrectorConst d Λ C₁ B) * ((3 : ℝ) ^ n) ^ (-(μ / 3))) =
            Kf * ((3 : ℝ) ^ n) ^ (-(μ / 3)) := by
          rw [hKf]
          ring
        rw [e] at hfam
        have hdual' : 0 ≤ frobeniusNorm (coarseDualMatrix a (triadicCube d n) - D) := hdual
        have hci := mul_nonneg hc0 hind
        have hZa : Z n a = frobeniusNorm (coarseMatrix a (triadicCube d n) - A) := rfl
        rw [hZa]
        linarith
    have hi1 : Integrable (fun a => Kf * ((3 : ℝ) ^ n) ^ (-(μ / 3)) + Z n a) P :=
      (integrable_const _).add (hZE n).1
    have hi2 : Integrable (fun a => c * ind n a) P := (hindE n).1.const_mul c
    have hint : Integrable (fun a => Kf * ((3 : ℝ) ^ n) ^ (-(μ / 3)) + Z n a + c * ind n a) P :=
      hi1.add hi2
    have h := integral_mono_ae (integrable_const c) hint hae
    rw [integral_const, integral_add hi1 hi2, integral_add (integrable_const _) (hZE n).1,
      integral_const, integral_const_mul] at h
    simp only [probReal_univ, one_smul] at h
    have h2 := mul_le_mul_of_nonneg_left (hindE n).2 hc0
    linarith [(hZE n).2]
  have hlim : Tendsto (fun n : ℕ => Kf * ((3 : ℝ) ^ n) ^ (-(μ / 3)) +
      (C7 * (3 : ℝ) ^ (-((d : ℝ) * n) / 4) + C7 * omegaModulus P ((n + 1) / 2)) +
      c * (2 * (θ / (3 : ℝ) ^ n) ^ s)) atTop (𝓝 0) := by
    have h := (hρ.add htZ).add (htθ.const_mul c)
    rw [mul_zero, add_zero, add_zero] at h
    exact h
  have hc' : c ≤ 0 := ge_of_tendsto' hlim hle
  have : c = 0 := le_antisymm hc' hc0
  rw [hc, abs_eq_zero, sub_eq_zero] at this
  exact this

end QSH
