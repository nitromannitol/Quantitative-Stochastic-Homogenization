import QuantitativeStochasticHomogenization.Ch05.Sec04.FrozenFromSlope
import QuantitativeStochasticHomogenization.Ch04.Sec01.MinimalScaleInclusions
import QuantitativeStochasticHomogenization.Ch04.Sec04.CorrectedSpanEnergy
import QuantitativeStochasticHomogenization.Ch04.Opening.Theorem41Energy
import QuantitativeStochasticHomogenization.Ch05.Sec03.CoarseFluxDefectMeasurability
import QuantitativeStochasticHomogenization.AppA.AlmostSureOsBound
import QuantitativeStochasticHomogenization.Ch01.Sec03.Proposition17
import QuantitativeStochasticHomogenization.Ch01.Sec03.Proposition17Ext
import QuantitativeStochasticHomogenization.Ch03.Sec04.Lemma316Liouville

/-!
# Lemma 4.13 in the printed form (4.34): the supremum over `A₁(z, r)`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 4.3, Lemma 4.13, (4.34):
`sup_{u ∈ A₁(z,r)} |∫ Φ_{z,r} (a - ā) ∇u| = O_s(C r^{-α})` for every `z` and `r ≥ 1`, under
`Fluc(s, α)` with `s ∈ (0, 2)` and `α ∈ (0, d/2]` ((4.32), (4.33)). Here
`A₁(z, r) = {u ∈ A₁ : ‖∇u‖_{L²(Φ_{z,r})} ≤ 1}` and the supremum is
`commutatorSup a ā z r`.

The commutator estimate for the corrected coordinates `eⱼ + ∇φ_{eⱼ}`
(`CommutatorEstimateAt`, with constants chosen before the law in
`exists_uniform_commutator_linear`) is Steps 1, 2 and 4 of the book's proof. This file adds
Step 3, the passage to the supremum over `A₁(z, r)`:

* `commutatorSup_le`: the deterministic bound `commutatorSup ≤ 2Λ` (used for `r < r₀` in the proof of Lemma 4.13), for every
  coefficient field;
* `commutatorSup_le_of_gaussianAverageBounds`: on the event of the Gaussian average bounds of
  Proposition 3.21 at `(z, r)` (the event `r ≥ 𝒴_{sα}(z)`), every `u ∈ A₁(z, r)` has
  `∇u = Σ ξⱼ (eⱼ + ∇φ_{eⱼ})` with `|ξ| ≤ √(2Λ)` by (4.25) (`gradA1Ball_inclusions`), so that the
  supremum is at most `√(2Λ) Σⱼ |∫ Φ_{z,r} (a - ā)(eⱼ + ∇φ_{eⱼ})|`;
* below the scale, the deterministic bound and `1{r < 𝒴} ≤ (𝒴/r)^α = O_s(C r^{-α})` ((4.24),
  `OsBound.indicator_le_of`);
* `aemeasurable_commutatorSup`: the supremum is almost surely measurable (it is the supremum over
  a dense sequence of slopes of the commutators of the corrected fields);
* `lemma_4_13`: (4.34), with the constant chosen before the law.
-/

open MeasureTheory Filter

noncomputable section

namespace QSH

open BaseExponent

variable {d : ℕ} {Λ : ℝ}

/-- `H_r(z) = sup_{u ∈ A₁(Φ_{z,r})} |∫ Φ_{z,r} (a − A)∇u|`, `A₁(Φ) = {u ∈ A₁ : ‖∇u‖_{L²(Φ)} ≤ 1}`.
The set is nonempty (u = 0) and bounded by `Λ + ‖A‖`, so `sSup` is the supremum. -/
def commutatorSup (a : CoefficientField d Λ) (A : Mat d) (z : Vec d) (r : ℝ) : ℝ :=
  sSup {e : ℝ | ∃ w : HarmonicA1 a,
    Integrable (fun x => heatKernel z r x * euclideanNorm (w.grad x) ^ 2) ∧
    Real.sqrt (∫ x, heatKernel z r x * euclideanNorm (w.grad x) ^ 2) ≤ 1 ∧
    e = euclideanNorm (∫ x, heatKernel z r x • ((a x - A).mulVec (w.grad x)))}

/-- **The homogenized matrix of homogenization data is `ā`** of Definition 1.2: both quadratic
forms are the limit (1.22) and both matrices are symmetric. -/
theorem HomogenizationData.homogenized_eq_homogenizedMatrix {P : Measure (CoefficientField d Λ)}
    (S : HomogenizationData P) (hP : LawHypotheses P) (hΛ : 0 ≤ Λ) :
    S.homogenized = homogenizedMatrix P :=
  S.homogenized_eq
    { corrector := S.corrector
      homogenized := homogenizedMatrix P
      symmetric := homogenizedMatrix_transpose hP hΛ
      variational_limit := fun e => by
        rw [← limitDirichletEnergy_eq_homogenizedMatrix hP hΛ e]
        exact tendsto_expectedDirichletEnergy hP hΛ e }

/-! ## The deterministic bound -/

section Deterministic

/-- `H_r(z) ≥ 0`. -/
theorem commutatorSup_nonneg (a : CoefficientField d Λ) (A : Mat d) (z : Vec d) (r : ℝ) :
    0 ≤ commutatorSup a A z r := by
  refine Real.sSup_nonneg fun e he => ?_
  obtain ⟨w, -, -, rfl⟩ := he
  exact euclideanNorm_nonneg _

/-- `|∫ Φ_{z,r} (a - A) g| ≤ 2Λ` for a field `g` with `‖g‖_{L²(Φ_{z,r})} ≤ 1`, when
`|Aξ| ≤ Λ|ξ|`. -/
private theorem euclideanNorm_integral_sub_mulVec_le (a : CoefficientField d Λ) {A : Mat d}
    (hAs : A.transpose = A) (hAb : HomogenizedMatrixBounds A Λ) (hΛ : 0 ≤ Λ) (z : Vec d) {r : ℝ}
    (hr : 0 < r) {g : Vec d → Vec d} (hg : AEMeasurable g volume)
    (hint : Integrable (fun x => heatKernel z r x * euclideanNorm (g x) ^ 2))
    (hE : Real.sqrt (∫ x, heatKernel z r x * euclideanNorm (g x) ^ 2) ≤ 1) :
    euclideanNorm (∫ x, heatKernel z r x • ((a x - A).mulVec (g x))) ≤ 2 * Λ := by
  have hΦ0 := heatKernel_nonneg z r
  have hΦ := integrable_heatKernel z hr
  have hFeq : ∀ x, (a x - A).mulVec (g x) = (a x).mulVec (g x) - A.mulVec (g x) :=
    fun x => Matrix.sub_mulVec _ _ _
  have hFm : AEMeasurable (fun x => (a x - A).mulVec (g x)) volume := by
    simp only [hFeq]
    exact (aemeasurable_mulVec a hg).sub
      ((Continuous.matrix_mulVec continuous_const continuous_id).measurable.comp_aemeasurable hg)
  have hpt : ∀ x, euclideanSq ((a x - A).mulVec (g x)) ≤
      (2 * Λ) ^ 2 * euclideanNorm (g x) ^ 2 := by
    intro x
    have h1 : euclideanNorm ((a x).mulVec (g x)) ≤ Λ * euclideanNorm (g x) := by
      have h := euclideanSq_mulVec_le a x (g x)
      rw [← euclideanNorm_sq, ← euclideanNorm_sq, ← mul_pow] at h
      exact (pow_le_pow_iff_left₀ (euclideanNorm_nonneg _)
        (mul_nonneg hΛ (euclideanNorm_nonneg _)) two_ne_zero).mp h
    have h2 := euclideanNorm_homogenized_mulVec_le hAs hAb hΛ (g x)
    have h3 := euclideanNorm_sub_le ((a x).mulVec (g x)) (A.mulVec (g x))
    rw [← euclideanNorm_sq, hFeq]
    have h0 := euclideanNorm_nonneg ((a x).mulVec (g x) - A.mulVec (g x))
    have h4 : euclideanNorm ((a x).mulVec (g x) - A.mulVec (g x)) ≤ 2 * Λ * euclideanNorm (g x) :=
      by linarith
    calc euclideanNorm ((a x).mulVec (g x) - A.mulVec (g x)) ^ 2
        ≤ (2 * Λ * euclideanNorm (g x)) ^ 2 := pow_le_pow_left₀ h0 h4 2
      _ = (2 * Λ) ^ 2 * euclideanNorm (g x) ^ 2 := by ring
  have hF2 : Integrable (fun x => heatKernel z r x * euclideanSq ((a x - A).mulVec (g x))) := by
    refine Integrable.mono' (hint.const_mul ((2 * Λ) ^ 2))
      ((hΦ.aestronglyMeasurable.aemeasurable.mul
        (aemeasurable_dot hFm hFm)).aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hΦ0 x) (euclideanSq_nonneg _))]
    calc heatKernel z r x * euclideanSq ((a x - A).mulVec (g x))
        ≤ heatKernel z r x * ((2 * Λ) ^ 2 * euclideanNorm (g x) ^ 2) :=
          mul_le_mul_of_nonneg_left (hpt x) (hΦ0 x)
      _ = (2 * Λ) ^ 2 * (heatKernel z r x * euclideanNorm (g x) ^ 2) := by ring
  have hJ := euclideanSq_maskIntegral_le hΦ0 hΦ (integral_heatKernel z hr).le hFm hF2
  have hE1 : ∫ x, heatKernel z r x * euclideanNorm (g x) ^ 2 ≤ 1 := Real.sqrt_le_one.mp hE
  have hv : euclideanSq (∫ x, heatKernel z r x • ((a x - A).mulVec (g x))) ≤ (2 * Λ) ^ 2 := by
    refine hJ.trans ?_
    calc ∫ x, heatKernel z r x * euclideanSq ((a x - A).mulVec (g x))
        ≤ ∫ x, (2 * Λ) ^ 2 * (heatKernel z r x * euclideanNorm (g x) ^ 2) :=
          integral_mono hF2 (hint.const_mul _) fun x => by
            have := mul_le_mul_of_nonneg_left (hpt x) (hΦ0 x)
            linarith
      _ = (2 * Λ) ^ 2 * ∫ x, heatKernel z r x * euclideanNorm (g x) ^ 2 := integral_const_mul _ _
      _ ≤ (2 * Λ) ^ 2 * 1 := mul_le_mul_of_nonneg_left hE1 (sq_nonneg _)
      _ = (2 * Λ) ^ 2 := mul_one _
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hv⟩

/-- **The deterministic bound of the trivial range**: `H_r(z) ≤ 2Λ` for every coefficient field, when `A` is
symmetric with `|ξ|² ≤ ξ·Aξ ≤ Λ|ξ|²`. -/
theorem commutatorSup_le (a : CoefficientField d Λ) {A : Mat d} (hAs : A.transpose = A)
    (hAb : HomogenizedMatrixBounds A Λ) (hΛ : 0 ≤ Λ) (z : Vec d) {r : ℝ} (hr : 0 < r) :
    commutatorSup a A z r ≤ 2 * Λ := by
  refine Real.sSup_le (fun e he => ?_) (by positivity)
  obtain ⟨w, hint, hE, rfl⟩ := he
  exact euclideanNorm_integral_sub_mulVec_le a hAs hAb hΛ z hr w.aemeasurable_grad hint hE

end Deterministic

/-! ## Step 3 on the event of the Gaussian average bounds -/

section Corrected

variable {P : Measure (CoefficientField d Λ)} (S : HomogenizationData P) {a : CoefficientField d Λ}
  {z : Vec d} {r : ℝ}

/-- The commutator of the corrected field of slope `ξ` is the difference of its averaged flux and
of `A` applied to its averaged gradient. -/
private theorem integral_sub_mulVec_eq' (A : Mat d) (ξ : Vec d)
    (h1 : Integrable (fun x => heatKernel z r x • correctedField S a ξ x))
    (h2 : Integrable (fun x => heatKernel z r x • (a x).mulVec (correctedField S a ξ x))) :
    (∫ x, heatKernel z r x • ((a x - A).mulVec (correctedField S a ξ x))) =
      fluxAverage S a z r ξ - A.mulVec (gradientAverage S a z r ξ) := by
  set L : Vec d →L[ℝ] Vec d := LinearMap.toContinuousLinearMap (Matrix.mulVecLin A) with hL
  have hLx : ∀ v, L v = A.mulVec v := fun v => rfl
  have h3 : Integrable (fun x => A.mulVec (heatKernel z r x • correctedField S a ξ x)) :=
    L.integrable_comp h1
  have heq : (fun x => heatKernel z r x • ((a x - A).mulVec (correctedField S a ξ x))) =
      fun x => heatKernel z r x • (a x).mulVec (correctedField S a ξ x) -
        A.mulVec (heatKernel z r x • correctedField S a ξ x) := by
    funext x
    rw [Matrix.sub_mulVec, smul_sub, Matrix.mulVec_smul]
  rw [heq, integral_sub h2 h3]
  have h4 : (∫ x, A.mulVec (heatKernel z r x • correctedField S a ξ x)) =
      A.mulVec (∫ x, heatKernel z r x • correctedField S a ξ x) := by
    simpa only [hLx] using L.integral_comp_comm h1
  rw [h4]
  rfl

/-- On the event of the Gaussian average bounds, the averages are linear in the slope. -/
private theorem averages_eq_sum {A : Mat d} {ε : ℝ}
    (hbd : GaussianAverageBounds a A (correctedField S a) z r ε) (ξ : Vec d) :
    gradientAverage S a z r ξ = ∑ j, ξ j • gradientAverage S a z r (unitVector j) ∧
      fluxAverage S a z r ξ = ∑ j, ξ j • fluxAverage S a z r (unitVector j) := by
  have hG : ∀ x, correctedField S a ξ x = ∑ j, ξ j • correctedField S a (unitVector j) x :=
    fun x => Finset.sum_congr rfl fun j _ => by rw [correctedField_unitVector]; rfl
  constructor
  · have hpt : (fun x => heatKernel z r x • correctedField S a ξ x) =
        fun x => ∑ j, ξ j • (heatKernel z r x • correctedField S a (unitVector j) x) := by
      funext x
      rw [hG x, Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _
    unfold gradientAverage
    rw [hpt, integral_finsetSum]
    · exact Finset.sum_congr rfl fun j _ => integral_smul _ _
    · exact fun j _ => ((hbd (unitVector j)).1).smul (ξ j)
  · have hpt : (fun x => heatKernel z r x • (a x).mulVec (correctedField S a ξ x)) =
        fun x => ∑ j, ξ j •
          (heatKernel z r x • (a x).mulVec (correctedField S a (unitVector j) x)) := by
      funext x
      rw [hG x, Matrix.mulVec_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mulVec_smul]
      exact smul_comm _ _ _
    unfold fluxAverage
    rw [hpt, integral_finsetSum]
    · exact Finset.sum_congr rfl fun j _ => integral_smul _ _
    · exact fun j _ => ((hbd (unitVector j)).2.1).smul (ξ j)

/-- **Step 3 of the proof of Lemma 4.13 on the event `r ≥ 𝒴_{sα}(z)`**: if the Gaussian average
bounds of Proposition 3.21 hold at `(z, r)` with `ε ≤ 1/4` and the gradients of `A₁` are the
corrected fields (4.12), then every `u ∈ A₁(z, r)` has `∇u = Σ ξⱼ (eⱼ + ∇φ_{eⱼ})` with
`|ξ| ≤ √(2Λ)` (4.25), so that
`H_r(z) ≤ √(2Λ) Σⱼ |∫ Φ_{z,r} a (eⱼ + ∇φ_{eⱼ}) - ā ∫ Φ_{z,r} (eⱼ + ∇φ_{eⱼ})|`. -/
theorem commutatorSup_le_of_gaussianAverageBounds (hcorr : GradientsOfA1AreCorrected S a)
    (hA : HomogenizedMatrixBounds S.homogenized Λ) (hΛ : 1 ≤ Λ) {ε : ℝ} (hr : 0 < r)
    (hε : ε ≤ 1 / 4) (hbd : GaussianAverageBounds a S.homogenized (correctedField S a) z r ε) :
    commutatorSup a S.homogenized z r ≤ Real.sqrt (2 * Λ) * ∑ j, euclideanNorm
      (fluxAverage S a z r (unitVector j) -
        S.homogenized.mulVec (gradientAverage S a z r (unitVector j))) := by
  have hincl := (gradA1Ball_inclusions S a hcorr hA hΛ hr hε hbd).2
  refine Real.sSup_le (fun e he => ?_)
    (mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun j _ => euclideanNorm_nonneg _))
  obtain ⟨w, hint, hle, rfl⟩ := he
  obtain ⟨ξ, hξ, hwξ⟩ := hincl w.grad ⟨⟨w, rfl⟩, hint, hle⟩
  have h1 : (∫ x, heatKernel z r x • ((a x - S.homogenized).mulVec (w.grad x))) =
      ∫ x, heatKernel z r x • ((a x - S.homogenized).mulVec (correctedField S a ξ x)) :=
    integral_congr_ae (hwξ.mono fun x hx => by simp only [hx])
  obtain ⟨hgs, hfs⟩ := averages_eq_sum S hbd ξ
  have hsum : fluxAverage S a z r ξ - S.homogenized.mulVec (gradientAverage S a z r ξ) =
      ∑ j, ξ j • (fluxAverage S a z r (unitVector j) -
        S.homogenized.mulVec (gradientAverage S a z r (unitVector j))) := by
    rw [hfs, hgs, Matrix.mulVec_sum]
    simp only [Matrix.mulVec_smul, smul_sub, Finset.sum_sub_distrib]
  rw [h1, integral_sub_mulVec_eq' S _ ξ (hbd ξ).1 (hbd ξ).2.1, hsum]
  refine (euclideanNorm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [euclideanNorm_smul]
  exact mul_le_mul_of_nonneg_right ((abs_apply_le_euclideanNorm ξ j).trans hξ)
    (euclideanNorm_nonneg _)

end Corrected

/-! ## Measurability -/

section Measurability

/-- The supremum of a continuous nonnegative function, homogeneous of degree one, over the
sublevel set `{E ≤ 1}` of a continuous function, homogeneous of degree two, is the supremum over
a dense sequence in the open sublevel set. -/
private theorem sSup_image_eq_iSup_denseSeq {f E : Vec d → ℝ} (hfc : Continuous f)
    (hEc : Continuous E) (hf0 : ∀ ξ, 0 ≤ f ξ) (hfs : ∀ (t : ℝ) ξ, f (t • ξ) = |t| * f ξ)
    (hEs : ∀ (t : ℝ) ξ, E (t • ξ) = t ^ 2 * E ξ) {B : ℝ} (hB : ∀ ξ, E ξ ≤ 1 → f ξ ≤ B) :
    sSup (f '' {ξ | E ξ ≤ 1}) =
      ⨆ n : ℕ, if E (TopologicalSpace.denseSeq (Vec d) n) < 1 then
        f (TopologicalSpace.denseSeq (Vec d) n) else 0 := by
  set s := TopologicalSpace.denseSeq (Vec d) with hs
  have hE0 : E 0 = 0 := by simpa using hEs 0 0
  have hf00 : f 0 = 0 := by simpa using hfs 0 0
  have hB0 : 0 ≤ B := (hf0 0).trans (hB 0 (by rw [hE0]; norm_num))
  have hgB : ∀ n, (if E (s n) < 1 then f (s n) else 0) ≤ B := fun n => by
    split_ifs with h
    · exact hB _ h.le
    · exact hB0
  have bddImg : BddAbove (f '' {ξ | E ξ ≤ 1}) := ⟨B, by rintro _ ⟨ξ, hξ, rfl⟩; exact hB ξ hξ⟩
  have bddRng : BddAbove (Set.range fun n => if E (s n) < 1 then f (s n) else 0) :=
    ⟨B, by rintro _ ⟨n, rfl⟩; exact hgB n⟩
  have mem0 : (0 : ℝ) ∈ f '' {ξ | E ξ ≤ 1} := ⟨0, by simp [hE0], hf00⟩
  refine le_antisymm (csSup_le ⟨0, mem0⟩ ?_) (ciSup_le fun n => ?_)
  · rintro _ ⟨ξ, hξ, rfl⟩
    refine le_of_forall_pos_lt_add fun δ hδ => ?_
    have hfξ : 0 ≤ f ξ := hf0 ξ
    set c := δ / (2 * (f ξ + δ)) with hc
    have hc0 : 0 < c := by positivity
    have hc1 : c ≤ 1 / 2 := by
      rw [hc, div_le_iff₀ (by positivity)]
      linarith
    have hcf : c * f ξ < δ / 2 := by
      rw [hc, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    set t := 1 - c with ht
    have ht0 : 0 < t := by linarith
    have ht1 : t < 1 := by linarith
    have hEt : E (t • ξ) < 1 := by
      rw [hEs]
      have ht2 : t ^ 2 < 1 := by nlinarith
      have hEξ : t ^ 2 * E ξ ≤ t ^ 2 * 1 := mul_le_mul_of_nonneg_left hξ (sq_nonneg t)
      linarith
    have hft : f (t • ξ) = t * f ξ := by
      rw [hfs, abs_of_pos ht0]
    have hU : IsOpen ({η | E η < 1} ∩ {η | f (t • ξ) - δ / 2 < f η}) :=
      (isOpen_lt hEc continuous_const).inter (isOpen_lt continuous_const hfc)
    have hmem : f (t • ξ) - δ / 2 < f (t • ξ) := by linarith
    obtain ⟨n, hn1, hn2⟩ := (TopologicalSpace.denseRange_denseSeq (Vec d)).exists_mem_open hU
      ⟨t • ξ, hEt, hmem⟩
    have hn1' : E (s n) < 1 := hn1
    have hg : (if E (s n) < 1 then f (s n) else 0) = f (s n) := by simp [hn1']
    have hle := le_ciSup bddRng n
    simp only [hg] at hle
    have : f ξ - δ < f (s n) := by
      have h1 : f (t • ξ) - δ / 2 < f (s n) := hn2
      rw [hft] at h1
      have h2 : t * f ξ = f ξ - c * f ξ := by rw [ht]; ring
      linarith
    linarith
  · split_ifs with h
    · exact le_csSup bddImg ⟨s n, h.le, rfl⟩
    · exact le_csSup bddImg mem0

variable {P : Measure (CoefficientField d Λ)} (S : HomogenizationData P) (z : Vec d) (r : ℝ)
  (A : Mat d)

/-- The commutator `|∑ ξᵢ ∫ Φ a Wᵢ - A ∑ ξᵢ ∫ Φ Wᵢ|` of the corrected field of slope `ξ`. -/
private def columnCommutator (a : CoefficientField d Λ) (ξ : Vec d) : ℝ :=
  euclideanNorm ((∑ i, ξ i • columnFlux S z r a i) - A.mulVec (∑ i, ξ i • columnAverage S z r a i))

private theorem measurable_columnCommutator (ξ : Vec d) :
    Measurable (fun a : CoefficientField d Λ => columnCommutator S z r A a ξ) := by
  have hV : Measurable (fun a : CoefficientField d Λ => ∑ i, ξ i • columnFlux S z r a i) :=
    Finset.measurable_fun_sum _ fun i _ => (measurable_columnFlux S z r i).const_smul (ξ i)
  have hU : Measurable (fun a : CoefficientField d Λ => ∑ i, ξ i • columnAverage S z r a i) :=
    Finset.measurable_fun_sum _ fun i _ => (measurable_columnAverage S z r i).const_smul (ξ i)
  have hcont : Continuous (fun v : Vec d => A.mulVec v) :=
    Continuous.matrix_mulVec continuous_const continuous_id
  unfold columnCommutator
  exact measurable_euclideanNorm.comp (hV.sub (hcont.measurable.comp hU))

private theorem continuous_columnCommutator (a : CoefficientField d Λ) :
    Continuous (columnCommutator S z r A a) := by
  unfold columnCommutator
  refine continuous_euclideanNorm'.comp ?_
  refine (continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const).sub ?_
  exact Continuous.matrix_mulVec continuous_const
    (continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const)

private theorem columnCommutator_smul (a : CoefficientField d Λ) (t : ℝ) (ξ : Vec d) :
    columnCommutator S z r A a (t • ξ) = |t| * columnCommutator S z r A a ξ := by
  unfold columnCommutator
  have h1 : (∑ i, (t • ξ) i • columnFlux S z r a i) = t • ∑ i, ξ i • columnFlux S z r a i := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul, mul_smul]
  have h2 : (∑ i, (t • ξ) i • columnAverage S z r a i) =
      t • ∑ i, ξ i • columnAverage S z r a i := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul, mul_smul]
  rw [h1, h2, Matrix.mulVec_smul, ← smul_sub, euclideanNorm_smul_eq_abs_mul]

variable {z r A}

/-- With finite Gaussian energy of the corrected coordinates, the commutator of the corrected
field of slope `ξ` is the difference of its averaged flux and of `A` applied to its averaged
gradient. -/
private theorem integral_sub_mulVec_eq {a : CoefficientField d Λ} (hr : 0 < r)
    (hint : ∀ i : Fin d, Integrable (fun x => heatKernel z r x *
      euclideanSq (unitVector i + (S.corrector (unitVector i)).grad a x)))
    (ξ : Vec d) :
    (∫ x, heatKernel z r x • ((a x - A).mulVec (correctedField S a ξ x))) =
      fluxAverage S a z r ξ - A.mulVec (gradientAverage S a z r ξ) := by
  have hm : AEMeasurable (correctedField S a ξ) volume :=
    (measurable_correctedField_apply S a ξ).aemeasurable
  have hG2 := integrable_heatKernel_mul_euclideanSq_correctedField S z hr hint ξ
  have hΦ := integrable_heatKernel z hr
  have h0 := heatKernel_nonneg z r
  exact integral_sub_mulVec_eq' S A ξ (integrable_mask_smul h0 hΦ hm hG2)
    (integrable_mask_smul h0 hΦ (aemeasurable_mulVec a hm)
      (integrable_mask_mul_euclideanSq_mulVec a h0 hΦ hm hG2))

/-- On the event where the gradients of `A₁` are the corrected fields, `H_r(z)` is the supremum
of the commutators `columnCommutator` over the slopes of Gaussian energy at most one. -/
private theorem commutatorSup_eq_sSup_image {a : CoefficientField d Λ} (hr : 0 < r)
    (hint : ∀ i : Fin d, Integrable (fun x => heatKernel z r x *
      euclideanSq (unitVector i + (S.corrector (unitVector i)).grad a x)))
    (hcorr : GradientsOfA1AreCorrected S a) :
    commutatorSup a A z r =
      sSup (columnCommutator S z r A a '' {ξ | gramEnergyAt S z r a ξ ≤ 1}) := by
  have hval : ∀ (w : HarmonicA1 a) (ξ : Vec d), w.grad =ᵐ[volume] correctedField S a ξ →
      euclideanNorm (∫ x, heatKernel z r x • ((a x - A).mulVec (w.grad x))) =
        columnCommutator S z r A a ξ := fun w ξ hξ => by
    unfold columnCommutator
    rw [← integral_heatKernel_smul_correctedField S z hr hint ξ,
      ← integral_heatKernel_smul_flux_correctedField S z hr hint ξ,
      ← gradientAverage, ← fluxAverage, ← integral_sub_mulVec_eq S hr hint ξ]
    congr 1
    exact integral_congr_ae (hξ.mono fun x hx => by simp only; rw [hx])
  have hen : ∀ (w : HarmonicA1 a) (ξ : Vec d), w.grad =ᵐ[volume] correctedField S a ξ →
      (fun x => heatKernel z r x * euclideanNorm (w.grad x) ^ 2) =ᵐ[volume]
        fun x => heatKernel z r x * euclideanSq (correctedField S a ξ x) := fun w ξ hξ =>
    hξ.mono fun x hx => by simp only; rw [hx, euclideanNorm_sq]
  unfold commutatorSup
  congr 1
  ext e
  constructor
  · rintro ⟨w, -, hwnorm, rfl⟩
    obtain ⟨ξ, hξ⟩ := hcorr.1 w
    refine ⟨ξ, ?_, (hval w ξ hξ).symm⟩
    show gramEnergyAt S z r a ξ ≤ 1
    rw [← integral_heatKernel_mul_euclideanSq_correctedField S z hr hint ξ,
      ← integral_congr_ae (hen w ξ hξ)]
    exact Real.sqrt_le_one.mp hwnorm
  · rintro ⟨ξ, hξK, rfl⟩
    obtain ⟨w, hw⟩ := hcorr.2 ξ
    refine ⟨w, (integrable_heatKernel_mul_euclideanSq_correctedField S z hr hint ξ).congr
      (hen w ξ hw).symm, ?_, (hval w ξ hw).symm⟩
    rw [integral_congr_ae (hen w ξ hw), integral_heatKernel_mul_euclideanSq_correctedField
      S z hr hint ξ]
    exact Real.sqrt_le_one.mpr hξK

/-- **`H_r(z)` is almost surely measurable**, on the event where the gradients of `A₁` are the
corrected fields of finite Gaussian energy: it is the supremum over a dense sequence of slopes of
the commutators of the corrected fields. -/
theorem aemeasurable_commutatorSup {A : Mat d} (hAs : A.transpose = A)
    (hAb : HomogenizedMatrixBounds A Λ) (hΛ : 0 ≤ Λ) (hr : 0 < r)
    (hcorr : ∀ᵐ a ∂P, GradientsOfA1AreCorrected S a) (hen : HasGaussianCorrectorEnergy S) :
    AEMeasurable (fun a => commutatorSup a A z r) P := by
  set s := TopologicalSpace.denseSeq (Vec d) with hs
  refine (AEMeasurable.iSup (ι := ℕ) (f := fun n a => if gramEnergyAt S z r a (s n) < 1 then
      columnCommutator S z r A a (s n) else 0) fun n => ?_).congr ?_
  · exact (Measurable.ite (measurableSet_lt (measurable_gramEnergyAt S z r _) measurable_const)
      (measurable_columnCommutator S z r A _) measurable_const).aemeasurable
  filter_upwards [hcorr, hen] with a h1 h2
  have hint := fun i => h2 i z r hr
  have hB : ∀ ξ, gramEnergyAt S z r a ξ ≤ 1 → columnCommutator S z r A a ξ ≤ 2 * Λ := by
    intro ξ hξ
    have hval : columnCommutator S z r A a ξ =
        euclideanNorm (∫ x, heatKernel z r x • ((a x - A).mulVec (correctedField S a ξ x))) := by
      unfold columnCommutator
      rw [← integral_heatKernel_smul_correctedField S z hr hint ξ,
        ← integral_heatKernel_smul_flux_correctedField S z hr hint ξ,
        ← gradientAverage, ← fluxAverage, ← integral_sub_mulVec_eq S hr hint ξ]
    have hsq : (fun x => heatKernel z r x * euclideanNorm (correctedField S a ξ x) ^ 2) =
        fun x => heatKernel z r x * euclideanSq (correctedField S a ξ x) := by
      funext x
      rw [euclideanNorm_sq]
    have hG2 := integrable_heatKernel_mul_euclideanSq_correctedField S z hr hint ξ
    rw [hval]
    refine euclideanNorm_integral_sub_mulVec_le a hAs hAb hΛ z hr
      (measurable_correctedField_apply S a ξ).aemeasurable (hsq ▸ hG2) ?_
    rw [hsq, integral_heatKernel_mul_euclideanSq_correctedField S z hr hint ξ]
    exact Real.sqrt_le_one.mpr hξ
  rw [commutatorSup_eq_sSup_image S hr hint h1]
  exact (sSup_image_eq_iSup_denseSeq (continuous_columnCommutator S z r A a)
    (continuous_gramEnergyAt S z r a) (fun ξ => euclideanNorm_nonneg _)
    (columnCommutator_smul S z r A a) (gramEnergyAt_smul S z r a) hB).symm

end Measurability

/-! ## Lemma 4.13 -/

/-- `C r^{-μ} ≤ 1/4` for `r ≥ max 1 ((4C)^{1/μ})`. -/
private theorem mul_rpow_neg_le_quarter {C μ r : ℝ} (hC : 0 < C) (hμ : 0 < μ)
    (hr : max 1 ((4 * C) ^ μ⁻¹) ≤ r) : C * r ^ (-μ) ≤ 1 / 4 := by
  have hr1 : (4 * C) ^ μ⁻¹ ≤ r := (le_max_right _ _).trans hr
  have hr0 : 0 < r := zero_lt_one.trans_le ((le_max_left _ _).trans hr)
  have h4 : 4 * C ≤ r ^ μ := by
    have := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hr1 hμ.le
    rwa [Real.rpow_inv_rpow (by positivity) hμ.ne'] at this
  have hpos : 0 < r ^ μ := Real.rpow_pos_of_pos hr0 _
  rw [Real.rpow_neg hr0.le, ← div_eq_mul_inv, div_le_iff₀ hpos]
  linarith

/-- ROUTE DEVIATION (rework pending, lc-coord 2026-12-08 route-sweep ruling): in the proof of Lemma
4.13, the printed route (Step 1 a_{x,r} from (4.28), (4.20) with (4.36); Steps 2-3 (4.40)
against a_{x,r} via (4.37)-(4.41), (4.27), (4.24); Step 4 (4.42) by Lemma 3.23, (3.86)-(3.87),
Lemma A.3, (4.44)) is replaced by: a matching matrix D_0 from the bounds of Proposition 3.21;
the analogue of Step 4 for the corrected coordinates first (expectations of averages by Poisson
summation); then the supremum over A_1 by (4.25) against ā; the printed step is correct.

**Lemma 4.13**, (4.34): under `Fluc(s, α)` (for a bounded jointly measurable version of `J₁`,
with constant `C_F`), for every `z` and `r ≥ 1`,
`sup_{u ∈ A₁(z,r)} |∫_{Φ_{z,r}} (a − ā)∇u| = O_s(C r^{-α})`, with `C` chosen before the law.

Step 3 of the book's proof: on `{r ≥ 𝒴_{sα}(z)}` the supremum is at most
`√(2Λ) Σⱼ |∫ Φ_{z,r} (a - ā)(eⱼ + ∇φ_{eⱼ})|`
(`commutatorSup_le_of_gaussianAverageBounds`), each term being `O_s(C r^{-α})` by Steps 1, 2
and 4 (`exists_uniform_commutator_linear`); on `{r < 𝒴_{sα}(z)}` it is at most
`2Λ 1{r < 𝒴_{sα}(z)} ≤ 2Λ (𝒴_{sα}(z)/r)^α = O_s(C r^{-α})` by `commutatorSup_le` and (4.24). Here
`𝒴_{sα}(z) = max(X(z), r₀)` with `X` the scale of Proposition 3.21 at the exponent `sα < d` and
`r₀` the radius above which its error is at most `1/4`. -/
theorem lemma_4_13 (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) {s α CF : ℝ} (hs0 : 0 < s) (hs2 : s < 2)
    (hα0 : 0 < α) (hα : α ≤ (d : ℝ) / 2) (hCF : 0 < CF) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ J, IsBoundedJointVersion P J → FlucEstimateAt P J s α CF →
        ∀ (z : Vec d) (r : ℝ), 1 ≤ r →
          AEOsBound P (fun a => commutatorSup a (homogenizedMatrix P) z r) s (C * r ^ (-α)) := by
  obtain ⟨Cg, μg, CE, Ck, hCE, hCμ, hG⟩ := uniformGaussianInputs_holds hd hΛ
  have hΛ0 : 0 < Λ := by linarith
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hb2 : 0 < (d : ℝ) / 2 := by linarith
  -- Steps 1, 2 and 4: the commutator estimate for the corrected coordinates
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = (s * ((d : ℝ) / 2) + d) / 2 := ⟨_, rfl⟩
  have hτ1 : s * ((d : ℝ) / 2) ≤ τ := by rw [hτ]; nlinarith
  have hτ2 : τ < d := by rw [hτ]; nlinarith
  have hτ0 : 0 < τ := lt_of_lt_of_le (by positivity) hτ1
  have hτs : s ≤ τ / ((d : ℝ) / 2) := by rw [le_div_iff₀ hb2]; exact hτ1
  obtain ⟨hCτ, hμτ⟩ := hCμ τ hτ0 hτ2
  obtain ⟨Cc, Cl, hCc, -, hcomm⟩ := exists_uniform_commutator_linear (Ck := Ck) hd hΛ
    hs0 hα0 hα hCF hτ0 hCτ hμτ hCE hτs
  -- the minimal scale `𝒴_{sα}`: Proposition 3.21 at the exponent `sα < d`
  have hσ0 : 0 < s * α := mul_pos hs0 hα0
  have hσd : s * α < d := by nlinarith
  obtain ⟨hCσ, hμσ⟩ := hCμ (s * α) hσ0 hσd
  set CR := Cg (s * α) with hCR
  set μ := μg (s * α) with hμ
  set r₀ : ℝ := max 1 ((4 * CR) ^ μ⁻¹) with hr₀
  have hr₀0 : 0 < r₀ := zero_lt_one.trans_le (le_max_left _ _)
  set c : ℝ := 2 * (2 : ℝ) ^ s⁻¹ with hc
  have hc0 : 0 < c := by positivity
  have hl : 0 < Real.log 2 ^ s⁻¹ := Real.rpow_pos_of_pos (Real.log_pos one_lt_two) _
  have hsq : 0 < Real.sqrt (2 * Λ) := Real.sqrt_pos.mpr (by positivity)
  set K₁ : ℝ := Real.sqrt (2 * Λ) * (c ^ d * Cc) with hK₁
  set K₂ : ℝ := 2 * Λ * CR ^ α with hK₂
  set K₃ : ℝ := 2 * Λ * r₀ ^ α / Real.log 2 ^ s⁻¹ with hK₃
  have hK₁0 : 0 < K₁ := by positivity
  have hK₂0 : 0 < K₂ := by positivity
  have hK₃0 : 0 < K₃ := by positivity
  refine ⟨c * (K₁ + c * (K₂ + K₃)), by positivity, fun P hP J hJ hF z r hr => ?_⟩
  have := hP.1
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hρ : 0 < r ^ (-α) := Real.rpow_pos_of_pos hr0 _
  obtain ⟨S, hH, hE, hrate⟩ := hG P hP
  have hc' : CommutatorEstimateAt P S s α Cc :=
    (hcomm P hP S J hJ.measurable_slice hJ.2.2 hF (hrate τ hτ0 hτ2)
      (hE.mono hCE.le (by linarith)) hH).1
  obtain ⟨X, -, hX⟩ := hrate (s * α) hσ0 hσd
  obtain ⟨hXos, hXae⟩ := hX z
  have hspan := ae_gradientsOfA1AreCorrected_of_liouville firstOrderLiouville_printed hd hΛ hP S
  have hen := hasGaussianCorrectorEnergy_of_lawHypotheses hd hΛ hP S
  have hA := S.homogenizedMatrixBounds hΛ0.le
  rw [← S.homogenized_eq_homogenizedMatrix hP hΛ0.le]
  -- the commutators of the corrected coordinates are `O_s(C r^{-α})`
  set comm : CoefficientField d Λ → ℝ := fun a => ∑ j, euclideanNorm
      (fluxAverage S a z r (unitVector j) -
        S.homogenized.mulVec (gradientAverage S a z r (unitVector j))) with hcomm_def
  have h1 : OsBound P (fun a => Real.sqrt (2 * Λ) * comm a) s (K₁ * r ^ (-α)) := by
    have hsum := osBound_finset_sum_of_pos (P := P) Finset.univ hs0 (mul_pos hCc hρ)
      fun j _ => hc' z r hr j
    rw [Finset.card_univ, Fintype.card_fin] at hsum
    refine (hsum.const_mul hsq).mono_scale (le_of_eq ?_)
    rw [hK₁, hc]
    ring
  -- `1{r ≤ X} ≤ (X/r)^α = O_s((C/r)^α)`, (4.24)
  set Y : CoefficientField d Λ → ℝ := fun a => max (X a z) 0 with hY
  have hYos : OsBound P Y (s * α) CR := by
    refine ⟨hXos.1.max measurable_const, hXos.2.1, hXos.2.2.1, ?_⟩
    simpa only [hY, max_assoc, max_self] using hXos.2.2.2
  have h2 : OsBound P (fun a => 2 * Λ * Set.indicator {a | r ≤ Y a} (fun _ => (1 : ℝ)) a) s
      (K₂ * r ^ (-α)) := by
    have hind := hYos.indicator_le_of (fun a => le_max_right _ _) hr0 hα0
    rw [mul_div_cancel_right₀ s hα0.ne'] at hind
    refine (hind.const_mul (by positivity : (0 : ℝ) < 2 * Λ)).mono_scale (le_of_eq ?_)
    rw [Real.div_rpow hCσ.le hr0.le, Real.rpow_neg hr0.le, hK₂]
    ring
  -- `1{r < r₀} ≤ (r₀/r)^α`
  have h3 : OsBound P (fun _ => 2 * Λ * (r₀ / r) ^ α) s (K₃ * r ^ (-α)) := by
    have hpos : 0 < 2 * Λ * (r₀ / r) ^ α := by positivity
    refine (osBound_of_le_const measurable_const hs0 hpos
      (Eventually.of_forall fun _ => le_rfl)).mono_scale (le_of_eq ?_)
    rw [Real.div_rpow hr₀0.le hr0.le, Real.rpow_neg hr0.le, hK₃]
    ring
  have hM := osBound_add_le_sum h1 (osBound_add_le_sum h2 h3)
  have hMeq : 2 * (2 : ℝ) ^ s⁻¹ * (K₁ * r ^ (-α) +
      2 * (2 : ℝ) ^ s⁻¹ * (K₂ * r ^ (-α) + K₃ * r ^ (-α))) =
      c * (K₁ + c * (K₂ + K₃)) * r ^ (-α) := by
    rw [hc]
    ring
  rw [hMeq] at hM
  refine (hM.aeOsBound_of_ae_eq (EventuallyEq.refl _ _)).of_le_ae
    (aemeasurable_commutatorSup S S.symmetric hA hΛ0.le hr0 hspan hen) ?_
  filter_upwards [hspan, hXae] with a hca hXa
  have hcomm0 : 0 ≤ comm a := Finset.sum_nonneg fun j _ => euclideanNorm_nonneg _
  have hind0 : 0 ≤ Set.indicator {a | r ≤ Y a} (fun _ => (1 : ℝ)) a :=
    Set.indicator_nonneg (fun _ _ => zero_le_one) a
  have hr₀1 : 0 ≤ 2 * Λ * (r₀ / r) ^ α := by positivity
  have hsqrt0 : 0 ≤ Real.sqrt (2 * Λ) * comm a := mul_nonneg hsq.le hcomm0
  have hcap := commutatorSup_le a S.symmetric hA hΛ0.le z hr0
  by_cases hlow : r < r₀
  · -- below `r₀`: the deterministic bound
    have h1r : 1 ≤ (r₀ / r) ^ α := Real.one_le_rpow (by rw [le_div_iff₀ hr0]; linarith) hα0.le
    nlinarith
  by_cases hbig : r < X a z
  · -- below the scale of Proposition 3.21: the deterministic bound
    have h1' : Set.indicator {a | r ≤ Y a} (fun _ => (1 : ℝ)) a = 1 :=
      Set.indicator_of_mem (show a ∈ {a | r ≤ Y a} from hbig.le.trans (le_max_left _ _)) _
    rw [h1']
    nlinarith
  -- above the minimal scale: Step 3
  push Not at hlow hbig
  have hbd := hXa r hr hbig
  have hε : CR * r ^ (-μ) ≤ 1 / 4 := mul_rpow_neg_le_quarter hCσ hμσ hlow
  have h4 : commutatorSup a S.homogenized z r ≤ Real.sqrt (2 * Λ) * comm a :=
    commutatorSup_le_of_gaussianAverageBounds S hca hA hΛ.le hr0 hε hbd
  exact h4.trans (le_add_of_nonneg_right (add_nonneg (mul_nonneg (by positivity) hind0) hr₀1))

end QSH
