import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma414Bound
import QuantitativeStochasticHomogenization.Ch04.Sec03.AverageMeasurability

/-!
# Joint measurability of `H_r(x)` in the coefficient field and the centre

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 4.3. Step 5 of the proof of Lemma 4.15 (AKM.txt 9312-9344) averages a random field built
from `H_r(x) = sup_{u ∈ A₁(x,r)} |∫_{Φ_{x,r}} (a - ā)∇u|` (`commutatorSup a ā x r`) over the
centre `x`, and Lemma A.4 (`osBound_integral`) needs a jointly measurable version of it.

On the event of (4.12) where the gradients of `A₁` are the corrected fields
`G ξ = Σᵢ ξᵢ (eᵢ + ∇φ_{eᵢ})` of finite Gaussian energy, which does not depend on the centre,
`H_r(x)` is the supremum over a dense sequence of slopes `ξ` with
`∫ Φ_{x,r} |G ξ|² < 1` of `|Σᵢ ξᵢ ∫ Φ_{x,r} a Wᵢ - A Σᵢ ξᵢ ∫ Φ_{x,r} Wᵢ|`, `Wᵢ = eᵢ + ∇φ_{eᵢ}`
(as in `aemeasurable_commutatorSup`). These Gaussian integrals are jointly measurable in the
coefficient field and the centre (the corrector gradients and the version `coefficientVersion`
of the coefficients are jointly measurable).

* `measurable_columnAverage_uncurry`, `measurable_columnFlux_uncurry`,
  `measurable_gramEnergyAt_uncurry`: joint measurability of the averages in `(a, x)`;
* `exists_measurable_commutatorSup_version`: a jointly measurable `H̃` with `0 ≤ H̃ ≤ 2Λ` and,
  almost surely, `H̃(a, x) = H_r(x)` for every `x` (one null set for all centres);
* `exists_measurable_commutatorSup_version_osBound`: if moreover `H_r(x) = O_s(θ)` almost surely
  measurably for every `x` (as in Lemma 4.14, (4.45)), then `H̃(·, x) = O_s(θ)` for every `x`.
-/

open MeasureTheory Filter

noncomputable section

namespace QSH

open BaseExponent

variable {d : ℕ} {Λ : ℝ}

/-! ## Joint measurability of the Gaussian averages of the corrected coordinates -/

section Joint

variable {P : Measure (CoefficientField d Λ)} (S : HomogenizationData P) (r : ℝ)

/-- `(x, y) ↦ Φ_{x,r}(y)` is measurable, for fixed `r`. -/
private theorem measurable_heatKernel_center (r : ℝ) :
    Measurable fun q : (CoefficientField d Λ × Vec d) × Vec d => heatKernel q.1.2 r q.2 :=
  (measurable_heatKernel_center_radius (d := d)).comp
    (((measurable_snd.comp measurable_fst).prodMk measurable_const).prodMk measurable_snd)

/-- `(a, y) ↦ Wᵢ(a, y)` along the product with the centre. -/
private theorem measurable_correctedCoordinate_fst (i : Fin d) :
    Measurable fun q : (CoefficientField d Λ × Vec d) × Vec d =>
      correctedCoordinate S q.1.1 i q.2 :=
  (measurable_correctedCoordinate_uncurry S i).comp
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd)

/-- `p ↦ ((x, r), a)` for `p = (a, x)`. -/
private theorem measurable_centre_radius_field (r : ℝ) :
    Measurable fun p : CoefficientField d Λ × Vec d => ((p.2, r), p.1) :=
  (measurable_snd.prodMk measurable_const).prodMk measurable_fst

/-- **`∫ Φ_{x,r} Wᵢ` is jointly measurable** in the coefficient field and the centre: it is the
gradient average of the corrected field of slope `eᵢ`. -/
theorem measurable_columnAverage_uncurry (i : Fin d) :
    Measurable fun p : CoefficientField d Λ × Vec d => columnAverage S p.2 r p.1 i := by
  have e : (fun p : CoefficientField d Λ × Vec d => columnAverage S p.2 r p.1 i) =
      fun p => gradientAverage S p.1 p.2 r (unitVector i) := by
    funext p
    unfold gradientAverage columnAverage
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [correctedField_unitVector]
    rfl
  rw [e]
  -- the σ-algebra of `Vec d` in scope is the product σ-algebra, under another name
  exact ((measurable_gradientAverage_uncurry S (unitVector i)).comp
    (measurable_centre_radius_field r)).mono le_rfl (le_of_eq rfl)

/-- **`∫ Φ_{x,r} ã Wᵢ` is jointly measurable** in the coefficient field and the centre: it is the
flux average of the corrected field of slope `eᵢ`, since `ã(a, ·) = a` almost everywhere. -/
theorem measurable_columnFlux_uncurry (i : Fin d) :
    Measurable fun p : CoefficientField d Λ × Vec d => columnFlux S p.2 r p.1 i := by
  have e : (fun p : CoefficientField d Λ × Vec d => columnFlux S p.2 r p.1 i) =
      fun p => fluxAverage S p.1 p.2 r (unitVector i) := by
    funext p
    unfold fluxAverage columnFlux
    refine integral_congr_ae ?_
    filter_upwards [ae_coefficientVersion_eq p.1] with x hx
    rw [correctedField_unitVector, hx]
    rfl
  rw [e]
  -- the σ-algebra of `Vec d` in scope is the product σ-algebra, under another name
  exact ((measurable_fluxAverage_uncurry S (unitVector i)).comp
    (measurable_centre_radius_field r)).mono le_rfl (le_of_eq rfl)

/-- `∫ Φ_{x,r} Wᵢ·Wⱼ` is jointly measurable in the coefficient field and the centre. -/
theorem measurable_columnGram_uncurry (i j : Fin d) :
    Measurable fun p : CoefficientField d Λ × Vec d => columnGram S p.2 r p.1 i j := by
  have hdot : Measurable fun q : (CoefficientField d Λ × Vec d) × Vec d =>
      dot (correctedCoordinate S q.1.1 i q.2) (correctedCoordinate S q.1.1 j q.2) := by
    have hi := measurable_correctedCoordinate_fst S i
    have hj := measurable_correctedCoordinate_fst S j
    simp only [dot]
    exact Finset.measurable_fun_sum _ fun k _ =>
      (measurable_pi_iff.mp hi k).mul (measurable_pi_iff.mp hj k)
  have hF : Measurable fun q : (CoefficientField d Λ × Vec d) × Vec d =>
      heatKernel q.1.2 r q.2 *
        dot (correctedCoordinate S q.1.1 i q.2) (correctedCoordinate S q.1.1 j q.2) :=
    (measurable_heatKernel_center r).mul hdot
  exact (hF.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure (Vec d)))).measurable

/-- **The Gaussian energy `∫ Φ_{x,r} |G ξ|²` is jointly measurable** in the coefficient field and
the centre. -/
theorem measurable_gramEnergyAt_uncurry (ξ : Vec d) :
    Measurable fun p : CoefficientField d Λ × Vec d => gramEnergyAt S p.2 r p.1 ξ := by
  unfold gramEnergyAt
  exact Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ =>
    (measurable_columnGram_uncurry S r i j).const_mul _

end Joint

/-! ## The commutator of the corrected field of slope `ξ` -/

section Slope

variable {P : Measure (CoefficientField d Λ)} (S : HomogenizationData P) (r : ℝ) (A : Mat d)

/-- The commutator `|Σ ξᵢ ∫ Φ_{x,r} ã Wᵢ - A Σ ξᵢ ∫ Φ_{x,r} Wᵢ|` of the corrected field of slope
`ξ`, centred at `x`. -/
private def slopeCommutator (a : CoefficientField d Λ) (x ξ : Vec d) : ℝ :=
  euclideanNorm ((∑ i, ξ i • columnFlux S x r a i) - A.mulVec (∑ i, ξ i • columnAverage S x r a i))

private theorem measurable_slopeCommutator_uncurry (ξ : Vec d) :
    Measurable fun p : CoefficientField d Λ × Vec d => slopeCommutator S r A p.1 p.2 ξ := by
  have hV : Measurable fun p : CoefficientField d Λ × Vec d => ∑ i, ξ i • columnFlux S p.2 r p.1 i :=
    Finset.measurable_fun_sum _ fun i _ => (measurable_columnFlux_uncurry S r i).const_smul (ξ i)
  have hU : Measurable fun p : CoefficientField d Λ × Vec d =>
      ∑ i, ξ i • columnAverage S p.2 r p.1 i :=
    Finset.measurable_fun_sum _ fun i _ => (measurable_columnAverage_uncurry S r i).const_smul (ξ i)
  have hcont : Continuous fun v : Vec d => A.mulVec v :=
    Continuous.matrix_mulVec continuous_const continuous_id
  unfold slopeCommutator
  exact measurable_euclideanNorm.comp (hV.sub (hcont.measurable.comp hU))

private theorem continuous_slopeCommutator (a : CoefficientField d Λ) (x : Vec d) :
    Continuous (slopeCommutator S r A a x) := by
  unfold slopeCommutator
  refine continuous_euclideanNorm'.comp ?_
  refine (continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const).sub ?_
  exact Continuous.matrix_mulVec continuous_const
    (continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const)

private theorem slopeCommutator_smul (a : CoefficientField d Λ) (x : Vec d) (t : ℝ) (ξ : Vec d) :
    slopeCommutator S r A a x (t • ξ) = |t| * slopeCommutator S r A a x ξ := by
  unfold slopeCommutator
  have h1 : (∑ i, (t • ξ) i • columnFlux S x r a i) = t • ∑ i, ξ i • columnFlux S x r a i := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul, mul_smul]
  have h2 : (∑ i, (t • ξ) i • columnAverage S x r a i) =
      t • ∑ i, ξ i • columnAverage S x r a i := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul, mul_smul]
  rw [h1, h2, Matrix.mulVec_smul, ← smul_sub, euclideanNorm_smul_eq_abs_mul]

variable {r A}

/-- With finite Gaussian energy of the corrected coordinates, the Gaussian commutator of the
corrected field of slope `ξ` is `slopeCommutator`. -/
private theorem euclideanNorm_integral_correctedField_eq {a : CoefficientField d Λ} {x : Vec d}
    (hr : 0 < r)
    (hint : ∀ i : Fin d, Integrable (fun y => heatKernel x r y *
      euclideanSq (unitVector i + (S.corrector (unitVector i)).grad a y)))
    (ξ : Vec d) :
    euclideanNorm (∫ y, heatKernel x r y • ((a y - A).mulVec (correctedField S a ξ y))) =
      slopeCommutator S r A a x ξ := by
  have hm : AEMeasurable (correctedField S a ξ) volume :=
    (measurable_correctedField_apply S a ξ).aemeasurable
  have hG2 := integrable_heatKernel_mul_euclideanSq_correctedField S x hr hint ξ
  have hΦ := integrable_heatKernel x hr
  have h0 := heatKernel_nonneg x r
  have h1 : Integrable (fun y => heatKernel x r y • correctedField S a ξ y) :=
    integrable_mask_smul h0 hΦ hm hG2
  have h2 : Integrable (fun y => heatKernel x r y • (a y).mulVec (correctedField S a ξ y)) :=
    integrable_mask_smul h0 hΦ (aemeasurable_mulVec a hm)
      (integrable_mask_mul_euclideanSq_mulVec a h0 hΦ hm hG2)
  set L : Vec d →L[ℝ] Vec d := LinearMap.toContinuousLinearMap (Matrix.mulVecLin A) with hL
  have hLx : ∀ v, L v = A.mulVec v := fun v => rfl
  have h3 : Integrable (fun y => A.mulVec (heatKernel x r y • correctedField S a ξ y)) :=
    L.integrable_comp h1
  have heq : (fun y => heatKernel x r y • ((a y - A).mulVec (correctedField S a ξ y))) =
      fun y => heatKernel x r y • (a y).mulVec (correctedField S a ξ y) -
        A.mulVec (heatKernel x r y • correctedField S a ξ y) := by
    funext y
    rw [Matrix.sub_mulVec, smul_sub, Matrix.mulVec_smul]
  have h4 : (∫ y, A.mulVec (heatKernel x r y • correctedField S a ξ y)) =
      A.mulVec (∫ y, heatKernel x r y • correctedField S a ξ y) := by
    simpa only [hLx] using L.integral_comp_comm h1
  unfold slopeCommutator
  rw [heq, integral_sub h2 h3, h4, integral_heatKernel_smul_correctedField S x hr hint ξ,
    integral_heatKernel_smul_flux_correctedField S x hr hint ξ]

/-- On the event of (4.12), `H_r(x)` is the supremum of `slopeCommutator` over the slopes of
Gaussian energy at most one. -/
private theorem commutatorSup_eq_sSup_slopeCommutator {a : CoefficientField d Λ} {x : Vec d}
    (hr : 0 < r)
    (hint : ∀ i : Fin d, Integrable (fun y => heatKernel x r y *
      euclideanSq (unitVector i + (S.corrector (unitVector i)).grad a y)))
    (hcorr : GradientsOfA1AreCorrected S a) :
    commutatorSup a A x r =
      sSup (slopeCommutator S r A a x '' {ξ | gramEnergyAt S x r a ξ ≤ 1}) := by
  have hval : ∀ (w : HarmonicA1 a) (ξ : Vec d), w.grad =ᵐ[volume] correctedField S a ξ →
      euclideanNorm (∫ y, heatKernel x r y • ((a y - A).mulVec (w.grad y))) =
        slopeCommutator S r A a x ξ := fun w ξ hξ => by
    rw [← euclideanNorm_integral_correctedField_eq S hr hint ξ]
    congr 1
    exact integral_congr_ae (hξ.mono fun y hy => by simp only; rw [hy])
  have hen : ∀ (w : HarmonicA1 a) (ξ : Vec d), w.grad =ᵐ[volume] correctedField S a ξ →
      (fun y => heatKernel x r y * euclideanNorm (w.grad y) ^ 2) =ᵐ[volume]
        fun y => heatKernel x r y * euclideanSq (correctedField S a ξ y) := fun w ξ hξ =>
    hξ.mono fun y hy => by simp only; rw [hy, euclideanNorm_sq]
  unfold commutatorSup
  congr 1
  ext e
  constructor
  · rintro ⟨w, -, hwnorm, rfl⟩
    obtain ⟨ξ, hξ⟩ := hcorr.1 w
    refine ⟨ξ, ?_, (hval w ξ hξ).symm⟩
    show gramEnergyAt S x r a ξ ≤ 1
    rw [← integral_heatKernel_mul_euclideanSq_correctedField S x hr hint ξ,
      ← integral_congr_ae (hen w ξ hξ)]
    exact Real.sqrt_le_one.mp hwnorm
  · rintro ⟨ξ, hξK, rfl⟩
    obtain ⟨w, hw⟩ := hcorr.2 ξ
    refine ⟨w, (integrable_heatKernel_mul_euclideanSq_correctedField S x hr hint ξ).congr
      (hen w ξ hw).symm, ?_, (hval w ξ hw).symm⟩
    rw [integral_congr_ae (hen w ξ hw), integral_heatKernel_mul_euclideanSq_correctedField
      S x hr hint ξ]
    exact Real.sqrt_le_one.mpr hξK

/-- On the event of (4.12), `slopeCommutator ≤ 2Λ` on the slopes of Gaussian energy at most one
(the scaling bound of Lemma 4.14 and (4.15)). -/
private theorem slopeCommutator_le {a : CoefficientField d Λ} {x : Vec d} (hΛ : 1 ≤ Λ)
    (hAs : A.transpose = A) (hAb : HomogenizedMatrixBounds A Λ) (hr : 0 < r)
    (hint : ∀ i : Fin d, Integrable (fun y => heatKernel x r y *
      euclideanSq (unitVector i + (S.corrector (unitVector i)).grad a y)))
    (hcorr : GradientsOfA1AreCorrected S a) (ξ : Vec d) (hξ : gramEnergyAt S x r a ξ ≤ 1) :
    slopeCommutator S r A a x ξ ≤ 2 * Λ := by
  obtain ⟨w, hw⟩ := hcorr.2 ξ
  have hE : (∫ y, heatKernel x r y * euclideanSq (w.grad y)) = gramEnergyAt S x r a ξ := by
    rw [← integral_heatKernel_mul_euclideanSq_correctedField S x hr hint ξ]
    exact integral_congr_ae (hw.mono fun y hy => by simp only; rw [hy])
  have hC : (∫ y, heatKernel x r y • ((a y - A).mulVec (w.grad y))) =
      ∫ y, heatKernel x r y • ((a y - A).mulVec (correctedField S a ξ y)) :=
    integral_congr_ae (hw.mono fun y hy => by simp only; rw [hy])
  have h1 := w.euclideanNorm_integral_sub_mulVec_le hΛ hAs hAb x hr
  rw [hC, euclideanNorm_integral_correctedField_eq S hr hint ξ, hE] at h1
  have h2 := commutatorSup_le a hAs hAb (zero_le_one.trans hΛ) x hr
  have h3 : Real.sqrt (gramEnergyAt S x r a ξ) ≤ 1 := Real.sqrt_le_one.mpr hξ
  have h4 := commutatorSup_nonneg a A x r
  nlinarith [Real.sqrt_nonneg (gramEnergyAt S x r a ξ)]

end Slope

/-! ## The supremum over a dense sequence of slopes -/

/-- The supremum of a continuous nonnegative function, homogeneous of degree one, over the
sublevel set `{E ≤ 1}` of a continuous function, homogeneous of degree two, is the supremum over
a dense sequence in the open sublevel set. -/
private theorem sSup_image_eq_iSup_denseSeq' {f E : Vec d → ℝ} (hfc : Continuous f)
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

/-! ## The jointly measurable version of `H_r` -/

/-- **A jointly measurable version of `(a, x) ↦ H_r(x)`**: on the event of (4.12) where the
gradients of `A₁` are the corrected fields of finite Gaussian energy, `H_r(x)` is the supremum
over a dense sequence of slopes of the commutators of the corrected fields, jointly measurable in
`(a, x)`. Taking `H_r` on a measurable full-measure subset of this event and `0` off it gives
`H̃` with `0 ≤ H̃ ≤ 2Λ` and, almost surely, `H̃(a, x) = H_r(x)` for every `x`. -/
theorem exists_measurable_commutatorSup_version {P : Measure (CoefficientField d Λ)}
    (S : HomogenizationData P) (hcorr : ∀ᵐ a ∂P, GradientsOfA1AreCorrected S a)
    (hen : HasGaussianCorrectorEnergy S) (hΛ : 1 ≤ Λ) {A : Mat d} (hAs : A.transpose = A)
    (hAb : HomogenizedMatrixBounds A Λ) {r : ℝ} (hr : 0 < r) :
    ∃ H : CoefficientField d Λ → Vec d → ℝ, Measurable (Function.uncurry H) ∧
      (∀ a x, 0 ≤ H a x ∧ H a x ≤ 2 * Λ) ∧
      ∀ᵐ a ∂P, ∀ x, H a x = commutatorSup a A x r := by
  classical
  set G : Set (CoefficientField d Λ) := {a | GradientsOfA1AreCorrected S a ∧
    ∀ (i : Fin d) (z : Vec d) (ρ : ℝ), 0 < ρ → Integrable (fun y => heatKernel z ρ y *
      euclideanSq (unitVector i + (S.corrector (unitVector i)).grad a y))} with hG
  have hGae : ∀ᵐ a ∂P, a ∈ G := by
    filter_upwards [hcorr, hen] with a h1 h2
    exact ⟨h1, h2⟩
  set T : Set (CoefficientField d Λ) := (toMeasurable P Gᶜ)ᶜ with hT
  have hTm : MeasurableSet T := (measurableSet_toMeasurable P Gᶜ).compl
  have hTG : T ⊆ G := fun a ha => by
    by_contra h
    exact ha (subset_toMeasurable P Gᶜ h)
  have hTae : ∀ᵐ a ∂P, a ∈ T := by
    rw [ae_iff]
    simp only [hT, Set.mem_compl_iff, not_not, Set.ofPred_mem_eq]
    rw [measure_toMeasurable]
    exact ae_iff.mp hGae
  set s := TopologicalSpace.denseSeq (Vec d) with hs
  refine ⟨fun a x => if a ∈ T then commutatorSup a A x r else 0, ?_, fun a x => ?_, ?_⟩
  · have heq : Function.uncurry (fun a x => if a ∈ T then commutatorSup a A x r else 0) =
        fun p : CoefficientField d Λ × Vec d => if p.1 ∈ T then
          ⨆ n : ℕ, (if gramEnergyAt S p.2 r p.1 (s n) < 1 then
            slopeCommutator S r A p.1 p.2 (s n) else 0) else 0 := by
      funext p
      simp only [Function.uncurry]
      split_ifs with hp
      · obtain ⟨h1, h2⟩ := hTG hp
        have hint := fun i => h2 i p.2 r hr
        rw [commutatorSup_eq_sSup_slopeCommutator S hr hint h1]
        exact sSup_image_eq_iSup_denseSeq' (continuous_slopeCommutator S r A p.1 p.2)
          (continuous_gramEnergyAt S p.2 r p.1) (fun ξ => euclideanNorm_nonneg _)
          (slopeCommutator_smul S r A p.1 p.2) (gramEnergyAt_smul S p.2 r p.1)
          (slopeCommutator_le S hΛ hAs hAb hr hint h1)
      · rfl
    rw [heq]
    refine Measurable.ite (measurable_fst hTm) (Measurable.iSup fun n => ?_) measurable_const
    exact Measurable.ite (measurableSet_lt (measurable_gramEnergyAt_uncurry S r _)
      measurable_const) (measurable_slopeCommutator_uncurry S r A _) measurable_const
  · by_cases ha : a ∈ T
    · simp only [ha, ite_true]
      exact ⟨commutatorSup_nonneg a A x r,
        commutatorSup_le a hAs hAb (zero_le_one.trans hΛ) x hr⟩
    · simp only [ha, ite_false]
      exact ⟨le_rfl, by linarith⟩
  · filter_upwards [hTae] with a ha x
    simp only [ha, ite_true]

/-- **The jointly measurable version of `H_r` is `O_s(θ)` at every centre** when `H_r(x)` is
(as in (4.45) of Lemma 4.14): the form of Lemma 4.14 used in Step 5 of the proof of Lemma 4.15,
with Lemma A.4 (`osBound_integral`). -/
theorem exists_measurable_commutatorSup_version_osBound {P : Measure (CoefficientField d Λ)}
    (S : HomogenizationData P) (hcorr : ∀ᵐ a ∂P, GradientsOfA1AreCorrected S a)
    (hen : HasGaussianCorrectorEnergy S) (hΛ : 1 ≤ Λ) {A : Mat d} (hAs : A.transpose = A)
    (hAb : HomogenizedMatrixBounds A Λ) {r s θ : ℝ} (hr : 0 < r)
    (hos : ∀ x : Vec d, AEOsBound P (fun a => commutatorSup a A x r) s θ) :
    ∃ H : CoefficientField d Λ → Vec d → ℝ, Measurable (Function.uncurry H) ∧
      (∀ a x, 0 ≤ H a x ∧ H a x ≤ 2 * Λ) ∧
      (∀ᵐ a ∂P, ∀ x, H a x = commutatorSup a A x r) ∧
      ∀ x : Vec d, OsBound P (fun a => H a x) s θ := by
  obtain ⟨H, hm, hb, hae⟩ :=
    exists_measurable_commutatorSup_version S hcorr hen hΛ hAs hAb hr
  refine ⟨H, hm, hb, hae, fun x => ?_⟩
  obtain ⟨-, hs, hθ, hE⟩ := hos x
  refine ⟨hm.comp (measurable_id.prodMk measurable_const), hs, hθ, ?_⟩
  calc ∫⁻ a, ENNReal.ofReal (Real.exp ((θ⁻¹ * max (H a x) 0) ^ s)) ∂P
      = ∫⁻ a, ENNReal.ofReal (Real.exp ((θ⁻¹ * max (commutatorSup a A x r) 0) ^ s)) ∂P :=
        lintegral_congr_ae (by
          filter_upwards [hae] with a ha
          rw [ha x])
    _ ≤ 2 := hE

end QSH

end
