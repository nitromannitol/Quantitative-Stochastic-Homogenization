import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma415Defect
import QuantitativeStochasticHomogenization.Ch04.Sec03.CommutatorJointMeasurable

/-!
# Lemma 4.15: the quantity `X` is almost surely measurable

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 4.3, the proof of Lemma 4.15. The conclusion `X = O_{s/2}(C r^{-2α})` is stated with
`AEOsBound`, which contains the almost sure measurability of
`X = sup_{w ∈ A₁(Φ_{z,R})} inf_{ξ ∈ ℝᵈ} ‖∇w ∗ Φ_r - ξ‖²_{L²(Φ_{z,T})}` (`smoothingDefect`),
`T = √(R² - r²)`. This file proves it (`aemeasurable_smoothingDefect`).

On the event of (4.12) where the gradients of `A₁` are the corrected fields
`G q = Σᵢ qᵢ Wᵢ`, `Wᵢ = eᵢ + ∇φ_{eᵢ}`, of finite Gaussian energy:
* `∇w ∗ Φ_r = Σᵢ qᵢ gᵢ` for `∇w = G q`, with `gᵢ(y) = ∫ Φ_{y,r} Wᵢ` (`columnAverage`), and
  `‖∇w‖²_{L²(Φ_{z,R})} = Σ qᵢqⱼ ∫ Φ_{z,R} Wᵢ·Wⱼ` (`gramEnergyAt`);
* since `∫ Φ_{z,T} = 1` and `gᵢ ∈ L²(Φ_{z,T})` (Jensen and the semigroup property), the infimum
  over `ξ` is attained at the mean, and equals the quadratic form
  `D(q) = Σ qᵢqⱼ ∫ Φ_{z,T} gᵢ·gⱼ - |Σ qᵢ ∫ Φ_{z,T} gᵢ|²` (`defectForm`), whose coefficients are
  measurable in the coefficient field;
* `X` is the supremum of `D` over `{q : gramEnergyAt ≤ 1}`, hence the supremum over a dense
  sequence of slopes in the open sublevel set, by continuity.
-/

open MeasureTheory Filter
open scoped Topology

noncomputable section

namespace QSH

open BaseExponent

variable {d : ℕ} {Λ : ℝ}

/-! ## The variance identity for a Gaussian average -/

section Variance

private theorem continuous_euclideanSq_defectMeas : Continuous (euclideanSq (d := d)) := by
  unfold euclideanSq dot
  fun_prop

/-- `|u - v|² = |u|² - 2 u·v + |v|²`. -/
private theorem euclideanSq_sub_eq_defectMeas (u v : Vec d) :
    euclideanSq (u - v) = euclideanSq u - 2 * dot u v + euclideanSq v := by
  simp only [euclideanSq, dot, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- `ξ·(c v) = c (v·ξ)`. -/
private theorem dot_smul_comm_defectMeas (ξ v : Vec d) (c : ℝ) : dot ξ (c • v) = c * dot v ξ := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **The variance identity**: for `T > 0` and `g ∈ L²(Φ_{z,T})`, with `m = ∫ Φ_{z,T} g`,
`∫ Φ_{z,T} |g - ξ|² = (∫ Φ_{z,T} |g|² - |m|²) + |m - ξ|²`. -/
private theorem integral_heatKernel_mul_euclideanSq_sub_eq_defectMeas (z : Vec d) {T : ℝ}
    (hT : 0 < T) {g : Vec d → Vec d} (hgm : AEStronglyMeasurable g volume)
    (hg : Integrable fun y => heatKernel z T y * euclideanSq (g y)) (ξ : Vec d) :
    ∫ y, heatKernel z T y * euclideanSq (g y - ξ) =
      ((∫ y, heatKernel z T y * euclideanSq (g y)) -
        euclideanSq (∫ y, heatKernel z T y • g y)) +
      euclideanSq ((∫ y, heatKernel z T y • g y) - ξ) := by
  have hm := integrable_heatKernel_smul_of_euclideanSq z hT hgm hg
  have hΦ := integrable_heatKernel z hT
  have hdot : Integrable fun y => dot ξ (heatKernel z T y • g y) := integrable_dot_left ξ hm
  have hpt : (fun y => heatKernel z T y * euclideanSq (g y - ξ)) =
      fun y => (heatKernel z T y * euclideanSq (g y) - 2 * dot ξ (heatKernel z T y • g y)) +
        heatKernel z T y * euclideanSq ξ := by
    funext y
    rw [euclideanSq_sub_eq_defectMeas, dot_smul_comm_defectMeas]
    ring
  have h1 : Integrable fun y =>
      heatKernel z T y * euclideanSq (g y) - 2 * dot ξ (heatKernel z T y • g y) :=
    hg.sub (hdot.const_mul 2)
  have h2 : Integrable fun y => heatKernel z T y * euclideanSq ξ := hΦ.mul_const _
  have h3 : Integrable fun y => 2 * dot ξ (heatKernel z T y • g y) := hdot.const_mul 2
  rw [hpt, integral_add h1 h2, integral_sub hg h3, integral_const_mul, integral_mul_const,
    integral_heatKernel z hT, one_mul, ← dot_integral ξ hm,
    euclideanSq_sub_eq_defectMeas (∫ y, heatKernel z T y • g y) ξ]
  have hc : dot ξ (∫ y, heatKernel z T y • g y) = dot (∫ y, heatKernel z T y • g y) ξ := by
    simp only [dot]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hc]
  ring

/-- **The infimum over `ξ` is the variance**: for `T > 0` and `g ∈ L²(Φ_{z,T})`,
`inf_ξ ∫ Φ_{z,T} |g - ξ|² = ∫ Φ_{z,T} |g|² - |∫ Φ_{z,T} g|²`, attained at the mean. -/
private theorem sInf_integral_heatKernel_mul_sub_eq_defectMeas (z : Vec d) {T : ℝ} (hT : 0 < T)
    {g : Vec d → Vec d} (hgm : AEStronglyMeasurable g volume)
    (hg : Integrable fun y => heatKernel z T y * euclideanSq (g y)) :
    sInf (Set.range fun ξ : Vec d => ∫ y, heatKernel z T y * euclideanNorm (g y - ξ) ^ 2) =
      (∫ y, heatKernel z T y * euclideanSq (g y)) -
        euclideanSq (∫ y, heatKernel z T y • g y) := by
  simp only [euclideanNorm_sq]
  have hval := integral_heatKernel_mul_euclideanSq_sub_eq_defectMeas z hT hgm hg
  have hlow : ∀ ξ : Vec d, (∫ y, heatKernel z T y * euclideanSq (g y)) -
      euclideanSq (∫ y, heatKernel z T y • g y) ≤
        ∫ y, heatKernel z T y * euclideanSq (g y - ξ) := fun ξ => by
    rw [hval]
    exact le_add_of_nonneg_right (euclideanSq_nonneg _)
  have hmin : (∫ y, heatKernel z T y * euclideanSq (g y - ∫ y, heatKernel z T y • g y)) =
      (∫ y, heatKernel z T y * euclideanSq (g y)) -
        euclideanSq (∫ y, heatKernel z T y • g y) := by
    rw [hval, sub_self]
    simp [euclideanSq, dot]
  have hlb : ∀ e ∈ Set.range fun ξ : Vec d => ∫ y, heatKernel z T y * euclideanSq (g y - ξ),
      (∫ y, heatKernel z T y * euclideanSq (g y)) -
        euclideanSq (∫ y, heatKernel z T y • g y) ≤ e := by
    rintro _ ⟨ξ, rfl⟩
    exact hlow ξ
  exact le_antisymm (csInf_le ⟨_, hlb⟩ ⟨∫ y, heatKernel z T y • g y, hmin⟩)
    (le_csInf (Set.range_nonempty _) hlb)

/-- `Φ_{z,T} u·v` is integrable when `Φ_{z,T} |u|²` and `Φ_{z,T} |v|²` are. -/
private theorem integrable_heatKernel_mul_dot_defectMeas (z : Vec d) {T : ℝ} (hT : 0 < T)
    {u v : Vec d → Vec d} (hum : AEMeasurable u volume) (hvm : AEMeasurable v volume)
    (hu : Integrable fun y => heatKernel z T y * euclideanSq (u y))
    (hv : Integrable fun y => heatKernel z T y * euclideanSq (v y)) :
    Integrable fun y => heatKernel z T y * dot (u y) (v y) := by
  refine Integrable.mono' ((hu.add hv).div_const 2)
    (((integrable_heatKernel z hT).aestronglyMeasurable.aemeasurable.mul
      (aemeasurable_dot hum hvm)).aestronglyMeasurable) (Eventually.of_forall fun y => ?_)
  have hk := heatKernel_nonneg z T y
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hk]
  have h1 := abs_dot_le (u y) (v y)
  have h2 := euclideanNorm_sq (u y)
  have h3 := euclideanNorm_sq (v y)
  have h4 := euclideanNorm_nonneg (u y)
  have h5 := euclideanNorm_nonneg (v y)
  change heatKernel z T y * |dot (u y) (v y)| ≤
    (heatKernel z T y * euclideanSq (u y) + heatKernel z T y * euclideanSq (v y)) / 2
  have h6 : |dot (u y) (v y)| ≤ (euclideanSq (u y) + euclideanSq (v y)) / 2 := by
    rw [← h2, ← h3]
    nlinarith [sq_nonneg (euclideanNorm (u y) - euclideanNorm (v y))]
  calc heatKernel z T y * |dot (u y) (v y)|
      ≤ heatKernel z T y * ((euclideanSq (u y) + euclideanSq (v y)) / 2) :=
        mul_le_mul_of_nonneg_left h6 hk
    _ = _ := by ring

/-- `|Σᵢ qᵢ vᵢ|² = Σᵢ Σⱼ qᵢ qⱼ vᵢ·vⱼ`. -/
private theorem euclideanSq_sum_smul_defectMeas (q : Vec d) (v : Fin d → Vec d) :
    euclideanSq (∑ i, q i • v i) = ∑ i, ∑ j, q i * q j * dot (v i) (v j) := by
  simp only [euclideanSq, dot, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact Finset.sum_congr rfl fun k _ => by ring

end Variance

/-! ## The quadratic form of the defect of a slope -/

section Form

variable {P : Measure (CoefficientField d Λ)} (S : HomogenizationData P) (z : Vec d) (T r : ℝ)

/-- `∫ Φ_{z,T} gᵢ·gⱼ`, `gᵢ(y) = ∫ Φ_{y,r} Wᵢ`. -/
private def smoothedGram (a : CoefficientField d Λ) (i j : Fin d) : ℝ :=
  ∫ y, heatKernel z T y * dot (columnAverage S y r a i) (columnAverage S y r a j)

/-- `∫ Φ_{z,T} gᵢ`, `gᵢ(y) = ∫ Φ_{y,r} Wᵢ`. -/
private def smoothedMean (a : CoefficientField d Λ) (i : Fin d) : Vec d :=
  ∫ y, heatKernel z T y • columnAverage S y r a i

/-- The defect of the slope `q`: `D(q) = Σ qᵢqⱼ ∫ Φ_{z,T} gᵢ·gⱼ - |Σ qᵢ ∫ Φ_{z,T} gᵢ|²`, the
variance of `Σ qᵢ gᵢ` under `Φ_{z,T}`. -/
private def defectForm (a : CoefficientField d Λ) (q : Vec d) : ℝ :=
  (∑ i, ∑ j, q i * q j * smoothedGram S z T r a i j) -
    euclideanSq (∑ i, q i • smoothedMean S z T r a i)

/-- `y ↦ gᵢ(y)` jointly with the coefficient field. -/
private theorem measurable_columnAverage_swap (i : Fin d) :
    Measurable fun p : CoefficientField d Λ × Vec d => columnAverage S p.2 r p.1 i :=
  measurable_columnAverage_uncurry S r i

private theorem measurable_smoothedGram (i j : Fin d) :
    Measurable fun a : CoefficientField d Λ => smoothedGram S z T r a i j := by
  have hi := measurable_columnAverage_swap S r i
  have hj := measurable_columnAverage_swap S r j
  have hdot : Measurable fun p : CoefficientField d Λ × Vec d =>
      dot (columnAverage S p.2 r p.1 i) (columnAverage S p.2 r p.1 j) := by
    simp only [dot]
    exact Finset.measurable_fun_sum _ fun k _ =>
      (measurable_pi_iff.mp hi k).mul (measurable_pi_iff.mp hj k)
  have hF : Measurable fun p : CoefficientField d Λ × Vec d =>
      heatKernel z T p.2 * dot (columnAverage S p.2 r p.1 i) (columnAverage S p.2 r p.1 j) :=
    ((measurable_heatKernel z T).comp measurable_snd).mul hdot
  exact (hF.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure (Vec d)))).measurable

private theorem measurable_smoothedMean (i : Fin d) :
    Measurable fun a : CoefficientField d Λ => smoothedMean S z T r a i := by
  have hF : Measurable fun p : CoefficientField d Λ × Vec d =>
      heatKernel z T p.2 • columnAverage S p.2 r p.1 i :=
    ((measurable_heatKernel z T).comp measurable_snd).smul (measurable_columnAverage_swap S r i)
  exact (hF.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure (Vec d)))).measurable

private theorem measurable_defectForm (q : Vec d) :
    Measurable fun a : CoefficientField d Λ => defectForm S z T r a q := by
  unfold defectForm
  refine (Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ =>
    (measurable_smoothedGram S z T r i j).const_mul _).sub ?_
  exact continuous_euclideanSq_defectMeas.measurable.comp
    (Finset.measurable_fun_sum _ fun i _ => (measurable_smoothedMean S z T r i).const_smul (q i))

private theorem continuous_defectForm (a : CoefficientField d Λ) :
    Continuous (defectForm S z T r a) := by
  unfold defectForm
  refine Continuous.sub (by fun_prop) (continuous_euclideanSq_defectMeas.comp ?_)
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const

private theorem defectForm_zero (a : CoefficientField d Λ) : defectForm S z T r a 0 = 0 := by
  simp [defectForm, euclideanSq, dot]

end Form

/-! ## The defect on the event of (4.12) -/

section Event

variable {P : Measure (CoefficientField d Λ)} (S : HomogenizationData P) {a : CoefficientField d Λ}
  (z : Vec d) {R r : ℝ}

/-- `y ↦ gᵢ(y) = ∫ Φ_{y,r} Wᵢ` is measurable. -/
private theorem aemeasurable_columnAverage_defectMeas (r : ℝ) (i : Fin d) :
    AEMeasurable (fun y => columnAverage S y r a i) volume :=
  ((measurable_columnAverage_swap S r i).comp measurable_prodMk_left).aemeasurable

/-- On the event of finite Gaussian energy, `gᵢ ∈ L²(Φ_{z,T})` for `T = √(R² - r²)`, `0 < r < R`
(Jensen and the semigroup property). -/
private theorem integrable_heatKernel_mul_euclideanSq_columnAverage (hr : 0 < r) (hrR : r < R)
    (hint : ∀ (i : Fin d) (x : Vec d) (ρ : ℝ), 0 < ρ → Integrable (fun y => heatKernel x ρ y *
      euclideanSq (unitVector i + (S.corrector (unitVector i)).grad a y))) (i : Fin d) :
    Integrable fun y => heatKernel z (Real.sqrt (R ^ 2 - r ^ 2)) y *
      euclideanSq (columnAverage S y r a i) := by
  have h : 0 < R ^ 2 - r ^ 2 := by nlinarith
  have hT : 0 < Real.sqrt (R ^ 2 - r ^ 2) := Real.sqrt_pos.mpr h
  have hRTr : R ^ 2 = Real.sqrt (R ^ 2 - r ^ 2) ^ 2 + r ^ 2 := by
    rw [Real.sq_sqrt h.le]
    ring
  have hj := integrable_heatKernel_mul_euclideanSq_smoothed_sub z hr hT (hr.trans hrR) hRTr
    (f := correctedCoordinate S a i)
    (aemeasurable_correctedCoordinate S (a := a) i).aestronglyMeasurable
    (hint i z R (hr.trans hrR)) 0
  simp only [sub_zero] at hj
  exact hj

variable {z}

/-- On the event of (4.12) with finite Gaussian energy, the defect of an element `w` of `A₁` with
`∇w = G q` is the quadratic form `D(q)`. -/
private theorem sInf_eq_defectForm (hr : 0 < r) (hrR : r < R)
    (hint : ∀ (i : Fin d) (x : Vec d) (ρ : ℝ), 0 < ρ → Integrable (fun y => heatKernel x ρ y *
      euclideanSq (unitVector i + (S.corrector (unitVector i)).grad a y)))
    (w : HarmonicA1 a) (q : Vec d) (hw : w.grad =ᵐ[volume] correctedField S a q) :
    sInf (Set.range fun ξ : Vec d =>
      ∫ y, heatKernel z (Real.sqrt (R ^ 2 - r ^ 2)) y *
        euclideanNorm ((∫ x, heatKernel y r x • w.grad x) - ξ) ^ 2) =
      defectForm S z (Real.sqrt (R ^ 2 - r ^ 2)) r a q := by
  set T := Real.sqrt (R ^ 2 - r ^ 2) with hTdef
  have hT : 0 < T := Real.sqrt_pos.mpr (by nlinarith)
  set g : Fin d → Vec d → Vec d := fun i y => columnAverage S y r a i with hg
  have hsm : ∀ y, (∫ x, heatKernel y r x • w.grad x) = ∑ i, q i • g i y := by
    intro y
    have hae : (fun x => heatKernel y r x • w.grad x) =ᵐ[volume]
        fun x => heatKernel y r x • correctedField S a q x :=
      hw.mono fun x hx => by simp only [hx]
    rw [integral_congr_ae hae]
    exact integral_heatKernel_smul_correctedField S y hr (fun i => hint i y r hr) q
  have hgm : ∀ i, AEMeasurable (g i) volume := fun i =>
    aemeasurable_columnAverage_defectMeas S r i
  have hg2 : ∀ i, Integrable fun y => heatKernel z T y * euclideanSq (g i y) := fun i =>
    integrable_heatKernel_mul_euclideanSq_columnAverage S z hr hrR hint i
  have hdot : ∀ i j, Integrable fun y => heatKernel z T y * dot (g i y) (g j y) := fun i j =>
    integrable_heatKernel_mul_dot_defectMeas z hT (hgm i) (hgm j) (hg2 i) (hg2 j)
  have hqm : AEMeasurable (fun y => ∑ i, q i • g i y) volume :=
    Finset.aemeasurable_fun_sum _ fun i _ => (hgm i).const_smul (q i)
  have hij : ∀ i j, Integrable fun y => q i * q j * (heatKernel z T y * dot (g i y) (g j y)) :=
    fun i j => (hdot i j).const_mul _
  have hpt : (fun y => heatKernel z T y * euclideanSq (∑ i, q i • g i y)) =
      fun y => ∑ i, ∑ j, q i * q j * (heatKernel z T y * dot (g i y) (g j y)) := by
    funext y
    rw [euclideanSq_sum_smul_defectMeas, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hq2 : Integrable fun y => heatKernel z T y * euclideanSq (∑ i, q i • g i y) := by
    rw [hpt]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hij i j
  have hE : (∫ y, heatKernel z T y * euclideanSq (∑ i, q i • g i y)) =
      ∑ i, ∑ j, q i * q j * smoothedGram S z T r a i j := by
    rw [hpt, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hij i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hij i j]
    exact Finset.sum_congr rfl fun j _ => by rw [integral_const_mul]; rfl
  have hsi : ∀ i, Integrable fun y => q i • (heatKernel z T y • g i y) := fun i =>
    (integrable_heatKernel_smul_of_euclideanSq z hT (hgm i).aestronglyMeasurable (hg2 i)).smul
      (q i)
  have hM : (∫ y, heatKernel z T y • ∑ i, q i • g i y) = ∑ i, q i • smoothedMean S z T r a i := by
    have heq : (fun y => heatKernel z T y • ∑ i, q i • g i y) =
        fun y => ∑ i, q i • (heatKernel z T y • g i y) := by
      funext y
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
    rw [heq, integral_finsetSum _ fun i _ => hsi i]
    exact Finset.sum_congr rfl fun i _ => integral_smul _ _
  have key := sInf_integral_heatKernel_mul_sub_eq_defectMeas z hT hqm.aestronglyMeasurable hq2
  simp only [hsm]
  rw [key, hE, hM]
  rfl

/-- On the event of (4.12) with finite Gaussian energy, the set of the supremum defining `X` is
the image of `{q : gramEnergyAt ≤ 1}` under `D`. -/
private theorem smoothingDefect_set_eq_image (hr : 0 < r) (hrR : r < R)
    (hint : ∀ (i : Fin d) (x : Vec d) (ρ : ℝ), 0 < ρ → Integrable (fun y => heatKernel x ρ y *
      euclideanSq (unitVector i + (S.corrector (unitVector i)).grad a y)))
    (hcorr : GradientsOfA1AreCorrected S a) :
    {e : ℝ | ∃ w : HarmonicA1 a,
      Integrable (fun x => heatKernel z R x * euclideanNorm (w.grad x) ^ 2) ∧
      Real.sqrt (∫ x, heatKernel z R x * euclideanNorm (w.grad x) ^ 2) ≤ 1 ∧
      e = sInf (Set.range fun ξ : Vec d =>
        ∫ y, heatKernel z (Real.sqrt (R ^ 2 - r ^ 2)) y *
          euclideanNorm ((∫ x, heatKernel y r x • w.grad x) - ξ) ^ 2)} =
      defectForm S z (Real.sqrt (R ^ 2 - r ^ 2)) r a '' {q | gramEnergyAt S z R a q ≤ 1} := by
  have hR : 0 < R := hr.trans hrR
  have hintR : ∀ i : Fin d, Integrable (fun x => heatKernel z R x *
      euclideanSq (unitVector i + (S.corrector (unitVector i)).grad a x)) := fun i =>
    hint i z R hR
  have hen : ∀ (w : HarmonicA1 a) (q : Vec d), w.grad =ᵐ[volume] correctedField S a q →
      (fun x => heatKernel z R x * euclideanNorm (w.grad x) ^ 2) =ᵐ[volume]
        fun x => heatKernel z R x * euclideanSq (correctedField S a q x) := fun w q hq =>
    hq.mono fun x hx => by simp only; rw [hx, euclideanNorm_sq]
  ext e
  constructor
  · rintro ⟨w, -, hwnorm, rfl⟩
    obtain ⟨q, hq⟩ := hcorr.1 w
    refine ⟨q, ?_, (sInf_eq_defectForm S hr hrR hint w q hq).symm⟩
    show gramEnergyAt S z R a q ≤ 1
    rw [← integral_heatKernel_mul_euclideanSq_correctedField S z hR hintR q,
      ← integral_congr_ae (hen w q hq)]
    exact Real.sqrt_le_one.mp hwnorm
  · rintro ⟨q, hqK, rfl⟩
    obtain ⟨w, hw⟩ := hcorr.2 q
    refine ⟨w, (integrable_heatKernel_mul_euclideanSq_correctedField S z hR hintR q).congr
      (hen w q hw).symm, ?_, (sInf_eq_defectForm S hr hrR hint w q hw).symm⟩
    rw [integral_congr_ae (hen w q hw), integral_heatKernel_mul_euclideanSq_correctedField
      S z hR hintR q]
    exact Real.sqrt_le_one.mpr hqK

end Event

/-! ## The supremum over a dense sequence of slopes -/

/-- The supremum of a continuous function `f` with `f 0 = 0` over the sublevel set `{E ≤ 1}` of a
continuous function `E`, homogeneous of degree two, is the supremum over a dense sequence in the
open sublevel set (each `ξ` with `E ξ ≤ 1` is the limit of `t ξ`, `t ↑ 1`, with `E (t ξ) < 1`). -/
private theorem sSup_image_eq_iSup_denseSeq_defectMeas {f E : Vec d → ℝ} (hfc : Continuous f)
    (hEc : Continuous E) (hf0 : f 0 = 0) (hEs : ∀ (t : ℝ) ξ, E (t • ξ) = t ^ 2 * E ξ) {B : ℝ}
    (hB : ∀ ξ, E ξ ≤ 1 → f ξ ≤ B) :
    sSup (f '' {ξ | E ξ ≤ 1}) =
      ⨆ n : ℕ, if E (TopologicalSpace.denseSeq (Vec d) n) < 1 then
        f (TopologicalSpace.denseSeq (Vec d) n) else 0 := by
  set s := TopologicalSpace.denseSeq (Vec d) with hs
  have hE0 : E 0 = 0 := by simpa using hEs 0 0
  have hB0 : 0 ≤ B := hf0 ▸ hB 0 (by rw [hE0]; norm_num)
  have hgB : ∀ n, (if E (s n) < 1 then f (s n) else 0) ≤ B := fun n => by
    split_ifs with h
    · exact hB _ h.le
    · exact hB0
  have bddImg : BddAbove (f '' {ξ | E ξ ≤ 1}) := ⟨B, by rintro _ ⟨ξ, hξ, rfl⟩; exact hB ξ hξ⟩
  have bddRng : BddAbove (Set.range fun n => if E (s n) < 1 then f (s n) else 0) :=
    ⟨B, by rintro _ ⟨n, rfl⟩; exact hgB n⟩
  have mem0 : (0 : ℝ) ∈ f '' {ξ | E ξ ≤ 1} := ⟨0, by simp [hE0], hf0⟩
  refine le_antisymm (csSup_le ⟨0, mem0⟩ ?_) (ciSup_le fun n => ?_)
  · rintro _ ⟨ξ, hξ, rfl⟩
    refine le_of_forall_pos_lt_add fun δ hδ => ?_
    -- `t ξ` with `t < 1` close to `1`
    have hcont : Continuous fun t : ℝ => f (t • ξ) := hfc.comp (continuous_id.smul continuous_const)
    have hnhds : {t : ℝ | f ξ - δ < f (t • ξ)} ∈ 𝓝 (1 : ℝ) := by
      refine hcont.continuousAt.preimage_mem_nhds (Ioi_mem_nhds ?_)
      simp only [one_smul]
      linarith
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    set t : ℝ := 1 - min (ε / 2) (1 / 2) with ht
    have hm0 : 0 < min (ε / 2) (1 / 2) := lt_min (by linarith) (by norm_num)
    have hm1 : min (ε / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
    have hm2 : min (ε / 2) (1 / 2) ≤ ε / 2 := min_le_left _ _
    have ht0 : 0 < t := by linarith
    have ht1 : t < 1 := by linarith
    have htb : t ∈ Metric.ball (1 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith
    have hft : f ξ - δ < f (t • ξ) := hball htb
    have hEt : E (t • ξ) < 1 := by
      rw [hEs]
      have ht2 : t ^ 2 < 1 := by nlinarith
      have hEξ : t ^ 2 * E ξ ≤ t ^ 2 * 1 := mul_le_mul_of_nonneg_left hξ (sq_nonneg t)
      linarith
    have hU : IsOpen ({η | E η < 1} ∩ {η | f ξ - δ < f η}) :=
      (isOpen_lt hEc continuous_const).inter (isOpen_lt continuous_const hfc)
    obtain ⟨n, hn1, hn2⟩ := (TopologicalSpace.denseRange_denseSeq (Vec d)).exists_mem_open hU
      ⟨t • ξ, hEt, hft⟩
    have hn1' : E (s n) < 1 := hn1
    have hg : (if E (s n) < 1 then f (s n) else 0) = f (s n) := by simp [hn1']
    have hle := le_ciSup bddRng n
    simp only [hg] at hle
    have h2 : f ξ - δ < f (s n) := hn2
    linarith
  · split_ifs with h
    · exact le_csSup bddImg ⟨s n, h.le, rfl⟩
    · exact le_csSup bddImg mem0

/-! ## Almost sure measurability of `X` -/

/-- **The quantity `X` of Lemma 4.15 is almost surely measurable**: for `0 < r < R`, on the event
of (4.12) where the gradients of `A₁` are the corrected fields of finite Gaussian energy,
`X = sup_{w ∈ A₁(Φ_{z,R})} inf_ξ ‖∇w ∗ Φ_r - ξ‖²_{L²(Φ_{z,T})}` is the supremum, over a dense
sequence of slopes `q` with `∫ Φ_{z,R} |G q|² < 1`, of the variance
`Σ qᵢqⱼ ∫ Φ_{z,T} gᵢ·gⱼ - |Σ qᵢ ∫ Φ_{z,T} gᵢ|²` of `Σ qᵢ gᵢ`, `gᵢ(y) = ∫ Φ_{y,r} (eᵢ + ∇φ_{eᵢ})`,
whose coefficients are measurable in the coefficient field. -/
theorem aemeasurable_smoothingDefect {P : Measure (CoefficientField d Λ)}
    (S : HomogenizationData P) (hcorr : ∀ᵐ a ∂P, GradientsOfA1AreCorrected S a)
    (hen : HasGaussianCorrectorEnergy S) (z : Vec d) {R r : ℝ} (hr : 0 < r) (hrR : r < R) :
    AEMeasurable (fun a => smoothingDefect a z R r) P := by
  set s := TopologicalSpace.denseSeq (Vec d) with hs
  set T := Real.sqrt (R ^ 2 - r ^ 2) with hT
  refine (AEMeasurable.iSup (ι := ℕ) (f := fun n a => if gramEnergyAt S z R a (s n) < 1 then
      defectForm S z T r a (s n) else 0) fun n => ?_).congr ?_
  · exact (Measurable.ite (measurableSet_lt (measurable_gramEnergyAt S z R _) measurable_const)
      (measurable_defectForm S z T r _) measurable_const).aemeasurable
  filter_upwards [hcorr, hen] with a h1 h2
  have hset := smoothingDefect_set_eq_image S (z := z) hr hrR h2 h1
  have hbdd := bddAbove_smoothingDefect_set a z hr hrR
  rw [hset] at hbdd
  have hB : ∀ q, gramEnergyAt S z R a q ≤ 1 → defectForm S z T r a q ≤ smoothingDefect a z R r := by
    intro q hq
    unfold smoothingDefect
    rw [hset]
    exact le_csSup hbdd ⟨q, hq, rfl⟩
  have heq : smoothingDefect a z R r = sSup (defectForm S z T r a '' {q | gramEnergyAt S z R a q ≤ 1}) := by
    unfold smoothingDefect
    rw [hset]
  rw [heq]
  exact (sSup_image_eq_iSup_denseSeq_defectMeas (continuous_defectForm S z T r a)
    (continuous_gramEnergyAt S z R a) (defectForm_zero S z T r a) (gramEnergyAt_smul S z R a)
    hB).symm

end QSH
