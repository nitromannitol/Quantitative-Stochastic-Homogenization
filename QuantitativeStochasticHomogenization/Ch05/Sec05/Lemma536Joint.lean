import QuantitativeStochasticHomogenization.Ch04.Sec03.CommutatorJointMeasurable
import QuantitativeStochasticHomogenization.Ch05.Sec03.CoarseFluxDefectMeasurability
import QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem41Polarization

/-!
# Lemma 5.36: the statement's objects and jointly measurable versions of `b_r(x)`, `H_r(x)`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 5.5, Lemma 5.36, (5.129)–(5.130), in the corrected form of the ruling on Chapter 5.

The objects of the statement: the pairing of (5.130) (`lemma536Pairing`), the decay (5.129) for
`|x| ≥ 1` (`DecaysAtInfinity`) and the exponent `κ(s, d)` (`lemma536Kappa`).

Lemma A.4 integrates `x ↦ ‖e + ∇φ_e‖_{L²(Φ_{x,r})} H_r(x)` against `|∇ψ|`; it needs a version of
`H_r(x)` (the flux defect of (5.64), `coarseFluxDefect`) that is jointly measurable in the
coefficient field and the centre. On the event where the gradients of `A₁` are the corrected
fields `G ξ = ∑ᵢ ξᵢ Wᵢ`, `Wᵢ = eᵢ + ∇φ_{eᵢ}`, with finite Gaussian energy:

* `J₁(Φ_{x,r}, p, q)` is the supremum over `ξ` of the quadratic polynomial
  `-½ ∑ ξᵢξⱼ ∫ Φ Wᵢ·aWⱼ - p·∑ ξᵢ ∫ Φ aWᵢ + q·∑ ξᵢ ∫ Φ Wᵢ` (`j1Poly`), hence of its values on a
  dense sequence (`J1Heat_eq_j1HeatVersion`); the coefficients are jointly measurable, with the
  jointly measurable version `coefficientVersion` of `a`;
* so `b_r(x)` and the flux defect agree, for every centre, with the jointly measurable
  `coarsenedCoefficientVersion` and `coarseFluxDefectVersion`.
-/

open MeasureTheory Filter
open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

open BaseExponent

/-! ## The objects of the statement -/

/-- The left side of (5.130): `∫ ∇ψ(x)·(ā + b_r(x))[e + ∇(φ_e ∗ Φ_r)(x)] dx`. Almost surely
`∇(φ_e ∗ Φ_r)(x) = ∫ Φ_{x,r} ∇φ_e` (`HeatCalculusData.gradient_heatAverage`). -/
def lemma536Pairing {P : Measure (CoefficientField d Λ)} (S : HomogenizationData P) (e : Vec d)
    (r : ℝ) (ψ : Vec d → ℝ) (a : CoefficientField d Λ) : ℝ :=
  ∫ x, dot (gradient ψ x)
    ((S.homogenized + coarsenedCoefficient a S.homogenized x r).mulVec
      (e + gradient (fun x' => ∫ y, heatKernel x' r y * (S.corrector e).potential a y) x))

/-- The decay of (5.129) away from the origin: `|x|^d |ψ(x)| + |x|^{d+1} |∇ψ(x)| ≤ K` for `|x| ≥ 1`.
It is used only in (5.133) (the cut-off `χ(·/R)` and the tails `|x| > 2R`); the constant `K` does
not enter the bound. -/
def DecaysAtInfinity (ψ : Vec d → ℝ) (K : ℝ) : Prop :=
  ∀ x : Vec d, 1 ≤ euclideanNorm x →
    euclideanNorm x ^ d * |ψ x| + euclideanNorm x ^ (d + 1) * euclideanNorm (gradient ψ x) ≤ K

/-- The exponent `κ(s, d) = min(d/2, d(2 - s)/(4s))` of Lemma 5.36. -/
def lemma536Kappa (d : ℕ) (s : ℝ) : ℝ := min ((d : ℝ) / 2) ((d : ℝ) * (2 - s) / (4 * s))


/-! ## The quadratic polynomial of `J₁` on the corrected fields -/

section Poly

variable {P : Measure (CoefficientField d Λ)} (S : HomogenizationData P)

/-- `∫ Φ_{z,r} Wᵢ·ã Wⱼ`, with the jointly measurable version `ã` of the coefficients. -/
def columnFluxGram (z : Vec d) (r : ℝ) (a : CoefficientField d Λ) (i j : Fin d) : ℝ :=
  ∫ x, heatKernel z r x *
    dot (correctedCoordinate S a i x)
      ((coefficientVersion a x).mulVec (correctedCoordinate S a j x))

/-- The value `-½ ∑ ξᵢξⱼ ∫ Φ Wᵢ·aWⱼ - p·∑ ξᵢ ∫ Φ aWᵢ + q·∑ ξᵢ ∫ Φ Wᵢ` of the functional of (4.8)
at the corrected field `G ξ`. -/
def j1Poly (z : Vec d) (r : ℝ) (a : CoefficientField d Λ) (p q ξ : Vec d) : ℝ :=
  -(1 / 2 : ℝ) * ∑ i, ∑ j, ξ i * ξ j * columnFluxGram S z r a i j -
    dot p (∑ i, ξ i • columnFlux S z r a i) + dot q (∑ i, ξ i • columnAverage S z r a i)

theorem measurable_dot_const_left {α : Type*} [MeasurableSpace α] (p : Vec d) {v : α → Vec d}
    (hv : Measurable v) : Measurable fun w => dot p (v w) := by
  unfold dot
  exact Finset.measurable_fun_sum _ fun k _ => measurable_const.mul (measurable_pi_iff.mp hv k)

theorem measurable_columnFluxGram_uncurry (r : ℝ) (i j : Fin d) :
    Measurable fun w : CoefficientField d Λ × Vec d => columnFluxGram S w.2 r w.1 i j := by
  have hc : Measurable fun q : (CoefficientField d Λ × Vec d) × Vec d => (q.1.1, q.2) :=
    measurable_fst.fst.prodMk measurable_snd
  have hi := (measurable_correctedCoordinate_uncurry S i).comp hc
  have hj := (measurable_correctedCoordinate_uncurry S j).comp hc
  have haj := measurable_mulVec_uncurry (measurable_coefficientVersion.comp hc) hj
  have hdot : Measurable fun q : (CoefficientField d Λ × Vec d) × Vec d =>
      dot (correctedCoordinate S q.1.1 i q.2)
        ((coefficientVersion q.1.1 q.2).mulVec (correctedCoordinate S q.1.1 j q.2)) := by
    simp only [dot]
    exact Finset.measurable_fun_sum _ fun k _ =>
      (measurable_pi_iff.mp hi k).mul (measurable_pi_iff.mp haj k)
  have hK : Measurable fun q : (CoefficientField d Λ × Vec d) × Vec d => heatKernel q.1.2 r q.2 :=
    (measurable_heatKernel_center_radius (d := d)).comp
      ((measurable_fst.snd.prodMk measurable_const).prodMk measurable_snd)
  exact ((hK.mul hdot).stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure (Vec d)))).measurable

theorem measurable_j1Poly_uncurry (r : ℝ) (p q ξ : Vec d) :
    Measurable fun w : CoefficientField d Λ × Vec d => j1Poly S w.2 r w.1 p q ξ := by
  unfold j1Poly
  have h1 : Measurable fun w : CoefficientField d Λ × Vec d =>
      ∑ i, ∑ j, ξ i * ξ j * columnFluxGram S w.2 r w.1 i j :=
    Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ =>
      (measurable_columnFluxGram_uncurry S r i j).const_mul _
  have h2 : Measurable fun w : CoefficientField d Λ × Vec d =>
      ∑ i, ξ i • columnFlux S w.2 r w.1 i :=
    Finset.measurable_fun_sum _ fun i _ => by
      have h := (measurable_columnFlux_uncurry S r i).const_smul (ξ i)
      exact h
  have h3 : Measurable fun w : CoefficientField d Λ × Vec d =>
      ∑ i, ξ i • columnAverage S w.2 r w.1 i :=
    Finset.measurable_fun_sum _ fun i _ => by
      have h := (measurable_columnAverage_uncurry S r i).const_smul (ξ i)
      exact h
  exact ((h1.const_mul _).sub (measurable_dot_const_left p h2)).add (measurable_dot_const_left q h3)

theorem continuous_j1Poly (z : Vec d) (r : ℝ) (a : CoefficientField d Λ) (p q : Vec d) :
    Continuous fun ξ => j1Poly S z r a p q ξ := by
  unfold j1Poly dot
  fun_prop

end Poly

theorem integrable_dot_const_left {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (p : Vec d) {F : X → Vec d} (hF : Integrable F μ) : Integrable (fun x => dot p (F x)) μ := by
  unfold dot
  exact integrable_finsetSum _ fun k _ => (integrable_pi_iff.mp hF k).const_mul (p k)

/-! ## `J₁` on the event of (4.12) -/

section GoodEvent

variable {P : Measure (CoefficientField d Λ)} (S : HomogenizationData P) (z : Vec d) {r : ℝ}
  (hr : 0 < r) {a : CoefficientField d Λ}
  (hint : ∀ i : Fin d, Integrable (fun x => heatKernel z r x *
    euclideanSq (unitVector i + (S.corrector (unitVector i)).grad a x)))

omit hr hint in
theorem dot_correctedField_mulVec (M : Vec d → Mat d) (ξ x : Vec d) :
    dot (correctedField S a ξ x) ((M x).mulVec (correctedField S a ξ x)) =
      ∑ i, ∑ j, ξ i * ξ j *
        dot (correctedCoordinate S a i x) ((M x).mulVec (correctedCoordinate S a j x)) := by
  change dotProduct (∑ i, ξ i • correctedCoordinate S a i x)
      ((M x).mulVec (∑ j, ξ j • correctedCoordinate S a j x)) = ∑ i, ∑ j, ξ i * ξ j *
        dotProduct (correctedCoordinate S a i x) ((M x).mulVec (correctedCoordinate S a j x))
  rw [Matrix.mulVec_sum, sum_dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dotProduct_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

include hr hint in
theorem integrable_heatKernel_mul_dot_flux_correctedCoordinate (i j : Fin d) :
    Integrable (fun x => heatKernel z r x *
      dot (correctedCoordinate S a i x) ((a x).mulVec (correctedCoordinate S a j x))) := by
  have hmi := aemeasurable_correctedCoordinate S (a := a) i
  have hmj := aemeasurable_mulVec a (aemeasurable_correctedCoordinate S (a := a) j)
  have hj2 := integrable_mask_mul_euclideanSq_mulVec a (heatKernel_nonneg z r)
    (integrable_heatKernel z hr) (aemeasurable_correctedCoordinate S (a := a) j) (hint j)
  refine Integrable.mono' (((hint i).add hj2).div_const 2)
    (((integrable_heatKernel z hr).aestronglyMeasurable.aemeasurable.mul
      (aemeasurable_dot hmi hmj)).aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
  have hk := heatKernel_nonneg z r x
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hk]
  set u := correctedCoordinate S a i x
  set v := (a x).mulVec (correctedCoordinate S a j x)
  have h1 := abs_dot_le u v
  have h2 := euclideanNorm_sq u
  have h3 := euclideanNorm_sq v
  have h4 := euclideanNorm_nonneg u
  have h5 := euclideanNorm_nonneg v
  change heatKernel z r x * |dot u v| ≤
    (heatKernel z r x * euclideanSq u + heatKernel z r x * euclideanSq v) / 2
  have h6 : |dot u v| ≤ (euclideanSq u + euclideanSq v) / 2 := by
    rw [← h2, ← h3]
    nlinarith [sq_nonneg (euclideanNorm u - euclideanNorm v)]
  calc heatKernel z r x * |dot u v| ≤ heatKernel z r x * ((euclideanSq u + euclideanSq v) / 2) :=
        mul_le_mul_of_nonneg_left h6 hk
    _ = _ := by ring

omit hr hint in
theorem integral_heatKernel_mul_dot_flux_eq_columnFluxGram (i j : Fin d) :
    ∫ x, heatKernel z r x *
      dot (correctedCoordinate S a i x) ((a x).mulVec (correctedCoordinate S a j x)) =
      columnFluxGram S z r a i j := by
  unfold columnFluxGram
  refine integral_congr_ae ?_
  filter_upwards [ae_coefficientVersion_eq a] with x hx
  show _ = heatKernel z r x *
    dot (correctedCoordinate S a i x)
      ((coefficientVersion a x).mulVec (correctedCoordinate S a j x))
  rw [hx]

include hr hint in
/-- **The functional of (4.8) at `G ξ` is the polynomial `j1Poly`.** -/
theorem j1Functional_correctedField (p q ξ : Vec d) :
    j1Functional a (heatKernel z r) p q (correctedField S a ξ) = j1Poly S z r a p q ξ := by
  have hΦ0 := heatKernel_nonneg z r
  have hΦ := integrable_heatKernel z hr
  have hm : AEMeasurable (correctedField S a ξ) volume :=
    (measurable_correctedField_apply S a ξ).aemeasurable
  have hG2 := integrable_heatKernel_mul_euclideanSq_correctedField S z hr hint ξ
  have hGi : Integrable (fun x => heatKernel z r x • correctedField S a ξ x) :=
    integrable_mask_smul hΦ0 hΦ hm hG2
  have hFi : Integrable (fun x => heatKernel z r x • (a x).mulVec (correctedField S a ξ x)) :=
    integrable_mask_smul hΦ0 hΦ (aemeasurable_mulVec a hm)
      (integrable_mask_mul_euclideanSq_mulVec a hΦ0 hΦ hm hG2)
  have hQi : ∀ i j, Integrable (fun x => ξ i * ξ j * (heatKernel z r x *
      dot (correctedCoordinate S a i x) ((a x).mulVec (correctedCoordinate S a j x)))) :=
    fun i j => (integrable_heatKernel_mul_dot_flux_correctedCoordinate S z hr hint i j).const_mul _
  have hQ : Integrable (fun x => ∑ i, ∑ j, ξ i * ξ j * (heatKernel z r x *
      dot (correctedCoordinate S a i x) ((a x).mulVec (correctedCoordinate S a j x)))) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hQi i j
  have hpt : (fun x => heatKernel z r x * (-(1 / 2 : ℝ) *
      dot (correctedField S a ξ x) ((a x).mulVec (correctedField S a ξ x)) -
      dot p ((a x).mulVec (correctedField S a ξ x)) + dot q (correctedField S a ξ x))) =
      fun x => -(1 / 2 : ℝ) * (∑ i, ∑ j, ξ i * ξ j * (heatKernel z r x *
        dot (correctedCoordinate S a i x) ((a x).mulVec (correctedCoordinate S a j x)))) -
        dot p (heatKernel z r x • (a x).mulVec (correctedField S a ξ x)) +
        dot q (heatKernel z r x • correctedField S a ξ x) := by
    funext x
    rw [dot_smul_right_vec, dot_smul_right_vec, dot_correctedField_mulVec S (fun y => a y)]
    have e : heatKernel z r x * ∑ i, ∑ j, ξ i * ξ j *
        dot (correctedCoordinate S a i x) ((a x).mulVec (correctedCoordinate S a j x)) =
        ∑ i, ∑ j, ξ i * ξ j * (heatKernel z r x *
          dot (correctedCoordinate S a i x) ((a x).mulVec (correctedCoordinate S a j x))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [← e]
    ring
  have h1 : Integrable (fun x => -(1 / 2 : ℝ) * (∑ i, ∑ j, ξ i * ξ j * (heatKernel z r x *
      dot (correctedCoordinate S a i x) ((a x).mulVec (correctedCoordinate S a j x))))) :=
    hQ.const_mul _
  have h2 : Integrable
      (fun x => dot p (heatKernel z r x • (a x).mulVec (correctedField S a ξ x))) :=
    integrable_dot_const_left p hFi
  have h3 : Integrable (fun x => dot q (heatKernel z r x • correctedField S a ξ x)) :=
    integrable_dot_const_left q hGi
  have h12 : Integrable (fun x => -(1 / 2 : ℝ) * (∑ i, ∑ j, ξ i * ξ j * (heatKernel z r x *
      dot (correctedCoordinate S a i x) ((a x).mulVec (correctedCoordinate S a j x)))) -
      dot p (heatKernel z r x • (a x).mulVec (correctedField S a ξ x))) := h1.sub h2
  unfold j1Functional
  rw [hpt, integral_add h12 h3, integral_sub h1 h2, integral_const_mul,
    ← dot_integral_eq_integral_dot p (fun i => integrable_pi_iff.mp hFi i),
    ← dot_integral_eq_integral_dot q (fun i => integrable_pi_iff.mp hGi i),
    integral_heatKernel_smul_flux_correctedField S z hr hint ξ,
    integral_heatKernel_smul_correctedField S z hr hint ξ,
    integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hQi i j]
  unfold j1Poly
  congr 3
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hQi i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, integral_heatKernel_mul_dot_flux_eq_columnFluxGram]

end GoodEvent

/-! ## Suprema over a dense sequence -/

/-- For a continuous `f` bounded above, `sup f = sup_n f(ξₙ)` over a dense sequence. -/
theorem sSup_range_eq_iSup_denseSeq {f : Vec d → ℝ} (hf : Continuous f)
    (hb : BddAbove (Set.range f)) :
    sSup (Set.range f) = ⨆ n, f (TopologicalSpace.denseSeq (Vec d) n) := by
  have hb' : BddAbove (Set.range fun n => f (TopologicalSpace.denseSeq (Vec d) n)) :=
    hb.mono (Set.range_comp_subset_range _ _)
  refine le_antisymm (csSup_le (Set.range_nonempty f) ?_)
    (ciSup_le fun n => le_csSup hb ⟨_, rfl⟩)
  rintro _ ⟨ξ, rfl⟩
  have hcl : f ξ ∈ closure (Set.range fun n => f (TopologicalSpace.denseSeq (Vec d) n)) := by
    have h1 : ξ ∈ closure (Set.range (TopologicalSpace.denseSeq (Vec d))) := by
      rw [(TopologicalSpace.denseRange_denseSeq (Vec d)).closure_range]
      exact Set.mem_univ _
    have h2 := image_closure_subset_closure_image hf ⟨ξ, h1, rfl⟩
    rwa [← Set.range_comp] at h2
  have hsub : closure (Set.range fun n => f (TopologicalSpace.denseSeq (Vec d) n)) ⊆
      Set.Iic (⨆ n, f (TopologicalSpace.denseSeq (Vec d) n)) :=
    closure_minimal (fun _ ⟨n, hn⟩ => hn ▸ le_ciSup hb' n) isClosed_Iic
  exact hsub hcl

/-! ## The jointly measurable versions -/

section Version

variable {P : Measure (CoefficientField d Λ)} (S : HomogenizationData P) (A : Mat d)

/-- **The jointly measurable version of `J₁(Φ_{z,r}, p, q)`**: the supremum of `j1Poly` over a
dense sequence. -/
def j1HeatVersion (z : Vec d) (r : ℝ) (a : CoefficientField d Λ) (p q : Vec d) : ℝ :=
  ⨆ n, j1Poly S z r a p q (TopologicalSpace.denseSeq (Vec d) n)

/-- The version of `b_r(z)`: (5.62) with `j1HeatVersion` in place of `J₁`. -/
def coarsenedCoefficientVersion (z : Vec d) (r : ℝ) (a : CoefficientField d Λ) : Mat d :=
  fun j k => (j1HeatVersion S z r a (unitVector j + unitVector k) (A.mulVec (unitVector j)) -
    j1HeatVersion S z r a (unitVector j - unitVector k) (A.mulVec (unitVector j))) / 2

/-- The defect of `G ξ` with `coarsenedCoefficientVersion` in place of `b_r(z)`. -/
def defectVersion (z : Vec d) (r : ℝ) (a : CoefficientField d Λ) (ξ : Vec d) : ℝ :=
  euclideanNorm ((∑ i, ξ i • columnFlux S z r a i) -
    (A + coarsenedCoefficientVersion S A z r a).mulVec (∑ i, ξ i • columnAverage S z r a i))

/-- **The jointly measurable version of the flux defect of (5.64).** -/
def coarseFluxDefectVersion (z : Vec d) (r : ℝ) (a : CoefficientField d Λ) : ℝ :=
  ⨆ n : ℕ, if gramEnergyAt S z r a (TopologicalSpace.denseSeq (Vec d) n) < 1 then
    defectVersion S A z r a (TopologicalSpace.denseSeq (Vec d) n) else 0

theorem measurable_j1HeatVersion_uncurry (r : ℝ) (p q : Vec d) :
    Measurable fun w : CoefficientField d Λ × Vec d => j1HeatVersion S w.2 r w.1 p q :=
  Measurable.iSup fun _ => measurable_j1Poly_uncurry S r p q _

theorem measurable_coarsenedCoefficientVersion_uncurry (r : ℝ) (j k : Fin d) :
    Measurable fun w : CoefficientField d Λ × Vec d =>
      coarsenedCoefficientVersion S A w.2 r w.1 j k :=
  ((measurable_j1HeatVersion_uncurry S r _ _).sub
    (measurable_j1HeatVersion_uncurry S r _ _)).div_const 2

theorem measurable_defectVersion_uncurry (r : ℝ) (ξ : Vec d) :
    Measurable fun w : CoefficientField d Λ × Vec d => defectVersion S A w.2 r w.1 ξ := by
  have h2 : Measurable fun w : CoefficientField d Λ × Vec d =>
      ∑ i, ξ i • columnFlux S w.2 r w.1 i :=
    Finset.measurable_fun_sum _ fun i _ => by
      have h := (measurable_columnFlux_uncurry S r i).const_smul (ξ i)
      exact h
  have h3 : Measurable fun w : CoefficientField d Λ × Vec d =>
      ∑ i, ξ i • columnAverage S w.2 r w.1 i :=
    Finset.measurable_fun_sum _ fun i _ => by
      have h := (measurable_columnAverage_uncurry S r i).const_smul (ξ i)
      exact h
  have hM : Measurable fun w : CoefficientField d Λ × Vec d =>
      (A + coarsenedCoefficientVersion S A w.2 r w.1).mulVec
        (∑ i, ξ i • columnAverage S w.2 r w.1 i) := by
    refine measurable_pi_iff.mpr fun i => ?_
    simp only [Matrix.mulVec, dotProduct, Matrix.add_apply]
    exact Finset.measurable_fun_sum _ fun j _ =>
      (measurable_const.add (measurable_coarsenedCoefficientVersion_uncurry S A r i j)).mul
        (measurable_pi_iff.mp h3 j)
  exact continuous_euclideanNorm'.measurable.comp (h2.sub hM)

theorem measurable_coarseFluxDefectVersion_uncurry (r : ℝ) :
    Measurable fun w : CoefficientField d Λ × Vec d => coarseFluxDefectVersion S A w.2 r w.1 := by
  refine Measurable.iSup fun n => Measurable.ite ?_ (measurable_defectVersion_uncurry S A r _)
    measurable_const
  exact measurableSet_lt (measurable_gramEnergyAt_uncurry S r _) measurable_const

theorem coarseFluxDefectVersion_nonneg (z : Vec d) (r : ℝ) (a : CoefficientField d Λ) :
    0 ≤ coarseFluxDefectVersion S A z r a :=
  Real.iSup_nonneg fun _ => by
    split_ifs
    · exact Real.sqrt_nonneg _
    · exact le_rfl

variable (z : Vec d) {r : ℝ} (hr : 0 < r) {a : CoefficientField d Λ}
  (hint : ∀ i : Fin d, Integrable (fun x => heatKernel z r x *
    euclideanSq (unitVector i + (S.corrector (unitVector i)).grad a x)))
  (hcorr : GradientsOfA1AreCorrected S a)

include hr hint hcorr in
/-- **`J₁(Φ_{z,r}, p, q)` equals its version** on the event of (4.12). -/
theorem J1Heat_eq_j1HeatVersion (p q : Vec d) :
    J1Heat a z r p q = j1HeatVersion S z r a p q := by
  have hset : {e : ℝ | ∃ w : HarmonicA1 a, e = j1Functional a (heatKernel z r) p q w.grad} =
      Set.range fun ξ => j1Poly S z r a p q ξ := by
    ext e
    constructor
    · rintro ⟨w, rfl⟩
      obtain ⟨ξ, hξ⟩ := hcorr.1 w
      exact ⟨ξ, by beta_reduce; rw [← j1Functional_correctedField S z hr hint,
        j1Functional_congr_ae a _ p q hξ]⟩
    · rintro ⟨ξ, rfl⟩
      obtain ⟨w, hw⟩ := hcorr.2 ξ
      exact ⟨w, by beta_reduce; rw [← j1Functional_correctedField S z hr hint,
        j1Functional_congr_ae a _ p q hw]⟩
  have hb : BddAbove (Set.range fun ξ => j1Poly S z r a p q ξ) := by
    refine ⟨Λ * euclideanSq p + euclideanSq q, ?_⟩
    rintro _ ⟨ξ, rfl⟩
    beta_reduce
    rw [← j1Functional_correctedField S z hr hint]
    exact j1Functional_le a (heatKernel_nonneg z r) (integrable_heatKernel z hr)
      (integral_heatKernel z hr).le p q _
  show J1 a (heatKernel z r) p q = _
  rw [J1_eq_sSup_j1Functional, hset, sSup_range_eq_iSup_denseSeq (continuous_j1Poly S z r a p q) hb]
  rfl

include hr hint hcorr in
/-- **`b_r(z)` equals its version** on the event of (4.12). -/
theorem coarsenedCoefficient_eq_version :
    coarsenedCoefficient a A z r = coarsenedCoefficientVersion S A z r a := by
  funext j k
  simp only [coarsenedCoefficient, coarsenedCoefficientVersion,
    J1Heat_eq_j1HeatVersion S z hr hint hcorr]

include hr hint hcorr in
/-- **The flux defect of (5.64) equals its version** on the event of (4.12). -/
theorem coarseFluxDefect_eq_version :
    coarseFluxDefect a A z r = coarseFluxDefectVersion S A z r a := by
  rw [coarseFluxDefect_eq_sSup_image S A z hr hint hcorr, sSup_image_eq_defectSup S A z r hr hint]
  unfold defectSup coarseFluxDefectVersion defectVersion defectAt
  rw [coarsenedCoefficient_eq_version S A z hr hint hcorr]

end Version

end QSH
