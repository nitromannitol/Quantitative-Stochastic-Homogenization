import Mathlib.Analysis.Fourier.AddCircleMulti
import QuantitativeStochasticHomogenization.Front.Notation

/-!
# Fourier coefficients on the periodic cell

For the cell `□_R = (-R/2, R/2)^d` the Fourier coefficient `cellCoeff R f k` of `f` at the frequency
`k ∈ ℤ^d` is the normalized integral of `exp(-2πi k·x/R) f(x)`. Through the measure-preserving
(up to the normalization `R^{-d}`) map
`UnitAddTorus (Fin d) → Vec d`, `t ↦ R * (representative of t in (-1/2, 1/2]^d)`, the cell
becomes the unit torus (the boundary of the cell is a null set), and Mathlib's Hilbert basis
`UnitAddTorus.mFourierBasis` gives:

* `cellCoeff_parseval`: Parseval's identity on the cell;
* `exists_memLp_cellCoeff_eq`: every square-summable family is the family of coefficients of an
  `L²` function;
* `ae_eq_of_cellCoeff_eq`: an `L²` function is determined by its coefficients;
* `exists_real_cellCoeff_eq`: the function is real when the family has Hermitian symmetry.
-/

open MeasureTheory Set
open scoped ComplexConjugate ENNReal

noncomputable section

namespace QSH

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- The Fourier coefficient on the cell `(-R/2, R/2)^d` at the frequency `k ∈ ℤ^d`. -/
def cellCoeff {d : ℕ} (R : ℝ) (f : Vec d → ℂ) (k : Fin d → ℤ) : ℂ :=
  ⨍ x in cube (0 : Vec d) R,
    Complex.exp (-(2 * Real.pi * Complex.I) * ((∑ i, (k i : ℝ) * x i : ℝ) / R : ℝ)) * f x
    ∂volume

/-- The map from the unit torus to the cell: `R` times the representative in `(-1/2, 1/2]^d`. -/
def cellMap {d : ℕ} (R : ℝ) (t : UnitAddTorus (Fin d)) : Vec d :=
  fun i => R * (AddCircle.equivIoc (1 : ℝ) (-1 / 2) (t i)).1

/-- The left end points `-1/2` of the intervals `(-1/2, 1/2]`. -/
abbrev cellOffset (d : ℕ) : Fin d → ℝ := fun _ => -1 / 2

/-- The measurable equivalence between the unit torus and the product of the intervals
`(-1/2, 1/2]`. -/
abbrev cellEquiv (d : ℕ) := UnitAddTorus.measurableEquivPiIoc (ι := Fin d) (cellOffset d)

variable {d : ℕ} {R : ℝ}

lemma cellMap_eq_comp (R : ℝ) :
    cellMap (d := d) R = (fun x : Vec d => R • x) ∘ Subtype.val ∘ cellEquiv d := by
  funext t i
  rfl

lemma measurable_cellMap (R : ℝ) : Measurable (cellMap (d := d) R) := by
  rw [cellMap_eq_comp]
  exact (measurable_const_smul R).comp
    (measurable_subtype_coe.comp (MeasurableEquiv.measurable _))

lemma preimage_smul_cube (hR : 0 < R) :
    (fun x : Vec d => R • x) ⁻¹' cube 0 R =
      Set.pi univ (fun _ : Fin d => Ioo (-1 / 2 : ℝ) (-1 / 2 + 1)) := by
  ext x
  simp only [mem_preimage, cube, mem_ofPred_eq, Set.mem_pi, mem_univ, true_implies, mem_Ioo,
    Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_zero]
  refine forall_congr' fun i => ?_
  rw [abs_lt]
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> by_contra hc <;> rw [not_lt] at hc <;> nlinarith
  · rintro ⟨h1, h2⟩
    constructor <;> nlinarith

lemma map_cellMap_volume_aux (hR : 0 < R) :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ c ≠ 0 ∧
      Measure.map (cellMap (d := d) R) (volume : Measure (UnitAddTorus (Fin d))) =
        c • (volume : Measure (Vec d)).restrict (cube 0 R) := by
  have hbox : MeasurableSet
      {x : Fin d → ℝ | ∀ i, x i ∈ Ioc (cellOffset d i) (cellOffset d i + 1)} :=
    MeasurableSet.univ_pi' (t := fun i => Ioc (cellOffset d i) (cellOffset d i + 1))
      fun _ => measurableSet_Ioc
  have h1 : Measure.map (cellEquiv d) (volume : Measure (UnitAddTorus (Fin d))) =
      Measure.comap Subtype.val (volume : Measure (Fin d → ℝ)) :=
    (UnitAddTorus.measurePreserving_equivPiIoc (d := Fin d) (cellOffset d)).map_eq
  have h2 : Measure.map
      (Subtype.val : {x : Fin d → ℝ // ∀ i, x i ∈ Ioc (cellOffset d i) (cellOffset d i + 1)} →
        Vec d)
      (Measure.comap Subtype.val (volume : Measure (Fin d → ℝ))) =
      (volume : Measure (Vec d)).restrict
        {x : Fin d → ℝ | ∀ i, x i ∈ Ioc (cellOffset d i) (cellOffset d i + 1)} :=
    map_comap_subtype_coe hbox volume
  have hval : Measurable
      (Subtype.val : {x : Fin d → ℝ // ∀ i, x i ∈ Ioc (cellOffset d i) (cellOffset d i + 1)} →
        Vec d) :=
    measurable_subtype_coe
  have hsm : Measurable (fun x : Vec d => R • x) := measurable_const_smul R
  have step1 : Measure.map (cellMap (d := d) R) (volume : Measure (UnitAddTorus (Fin d))) =
      Measure.map (fun x : Vec d => R • x)
        ((volume : Measure (Vec d)).restrict
          {x : Fin d → ℝ | ∀ i, x i ∈ Ioc (cellOffset d i) (cellOffset d i + 1)}) := by
    rw [cellMap_eq_comp, ← Measure.map_map hsm (hval.comp (cellEquiv d).measurable),
      ← Measure.map_map hval (cellEquiv d).measurable, h1, h2]
  have hae : {x : Fin d → ℝ | ∀ i, x i ∈ Ioc (cellOffset d i) (cellOffset d i + 1)}
      =ᵐ[(volume : Measure (Vec d))] (fun x : Vec d => R • x) ⁻¹' cube 0 R := by
    rw [preimage_smul_cube hR]
    have hS : {x : Fin d → ℝ | ∀ i, x i ∈ Ioc (cellOffset d i) (cellOffset d i + 1)} =
        Set.pi univ (fun _ : Fin d => Ioc (-1 / 2 : ℝ) (-1 / 2 + 1)) := by
      ext x
      simp [Set.mem_pi]
    rw [hS]
    exact Measure.ae_eq_set_pi (fun i _ => Ioo_ae_eq_Ioc.symm)
  have hemb : MeasurableEmbedding (fun x : Vec d => R • x) :=
    measurableEmbedding_const_smul₀ hR.ne'
  have hfin : ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ c ≠ 0 ∧
      Measure.map (fun x : Vec d => R • x) (volume : Measure (Vec d)) = c • volume :=
    ⟨_, ENNReal.ofReal_ne_top, (ENNReal.ofReal_pos.2 (by positivity)).ne',
      Measure.map_addHaar_smul (volume : Measure (Vec d)) hR.ne'⟩
  obtain ⟨c, hc1, hc2, hc3⟩ := hfin
  refine ⟨c, hc1, hc2, ?_⟩
  rw [step1, Measure.restrict_congr_set hae, ← hemb.restrict_map, hc3, Measure.restrict_smul]

lemma map_cellMap_volume (hR : 0 < R) :
    Measure.map (cellMap (d := d) R) (volume : Measure (UnitAddTorus (Fin d))) =
        (((volume : Measure (Vec d)).restrict (cube 0 R)) univ)⁻¹ •
          (volume : Measure (Vec d)).restrict (cube 0 R) ∧
      (((volume : Measure (Vec d)).restrict (cube 0 R)) univ)⁻¹ ≠ ⊤ ∧
      (((volume : Measure (Vec d)).restrict (cube 0 R)) univ)⁻¹ ≠ 0 := by
  obtain ⟨c, hne, hne0, hmap⟩ := map_cellMap_volume_aux (d := d) hR
  have huniv : (Measure.map (cellMap (d := d) R)
      (volume : Measure (UnitAddTorus (Fin d)))) univ = 1 := by
    rw [Measure.map_apply (measurable_cellMap R) MeasurableSet.univ]
    simp
  rw [hmap, Measure.smul_apply, smul_eq_mul] at huniv
  have hinv : c = (((volume : Measure (Vec d)).restrict (cube 0 R)) univ)⁻¹ :=
    ENNReal.eq_inv_of_mul_eq_one_left huniv
  rw [← hinv]
  exact ⟨hmap, hne, hne0⟩

lemma integral_comp_cellMap (hR : 0 < R) {G : Vec d → ℂ}
    (hG : AEStronglyMeasurable G ((volume : Measure (Vec d)).restrict (cube 0 R))) :
    ∫ t, G (cellMap R t) = ⨍ x in cube (0 : Vec d) R, G x := by
  obtain ⟨hmap, -, -⟩ := map_cellMap_volume (d := d) hR
  have hG' : AEStronglyMeasurable G
      (Measure.map (cellMap (d := d) R) (volume : Measure (UnitAddTorus (Fin d)))) := by
    rw [hmap]
    exact hG.smul_measure _
  rw [← integral_map (measurable_cellMap R).aemeasurable hG', hmap]
  rfl

lemma mFourier_neg_cellMap (hR : R ≠ 0) (n : Fin d → ℤ) (t : UnitAddTorus (Fin d)) :
    UnitAddTorus.mFourier (-n) t =
      Complex.exp (-(2 * Real.pi * Complex.I) * ((∑ i, (n i : ℝ) * cellMap R t i : ℝ) / R : ℝ)) := by
  have hR' : (R : ℂ) ≠ 0 := by exact_mod_cast hR
  have hcoe : ∀ i, t i = (((AddCircle.equivIoc (1 : ℝ) (-1 / 2) (t i)).1 : ℝ) : AddCircle (1 : ℝ)) :=
    fun i => (AddCircle.coe_equivIoc).symm
  have h : ∀ i, fourier ((-n) i) (t i) =
      Complex.exp (-(2 * Real.pi * Complex.I) * (((n i : ℝ) * cellMap R t i : ℝ) / R : ℝ)) := by
    intro i
    rw [hcoe i, fourier_coe_apply]
    congr 1
    simp only [cellMap, Pi.neg_apply]
    push_cast
    have : (n i : ℂ) * (R * (((AddCircle.equivIoc (1 : ℝ) (-1 / 2) (t i)).1 : ℝ) : ℂ)) / R =
        (n i : ℂ) * (((AddCircle.equivIoc (1 : ℝ) (-1 / 2) (t i)).1 : ℝ) : ℂ) := by
      rw [mul_left_comm, mul_div_cancel_left₀ _ hR']
    rw [this]
    simp
    ring
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk]
  rw [Finset.prod_congr rfl (fun i _ => h i), ← Complex.exp_sum]
  congr 1
  push_cast
  simp only [Finset.mul_sum, Finset.sum_div]

lemma mFourierCoeff_comp_cellMap (hR : 0 < R) {f : Vec d → ℂ}
    (hf : AEStronglyMeasurable f ((volume : Measure (Vec d)).restrict (cube 0 R)))
    (n : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (fun t : UnitAddTorus (Fin d) => f (cellMap R t)) n =
      cellCoeff R f n := by
  have hG : AEStronglyMeasurable (fun x : Vec d =>
      Complex.exp (-(2 * Real.pi * Complex.I) * ((∑ i, (n i : ℝ) * x i : ℝ) / R : ℝ)) * f x)
      ((volume : Measure (Vec d)).restrict (cube 0 R)) := by
    refine AEStronglyMeasurable.mul ?_ hf
    exact (by fun_prop : Continuous fun x : Vec d =>
      Complex.exp (-(2 * Real.pi * Complex.I) * ((∑ i, (n i : ℝ) * x i : ℝ) / R : ℝ))).aestronglyMeasurable
  have h := integral_comp_cellMap hR hG
  rw [UnitAddTorus.mFourierCoeff]
  simp only [mFourier_neg_cellMap hR.ne', smul_eq_mul]
  exact h

lemma memLp_comp_cellMap (hR : 0 < R) {f : Vec d → ℂ}
    (hf : MemLp f 2 ((volume : Measure (Vec d)).restrict (cube 0 R))) :
    MemLp (fun t : UnitAddTorus (Fin d) => f (cellMap R t)) 2
      (volume : Measure (UnitAddTorus (Fin d))) := by
  obtain ⟨hmap, hne, -⟩ := map_cellMap_volume (d := d) hR
  have h : MemLp f 2 (Measure.map (cellMap (d := d) R)
      (volume : Measure (UnitAddTorus (Fin d)))) := by
    rw [hmap]
    exact hf.smul_measure hne
  exact h.comp_of_map (measurable_cellMap R).aemeasurable

lemma memLp_of_memLp_comp_cellMap (hR : 0 < R) {f : Vec d → ℂ}
    (hfm : AEStronglyMeasurable f ((volume : Measure (Vec d)).restrict (cube 0 R)))
    (h : MemLp (fun t : UnitAddTorus (Fin d) => f (cellMap R t)) 2
      (volume : Measure (UnitAddTorus (Fin d)))) :
    MemLp f 2 ((volume : Measure (Vec d)).restrict (cube 0 R)) := by
  obtain ⟨hmap, hne, hne0⟩ := map_cellMap_volume (d := d) hR
  have hfm' : AEStronglyMeasurable f (Measure.map (cellMap (d := d) R)
      (volume : Measure (UnitAddTorus (Fin d)))) := by
    rw [hmap]
    exact hfm.smul_measure _
  have h1 : MemLp f 2 (Measure.map (cellMap (d := d) R)
      (volume : Measure (UnitAddTorus (Fin d)))) :=
    (memLp_map_measure_iff hfm' (measurable_cellMap R).aemeasurable).2 h
  rw [hmap] at h1
  refine h1.of_measure_le_smul (c := ((((volume : Measure (Vec d)).restrict (cube 0 R)) univ)⁻¹)⁻¹)
    (ENNReal.inv_ne_top.2 hne0) (le_of_eq ?_)
  rw [smul_smul, ENNReal.inv_mul_cancel hne0 hne, one_smul]

lemma mFourierCoeff_toLp_cellMap (hR : 0 < R) {f : Vec d → ℂ}
    (hf : MemLp f 2 ((volume : Measure (Vec d)).restrict (cube 0 R))) (k : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff
      (((memLp_comp_cellMap hR hf).toLp (fun t : UnitAddTorus (Fin d) => f (cellMap R t)) :
        Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) : UnitAddTorus (Fin d) → ℂ) k =
      cellCoeff R f k := by
  rw [← mFourierCoeff_comp_cellMap hR hf.aestronglyMeasurable k]
  unfold UnitAddTorus.mFourierCoeff
  refine integral_congr_ae ?_
  filter_upwards [(memLp_comp_cellMap hR hf).coeFn_toLp] with t ht
  rw [ht]

/-- **Parseval's identity on the cell.** -/
theorem cellCoeff_parseval (hR : 0 < R) {f g : Vec d → ℂ}
    (hf : MemLp f 2 ((volume : Measure (Vec d)).restrict (cube 0 R)))
    (hg : MemLp g 2 ((volume : Measure (Vec d)).restrict (cube 0 R))) :
    HasSum (fun k : Fin d → ℤ => conj (cellCoeff R f k) * cellCoeff R g k)
      (⨍ x in cube (0 : Vec d) R, conj (f x) * g x) := by
  have key := UnitAddTorus.hasSum_prod_mFourierCoeff
    ((memLp_comp_cellMap hR hf).toLp (fun t : UnitAddTorus (Fin d) => f (cellMap R t)))
    ((memLp_comp_cellMap hR hg).toLp (fun t : UnitAddTorus (Fin d) => g (cellMap R t)))
  simp only [mFourierCoeff_toLp_cellMap hR hf, mFourierCoeff_toLp_cellMap hR hg] at key
  have hint : ∫ t : UnitAddTorus (Fin d),
      conj (((memLp_comp_cellMap hR hf).toLp
        (fun t : UnitAddTorus (Fin d) => f (cellMap R t)) : Lp ℂ 2 volume) t) *
      (((memLp_comp_cellMap hR hg).toLp
        (fun t : UnitAddTorus (Fin d) => g (cellMap R t)) : Lp ℂ 2 volume) t) =
      ⨍ x in cube (0 : Vec d) R, conj (f x) * g x := by
    have hGm : AEStronglyMeasurable (fun x : Vec d => conj (f x) * g x)
        ((volume : Measure (Vec d)).restrict (cube 0 R)) :=
      (Complex.continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable).mul
        hg.aestronglyMeasurable
    rw [← integral_comp_cellMap hR hGm]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_comp_cellMap hR hf).coeFn_toLp,
      (memLp_comp_cellMap hR hg).coeFn_toLp] with t h1 h2
    rw [h1, h2]
  rw [hint] at key
  exact key

/-- Every square-summable family of coefficients is the family of coefficients of an `L²`
function on the cell. -/
theorem exists_memLp_cellCoeff_eq (hR : 0 < R) (c : (Fin d → ℤ) → ℂ)
    (hc : Summable fun k => ‖c k‖ ^ 2) :
    ∃ f : Vec d → ℂ, MemLp f 2 ((volume : Measure (Vec d)).restrict (cube 0 R)) ∧
      ∀ k, cellCoeff R f k = c k := by
  have hmem : Memℓp c 2 := by
    refine memℓp_gen ?_
    simpa [Real.rpow_two] using hc
  obtain ⟨F, hF⟩ : ∃ F : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))),
      ∀ k, UnitAddTorus.mFourierBasis.repr F k = c k :=
    ⟨UnitAddTorus.mFourierBasis.repr.symm ⟨c, hmem⟩, fun k => by
      rw [LinearIsometryEquiv.apply_symm_apply]⟩
  have hF' : ∀ k, UnitAddTorus.mFourierCoeff (F : UnitAddTorus (Fin d) → ℂ) k = c k := by
    intro k
    rw [← UnitAddTorus.mFourierBasis_repr]
    exact hF k
  let Φ : Vec d → UnitAddTorus (Fin d) := fun x i => ((x i / R : ℝ) : UnitAddCircle)
  have hΦ : Measurable Φ :=
    Measurable.of_eval fun i => AddCircle.measurable_mk'.comp
      ((measurable_pi_apply i : Measurable fun x : Vec d => x i).div_const R)
  have hΦcell : ∀ t, Φ (cellMap R t) = t := by
    intro t
    funext i
    simp only [Φ, cellMap]
    rw [mul_div_cancel_left₀ _ hR.ne']
    exact AddCircle.coe_equivIoc
  have hfm : StronglyMeasurable (fun x : Vec d => (F : UnitAddTorus (Fin d) → ℂ) (Φ x)) :=
    (Lp.stronglyMeasurable F).comp_measurable hΦ
  have hcomp : (fun t : UnitAddTorus (Fin d) =>
      (fun x : Vec d => (F : UnitAddTorus (Fin d) → ℂ) (Φ x)) (cellMap R t)) =
      (F : UnitAddTorus (Fin d) → ℂ) := by
    funext t
    simp only [hΦcell]
  refine ⟨fun x : Vec d => (F : UnitAddTorus (Fin d) → ℂ) (Φ x), ?_, fun k => ?_⟩
  · refine memLp_of_memLp_comp_cellMap hR hfm.aestronglyMeasurable ?_
    rw [hcomp]
    exact Lp.memLp F
  · rw [← mFourierCoeff_comp_cellMap hR hfm.aestronglyMeasurable k, hcomp]
    exact hF' k

/-- An `L²` function on the cell is determined by its Fourier coefficients. -/
theorem ae_eq_of_cellCoeff_eq (hR : 0 < R) {f g : Vec d → ℂ}
    (hf : MemLp f 2 ((volume : Measure (Vec d)).restrict (cube 0 R)))
    (hg : MemLp g 2 ((volume : Measure (Vec d)).restrict (cube 0 R)))
    (h : ∀ k, cellCoeff R f k = cellCoeff R g k) :
    f =ᵐ[(volume : Measure (Vec d)).restrict (cube 0 R)] g := by
  have hk : ∀ k, UnitAddTorus.mFourierBasis.repr
      ((memLp_comp_cellMap hR hf).toLp (fun t : UnitAddTorus (Fin d) => f (cellMap R t))) k =
      UnitAddTorus.mFourierBasis.repr
      ((memLp_comp_cellMap hR hg).toLp (fun t : UnitAddTorus (Fin d) => g (cellMap R t))) k := by
    intro k
    rw [UnitAddTorus.mFourierBasis_repr, UnitAddTorus.mFourierBasis_repr,
      mFourierCoeff_toLp_cellMap hR hf, mFourierCoeff_toLp_cellMap hR hg]
    exact h k
  have heq : UnitAddTorus.mFourierBasis.repr
      ((memLp_comp_cellMap hR hf).toLp (fun t : UnitAddTorus (Fin d) => f (cellMap R t))) =
      UnitAddTorus.mFourierBasis.repr
      ((memLp_comp_cellMap hR hg).toLp (fun t : UnitAddTorus (Fin d) => g (cellMap R t))) :=
    lp.ext (funext hk)
  have hae := (MemLp.toLp_eq_toLp_iff (memLp_comp_cellMap hR hf) (memLp_comp_cellMap hR hg)).1
    (UnitAddTorus.mFourierBasis.repr.injective heq)
  obtain ⟨hmap, -, hne0⟩ := map_cellMap_volume (d := d) hR
  have hnull : NullMeasurableSet {x | f x = g x}
      (Measure.map (cellMap (d := d) R) (volume : Measure (UnitAddTorus (Fin d)))) := by
    rw [hmap]
    exact (hf.aestronglyMeasurable.smul_measure _).nullMeasurableSet_eq_fun
      (hg.aestronglyMeasurable.smul_measure _)
  have hs : NullMeasurableSet {x | ¬ f x = g x}
      (Measure.map (cellMap (d := d) R) (volume : Measure (UnitAddTorus (Fin d)))) :=
    hnull.compl
  have h0 : f =ᵐ[Measure.map (cellMap (d := d) R) (volume : Measure (UnitAddTorus (Fin d)))] g := by
    rw [Filter.EventuallyEq, ae_iff,
      Measure.map_apply₀ (measurable_cellMap R).aemeasurable hs]
    exact ae_iff.1 hae
  rw [hmap] at h0
  exact (Measure.ae_ennreal_smul_measure_iff hne0).1 h0

lemma cellCoeff_congr_ae {f g : Vec d → ℂ}
    (h : f =ᵐ[(volume : Measure (Vec d)).restrict (cube 0 R)] g) (k : Fin d → ℤ) :
    cellCoeff R f k = cellCoeff R g k := by
  unfold cellCoeff
  refine average_congr ?_
  filter_upwards [h] with x hx
  rw [hx]

lemma cellCoeff_conj (f : Vec d → ℂ) (k : Fin d → ℤ) :
    cellCoeff R (fun x => conj (f x)) k = conj (cellCoeff R f (-k)) := by
  unfold cellCoeff
  rw [average_eq', average_eq', ← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have hsum : (∑ i, (((-k) i : ℤ) : ℝ) * x i) = -∑ i, (k i : ℝ) * x i := by
    simp [Finset.sum_neg_distrib]
  simp only [map_mul]
  congr 1
  rw [← Complex.exp_conj, hsum]
  congr 1
  simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast
  ring

/-- A square-summable family with Hermitian symmetry is the family of coefficients of a real
`L²` function on the cell. -/
theorem exists_real_cellCoeff_eq (hR : 0 < R) (c : (Fin d → ℤ) → ℂ)
    (hc : Summable fun k => ‖c k‖ ^ 2) (hsym : ∀ k, c (-k) = conj (c k)) :
    ∃ f : Vec d → ℝ,
      MemLp (fun x => (f x : ℂ)) 2 ((volume : Measure (Vec d)).restrict (cube 0 R)) ∧
      ∀ k, cellCoeff R (fun x => (f x : ℂ)) k = c k := by
  obtain ⟨f₀, hf₀, hc₀⟩ := exists_memLp_cellCoeff_eq hR c hc
  have hconj : MemLp (fun x => conj (f₀ x)) 2
      ((volume : Measure (Vec d)).restrict (cube 0 R)) :=
    hf₀.congr_norm (Complex.continuous_conj.comp_aestronglyMeasurable hf₀.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => (Complex.norm_conj (f₀ x)).symm)
  have hc₁ : ∀ k, cellCoeff R (fun x => conj (f₀ x)) k = c k := fun k => by
    rw [cellCoeff_conj, hc₀, hsym k, Complex.conj_conj]
  have hae : f₀ =ᵐ[(volume : Measure (Vec d)).restrict (cube 0 R)] fun x => conj (f₀ x) :=
    ae_eq_of_cellCoeff_eq hR hf₀ hconj fun k => by rw [hc₀, hc₁]
  have hre : (fun x => (((f₀ x).re : ℝ) : ℂ)) =ᵐ[(volume : Measure (Vec d)).restrict
      (cube 0 R)] f₀ := by
    filter_upwards [hae] with x hx
    rw [Complex.re_eq_add_conj, ← hx]
    ring
  exact ⟨fun x => (f₀ x).re, hf₀.ae_eq hre.symm,
    fun k => (cellCoeff_congr_ae hre k).trans (hc₀ k)⟩


end QSH
