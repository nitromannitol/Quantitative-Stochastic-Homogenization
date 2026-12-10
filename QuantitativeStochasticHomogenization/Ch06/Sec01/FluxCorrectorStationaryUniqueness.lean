import QuantitativeStochasticHomogenization.Ch06.Sec01.LatticeErgodicity
import QuantitativeStochasticHomogenization.Ch06.Sec01.Proposition62StationaryFluxCorrector
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxPotentialIdentification

/-!
# Uniqueness of the stationary flux potential with zero expected cell mean

Two lattice-stationary flux potentials of the same corrector differ almost everywhere by an
entrywise constant depending measurably on the coefficient field. That constant is lattice
invariant, hence almost surely constant by ergodicity, and the zero expected cell mean forces it
to vanish. This gives the uniqueness clause of Proposition 6.2 of Armstrong, Kuusi and Mourrat.
-/

open MeasureTheory Set Filter

noncomputable section

namespace QSH

private theorem unitCell_subset_ball_uniq {d : ℕ} :
    unitCell d ⊆ ball (0 : Vec d) (2 + Real.sqrt d) := by
  intro x hx
  have hcoord (i : Fin d) : |x i| ≤ 1 := by
    have hi : x i ∈ Set.Ico (-(1 : ℝ) / 2) (1 / 2) := hx i (Set.mem_univ i)
    apply abs_le.mpr
    constructor <;> linarith [hi.1, hi.2]
  change euclideanNorm (x - 0) < 2 + Real.sqrt d
  have h := euclideanNorm_le_sqrt_mul_of_abs_le hcoord
  simp only [sub_zero, mul_one] at h ⊢
  linarith

private theorem volume_unitCell_eq_one_uniq {d : ℕ} : volume (unitCell d) = 1 := by
  have h := volume_latticeCell_one (0 : LatticeIndex d)
  rw [latticeCell_one_eq_translate_unitCell] at h
  have hz : latticeShift (0 : LatticeIndex d) = 0 := by
    ext i
    simp [latticeShift]
  simpa only [hz, sub_zero, Set.ofPred_mem_eq] using h

private theorem integral_unitCell_of_ae_eq_const {d : ℕ} {f : Vec d → ℝ} {κ : ℝ}
    (h : f =ᵐ[volume] fun _ => κ) : ∫ x in unitCell d, f x = κ := by
  rw [integral_congr_ae (ae_restrict_of_ae h), setIntegral_const, Measure.real,
    volume_unitCell_eq_one_uniq, ENNReal.toReal_one, one_smul]

/-- Two flux potentials of the same corrector differ by an almost everywhere constant, entrywise. -/
private theorem FluxCorrector.ae_potential_sub_const {d : ℕ} (hd : 2 ≤ d) {K : ℝ}
    {P : Measure (CoefficientField d K)} {e : Vec d} {φ : Corrector P e}
    (T₁ T₂ : FluxCorrector φ) :
    ∀ᵐ a ∂P, ∀ i j : Fin d, ∃ c : ℝ,
      (fun x => T₁.potential a x i j - T₂.potential a x i j) =ᵐ[volume] fun _ => c := by
  filter_upwards [T₁.weak_gradient, T₂.weak_gradient, T₁.heat_selected, T₂.heat_selected]
    with a hw1 hw2 hs1 hs2
  intro j k
  have hgrad := isHeatSelectedFluxGradient_ae_unique hs1 hs2
  have hweak := hasWeakGradient_sub (hw1 j k) (hw2 j k)
  have hweak0 := hasWeakGradient_congr_ae isOpen_univ hweak (ae_eq_refl _)
    (f' := fun x => T₁.potential a x j k - T₂.potential a x j k) (G' := fun _ => (0 : Vec d))
    (by
      rw [Measure.restrict_univ]
      filter_upwards [hgrad] with x hx
      ext l
      simp only [Pi.sub_apply, Pi.zero_apply, sub_eq_zero]
      exact hx j k l)
  have hloc : LocallyIntegrable (fun x => T₁.potential a x j k - T₂.potential a x j k)
      volume :=
    locallyIntegrableOn_univ.mp (hweak ⟨0, by omega⟩).1
  exact ae_eq_const_of_zero_weak_gradient hloc
    (fun l ψ hψ => by
      have h := (hweak0 l).2.2 ψ hψ
      simpa only [Measure.restrict_univ, Pi.zero_apply, zero_mul,
        integral_zero, neg_zero] using h)

private theorem ae_entry_eq_zero {d : ℕ} [NeZero d] (hd : 2 ≤ d) {K : ℝ}
    {P : Measure (CoefficientField d K)} (hP : LawHypotheses P) {e : Vec d} {φ : Corrector P e}
    (T₁ T₂ : FluxCorrector φ)
    (hstat₁ : ∀ᵐ a ∂P, ∀ (z : LatticeIndex d) (x : Vec d),
      T₁.potential a (x + latticeShift z) = T₁.potential (translate (latticeShift z) a) x)
    (hstat₂ : ∀ᵐ a ∂P, ∀ (z : LatticeIndex d) (x : Vec d),
      T₂.potential a (x + latticeShift z) = T₂.potential (translate (latticeShift z) a) x)
    (hmean₁ : ∀ i j : Fin d, Integrable (fun a => ∫ x in unitCell d, T₁.potential a x i j) P ∧
      (∫ a, ∫ x in unitCell d, T₁.potential a x i j ∂volume ∂P) = 0)
    (hmean₂ : ∀ i j : Fin d, Integrable (fun a => ∫ x in unitCell d, T₂.potential a x i j) P ∧
      (∫ a, ∫ x in unitCell d, T₂.potential a x i j ∂volume ∂P) = 0)
    (i j : Fin d) :
    ∀ᵐ a ∂P, (fun x => T₁.potential a x i j - T₂.potential a x i j) =ᵐ[volume] fun _ => 0 := by
  have : IsProbabilityMeasure P := hP.1
  have hconst := FluxCorrector.ae_potential_sub_const hd T₁ T₂
  let w : CoefficientField d K → Vec d → ℝ :=
    fun a x => T₁.potential a x i j - T₂.potential a x i j
  have hcontinuous : Continuous (fun M : Mat d => M i j) := by
    change Continuous (fun M : Fin d → Fin d → ℝ => M i j)
    exact (continuous_apply j).comp (continuous_apply i)
  have hwm : Measurable (fun p : CoefficientField d K × Vec d => w p.1 p.2) :=
    (hcontinuous.measurable.comp T₁.measurable_potential).sub
      (hcontinuous.measurable.comp T₂.measurable_potential)
  let c : CoefficientField d K → ℝ := fun a => ∫ x in unitCell d, w a x
  have hcm : Measurable c :=
    (hwm.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (unitCell d))).measurable
  have hinv : ∀ z : LatticeIndex d,
      (fun a => c (translate (latticeShift z) a)) =ᵐ[P] c := by
    intro z
    filter_upwards [hstat₁, hstat₂, hconst] with a h1 h2 hc
    obtain ⟨κ, hκ⟩ := hc i j
    have hκ' : (fun x => w a (x + latticeShift z)) =ᵐ[volume] fun _ => κ :=
      (measurePreserving_add_right volume (latticeShift z)).quasiMeasurePreserving.ae_eq_comp hκ
    have e1 : c (translate (latticeShift z) a) = ∫ x in unitCell d, w a (x + latticeShift z) := by
      simp only [c, w]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [h1 z x, h2 z x]
    have e2 : c a = κ := integral_unitCell_of_ae_eq_const hκ
    rw [e1, e2]
    exact integral_unitCell_of_ae_eq_const hκ'
  obtain ⟨c₀, hc₀⟩ := hP.ae_eq_const_of_lattice_invariant hcm hinv
  have hint : ∀ (T : FluxCorrector φ), ∀ᵐ a ∂P,
      IntegrableOn (fun x => T.potential a x i j) (unitCell d) volume := by
    intro T
    filter_upwards [T.locally_square_integrable] with a ha
    have hmem := (ha (2 + Real.sqrt d) (by positivity) i j).1
    have := isFiniteMeasure_restrict_ball (d := d) (2 + Real.sqrt d)
    have hI : IntegrableOn (fun x => T.potential a x i j) (ball 0 (2 + Real.sqrt d)) volume :=
      hmem.integrable one_le_two
    exact hI.mono_set unitCell_subset_ball_uniq
  have hceq : c =ᵐ[P] fun a => (∫ x in unitCell d, T₁.potential a x i j) -
      ∫ x in unitCell d, T₂.potential a x i j := by
    filter_upwards [hint T₁, hint T₂] with a h1 h2
    exact integral_sub h1 h2
  have hc0 : ∫ a, c a ∂P = 0 := by
    rw [integral_congr_ae hceq, integral_sub (hmean₁ i j).1 (hmean₂ i j).1,
      (hmean₁ i j).2, (hmean₂ i j).2, sub_zero]
  have hc₀0 : c₀ = 0 := by
    have : ∫ a, c a ∂P = c₀ := by
      rw [integral_congr_ae hc₀, integral_const, probReal_univ, one_smul]
    linarith
  filter_upwards [hconst, hc₀] with a ha hca
  obtain ⟨κ, hκ⟩ := ha i j
  have e2 : c a = κ := integral_unitCell_of_ae_eq_const hκ
  have : κ = 0 := by rw [← e2, hca, hc₀0]
  rw [this] at hκ
  exact hκ

/-- Two lattice-stationary flux potentials of the same corrector with zero expected unit-cell mean
agree. -/
theorem FluxCorrector.ae_potential_eq_of_stationary {d : ℕ} [NeZero d] (hd : 2 ≤ d) {K : ℝ}
    {P : Measure (CoefficientField d K)} (hP : LawHypotheses P) {e : Vec d} {φ : Corrector P e}
    (T₁ T₂ : FluxCorrector φ)
    (hstat₁ : ∀ᵐ a ∂P, ∀ (z : LatticeIndex d) (x : Vec d),
      T₁.potential a (x + latticeShift z) = T₁.potential (translate (latticeShift z) a) x)
    (hstat₂ : ∀ᵐ a ∂P, ∀ (z : LatticeIndex d) (x : Vec d),
      T₂.potential a (x + latticeShift z) = T₂.potential (translate (latticeShift z) a) x)
    (hmean₁ : ∀ i j : Fin d, Integrable (fun a => ∫ x in unitCell d, T₁.potential a x i j) P ∧
      (∫ a, ∫ x in unitCell d, T₁.potential a x i j ∂volume ∂P) = 0)
    (hmean₂ : ∀ i j : Fin d, Integrable (fun a => ∫ x in unitCell d, T₂.potential a x i j) P ∧
      (∫ a, ∫ x in unitCell d, T₂.potential a x i j ∂volume ∂P) = 0) :
    ∀ᵐ a ∂P, ∀ᵐ x ∂(volume : Measure (Vec d)), T₁.potential a x = T₂.potential a x := by
  have hall : ∀ᵐ a ∂P, ∀ i j : Fin d,
      (fun x => T₁.potential a x i j - T₂.potential a x i j) =ᵐ[volume] fun _ => 0 := by
    simp only [ae_all_iff]
    exact fun i j => ae_entry_eq_zero hd hP T₁ T₂ hstat₁ hstat₂ hmean₁ hmean₂ i j
  filter_upwards [hall] with a ha
  have hx : ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ i j : Fin d,
      T₁.potential a x i j - T₂.potential a x i j = 0 := by
    simp only [ae_all_iff]
    exact fun i j => ha i j
  filter_upwards [hx] with x hx
  ext i j
  exact sub_eq_zero.mp (hx i j)

/-- **Proposition 6.2, (6.14)**, `d ≥ 3`, in the book's form: the `ℤ^d`-stationary flux corrector
`S_e` with `E[∫_{□₀} S_e] = 0` exists and is identified uniquely, and `‖S_e‖_{L²(□₀)} ≤ O_{2+δ}(C)`.
The norm is unsquared (erratum to (6.14), see CORRESPONDENCE.md and DEVIATIONS.md).

Existence follows the printed proof (AKM 15612-15615, "in exactly the same way as (4.5)"):
(4.131)-(4.136) for each entry, the large-scale limit `(S_e)_∞` of the heat averages, and the shift to
`E[∫_{□₀} S_e] = 0` as in AKM 11285-11290 (`exists_stationary_fluxCorrector_cell_bound`). Uniqueness
is `FluxCorrector.ae_potential_eq_of_stationary`. -/
theorem proposition_6_2_stationary (d : ℕ) (hd : 3 ≤ d) (K : ℝ) (hK : 1 < K) :
    ∃ s C : ℝ, 2 < s ∧ 0 < C ∧
      ∀ (P : Measure (CoefficientField d K)), LawHypotheses P →
      ∀ (e : Vec d), euclideanNorm e = 1 → ∀ (φ : Corrector P e) (S : FluxCorrector φ),
        ∃ T : FluxCorrector φ,
        T.grad = S.grad ∧
        (∀ᵐ a ∂P, ∀ (z : LatticeIndex d) (x : Vec d),
          T.potential a (x + latticeShift z) = T.potential (translate (latticeShift z) a) x) ∧
        (∀ i j : Fin d, Integrable (fun a => ∫ x in unitCell d, T.potential a x i j) P ∧
          (∫ a, ∫ x in unitCell d, T.potential a x i j ∂volume ∂P) = 0) ∧
        (∀ᵐ a ∂P, IntegrableOn (fun x => frobeniusSq (T.potential a x)) (unitCell d) volume) ∧
        OsBound P (fun a => Real.sqrt (∫ x in unitCell d, frobeniusSq (T.potential a x))) s C ∧
        ∀ T' : FluxCorrector φ,
          (∀ᵐ a ∂P, ∀ (z : LatticeIndex d) (x : Vec d),
            T'.potential a (x + latticeShift z) = T'.potential (translate (latticeShift z) a) x) →
          (∀ i j : Fin d, Integrable (fun a => ∫ x in unitCell d, T'.potential a x i j) P ∧
            (∫ a, ∫ x in unitCell d, T'.potential a x i j ∂volume ∂P) = 0) →
          ∀ᵐ a ∂P, ∀ᵐ x ∂(volume : Measure (Vec d)), T'.potential a x = T.potential a x := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨s, C, hs, hC, H⟩ := exists_stationary_fluxCorrector_cell_bound d hd K hK
  refine ⟨s, C, hs, hC, ?_⟩
  intro P hP e he φ S
  obtain ⟨T, h1, h2, h3, h4, h5⟩ := H P hP e he φ S
  refine ⟨T, h1, h2, h3, h4, h5, ?_⟩
  intro T' hst hmean
  exact FluxCorrector.ae_potential_eq_of_stationary (by omega) hP T' T hst h2 hmean h3

end QSH
