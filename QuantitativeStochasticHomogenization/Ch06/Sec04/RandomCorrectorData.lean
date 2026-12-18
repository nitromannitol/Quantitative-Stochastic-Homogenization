import QuantitativeStochasticHomogenization.Ch06.Sec02.Bridge
import QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem41LocalBound
import QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem41Interpolation
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorStationaryUniqueness
import QuantitativeStochasticHomogenization.Ch06.Sec01.LatticeCellNorms
import QuantitativeStochasticHomogenization.Ch04.Sec06.HeatScaleSummation
import QuantitativeStochasticHomogenization.Ch03.Sec03.HarmonicApproximationData
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorPrinted

/-!
# Section 6.4: one measurable choice of correctors for the random statements

Armstrong-Kuusi-Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 6, Sections 6.1-6.4.

The random forms of Theorem 6.17 and Proposition 6.19 use, for a law `P` satisfying
`LawHypotheses`, one choice of correctors `φ_e` and flux correctors `S_e` that works almost surely,
together with the bounds of the book on the unit cell. `ae_nonempty_correctorData` gives only the
existence of correctors for almost every `a`; this file fixes the choice.

* `StationaryCorrectorFields P δ C`: random fields `φ_{e_k}`, `∇φ_{e_k}`, `S_{e_k}`, `∇S_{e_k}` of
  the coordinate slopes, `ℤ^d`-stationary (Definition 3.14), such that almost surely their linear
  combinations `φ_e = ∑ₖ eₖ φ_{e_k}`, `S_e = ∑ₖ eₖ S_{e_k}` form `CorrectorData a ā`, with the
  unit-cell bounds `‖φ_{e_k}‖_{L²(□₀)}`, `‖∇φ_{e_k}‖_{L²(□₀)}`, `‖S_{e_k}‖_{L²(□₀)} ≤ O_{2+δ}(C)`.
* `exists_stationaryCorrectorFields`: for `d ≥ 3` and `Λ ≥ 1` these fields exist with `δ, C`
  depending only on `(d, Λ)`.

For `Λ > 1`: `φ_{e_k}` is twice the stationary potential of (4.5)
(`theorem_4_1_stationaryCorrector`) of the slope `e_k / 2` (the theorem needs `|e| < 1`) for the
linearized homogenization data, whose corrector gradient at `e_k / 2` is half the gradient of the
coordinate corrector; `S_{e_k}` is the
skew part of the stationary flux corrector of (6.14) (`proposition_6_2_stationary`) for the same
coordinate corrector; the gradient bound is (3.87) on unit lattice cells
(`exists_corrector_grad_lattice_cell_tail`, the recorded filled step "(3.87) on every ball of
radius `ρ ≥ 1`"). For `Λ = 1` the field is the identity, `ā = 1`, and all fields vanish.
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-! ## The structure -/

/-- **One choice of stationary correctors with unit-cell bounds.** Random fields indexed by the
coordinate slopes `e_k`: the correctors `φ k = φ_{e_k}`, their gradients `Dφ k = ∇φ_{e_k}`, the
skew-symmetric flux correctors `S k = S_{e_k}` and the gradients `DS k` of their entries. They are
`ℤ^d`-stationary (Definition 3.14); almost surely their linear combinations over the slope form
`CorrectorData a ā` (`ā` the homogenized matrix of `P`); and on the unit cell `□₀` they are
square integrable almost surely, with `‖φ_{e_k}‖_{L²(□₀)}`, `‖∇φ_{e_k}‖_{L²(□₀)}`,
`‖S_{e_k}‖_{L²(□₀)} ≤ O_{2+δ}(C)` ((4.5), (3.87), (6.14)). -/
structure StationaryCorrectorFields (P : Measure (CoefficientField d Λ)) (δ C : ℝ) where
  /-- The correctors `φ_{e_k}`. -/
  φ : Fin d → CoefficientField d Λ → Vec d → ℝ
  /-- Their gradients `∇φ_{e_k}`. -/
  Dφ : Fin d → CoefficientField d Λ → Vec d → Vec d
  /-- The skew-symmetric flux correctors `S_{e_k}`. -/
  S : Fin d → CoefficientField d Λ → Vec d → Mat d
  /-- The gradients of the entries of `S_{e_k}`. -/
  DS : Fin d → CoefficientField d Λ → Fin d → Fin d → Vec d → Vec d
  stationary_φ : ∀ k, IsStationaryRandomField P (φ k)
  stationary_Dφ : ∀ k, IsStationaryRandomField P (Dφ k)
  stationary_S : ∀ k, IsStationaryRandomField P (S k)
  ae_correctorData : ∀ᵐ a ∂P, ∃ D : CorrectorData a (homogenizedMatrix P),
    (∀ e x, D.φ e x = ∑ k, e k * φ k a x) ∧ (∀ e x, D.Dφ e x = ∑ k, e k • Dφ k a x) ∧
      (∀ e x, D.S e x = ∑ k, e k • S k a x) ∧
      ∀ e i j x, D.DS e i j x = ∑ k, e k • DS k a i j x
  integrableOn_φ : ∀ k, ∀ᵐ a ∂P, IntegrableOn (fun x => φ k a x ^ 2) (unitCell d)
  integrableOn_Dφ : ∀ k, ∀ᵐ a ∂P, IntegrableOn (fun x => euclideanSq (Dφ k a x)) (unitCell d)
  integrableOn_S : ∀ k, ∀ᵐ a ∂P, IntegrableOn (fun x => frobeniusSq (S k a x)) (unitCell d)
  osBound_φ : ∀ k, OsBound P (fun a => Real.sqrt (∫ x in unitCell d, φ k a x ^ 2)) (2 + δ) C
  osBound_Dφ : ∀ k,
    OsBound P (fun a => Real.sqrt (∫ x in unitCell d, euclideanSq (Dφ k a x))) (2 + δ) C
  osBound_S : ∀ k,
    OsBound P (fun a => Real.sqrt (∫ x in unitCell d, frobeniusSq (S k a x))) (2 + δ) C

/-! ## Auxiliary facts -/

/-- Two weak potentials of the same gradient on `ℝ^d` differ by an almost everywhere constant. -/
private theorem ae_sub_const_rcd (hd : 2 ≤ d) {f₁ f₂ : Vec d → ℝ} {g : Vec d → Vec d}
    (h₁ : HasWeakGradient Set.univ f₁ g) (h₂ : HasWeakGradient Set.univ f₂ g) :
    ∃ c : ℝ, (fun x => f₁ x - f₂ x) =ᵐ[volume] fun _ => c := by
  have hweak := hasWeakGradient_sub h₁ h₂
  have hweak0 := hasWeakGradient_congr_ae isOpen_univ hweak (ae_eq_refl _)
    (f' := fun x => f₁ x - f₂ x) (G' := fun _ => (0 : Vec d))
    (Filter.Eventually.of_forall fun x => by ext l; simp)
  have hloc : LocallyIntegrable (fun x => f₁ x - f₂ x) volume :=
    locallyIntegrableOn_univ.mp (hweak ⟨0, by omega⟩).1
  exact ae_eq_const_of_zero_weak_gradient hloc
    (fun l ψ hψ => by
      have h := (hweak0 l).2.2 ψ hψ
      simpa only [Measure.restrict_univ, Pi.zero_apply, zero_mul,
        integral_zero, neg_zero] using h)

/-- A weak potential of a gradient that has a potential square integrable on a ball is square
integrable on that ball. -/
private theorem memLp_ball_of_hasWeakGradient_rcd (hd : 2 ≤ d) {f₁ f₂ : Vec d → ℝ}
    {g : Vec d → Vec d} (h₁ : HasWeakGradient Set.univ f₁ g) (h₂ : HasWeakGradient Set.univ f₂ g)
    {R : ℝ} (hf₂ : MemLp f₂ 2 (volume.restrict (ball 0 R))) :
    MemLp f₁ 2 (volume.restrict (ball 0 R)) := by
  obtain ⟨c, hc⟩ := ae_sub_const_rcd hd h₁ h₂
  have : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) R)) :=
    isFiniteMeasure_restrict.mpr (volume_ball_ne_top' 0 R)
  refine (hf₂.add (memLp_const c)).ae_eq ?_
  filter_upwards [ae_restrict_of_ae hc] with x hx
  have hx' : f₁ x - f₂ x = c := hx
  show f₂ x + c = f₁ x
  linarith

/-- The skew part of a matrix has at most its Frobenius norm. -/
private theorem frobeniusSq_le_of_skew_rcd {M N : Mat d}
    (hN : ∀ i j, N i j = (M i j - M j i) / 2) : frobeniusSq N ≤ frobeniusSq M := by
  have hsw : ∑ i, ∑ j, M j i * M j i = frobeniusSq M := by
    unfold frobeniusSq
    exact Finset.sum_comm
  have key : frobeniusSq N ≤ (frobeniusSq M + ∑ i, ∑ j, M j i * M j i) / 2 := by
    unfold frobeniusSq
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [hN]
    nlinarith [sq_nonneg (M i j + M j i)]
  rw [hsw] at key
  linarith

private theorem measurable_frobeniusSq_rcd {α : Type*} [MeasurableSpace α] {U : α → Mat d}
    (hU : Measurable U) : Measurable fun x => frobeniusSq (U x) := by
  have hcont (i j : Fin d) : Continuous (fun M : Mat d => M i j) := by
    change Continuous (fun M : Fin d → Fin d → ℝ => M i j)
    exact (continuous_apply j).comp (continuous_apply i)
  unfold frobeniusSq
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
  have h : Measurable fun x => U x i j := (hcont i j).measurable.comp hU
  exact h.mul h

/-- **Measurability of a cell norm** of a jointly measurable field. -/
theorem measurable_sqrt_setIntegral_of_measurable {g : CoefficientField d Λ → Vec d → ℝ}
    (hg : Measurable (fun p : CoefficientField d Λ × Vec d => g p.1 p.2)) (A : Set (Vec d)) :
    Measurable (fun a => Real.sqrt (∫ x in A, g a x)) :=
  (hg.stronglyMeasurable.integral_prod_right' (ν := volume.restrict A)).measurable.sqrt

theorem latticeShift_zero_eq : latticeShift (0 : LatticeIndex d) = 0 := by
  funext i
  simp [latticeShift]

theorem translate_latticeShift_zero (a : CoefficientField d Λ) :
    translate (latticeShift (0 : LatticeIndex d)) a = a := by
  rw [latticeShift_zero_eq]
  rcases a with ⟨f, h1, h2, h3⟩
  simp only [translate, zero_add]

theorem latticeCell_one_zero_eq_unitCell : latticeCell 1 (0 : LatticeIndex d) = unitCell d := by
  rw [latticeCell_one_eq_translate_unitCell, latticeShift_zero_eq]
  simp

/-- The corrector gradient of the linearized data at `e_k / 2` is half that of `e_k`. -/
theorem linearize_grad_half_unitVector_rcd {P : Measure (CoefficientField d Λ)}
    (H : HomogenizationData P) (k : Fin d) (a : CoefficientField d Λ) :
    (H.linearize.corrector ((1 / 2 : ℝ) • unitVector k)).grad a =
      fun x => (1 / 2 : ℝ) • (H.corrector (unitVector k)).grad a x := by
  funext x
  rw [HomogenizationData.linearize_grad, Finset.sum_eq_single k
    (fun j _ hj => by simp [unitVector, hj]) (by simp)]
  simp [unitVector]

/-! ## Linear combinations of the coordinate flux correctors (as in `Bridge.lean`) -/

/-- A finite combination of weak divergences: `div (∑ cᵢ Fᵢ) = ∑ cᵢ hᵢ`. -/
private theorem hasWeakDivergence_sum_smul_rcd {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    {F : ι → Vec d → Vec d} {h : ι → Vec d → ℝ}
    (H : ∀ i ∈ s, HasWeakDivergence Set.univ (F i) (h i)) :
    HasWeakDivergence Set.univ (fun x => ∑ i ∈ s, c i • F i x) (fun x => ∑ i ∈ s, c i * h i x) := by
  classical
  revert H
  induction s using Finset.induction_on with
  | empty =>
    intro _
    simpa only [Finset.sum_empty] using hasWeakDivergence_const (0 : Vec d)
  | insert i s hi ih =>
    intro H
    have h1 := hasWeakDivergence_add
      (hasWeakDivergence_const_smul (H i (Finset.mem_insert_self i s)) (c i))
      (ih fun j hj => H j (Finset.mem_insert_of_mem hj))
    simpa only [Finset.sum_insert hi] using h1

/-- The rows of the linearly combined flux correctors have the divergence of (6.6). -/
theorem hasWeakDivergence_linearizedFluxCorrector_row_rcd
    {P : Measure (CoefficientField d Λ)} (H : HomogenizationData P)
    (S : ∀ i : Fin d, FluxCorrector (H.corrector (unitVector i))) (a : CoefficientField d Λ)
    (hdiv : ∀ i j : Fin d, HasWeakDivergence Set.univ (fun x k => (S i).potential a x j k)
      (fun x => ((a x).mulVec (unitVector i + (H.corrector (unitVector i)).grad a x)) j -
        (H.homogenized.mulVec (unitVector i)) j))
    (e : Vec d) (j : Fin d) :
    HasWeakDivergence Set.univ (fun x k => (H.linearizedFluxCorrector S e).potential a x j k)
      (fun x => ((a x).mulVec (e + (H.linearize.corrector e).grad a x)) j -
        (H.homogenized.mulVec e) j) := by
  classical
  have h := hasWeakDivergence_sum_smul_rcd Finset.univ (fun i => e i) (fun i _ => hdiv i j)
  refine h.congr_ae (Filter.Eventually.of_forall fun x => ?_)
    (Filter.Eventually.of_forall fun x => ?_)
  · funext k
    simp only [HomogenizationData.linearizedFluxCorrector_potential, Matrix.sum_apply,
      Matrix.smul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  · have he : e + (H.linearize.corrector e).grad a x =
        ∑ i : Fin d, e i • (unitVector i + (H.corrector (unitVector i)).grad a x) := by
      rw [HomogenizationData.linearize_grad]
      simp only [smul_add, Finset.sum_add_distrib, sum_smul_unitVector_eq]
    have hbar : H.homogenized.mulVec e =
        ∑ i : Fin d, e i • H.homogenized.mulVec (unitVector i) := by
      calc H.homogenized.mulVec e = H.homogenized.mulVec (∑ i : Fin d, e i • unitVector i) := by
            rw [sum_smul_unitVector_eq]
        _ = _ := by
            rw [Matrix.mulVec_sum]
            exact Finset.sum_congr rfl fun i _ => Matrix.mulVec_smul _ _ _
    beta_reduce
    rw [he, hbar]
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, mul_sub, Finset.sum_sub_distrib]

/-- Linear combinations of skew-symmetric coordinate flux potentials are skew-symmetric. -/
theorem linearizedFluxCorrector_potential_swap_rcd {P : Measure (CoefficientField d Λ)}
    (H : HomogenizationData P) (S : ∀ i : Fin d, FluxCorrector (H.corrector (unitVector i)))
    (hskew : ∀ (i : Fin d) (a : CoefficientField d Λ) (x : Vec d) (j k : Fin d),
      (S i).potential a x k j = -(S i).potential a x j k)
    (e : Vec d) (a : CoefficientField d Λ) (x : Vec d) (j k : Fin d) :
    (H.linearizedFluxCorrector S e).potential a x k j =
      -(H.linearizedFluxCorrector S e).potential a x j k := by
  simp only [HomogenizationData.linearizedFluxCorrector_potential, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [hskew i a x j k]; ring

/-! ## Existence for `Λ > 1` -/

/-- **The stationary correctors for `Λ > 1`, `d ≥ 3`**: Lemma 6.1 with the stationary potentials of
(4.5) and the stationary flux correctors of (6.14), the bounds (4.5), (3.87) and (6.14). -/
theorem exists_stationaryCorrectorFields_of_one_lt (hd : 3 ≤ d) (hΛ : 1 < Λ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      Nonempty (StationaryCorrectorFields P δ C) := by
  classical
  obtain ⟨δ₁, C₁, hδ₁, hC₁, h45⟩ := theorem_4_1_stationaryCorrector hd hΛ
  obtain ⟨s₂, C₂, hs₂, hC₂, h614⟩ := proposition_6_2_stationary d hd Λ hΛ
  obtain ⟨ε₃, C₃, hε₃, hC₃, h387⟩ := exists_corrector_grad_lattice_cell_tail d (by omega) Λ hΛ
  have hd2 : 2 ≤ d := by omega
  set δ : ℝ := min δ₁ (min (s₂ - 2) ε₃)
  have hδ : 0 < δ := lt_min hδ₁ (lt_min (by linarith) hε₃)
  have hδ₁' : δ ≤ δ₁ := min_le_left _ _
  have hδ₂' : δ ≤ s₂ - 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₃' : δ ≤ ε₃ := (min_le_right _ _).trans (min_le_right _ _)
  set κ : ℝ := (2 * Real.exp 1 - 1) ^ (2 + δ)⁻¹
  have hκ : 0 < κ := Real.rpow_pos_of_pos (by linarith [Real.add_one_le_exp (1 : ℝ)]) _
  refine ⟨δ, κ * (2 * C₁ + C₂ + C₃), hδ, mul_pos hκ (by linarith), fun P hP => ?_⟩
  have : IsProbabilityMeasure P := hP.1
  have htrans : ∀ {X : CoefficientField d Λ → ℝ} {s θ : ℝ}, OsBound P X s θ → 2 + δ ≤ s →
      θ ≤ 2 * C₁ + C₂ + C₃ → OsBound P X (2 + δ) (κ * (2 * C₁ + C₂ + C₃)) :=
    fun h hs hθ => (h.mono_exponent (by linarith) hs).mono_scale
      (mul_le_mul_of_nonneg_left hθ hκ.le)
  obtain ⟨H⟩ := homogenizationDataExists d hd2 Λ hΛ P hP
  have hH : H.homogenized = homogenizedMatrix P :=
    H.homogenized_eq_homogenizedMatrix hP (by linarith)
  have hunit (i : Fin d) : euclideanNorm (unitVector i) = 1 := by
    simp [euclideanNorm, euclideanSq, dot, unitVector, Pi.single_apply]
  have hhalf (i : Fin d) : euclideanNorm ((1 / 2 : ℝ) • unitVector i) < 1 := by
    have hsq : euclideanSq ((1 / 2 : ℝ) • unitVector i) = (1 / 2) ^ 2 := by
      simp only [euclideanSq, dot, unitVector, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
      norm_num
    rw [euclideanNorm, hsq, Real.sqrt_sq (by norm_num)]
    norm_num
  -- (4.5) at `e_k / 2` for the linearized data.
  choose ψ hψst hψw hψint _ _ hψos _ using
    fun i : Fin d => h45 P hP H.linearize ((1 / 2 : ℝ) • unitVector i) (hhalf i)
  -- (6.14) for the coordinate correctors.
  choose T _ hTst _ hTint hTos _ using fun i : Fin d =>
    h614 P hP (unitVector i) (hunit i) (H.corrector (unitVector i))
      (Classical.choice (nonempty_fluxCorrector_printed hd2 hΛ hP (hunit i) (H.corrector (unitVector i))))
  -- (3.87) on unit lattice cells.
  obtain ⟨W, -, hWos, hWcell⟩ := h387 P hP
  -- The corrector `φ_{e_k} = 2 ψ_k` has the gradient of the coordinate corrector.
  have hφw : ∀ᵐ a ∂P, ∀ k : Fin d, HasWeakGradient Set.univ (fun x => 2 * ψ k a x)
      ((H.corrector (unitVector k)).grad a) := by
    refine ae_all_iff.mpr fun k => ?_
    filter_upwards [hψw k] with a ha
    rw [linearize_grad_half_unitVector_rcd] at ha
    convert ha.const_mul 2 using 1
    funext x
    simp only [smul_smul]
    norm_num
  -- The divergence of the flux correctors, as in `Bridge.lean`.
  have hdiv : ∀ᵐ a ∂P, ∀ i j : Fin d,
      HasWeakDivergence Set.univ (fun x k => (T i).skew.potential a x j k)
        (fun x => ((a x).mulVec (unitVector i + (H.corrector (unitVector i)).grad a x)) j -
          (H.homogenized.mulVec (unitVector i)) j) := by
    refine ae_all_iff.mpr fun i => ?_
    filter_upwards [(T i).ae_hasWeakDivergence_homogenized_all_slopes hd2 hΛ hP H,
      (T i).ae_add_transpose_eq_const] with a ha hsym j
    exact hasWeakDivergence_skew_row (σ := fun x => (T i).potential a x)
      (f := fun j x => ((a x).mulVec (unitVector i + (H.corrector (unitVector i)).grad a x)) j -
        (H.homogenized.mulVec (unitVector i)) j) ha hsym j
  have hskewle : ∀ (i : Fin d) (a : CoefficientField d Λ) (x : Vec d),
      frobeniusSq ((T i).skew.potential a x) ≤ frobeniusSq ((T i).potential a x) :=
    fun i a x => frobeniusSq_le_of_skew_rcd fun _ _ => rfl
  have hskewm : ∀ i : Fin d, Measurable (fun p : CoefficientField d Λ × Vec d =>
      frobeniusSq ((T i).skew.potential p.1 p.2)) :=
    fun i => measurable_frobeniusSq_rcd (T i).skew.measurable_potential
  have hgradm : ∀ i : Fin d, Measurable (fun p : CoefficientField d Λ × Vec d =>
      euclideanSq ((H.corrector (unitVector i)).grad p.1 p.2)) :=
    fun i => continuous_euclideanSq.measurable.comp (H.corrector (unitVector i)).measurable_grad
  refine ⟨{
    φ := fun k a x => 2 * ψ k a x
    Dφ := fun k => (H.corrector (unitVector k)).grad
    S := fun k => (T k).skew.potential
    DS := fun k => (T k).skew.grad
    stationary_φ := fun k => ⟨(hψst k).1.const_mul 2, fun z => by
      filter_upwards [(hψst k).2 z] with a ha
      filter_upwards [ha] with x hx
      simp only [hx]⟩
    stationary_Dφ := fun k =>
      ⟨(H.corrector (unitVector k)).measurable_grad, (H.corrector (unitVector k)).stationary⟩
    stationary_S := fun k => ⟨(T k).skew.measurable_potential, fun z => by
      filter_upwards [hTst k] with a ha
      refine Filter.Eventually.of_forall fun x => ?_
      ext i j
      simp only [FluxCorrector.skew, ha z x]⟩
    ae_correctorData := ?_
    integrableOn_φ := fun k => by
      filter_upwards [hψint k] with a ha
      have h2 : IntegrableOn (fun x => (2 : ℝ) ^ 2 * ψ k a x ^ 2) (unitCell d) :=
        Integrable.const_mul ha _
      simpa only [mul_pow] using h2
    integrableOn_Dφ := fun k => by
      filter_upwards [hWcell (unitVector k) (hunit k) (H.corrector (unitVector k))] with a ha
      simpa only [latticeCell_one_zero_eq_unitCell] using (ha 0).1
    integrableOn_S := fun k => by
      filter_upwards [hTint k] with a ha
      refine Integrable.mono' ha ((hskewm k).comp measurable_prodMk_left).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (frobeniusSq_nonneg _)]
      exact hskewle k a x
    osBound_φ := fun k => by
      have hfun : (fun a => Real.sqrt (∫ x in unitCell d, (2 * ψ k a x) ^ 2)) =
          fun a => 2 * Real.sqrt (∫ x in unitCell d, ψ k a x ^ 2) := by
        funext a
        simp only [mul_pow]
        rw [integral_const_mul, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2),
          Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      show OsBound P (fun a => Real.sqrt (∫ x in unitCell d, (2 * ψ k a x) ^ 2)) (2 + δ)
        (κ * (2 * C₁ + C₂ + C₃))
      rw [hfun]
      exact htrans ((hψos k).const_mul two_pos) (by linarith) (by linarith)
    osBound_Dφ := fun k => by
      have hW0 := hWos 0
      simp only [translate_latticeShift_zero] at hW0
      refine htrans (hW0.of_le_ae
        (measurable_sqrt_setIntegral_of_measurable
          (g := fun a x => euclideanSq ((H.corrector (unitVector k)).grad a x)) (hgradm k)
          (unitCell d)) ?_) (by linarith)
        (by linarith)
      filter_upwards [hWcell (unitVector k) (hunit k) (H.corrector (unitVector k))] with a ha
      simpa only [latticeCell_one_zero_eq_unitCell, translate_latticeShift_zero] using (ha 0).2
    osBound_S := fun k => by
      refine htrans ((hTos k).of_le_ae
        (measurable_sqrt_setIntegral_of_measurable
          (g := fun a x => frobeniusSq ((T k).skew.potential a x)) (hskewm k)
          (unitCell d)) ?_) (by linarith)
        (by linarith)
      filter_upwards [hTint k] with a ha
      refine Real.sqrt_le_sqrt (integral_mono_of_nonneg
        (Filter.Eventually.of_forall fun x => frobeniusSq_nonneg _) ha
        (Filter.Eventually.of_forall fun x => hskewle k a x)) }⟩
  -- Lemma 6.1 almost surely, as in `Bridge.lean`.
  rw [← hH]
  filter_upwards [H.linearize_weak_data, H.ae_linearizedFluxCorrector fun i => (T i).skew,
    hdiv, hφw, ae_all_iff.mpr hψw] with a hlin hfl hdv hw hψa
  have hmem (k : Fin d) (R : ℝ) (hR : 0 < R) :
      MemLp (fun x => 2 * ψ k a x) 2 (volume.restrict (ball 0 R)) :=
    (memLp_ball_of_hasWeakGradient_rcd hd2 (hψa k)
      ((hlin ((1 / 2 : ℝ) • unitVector k)).1)
      ((hlin ((1 / 2 : ℝ) • unitVector k)).2.1 R hR).1).const_mul 2
  refine ⟨{
    φ := fun e x => ∑ k, e k * (2 * ψ k a x)
    Dφ := fun e => (H.linearize.corrector e).grad a
    S := fun e => (H.linearizedFluxCorrector (fun i => (T i).skew) e).potential a
    DS := fun e i j => (H.linearizedFluxCorrector (fun i => (T i).skew) e).grad a i j
    corrector_h1 := fun e _ => ⟨fun R hR => ⟨memLp_finsetSum Finset.univ fun k _ =>
        (hmem k R hR).const_mul (e k), ((hlin e).2.1 R hR).2⟩, by
      exact (HasWeakGradient.finsetSum Finset.univ (fun k => e k) fun k _ => hw k :)⟩
    corrector_divergence := fun e _ => (hlin e).2.2
    flux_h1 := fun e _ i j => ⟨fun R hR => (hfl e).2.1 R hR i j, (hfl e).1 i j⟩
    flux_skew := fun e _ x i j =>
      linearizedFluxCorrector_potential_swap_rcd H (fun i => (T i).skew)
        (fun i a x j k => (T i).skew_potential_apply_swap a x j k) e a x i j
    flux_divergence := fun e _ j =>
      hasWeakDivergence_linearizedFluxCorrector_row_rcd H (fun i => (T i).skew) a hdv e j },
    fun e x => rfl, fun e x => HomogenizationData.linearize_grad H e a x,
    fun e x => rfl, fun e i j x => rfl⟩


/-! ## Unit ellipticity -/

/-- At unit ellipticity `ā = 1` (as in `Bridge.lean`). -/
theorem homogenizedMatrix_eq_one_rcd {P : Measure (CoefficientField d 1)}
    (hP : LawHypotheses P) : homogenizedMatrix P = 1 := by
  refine eq_of_forall_dot_mulVec_eq (homogenizedMatrix_transpose hP zero_le_one)
    Matrix.transpose_one fun e => ?_
  have h1 := euclideanSq_le_dot_homogenizedMatrix hP zero_le_one e
  have h2 := (homogenizedMatrix_dot_bounds hP zero_le_one e).2
  rw [Matrix.one_mulVec]
  exact le_antisymm (by simpa only [one_mul, euclideanSq] using h2) h1

/-- **The stationary correctors at `Λ = 1`**: the field is the identity, `ā = 1`, and the zero
fields are correctors and flux correctors, with every bound. -/
theorem stationaryCorrectorFields_of_unit {P : Measure (CoefficientField d 1)}
    (hP : LawHypotheses P) {δ C : ℝ} (hδ : 0 < δ) (hC : 0 < C) :
    Nonempty (StationaryCorrectorFields P δ C) := by
  have : IsProbabilityMeasure P := hP.1
  have h0 : OsBound P (fun _ => (0 : ℝ)) (2 + δ) C := osBound_zero (by linarith) hC
  refine ⟨{
    φ := fun _ _ _ => 0
    Dφ := fun _ _ _ => 0
    S := fun _ _ _ => 0
    DS := fun _ _ _ _ _ => 0
    stationary_φ := fun _ => ⟨measurable_const, fun _ =>
      Filter.Eventually.of_forall fun _ => Filter.Eventually.of_forall fun _ => rfl⟩
    stationary_Dφ := fun _ => ⟨measurable_const, fun _ =>
      Filter.Eventually.of_forall fun _ => Filter.Eventually.of_forall fun _ => rfl⟩
    stationary_S := fun _ => ⟨measurable_const, fun _ =>
      Filter.Eventually.of_forall fun _ => Filter.Eventually.of_forall fun _ => rfl⟩
    ae_correctorData := Filter.Eventually.of_forall fun a => ?_
    integrableOn_φ := fun _ => Filter.Eventually.of_forall fun _ => by simp
    integrableOn_Dφ := fun _ => Filter.Eventually.of_forall fun _ => by
      simp [euclideanSq, dot]
    integrableOn_S := fun _ => Filter.Eventually.of_forall fun _ => by
      simp [frobeniusSq]
    osBound_φ := fun _ => by simpa using h0
    osBound_Dφ := fun _ => by simpa [euclideanSq, dot] using h0
    osBound_S := fun _ => by simpa [frobeniusSq] using h0 }⟩
  rw [homogenizedMatrix_eq_one_rcd hP]
  exact ⟨{
    φ := fun _ _ => 0
    Dφ := fun _ _ => 0
    S := fun _ _ => 0
    DS := fun _ _ _ _ => 0
    corrector_h1 := fun _ _ => ⟨fun _ _ => ⟨MemLp.zero, MemLp.zero⟩, hasWeakGradient_const 0⟩
    corrector_divergence := fun e _ =>
      (hasWeakDivergence_const e).congr_ae (Filter.Eventually.of_forall fun x => by
        simp [a.eq_one_of_unit_ellipticity x]) (ae_eq_refl _)
    flux_h1 := fun _ _ _ _ => ⟨fun _ _ => ⟨MemLp.zero, MemLp.zero⟩, hasWeakGradient_const 0⟩
    flux_skew := fun _ _ _ _ _ => by simp
    flux_divergence := fun e _ j =>
      (hasWeakDivergence_const (0 : Vec d)).congr_ae (Filter.Eventually.of_forall fun x => by
        funext k; simp) (Filter.Eventually.of_forall fun x => by
          simp [a.eq_one_of_unit_ellipticity x]) },
    fun _ _ => by simp, fun _ _ => by simp, fun _ _ => by simp, fun _ _ _ _ => by simp⟩

/-! ## The main statement -/

/-- **One measurable choice of stationary correctors**, `d ≥ 3`, `Λ ≥ 1`: there are `δ, C > 0`
depending only on `(d, Λ)` such that every law `P` satisfying `LawHypotheses` has stationary
corrector fields `φ_{e_k}`, `∇φ_{e_k}`, `S_{e_k}` whose linear combinations are correctors
(`CorrectorData a ā`) almost surely, with `‖φ_{e_k}‖_{L²(□₀)}`, `‖∇φ_{e_k}‖_{L²(□₀)}`,
`‖S_{e_k}‖_{L²(□₀)} ≤ O_{2+δ}(C)` ((4.5), (3.87), (6.14)). -/
theorem exists_stationaryCorrectorFields (hd : 3 ≤ d) (hΛ : 1 ≤ Λ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      Nonempty (StationaryCorrectorFields P δ C) := by
  rcases hΛ.eq_or_lt with rfl | hlt
  · exact ⟨1, 1, one_pos, one_pos, fun P hP => stationaryCorrectorFields_of_unit hP one_pos one_pos⟩
  · exact exists_stationaryCorrectorFields_of_one_lt hd hlt

/-! ## Lattice cells -/

/-- **Stationarity on lattice cells**: for a stationary random field `F` and every `g`, almost
surely `∫_{z + □₀} g(F(·, a)) = ∫_{□₀} g(F(·, T_z a))`. -/
theorem IsStationaryRandomField.ae_setIntegral_latticeCell_eq {S : Type*} [MeasurableSpace S]
    {P : Measure (CoefficientField d Λ)} {F : CoefficientField d Λ → Vec d → S}
    (hF : IsStationaryRandomField P F) (g : S → ℝ) (z : LatticeIndex d) :
    ∀ᵐ a ∂P, ∫ x in latticeCell 1 z, g (F a x) =
      ∫ x in unitCell d, g (F (translate (latticeShift z) a) x) := by
  filter_upwards [hF.2 z] with a ha
  rw [setIntegral_latticeCell_one, latticeCell_one_zero_eq_unitCell]
  exact integral_congr_ae (ae_restrict_of_ae (ha.mono fun x hx => congrArg g hx))

/-- **Square integrability on every lattice cell** of a stationary random field that is square
integrable on the unit cell almost surely. -/
theorem IsStationaryRandomField.ae_integrableOn_latticeCell {S : Type*} [MeasurableSpace S]
    {P : Measure (CoefficientField d Λ)} (hP : LawHypotheses P)
    {F : CoefficientField d Λ → Vec d → S} (hF : IsStationaryRandomField P F) {g : S → ℝ}
    (h : ∀ᵐ a ∂P, IntegrableOn (fun x => g (F a x)) (unitCell d)) (z : LatticeIndex d) :
    ∀ᵐ a ∂P, IntegrableOn (fun x => g (F a x)) (latticeCell 1 z) := by
  have hT : MeasurePreserving (translate (latticeShift z)) P P :=
    ⟨measurable_translateCoefficient _, hP.2.1 z⟩
  have h' : ∀ᵐ a ∂P,
      IntegrableOn (fun x => g (F (translate (latticeShift z) a) x)) (unitCell d) :=
    hT.quasiMeasurePreserving.ae h
  filter_upwards [h', hF.2 z] with a ha hst
  have hshift : IntegrableOn (fun x => g (F a (x + latticeShift z))) (latticeCell 1 0) := by
    rw [latticeCell_one_zero_eq_unitCell]
    exact Integrable.congr ha (ae_restrict_of_ae (hst.mono fun x hx => (congrArg g hx).symm))
  have hmp := measurePreserving_add_right (volume : Measure (Vec d)) (latticeShift z)
  rw [← preimage_add_latticeCell_one z] at hshift
  exact (hmp.integrableOn_comp_preimage (measurableEmbedding_addRight _)
    (f := fun x => g (F a x))).1 hshift

/-- **The `O_s` bound on every lattice cell** of a stationary random field, from the bound on the
unit cell and the stationarity of the law. -/
theorem IsStationaryRandomField.osBound_sqrt_latticeCell {S : Type*} [MeasurableSpace S]
    {P : Measure (CoefficientField d Λ)} (hP : LawHypotheses P)
    {F : CoefficientField d Λ → Vec d → S} (hF : IsStationaryRandomField P F) {g : S → ℝ}
    (hg : Measurable g) {s θ : ℝ}
    (h : OsBound P (fun a => Real.sqrt (∫ x in unitCell d, g (F a x))) s θ)
    (z : LatticeIndex d) :
    OsBound P (fun a => Real.sqrt (∫ x in latticeCell 1 z, g (F a x))) s θ := by
  have hT : MeasurePreserving (translate (latticeShift z)) P P :=
    ⟨measurable_translateCoefficient _, hP.2.1 z⟩
  refine (h.comp_measurePreserving hT).of_le_ae
    (measurable_sqrt_setIntegral_of_measurable (g := fun a x => g (F a x))
      (hg.comp hF.1) _) ?_
  filter_upwards [hF.ae_setIntegral_latticeCell_eq g z] with a ha
  exact (congrArg Real.sqrt ha).le

namespace StationaryCorrectorFields

variable {P : Measure (CoefficientField d Λ)} {δ C : ℝ}

/-- `‖φ_{e_k}‖_{L²(z + □₀)} ≤ O_{2+δ}(C)` on every unit lattice cell. -/
theorem osBound_φ_latticeCell (R : StationaryCorrectorFields P δ C) (hP : LawHypotheses P)
    (k : Fin d) (z : LatticeIndex d) :
    OsBound P (fun a => Real.sqrt (∫ x in latticeCell 1 z, R.φ k a x ^ 2)) (2 + δ) C :=
  (R.stationary_φ k).osBound_sqrt_latticeCell hP (g := fun t => t ^ 2) (measurable_id.pow_const 2)
    (R.osBound_φ k) z

/-- `‖∇φ_{e_k}‖_{L²(z + □₀)} ≤ O_{2+δ}(C)` on every unit lattice cell. -/
theorem osBound_Dφ_latticeCell (R : StationaryCorrectorFields P δ C) (hP : LawHypotheses P)
    (k : Fin d) (z : LatticeIndex d) :
    OsBound P (fun a => Real.sqrt (∫ x in latticeCell 1 z, euclideanSq (R.Dφ k a x))) (2 + δ) C :=
  (R.stationary_Dφ k).osBound_sqrt_latticeCell hP continuous_euclideanSq.measurable
    (R.osBound_Dφ k) z

/-- `‖S_{e_k}‖_{L²(z + □₀)} ≤ O_{2+δ}(C)` on every unit lattice cell. -/
theorem osBound_S_latticeCell (R : StationaryCorrectorFields P δ C) (hP : LawHypotheses P)
    (k : Fin d) (z : LatticeIndex d) :
    OsBound P (fun a => Real.sqrt (∫ x in latticeCell 1 z, frobeniusSq (R.S k a x))) (2 + δ) C :=
  (R.stationary_S k).osBound_sqrt_latticeCell hP (measurable_frobeniusSq_rcd measurable_id)
    (R.osBound_S k) z

/-- Almost surely, `φ_{e_k}` is square integrable on every unit lattice cell. -/
theorem ae_integrableOn_φ_latticeCell (R : StationaryCorrectorFields P δ C)
    (hP : LawHypotheses P) :
    ∀ᵐ a ∂P, ∀ k : Fin d, ∀ z : LatticeIndex d,
      IntegrableOn (fun x => R.φ k a x ^ 2) (latticeCell 1 z) :=
  ae_all_iff.mpr fun k => ae_all_iff.mpr fun z =>
    (R.stationary_φ k).ae_integrableOn_latticeCell hP (g := fun t => t ^ 2) (R.integrableOn_φ k) z

/-- Almost surely, `∇φ_{e_k}` is square integrable on every unit lattice cell. -/
theorem ae_integrableOn_Dφ_latticeCell (R : StationaryCorrectorFields P δ C)
    (hP : LawHypotheses P) :
    ∀ᵐ a ∂P, ∀ k : Fin d, ∀ z : LatticeIndex d,
      IntegrableOn (fun x => euclideanSq (R.Dφ k a x)) (latticeCell 1 z) :=
  ae_all_iff.mpr fun k => ae_all_iff.mpr fun z =>
    (R.stationary_Dφ k).ae_integrableOn_latticeCell hP (g := euclideanSq) (R.integrableOn_Dφ k) z

/-- Almost surely, `S_{e_k}` is square integrable on every unit lattice cell. -/
theorem ae_integrableOn_S_latticeCell (R : StationaryCorrectorFields P δ C)
    (hP : LawHypotheses P) :
    ∀ᵐ a ∂P, ∀ k : Fin d, ∀ z : LatticeIndex d,
      IntegrableOn (fun x => frobeniusSq (R.S k a x)) (latticeCell 1 z) :=
  ae_all_iff.mpr fun k => ae_all_iff.mpr fun z =>
    (R.stationary_S k).ae_integrableOn_latticeCell hP (g := frobeniusSq) (R.integrableOn_S k) z

end StationaryCorrectorFields

/-- The coordinate slope picks one term of a linear combination: `∑ₖ (e_j)ₖ fₖ = f_j`. -/
theorem sum_unitVector_smul_eq {E : Type*} [AddCommMonoid E] [Module ℝ E] (j : Fin d)
    (f : Fin d → E) : ∑ k, (unitVector j : Vec d) k • f k = f j := by
  rw [Finset.sum_eq_single j (fun k _ hk => by simp [unitVector, hk]) (by simp)]
  simp [unitVector]

/-- The coordinate slope picks one term of a linear combination: `∑ₖ (e_j)ₖ fₖ = f_j`. -/
theorem sum_unitVector_mul_eq (j : Fin d) (f : Fin d → ℝ) :
    ∑ k, (unitVector j : Vec d) k * f k = f j :=
  sum_unitVector_smul_eq j f

end QSH
