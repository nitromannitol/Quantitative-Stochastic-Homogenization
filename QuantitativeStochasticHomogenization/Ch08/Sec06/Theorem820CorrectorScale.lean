import QuantitativeStochasticHomogenization.Ch08.Sec06.Theorem820Instantiation
import QuantitativeStochasticHomogenization.Ch06.Sec02.Bridge
import QuantitativeStochasticHomogenization.Ch04.Sec04.TranslatedCorrectorBounds
import QuantitativeStochasticHomogenization.Ch06.Sec01.Proposition62OscillationAssembly
import QuantitativeStochasticHomogenization.Ch03.Sec04.Proposition321Printed3
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorPotentialTranslation
import QuantitativeStochasticHomogenization.AppC.GehringBallEstimates
import QuantitativeStochasticHomogenization.Ch04.Sec04.TranslatedCorrectorBoundsLemma317
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorPrinted

/-!
# Theorem 8.20: (3.85) and (6.13) above the lattice scale, from the library

Armstrong–Kuusi–Mourrat, Section 8.6, proof of Theorem 8.20 (pp. 340–341), with the minimal
scales of Remark 8.14 (pp. 322–323). The proof of Theorem 8.20 uses (3.85) (Lemma 3.17) and
(6.13) (Proposition 6.2) at every centre `y`, above `X_{(σ+d)/2}(y)`. This file derives them for the
given homogenization data `S`, which reduces the named input `Theorem820ScaleInputs` of
`Theorem820Instantiation.lean` to (3.94), (8.52) and (E.8) (`Theorem820NamedScaleInputs`).

* `ae_exists_correctorData_of_fluxCorrectors`: almost surely, a `CorrectorData` whose potentials at
  the unit slopes are those of `S` and whose flux correctors at the unit slopes are the skew
  representatives of given flux correctors `T`. The construction is the one of
  `Ch06/Sec02/Bridge.lean` (its private helpers are restated here) with `S` in place of the
  homogenization data chosen there.
* `sqrt_setAverage_sq_sub_le_of_integral`: a bound of `∫_{B_ρ(z)} (f - c)²` gives the centred
  `L̲²` norm of `f` on every ball `B_r(y) ⊆ B_ρ(z)`.
* `exists_lattice_correctorL2Above`: (3.85) at every `y` above the lattice scale, from
  `exists_translated_corrector_bounds` (Lemma 3.17 at the lattice points `z`, radius `2r`, with
  `|y - z| ⩽ d ⩽ r`).
* `exists_lattice_fluxCorrectorL2Above`: (6.13) at every `y` above the lattice scale, from (6.13)
  at the origin by the printed route of Proposition 6.2 (`exists_fluxCorrector_oscillation_rate`
  for `S` itself, with the rate of Proposition 3.21 for every homogenization data,
  `proposition_3_21_printed_rate_forall`), applied to the skew representatives of the given flux
  correctors, transported to the lattice points by stationarity
  (`FluxCorrector.ae_potential_add_latticeShift`).
* `theorem820ScaleInputs_of_named`: the three lattice families combined by their maximum.

Inputs: (3.85) comes from `exists_translated_corrector_bounds`, which is proved from the printed
Lemma 3.17 (`exists_corrector_bounds`, `Ch03/Sec04/Lemma317AllCorrectors.lean`). (6.13) comes
from the printed route of Proposition 6.2 (`exists_fluxCorrector_oscillation_rate`, the assembly
of `proposition_6_2_oscillation`, with the rate of `proposition_3_21_printed_rate_forall`). Known
inputs of both still on the high-contrast route (Armstrong–Kuusi–Loher): see
CORRESPONDENCE.md, section
'Lemma 3.17, Lemma 6.1 and Proposition 6.2: sublinearity of the correctors'. This file adds no route change of its own: the
passage from the lattice points to every centre is the book's (Remark 8.14).
-/

open MeasureTheory Set Filter

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ} {P : Measure (CoefficientField d Λ)}

/-! ## Unit slopes -/

theorem sum_unitVector_smul_t820 {M : Type*} [AddCommMonoid M] [Module ℝ M] (k : Fin d)
    (f : Fin d → M) : ∑ i, (unitVector k : Vec d) i • f i = f k := by
  rw [Finset.sum_eq_single k (fun i _ hik => ?_) (fun h => absurd (Finset.mem_univ k) h)]
  · simp [unitVector]
  · simp [unitVector, hik]

/-! ## `CorrectorData` from the given homogenization data -/

private theorem hasWeakDivergence_sum_smul_t820 {ι : Type*} (s : Finset ι) (c : ι → ℝ)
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

private theorem hasWeakDivergence_linearizedFluxCorrector_row_t820 (H : HomogenizationData P)
    (S : ∀ i : Fin d, FluxCorrector (H.corrector (unitVector i))) (a : CoefficientField d Λ)
    (hdiv : ∀ i j : Fin d, HasWeakDivergence Set.univ (fun x k => (S i).potential a x j k)
      (fun x => ((a x).mulVec (unitVector i + (H.corrector (unitVector i)).grad a x)) j -
        (H.homogenized.mulVec (unitVector i)) j))
    (e : Vec d) (j : Fin d) :
    HasWeakDivergence Set.univ (fun x k => (H.linearizedFluxCorrector S e).potential a x j k)
      (fun x => ((a x).mulVec (e + (H.linearize.corrector e).grad a x)) j -
        (H.homogenized.mulVec e) j) := by
  classical
  have h := hasWeakDivergence_sum_smul_t820 Finset.univ (fun i => e i) (fun i _ => hdiv i j)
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

private theorem linearizedFluxCorrector_potential_swap_t820 (H : HomogenizationData P)
    (S : ∀ i : Fin d, FluxCorrector (H.corrector (unitVector i)))
    (hskew : ∀ (i : Fin d) (a : CoefficientField d Λ) (x : Vec d) (j k : Fin d),
      (S i).potential a x k j = -(S i).potential a x j k)
    (e : Vec d) (a : CoefficientField d Λ) (x : Vec d) (j k : Fin d) :
    (H.linearizedFluxCorrector S e).potential a x k j =
      -(H.linearizedFluxCorrector S e).potential a x j k := by
  simp only [HomogenizationData.linearizedFluxCorrector_potential, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [hskew i a x j k]; ring

/-- **`CorrectorData` from the given homogenization data** (the construction of
`Ch06/Sec02/Bridge.lean`, whose helpers are private there, with `H` given): for flux correctors
`T i` of the coordinate correctors of `H`, almost surely there is `CorrectorData a ā` whose
potentials at `e_k` are those of `H` and whose flux correctors at `e_k` are the skew
representatives of `T k`; its gradients at `e_k` are those of `H`. -/
theorem ae_exists_correctorData_of_fluxCorrectors (hd : 2 ≤ d) (hΛ : 1 < Λ) (hP : LawHypotheses P)
    (H : HomogenizationData P) (T : ∀ i : Fin d, FluxCorrector (H.corrector (unitVector i))) :
    ∀ᵐ a ∂P, ∃ cd : CorrectorData a (homogenizedMatrix P),
      (∀ k : Fin d, cd.φ (unitVector k) = (H.corrector (unitVector k)).potential a) ∧
      (∀ k : Fin d, cd.S (unitVector k) = (T k).skew.potential a) ∧
      ∀ k : Fin d, cd.Dφ (unitVector k) = (H.corrector (unitVector k)).grad a := by
  classical
  have hH : H.homogenized = homogenizedMatrix P :=
    H.homogenized_eq_homogenizedMatrix hP (by linarith)
  have hdiv : ∀ᵐ a ∂P, ∀ i j : Fin d,
      HasWeakDivergence Set.univ (fun x k => (T i).skew.potential a x j k)
        (fun x => ((a x).mulVec (unitVector i + (H.corrector (unitVector i)).grad a x)) j -
          (H.homogenized.mulVec (unitVector i)) j) := by
    refine ae_all_iff.mpr fun i => ?_
    filter_upwards [(T i).ae_hasWeakDivergence_homogenized_all_slopes hd hΛ hP H,
      (T i).ae_add_transpose_eq_const] with a ha hsym j
    exact hasWeakDivergence_skew_row (σ := fun x => (T i).potential a x)
      (f := fun j x => ((a x).mulVec (unitVector i + (H.corrector (unitVector i)).grad a x)) j -
        (H.homogenized.mulVec (unitVector i)) j) ha hsym j
  rw [← hH]
  filter_upwards [H.linearize_weak_data, H.ae_linearizedFluxCorrector fun i => (T i).skew,
    hdiv] with a hlin hfl hdv
  refine ⟨{
    φ := fun e => (H.linearize.corrector e).potential a
    Dφ := fun e => (H.linearize.corrector e).grad a
    S := fun e => (H.linearizedFluxCorrector (fun i => (T i).skew) e).potential a
    DS := fun e i j => (H.linearizedFluxCorrector (fun i => (T i).skew) e).grad a i j
    corrector_h1 := fun e _ => ⟨(hlin e).2.1, (hlin e).1⟩
    corrector_divergence := fun e _ => (hlin e).2.2
    flux_h1 := fun e _ i j => ⟨fun R hR => (hfl e).2.1 R hR i j, (hfl e).1 i j⟩
    flux_skew := fun e _ x i j =>
      linearizedFluxCorrector_potential_swap_t820 H (fun i => (T i).skew)
        (fun i a x j k => (T i).skew_potential_apply_swap a x j k) e a x i j
    flux_divergence := fun e _ j =>
      hasWeakDivergence_linearizedFluxCorrector_row_t820 H (fun i => (T i).skew) a hdv e j },
    fun k => ?_, fun k => ?_, fun k => ?_⟩
  · funext x
    change ∑ i : Fin d, (unitVector k : Vec d) i * (H.corrector (unitVector i)).potential a x = _
    simpa only [smul_eq_mul] using
      sum_unitVector_smul_t820 k (fun i => (H.corrector (unitVector i)).potential a x)
  · funext x
    change ∑ i : Fin d, (unitVector k : Vec d) i • (T i).skew.potential a x = _
    exact sum_unitVector_smul_t820 k (fun i => (T i).skew.potential a x)
  · funext x
    change ∑ i : Fin d, (unitVector k : Vec d) i • (H.corrector (unitVector i)).grad a x = _
    exact sum_unitVector_smul_t820 k (fun i => (H.corrector (unitVector i)).grad a x)

/-! ## Transfer of a centred `L²` bound to smaller balls -/

/-- If `∫_{B_ρ(z)} (f - c)² ⩽ N` and `B_r(y) ⊆ B_ρ(z)`, then
`‖f - (f)_{B_r(y)}‖_{L̲²(B_r(y))} ⩽ (N/|B_r(y)|)^{1/2}` (the mean is the best constant). -/
theorem sqrt_setAverage_sq_sub_le_of_integral {f : Vec d → ℝ} {y z : Vec d} {r ρ c N : ℝ}
    (hr : 0 < r) (hsub : ball y r ⊆ ball z ρ) (hf : MemLp f 2 (volume.restrict (ball z ρ)))
    (hN : ∫ x in ball z ρ, (f x - c) ^ 2 ≤ N) :
    MemLp f 2 (volume.restrict (ball y r)) ∧
      scalarRms volume (ball y r) (fun x => f x - ⨍ w in ball y r, f w) ≤
        Real.sqrt (N / volume.real (ball y r)) := by
  have hf' : MemLp f 2 (volume.restrict (ball y r)) :=
    hf.mono_measure (Measure.restrict_mono hsub le_rfl)
  refine ⟨hf', ?_⟩
  unfold scalarRms
  apply Real.sqrt_le_sqrt
  have hV := volume_real_ball_pos y hr
  have : IsFiniteMeasure (volume.restrict (ball z ρ)) :=
    isFiniteMeasure_restrict.2 (volume_ball_ne_top' z ρ)
  have hint : IntegrableOn (fun x => (f x - c) ^ 2) (ball z ρ) :=
    (hf.sub (memLp_const c)).integrable_sq
  have h2 : ∫ x in ball y r, (f x - c) ^ 2 ≤ ∫ x in ball z ρ, (f x - c) ^ 2 :=
    setIntegral_mono_set hint (Eventually.of_forall fun x => sq_nonneg (f x - c))
      hsub.eventuallyLE
  have h1 := setAverage_sq_sub_setAverage_le (volume_ball_ne_zero' y hr)
    (volume_ball_ne_top' y r) hf' c
  calc ⨍ x in ball y r, (f x - ⨍ w in ball y r, f w) ^ 2
      ≤ ⨍ x in ball y r, (f x - c) ^ 2 := h1
    _ = (volume.real (ball y r))⁻¹ * ∫ x in ball y r, (f x - c) ^ 2 := by
        rw [setAverage_eq, smul_eq_mul]
    _ ≤ (volume.real (ball y r))⁻¹ * N :=
        mul_le_mul_of_nonneg_left (h2.trans hN) (inv_nonneg.2 hV.le)
    _ = N / volume.real (ball y r) := by rw [inv_mul_eq_div]

/-- The nearest lattice point and the lattice scale: if `Y ⩾ 1` and the supremum is finite, then
for `r ⩾ latticeSupScale Y y` there is a lattice point `v` with `|y - v| ⩽ d ⩽ r` and
`Y(v) ⩽ r` and `2dY(v) - d ⩽ r`. -/
theorem exists_latticeShift_near_le_scale (hd : 2 ≤ d) {Y : LatticeIndex d → ℝ}
    (hY : ∀ z, 1 ≤ Y z)
    (hb : BddAbove (range fun z => 2 * d * Y z - euclideanNorm (latticeShift z))) {y : Vec d}
    {r : ℝ} (hr : latticeSupScale Y y ≤ r) :
    ∃ m : LatticeIndex d, euclideanNorm (y - latticeShift m) ≤ d ∧ (d : ℝ) ≤ r ∧
      Y m ≤ r ∧ 2 * d * Y m - d ≤ r := by
  obtain ⟨m, hm⟩ := exists_latticeShift_near y
  have hL : 2 * d * Y m - euclideanNorm (y - latticeShift m) ≤ latticeSupScale Y y := by
    unfold latticeSupScale
    exact le_ciSup (bddAbove_supTerm_of_origin hb y) m
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 := hY m
  have hm2 : 2 * d * Y m - d ≤ r := by linarith
  refine ⟨m, hm, by nlinarith, by nlinarith, hm2⟩

/-! ## (3.85) above the lattice scale -/

/-- **(3.85) at every centre above the lattice scale** (Lemma 3.17 at the lattice points,
`exists_translated_corrector_bounds`): there are `β, K > 0` such that for `s ∈ (0, d)`, every law
and homogenization data `S`, there is a lattice family `Y ⩾ 1`, `Y(z) ≤ O_s(C₁)`, such that
almost surely, if the lattice supremum is finite, (3.85) holds at every `y` above
`latticeSupScale Y y` with exponent `β(d - s)`. -/
theorem exists_lattice_correctorL2Above (hd : 2 ≤ d) (hΛ : 1 < Λ) :
    ∃ β K : ℝ, 0 < β ∧ 0 < K ∧ ∀ s : ℝ, 0 < s → s < d → ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P → ∀ S : HomogenizationData P,
      ∃ Y : CoefficientField d Λ → LatticeIndex d → ℝ, (∀ a z, 1 ≤ Y a z) ∧
        (∀ z, OsBound P (fun a => Y a z) s C₁) ∧
        ∀ᵐ a ∂P, BddAbove (range fun z => 2 * d * Y a z - euclideanNorm (latticeShift z)) →
          ∀ y, CorrectorL2Above (fun e => (S.corrector e).potential a) y
            (latticeSupScale (Y a) y) (β * ((d : ℝ) - s)) K := by
  obtain ⟨β, C, hβ, hC, hT⟩ := exists_translated_corrector_bounds hd hΛ
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨β, 4 * 2 ^ d * C, hβ, by positivity, fun s hs hsd => ?_⟩
  obtain ⟨Cs, hCs, hT1⟩ := hT s hs hsd
  refine ⟨(1 + d) * Cs, by positivity, fun P hP S => ?_⟩
  choose X hXm hXos hX1 hXae using fun m : LatticeIndex d => hT1 P hP S (latticeShift m)
  refine ⟨fun a m => X m a + d, fun a m => by linarith [hX1 m a], fun m => ?_, ?_⟩
  · refine ((hXos m).const_mul (by positivity : (0 : ℝ) < 1 + d)).of_le
      ((hXm m).add_const _) fun a => ?_
    have := hX1 m a
    nlinarith
  have hloc := ae_all_iff.2 fun i : Fin d =>
    (S.corrector (unitVector i)).locally_square_integrable
  filter_upwards [ae_all_iff.2 hXae, hloc] with a ha hl hbdd y r hr k
  obtain ⟨m, hm, hdr, hXr, -⟩ := exists_latticeShift_near_le_scale hd
    (Y := fun m => X m a + d) (fun m => by linarith [hX1 m a]) hbdd hr
  set v := latticeShift m with hv
  set θ := β * ((d : ℝ) - s) with hθ
  have hr0 : 0 < r := by linarith
  have h2r : X m a + d ≤ 2 * r := by linarith
  obtain ⟨⟨c, hc⟩, -⟩ := ha m k (2 * r) h2r
  have hsub : ball y r ⊆ ball v (2 * r) := ball_subset_ball_of_add_le (by linarith)
  have hnv : 0 ≤ euclideanNorm v := Real.sqrt_nonneg _
  have hmem : MemLp ((S.corrector (unitVector k)).potential a) 2
      (volume.restrict (ball v (2 * r))) :=
    ((hl k (euclideanNorm v + 2 * r) (by linarith)).1).mono_measure
      (Measure.restrict_mono (ball_subset_ball_of_add_le (by rw [sub_zero])) le_rfl)
  obtain ⟨hM, hrms⟩ := sqrt_setAverage_sq_sub_le_of_integral hr0 hsub hmem hc
  refine ⟨hM, hrms.trans ?_⟩
  have hV := volume_real_ball_pos y hr0
  have hVv : volume.real (ball v (2 * r)) = 2 ^ d * volume.real (ball y r) := by
    rw [volume_real_ball_eq_mul v (by linarith), volume_real_ball_eq_mul y hr0, mul_pow]
    ring
  have hθ0 : 0 ≤ θ := mul_nonneg hβ.le (by linarith)
  have hA : 0 ≤ C * (2 * (2 * r)) ^ (1 - θ) := mul_nonneg hC.le (Real.rpow_nonneg (by linarith) _)
  have hq : 2 ^ d * (C * (2 * (2 * r)) ^ (1 - θ)) ^ 2 * volume.real (ball v (2 * r)) /
      volume.real (ball y r) = (2 ^ d * (C * (2 * (2 * r)) ^ (1 - θ))) ^ 2 := by
    rw [hVv, mul_div_assoc, mul_div_cancel_right₀ _ hV.ne']
    ring
  rw [hq, Real.sqrt_sq (mul_nonneg (by positivity) hA)]
  have h4 : (2 * (2 * r)) ^ (1 - θ) ≤ 4 * r ^ (1 - θ) := by
    rw [show 2 * (2 * r) = 4 * r by ring, Real.mul_rpow (by norm_num) hr0.le]
    have h44 : (4 : ℝ) ^ (1 - θ) ≤ 4 := by
      calc (4 : ℝ) ^ (1 - θ) ≤ 4 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 4 := Real.rpow_one 4
    exact mul_le_mul_of_nonneg_right h44 (Real.rpow_nonneg hr0.le _)
  calc 2 ^ d * (C * (2 * (2 * r)) ^ (1 - θ)) ≤ 2 ^ d * (C * (4 * r ^ (1 - θ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 hC.le) (by positivity)
    _ = 4 * 2 ^ d * C * r ^ (1 - θ) := by ring

/-! ## (6.13) above the lattice scale -/

/-- `|B_{ij}|² ⩽ |B|²_F`. -/
theorem sq_apply_le_frobeniusNorm_sq (B : Mat d) (i j : Fin d) :
    B i j ^ 2 ≤ frobeniusNorm B ^ 2 := by
  rw [frobeniusNorm, Real.sq_sqrt (frobeniusSq_nonneg B), sq]
  have h1 : B i j * B i j ≤ ∑ j', B i j' * B i j' :=
    Finset.single_le_sum (f := fun j' => B i j' * B i j') (fun j' _ => mul_self_nonneg _)
      (Finset.mem_univ j)
  have h2 : ∑ j', B i j' * B i j' ≤ ∑ i', ∑ j', B i' j' * B i' j' :=
    Finset.single_le_sum (f := fun i' => ∑ j', B i' j' * B i' j')
      (fun i' _ => Finset.sum_nonneg fun j' _ => mul_self_nonneg _) (Finset.mem_univ i)
  exact h1.trans h2

theorem integrableOn_frobeniusNorm_sub_sq {F : Vec d → Mat d} (M : Mat d) {U : Set (Vec d)}
    [IsFiniteMeasure (volume.restrict U)]
    (hF : ∀ i j, MemLp (fun x => F x i j) 2 (volume.restrict U)) :
    IntegrableOn (fun x => frobeniusNorm (F x - M) ^ 2) U := by
  have he : (fun x => frobeniusNorm (F x - M) ^ 2) =
      fun x => ∑ i, ∑ j, (F x i j - M i j) ^ 2 := by
    funext x
    rw [frobeniusNorm, Real.sq_sqrt (frobeniusSq_nonneg _)]
    simp only [frobeniusSq, Matrix.sub_apply, sq]
  rw [he]
  refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
  exact ((hF i j).sub (memLp_const (M i j))).integrable_sq

/-- **(6.13) at every centre above the lattice scale** ((6.13) of Proposition 6.2 at the origin by
its printed route, `exists_fluxCorrector_oscillation_rate` with `H := S` and the rate of
`proposition_3_21_printed_rate_forall`, for the flux correctors of `S.linearize` built from the skew
representatives of `T`, whose potentials at the unit slopes are those of `(T k).skew`, transported
to the lattice points by stationarity, `FluxCorrector.ae_potential_add_latticeShift`): there are
`β, K > 0` such that for `s ∈ (0, d)`, every law, homogenization data `S` and flux correctors `T` of
its coordinate correctors, there is a lattice family `Y ⩾ 1`, `Y(z) ≤ O_s(C₂)`, such that almost
surely, if the lattice supremum is finite, (6.13) holds at every `y` above `latticeSupScale Y y`
with exponent `β(d - s)` for every field of matrices equal to the skew representatives of `T` at the
unit slopes. -/
theorem exists_lattice_fluxCorrectorL2Above (hd : 2 ≤ d) (hΛ : 1 < Λ) :
    ∃ β K : ℝ, 0 < β ∧ 0 < K ∧ ∀ s : ℝ, 0 < s → s < d → ∃ C₂ : ℝ, 0 < C₂ ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P → ∀ S : HomogenizationData P,
      ∀ T : ∀ i : Fin d, FluxCorrector (S.corrector (unitVector i)),
      ∃ Y : CoefficientField d Λ → LatticeIndex d → ℝ, (∀ a z, 1 ≤ Y a z) ∧
        (∀ z, OsBound P (fun a => Y a z) s C₂) ∧
        ∀ᵐ a ∂P, BddAbove (range fun z => 2 * d * Y a z - euclideanNorm (latticeShift z)) →
          ∀ Sf : Vec d → Vec d → Mat d, (∀ k, Sf (unitVector k) = (T k).skew.potential a) →
          ∀ y, FluxCorrectorL2Above Sf y (latticeSupScale (Y a) y) (β * ((d : ℝ) - s)) K := by
  obtain ⟨c, hc, Cr, hCr, hrate⟩ := proposition_3_21_printed_rate_forall d hd Λ hΛ
  obtain ⟨β, C, hβ, hC, Cs, hCs, hA5⟩ := exists_fluxCorrector_oscillation_rate d hd Λ hΛ hc hCr
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : 1 ≤ d := by omega
  refine ⟨β, 2 * 2 ^ d * C, hβ, by positivity, fun s hs hsd => ?_⟩
  refine ⟨(1 + d) * Cs s, mul_pos (by positivity) (hCs s hs hsd), fun P hP S T => ?_⟩
  have hunit (i : Fin d) : euclideanNorm (unitVector i) = 1 := by
    simp [euclideanNorm, euclideanSq, dot, unitVector, Pi.single_apply]
  obtain ⟨X, hXos, hX1, hX⟩ := hA5 P hP S (hrate P hP S) s hs hsd
  have hXm : Measurable X := hXos.1
  -- (6.13) at the origin for the skew representatives `(T k).skew`, as the flux correctors of
  -- the linearized data `S.linearize` at the unit slopes
  have hXae : ∀ᵐ a ∂P, 1 ≤ X a ∧ ∀ k : Fin d, ∀ r : ℝ, X a ≤ r →
      Real.sqrt (⨍ x in ball 0 r, frobeniusNorm ((T k).skew.potential a x -
        (Matrix.of fun j k' => ⨍ y in ball 0 r, (T k).skew.potential a y j k')) ^ 2) ≤
          C * r ^ (1 - β * ((d : ℝ) - s)) := by
    filter_upwards [hX1, ae_all_iff.mpr fun k => hX (unitVector k) (hunit k)
      (S.linearizedFluxCorrector (fun i => (T i).skew) (unitVector k))] with a ha1 ha
    refine ⟨ha1, fun k r hr => ?_⟩
    have hpot : ∀ x, (S.linearizedFluxCorrector (fun i => (T i).skew) (unitVector k)).potential
        a x = (T k).skew.potential a x := fun x => by
      rw [HomogenizationData.linearizedFluxCorrector_potential]
      exact sum_unitVector_smul_t820 k (fun i => (T i).skew.potential a x)
    simpa only [hpot] using ha k r hr
  have hT : ∀ m : LatticeIndex d, MeasurePreserving (translate (latticeShift m)) P P :=
    fun m => ⟨measurable_translateCoefficient _, hP.2.1 m⟩
  refine ⟨fun a m => max (X (translate (latticeShift m) a)) 1 + d,
    fun a m => by linarith [le_max_right (X (translate (latticeShift m) a)) 1], fun m => ?_, ?_⟩
  · refine (((hXos.comp_measurePreserving (hT m)).const_mul
      (by positivity : (0 : ℝ) < 1 + d))).of_le_ae
      (((hXm.comp (hT m).measurable).max measurable_const).add_const _) ?_
    filter_upwards [(hT m).quasiMeasurePreserving.ae hXae] with a ha
    have h1 := ha.1
    rw [max_eq_left h1]
    nlinarith
  have E1 := ae_all_iff.2 fun m => (hT m).quasiMeasurePreserving.ae hXae
  have E2 := ae_all_iff.2 fun k : Fin d => (T k).skew.ae_potential_add_latticeShift hd1 hP
  have E3 := ae_all_iff.2 fun k : Fin d => (T k).skew.locally_square_integrable
  have E4 := ae_all_iff.2 fun m => (hT m).quasiMeasurePreserving.ae
    (ae_all_iff.2 fun k : Fin d => (T k).skew.locally_square_integrable)
  filter_upwards [E1, E2, E3, E4] with a h1 h2 h3 h4 hbdd Sf hSf y r hr k i j
  rw [hSf k]
  obtain ⟨m, hm, hdr, hXr, -⟩ := exists_latticeShift_near_le_scale hd
    (Y := fun m => max (X (translate (latticeShift m) a)) 1 + d)
    (fun m => by linarith [le_max_right (X (translate (latticeShift m) a)) 1]) hbdd hr
  set v := latticeShift m with hv
  set b := translate v a with hb
  set θ := β * ((d : ℝ) - s) with hθ
  have hr0 : 0 < r := by linarith
  set ρ := 2 * r with hρ
  have hρ0 : 0 < ρ := by linarith
  have hXb : X b ≤ ρ := by linarith [le_max_left (X b) 1]
  obtain ⟨-, hosc⟩ := h1 m
  have hos := hosc k ρ hXb
  set Mx : Mat d := Matrix.of fun j k' => ⨍ w in ball 0 ρ, (T k).skew.potential b w j k'
    with hMx
  -- the bound at the origin for `b`
  have : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) ρ)) :=
    isFiniteMeasure_restrict.2 (volume_ball_ne_top' 0 ρ)
  have hFb : ∀ i' j', MemLp (fun x => (T k).skew.potential b x i' j') 2
      (volume.restrict (ball (0 : Vec d) ρ)) := fun i' j' => (h4 m k ρ hρ0 i' j').1
  have hgi := integrableOn_frobeniusNorm_sub_sq (F := fun x => (T k).skew.potential b x) Mx hFb
  have havg0 : 0 ≤ ⨍ x in ball (0 : Vec d) ρ,
      frobeniusNorm ((T k).skew.potential b x - Mx) ^ 2 :=
    setAverage_nonneg_of_nonneg fun x => sq_nonneg _
  have hint0 := setIntegral_le_mul_of_sqrt_setAverage_le hρ0 hos havg0
  have hentry : ∫ u in ball (0 : Vec d) ρ, ((T k).skew.potential b u i j - Mx i j) ^ 2 ≤
      (C * ρ ^ (1 - θ)) ^ 2 * volume.real (ball (0 : Vec d) ρ) := by
    refine le_trans (integral_mono_of_nonneg (Eventually.of_forall fun u => sq_nonneg _) hgi
      (Eventually.of_forall fun u => ?_)) hint0
    have := sq_apply_le_frobeniusNorm_sq ((T k).skew.potential b u - Mx) i j
    simpa only [Matrix.sub_apply] using this
  -- transport to the centre `v`
  set f : Vec d → ℝ := fun x => (T k).skew.potential a x i j with hf
  set c := Mx i j + (T k).skew.latticePotentialOffset m i j a with hc
  have hcv := setIntegral_ball_comp_sub (fun u => (f (u + v) - c) ^ 2) v v ρ
  simp only [sub_add_cancel, sub_self] at hcv
  have htr : ∫ x in ball v ρ, (f x - c) ^ 2 ≤
      (C * ρ ^ (1 - θ)) ^ 2 * volume.real (ball (0 : Vec d) ρ) := by
    rw [hcv]
    refine (integral_congr_ae ?_).trans_le hentry
    filter_upwards [ae_restrict_of_ae (h2 k m i j)] with u hu
    simp only [hf, hc]
    rw [hu]
    ring
  have hnv : 0 ≤ euclideanNorm v := Real.sqrt_nonneg _
  have hmem : MemLp f 2 (volume.restrict (ball v ρ)) :=
    ((h3 k (euclideanNorm v + ρ) (by linarith) i j).1).mono_measure
      (Measure.restrict_mono (ball_subset_ball_of_add_le (by rw [sub_zero])) le_rfl)
  have hsub : ball y r ⊆ ball v ρ := ball_subset_ball_of_add_le (by linarith)
  obtain ⟨hM, hrms⟩ := sqrt_setAverage_sq_sub_le_of_integral hr0 hsub hmem htr
  refine ⟨hM, hrms.trans ?_⟩
  -- the constants
  have hV := volume_real_ball_pos y hr0
  have hV0 : volume.real (ball (0 : Vec d) ρ) = 2 ^ d * volume.real (ball y r) :=
    volume_real_ball_two_mul hr0
  have hθ0 : 0 ≤ θ := mul_nonneg hβ.le (by linarith)
  have hA : 0 ≤ C * ρ ^ (1 - θ) := mul_nonneg hC.le (Real.rpow_nonneg hρ0.le _)
  have h2d : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
  have hq : (C * ρ ^ (1 - θ)) ^ 2 * volume.real (ball (0 : Vec d) ρ) / volume.real (ball y r) ≤
      (2 ^ d * (C * ρ ^ (1 - θ))) ^ 2 := by
    rw [hV0, mul_div_assoc, mul_div_cancel_right₀ _ hV.ne']
    have : (2 : ℝ) ^ d ≤ (2 ^ d) ^ 2 := by nlinarith
    calc (C * ρ ^ (1 - θ)) ^ 2 * 2 ^ d ≤ (C * ρ ^ (1 - θ)) ^ 2 * (2 ^ d) ^ 2 :=
          mul_le_mul_of_nonneg_left this (sq_nonneg _)
      _ = (2 ^ d * (C * ρ ^ (1 - θ))) ^ 2 := by ring
  refine (Real.sqrt_le_sqrt hq).trans ?_
  rw [Real.sqrt_sq (mul_nonneg (by positivity) hA)]
  have h2 : ρ ^ (1 - θ) ≤ 2 * r ^ (1 - θ) := by
    rw [hρ, Real.mul_rpow (by norm_num) hr0.le]
    have h22 : (2 : ℝ) ^ (1 - θ) ≤ 2 := by
      calc (2 : ℝ) ^ (1 - θ) ≤ 2 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 2 := Real.rpow_one 2
    exact mul_le_mul_of_nonneg_right h22 (Real.rpow_nonneg hr0.le _)
  calc 2 ^ d * (C * ρ ^ (1 - θ)) ≤ 2 ^ d * (C * (2 * r ^ (1 - θ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hC.le) (by positivity)
    _ = 2 * 2 ^ d * C * r ^ (1 - θ) := by ring

/-! ## Monotonicity in the scale, the exponent and the constant -/

private theorem mul_rpow_le_of_le_t820 {K K' r θ θ' : ℝ} (hr : 1 ≤ r) (hθ : θ' ≤ θ)
    (hK : max K 0 ≤ K') : K * r ^ (1 - θ) ≤ K' * r ^ (1 - θ') := by
  have h0 : 0 ≤ r ^ (1 - θ) := Real.rpow_nonneg (by linarith) _
  have h1 : r ^ (1 - θ) ≤ r ^ (1 - θ') := Real.rpow_le_rpow_of_exponent_le hr (by linarith)
  have hK0 : 0 ≤ K' := (le_max_right K 0).trans hK
  calc K * r ^ (1 - θ) ≤ K' * r ^ (1 - θ) :=
        mul_le_mul_of_nonneg_right ((le_max_left K 0).trans hK) h0
    _ ≤ K' * r ^ (1 - θ') := mul_le_mul_of_nonneg_left h1 hK0

theorem CorrectorOscillationAbove.mono' {φ : Vec d → Vec d → ℝ} {y : Vec d} {X X' θ θ' K K' : ℝ}
    (h : CorrectorOscillationAbove φ y X θ K) (hX : 1 ≤ X) (hXX : X ≤ X') (hθ : θ' ≤ θ)
    (hK : max K 0 ≤ K') : CorrectorOscillationAbove φ y X' θ' K' := by
  intro r hr k
  obtain ⟨hi, hb⟩ := h r (hXX.trans hr) k
  refine ⟨hi, ?_⟩
  filter_upwards [hb] with z hz
  exact hz.trans (mul_rpow_le_of_le_t820 (hX.trans (hXX.trans hr)) hθ hK)

theorem CorrectorL2Above.mono' {φ : Vec d → Vec d → ℝ} {y : Vec d} {X X' θ θ' K K' : ℝ}
    (h : CorrectorL2Above φ y X θ K) (hX : 1 ≤ X) (hXX : X ≤ X') (hθ : θ' ≤ θ)
    (hK : max K 0 ≤ K') : CorrectorL2Above φ y X' θ' K' := by
  intro r hr k
  obtain ⟨hi, hb⟩ := h r (hXX.trans hr) k
  exact ⟨hi, hb.trans (mul_rpow_le_of_le_t820 (hX.trans (hXX.trans hr)) hθ hK)⟩

theorem FluxCorrectorL2Above.mono' {S : Vec d → Vec d → Mat d} {y : Vec d} {X X' θ θ' K K' : ℝ}
    (h : FluxCorrectorL2Above S y X θ K) (hX : 1 ≤ X) (hXX : X ≤ X') (hθ : θ' ≤ θ)
    (hK : max K 0 ≤ K') : FluxCorrectorL2Above S y X' θ' K' := by
  intro r hr k i j
  obtain ⟨hi, hb⟩ := h r (hXX.trans hr) k i j
  exact ⟨hi, hb.trans (mul_rpow_le_of_le_t820 (hX.trans (hXX.trans hr)) hθ hK)⟩

theorem GreenGradientDecayAbove.mono {DP : ℝ → Vec d → Vec d → Vec d} {X X' : Vec d → ℝ}
    {CG : ℝ → ℝ} (h : GreenGradientDecayAbove Λ DP X CG) (hXX : ∀ z, X z ≤ X' z) :
    GreenGradientDecayAbove Λ DP X' CG := fun α hα hαΛ t ht x z r hr hr2 =>
  h α hα hαΛ t ht x z r ((hXX z).trans hr) hr2

theorem bddAbove_supTerm_mono {Y Y' : LatticeIndex d → ℝ} (hYY : ∀ z, Y z ≤ Y' z)
    (h : BddAbove (range fun z => 2 * d * Y' z - euclideanNorm (latticeShift z))) :
    BddAbove (range fun z => 2 * d * Y z - euclideanNorm (latticeShift z)) := by
  obtain ⟨B, hB⟩ := h
  refine ⟨B, ?_⟩
  rintro _ ⟨z, rfl⟩
  have h1 := hB ⟨z, rfl⟩
  have h2 : 2 * (d : ℝ) * Y z ≤ 2 * d * Y' z :=
    mul_le_mul_of_nonneg_left (hYY z) (by positivity)
  simp only at h1 ⊢
  linarith

theorem latticeSupScale_mono {Y Y' : LatticeIndex d → ℝ} (hYY : ∀ z, Y z ≤ Y' z)
    (h : BddAbove (range fun z => 2 * d * Y' z - euclideanNorm (latticeShift z))) (x : Vec d) :
    latticeSupScale Y x ≤ latticeSupScale Y' x := by
  unfold latticeSupScale
  refine ciSup_mono (bddAbove_supTerm_of_origin h x) fun z => ?_
  have h2 : 2 * (d : ℝ) * Y z ≤ 2 * d * Y' z :=
    mul_le_mul_of_nonneg_left (hYY z) (by positivity)
  linarith

/-! ## The named input reduced to (3.94), (8.52) and (E.8) -/

/-- **Named input: (3.94), (8.52) and (E.8) above a lattice family** (Remark 3.19 at every centre,
the scale of Theorem 8.15, Proposition E.1): the part of `Theorem820ScaleInputs` that does not
follow from the hypotheses of `theorem_8_20_statement` in the library. For `d ⩾ 2`, `Λ > 1` there
is `β > 0` such that for `σ ∈ (0, d)` there are `C₀, K` and, after `CA`, constants `CG, CE`, such
that for every law and family `P_a` as in the theorem there is a lattice family `Yl ⩾ 1`,
`Yl(z) ≤ O_{((σ+d)/2+d)/2}(C₀)`, with, almost surely when the lattice supremum is finite, (3.94) for
the correctors of `S` at every `y` above `latticeSupScale (Yl a) y` (exponent `β(d - σ)`), (8.52)
above `latticeSupScale (Yl a)` and (E.8). -/
def Theorem820NamedScaleInputs : Prop :=
  ∀ (d : ℕ) (Λ : ℝ), 2 ≤ d → 1 < Λ → ∃ β : ℝ, 0 < β ∧ ∀ σ : ℝ, 0 < σ → σ < d →
  ∃ C₀ K : ℝ, 0 < C₀ ∧ ∀ CA : ℝ → ℝ, ∃ CG CE : ℝ → ℝ,
  ∀ Pr : Measure (CoefficientField d Λ), LawHypotheses Pr →
  ∀ (S : HomogenizationData Pr) (Pg : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
    (DPg DyPg : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d),
    (∀ e, ∀ᵐ a ∂Pr, Continuous ((S.corrector e).potential a)) →
    (∀ a, IsParabolicGreenFunction a (Pg a) (DPg a) (DyPg a)) →
    (∀ a t, 0 < t → ∀ y, HasWeakGradient univ (fun x => Pg a t x y) (fun x => DPg a t x y)) →
    (∀ a, HasGreenSemigroupProperty (Pg a)) →
    (∀ a, IsNashAronsonBounded Λ (Pg a) CA) →
  ∃ Yl : CoefficientField d Λ → LatticeIndex d → ℝ, (∀ a z, 1 ≤ Yl a z) ∧
    (∀ z, OsBound Pr (fun a => Yl a z) (((σ + d) / 2 + d) / 2) C₀) ∧
    ∀ᵐ a ∂Pr, BddAbove (range fun z => 2 * d * Yl a z - euclideanNorm (latticeShift z)) →
      (∀ y, CorrectorOscillationAbove (fun e => (S.corrector e).potential a) y
        (latticeSupScale (Yl a) y) (β * ((d : ℝ) - σ)) K) ∧
      GreenGradientDecayAbove Λ (DPg a) (latticeSupScale (Yl a)) CG ∧
      ∀ α' : ℝ, 0 < α' → α' < Λ⁻¹ → GreenGradientEnergyBound (DPg a) (DyPg a) α' (CE α')

/-- **`Theorem820ScaleInputs` from (3.94), (8.52), (E.8) and the library**: (3.85) by
`exists_lattice_correctorL2Above`, (6.13) by `exists_lattice_fluxCorrectorL2Above` for the flux
correctors `T i` of the coordinate correctors of `S`, the `CorrectorData` by
`ae_exists_correctorData_of_fluxCorrectors` with the same `T`. The three lattice families are
combined by their maximum (`osBound_max`), the finiteness of its supremum is Remark 8.14, and the
exponent is `β(d - σ)` with `β = β₀ ∧ β₁/4 ∧ β₂/4 ∧ 1/d` (`d - s = (d - σ)/4` at
`s = ((σ+d)/2+d)/2`). -/
theorem theorem820ScaleInputs_of_named (h : Theorem820NamedScaleInputs) :
    Theorem820ScaleInputs := by
  intro d Λ hd hΛ
  obtain ⟨β₀, hβ₀, h1⟩ := h d Λ hd hΛ
  obtain ⟨β₁, K₁, hβ₁, hK₁, hL2⟩ := exists_lattice_correctorL2Above (Λ := Λ) hd hΛ
  obtain ⟨β₂, K₂, hβ₂, hK₂, hFl⟩ := exists_lattice_fluxCorrectorL2Above (Λ := Λ) hd hΛ
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : 1 ≤ d := by omega
  set β := min (min β₀ (β₁ / 4)) (min (β₂ / 4) (1 / d)) with hβdef
  have hβ0 : 0 < β := lt_min (lt_min hβ₀ (by positivity)) (lt_min (by positivity) (by positivity))
  have hβd : β * d ≤ 1 := by
    have : β ≤ 1 / d := (min_le_right _ _).trans (min_le_right _ _)
    calc β * d ≤ 1 / d * d := mul_le_mul_of_nonneg_right this (by positivity)
      _ = 1 := by field_simp
  refine ⟨β, hβ0, hβd, fun σ hσ hσd => ?_⟩
  set s := ((σ + d) / 2 + d) / 2 with hsdef
  have hs : 0 < s := by linarith
  have hsd : s < d := by linarith
  have hds : (d : ℝ) - s = ((d : ℝ) - σ) / 4 := by rw [hsdef]; ring
  have hσ0 : 0 ≤ (d : ℝ) - σ := by linarith
  have hθ0 : β * ((d : ℝ) - σ) ≤ β₀ * ((d : ℝ) - σ) :=
    mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) hσ0
  have hθ1 : β * ((d : ℝ) - σ) ≤ β₁ * ((d : ℝ) - s) := by
    rw [hds]
    have : β ≤ β₁ / 4 := (min_le_left _ _).trans (min_le_right _ _)
    nlinarith
  have hθ2 : β * ((d : ℝ) - σ) ≤ β₂ * ((d : ℝ) - s) := by
    rw [hds]
    have : β ≤ β₂ / 4 := (min_le_right _ _).trans (min_le_left _ _)
    nlinarith
  obtain ⟨C₀, K₀, hC₀, h2⟩ := h1 σ hσ hσd
  obtain ⟨C₁, hC₁, hL2'⟩ := hL2 s hs hsd
  obtain ⟨C₂, hC₂, hFl'⟩ := hFl s hs hsd
  set K := max (max K₀ K₁) K₂ with hKdef
  have hK0 : max K₀ 0 ≤ K := max_le ((le_max_left _ _).trans (le_max_left _ _))
    (hK₁.le.trans ((le_max_right _ _).trans (le_max_left _ _)))
  have hK1 : max K₁ 0 ≤ K := max_le ((le_max_right _ _).trans (le_max_left _ _))
    (hK₁.le.trans ((le_max_right _ _).trans (le_max_left _ _)))
  have hK2 : max K₂ 0 ≤ K := max_le (le_max_right _ _) (hK₂.le.trans (le_max_right _ _))
  refine ⟨(2 : ℝ) ^ s⁻¹ * max ((2 : ℝ) ^ s⁻¹ * max C₀ C₁) C₂, K,
    mul_pos (by positivity) (lt_max_of_lt_right hC₂), fun CA => ?_⟩
  obtain ⟨CG, CE, h3⟩ := h2 CA
  refine ⟨CG, CE, fun Pr hLaw S Pg DPg DyPg hcont hgreen hgrad hsemi hNA => ?_⟩
  obtain ⟨Y₀, hY₀1, hY₀os, hY₀ae⟩ := h3 Pr hLaw S Pg DPg DyPg hcont hgreen hgrad hsemi hNA
  obtain ⟨Y₁, hY₁1, hY₁os, hY₁ae⟩ := hL2' Pr hLaw S
  have hunit (i : Fin d) : euclideanNorm (unitVector i) = 1 := by
    simp [euclideanNorm, euclideanSq, dot, unitVector, Pi.single_apply]
  let T : ∀ i : Fin d, FluxCorrector (S.corrector (unitVector i)) := fun i =>
    Classical.choice (nonempty_fluxCorrector_printed hd hΛ hLaw (hunit i) (S.corrector (unitVector i)))
  obtain ⟨Y₂, hY₂1, hY₂os, hY₂ae⟩ := hFl' Pr hLaw S T
  set Ym : CoefficientField d Λ → LatticeIndex d → ℝ :=
    fun a z => max (max (Y₀ a z) (Y₁ a z)) (Y₂ a z) with hYm
  have hYm1 : ∀ a z, 1 ≤ Ym a z := fun a z =>
    (hY₂1 a z).trans (le_max_right _ _)
  have hYmos : ∀ z, OsBound Pr (fun a => Ym a z) s
      ((2 : ℝ) ^ s⁻¹ * max ((2 : ℝ) ^ s⁻¹ * max C₀ C₁) C₂) := fun z =>
    osBound_max (osBound_max (hY₀os z) (hY₁os z)) (hY₂os z)
  refine ⟨Ym, hYm1, hYmos, ?_⟩
  have hσ' : 0 < (σ + d) / 2 := by linarith
  have hσ'd : (σ + d) / 2 < d := by linarith
  obtain ⟨C814, -, h814⟩ := remark_8_14 d ((σ + d) / 2)
    ((2 : ℝ) ^ s⁻¹ * max ((2 : ℝ) ^ s⁻¹ * max C₀ C₁) C₂) hd1 hσ' hσ'd
    (mul_pos (by positivity) (lt_max_of_lt_right hC₂))
  obtain ⟨hbdd, -⟩ := h814 Pr hLaw.1 Ym (fun a z => zero_le_one.trans (hYm1 a z)) hYmos
  filter_upwards [hbdd, hY₀ae, hY₁ae, hY₂ae,
    ae_exists_correctorData_of_fluxCorrectors hd hΛ hLaw S T] with a hb ha0 ha1 ha2 hcd
  have h0le : ∀ z, Y₀ a z ≤ Ym a z := fun z => (le_max_left _ _).trans (le_max_left _ _)
  have h1le : ∀ z, Y₁ a z ≤ Ym a z := fun z => (le_max_right _ _).trans (le_max_left _ _)
  have h2le : ∀ z, Y₂ a z ≤ Ym a z := fun z => le_max_right _ _
  have hX1 : ∀ y, 1 ≤ latticeSupScale (Ym a) y := one_le_latticeSupScale hd1 hb (hYm1 a)
  obtain ⟨hosc, hGD, hGE⟩ := ha0 (bddAbove_supTerm_mono h0le hb)
  have hL2a := ha1 (bddAbove_supTerm_mono h1le hb)
  obtain ⟨cd, hφk, hSk, -⟩ := hcd
  have hFla := ha2 (bddAbove_supTerm_mono h2le hb) cd.S hSk
  refine ⟨⟨cd, hφk, fun y => ⟨?_, ?_, ?_⟩⟩,
    hGD.mono fun z => latticeSupScale_mono h0le hb z, hGE⟩
  · have h0 := (hosc y).mono' (one_le_latticeSupScale hd1 (bddAbove_supTerm_mono h0le hb)
      (hY₀1 a) y) (latticeSupScale_mono h0le hb y) hθ0 hK0
    intro r hr k
    rw [hφk k]
    exact h0 r hr k
  · have h0 := (hL2a y).mono' (one_le_latticeSupScale hd1 (bddAbove_supTerm_mono h1le hb)
      (hY₁1 a) y) (latticeSupScale_mono h1le hb y) hθ1 hK1
    intro r hr k
    rw [hφk k]
    exact h0 r hr k
  · exact (hFla y).mono' (one_le_latticeSupScale hd1 (bddAbove_supTerm_mono h2le hb)
      (hY₂1 a) y) (latticeSupScale_mono h2le hb y) hθ2 hK2

/-- **Theorem 8.20 from Lemmas 8.22, 8.25 and the named inputs (3.94), (8.52), (E.8) and
(8.71)**: (3.85), (6.13) and the `CorrectorData` come from the library
(`theorem820ScaleInputs_of_named`). -/
theorem theorem_8_20_of_lemmas_and_named_inputs (h822 : lemma_8_22_statement)
    (h825 : lemma_8_25_statement) (hN : Theorem820NamedScaleInputs)
    (hG : Theorem820GradientInput) : theorem_8_20_statement :=
  theorem_8_20_of_lemmas_and_inputs h822 h825 (theorem820ScaleInputs_of_named hN) hG

end QSH
