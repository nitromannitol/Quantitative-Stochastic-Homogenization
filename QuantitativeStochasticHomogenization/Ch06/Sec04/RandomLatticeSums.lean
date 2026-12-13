import QuantitativeStochasticHomogenization.Ch06.Sec02.CubeLattice
import QuantitativeStochasticHomogenization.Ch06.Sec01.LatticeCellNorms
import QuantitativeStochasticHomogenization.Ch04.Sec06.HeatScaleSummation
import QuantitativeStochasticHomogenization.Ch04.Sec06.NegativeSobolevSquareFunction
import QuantitativeStochasticHomogenization.Ch04.Sec03.PeriodicAverages
import QuantitativeStochasticHomogenization.Ch06.Sec04.RandomCorrectorData

/-!
# Section 6.4: lattice sums of cube norms and Lemma A.4

Armstrong-Kuusi-Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Remark 6.5 and Section 6.4 (the random variables (6.23), (6.46)), Lemma A.4.

The random variables of (6.23) and (6.46) are weighted `ℓ^q` sums, over the points `z ∈ εℤ^d` of
a bounded set, of normalized `L²` norms on the cubes `z + 2ε □₀`. This file collects the
generic part of their bounds, for any field and any finite set of lattice points.

* `cube_two_subset_iUnion_latticeCell`: the cube `n + 2□₀` is covered by the `3^d` unit cells
  `n + m + □₀`, `m ∈ {-1, 0, 1}^d`.
* `setLIntegral_cube_comp_inv_smul`: the rescaling `x ↦ ε⁻¹ x` of a cube.
* `cubeMeanL2_comp_inv_smul_le`, `cubeMeanL2_comp_inv_smul_le_ofReal`: the normalized
  `L²(εn + 2ε□₀)` norm of `G(·/ε)` is at most the sum of the `L²` norms of `G` on these cells.
* `latticeFinset`, `latticeLqNorm_le_ofReal`: the lattice norm of (6.23) over a finite set of
  lattice points, bounded by a real sum.
* `osBound_finset_sum_lemmaA4`, `osBound_weighted_lq_finset_sum`: Lemma A.4 for finite sums
  (`osBound_integral_lemmaA4` for a counting measure, every exponent), and the bound
  `(w ∑_{i ∈ I} Y_i^q)^{1/q} ≤ O_s((C_{s/q} V)^{1/q} θ)` when `Y_i ≤ O_s(θ)` and `w |I| ≤ V`.
* The heat average `(F ∗ Φ_{1/ε})(0)` of the rescaled corrector (6.17): the Gaussian comparisons
  `heatKernel_zero_le_of_le`, `heatKernel_zero_le_cell`; the bound by unit-cell norms
  `enorm_integral_heatKernel_le_heatCellTerm` (the lattice cells and the Cauchy-Schwarz
  inequality on a cell of volume one); `osBound_heatCellTerm` (Lemma A.4); the almost sure
  integrability for every `ε` on one event, `ae_integrable_heatCell`.
* `cubeMeanL2_rescaledCorrector_le`: `‖φ^ε‖_{L̲²(εn + 2ε□₀)}` bounded by `cubeCellTerm`, the sum
  of the cell norms of the `3^d` cells and of the heat term; `osBound_cubeCellTerm`.
* `IsStationaryRandomField.heatCell_inputs`: the hypotheses of these bounds for the cell norms
  `(∫_{m + □₀} g(F))^{1/2}` of a stationary field `F` with a unit-cell bound `O_s(θ)`.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The cells of a cube of side two -/

/-- The `3^d` offsets `m ∈ {-1, 0, 1}^d`. -/
def neighbourOffsets (d : ℕ) : Finset (LatticeIndex d) :=
  Fintype.piFinset fun _ => Finset.Icc (-1 : ℤ) 1

theorem card_neighbourOffsets : (neighbourOffsets d).card = 3 ^ d := by
  simp [neighbourOffsets]

/-- The cube `n + 2□₀` is covered by the unit cells `n + m + □₀`, `m ∈ {-1, 0, 1}^d`. -/
theorem cube_two_subset_iUnion_latticeCell (n : LatticeIndex d) :
    cube (latticeShift n) 2 ⊆ ⋃ m ∈ neighbourOffsets d, latticeCell 1 (n + m) := by
  intro x hx
  refine Set.mem_iUnion₂.mpr ⟨cellIndex 1 x - n, ?_, ?_⟩
  · simp only [neighbourOffsets, Fintype.mem_piFinset, Finset.mem_Icc]
    intro i
    have h := hx i
    simp only [latticeShift] at h
    rw [abs_lt] at h
    simp only [cellIndex, Pi.sub_apply, div_one]
    have h1 : n i - 1 ≤ ⌊x i + 1 / 2⌋ := Int.le_floor.mpr (by push_cast; linarith)
    have h2 : ⌊x i + 1 / 2⌋ < n i + 2 := Int.floor_lt.mpr (by push_cast; linarith)
    constructor <;> omega
  · have e : n + (cellIndex 1 x - n) = cellIndex 1 x := by abel
    rw [e]
    exact (mem_latticeCell_iff one_pos).mpr rfl

/-! ## Rescaling -/

/-- **Rescaling of a cube**: `∫_{ε z + ε R □₀} F(x/ε) dx = ε^d ∫_{z + R □₀} F`. -/
theorem setLIntegral_cube_comp_inv_smul {ε : ℝ} (hε : 0 < ε) (z : Vec d) (R : ℝ)
    {F : Vec d → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x in cube (ε • z) (R * ε), F (ε⁻¹ • x) =
      ENNReal.ofReal (ε ^ d) * ∫⁻ y in cube z R, F y := by
  have hpre : (fun x : Vec d => ε⁻¹ • x) ⁻¹' cube z R = cube (ε • z) (R * ε) := by
    ext x
    simp only [Set.mem_preimage, cube, Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul]
    refine forall_congr' fun i => ?_
    have e : x i - ε * z i = ε * (ε⁻¹ * x i - z i) := by field_simp
    rw [e, abs_mul, abs_of_pos hε, show R * ε / 2 = ε * (R / 2) by ring]
    exact ⟨fun h => mul_lt_mul_of_pos_left h hε, fun h => lt_of_mul_lt_mul_left h hε.le⟩
  rw [← hpre, ← setLIntegral_map (measurableSet_cube_eq z R) hF (measurable_const_smul ε⁻¹),
    Measure.map_addHaar_smul volume (inv_ne_zero hε.ne'), Module.finrank_fin_fun,
    Measure.restrict_smul, lintegral_smul_measure, inv_pow, inv_inv, abs_of_pos (pow_pos hε d),
    smul_eq_mul]

/-! ## Cube norms from cell norms -/

private theorem eLpNorm_two_eq_rpow (μ : Measure (Vec d)) {f : Vec d → ℝ}
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ = (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf]
  norm_num

private theorem eLpNorm_two_rpow_two (μ : Measure (Vec d)) {f : Vec d → ℝ}
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ ^ (2 : ℝ) = ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ := by
  rw [eLpNorm_two_eq_rpow μ hf, ← ENNReal.rpow_mul]
  norm_num

/-- **The cube norm from the cell norms**: for `ε > 0` and a measurable `G`,
`‖G(·/ε)‖_{L̲²(εn + 2ε□₀)} ≤ ∑_{m ∈ {-1,0,1}^d} ‖G‖_{L²(n + m + □₀)}`. -/
theorem cubeMeanL2_comp_inv_smul_le {ε : ℝ} (hε : 0 < ε) {G : Vec d → ℝ} (hG : Measurable G)
    (n : LatticeIndex d) :
    cubeMeanL2 ε (fun x => G (ε⁻¹ • x)) (ε • latticeShift n) ≤
      ∑ m ∈ neighbourOffsets d, eLpNorm G 2 (volume.restrict (latticeCell 1 (n + m))) := by
  set Q := cube (ε • latticeShift n) (2 * ε) with hQ
  set b : LatticeIndex d → ℝ≥0∞ := fun m =>
    eLpNorm G 2 (volume.restrict (latticeCell 1 (n + m))) with hb
  have hF : Measurable fun y => ‖G y‖ₑ ^ (2 : ℝ) := hG.enorm.pow_const _
  have hGs : Measurable fun x : Vec d => G (ε⁻¹ • x) := hG.comp (measurable_const_smul ε⁻¹)
  -- the squared normalized norm
  have hvol : volume Q = ENNReal.ofReal (2 * ε) ^ d := volume_cube_eq_ofReal_pow _ _
  have hfac : (volume Q)⁻¹ * ENNReal.ofReal (ε ^ d) ≤ 1 := by
    have h0 : volume Q ≠ 0 := volume_cube_ne_zero _ (by linarith)
    have htop : volume Q ≠ ⊤ := (volume_cube_lt_top _ _).ne
    have hle : ENNReal.ofReal (ε ^ d) ≤ volume Q := by
      rw [hvol, ← ENNReal.ofReal_pow (by positivity)]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hε.le (by linarith) d)
    calc (volume Q)⁻¹ * ENNReal.ofReal (ε ^ d) ≤ (volume Q)⁻¹ * volume Q := by gcongr
      _ = 1 := ENNReal.inv_mul_cancel h0 htop
  have hsq : ∫⁻ x, ‖G (ε⁻¹ • x)‖ₑ ^ (2 : ℝ) ∂(PDE.normalizedVolumeOn Q) ≤
      (∑ m ∈ neighbourOffsets d, b m) ^ (2 : ℝ) := by
    calc ∫⁻ x, ‖G (ε⁻¹ • x)‖ₑ ^ (2 : ℝ) ∂(PDE.normalizedVolumeOn Q)
        = (volume Q)⁻¹ * ∫⁻ x in Q, ‖G (ε⁻¹ • x)‖ₑ ^ (2 : ℝ) := by
          rw [PDE.normalizedVolumeOn, lintegral_smul_measure, smul_eq_mul]
      _ = (volume Q)⁻¹ * ENNReal.ofReal (ε ^ d) *
            ∫⁻ y in cube (latticeShift n) 2, ‖G y‖ₑ ^ (2 : ℝ) := by
          rw [mul_assoc, hQ, ← setLIntegral_cube_comp_inv_smul hε _ 2 hF]
      _ ≤ 1 * ∫⁻ y in cube (latticeShift n) 2, ‖G y‖ₑ ^ (2 : ℝ) := by gcongr
      _ ≤ ∫⁻ y in ⋃ m : neighbourOffsets d, latticeCell 1 (n + m.1), ‖G y‖ₑ ^ (2 : ℝ) := by
          rw [one_mul]
          refine lintegral_mono_set fun x hx => ?_
          obtain ⟨m, hm, hxm⟩ := Set.mem_iUnion₂.mp (cube_two_subset_iUnion_latticeCell n hx)
          exact Set.mem_iUnion.mpr ⟨⟨m, hm⟩, hxm⟩
      _ ≤ ∑ m ∈ neighbourOffsets d, b m ^ (2 : ℝ) := by
          refine (lintegral_iUnion_le _ _).trans (le_of_eq ?_)
          rw [tsum_fintype, Finset.sum_coe_sort (neighbourOffsets d)
            (fun m => ∫⁻ y in latticeCell 1 (n + m), ‖G y‖ₑ ^ (2 : ℝ))]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [hb, eLpNorm_two_rpow_two _ hG.aestronglyMeasurable]
      _ ≤ (∑ m ∈ neighbourOffsets d, b m) ^ (2 : ℝ) := by
          simp only [ENNReal.rpow_two]
          exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => by positivity
  unfold cubeMeanL2 PDE.eLpMeanNormOn
  rw [eLpNorm_two_eq_rpow _ hGs.aestronglyMeasurable]
  calc (∫⁻ x, ‖G (ε⁻¹ • x)‖ₑ ^ (2 : ℝ) ∂(PDE.normalizedVolumeOn Q)) ^ (1 / 2 : ℝ)
      ≤ ((∑ m ∈ neighbourOffsets d, b m) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow hsq (by norm_num)
    _ = ∑ m ∈ neighbourOffsets d, b m := by
        rw [← ENNReal.rpow_mul]
        norm_num

/-- The `L²` norm on a set of a function whose square is integrable there, as a real number. -/
theorem eLpNorm_restrict_two_eq_ofReal_sqrt {A : Set (Vec d)} {G : Vec d → ℝ}
    (hG : AEStronglyMeasurable G (volume.restrict A)) (hi : IntegrableOn (fun x => G x ^ 2) A) :
    eLpNorm G 2 (volume.restrict A) = ENNReal.ofReal (Real.sqrt (∫ x in A, G x ^ 2)) := by
  rw [eLpNorm_two_eq_rpow _ hG]
  have e : ∀ x, ‖G x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (G x ^ 2) := fun x => by
    rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
      Real.rpow_two, sq_abs]
  simp_rw [e]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun x => sq_nonneg _),
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun x => sq_nonneg _) (by norm_num),
    Real.sqrt_eq_rpow]

/-- **The cube norm from the real cell norms**: if `G²` is integrable on the cells
`n + m + □₀`, `m ∈ {-1,0,1}^d`, then
`‖G(·/ε)‖_{L̲²(εn + 2ε□₀)} ≤ ∑_m (∫_{n + m + □₀} G²)^{1/2}`. -/
theorem cubeMeanL2_comp_inv_smul_le_ofReal {ε : ℝ} (hε : 0 < ε) {G : Vec d → ℝ}
    (hG : Measurable G) (n : LatticeIndex d)
    (hi : ∀ m ∈ neighbourOffsets d, IntegrableOn (fun x => G x ^ 2) (latticeCell 1 (n + m))) :
    cubeMeanL2 ε (fun x => G (ε⁻¹ • x)) (ε • latticeShift n) ≤
      ENNReal.ofReal (∑ m ∈ neighbourOffsets d,
        Real.sqrt (∫ x in latticeCell 1 (n + m), G x ^ 2)) := by
  refine (cubeMeanL2_comp_inv_smul_le hε hG n).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_sum_of_nonneg fun m _ => Real.sqrt_nonneg _]
  exact Finset.sum_congr rfl fun m hm =>
    eLpNorm_restrict_two_eq_ofReal_sqrt hG.aestronglyMeasurable (hi m hm)

/-! ## Finite sets of lattice points -/

open Classical in
/-- The lattice points `n ∈ ℤ^d` with `ε n ∈ V`, as a finite set when there are finitely many
(the empty set otherwise). -/
def latticeFinset (V : Set (Vec d)) (ε : ℝ) : Finset (LatticeIndex d) :=
  if h : {n : LatticeIndex d | ε • latticeShift n ∈ V}.Finite then h.toFinset else ∅

theorem mem_latticeFinset {V : Set (Vec d)} {ε : ℝ}
    (h : {n : LatticeIndex d | ε • latticeShift n ∈ V}.Finite) {n : LatticeIndex d} :
    n ∈ latticeFinset V ε ↔ ε • latticeShift n ∈ V := by
  simp only [latticeFinset, h, ↓reduceDIte, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]

/-- **The lattice norm of (6.23) over finitely many points**: if `A(εn) ≤ B(n)` for the lattice
points `εn ∈ V`, then `(ε^d ∑_{εn ∈ V} A(εn)^q)^{1/q} ≤ (ε^d ∑_{εn ∈ V} B(n)^q)^{1/q}`. -/
theorem latticeLqNorm_le_ofReal {V : Set (Vec d)} {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q)
    (hfin : {n : LatticeIndex d | ε • latticeShift n ∈ V}.Finite) {A : Vec d → ℝ≥0∞}
    {B : LatticeIndex d → ℝ} (hB0 : ∀ n, 0 ≤ B n)
    (hAB : ∀ n, ε • latticeShift n ∈ V → A (ε • latticeShift n) ≤ ENNReal.ofReal (B n)) :
    latticeLqNorm ε V q A ≤
      ENNReal.ofReal ((ε ^ d * ∑ n ∈ latticeFinset V ε, B n ^ q) ^ (1 / q)) := by
  set I := latticeFinset V ε with hI
  have hsum : ∑' z : {n : LatticeIndex d // ε • latticeShift n ∈ V},
      A (ε • latticeShift z.1) ^ q ≤ ∑ n ∈ I, ENNReal.ofReal (B n) ^ q := by
    calc ∑' z : {n : LatticeIndex d // ε • latticeShift n ∈ V}, A (ε • latticeShift z.1) ^ q
        ≤ ∑' z : ({n | ε • latticeShift n ∈ V} : Set (LatticeIndex d)),
            ENNReal.ofReal (B z) ^ q :=
          ENNReal.tsum_le_tsum fun z => ENNReal.rpow_le_rpow (hAB z.1 z.2) hq.le
      _ = ∑ n ∈ I, ENNReal.ofReal (B n) ^ q := by
          refine (tsum_subtype {n : LatticeIndex d | ε • latticeShift n ∈ V}
            (fun n => ENNReal.ofReal (B n) ^ q)).trans ?_
          rw [tsum_eq_sum (s := I)]
          · exact Finset.sum_congr rfl fun n hn => Set.indicator_of_mem
              (show n ∈ {n : LatticeIndex d | ε • latticeShift n ∈ V} from
                (mem_latticeFinset hfin).1 hn) _
          · intro n hn
            exact Set.indicator_of_notMem
              (show n ∉ {n : LatticeIndex d | ε • latticeShift n ∈ V} from
                fun h => hn ((mem_latticeFinset hfin).2 h)) _
  unfold latticeLqNorm
  calc (ENNReal.ofReal (ε ^ d) * ∑' z : {n : LatticeIndex d // ε • latticeShift n ∈ V},
        A (ε • latticeShift z.1) ^ q) ^ (1 / q)
      ≤ (ENNReal.ofReal (ε ^ d) * ∑ n ∈ I, ENNReal.ofReal (B n) ^ q) ^ (1 / q) :=
        ENNReal.rpow_le_rpow (by gcongr) (by positivity)
    _ = ENNReal.ofReal ((ε ^ d * ∑ n ∈ I, B n ^ q) ^ (1 / q)) := by
        have e : ∀ n, ENNReal.ofReal (B n) ^ q = ENNReal.ofReal (B n ^ q) := fun n =>
          ENNReal.ofReal_rpow_of_nonneg (hB0 n) hq.le
        simp_rw [e]
        rw [← ENNReal.ofReal_sum_of_nonneg fun n _ => Real.rpow_nonneg (hB0 n) q,
          ← ENNReal.ofReal_mul (pow_nonneg hε.le d),
          ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (pow_nonneg hε.le d)
            (Finset.sum_nonneg fun n _ => Real.rpow_nonneg (hB0 n) q)) (by positivity)]

/-! ## Lemma A.4 for finite sums -/

section LemmaA4

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Lemma A.4 for a finite sum**: `∑_{i ∈ I} X_i ≤ O_t(C_t |I| θ)` for nonnegative
`X_i ≤ O_t(θ)`, `C_t = lemmaA4Const t`: `osBound_integral_lemmaA4` for the counting measure of
`I`. -/
theorem osBound_finset_sum_lemmaA4 [IsProbabilityMeasure P] {ι : Type*} [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [Countable ι] (I : Finset ι) (hI : I.Nonempty)
    {X : ι → Ω → ℝ} {t θ : ℝ} (hX0 : ∀ i ω, 0 ≤ X i ω) (hX : ∀ i ∈ I, OsBound P (X i) t θ) :
    OsBound P (fun ω => ∑ i ∈ I, X i ω) t (lemmaA4Const t * (I.card * θ)) := by
  classical
  obtain ⟨i₀, hi₀⟩ := hI
  have ht0 : 0 < t := (hX i₀ hi₀).exponent_pos
  have hθ : 0 < θ := (hX i₀ hi₀).scale_pos
  set X' : ι → Ω → ℝ := fun i ω => if i ∈ I then X i ω else 0 with hX'
  have hX'b : ∀ i, OsBound P (X' i) t θ := fun i => by
    by_cases h : i ∈ I
    · simpa only [hX', h, ↓reduceIte] using hX i h
    · simpa only [hX', h, ↓reduceIte] using osBound_zero (P := P) ht0 hθ
  have hX'0 : ∀ i ω, 0 ≤ X' i ω := fun i ω => by
    by_cases h : i ∈ I
    · simp only [hX', h, ↓reduceIte]; exact hX0 i ω
    · simp only [hX', h, ↓reduceIte]; exact le_rfl
  set μ : Measure ι := Measure.count.restrict (I : Set ι) with hμ
  have hμI : μ Set.univ = I.card := by
    rw [hμ, Measure.restrict_apply_univ, Measure.count_apply_finset]
  have : IsFiniteMeasure μ := ⟨by rw [hμI]; exact ENNReal.natCast_lt_top _⟩
  have hint : ∀ f : ι → ℝ, ∫ i, f i ∂μ = ∑ i ∈ I, f i := fun f => by
    have hf : IntegrableOn f I Measure.count := by
      have h := IntegrableOn.finset (μ := μ) (s := I) (f := f)
      rwa [IntegrableOn, hμ, Measure.restrict_restrict_of_subset subset_rfl] at h
    rw [hμ, setIntegral_finset I hf]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Measure.real]
  have hXm : Measurable (Function.uncurry X') :=
    measurable_from_prod_countable_right fun i => (hX'b i).1
  have hθμ : ∫ _ : ι, θ ∂μ = I.card * θ := by
    rw [hint]
    simp
  obtain ⟨-, hB⟩ := osBound_integral_lemmaA4 (μ := μ) (θ := fun _ => θ) hXm hX'0
    measurable_const (integrable_const θ)
    (by rw [hθμ]; exact mul_pos (Nat.cast_pos.2 (Finset.card_pos.2 ⟨i₀, hi₀⟩)) hθ) hX'b
  rw [hθμ] at hB
  refine hB.of_le (Finset.measurable_sum _ fun i hi => (hX i hi).1) fun ω => le_of_eq ?_
  rw [hint]
  exact Finset.sum_congr rfl fun i hi => by simp only [hX', hi, ↓reduceIte]

/-- **The weighted `ℓ^q` sum of Lemma A.4**: for `q > 0`, `w > 0`, nonnegative
`Y_i ≤ O_s(θ)` (`i ∈ I`) and `w |I| ≤ V`,
`(w ∑_{i ∈ I} Y_i^q)^{1/q} ≤ O_s((C_{s/q} V)^{1/q} θ)`: `Y_i^q ≤ O_{s/q}(θ^q)`, Lemma A.4 for
the sum, and the root. -/
theorem osBound_weighted_lq_finset_sum [IsProbabilityMeasure P] {ι : Type*} [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [Countable ι] (I : Finset ι) {Y : ι → Ω → ℝ}
    {s θ q w V : ℝ} (hs : 0 < s) (hθ : 0 < θ) (hq : 0 < q) (hw : 0 < w) (hV : 0 < V)
    (hcount : w * I.card ≤ V) (hY0 : ∀ i ω, 0 ≤ Y i ω) (hY : ∀ i ∈ I, OsBound P (Y i) s θ) :
    OsBound P (fun ω => (w * ∑ i ∈ I, Y i ω ^ q) ^ (1 / q)) s
      ((lemmaA4Const (s / q) * V) ^ (1 / q) * θ) := by
  have hκ : 1 ≤ lemmaA4Const (s / q) := one_le_lemmaA4Const (div_pos hs hq)
  rcases I.eq_empty_or_nonempty with hI | hI
  · subst hI
    simp only [Finset.sum_empty, mul_zero, Real.zero_rpow (one_div_pos.2 hq).ne']
    exact osBound_zero hs
      (mul_pos (Real.rpow_pos_of_pos (mul_pos (by linarith) hV) _) hθ)
  have h1 : ∀ i ∈ I, OsBound P (fun ω => Y i ω ^ q) (s / q) (θ ^ q) := fun i hi =>
    (hY i hi).rpow (hY0 i) hq
  have h2 := (osBound_finset_sum_lemmaA4 I hI
    (fun i ω => Real.rpow_nonneg (hY0 i ω) q) h1).const_mul hw
  have hθq : 0 < θ ^ q := Real.rpow_pos_of_pos hθ q
  have h3 := h2.mono_scale (θ' := lemmaA4Const (s / q) * V * θ ^ q) (by
    calc w * (lemmaA4Const (s / q) * (I.card * θ ^ q))
        = lemmaA4Const (s / q) * (w * I.card) * θ ^ q := by ring
      _ ≤ lemmaA4Const (s / q) * V * θ ^ q := by gcongr)
  have h4 := h3.rpow (fun ω => mul_nonneg hw.le (Finset.sum_nonneg fun i _ =>
    Real.rpow_nonneg (hY0 i ω) q)) (one_div_pos.2 hq)
  have e1 : s / q / (1 / q) = s := by field_simp
  have e2 : (lemmaA4Const (s / q) * V * θ ^ q) ^ (1 / q) =
      (lemmaA4Const (s / q) * V) ^ (1 / q) * θ := by
    rw [Real.mul_rpow (mul_pos (by linarith) hV).le hθq.le, ← Real.rpow_mul hθ.le,
      mul_one_div_cancel hq.ne', Real.rpow_one]
  rw [e1, e2] at h4
  exact h4

end LemmaA4

/-! ## The heat average of the rescaled corrector -/

/-- The constant `(2e)^d` of the Gaussian comparison `heatKernel_zero_le_cell`. -/
def heatCellWeight (d : ℕ) : ℝ := (2 * Real.exp 1) ^ d

theorem heatCellWeight_pos : 0 < heatCellWeight d := by
  unfold heatCellWeight
  positivity

theorem heatKernel_zero_eq {r : ℝ} (hr : 0 < r) (y : Vec d) :
    heatKernel 0 r y = (4 * Real.pi) ^ (-(d : ℝ) / 2) * (r ^ d)⁻¹ *
      Real.exp (-euclideanSq y / (4 * r ^ 2)) := by
  have h : (r ^ 2) ^ (-(d : ℝ) / 2) = (r ^ d)⁻¹ := by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le,
      show ((2 : ℕ) : ℝ) * (-(d : ℝ) / 2) = -(d : ℝ) by push_cast; ring,
      Real.rpow_neg hr.le, Real.rpow_natCast]
  unfold heatKernel euclideanHeatKernel
  rw [sub_zero, Real.mul_rpow (by positivity) (by positivity), h]

theorem heatKernel_zero_pos {r : ℝ} (hr : 0 < r) (y : Vec d) : 0 < heatKernel 0 r y := by
  rw [heatKernel_zero_eq hr]
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos (by positivity) _) (inv_pos.2 (pow_pos hr d)))
    (Real.exp_pos _)

theorem measurable_heatKernel_zero (r : ℝ) : Measurable (heatKernel (0 : Vec d) r) := by
  have h : Continuous (heatKernel (0 : Vec d) r) := by
    unfold heatKernel euclideanHeatKernel euclideanSq dot
    fun_prop
  exact h.measurable

private theorem euclideanSq_nonneg_rls (y : Vec d) : 0 ≤ euclideanSq y := by
  unfold euclideanSq dot
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

/-- **A larger scale**: `Φ_{0,r} ≤ (r'/r)^d Φ_{0,r'}` for `0 < r ≤ r'`. -/
theorem heatKernel_zero_le_of_le {r r' : ℝ} (hr : 0 < r) (hrr : r ≤ r') (y : Vec d) :
    heatKernel 0 r y ≤ (r' / r) ^ d * heatKernel 0 r' y := by
  have hr' : 0 < r' := hr.trans_le hrr
  rw [heatKernel_zero_eq hr, heatKernel_zero_eq hr']
  have hE : Real.exp (-euclideanSq y / (4 * r ^ 2)) ≤
      Real.exp (-euclideanSq y / (4 * r' ^ 2)) := by
    refine Real.exp_le_exp.2 ?_
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (euclideanSq_nonneg_rls y) (mul_pos four_pos (pow_pos hr 2))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hrr 2) (by norm_num))
  have h1 : (r' / r) ^ d * (r' ^ d)⁻¹ = (r ^ d)⁻¹ := by
    rw [div_pow]
    field_simp
  have hc : 0 ≤ (4 * Real.pi) ^ (-(d : ℝ) / 2) * (r ^ d)⁻¹ :=
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (inv_nonneg.2 (pow_pos hr d).le)
  calc (4 * Real.pi) ^ (-(d : ℝ) / 2) * (r ^ d)⁻¹ * Real.exp (-euclideanSq y / (4 * r ^ 2))
      ≤ (4 * Real.pi) ^ (-(d : ℝ) / 2) * (r ^ d)⁻¹ *
          Real.exp (-euclideanSq y / (4 * r' ^ 2)) := mul_le_mul_of_nonneg_left hE hc
    _ = _ := by rw [← h1]; ring

/-- **Neighbouring points**: for `r ≥ 1` and `|yᵢ - y'ᵢ| ≤ 1`,
`Φ_{0,r}(y) ≤ (2e)^d Φ_{0,2r}(y')`, from `|y'|² ≤ 2|y|² + 2d`. -/
theorem heatKernel_zero_le_cell {r : ℝ} (hr : 1 ≤ r) {y y' : Vec d}
    (hyy : ∀ i, |y i - y' i| ≤ 1) :
    heatKernel 0 r y ≤ heatCellWeight d * heatKernel 0 (2 * r) y' := by
  have hr0 : 0 < r := by linarith
  rw [heatKernel_zero_eq hr0, heatKernel_zero_eq (by linarith : (0 : ℝ) < 2 * r), heatCellWeight]
  have hS : 0 ≤ euclideanSq y := euclideanSq_nonneg_rls y
  have hS' : euclideanSq y' ≤ 2 * euclideanSq y + 2 * d := by
    simp only [euclideanSq, dot]
    have h : ∀ i, y' i * y' i ≤ 2 * (y i * y i) + 2 := fun i => by
      have h1 := (abs_le.1 (hyy i)).1
      have h2 := (abs_le.1 (hyy i)).2
      nlinarith [sq_nonneg (2 * y i - y' i),
        mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - (y i - y' i))
          (by linarith : (0 : ℝ) ≤ 1 + (y i - y' i))]
    calc ∑ i, y' i * y' i ≤ ∑ i, (2 * (y i * y i) + 2) := Finset.sum_le_sum fun i _ => h i
      _ = 2 * ∑ i, y i * y i + 2 * d := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        ring
  have hexp : Real.exp (-euclideanSq y / (4 * r ^ 2)) ≤
      Real.exp 1 ^ d * Real.exp (-euclideanSq y' / (4 * (2 * r) ^ 2)) := by
    rw [Real.exp_one_pow, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hr2 : 1 ≤ r ^ 2 := one_le_pow₀ hr
    have hnum : 0 ≤ 16 * r ^ 2 * d - euclideanSq y' + 4 * euclideanSq y := by
      nlinarith [mul_nonneg (sub_nonneg.2 hr2) (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
    have e : (d : ℝ) + -euclideanSq y' / (4 * (2 * r) ^ 2) - -euclideanSq y / (4 * r ^ 2) =
        (16 * r ^ 2 * d - euclideanSq y' + 4 * euclideanSq y) / (16 * r ^ 2) := by
      field_simp
      ring
    have := div_nonneg hnum (by positivity : (0 : ℝ) ≤ 16 * r ^ 2)
    linarith
  have h2 : (2 * Real.exp 1) ^ d * ((2 * r) ^ d)⁻¹ = Real.exp 1 ^ d * (r ^ d)⁻¹ := by
    rw [mul_pow, mul_pow, mul_inv,
      show (2 : ℝ) ^ d * Real.exp 1 ^ d * ((2 ^ d)⁻¹ * (r ^ d)⁻¹) =
        (2 ^ d * (2 ^ d)⁻¹) * (Real.exp 1 ^ d * (r ^ d)⁻¹) by ring,
      mul_inv_cancel₀ (by positivity), one_mul]
  have hc : 0 ≤ (4 * Real.pi) ^ (-(d : ℝ) / 2) * (r ^ d)⁻¹ :=
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (inv_nonneg.2 (pow_pos hr0 d).le)
  calc (4 * Real.pi) ^ (-(d : ℝ) / 2) * (r ^ d)⁻¹ * Real.exp (-euclideanSq y / (4 * r ^ 2))
      ≤ (4 * Real.pi) ^ (-(d : ℝ) / 2) * (r ^ d)⁻¹ *
          (Real.exp 1 ^ d * Real.exp (-euclideanSq y' / (4 * (2 * r) ^ 2))) :=
        mul_le_mul_of_nonneg_left hexp hc
    _ = (4 * Real.pi) ^ (-(d : ℝ) / 2) * (Real.exp 1 ^ d * (r ^ d)⁻¹) *
          Real.exp (-euclideanSq y' / (4 * (2 * r) ^ 2)) := by ring
    _ = _ := by rw [← h2]; ring

theorem measurable_cellIndex_one : Measurable (cellIndex (d := d) 1) :=
  measurable_pi_iff.mpr fun i =>
    Int.measurable_floor.comp (((measurable_pi_apply i).div_const 1).add_const _)

theorem abs_sub_le_one_of_mem_latticeCell {m : LatticeIndex d} {y y' : Vec d}
    (hy : y ∈ latticeCell 1 m) (hy' : y' ∈ latticeCell 1 m) (i : Fin d) : |y i - y' i| ≤ 1 := by
  obtain ⟨h1, h2⟩ := hy i
  obtain ⟨h3, h4⟩ := hy' i
  rw [abs_le]
  constructor <;> linarith

/-- **The heat average by lattice cells**: for `r ≥ 1`,
`∫ Φ_{0,r} |G| ≤ ∫ (2e)^d Φ_{0,2r}(y) ‖G‖_{L²([y])} dy`, `[y]` the unit cell of `y`: on a cell,
`Φ_{0,r}` is below the cell average of `(2e)^d Φ_{0,2r}`, and `‖G‖_{L¹} ≤ ‖G‖_{L²}` on a cell
of volume one. -/
theorem lintegral_heatKernel_mul_enorm_le {r : ℝ} (hr : 1 ≤ r) {G : Vec d → ℝ}
    (hG : Measurable G) :
    ∫⁻ y, ENNReal.ofReal (heatKernel 0 r y) * ‖G y‖ₑ ≤
      ∫⁻ y, ENNReal.ofReal (heatCellWeight d * heatKernel 0 (2 * r) y) *
        eLpNorm G 2 (volume.restrict (latticeCell 1 (cellIndex 1 y))) := by
  have split : ∀ F : Vec d → ℝ≥0∞, ∫⁻ y, F y = ∑' m, ∫⁻ y in latticeCell 1 m, F y := fun F => by
    rw [← lintegral_iUnion (fun m => measurableSet_latticeCell 1 m)
      pairwise_disjoint_latticeCell_one, iUnion_latticeCell_one, Measure.restrict_univ]
  set W : Vec d → ℝ≥0∞ := fun y => ENNReal.ofReal (heatCellWeight d * heatKernel 0 (2 * r) y)
    with hW
  have hWm : Measurable W :=
    ENNReal.measurable_ofReal.comp ((measurable_heatKernel_zero _).const_mul _)
  rw [split, split]
  refine ENNReal.tsum_le_tsum fun m => ?_
  have hcell := measurableSet_latticeCell (d := d) 1 m
  have hprob : IsProbabilityMeasure (volume.restrict (latticeCell 1 m)) :=
    ⟨by rw [Measure.restrict_apply_univ, volume_latticeCell_one]⟩
  have hpt : ∀ y ∈ latticeCell 1 m,
      ENNReal.ofReal (heatKernel 0 r y) ≤ ∫⁻ y' in latticeCell 1 m, W y' := by
    intro y hy
    calc ENNReal.ofReal (heatKernel 0 r y)
        = ∫⁻ _ in latticeCell 1 m, ENNReal.ofReal (heatKernel 0 r y) := by
          rw [setLIntegral_const, volume_latticeCell_one, mul_one]
      _ ≤ ∫⁻ y' in latticeCell 1 m, W y' :=
          setLIntegral_mono hWm fun y' hy' => ENNReal.ofReal_le_ofReal
            (heatKernel_zero_le_cell hr (abs_sub_le_one_of_mem_latticeCell hy hy'))
  calc ∫⁻ y in latticeCell 1 m, ENNReal.ofReal (heatKernel 0 r y) * ‖G y‖ₑ
      ≤ ∫⁻ y in latticeCell 1 m, (∫⁻ y' in latticeCell 1 m, W y') * ‖G y‖ₑ :=
        setLIntegral_mono (measurable_const.mul hG.enorm) fun y hy => by
          gcongr
          exact hpt y hy
    _ = (∫⁻ y' in latticeCell 1 m, W y') * ∫⁻ y in latticeCell 1 m, ‖G y‖ₑ :=
        lintegral_const_mul _ hG.enorm
    _ ≤ (∫⁻ y' in latticeCell 1 m, W y') * eLpNorm G 2 (volume.restrict (latticeCell 1 m)) := by
        gcongr
        rw [← eLpNorm_one_eq_lintegral_enorm]
        · exact eLpNorm_le_eLpNorm_of_exponent_le one_le_two
        · exact hG.aestronglyMeasurable
    _ = ∫⁻ y in latticeCell 1 m,
          W y * eLpNorm G 2 (volume.restrict (latticeCell 1 (cellIndex 1 y))) := by
        rw [← lintegral_mul_const _ hWm]
        refine setLIntegral_congr_fun hcell fun y hy => ?_
        simp only [(mem_latticeCell_iff one_pos).1 hy]

/-- The heat average of `f` with `|f| ≤ ∑_k |G_k|`, by the lattice cells. -/
theorem enorm_integral_heatKernel_mul_le {r : ℝ} (hr : 1 ≤ r) {f : Vec d → ℝ} {ι : Type*}
    (s : Finset ι) {G : ι → Vec d → ℝ} (hG : ∀ k, Measurable (G k))
    (hfG : ∀ y, |f y| ≤ ∑ k ∈ s, |G k y|) :
    ‖∫ y, heatKernel 0 r y * f y‖ₑ ≤ ∑ k ∈ s, ∫⁻ y,
      ENNReal.ofReal (heatCellWeight d * heatKernel 0 (2 * r) y) *
        eLpNorm (G k) 2 (volume.restrict (latticeCell 1 (cellIndex 1 y))) := by
  calc ‖∫ y, heatKernel 0 r y * f y‖ₑ ≤ ∫⁻ y, ‖heatKernel 0 r y * f y‖ₑ :=
        enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ y, ∑ k ∈ s, ENNReal.ofReal (heatKernel 0 r y) * ‖G k y‖ₑ := lintegral_mono fun y => by
        rw [enorm_mul, Real.enorm_of_nonneg (heatKernel_nonneg _ _ _), ← Finset.mul_sum]
        gcongr
        rw [Real.enorm_eq_ofReal_abs]
        calc ENNReal.ofReal |f y| ≤ ENNReal.ofReal (∑ k ∈ s, |G k y|) :=
              ENNReal.ofReal_le_ofReal (hfG y)
          _ = ∑ k ∈ s, ‖G k y‖ₑ := by
              rw [ENNReal.ofReal_sum_of_nonneg fun k _ => abs_nonneg _]
              simp only [Real.enorm_eq_ofReal_abs]
    _ = ∑ k ∈ s, ∫⁻ y, ENNReal.ofReal (heatKernel 0 r y) * ‖G k y‖ₑ :=
        lintegral_finsetSum _ fun k _ =>
          (measurable_heatKernel_zero r).ennreal_ofReal.mul (hG k).enorm
    _ ≤ _ := Finset.sum_le_sum fun k _ => lintegral_heatKernel_mul_enorm_le hr (hG k)

/-- **The heat term**: `∫ (2e)^d Φ_{0,2/ε}(y) c_{[y]} dy` for unit-cell values `c`, the bound of
the heat average `(F ∗ Φ_{1/ε})(0)` of (6.17) by the unit-cell norms `c_m` of `F`. -/
def heatCellTerm (c : LatticeIndex d → ℝ) (ε : ℝ) : ℝ :=
  ∫ y, heatCellWeight d * heatKernel 0 (2 * ε⁻¹) y * c (cellIndex 1 y)

theorem heatCellTerm_nonneg {c : LatticeIndex d → ℝ} (hc0 : ∀ m, 0 ≤ c m) (ε : ℝ) :
    0 ≤ heatCellTerm c ε :=
  integral_nonneg fun _ =>
    mul_nonneg (mul_nonneg heatCellWeight_pos.le (heatKernel_nonneg _ _ _)) (hc0 _)

/-- Integrability at every scale from integrability at the integer scales `N + 1`. -/
theorem integrable_heatCell_of_forall_nat {c : LatticeIndex d → ℝ} (hc0 : ∀ m, 0 ≤ c m)
    (hN : ∀ N : ℕ, Integrable fun y => heatKernel 0 ((N : ℝ) + 1) y * c (cellIndex 1 y))
    {r : ℝ} (hr : 0 < r) (w : ℝ) :
    Integrable fun y => w * heatKernel 0 r y * c (cellIndex 1 y) := by
  have hrN : r ≤ (⌈r⌉₊ : ℝ) + 1 := (Nat.le_ceil r).trans (by linarith)
  have hcm : Measurable fun y => c (cellIndex 1 y) :=
    (measurable_of_countable c).comp measurable_cellIndex_one
  refine ((hN ⌈r⌉₊).const_mul (|w| * (((⌈r⌉₊ : ℝ) + 1) / r) ^ d)).mono'
    (((measurable_heatKernel_zero r).const_mul w).mul hcm).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (heatKernel_nonneg _ _ _),
    abs_of_nonneg (hc0 _)]
  calc |w| * heatKernel 0 r y * c (cellIndex 1 y)
      ≤ |w| * ((((⌈r⌉₊ : ℝ) + 1) / r) ^ d * heatKernel 0 ((⌈r⌉₊ : ℝ) + 1) y) *
          c (cellIndex 1 y) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (heatKernel_zero_le_of_le hr hrN y) (abs_nonneg w)) (hc0 _)
    _ = _ := by ring

/-- The lattice-cell bound of `lintegral_heatKernel_mul_enorm_le` as a real number. -/
theorem lintegral_heatCell_eq_ofReal {G : Vec d → ℝ} {c : LatticeIndex d → ℝ}
    (hc0 : ∀ m, 0 ≤ c m)
    (hGc : ∀ m, eLpNorm G 2 (volume.restrict (latticeCell 1 m)) = ENNReal.ofReal (c m))
    {ε : ℝ}
    (hi : Integrable fun y => heatCellWeight d * heatKernel 0 (2 * ε⁻¹) y * c (cellIndex 1 y)) :
    ∫⁻ y, ENNReal.ofReal (heatCellWeight d * heatKernel 0 (2 * ε⁻¹) y) *
        eLpNorm G 2 (volume.restrict (latticeCell 1 (cellIndex 1 y))) =
      ENNReal.ofReal (heatCellTerm c ε) := by
  simp_rw [hGc]
  rw [heatCellTerm, ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun y =>
    mul_nonneg (mul_nonneg heatCellWeight_pos.le (heatKernel_nonneg _ _ _)) (hc0 _))]
  refine lintegral_congr fun y => ?_
  rw [ENNReal.ofReal_mul (mul_nonneg heatCellWeight_pos.le (heatKernel_nonneg _ _ _))]

/-- **The heat average `(f ∗ Φ_{1/ε})(0)`** for `ε ∈ (0, 1]` and `|f| ≤ ∑_k |G_k|`, where
`‖G_k‖_{L²(m + □₀)} = c_k(m)`: `|(f ∗ Φ_{1/ε})(0)| ≤ ∑_k heatCellTerm c_k ε`. -/
theorem enorm_integral_heatKernel_le_heatCellTerm {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {f : Vec d → ℝ} {ι : Type*} (s : Finset ι) {G : ι → Vec d → ℝ} (hG : ∀ k, Measurable (G k))
    (hfG : ∀ y, |f y| ≤ ∑ k ∈ s, |G k y|) {c : ι → LatticeIndex d → ℝ}
    (hc0 : ∀ k m, 0 ≤ c k m)
    (hGc : ∀ k m, eLpNorm (G k) 2 (volume.restrict (latticeCell 1 m)) = ENNReal.ofReal (c k m))
    (hi : ∀ k, Integrable fun y =>
      heatCellWeight d * heatKernel 0 (2 * ε⁻¹) y * c k (cellIndex 1 y)) :
    ‖∫ y, heatKernel 0 ε⁻¹ y * f y‖ₑ ≤ ENNReal.ofReal (∑ k ∈ s, heatCellTerm (c k) ε) := by
  refine (enorm_integral_heatKernel_mul_le ((one_le_inv₀ hε).2 hε1) s hG hfG).trans
    (le_of_eq ?_)
  rw [ENNReal.ofReal_sum_of_nonneg fun k _ => heatCellTerm_nonneg (hc0 k) ε]
  exact Finset.sum_congr rfl fun k _ => lintegral_heatCell_eq_ofReal (hc0 k) (hGc k) (hi k)

/-! ## The cube norm of the rescaled corrector -/

/-- The bound of `‖φ^ε‖_{L̲²(εn + 2ε□₀)}` by unit-cell values `c`: the `3^d` cells of the cube
and the heat term. -/
def cubeCellTerm (c : LatticeIndex d → ℝ) (ε : ℝ) (n : LatticeIndex d) : ℝ :=
  ∑ m ∈ neighbourOffsets d, c (n + m) + heatCellTerm c ε

/-- **The cube norm of the rescaled corrector** (6.17): for `ε ∈ (0, 1]`, `|f| ≤ ∑_k |G_k|`
with `‖G_k‖_{L²(m + □₀)} = c_k(m)` and the heat terms integrable,
`‖f^ε‖_{L̲²(εn + 2ε□₀)} ≤ ∑_k cubeCellTerm c_k ε n`. -/
theorem cubeMeanL2_rescaledCorrector_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {f : Vec d → ℝ}
    (hf : Measurable f) {ι : Type*} (s : Finset ι) {G : ι → Vec d → ℝ}
    (hG : ∀ k, Measurable (G k)) (hfG : ∀ y, |f y| ≤ ∑ k ∈ s, |G k y|)
    {c : ι → LatticeIndex d → ℝ} (hc0 : ∀ k m, 0 ≤ c k m)
    (hGc : ∀ k m, eLpNorm (G k) 2 (volume.restrict (latticeCell 1 m)) = ENNReal.ofReal (c k m))
    (hi : ∀ k, Integrable fun y =>
      heatCellWeight d * heatKernel 0 (2 * ε⁻¹) y * c k (cellIndex 1 y))
    (n : LatticeIndex d) :
    cubeMeanL2 ε (rescaledCorrector ε f) (ε • latticeShift n) ≤
      ENNReal.ofReal (∑ k ∈ s, cubeCellTerm (c k) ε n) := by
  set μ := PDE.normalizedVolumeOn (cube (ε • latticeShift n) (2 * ε)) with hμ
  have : IsProbabilityMeasure μ :=
    PDE.isProbabilityMeasure_normalizedVolumeOn_of_pos_of_lt_top
      (pos_iff_ne_zero.2 (volume_cube_ne_zero _ (by linarith))) (volume_cube_lt_top _ _)
  have hGs : ∀ k, Measurable fun x => |G k (ε⁻¹ • x)| := fun k =>
    continuous_abs.measurable.comp ((hG k).comp (measurable_const_smul _))
  have hfs : Measurable fun x => f (ε⁻¹ • x) := hf.comp (measurable_const_smul _)
  have h1 : cubeMeanL2 ε (rescaledCorrector ε f) (ε • latticeShift n) ≤
      eLpNorm (fun x => ∑ k ∈ s, |G k (ε⁻¹ • x)| +
        |∫ y, heatKernel 0 ε⁻¹ y * f y|) 2 μ := by
    unfold cubeMeanL2 PDE.eLpMeanNormOn
    refine eLpNorm_mono_real (hfs.sub measurable_const).aestronglyMeasurable fun x => ?_
    rw [Real.norm_eq_abs]
    unfold rescaledCorrector
    refine abs_sub_le_iff.2 ⟨?_, ?_⟩
    · linarith [le_abs_self (f (ε⁻¹ • x)), neg_abs_le (∫ y, heatKernel 0 ε⁻¹ y * f y),
        hfG (ε⁻¹ • x)]
    · linarith [neg_abs_le (f (ε⁻¹ • x)), le_abs_self (∫ y, heatKernel 0 ε⁻¹ y * f y),
        hfG (ε⁻¹ • x)]
  have hsum : (fun x => ∑ k ∈ s, |G k (ε⁻¹ • x)|) = ∑ k ∈ s, fun x => |G k (ε⁻¹ • x)| := by
    ext x
    simp [Finset.sum_apply]
  have h2 : eLpNorm (fun x => ∑ k ∈ s, |G k (ε⁻¹ • x)| + |∫ y, heatKernel 0 ε⁻¹ y * f y|) 2 μ ≤
      ∑ k ∈ s, ENNReal.ofReal (∑ m ∈ neighbourOffsets d, c k (n + m)) +
        ENNReal.ofReal (∑ k ∈ s, heatCellTerm (c k) ε) := by
    refine (eLpNorm_add_le (f := fun x => ∑ k ∈ s, |G k (ε⁻¹ • x)|)
      (g := fun _ => |∫ y, heatKernel 0 ε⁻¹ y * f y|) one_le_two).trans (add_le_add ?_ ?_)
    · rw [hsum]
      refine (eLpNorm_sum_le one_le_two).trans
        (Finset.sum_le_sum fun k _ => ?_)
      calc eLpNorm (fun x => |G k (ε⁻¹ • x)|) 2 μ
          ≤ cubeMeanL2 ε (fun x => G k (ε⁻¹ • x)) (ε • latticeShift n) :=
            eLpNorm_mono (hGs k).aestronglyMeasurable fun x => by
              simp [Real.norm_eq_abs]
        _ ≤ _ := cubeMeanL2_comp_inv_smul_le hε (hG k) n
        _ = ENNReal.ofReal (∑ m ∈ neighbourOffsets d, c k (n + m)) := by
            rw [ENNReal.ofReal_sum_of_nonneg fun m _ => hc0 k _]
            exact Finset.sum_congr rfl fun m _ => hGc k _
    · rw [eLpNorm_const _ two_ne_zero (IsProbabilityMeasure.ne_zero μ), measure_univ,
        ENNReal.one_rpow, mul_one, Real.enorm_eq_ofReal_abs, abs_abs,
        ← Real.enorm_eq_ofReal_abs]
      exact enorm_integral_heatKernel_le_heatCellTerm hε hε1 s hG hfG hc0 hGc hi
  refine (h1.trans h2).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => Finset.sum_nonneg fun m _ => hc0 k _,
    ← ENNReal.ofReal_add (Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun m _ => hc0 k _)
      (Finset.sum_nonneg fun k _ => heatCellTerm_nonneg (hc0 k) ε),
    ← Finset.sum_add_distrib]
  rfl

/-! ## The random heat and cube terms (Lemma A.4) -/

section RandomHeat

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Lemma A.4 for the heat integral of cell variables**: if `c_m ≤ O_s(θ)` for every cell,
then almost surely `y ↦ w Φ_{0,r}(y) c_{[y]}` is integrable and its integral is
`O_s(C_s w θ)`. -/
theorem osBound_integral_heatKernel_cell [IsProbabilityMeasure P]
    {c : LatticeIndex d → Ω → ℝ} {s θ : ℝ} (hc0 : ∀ m ω, 0 ≤ c m ω)
    (hc : ∀ m, OsBound P (c m) s θ) {r w : ℝ} (hr : 0 < r) (hw : 0 < w) :
    (∀ᵐ ω ∂P, Integrable fun y => w * heatKernel 0 r y * c (cellIndex 1 y) ω) ∧
      OsBound P (fun ω => ∫ y, w * heatKernel 0 r y * c (cellIndex 1 y) ω) s
        (lemmaA4Const s * (w * θ)) := by
  have hpos : ∀ y : Vec d, 0 < w * heatKernel 0 r y := fun y =>
    mul_pos hw (heatKernel_zero_pos hr y)
  have hcm : Measurable fun q : Ω × LatticeIndex d => c q.2 q.1 :=
    measurable_from_prod_countable_left fun m => (hc m).1
  have hXm : Measurable (Function.uncurry fun (y : Vec d) (ω : Ω) =>
      w * heatKernel 0 r y * c (cellIndex 1 y) ω) :=
    (((measurable_heatKernel_zero r).const_mul w).comp measurable_fst).mul
      (hcm.comp (measurable_snd.prodMk (measurable_cellIndex_one.comp measurable_fst)))
  have hθi : Integrable fun y : Vec d => w * heatKernel 0 r y * θ :=
    ((integrable_heatKernel 0 hr).const_mul w).mul_const θ
  have hθint : ∫ y : Vec d, w * heatKernel 0 r y * θ = w * θ := by
    rw [integral_mul_const, integral_const_mul, integral_heatKernel 0 hr, mul_one]
  have hθ := (hc 0).scale_pos
  obtain ⟨h1, h2⟩ := osBound_integral_lemmaA4 (P := P) (μ := volume)
    (θ := fun y => w * heatKernel 0 r y * θ) hXm (fun y ω => mul_nonneg (hpos y).le (hc0 _ ω))
    (((measurable_heatKernel_zero r).const_mul w).mul_const θ) hθi
    (by rw [hθint]; exact mul_pos hw hθ) (fun y => (hc (cellIndex 1 y)).const_mul (hpos y))
  rw [hθint] at h2
  exact ⟨h1, h2⟩

/-- **One event for every scale**: almost surely `y ↦ w Φ_{0,r}(y) c_{[y]}` is integrable for
every `r > 0` and `w`. -/
theorem ae_integrable_heatCell [IsProbabilityMeasure P] {c : LatticeIndex d → Ω → ℝ} {s θ : ℝ}
    (hc0 : ∀ m ω, 0 ≤ c m ω) (hc : ∀ m, OsBound P (c m) s θ) :
    ∀ᵐ ω ∂P, ∀ r : ℝ, 0 < r → ∀ w : ℝ,
      Integrable fun y => w * heatKernel 0 r y * c (cellIndex 1 y) ω := by
  have h : ∀ᵐ ω ∂P, ∀ N : ℕ,
      Integrable fun y => heatKernel 0 ((N : ℝ) + 1) y * c (cellIndex 1 y) ω := by
    refine ae_all_iff.2 fun N => ?_
    filter_upwards [(osBound_integral_heatKernel_cell hc0 hc (r := (N : ℝ) + 1) (w := 1)
      (by positivity) one_pos).1] with ω hω
    simpa only [one_mul] using hω
  filter_upwards [h] with ω hω r hr w
  exact integrable_heatCell_of_forall_nat (fun m => hc0 m ω) hω hr w

/-- **The heat term is `O_s`** (Lemma A.4). -/
theorem osBound_heatCellTerm [IsProbabilityMeasure P] {c : LatticeIndex d → Ω → ℝ} {s θ : ℝ}
    (hc0 : ∀ m ω, 0 ≤ c m ω) (hc : ∀ m, OsBound P (c m) s θ) {ε : ℝ} (hε : 0 < ε) :
    OsBound P (fun ω => heatCellTerm (fun m => c m ω) ε) s
      (lemmaA4Const s * (heatCellWeight d * θ)) :=
  (osBound_integral_heatKernel_cell hc0 hc (mul_pos two_pos (inv_pos.2 hε))
    heatCellWeight_pos).2

/-- The scale `(3^d + C_s (2e)^d) θ` of `osBound_cubeCellTerm`. -/
def cubeCellScale (d : ℕ) (s θ : ℝ) : ℝ := (3 ^ d + lemmaA4Const s * heatCellWeight d) * θ

/-- **The cube term is `O_s`** for `s ≥ 1`: the `3^d` cells and the heat term. -/
theorem osBound_cubeCellTerm [IsProbabilityMeasure P] {c : LatticeIndex d → Ω → ℝ} {s θ : ℝ}
    (hs : 1 ≤ s) (hc0 : ∀ m ω, 0 ≤ c m ω) (hc : ∀ m, OsBound P (c m) s θ) {ε : ℝ}
    (hε : 0 < ε) (n : LatticeIndex d) :
    OsBound P (fun ω => cubeCellTerm (fun m => c m ω) ε n) s (cubeCellScale d s θ) := by
  have h1 := osBound_finset_sum (neighbourOffsets d) ⟨0, by simp [neighbourOffsets]⟩ hs
    (fun m _ => hc (n + m))
  have h := osBound_add h1 (osBound_heatCellTerm hc0 hc hε) hs
  refine h.mono_scale (le_of_eq ?_)
  rw [Finset.sum_const, card_neighbourOffsets, nsmul_eq_mul, cubeCellScale]
  push_cast
  ring

end RandomHeat

/-- **The inputs of the cube and heat bounds for a stationary field**: for a stationary field `F`
(Definition 3.14), a measurable `g ≥ 0` with `(∫_{□₀} g(F))^{1/2} ≤ O_s(θ)` and `g(F)` almost
surely integrable on `□₀`, the cell norms `c_m = (∫_{m + □₀} g(F))^{1/2}` satisfy
`c_m ≤ O_s(θ)` for every `m`, and almost surely `‖(g(F))^{1/2}‖_{L²(m + □₀)} = c_m` for every
`m` and the heat terms are integrable at every scale. -/
theorem IsStationaryRandomField.heatCell_inputs {Λ : ℝ} {P : Measure (CoefficientField d Λ)}
    {S : Type*} [MeasurableSpace S] {F : CoefficientField d Λ → Vec d → S}
    (hP : LawHypotheses P) (hF : IsStationaryRandomField P F) {g : S → ℝ} (hg : Measurable g)
    (hg0 : ∀ v, 0 ≤ g v) {s θ : ℝ}
    (hOs : OsBound P (fun a => Real.sqrt (∫ x in unitCell d, g (F a x))) s θ)
    (hint : ∀ᵐ a ∂P, IntegrableOn (fun x => g (F a x)) (unitCell d)) :
    (∀ m, OsBound P (fun a => Real.sqrt (∫ x in latticeCell 1 m, g (F a x))) s θ) ∧
      ∀ᵐ a ∂P, (∀ m, eLpNorm (fun x => Real.sqrt (g (F a x))) 2
          (volume.restrict (latticeCell 1 m)) =
            ENNReal.ofReal (Real.sqrt (∫ x in latticeCell 1 m, g (F a x)))) ∧
        ∀ r : ℝ, 0 < r → ∀ w : ℝ, Integrable fun y => w * heatKernel 0 r y *
          Real.sqrt (∫ x in latticeCell 1 (cellIndex 1 y), g (F a x)) := by
  have : IsProbabilityMeasure P := hP.1
  have hc : ∀ m, OsBound P (fun a => Real.sqrt (∫ x in latticeCell 1 m, g (F a x))) s θ :=
    fun m => hF.osBound_sqrt_latticeCell hP hg hOs m
  refine ⟨hc, ?_⟩
  have hcell : ∀ᵐ a ∂P, ∀ m, IntegrableOn (fun x => g (F a x)) (latticeCell 1 m) :=
    ae_all_iff.2 fun m => hF.ae_integrableOn_latticeCell hP hint m
  filter_upwards [hcell, ae_integrable_heatCell (fun m a => Real.sqrt_nonneg _) hc]
    with a ha hb
  refine ⟨fun m => ?_, hb⟩
  have hFa : Measurable (F a) := hF.1.comp (measurable_const.prodMk measurable_id)
  have hsq : IntegrableOn (fun x => Real.sqrt (g (F a x)) ^ 2) (latticeCell 1 m) :=
    (ha m).congr_fun (fun x _ => (Real.sq_sqrt (hg0 _)).symm) (measurableSet_latticeCell 1 m)
  have hGm : Measurable fun x => Real.sqrt (g (F a x)) := (hg.comp hFa).sqrt
  rw [eLpNorm_restrict_two_eq_ofReal_sqrt hGm.aestronglyMeasurable hsq,
    setIntegral_congr_fun (measurableSet_latticeCell 1 m) fun x _ => Real.sq_sqrt (hg0 (F a x))]

end QSH
