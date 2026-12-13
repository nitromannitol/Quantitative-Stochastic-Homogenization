import QuantitativeStochasticHomogenization.Ch06.Sec02.CubeLattice
import QuantitativeStochasticHomogenization.Ch06.Sec01.LatticeCellNorms
import QuantitativeStochasticHomogenization.Ch04.Sec06.HeatScaleSummation
import QuantitativeStochasticHomogenization.Ch04.Sec06.NegativeSobolevSquareFunction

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

end QSH
