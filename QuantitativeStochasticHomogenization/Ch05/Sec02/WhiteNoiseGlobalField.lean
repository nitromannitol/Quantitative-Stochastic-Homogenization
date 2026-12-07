import QuantitativeStochasticHomogenization.Ch05.Sec02.HaarCellTranslate

/-!
# The Haar white noise on all of `ℝ^d`

Step 1 of the proof of Proposition 5.14 defines
`W_n = ∑_{z ∈ ℤ^d} X_{0,z} χ(· - z) + ∑_{k < n} ∑_{z ∈ 2^{-k} ℤ^d} ∑_{1 ≤ i < 2^d}
X^{(i)}_{k,z} χ^{(i)}_k(· - z)`.
Step 2 treats the cell `D₀`; "when testing against functions with compact support in `D₀`" only
the Haar functions of `D₀` contribute. This file assembles the cells `z + D₀`, `z ∈ ℤ^d`.

* **The cell field.** The level-`n` field of the cell `z + D₀` is the field of `D₀` at the
  relabelled sample `ξ ∘ σ_z`, translated by `z` (`cellHaarInitial`). Almost everywhere it is the
  sum of the Haar functions of (5.31) at level `n` in `z + D₀`, with the coefficients
  `ξ (n, p + 2^n z, m)`: the cell `dyadicCell n p` translated by `z` is `dyadicCell n (p + 2^n z)`.
* **The cell limit.** Almost surely, for every test `f` (of any support), the cell pairings
  converge, by the bound of the translated cell (`abs_integral_unitCubeHaarInitial_comp_sub_mul_le`
  with radius `R`) and (5.34) at `ξ ∘ σ_z`.
* **The global field.** `W(f) = ∑ᶠ_z W_z(f)`, a finite sum since `W_z(f) = 0` when `f` vanishes on
  `z + D₀`. On one null set (a countable intersection over `z ∈ ℤ^d`) the pairings `W_N(f)`
  converge to `W(f)` for every test, `W` is linear, and
  `|W(f)| ≤ C (∑_{z ∈ [-⌈R⌉, ⌈R⌉]^d} M(ξ ∘ σ_z)) ‖f‖_{W^{α,1}}` for tests supported in `{‖x‖ ≤ R}`.
  For `α = d` the norm is finite for every test, and this is the bound of order `d`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

noncomputable section

namespace QSH.WhiteNoise

variable {d : ℕ}

/-! ## Translating dyadic cells and Haar functions -/

/-- The integer point `z ∈ ℤ^d` as a point of `ℝ^d`. -/
def intVec (z : Fin d → ℤ) : Vec d := fun i => (z i : ℝ)

/-- Translating a dyadic cell of scale `2^{-k}` by `z ∈ ℤ^d` shifts its index by `2^k z`. -/
theorem sub_intVec_mem_dyadicCell_iff {k s : ℤ} (hs : (s : ℝ) = (2 : ℝ) ^ k)
    (q z : Fin d → ℤ) (x : Vec d) :
    x - intVec z ∈ dyadicCell k q ↔ x ∈ dyadicCell k (q + s • z) := by
  have h : (2 : ℝ) ^ (-k) * (2 : ℝ) ^ k = 1 := by
    rw [← zpow_add₀ two_ne_zero, neg_add_cancel, zpow_zero]
  simp only [mem_dyadicCell_iff, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Int.cast_add, Int.cast_mul, hs, intVec]
  refine forall_congr' fun i => ?_
  have hz : (2 : ℝ) ^ (-k) * ((2 : ℝ) ^ k * (z i : ℝ)) = z i := by
    rw [← mul_assoc, h, one_mul]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem sub_intVec_mem_dyadicCell_natCast_iff (n : ℕ) (p z : Fin d → ℤ) (x : Vec d) :
    x - intVec z ∈ dyadicCell (n : ℤ) p ↔ x ∈ dyadicCell (n : ℤ) (p + (2 ^ n : ℤ) • z) :=
  sub_intVec_mem_dyadicCell_iff (by rw [zpow_natCast]; norm_num) p z x

theorem sub_intVec_mem_childCell_iff (n : ℕ) (p z : Fin d → ℤ) (η : Fin d → Fin 2)
    (x : Vec d) :
    x - intVec z ∈ dyadicCell ((n : ℤ) + 1) (fun i => 2 * p i + ((η i : ℕ) : ℤ)) ↔
      x ∈ dyadicCell ((n : ℤ) + 1)
        (fun i => 2 * (p + (2 ^ n : ℤ) • z) i + ((η i : ℕ) : ℤ)) := by
  have hs : (((2 ^ (n + 1) : ℤ)) : ℝ) = (2 : ℝ) ^ ((n : ℤ) + 1) := by
    rw [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
    norm_num
  rw [sub_intVec_mem_dyadicCell_iff hs]
  have he : (fun i => 2 * p i + ((η i : ℕ) : ℤ)) + (2 ^ (n + 1) : ℤ) • z =
      fun i => 2 * (p + (2 ^ n : ℤ) • z) i + ((η i : ℕ) : ℤ) := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [he]

/-- The pointwise representative of a Haar function: a signed combination of the indicators of
the children of its cell. -/
def haarRep (n : ℤ) (p : Fin d → ℤ) (m : Fin d → Fin 2) (x : Vec d) : ℝ :=
  ∑ η, ((Real.sqrt (volume.real (dyadicCell n p)))⁻¹ * haarChildSign m η) *
    (dyadicCell (n + 1) (fun i => 2 * p i + ((η i : ℕ) : ℤ))).indicator (fun _ => (1 : ℝ)) x

theorem dyadicHaar_ae_eq_haarRep (n : ℤ) (p : Fin d → ℤ) (m : Fin d → Fin 2) :
    ⇑(dyadicHaar n p m) =ᵐ[volume] haarRep n p m := by
  have hfin : ∀ η : Fin d → Fin 2,
      volume (dyadicCell (n + 1) (fun i => 2 * p i + ((η i : ℕ) : ℤ))) ≠ ∞ :=
    fun η => by rw [volume_dyadicCell]; exact ENNReal.ofReal_ne_top
  let c (η : Fin d → Fin 2) := (Real.sqrt (volume.real (dyadicCell n p)))⁻¹ * haarChildSign m η
  let I (η : Fin d → Fin 2) : Lp ℝ 2 (volume : Measure (Vec d)) :=
    indicatorConstLp 2 (measurableSet_dyadicCell _ _) (hfin η) (1 : ℝ)
  have hrep : dyadicHaar n p m = ∑ η, c η • I η := dyadicHaar_eq_indicator_sum n p m
  have hi : ∀ η, ⇑(I η) =ᵐ[volume]
      (dyadicCell (n + 1) (fun i => 2 * p i + ((η i : ℕ) : ℤ))).indicator fun _ => (1 : ℝ) :=
    fun η => indicatorConstLp_coeFn
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun η => c η • I η),
    ae_all_iff.mpr (fun η => Lp.coeFn_smul (c η) (I η)), ae_all_iff.mpr hi] with x hs hc hi
  rw [hrep, hs, haarRep]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [hc η, Pi.smul_apply, smul_eq_mul, hi η]

/-- The representative of a Haar function moves with its cell. -/
theorem haarRep_sub_intVec (n : ℕ) (p z : Fin d → ℤ) (m : Fin d → Fin 2) (x : Vec d) :
    haarRep (n : ℤ) p m (x - intVec z) = haarRep (n : ℤ) (p + (2 ^ n : ℤ) • z) m x := by
  have hv : volume.real (dyadicCell (n : ℤ) p) =
      volume.real (dyadicCell (n : ℤ) (p + (2 ^ n : ℤ) • z)) := by
    simp only [measureReal_def, volume_dyadicCell]
  unfold haarRep
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [hv]
  congr 1
  by_cases h : x - intVec z ∈ dyadicCell ((n : ℤ) + 1) (fun i => 2 * p i + ((η i : ℕ) : ℤ))
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((sub_intVec_mem_childCell_iff n p z η x).1 h)]
  · rw [Set.indicator_of_notMem h,
      Set.indicator_of_notMem fun h' => h ((sub_intVec_mem_childCell_iff n p z η x).2 h')]

/-- The translate by `z ∈ ℤ^d` of a Haar function of level `n` is a.e. the Haar function of the
translated cell. -/
theorem dyadicHaar_sub_intVec_ae (n : ℕ) (p z : Fin d → ℤ) (m : Fin d → Fin 2) :
    ∀ᵐ x ∂volume, dyadicHaar (n : ℤ) p m (x - intVec z) =
      dyadicHaar (n : ℤ) (p + (2 ^ n : ℤ) • z) m x := by
  have h1 : ∀ᵐ x ∂volume, dyadicHaar (n : ℤ) p m (x - intVec z) =
      haarRep (n : ℤ) p m (x - intVec z) :=
    (measurePreserving_sub_right volume (intVec z)).quasiMeasurePreserving.ae_eq_comp
      (dyadicHaar_ae_eq_haarRep _ p m)
  filter_upwards [h1, dyadicHaar_ae_eq_haarRep (n : ℤ) (p + (2 ^ n : ℤ) • z) m] with x h1 h2
  rw [h1, h2, haarRep_sub_intVec]

/-- The level-`n` cells inside `D₀`, translated by `z`, lie in `z + D₀`. -/
theorem dyadicCell_unitCubeHaarPositions_subset (n : ℕ) {p : Fin d → ℤ}
    (hp : p ∈ unitCubeHaarPositions d n) (z : Fin d → ℤ) :
    dyadicCell (n : ℤ) (p + (2 ^ n : ℤ) • z) ⊆ dyadicCell 0 z := by
  obtain ⟨q, -, rfl⟩ := Finset.mem_map.mp hp
  intro x hx
  rw [← sub_intVec_mem_dyadicCell_natCast_iff] at hx
  have h0 : x - intVec z ∈ dyadicCell 0 (0 : Fin d → ℤ) := by
    rw [mem_dyadicCell_iff]
    intro i
    have hi := (mem_dyadicCell_iff.mp hx) i
    have hp : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hz : ((q i : ℕ) : ℝ) + 1 ≤ (2 : ℝ) ^ n := by
      have h : (q i : ℕ) + 1 ≤ 2 ^ n := (q i).isLt
      exact_mod_cast h
    change (2 : ℝ) ^ (-(n : ℤ)) * ((q i : ℕ) : ℝ) ≤ (x - intVec z) i ∧
      (x - intVec z) i < (2 : ℝ) ^ (-(n : ℤ)) * (((q i : ℕ) : ℝ) + 1) at hi
    simp only [zpow_neg, zpow_natCast] at hi
    have h0 : 0 ≤ ((2 : ℝ) ^ n)⁻¹ * ((q i : ℕ) : ℝ) := by positivity
    have h1 : ((2 : ℝ) ^ n)⁻¹ * (((q i : ℕ) : ℝ) + 1) ≤ 1 := by
      rw [← div_eq_inv_mul, div_le_one hp]
      exact hz
    simp only [neg_zero, zpow_zero, one_mul, Pi.zero_apply, Int.cast_zero, zero_add]
    exact ⟨h0.trans hi.1, hi.2.trans_le h1⟩
  have h := (sub_intVec_mem_dyadicCell_iff (k := 0) (s := 1) (by simp) 0 z x).1 h0
  simpa using h

/-! ## The field of the cell `z + D₀` -/

/-- The level-`n` Haar field of the cell `z + D₀`: the field of `D₀` at the relabelled sample
`ξ ∘ σ_z`, translated by `z`. -/
def cellHaarInitial (d n : ℕ) (z : Fin d → ℤ) (ξ : DyadicHaarGlobalIndex d → ℝ) (x : Vec d) :
    ℝ :=
  unitCubeHaarInitial d n (ξ ∘ dyadicHaarShift d z) (x - intVec z)

/-- **The cell field is a translate of the cube field**: almost everywhere it is the sum of the
level-`n` Haar functions of (5.31) in `z + D₀`, with their own Gaussian coefficients. -/
theorem cellHaarInitial_ae_eq (n : ℕ) (z : Fin d → ℤ) (ξ : DyadicHaarGlobalIndex d → ℝ) :
    cellHaarInitial d n z ξ =ᵐ[volume] fun x =>
      ∑ p ∈ unitCubeHaarPositions d n, ∑ m : {m : Fin d → Fin 2 // m ≠ 0},
        ξ (Sum.inr (n, p + (2 ^ n : ℤ) • z, m)) *
          dyadicHaar (n : ℤ) (p + (2 ^ n : ℤ) • z) m.1 x := by
  filter_upwards [ae_all_iff.2 fun p : Fin d → ℤ => ae_all_iff.2 fun m : Fin d → Fin 2 =>
    dyadicHaar_sub_intVec_ae n p z m] with x hx
  simp only [cellHaarInitial, unitCubeHaarInitial]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun m _ => ?_
  rw [hx p m.1]
  rfl

/-- The cell field is integrable. -/
theorem integrable_cellHaarInitial (n : ℕ) (z : Fin d → ℤ) (ξ : DyadicHaarGlobalIndex d → ℝ) :
    Integrable (cellHaarInitial d n z ξ) :=
  (integrable_unitCubeHaarInitial d n _).comp_sub_right (intVec z)

theorem integrable_cellHaarInitial_mul (n : ℕ) (z : Fin d → ℤ) (ξ : DyadicHaarGlobalIndex d → ℝ)
    (f : NoiseTest d) : Integrable fun x => cellHaarInitial d n z ξ x * f x :=
  (integrable_cellHaarInitial n z ξ).mul_bdd f.continuous.aestronglyMeasurable
    (Eventually.of_forall
      (f.continuous.bounded_above_of_compact_support f.hasCompactSupport).choose_spec)

/-- The cell pairing expanded in the Gaussian coordinates and the Haar functions of (5.31). -/
theorem integral_cellHaarInitial_mul (n : ℕ) (z : Fin d → ℤ) (ξ : DyadicHaarGlobalIndex d → ℝ)
    (f : NoiseTest d) :
    ∫ x, cellHaarInitial d n z ξ x * f x =
      ∑ p ∈ unitCubeHaarPositions d n, ∑ m : {m : Fin d → Fin 2 // m ≠ 0},
        ξ (Sum.inr (n, p + (2 ^ n : ℤ) • z, m)) *
          ∫ x, dyadicHaar (n : ℤ) (p + (2 ^ n : ℤ) • z) m.1 x * f x := by
  obtain ⟨B, hB⟩ := f.continuous.bounded_above_of_compact_support f.hasCompactSupport
  have hi : ∀ (q : Fin d → ℤ) (m : Fin d → Fin 2),
      Integrable fun x => dyadicHaar (n : ℤ) q m x * f x := fun q m => by
    have h := integrable_dyadicHaar_mul_lipschitz (n : ℤ) q m 0 (fun _ => 1)
      (LipschitzWith.const (1 : ℝ) : LipschitzWith 0 (fun _ : Vec d => (1 : ℝ)))
    simp only [mul_one] at h
    exact h.mul_bdd f.continuous.aestronglyMeasurable (Eventually.of_forall hB)
  have hae : (fun x => cellHaarInitial d n z ξ x * f x) =ᵐ[volume] fun x =>
      ∑ p ∈ unitCubeHaarPositions d n, ∑ m : {m : Fin d → Fin 2 // m ≠ 0},
        ξ (Sum.inr (n, p + (2 ^ n : ℤ) • z, m)) *
          (dyadicHaar (n : ℤ) (p + (2 ^ n : ℤ) • z) m.1 x * f x) := by
    filter_upwards [cellHaarInitial_ae_eq n z ξ] with x hx
    simp only [hx, Finset.sum_mul, mul_assoc]
  rw [integral_congr_ae hae, integral_finsetSum _ fun p _ => integrable_finsetSum _ fun m _ =>
    (hi _ m.1).const_mul _]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_finsetSum _ fun m _ => (hi _ m.1).const_mul _]
  exact Finset.sum_congr rfl fun m _ => integral_const_mul _ _

/-- The cell field does not see a test vanishing on `z + D₀`. -/
theorem integral_cellHaarInitial_mul_eq_zero (n : ℕ) (z : Fin d → ℤ)
    (ξ : DyadicHaarGlobalIndex d → ℝ) {f : NoiseTest d} (hf : ∀ x ∈ dyadicCell 0 z, f x = 0) :
    ∫ x, cellHaarInitial d n z ξ x * f x = 0 := by
  have hoff : ∀ᵐ x ∂volume, x ∉ dyadicCell 0 z → cellHaarInitial d n z ξ x = 0 := by
    filter_upwards [cellHaarInitial_ae_eq n z ξ, ae_all_iff.2 fun p : Fin d → ℤ =>
      ae_all_iff.2 fun m : Fin d → Fin 2 =>
        dyadicHaar_ae_eq_zero_off_cell (n : ℤ) (p + (2 ^ n : ℤ) • z) m] with x h1 h2 hx
    rw [h1]
    refine Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun m _ => ?_
    rw [h2 p m.1 fun h => hx (dyadicCell_unitCubeHaarPositions_subset n hp z h), mul_zero]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hoff] with x hx
  by_cases h : x ∈ dyadicCell 0 z
  · simp [hf x h]
  · simp [hx h]

/-! ## The limit on one cell -/

/-- The Haar pairing `W_N(f)` on the cell `z + D₀`. -/
def cellHaarPairing (d N : ℕ) (z : Fin d → ℤ) (ξ : DyadicHaarGlobalIndex d → ℝ)
    (f : NoiseTest d) : ℝ :=
  (ξ ∘ dyadicHaarShift d z) (unitCubeHaarBaseIndex d) * (∫ x in dyadicCell 0 z, f x) +
    ∑ n ∈ Finset.range N, ∫ x, cellHaarInitial d n z ξ x * f x

/-- The limit `W_z(f) = lim_N W_N(f)` on the cell `z + D₀`. -/
def cellWhiteNoise (d : ℕ) (z : Fin d → ℤ) (ξ : DyadicHaarGlobalIndex d → ℝ)
    (f : NoiseTest d) : ℝ :=
  limUnder atTop fun N => cellHaarPairing d N z ξ f

theorem cellHaarPairing_add (N : ℕ) (z : Fin d → ℤ) (ξ : DyadicHaarGlobalIndex d → ℝ)
    (f g : NoiseTest d) :
    cellHaarPairing d N z ξ (f + g) = cellHaarPairing d N z ξ f + cellHaarPairing d N z ξ g := by
  have hf := f.continuous.integrable_of_hasCompactSupport (μ := volume) f.hasCompactSupport
  have hg := g.continuous.integrable_of_hasCompactSupport (μ := volume) g.hasCompactSupport
  simp only [cellHaarPairing, FunLike.coe_add, Pi.add_apply, mul_add]
  rw [integral_add hf.integrableOn hg.integrableOn, Finset.sum_congr rfl fun n _ =>
    integral_add (integrable_cellHaarInitial_mul n z ξ f) (integrable_cellHaarInitial_mul n z ξ g),
    Finset.sum_add_distrib]
  ring

theorem cellHaarPairing_smul (N : ℕ) (z : Fin d → ℤ) (ξ : DyadicHaarGlobalIndex d → ℝ) (a : ℝ)
    (f : NoiseTest d) : cellHaarPairing d N z ξ (a • f) = a * cellHaarPairing d N z ξ f := by
  simp only [cellHaarPairing, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    mul_left_comm _ a, integral_const_mul, Finset.mul_sum, mul_add]

theorem cellHaarPairing_eq_zero (N : ℕ) (z : Fin d → ℤ) (ξ : DyadicHaarGlobalIndex d → ℝ)
    {f : NoiseTest d} (hf : ∀ x ∈ dyadicCell 0 z, f x = 0) : cellHaarPairing d N z ξ f = 0 := by
  have h0 : ∫ x in dyadicCell 0 z, f x = 0 := setIntegral_eq_zero_of_forall_eq_zero hf
  rw [cellHaarPairing, h0, mul_zero, zero_add]
  exact Finset.sum_eq_zero fun n _ => integral_cellHaarInitial_mul_eq_zero n z ξ hf

theorem cellWhiteNoise_eq_zero (z : Fin d → ℤ) (ξ : DyadicHaarGlobalIndex d → ℝ)
    {f : NoiseTest d} (hf : ∀ x ∈ dyadicCell 0 z, f x = 0) : cellWhiteNoise d z ξ f = 0 := by
  have h : (fun N => cellHaarPairing d N z ξ f) = fun _ => 0 :=
    funext fun N => cellHaarPairing_eq_zero N z ξ hf
  rw [cellWhiteNoise, h]
  exact tendsto_const_nhds.limUnder_eq

theorem cellWhiteNoise_add_smul {z : Fin d → ℤ} {ξ : DyadicHaarGlobalIndex d → ℝ}
    {f g : NoiseTest d}
    (hf : Tendsto (fun N => cellHaarPairing d N z ξ f) atTop (𝓝 (cellWhiteNoise d z ξ f)))
    (hg : Tendsto (fun N => cellHaarPairing d N z ξ g) atTop (𝓝 (cellWhiteNoise d z ξ g)))
    (a : ℝ) :
    cellWhiteNoise d z ξ (f + g) = cellWhiteNoise d z ξ f + cellWhiteNoise d z ξ g ∧
      cellWhiteNoise d z ξ (a • f) = a * cellWhiteNoise d z ξ f := by
  constructor
  · unfold cellWhiteNoise
    simp only [cellHaarPairing_add]
    exact (hf.add hg).limUnder_eq
  · unfold cellWhiteNoise
    simp only [cellHaarPairing_smul]
    exact (hf.const_mul a).limUnder_eq

/-- A test function is supported in some ball `{‖y‖ ≤ R}`. -/
theorem exists_norm_le_of_mem_tsupport (f : NoiseTest d) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ y ∈ tsupport (f : Vec d → ℝ), ‖y‖ ≤ R := by
  obtain ⟨R₀, hR₀⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Vec d)).1
    f.hasCompactSupport.isCompact.isBounded
  refine ⟨max R₀ 0, le_max_right _ _, fun y hy => ?_⟩
  have h := hR₀ hy
  rw [Metric.mem_closedBall, dist_zero_right] at h
  exact h.trans (le_max_left _ _)

/-- `|∫_s f| ≤ ‖f‖_{W^{α,1}}`. -/
theorem ofReal_abs_setIntegral_le_smoothSobolevOneNorm (α : ℝ≥0) (f : NoiseTest d)
    (s : Set (Vec d)) : ENNReal.ofReal |∫ x in s, f x| ≤ smoothSobolevOneNorm α f := by
  rw [← Real.enorm_eq_ofReal_abs]
  refine (enorm_integral_le_lintegral_enorm _).trans ((setLIntegral_le_lintegral _ _).trans ?_)
  rw [← eLpNorm_one_eq_lintegral_enorm]
  · exact eLpNorm_one_le_smoothSobolevOneNorm α f
  · exact f.continuous.aestronglyMeasurable

/-- An extended-real bound with a majorant, as a real inequality. -/
theorem abs_le_of_ofReal_abs_le {I C M : ℝ} {T F : ℝ≥0∞} (hC : 0 ≤ C) (hM : 0 ≤ M)
    (h : ENNReal.ofReal |I| ≤ ENNReal.ofReal C * T * F) (hT : T ≤ ENNReal.ofReal M)
    (hF : F ≠ ⊤) : |I| ≤ C * M * F.toReal := by
  have h' := h.trans (mul_le_mul' (mul_le_mul' le_rfl hT) le_rfl)
  rw [← ENNReal.ofReal_toReal hF, ← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h'
  exact h'

/-- **The limit on the cell `z + D₀`** (Proposition 5.14, Step 2, translated). Let `α > d/2`.
There is `C = C(d, α)` such that, for each `z ∈ ℤ^d`, almost surely, for every test `f`, the
pairings converge to `W_z(f)` and `|W_z(f)| ≤ C M(ξ ∘ σ_z) ‖f‖_{W^{α,1}}` when the norm is
finite. The convergence uses the bound at the integer order `d`. -/
theorem tendsto_cellHaarPairing_and_abs_le_ae (hd : 0 < d) {α : ℝ≥0} (hα : (d : ℝ) / 2 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : Fin d → ℤ, ∀ᵐ ξ ∂gaussSeq (DyadicHaarGlobalIndex d),
      ∀ f : NoiseTest d,
        Tendsto (fun N => cellHaarPairing d N z ξ f) atTop (𝓝 (cellWhiteNoise d z ξ f)) ∧
        (smoothSobolevOneNorm α f ≠ ⊤ → |cellWhiteNoise d z ξ f| ≤
          C * unitCubeWhiteNoiseMajorant d α (ξ ∘ dyadicHaarShift d z) *
            (smoothSobolevOneNorm α f).toReal) := by
  have hα0 : 0 < (α : ℝ) := lt_of_le_of_lt (by positivity) hα
  have hdd : (d : ℝ) / 2 < ((d : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_natCast]
    exact half_lt_self (Nat.cast_pos.mpr hd)
  have hd0 : 0 < ((d : ℝ≥0) : ℝ) := lt_of_le_of_lt (by positivity) hdd
  obtain ⟨Cα, hCα, hbα⟩ := abs_integral_unitCubeHaarInitial_comp_sub_mul_le (d := d) hα0
  obtain ⟨Cd, hCd, hbd⟩ := abs_integral_unitCubeHaarInitial_comp_sub_mul_le (d := d) hd0
  refine ⟨max Cα 1, by positivity, fun z => ?_⟩
  obtain ⟨hsα, -⟩ := summable_and_osBound_tsum_majorant_comp_shift hd hα z
  obtain ⟨hsd, -⟩ := summable_and_osBound_tsum_majorant_comp_shift hd hdd z
  have hTα := unitCubeHeatHaarTimeIntegral_comp_shift_le_majorant_ae hd hα0 z
  have hTd := unitCubeHeatHaarTimeIntegral_comp_shift_le_majorant_ae hd hd0 z
  filter_upwards [hsα, hsd, hTα, hTd] with ξ h1 h2 h3 h4 f
  obtain ⟨R, hR0, hf⟩ := exists_norm_le_of_mem_tsupport f
  set ω := ξ ∘ dyadicHaarShift d z with hω
  set a : ℝ := ω (unitCubeHaarBaseIndex d) * (∫ x in dyadicCell 0 z, f x)
  set b : ℕ → ℝ := fun n => ∫ x, cellHaarInitial d n z ξ x * f x with hbdef
  set Mα : ℕ → ℝ := fun n => unitCubeHeatHaarTimeIntegralMajorant d n α ω
  have hfd := smoothSobolevOneNorm_natCast_ne_top d f
  have hb : Summable b := Summable.of_norm_bounded ((h2.mul_left Cd).mul_right
    (smoothSobolevOneNorm (d : ℝ≥0) f).toReal) fun n => by
      rw [Real.norm_eq_abs]
      exact abs_le_of_ofReal_abs_le hCd (unitCubeHeatHaarTimeIntegralMajorant_nonneg d n hd0 ω)
        (hbd hR0 n (intVec z) ω f hf) (h4 n) hfd
  have htend : Tendsto (fun N => cellHaarPairing d N z ξ f) atTop (𝓝 (a + ∑' n, b n)) :=
    hb.hasSum.tendsto_sum_nat.const_add a
  have hW : cellWhiteNoise d z ξ f = a + ∑' n, b n := htend.limUnder_eq
  refine ⟨hW ▸ htend, fun hfα => ?_⟩
  set F : ℝ := (smoothSobolevOneNorm α f).toReal
  have hF : 0 ≤ F := ENNReal.toReal_nonneg
  have hMα : ∀ n, 0 ≤ Mα n := fun n => unitCubeHeatHaarTimeIntegralMajorant_nonneg d n hα0 ω
  have hbn : ∀ n, |b n| ≤ Cα * Mα n * F := fun n =>
    abs_le_of_ofReal_abs_le hCα (hMα n) (hbα hR0 n (intVec z) ω f hf) (h3 n) hfα
  have hsb : Summable fun n => Cα * Mα n * F := (h1.mul_left Cα).mul_right F
  have hsum : |∑' n, b n| ≤ Cα * (∑' n, Mα n) * F := by
    have habs : Summable fun n => ‖b n‖ := hb.norm
    calc |∑' n, b n| = ‖∑' n, b n‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' n, ‖b n‖ := norm_tsum_le_tsum_norm habs
      _ ≤ ∑' n, Cα * Mα n * F := habs.tsum_le_tsum (fun n => (Real.norm_eq_abs _).trans_le
          (hbn n)) hsb
      _ = Cα * (∑' n, Mα n) * F := by rw [tsum_mul_right, tsum_mul_left]
  have ha : |a| ≤ |ω (unitCubeHaarBaseIndex d)| * F := by
    have h0 := ofReal_abs_setIntegral_le_smoothSobolevOneNorm α f (dyadicCell 0 z)
    rw [← ENNReal.ofReal_toReal hfα, ENNReal.ofReal_le_ofReal_iff hF] at h0
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h0 (abs_nonneg _)
  have hS : 0 ≤ ∑' n, Mα n := tsum_nonneg hMα
  have hx : 0 ≤ |ω (unitCubeHaarBaseIndex d)| * F := by positivity
  have e1 : |ω (unitCubeHaarBaseIndex d)| * F ≤ max Cα 1 * (|ω (unitCubeHaarBaseIndex d)| * F) :=
    le_mul_of_one_le_left hx (le_max_right _ _)
  have e2 : Cα * ((∑' n, Mα n) * F) ≤ max Cα 1 * ((∑' n, Mα n) * F) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg hS hF)
  rw [hW]
  calc |a + ∑' n, b n| ≤ |a| + |∑' n, b n| := abs_add_le _ _
    _ ≤ |ω (unitCubeHaarBaseIndex d)| * F + Cα * (∑' n, Mα n) * F := add_le_add ha hsum
    _ ≤ max Cα 1 * (|ω (unitCubeHaarBaseIndex d)| * F) + max Cα 1 * ((∑' n, Mα n) * F) := by
        rw [mul_assoc Cα]
        exact add_le_add e1 e2
    _ = max Cα 1 * unitCubeWhiteNoiseMajorant d α ω * F := by
        simp only [unitCubeWhiteNoiseMajorant, Mα]
        ring

/-! ## The global field -/

/-- The cells `z + D₀` with `z ∈ [-⌈R⌉, ⌈R⌉]^d`; they cover `{‖x‖ ≤ R}`. -/
def cellBox (R : ℝ) : Finset (Fin d → ℤ) := Finset.Icc (fun _ => -⌈R⌉) (fun _ => ⌈R⌉)

theorem mem_cellBox_of_mem {R : ℝ} {z : Fin d → ℤ} {x : Vec d} (hx : x ∈ dyadicCell 0 z)
    (hR : ‖x‖ ≤ R) : z ∈ cellBox R := by
  have h : ∀ i, (z i : ℝ) ≤ x i ∧ x i < z i + 1 := fun i => by
    simpa using (mem_dyadicCell_iff.mp hx) i
  have hxi : ∀ i, |x i| ≤ R := fun i => (norm_le_pi_norm x i).trans hR
  rw [cellBox, Finset.mem_Icc]
  refine ⟨fun i => ?_, fun i => ?_⟩
  · have h1 : ((-⌈R⌉ : ℤ) : ℝ) < z i + 1 := by
      push_cast
      linarith [(h i).2, (abs_le.mp (hxi i)).1, Int.le_ceil R]
    have h2 : (-⌈R⌉ : ℤ) < z i + 1 := by exact_mod_cast h1
    show -⌈R⌉ ≤ z i
    omega
  · have h1 : (z i : ℝ) ≤ ((⌈R⌉ : ℤ) : ℝ) := by
      linarith [(h i).1, (abs_le.mp (hxi i)).2, Int.le_ceil R]
    exact Int.cast_le.mp h1

theorem eq_zero_on_cell_of_notMem_cellBox {f : NoiseTest d} {R : ℝ}
    (hR : ∀ x, f x ≠ 0 → ‖x‖ ≤ R) {z : Fin d → ℤ} (hz : z ∉ cellBox R) :
    ∀ x ∈ dyadicCell 0 z, f x = 0 :=
  fun x hx => by_contra fun h => hz (mem_cellBox_of_mem hx (hR x h))

/-- The Haar pairing `W_N(f)` of Step 1, a finite sum over the cells meeting the support. -/
def globalHaarPairing (d N : ℕ) (ξ : DyadicHaarGlobalIndex d → ℝ) (f : NoiseTest d) : ℝ :=
  ∑ᶠ z, cellHaarPairing d N z ξ f

/-- The white noise `W(f) = ∑_z W_z(f)`. -/
def globalWhiteNoise (d : ℕ) (ξ : DyadicHaarGlobalIndex d → ℝ) (f : NoiseTest d) : ℝ :=
  ∑ᶠ z, cellWhiteNoise d z ξ f

theorem globalHaarPairing_eq_sum {N : ℕ} {ξ : DyadicHaarGlobalIndex d → ℝ} {f : NoiseTest d}
    {R : ℝ} (hR : ∀ x, f x ≠ 0 → ‖x‖ ≤ R) :
    globalHaarPairing d N ξ f = ∑ z ∈ cellBox R, cellHaarPairing d N z ξ f :=
  finsum_eq_sum_of_support_subset _ fun z hz => by
    by_contra h
    exact hz (cellHaarPairing_eq_zero N z ξ (eq_zero_on_cell_of_notMem_cellBox hR h))

theorem globalWhiteNoise_eq_sum {ξ : DyadicHaarGlobalIndex d → ℝ} {f : NoiseTest d}
    {R : ℝ} (hR : ∀ x, f x ≠ 0 → ‖x‖ ≤ R) :
    globalWhiteNoise d ξ f = ∑ z ∈ cellBox R, cellWhiteNoise d z ξ f :=
  finsum_eq_sum_of_support_subset _ fun z hz => by
    by_contra h
    exact hz (cellWhiteNoise_eq_zero z ξ (eq_zero_on_cell_of_notMem_cellBox hR h))

/-- **The white noise on `ℝ^d`** (Proposition 5.14, Steps 1–2). Let `α > d/2`. There is
`C = C(d, α)` such that almost surely: for every test `f`, `W_N(f) → W(f)`; `W` is linear; and
for `f` supported in `{‖x‖ ≤ R}` with finite test norm,
`|W(f)| ≤ C (∑_{z ∈ [-⌈R⌉, ⌈R⌉]^d} M(ξ ∘ σ_z)) ‖f‖_{W^{α,1}}`. -/
theorem globalWhiteNoise_ae (hd : 0 < d) {α : ℝ≥0} (hα : (d : ℝ) / 2 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ᵐ ξ ∂gaussSeq (DyadicHaarGlobalIndex d),
      (∀ f : NoiseTest d,
        Tendsto (fun N => globalHaarPairing d N ξ f) atTop (𝓝 (globalWhiteNoise d ξ f))) ∧
      (∀ (f g : NoiseTest d) (a : ℝ),
        globalWhiteNoise d ξ (f + g) = globalWhiteNoise d ξ f + globalWhiteNoise d ξ g ∧
          globalWhiteNoise d ξ (a • f) = a * globalWhiteNoise d ξ f) ∧
      ∀ (f : NoiseTest d) {R : ℝ}, (∀ y ∈ tsupport (f : Vec d → ℝ), ‖y‖ ≤ R) →
        smoothSobolevOneNorm α f ≠ ⊤ →
        |globalWhiteNoise d ξ f| ≤ C * (∑ z ∈ cellBox R,
          unitCubeWhiteNoiseMajorant d α (ξ ∘ dyadicHaarShift d z)) *
            (smoothSobolevOneNorm α f).toReal := by
  obtain ⟨C, hC, h⟩ := tendsto_cellHaarPairing_and_abs_le_ae hd hα
  refine ⟨C, hC, ?_⟩
  filter_upwards [ae_all_iff.2 h] with ξ hξ
  have hsupp : ∀ f : NoiseTest d, ∃ R : ℝ, ∀ x, f x ≠ 0 → ‖x‖ ≤ R := fun f => by
    obtain ⟨R, -, hR⟩ := exists_norm_le_of_mem_tsupport f
    exact ⟨R, fun x hx => hR x (subset_tsupport _ hx)⟩
  refine ⟨fun f => ?_, fun f g a => ?_, fun f R hR hfin => ?_⟩
  · obtain ⟨R, hR⟩ := hsupp f
    simp only [globalHaarPairing_eq_sum hR, globalWhiteNoise_eq_sum hR]
    exact tendsto_finsetSum _ fun z _ => (hξ z f).1
  · obtain ⟨R₁, hR₁⟩ := hsupp f
    obtain ⟨R₂, hR₂⟩ := hsupp g
    have hf : ∀ x, f x ≠ 0 → ‖x‖ ≤ max R₁ R₂ := fun x hx => (hR₁ x hx).trans (le_max_left _ _)
    have hg : ∀ x, g x ≠ 0 → ‖x‖ ≤ max R₁ R₂ := fun x hx => (hR₂ x hx).trans (le_max_right _ _)
    have hfg : ∀ x, (f + g) x ≠ 0 → ‖x‖ ≤ max R₁ R₂ := fun x hx => by
      rw [FunLike.coe_add, Pi.add_apply] at hx
      by_cases h0 : f x = 0
      · rw [h0, zero_add] at hx
        exact hg x hx
      · exact hf x h0
    have has : ∀ x, (a • f) x ≠ 0 → ‖x‖ ≤ max R₁ R₂ := fun x hx => by
      rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at hx
      exact hf x (right_ne_zero_of_mul hx)
    constructor
    · rw [globalWhiteNoise_eq_sum hfg, globalWhiteNoise_eq_sum hf, globalWhiteNoise_eq_sum hg,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun z _ => (cellWhiteNoise_add_smul (hξ z f).1 (hξ z g).1 a).1
    · rw [globalWhiteNoise_eq_sum has, globalWhiteNoise_eq_sum hf, Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ => (cellWhiteNoise_add_smul (hξ z f).1 (hξ z g).1 a).2
  · rw [globalWhiteNoise_eq_sum fun x hx => hR x (subset_tsupport _ hx), Finset.mul_sum,
      Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => (hξ z f).2 hfin)

end QSH.WhiteNoise
