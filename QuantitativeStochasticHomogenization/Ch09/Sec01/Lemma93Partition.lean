import QuantitativeStochasticHomogenization.Front.Notation
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Lemma 9.3, Step 3: the partition `ψ` and the cutoff `ζ`

Armstrong–Kuusi–Mourrat, proof of Lemma 9.3, Step 3 (AKM.txt 21838-21848): "We first select a
function `ψ ∈ C_c^∞(2r□₀)` such that `0 ⩽ ψ ⩽ 1`, `‖∇ψ‖_{L^∞(ℝ^d)} ⩽ Cr⁻¹` and
`∑_{z ∈ rℤ^d} ψ(x − z) = 1` for all `x ∈ ℝ^d`. We can construct `ψ` by mollifying `1_{r□₀}`, for
instance. We also select a smooth cutoff function `ζ ∈ C_c^∞(10r□₀)` such that `ζ ≡ 1` on `8r□₀`
and `‖∇ζ‖_{L^∞(ℝ^d)} ⩽ Cr⁻¹`."

The book says "for instance" for the construction; here `ψ` is a product of one-dimensional
smooth bumps `latticeBump (x_i / r)` whose integer translates sum to one (a telescoping sum of a
smooth step), and `ζ` is a product of one-dimensional smooth plateaus. Both are rescalings of
fixed functions by `r`.
-/

open Set

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## One dimension -/

/-- A smooth step: `0` on `(-∞, -1/4]`, `1` on `[1/4, ∞)`, nondecreasing. -/
def latticeStep (s : ℝ) : ℝ := Real.smoothTransition (2 * s + 1 / 2)

theorem latticeStep_of_le {s : ℝ} (hs : s ≤ -1 / 4) : latticeStep s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem latticeStep_of_ge {s : ℝ} (hs : 1 / 4 ≤ s) : latticeStep s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem latticeStep_mono : Monotone latticeStep := fun _ _ h =>
  Real.smoothTransition.monotone (by linarith)

theorem contDiff_latticeStep {n : ℕ∞} : ContDiff ℝ n latticeStep :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const)

/-- The one-dimensional bump `step(s + 1/2) - step(s - 1/2)`, supported in `[-3/4, 3/4]`. -/
def latticeBump (s : ℝ) : ℝ := latticeStep (s + 1 / 2) - latticeStep (s - 1 / 2)

theorem latticeBump_nonneg (s : ℝ) : 0 ≤ latticeBump s :=
  sub_nonneg.2 (latticeStep_mono (by linarith))

theorem latticeBump_le_one (s : ℝ) : latticeBump s ≤ 1 := by
  have h1 : latticeStep (s + 1 / 2) ≤ 1 := Real.smoothTransition.le_one _
  have h2 : 0 ≤ latticeStep (s - 1 / 2) := Real.smoothTransition.nonneg _
  unfold latticeBump; linarith

theorem latticeBump_eq_zero {s : ℝ} (hs : 3 / 4 ≤ |s|) : latticeBump s = 0 := by
  rcases le_abs'.1 hs with h | h
  · unfold latticeBump
    rw [latticeStep_of_le (by linarith), latticeStep_of_le (by linarith), sub_zero]
  · unfold latticeBump
    rw [latticeStep_of_ge (by linarith), latticeStep_of_ge (by linarith), sub_self]

theorem contDiff_latticeBump {n : ℕ∞} : ContDiff ℝ n latticeBump :=
  (contDiff_latticeStep.comp (contDiff_id.add contDiff_const)).sub
    (contDiff_latticeStep.comp (contDiff_id.sub contDiff_const))

/-- The integers `⌊s⌋ - 2, …, ⌊s⌋ + 2`, which contain every `k` with `latticeBump (s - k) ≠ 0`. -/
def latticeWindow (s : ℝ) : Finset ℤ :=
  (Finset.range 5).image fun j : ℕ => ⌊s⌋ - 2 + (j : ℤ)

theorem latticeBump_eq_zero_of_not_mem {s : ℝ} {k : ℤ} (hk : k ∉ latticeWindow s) :
    latticeBump (s - k) = 0 := by
  refine latticeBump_eq_zero ?_
  by_contra h
  push Not at h
  apply hk
  have h1 := Int.floor_le s
  have h2 := Int.lt_floor_add_one s
  have hlo : ⌊s⌋ - 2 < k := by
    have : ((⌊s⌋ - 2 : ℤ) : ℝ) < k := by push_cast; linarith [(abs_lt.1 h).2]
    exact_mod_cast this
  have hhi : k < ⌊s⌋ + 2 := by
    have : (k : ℝ) < ((⌊s⌋ + 2 : ℤ) : ℝ) := by push_cast; linarith [(abs_lt.1 h).1]
    exact_mod_cast this
  refine Finset.mem_image.2 ⟨(k - (⌊s⌋ - 2)).toNat, Finset.mem_range.2 ?_, ?_⟩
  · omega
  · omega

theorem sum_latticeWindow_latticeBump (s : ℝ) :
    ∑ k ∈ latticeWindow s, latticeBump (s - k) = 1 := by
  unfold latticeWindow
  rw [Finset.sum_image (fun i _ j _ h => by exact_mod_cast (add_left_cancel h : (i : ℤ) = j))]
  set m : ℤ := ⌊s⌋ - 2
  have hg : ∀ j : ℕ, latticeBump (s - ((m + j : ℤ) : ℝ)) =
      latticeStep (s - (m + j : ℤ) + 1 / 2) - latticeStep (s - (m + (j + 1 : ℕ) : ℤ) + 1 / 2) := by
    intro j
    unfold latticeBump
    congr 2
    push_cast; ring
  simp_rw [hg]
  rw [Finset.sum_range_sub' (fun j : ℕ => latticeStep (s - (m + j : ℤ) + 1 / 2))]
  have h1 := Int.floor_le s
  have h2 := Int.lt_floor_add_one s
  rw [latticeStep_of_ge, latticeStep_of_le, sub_zero]
  · simp only [m]; push_cast; linarith
  · simp only [m]; push_cast; linarith

theorem hasSum_latticeBump (s : ℝ) : HasSum (fun k : ℤ => latticeBump (s - k)) 1 := by
  rw [← sum_latticeWindow_latticeBump s]
  exact hasSum_sum_of_ne_finset_zero fun k hk => latticeBump_eq_zero_of_not_mem hk

/-! ## The partition `ψ` -/

/-- **The partition `ψ` at scale `r`** of Lemma 9.3, Step 3: `ψ(x) = ∏_i latticeBump (x_i / r)`. -/
def latticePartition (r : ℝ) (x : Vec d) : ℝ := ∏ i, latticeBump (x i / r)

theorem latticePartition_nonneg (r : ℝ) (x : Vec d) : 0 ≤ latticePartition r x :=
  Finset.prod_nonneg fun _ _ => latticeBump_nonneg _

theorem latticePartition_le_one (r : ℝ) (x : Vec d) : latticePartition r x ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => latticeBump_nonneg _) fun _ _ => latticeBump_le_one _

theorem contDiff_latticePartition (r : ℝ) {n : ℕ∞} : ContDiff ℝ n (latticePartition (d := d) r) :=
  contDiff_prod fun i _ => contDiff_latticeBump.comp ((contDiff_apply ℝ ℝ i).div_const r)

/-- `ψ` vanishes unless every coordinate satisfies `|x_i| < 3r/4`. -/
theorem latticePartition_eq_zero {r : ℝ} (hr : 0 < r) {x : Vec d} {i : Fin d}
    (hx : 3 * r / 4 ≤ |x i|) : latticePartition r x = 0 := by
  refine Finset.prod_eq_zero (Finset.mem_univ i) (latticeBump_eq_zero ?_)
  rw [abs_div, abs_of_pos hr, le_div_iff₀ hr]
  linarith

/-- `tsupport ψ ⊆ 2r□₀` (the open cube of side `2r`). -/
theorem tsupport_latticePartition_subset {r : ℝ} (hr : 0 < r) :
    tsupport (latticePartition (d := d) r) ⊆ cube 0 (2 * r) := by
  have hcl : IsClosed {x : Vec d | ∀ i, |x i| ≤ 3 * r / 4} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le ((continuous_apply i).abs) continuous_const
  refine (closure_minimal (fun x hx => ?_) hcl).trans fun x hx i => ?_
  · intro i
    by_contra h
    exact hx (latticePartition_eq_zero hr (le_of_lt (not_le.1 h)))
  · have := hx i
    simp only [Pi.zero_apply, sub_zero]
    linarith

/-- The lattice translates of `ψ` in coordinates: `ψ(x − rk) = ∏_i latticeBump (x_i / r − k_i)`. -/
theorem latticePartition_sub_latticeShift {r : ℝ} (hr : r ≠ 0) (x : Vec d) (k : LatticeIndex d) :
    latticePartition r (x - r • latticeShift k) = ∏ i, latticeBump (x i / r - k i) := by
  unfold latticePartition latticeShift
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 1
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp

/-- The lattice points `k` with `ψ(x − rk) ≠ 0` lie in the window of `x / r`. -/
def latticeWindowVec (r : ℝ) (x : Vec d) : Finset (LatticeIndex d) :=
  Fintype.piFinset fun i => latticeWindow (x i / r)

theorem latticePartition_sub_eq_zero {r : ℝ} (hr : r ≠ 0) {x : Vec d} {k : LatticeIndex d}
    (hk : k ∉ latticeWindowVec r x) : latticePartition r (x - r • latticeShift k) = 0 := by
  rw [latticeWindowVec, Fintype.mem_piFinset] at hk
  push Not at hk
  obtain ⟨i, hi⟩ := hk
  rw [latticePartition_sub_latticeShift hr]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (latticeBump_eq_zero_of_not_mem hi)

/-- A lattice point of the window of `x / r` is within `3r` of `x` in every coordinate. -/
theorem abs_sub_lt_of_mem_latticeWindowVec {r : ℝ} (hr : 0 < r) {x : Vec d} {k : LatticeIndex d}
    (hk : k ∈ latticeWindowVec r x) (i : Fin d) : |x i - r * k i| < 3 * r := by
  rw [latticeWindowVec, Fintype.mem_piFinset] at hk
  obtain ⟨j, hj, hjk⟩ := Finset.mem_image.1 (hk i)
  have hj5 := Finset.mem_range.1 hj
  have h1 := Int.floor_le (x i / r)
  have h2 := Int.lt_floor_add_one (x i / r)
  have hkr : (k i : ℝ) = ⌊x i / r⌋ - 2 + j := by rw [← hjk]; push_cast; ring
  have hj' : (j : ℝ) ≤ 4 := by exact_mod_cast Nat.lt_succ_iff.1 hj5
  have hx : x i = r * (x i / r) := by field_simp
  rw [abs_lt]
  constructor <;> nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]

/-- **`∑_{z ∈ rℤ^d} ψ(x − z) = 1`**, with a sum over `ℤ^d` (finitely many nonzero terms). -/
theorem hasSum_latticePartition {r : ℝ} (hr : 0 < r) (x : Vec d) :
    HasSum (fun k : LatticeIndex d => latticePartition r (x - r • latticeShift k)) 1 := by
  have hsum : ∑ k ∈ latticeWindowVec r x, latticePartition r (x - r • latticeShift k) = 1 := by
    simp_rw [latticePartition_sub_latticeShift hr.ne']
    rw [latticeWindowVec, ← Finset.prod_univ_sum (fun i => latticeWindow (x i / r))
      (fun i (k : ℤ) => latticeBump (x i / r - k))]
    exact Finset.prod_eq_one fun i _ => sum_latticeWindow_latticeBump _
  rw [← hsum]
  exact hasSum_sum_of_ne_finset_zero fun k hk => latticePartition_sub_eq_zero hr.ne' hk

/-! ## The cutoff `ζ` -/

/-- A one-dimensional smooth plateau: `1` on `[-4, 4]`, `0` outside `(-5, 5)`. -/
def latticePlateau (s : ℝ) : ℝ := Real.smoothTransition (s + 5) * Real.smoothTransition (5 - s)

theorem latticePlateau_of_abs_le {s : ℝ} (hs : |s| ≤ 4) : latticePlateau s = 1 := by
  have := abs_le.1 hs
  unfold latticePlateau
  rw [Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), one_mul]

theorem latticePlateau_eq_zero {s : ℝ} (hs : 5 ≤ |s|) : latticePlateau s = 0 := by
  rcases le_abs'.1 hs with h | h
  · unfold latticePlateau
    rw [Real.smoothTransition.zero_of_nonpos (x := s + 5) (by linarith), zero_mul]
  · unfold latticePlateau
    rw [Real.smoothTransition.zero_of_nonpos (x := 5 - s) (by linarith), mul_zero]

theorem latticePlateau_nonneg (s : ℝ) : 0 ≤ latticePlateau s :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem latticePlateau_le_one (s : ℝ) : latticePlateau s ≤ 1 := by
  have h0 := Real.smoothTransition.nonneg (s + 5)
  have h1 := Real.smoothTransition.le_one (s + 5)
  have h2 := Real.smoothTransition.nonneg (5 - s)
  have h3 := Real.smoothTransition.le_one (5 - s)
  unfold latticePlateau
  nlinarith

theorem contDiff_latticePlateau {n : ℕ∞} : ContDiff ℝ n latticePlateau :=
  (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

/-- **The cutoff `ζ` at scale `r`** of Lemma 9.3, Step 3: `ζ(y) = ∏_i latticePlateau (y_i / r)`. -/
def latticeCutoff (r : ℝ) (y : Vec d) : ℝ := ∏ i, latticePlateau (y i / r)

theorem latticeCutoff_nonneg (r : ℝ) (y : Vec d) : 0 ≤ latticeCutoff r y :=
  Finset.prod_nonneg fun _ _ => latticePlateau_nonneg _

theorem latticeCutoff_le_one (r : ℝ) (y : Vec d) : latticeCutoff r y ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => latticePlateau_nonneg _) fun _ _ => latticePlateau_le_one _

theorem contDiff_latticeCutoff (r : ℝ) {n : ℕ∞} : ContDiff ℝ n (latticeCutoff (d := d) r) :=
  contDiff_prod fun i _ => contDiff_latticePlateau.comp ((contDiff_apply ℝ ℝ i).div_const r)

/-- `ζ ≡ 1` on `8r□₀`. -/
theorem latticeCutoff_eq_one {r : ℝ} (hr : 0 < r) {y : Vec d} (hy : y ∈ cube 0 (8 * r)) :
    latticeCutoff r y = 1 := by
  refine Finset.prod_eq_one fun i _ => latticePlateau_of_abs_le ?_
  have := hy i
  simp only [Pi.zero_apply, sub_zero] at this
  rw [abs_div, abs_of_pos hr, div_le_iff₀ hr]
  linarith

/-- `ζ` vanishes unless every coordinate satisfies `|y_i| < 5r`. -/
theorem latticeCutoff_eq_zero {r : ℝ} (hr : 0 < r) {y : Vec d} {i : Fin d}
    (hy : 5 * r ≤ |y i|) : latticeCutoff r y = 0 := by
  refine Finset.prod_eq_zero (Finset.mem_univ i) (latticePlateau_eq_zero ?_)
  rw [abs_div, abs_of_pos hr, le_div_iff₀ hr]
  linarith

/-- `ζ` is supported in `10r□₀`. -/
theorem support_latticeCutoff_subset {r : ℝ} (hr : 0 < r) :
    Function.support (latticeCutoff (d := d) r) ⊆ cube 0 (10 * r) := by
  intro y hy i
  by_contra h
  simp only [Pi.zero_apply, sub_zero, not_lt] at h
  exact hy (latticeCutoff_eq_zero hr (by linarith))

end QSH
