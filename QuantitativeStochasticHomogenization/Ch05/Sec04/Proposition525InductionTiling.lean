import QuantitativeStochasticHomogenization.Ch06.Sec02.CubeLattice

/-!
# Cutting a cube into subcubes

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Proposition 5.25, the decompositions (5.111) and (5.116): the open cube `□_R(z)` is the
disjoint union of the `N^d` open cubes `□_{R/N}(c_j)`, `j ∈ {0, …, N-1}^d`, up to the null set of
the grid hyperplanes, so that `∫_{□_R(z)} g = ∑_j ∫_{□_{R/N}(c_j)} g` for `g` integrable on
`□_R(z)`.
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The center `c_j = z - R/2 + (R/N)(j + 1/2)` of the subcube of index `j ∈ {0, …, N-1}^d`. -/
def subCubeCenter (z : Vec d) (R : ℝ) (N : ℕ) (j : Fin d → Fin N) : Vec d :=
  fun i => z i - R / 2 + R / N * (((j i : ℕ) : ℝ) + 1 / 2)

private theorem subCube_subset_cube (z : Vec d) {R : ℝ} (hR : 0 < R) {N : ℕ} (hN : 0 < N)
    (j : Fin d → Fin N) : cube (subCubeCenter z R N j) (R / N) ⊆ cube z R := by
  intro x hx i
  have h := abs_lt.mp (hx i)
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hj0 : (0 : ℝ) ≤ ((j i : ℕ) : ℝ) := Nat.cast_nonneg _
  have hj1 : ((j i : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt (j i).isLt
  have hρ : R / N * N = R := div_mul_cancel₀ R hN'.ne'
  have hρ0 : 0 < R / N := div_pos hR hN'
  have e1 := mul_le_mul_of_nonneg_left hj1 hρ0.le
  have e2 := mul_nonneg hρ0.le hj0
  simp only [subCubeCenter] at h
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

private theorem pairwise_disjoint_subCube (z : Vec d) {R : ℝ} (hR : 0 < R) {N : ℕ} (hN : 0 < N) :
    Pairwise (Function.onFun Disjoint
      fun j : Fin d → Fin N => cube (subCubeCenter z R N j) (R / N)) := by
  intro j j' hjj
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hjj
  rw [Function.onFun, Set.disjoint_left]
  intro x hx hx'
  have h := abs_lt.mp (hx i)
  have h' := abs_lt.mp (hx' i)
  simp only [subCubeCenter] at h h'
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hρ0 : 0 < R / N := div_pos hR hN'
  rcases lt_or_gt_of_ne (fun h => hi (Fin.ext h)) with hlt | hlt
  · have h1 : ((j i : ℕ) : ℝ) + 1 ≤ ((j' i : ℕ) : ℝ) := by exact_mod_cast hlt
    have := mul_le_mul_of_nonneg_left h1 hρ0.le
    linarith
  · have h1 : ((j' i : ℕ) : ℝ) + 1 ≤ ((j i : ℕ) : ℝ) := by exact_mod_cast hlt
    have := mul_le_mul_of_nonneg_left h1 hρ0.le
    linarith

/-- The grid hyperplanes are null. -/
private theorem volume_hyperplane (i : Fin d) (a : ℝ) : volume {x : Vec d | x i = a} = 0 := by
  rw [volume_pi]
  exact Measure.pi_hyperplane (fun _ : Fin d => (volume : Measure ℝ)) i a

/-- The points of `□_R(z)` outside the subcubes lie on the grid hyperplanes. -/
private theorem volume_cube_diff_iUnion_subCube (z : Vec d) {R : ℝ} (hR : 0 < R) {N : ℕ} (hN : 0 < N) :
    volume (cube z R \ ⋃ j : Fin d → Fin N, cube (subCubeCenter z R N j) (R / N)) = 0 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hρ0 : 0 < R / N := div_pos hR hN'
  refine measure_mono_null (t := ⋃ i : Fin d, ⋃ m : Fin (N + 1),
    {x : Vec d | x i = z i - R / 2 + R / N * ((m : ℕ) : ℝ)}) ?_
    (measure_iUnion_null fun i => measure_iUnion_null fun m => volume_hyperplane i _)
  rintro x ⟨hx, hnx⟩
  by_contra hgrid
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists] at hgrid
  apply hnx
  set u : Fin d → ℝ := fun i => (x i - (z i - R / 2)) / (R / N) with hu
  have hxu : ∀ i, x i = z i - R / 2 + R / N * u i := fun i => by
    show x i = z i - R / 2 + R / N * ((x i - (z i - R / 2)) / (R / N))
    rw [mul_comm, div_mul_cancel₀ _ hρ0.ne']
    ring
  have hu0 : ∀ i, 0 < u i := fun i => by
    have h := abs_lt.mp (hx i)
    exact div_pos (by linarith) hρ0
  have huN : ∀ i, u i < N := fun i => by
    have h := abs_lt.mp (hx i)
    show (x i - (z i - R / 2)) / (R / N) < N
    have hNR : (N : ℝ) * (R / N) = R := by rw [mul_comm]; exact div_mul_cancel₀ R hN'.ne'
    rw [div_lt_iff₀ hρ0, hNR]
    linarith
  have hfl0 : ∀ i, 0 ≤ ⌊u i⌋ := fun i => Int.floor_nonneg.mpr (hu0 i).le
  have hflN : ∀ i, ⌊u i⌋ < (N : ℤ) := fun i => Int.floor_lt.mpr (by exact_mod_cast huN i)
  have hcast : ∀ i, (((⌊u i⌋).toNat : ℕ) : ℝ) = (⌊u i⌋ : ℝ) := fun i => by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (hfl0 i)]
  have hne : ∀ i, (⌊u i⌋ : ℝ) ≠ u i := fun i h => by
    refine hgrid i ⟨(⌊u i⌋).toNat, by have := hflN i; omega⟩ ?_
    show x i = z i - R / 2 + R / N * (((⌊u i⌋).toNat : ℕ) : ℝ)
    rw [hcast i, h]
    exact hxu i
  refine Set.mem_iUnion.mpr ⟨fun i => ⟨(⌊u i⌋).toNat, by have := hflN i; omega⟩, fun i => ?_⟩
  show |x i - (z i - R / 2 + R / N * ((((⌊u i⌋).toNat : ℕ) : ℝ) + 1 / 2))| < R / N / 2
  rw [hcast i, hxu i]
  have h1 : (⌊u i⌋ : ℝ) < u i := lt_of_le_of_ne (Int.floor_le _) (hne i)
  have h2 : u i < (⌊u i⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have e1 := mul_lt_mul_of_pos_left h1 hρ0
  have e2 := mul_lt_mul_of_pos_left h2 hρ0
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- **Tiling of a cube**: `∫_{□_R(z)} g = ∑_j ∫_{□_{R/N}(c_j)} g`. -/
theorem setIntegral_cube_eq_sum_subCube (z : Vec d) {R : ℝ} (hR : 0 < R) {N : ℕ} (hN : 0 < N)
    {g : Vec d → ℝ} (hg : IntegrableOn g (cube z R)) :
    ∫ x in cube z R, g x =
      ∑ j : Fin d → Fin N, ∫ x in cube (subCubeCenter z R N j) (R / N), g x := by
  have hsub : (⋃ j : Fin d → Fin N, cube (subCubeCenter z R N j) (R / N)) ⊆ cube z R :=
    Set.iUnion_subset fun j => subCube_subset_cube z hR hN j
  have hae : (⋃ j : Fin d → Fin N, cube (subCubeCenter z R N j) (R / N)) =ᵐ[volume]
      cube z R := by
    refine ae_eq_set.2 ⟨measure_mono_null (fun x hx => (hx.2 (hsub hx.1)).elim) measure_empty,
      volume_cube_diff_iUnion_subCube z hR hN⟩
  rw [← setIntegral_congr_set hae, integral_iUnion_fintype (fun j => measurableSet_cube_eq _ _)
    (pairwise_disjoint_subCube z hR hN) (fun j => hg.mono_set (subCube_subset_cube z hR hN j))]

end QSH
