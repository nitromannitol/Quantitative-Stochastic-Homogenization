import QuantitativeStochasticHomogenization.Front.Notation
import QuantitativeStochasticHomogenization.Ch03.Sec04.MultiscaleVectorAverages
import QuantitativeStochasticHomogenization.Ch01.Sec04.Corollary114
import Homogenization.Sobolev.Fractional.PairCapture

/-!
# Vector multiscale Poincaré inequality

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 1.4, Corollary 1.14, (1.46), in the conventions of the coarse-graining library: the
oscillation of an `H¹` function on `□_n` is bounded by the `L²` norm of its gradient and the
Euclidean root mean squares of the averages of the gradient over the descendants of `□_n`.

This follows the printed proof: the book states (1.46) as an immediate corollary of
Proposition 1.12 and Lemma 1.13 (AKM.txt 2596–2597); `exists_originCube_multiscalePoincare` is
`corollary_1_14` (Lemma 1.13, (1.44), and Proposition 1.12 for each component of `∇u`) with the
conventions translated, and the same constant `C(d)`:
* the library cube `originCube d n` is `□_n` (`openCubeSet_originCube_eq`), its descendant of
  depth `j` with index `k - (3^j - 1)/2` is the subcube `partitionCube (n - j) j k`
  (`openCubeSet_partitionTriadicCube`), and these are all the descendants
  (`descendantsAtDepth_originCube_eq_image`);
* `cubeBesovOscillation` and `cubeLpNorm (‖∇u‖)` are `‖u - (u)_{□_n}‖_{L̲²(□_n)}` and
  `‖∇u‖_{L̲²(□_n)}`, and `descendantsAverage` of the squared averages is
  `3^{-dj} Σ_k |(∇u)_{z_k + □_{n-j}}|²`;
* the sum over the scales is reindexed by `j = n - m`.
-/

open scoped ENNReal

open MeasureTheory

open _root_.Homogenization

namespace QSH

variable {d : ℕ}

/-- The depth-`r` descendant `z_k + □_p` of `□_{p+r}` as a triadic cube of the coarse-graining
library. -/
def partitionTriadicCube (p r : ℕ) (k : Fin d → Fin (3 ^ r)) : TriadicCube d :=
  ⟨(p : ℤ), fun i => ((k i : ℕ) : ℤ) - Gagliardo.halfRange r⟩

theorem halfRange_eq_natCast (r : ℕ) :
    Gagliardo.halfRange r = (((3 ^ r - 1) / 2 : ℕ) : ℤ) := by
  have h := Gagliardo.two_mul_halfRange r
  have hodd : Odd (3 ^ r) := Odd.pow (by decide)
  have h1 : 1 ≤ 3 ^ r := Nat.one_le_pow _ _ (by norm_num)
  have h2 : 2 * ((3 ^ r - 1) / 2) = 3 ^ r - 1 :=
    Nat.two_mul_div_two_of_even (Nat.Odd.sub_odd hodd odd_one)
  have h3 := congrArg (Nat.cast : ℕ → ℤ) h2
  rw [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_pow] at h3
  simp only [Nat.cast_ofNat, Nat.cast_one] at h3
  linarith

theorem openCubeSet_partitionTriadicCube (p r : ℕ) (k : Fin d → Fin (3 ^ r)) :
    openCubeSet (partitionTriadicCube p r k) = partitionCube p r k := by
  ext x
  rw [mem_partitionCube_iff]
  have hs : cubeScaleFactor (partitionTriadicCube (d := d) p r k) = (3 : ℝ) ^ p := by
    simp [cubeScaleFactor, partitionTriadicCube, zpow_natCast]
  have hidx (i : Fin d) : ((partitionTriadicCube (d := d) p r k).index i : ℝ) =
      ((k i : ℕ) : ℝ) - ((3 : ℝ) ^ r - 1) / 2 := by
    simp only [partitionTriadicCube, halfRange_eq_natCast, Int.cast_sub, Int.cast_natCast,
      cast_half_three_pow_sub_one]
  have hdef : x ∈ openCubeSet (partitionTriadicCube (d := d) p r k) ↔ ∀ i,
      (((partitionTriadicCube (d := d) p r k).index i : ℝ) - 1 / 2) *
          cubeScaleFactor (partitionTriadicCube (d := d) p r k) < x i ∧
        x i < (((partitionTriadicCube (d := d) p r k).index i : ℝ) + 1 / 2) *
          cubeScaleFactor (partitionTriadicCube (d := d) p r k) := Iff.rfl
  rw [hdef, hs]
  simp only [hidx, abs_lt]
  constructor
  · intro h i
    have := h i
    constructor <;> linarith [this.1, this.2]
  · intro h i
    have := h i
    constructor <;> linarith [this.1, this.2]

theorem partitionTriadicCube_injective (p r : ℕ) :
    Function.Injective (partitionTriadicCube (d := d) p r) := by
  intro k k' h
  funext i
  have hi := congrFun (congrArg TriadicCube.index h) i
  simp only [partitionTriadicCube, sub_left_inj, Nat.cast_inj] at hi
  exact Fin.ext hi

/-- The descendants of depth `j` of `□_n` are the subcubes `z_k + □_{n-j}`. -/
theorem descendantsAtDepth_originCube_eq_image {n j : ℕ} (hj : j ≤ n) :
    descendantsAtDepth (originCube d (n : ℤ)) j =
      Finset.univ.image (partitionTriadicCube (d := d) (n - j) j) := by
  have h2 := Gagliardo.two_mul_halfRange j
  ext R
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro hR
    have hsc := scale_eq_sub_of_mem_descendantsAtDepth hR
    have hb := Gagliardo.index_range_of_mem_descendantsAtDepth hR
    simp only [originCube, Pi.zero_apply, mul_zero, zero_sub, zero_add] at hb hsc
    have hlt (i : Fin d) : (R.index i + Gagliardo.halfRange j).toNat < 3 ^ j := by
      have h0 : 0 ≤ R.index i + Gagliardo.halfRange j := by linarith [(hb i).1]
      have : ((R.index i + Gagliardo.halfRange j).toNat : ℤ) < (3 : ℤ) ^ j := by
        rw [Int.toNat_of_nonneg h0]
        linarith [(hb i).2]
      exact_mod_cast this
    refine ⟨fun i => ⟨_, hlt i⟩, ?_⟩
    cases R with
    | mk sc idx =>
      simp only [partitionTriadicCube, TriadicCube.mk.injEq]
      refine ⟨by simp only at hsc; omega, funext fun i => ?_⟩
      have h0 : 0 ≤ idx i + Gagliardo.halfRange j := by linarith [(hb i).1]
      simp only [Int.toNat_of_nonneg h0]
      ring
  · rintro ⟨k, rfl⟩
    refine Gagliardo.mem_descendantsAtDepth_of_index_range ?_ fun i => ?_
    · simp only [partitionTriadicCube, originCube]
      omega
    · have hk : ((k i : ℕ) : ℤ) < (3 : ℤ) ^ j := by exact_mod_cast (k i).isLt
      simp only [partitionTriadicCube, originCube, Pi.zero_apply, mul_zero, zero_sub,
        zero_add]
      constructor <;> linarith [Int.natCast_nonneg (k i : ℕ)]

theorem descendantsAverage_originCube_eq {n j : ℕ} (hj : j ≤ n) (F : TriadicCube d → ℝ) :
    descendantsAverage (originCube d (n : ℤ)) j F =
      1 / ((3 : ℝ) ^ j) ^ d * ∑ k : Fin d → Fin (3 ^ j), F (partitionTriadicCube (n - j) j k) := by
  simp only [descendantsAverage]
  rw [descendantsAtDepth_originCube_eq_image hj,
    Finset.card_image_of_injective _ (partitionTriadicCube_injective _ _),
    Finset.sum_image fun k _ k' _ h => partitionTriadicCube_injective _ _ h]
  simp [Finset.card_univ, Fintype.card_fin, one_div]

theorem cubeAverage_eq_setAverage_openCubeSet (R : TriadicCube d) (f : Vec d → ℝ) :
    cubeAverage R f = ⨍ x in openCubeSet R, f x := by
  rw [cubeAverage, setAverage_eq, smul_eq_mul, measureReal_def, volume_openCubeSet_toReal,
    setIntegral_congr_set (cubeSet_ae_eq_openCubeSet _)]

/-- The squared average of the gradient on the descendant `z_k + □_p` is
`|(∇u)_{z_k + □_p}|²`. -/
theorem vecNormSq_cubeAverage_partitionTriadicCube (p r : ℕ) (k : Fin d → Fin (3 ^ r))
    (g : Vec d → Vec d) :
    vecNormSq (fun i => cubeAverage (partitionTriadicCube p r k) (fun x => g x i)) =
      euclideanSq (vectorAverage (partitionCube p r k) g) := by
  simp only [cubeAverage_eq_setAverage_openCubeSet, openCubeSet_partitionTriadicCube]
  rfl

/-- **Corollary 1.14**, (1.46), in the conventions of the coarse-graining library, with the
block-average integrability and the `L²` bound of `|∇u|` included; it is `corollary_1_14`. -/
theorem exists_originCube_multiscalePoincare (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (u : H1Function (openCubeSet (originCube d (n : ℤ)))),
      (∀ j, ∀ R ∈ descendantsAtDepth (originCube d (n : ℤ)) j, ∀ i,
        Integrable (fun x => u.grad x i) (normalizedCubeMeasure R)) ∧
      MemLp (fun x => _root_.Homogenization.euclideanNorm (u.grad x)) (2 : ℝ≥0∞)
        (normalizedCubeMeasure (originCube d (n : ℤ))) ∧
      cubeBesovOscillation (originCube d (n : ℤ)) (2 : ℝ≥0∞) (fun x => u x) ≤
        C * (cubeLpNorm (originCube d (n : ℤ)) (2 : ℝ≥0∞)
          (fun x => _root_.Homogenization.euclideanNorm (u.grad x)) +
          ∑ j ∈ Finset.range (n + 1), (3 : ℝ) ^ (n - j) *
            Real.sqrt (descendantsAverage (originCube d (n : ℤ)) j
              (fun R => vecNormSq (fun i => cubeAverage R (fun x => u.grad x i))))) := by
  obtain ⟨C, hC, h114⟩ := corollary_1_14 (d := d)
  refine ⟨C, hC, fun n u => ?_⟩
  have hG (i : Fin d) : MemLp (fun x => u.grad x i) (2 : ℝ≥0∞)
      (normalizedCubeMeasure (originCube d (n : ℤ))) := u.grad_coord_memL2_normalizedCubeMeasure i
  have hI : ∀ j, ∀ R ∈ descendantsAtDepth (originCube d (n : ℤ)) j, ∀ i,
      Integrable (fun x => u.grad x i) (normalizedCubeMeasure R) := by
    intro j R hR i
    exact (memLp_on_descendant_of_memLp hR (hG i)).integrable (by norm_num)
  obtain ⟨hmem, -⟩ := memLp_and_cubeLpNorm_grad_coord_le_euclidean (originCube d (n : ℤ)) u
  refine ⟨hI, hmem, ?_⟩
  -- `u ∈ H¹(□_n)` with gradient `u.grad`, and (1.46) for it
  have hU : H1 (openCubeSet (originCube d (n : ℤ))) (fun x => u x) u.grad := by
    have := isFiniteMeasure_restrict.mpr (volume_openCubeSet_lt_top (originCube d (n : ℤ))).ne
    exact ⟨u.memL2, memLp_pi_iff.mpr u.gradMemL2,
      hasWeakGradient_of_hasWeakGradientOn' u.hasWeakGradient
        (IntegrableOn.locallyIntegrableOn (u.memL2.integrable one_le_two))
        fun i => IntegrableOn.locallyIntegrableOn ((u.gradMemL2 i).integrable one_le_two)⟩
  have hU' : H1 (triadicCube d n) (fun x => u x) u.grad := by
    rw [← openCubeSet_originCube_eq]
    exact hU
  have h := h114 n (fun x => u x) u.grad hU'
  -- the oscillation is `‖u - (u)_{□_n}‖_{L̲²(□_n)}`
  have hosc : cubeBesovOscillation (originCube d (n : ℤ)) (2 : ℝ≥0∞) (fun x => u x) =
      scalarRms volume (triadicCube d n) (fun x => u x - ⨍ y in triadicCube d n, u y) := by
    have hu2 : MemLp (fun x => u x - cubeAverage (originCube d (n : ℤ)) (fun x => u x)) 2
        (normalizedCubeMeasure (originCube d (n : ℤ))) :=
      u.memL2_normalizedCubeMeasure.sub (memLp_const _)
    show cubeLpNorm (originCube d (n : ℤ)) 2
      (fun x => u x - cubeAverage (originCube d (n : ℤ)) (fun x => u x)) = _
    rw [cubeLpNorm_two_originCube_eq n hu2, cubeAverage_originCube_eq]
  -- the gradient term is `‖∇u‖_{L̲²(□_n)}`
  have hgrad : cubeLpNorm (originCube d (n : ℤ)) (2 : ℝ≥0∞)
      (fun x => _root_.Homogenization.euclideanNorm (u.grad x)) =
      vectorRms volume (triadicCube d n) u.grad := by
    have hx : ∀ x, _root_.Homogenization.euclideanNorm (u.grad x) ^ 2 = euclideanSq (u.grad x) := by
      intro x
      rw [_root_.Homogenization.euclideanNorm, Real.sq_sqrt (by
        unfold vecNormSq vecDot
        exact Finset.sum_nonneg fun i _ => mul_self_nonneg _)]
      rfl
    rw [cubeLpNorm_two_originCube_eq n hmem, scalarRms, vectorRms]
    simp only [hx]
  -- the scales, reindexed by `j = n - m`
  have hsum : ∑ j ∈ Finset.range (n + 1), (3 : ℝ) ^ (n - j) *
        Real.sqrt (descendantsAverage (originCube d (n : ℤ)) j
          (fun R => vecNormSq (fun i => cubeAverage R (fun x => u.grad x i)))) =
      ∑ m ∈ Finset.range (n + 1), (3 : ℝ) ^ m *
        √(1 / ((3 : ℝ) ^ (n - m)) ^ d * ∑ k : Fin d → Fin (3 ^ (n - m)),
          euclideanSq (vectorAverage (partitionCube m (n - m) k) u.grad)) := by
    symm
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [descendantsAverage_originCube_eq hjn]
    simp only [vecNormSq_cubeAverage_partitionTriadicCube, Nat.add_sub_cancel]
    have key : ∀ r, r = j → (3 : ℝ) ^ (n - j) *
        √(1 / ((3 : ℝ) ^ r) ^ d * ∑ k : Fin d → Fin (3 ^ r),
          euclideanSq (vectorAverage (partitionCube (n - j) r k) u.grad)) =
        (3 : ℝ) ^ (n - j) * √(1 / ((3 : ℝ) ^ j) ^ d * ∑ k : Fin d → Fin (3 ^ j),
          euclideanSq (vectorAverage (partitionCube (n - j) j k) u.grad)) := by
      rintro r rfl
      rfl
    exact key _ (by omega)
  rw [hosc, hgrad, hsum, mul_add]
  exact h

end QSH
