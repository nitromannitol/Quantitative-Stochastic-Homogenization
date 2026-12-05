import QuantitativeStochasticHomogenization.Ch11.Sec04.FixedScale
import QuantitativeStochasticHomogenization.Ch11.Sec04.AprioriBound
import QuantitativeStochasticHomogenization.Ch11.Sec04.PatchError
import QuantitativeStochasticHomogenization.Ch11.Sec04.ScaleExcess
import QuantitativeStochasticHomogenization.Ch11.Sec04.Lemma1112Meyers
import QuantitativeStochasticHomogenization.Ch11.Sec04.BoundaryLayer
import QuantitativeStochasticHomogenization.Ch11.Sec04.InteriorGradientBound
import QuantitativeStochasticHomogenization.Ch11.Sec04.TwoScalePatch

/-!
# Theorem 11.10: quantitative homogenization of the nonlinear Dirichlet problem

Armstrong–Kuusi–Mourrat, Chapter 11, Theorem 11.10.  For a bounded Lipschitz domain
`U ⊆ □_0`, solutions `u^ε` and `u` of the Dirichlet problems for the oscillating Lagrangian and
for the homogenized one, with the same boundary data `f ∈ W^{1,2+δ}(U)`, satisfy
`‖∇u^ε - ∇u‖_{Ĥ⁻¹(U)} + ‖D_p L(∇u^ε, ·/ε) - D L̄(∇u)‖_{Ĥ⁻¹(U)}
  ≤ C (K + M) ε^{α(d-s)} + X_s ε^s`
with a stochastic constant `X_s ≤ O_1(C (K + M))`.

## Proof structure

* Every `ε ∈ (0, ½]` lies in some interval `[3^{-m}, 3^{1-m}]`.  For `m < 14` (that is, `ε` not
  small) the estimate is the a priori bound of `AprioriBound`, since `ε^{α(d-s)}` is then bounded
  below by a constant.
* For `m ≥ 14` the deterministic fixed-scale estimate of `FixedScale` is applied at the patch
  scale `ρ = 3^{m-a} ε` on the cubes `3^{m-a} n + □_{m-a+2}`, with `r = 3^{-b}` the width of the
  boundary layer.  The interior gradient bound, the Meyers estimate and the boundary layer bound
  control `∇u`; this gives an estimate in terms of the patch error at scale `3^{m-a}`.
* The patch errors are controlled in `O_1` by `PatchError`, and their excess over the
  deterministic scales `3^{-m σ}` is absorbed into one random variable `X_s` by `ScaleExcess`.
* The exponents `a(m) = ⌈θ t m⌉ + 6` and `b(m) = ⌈θ² t m⌉`, with `t = d - s` and `θ` small, are
  chosen so that all the terms are bounded by `C (K + M) ε^{α(d-s)} + X_s ε^s`.

The statement departs from the printed one in the places listed in the docstring of
`QSH.theorem_11_10`.
-/

open MeasureTheory Filter Set
open scoped Topology ENNReal


noncomputable section

namespace QSH

variable {d : ℕ} {Λ K : ℝ}

/-! ## Infrastructure: index boxes, the minimizer families, the patch error -/

/-- The box `{n ∈ ℤ^d : |nᵢ| ≤ N}` of lattice indices. -/
private def boxI (d N : ℕ) : Finset (LatticeIndex d) :=
  Fintype.piFinset fun _ => Finset.Icc (-(N : ℤ)) N

/-- Membership in `boxI`: every coordinate has absolute value at most `N`. -/
private theorem mem_boxI {N : ℕ} {n : LatticeIndex d} : n ∈ boxI d N ↔ ∀ i, |n i| ≤ N := by
  simp only [boxI, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]

/-- The box `boxI d N` has `(2N+1)^d` elements. -/
private theorem card_boxI (N : ℕ) : (boxI d N).card = (2 * N + 1) ^ d := by
  simp only [boxI, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  congr 1
  omega

/-- The cube `3^k n + □_{k+2}` of a patch. -/
private abbrev patchCube (d k : ℕ) (n : LatticeIndex d) : Set (Vec d) :=
  {x | x - latticeShift ((3 ^ k : ℤ) • n) ∈ triadicCube d (k + 2)}

/-- The cube of a patch is bounded. -/
private theorem isBounded_patchCube (k : ℕ) (n : LatticeIndex d) :
    Bornology.IsBounded (patchCube d k n) := by
  have h := (isBounded_triadicCube (d := d) (k + 2)).vadd (latticeShift ((3 ^ k : ℤ) • n))
  refine h.subset fun x hx => ?_
  refine ⟨x - latticeShift ((3 ^ k : ℤ) • n), hx, ?_⟩
  simp

/-- The cube of a patch has nonzero volume. -/
private theorem volume_patchCube_ne_zero (k : ℕ) (n : LatticeIndex d) :
    volume (patchCube d k n) ≠ 0 := by
  refine ((isOpen_triadicCube (d := d) (k + 2)).preimage
    (continuous_id.sub continuous_const)).measure_pos volume ⟨latticeShift ((3 ^ k : ℤ) • n), ?_⟩
    |>.ne'
  show latticeShift ((3 ^ k : ℤ) • n) - latticeShift ((3 ^ k : ℤ) • n) ∈ triadicCube d (k + 2)
  rw [sub_self, mem_triadicCube_iff]
  intro i
  simp only [Pi.zero_apply, abs_zero]
  positivity

/-- The minimizer problem on a patch cube has a solution. -/
private theorem exists_minimizer_patch (L : Lagrangian d Λ K) (k : ℕ) (n : LatticeIndex d)
    (p : Vec d) : ∃ (v : Vec d → ℝ) (g : Vec d → Vec d), L.IsMinimizer (patchCube d k n) p v g :=
  Lagrangian.exists_isMinimizer L (isBounded_patchCube k n) (volume_patchCube_ne_zero k n) p

/-- The chosen minimizer of `μ(3^k n + □_{k+2}, p)`. -/
private def minV (k : ℕ) (n : LatticeIndex d) (L : Lagrangian d Λ K) (p : Vec d) : Vec d → ℝ :=
  Classical.choose (exists_minimizer_patch L k n p)

/-- The gradient of the chosen minimizer of `μ(3^k n + □_{k+2}, p)`. -/
private def minG (k : ℕ) (n : LatticeIndex d) (L : Lagrangian d Λ K) (p : Vec d) :
    Vec d → Vec d :=
  Classical.choose (Classical.choose_spec (exists_minimizer_patch L k n p))

/-- The chosen pair `(minV, minG)` is a minimizer on the patch cube. -/
private theorem isMinimizer_minG (L : Lagrangian d Λ K) (k : ℕ) (n : LatticeIndex d)
    (p : Vec d) : L.IsMinimizer (patchCube d k n) p (minV k n L p) (minG k n L p) :=
  Classical.choose_spec (Classical.choose_spec (exists_minimizer_patch L k n p))

/-- **The random errors of one scale** (the quantity of `exists_osBound_patchError`): the
normalized deviations of `μ` on `3^k n + □_{k+j}`, `j < 3`, plus the normalized negative norms of
the chosen minimizers, summed over the patches `n ∈ I`. -/
private def patchErr (P : Measure (Lagrangian d Λ K)) (R : ℝ) (k : ℕ)
    (I : Finset (LatticeIndex d)) (L : Lagrangian d Λ K) : ℝ :=
  (K + R)⁻¹ * (∑ j ∈ Finset.range 3, ∑ n ∈ I, muDeviation P R
      {x | x - latticeShift ((3 ^ k : ℤ) • n) ∈ triadicCube d (k + j)} L) +
    (∑ n ∈ I, (ENNReal.ofReal (((3 : ℝ) ^ (k + 2))⁻¹) *
      (⨆ p : originBall d R,
        (vectorHatNegativeSobolevNorm
            {x | x - latticeShift ((3 ^ k : ℤ) • n) ∈ triadicCube d (k + 2)}
            (fun x => minG k n L p x - p) +
          vectorHatNegativeSobolevNorm
            {x | x - latticeShift ((3 ^ k : ℤ) • n) ∈ triadicCube d (k + 2)}
            (fun x => L.flux (minG k n L p x) x - effFlux P p)))).toReal)

/-! ## The deviations on translated cubes and the patch bookkeeping -/

/-- The translated cube `z + □_j`. -/
private abbrev cubeAt (d : ℕ) (z : LatticeIndex d) (j : ℕ) : Set (Vec d) :=
  {x | x - latticeShift z ∈ triadicCube d j}

/-- A translated cube is bounded. -/
private theorem isBounded_cubeAt (z : LatticeIndex d) (j : ℕ) :
    Bornology.IsBounded (cubeAt d z j) := by
  have h := (isBounded_triadicCube (d := d) j).vadd (latticeShift z)
  refine h.subset fun x hx => ?_
  refine ⟨x - latticeShift z, hx, ?_⟩
  simp

/-- A translated cube has nonzero volume. -/
private theorem volume_cubeAt_ne_zero (z : LatticeIndex d) (j : ℕ) : volume (cubeAt d z j) ≠ 0 := by
  refine ((isOpen_triadicCube (d := d) j).preimage
    (continuous_id.sub continuous_const)).measure_pos volume ⟨latticeShift z, ?_⟩ |>.ne'
  show latticeShift z - latticeShift z ∈ triadicCube d j
  rw [sub_self, mem_triadicCube_iff]
  intro i
  simp only [Pi.zero_apply, abs_zero]
  positivity

/-- The deviation of `μ` at a slope in `B_R` is at most the deviation on `B_R`. -/
private theorem abs_mu_le_muDev [NeZero d] {P : Measure (Lagrangian d Λ K)} (hK : 1 ≤ K)
    (hP : LagrangianLawHypotheses P) {R : ℝ} (L : Lagrangian d Λ K) (z : LatticeIndex d) (j : ℕ)
    {p : Vec d} (hp : p ∈ originBall d R) :
    |L.mu (cubeAt d z j) p - effLagrangian P p| ≤ muDeviation P R (cubeAt d z j) L :=
  abs_mu_sub_effLagrangian_le_muDeviation hK hP (isBounded_cubeAt z j)
    (volume_cubeAt_ne_zero z j) L hp

/-- Translating the index set: `Σ_{n ∈ I} f (n + h) ≤ Σ_{x ∈ I'}, f x`. -/
private theorem sum_shift_le {I I' : Finset (LatticeIndex d)} {f : LatticeIndex d → ℝ}
    (hf : ∀ x, 0 ≤ f x) (h : LatticeIndex d) (hsub : ∀ n ∈ I, n + h ∈ I') :
    ∑ n ∈ I, f (n + h) ≤ ∑ x ∈ I', f x := by
  have : ∑ n ∈ I, f (n + h) = ∑ x ∈ I.image (· + h), f x :=
    (Finset.sum_image (fun a _ b _ hab => add_right_cancel hab)).symm
  rw [this]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ => hf x
  intro x hx
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hx
  exact hsub n hn

/-- Sum of an element of `boxI d N` and one of `boxI d r` lies in `boxI d (N + r)`. -/
private theorem boxI_add_mem {N r : ℕ} {n h : LatticeIndex d} (hn : n ∈ boxI d N)
    (hh : h ∈ boxI d r) :
    n + h ∈ boxI d (N + r) := by
  rw [mem_boxI] at *
  intro i
  have := hn i
  have := hh i
  calc |(n + h) i| = |n i + h i| := rfl
    _ ≤ |n i| + |h i| := abs_add_le _ _
    _ ≤ ((N + r : ℕ) : ℤ) := by push_cast; linarith

/-- The sum over `n ∈ I` of the sums over the neighbours `n + h`, `h ∈ boxI d r`, is at most
`(2r+1)^d` times the sum over `I'`. -/
private theorem sum_nbhd_le {N r : ℕ} {f : LatticeIndex d → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ n ∈ boxI d N, ∑ h ∈ boxI d r, f (n + h) ≤
      ((2 * r + 1) ^ d : ℕ) * ∑ x ∈ boxI d (N + r), f x := by
  rw [Finset.sum_comm]
  calc ∑ h ∈ boxI d r, ∑ n ∈ boxI d N, f (n + h)
      ≤ ∑ h ∈ boxI d r, ∑ x ∈ boxI d (N + r), f x :=
        Finset.sum_le_sum fun h hh => sum_shift_le hf h fun n hn => boxI_add_mem hn hh
    _ = _ := by
        rw [Finset.sum_const, card_boxI, nsmul_eq_mul]

/-- The cells of the patch at `m'` are translated cubes `3^k (m' + j') + □_k`. -/
private theorem partition_cell_eq (k : ℕ) (m' : LatticeIndex d) (j : Fin d → Fin (3 ^ 2)) :
    {x | x - latticeShift ((3 ^ k : ℤ) • m') ∈ partitionCube k 2 j} =
      cubeAt d ((3 ^ k : ℤ) • (m' + fun i => ((j i : ℕ) : ℤ) - 4)) k := by
  ext x
  simp only [cubeAt, partitionCube, Set.mem_ofPred_eq]
  have : latticeShift ((3 ^ k : ℤ) • (m' + fun i => ((j i : ℕ) : ℤ) - 4)) =
      latticeShift ((3 ^ k : ℤ) • m') + latticeShift (partitionCenter k 2 j) := by
    funext i
    simp only [latticeShift, partitionCenter, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  rw [this, sub_add_eq_sub_sub]

/-- The negative norm terms of `patchErr` are finite (by `exists_osBound_patchError`). -/
private theorem patch_term_ne_top [NeZero d] {Λ K : ℝ} (hK : 1 ≤ K)
    {P : Measure (Lagrangian d Λ K)} (hP : LagrangianLawHypotheses P) {R : ℝ} (hR : 1 ≤ R) (k : ℕ)
    (n : LatticeIndex d) (L : Lagrangian d Λ K) :
    ENNReal.ofReal (((3 : ℝ) ^ (k + 2))⁻¹) *
      (⨆ p : originBall d R,
        (vectorHatNegativeSobolevNorm (patchCube d k n) (fun x => minG k n L p x - p) +
          vectorHatNegativeSobolevNorm (patchCube d k n)
            (fun x => L.flux (minG k n L p x) x - effFlux P p))) ≠ ⊤ := by
  obtain ⟨α, hα, h⟩ := exists_osBound_patchError (d := d) (Λ := Λ)
  have hd : (0 : ℝ) < d := by exact_mod_cast NeZero.pos d
  obtain ⟨C, hC, h'⟩ := h ((d : ℝ) / 2) (by positivity) (by linarith)
  exact (h' K hK P hP R hR k {n} (Finset.singleton_nonempty n) (fun n L p => minV k n L p)
    (fun n L p => minG k n L p) (fun n _ L p _ => isMinimizer_minG L k n p)).1 n
      (Finset.mem_singleton_self n) L

/-- A point of the interior layer at scale `ρ ≥ 3^{-a}` has lattice index in `boxI (3^a)`. -/
private theorem mem_boxI_of_interior {U : Set (Vec d)} (hUsub : U ⊆ triadicCube d 0) {ρ r : ℝ}
    {a : ℕ} (hρ : (3 : ℝ) ^ (-(a : ℝ)) ≤ ρ) (hr : 0 < r) {n : LatticeIndex d}
    (hx : r < Metric.infDist (ρ • latticeShift n) Uᶜ) : n ∈ boxI d (3 ^ a) := by
  have hxU : ρ • latticeShift n ∈ U := by
    by_contra hxU
    have : Metric.infDist (ρ • latticeShift n) Uᶜ = 0 := Metric.infDist_zero_of_mem hxU
    linarith
  have hcube := mem_triadicCube_iff.1 (hUsub hxU)
  rw [mem_boxI]
  intro i
  have h1 := hcube i
  simp only [Pi.smul_apply, smul_eq_mul, latticeShift, pow_zero, abs_mul] at h1
  have hρ0 : 0 < ρ := lt_of_lt_of_le (by positivity) hρ
  rw [abs_of_pos hρ0] at h1
  have h2 : (3 : ℝ) ^ (-(a : ℝ)) = ((3 : ℝ) ^ a)⁻¹ := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
  rw [h2] at hρ
  have h3 : ((3 : ℝ) ^ a)⁻¹ * |((n i : ℤ) : ℝ)| < 1 / 2 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hρ (abs_nonneg _)) h1
  have h4 : |((n i : ℤ) : ℝ)| < (3 : ℝ) ^ a / 2 := by
    have h5 : (0 : ℝ) < (3 : ℝ) ^ a := by positivity
    rw [inv_mul_lt_iff₀ h5] at h3
    linarith
  have h6 : (|n i| : ℝ) ≤ ((3 ^ a : ℕ) : ℝ) := by
    push_cast [Int.cast_abs]
    have : (0 : ℝ) < (3 : ℝ) ^ a := by positivity
    linarith
  exact_mod_cast h6

/-! ## Scale arithmetic -/

/-- The rate: `α = min (θ²/2) (θβ/4) (θ²δ₂) (α_P/16) (1/8)`. -/
private def rate (θ β δ₂ α_P : ℝ) : ℝ :=
  min (θ ^ 2 / 2) (min (θ * β / 4) (min (θ ^ 2 * δ₂) (min (α_P / 16) (1 / 8))))

/-- The exponent `rate` is positive. -/
private theorem rate_pos {θ β δ₂ α_P : ℝ} (hθ : 0 < θ) (hβ : 0 < β) (hδ₂ : 0 < δ₂)
    (hα_P : 0 < α_P) : 0 < rate θ β δ₂ α_P := by
  unfold rate
  refine lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity)
    (lt_min (by positivity) (by norm_num))))

/-- Subadditivity of the square root on nonnegative reals. -/
private theorem sqrt_add_le_add_sqrt' {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy, Real.sqrt_nonneg x, Real.sqrt_nonneg y,
    mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)]

/-- If `3^{-m} ≤ ε` then `3^{-m x} ≤ ε^x` for `x ≥ 0`. -/
private theorem rpow_neg_mul_le {m : ℕ} {x ε : ℝ} (hx : 0 ≤ x) (hε : (3 : ℝ) ^ (-(m : ℝ)) ≤ ε) :
    (3 : ℝ) ^ (-((m : ℝ) * x)) ≤ ε ^ x := by
  have : (3 : ℝ) ^ (-((m : ℝ) * x)) = ((3 : ℝ) ^ (-(m : ℝ))) ^ x := by
    rw [← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  rw [this]
  exact Real.rpow_le_rpow (by positivity) hε hx

/-- Exponent bookkeeping for the boundary-layer and gradient terms of the scale estimate. -/
private theorem exp_T2 {d β θ u b a : ℝ} (hd : 0 ≤ d) (hβ : 0 < β)
    (hθβ : d * θ ≤ β / 2) (hθ1 : θ ≤ 1 / 12) (hu : 0 ≤ u) (hb : b ≤ θ * u + 1)
    (ha : u + 6 ≤ a) : d * b / 2 - β * (a - b - 1) ≤ d / 2 - β * u / 4 := by
  have h1 : d * b / 2 ≤ d * (θ * u + 1) / 2 := by
    have := mul_le_mul_of_nonneg_left hb hd
    linarith
  have h2 : β * (u + 6 - (θ * u + 1) - 1) ≤ β * (a - b - 1) :=
    mul_le_mul_of_nonneg_left (by linarith) hβ.le
  have h3 : d * θ * u ≤ β / 2 * u := mul_le_mul_of_nonneg_right hθβ hu
  have h4 : β * u * θ ≤ β * u * (1 / 12) := mul_le_mul_of_nonneg_left hθ1 (by positivity)
  nlinarith [mul_nonneg hβ.le hu]

/-- Combination of the three bounded terms and the random excess into a single estimate. -/
private theorem combine {C_D A S E W Z t1 t2 t3 c : ℝ} (hCD : 0 < C_D) (hA : 0 < A) (hS : 0 < S)
    (hE0 : 0 < E) (hE1 : E ≤ 1) (hW : 0 ≤ W) (hc : 0 ≤ c) (h1 : t1 ≤ E) (h2 : t2 ≤ c * E)
    (h3 : t3 ≤ E)
    (hZ : Z ≤ A * S * E ^ 2 + E * W) :
    C_D * (S * (t1 + t2 + t3) + Z + Real.sqrt (S * Z)) ≤
      C_D * (c + A + Real.sqrt A + 4) * S * E + C_D * (c + A + Real.sqrt A + 4) * W := by
  set q := Real.sqrt A with hq
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hqq : q * q = A := Real.mul_self_sqrt hA.le
  have hsq : Real.sqrt (S * Z) ≤ S * q * E + (S * E + W) / 2 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have e1 : S * Z ≤ A * S ^ 2 * E ^ 2 + S * E * W := by
      nlinarith [mul_le_mul_of_nonneg_left hZ hS.le]
    have e2 : (S * q * E) ^ 2 = A * S ^ 2 * E ^ 2 := by rw [← hqq]; ring
    nlinarith [sq_nonneg (S * E - W), mul_nonneg (mul_nonneg hS.le hq0) hE0.le,
      mul_nonneg (mul_nonneg hS.le hq0)
        (mul_nonneg hE0.le (add_nonneg (mul_nonneg hS.le hE0.le) hW))]
  have hZ' : Z ≤ A * S * E + W := by
    have : E ^ 2 ≤ E := by nlinarith
    have : A * S * E ^ 2 ≤ A * S * E := mul_le_mul_of_nonneg_left this (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right hE1 hW]
  have hsum : S * (t1 + t2 + t3) ≤ S * ((2 + c) * E) :=
    mul_le_mul_of_nonneg_left (by nlinarith) hS.le
  have : S * (t1 + t2 + t3) + Z + Real.sqrt (S * Z) ≤
      (c + A + q + 4) * S * E + (c + A + q + 4) * W := by
    have hSE : 0 ≤ S * E := by positivity
    nlinarith [mul_nonneg hq0 hSE, mul_nonneg hc hSE, mul_nonneg hA.le hSE, mul_nonneg hc hW,
      mul_nonneg hA.le hW, mul_nonneg hq0 hW]
  calc _ ≤ C_D * ((c + A + q + 4) * S * E + (c + A + q + 4) * W) :=
        mul_le_mul_of_nonneg_left this hCD.le
    _ = _ := by ring

/-- **The final arithmetic** of Theorem 11.10: all the terms of the scale estimate are at most
`C (K + M) ε^{α (d-s)} + C X ε^s`. -/
private theorem final_arith {d : ℕ} (hd : 0 < d) {β δ₂ C_D α_P θ A : ℝ} (hβ : 0 < β)
    (hδ₂ : 0 < δ₂) (hCD : 0 < C_D) (hA : 0 < A) (hα_P : 0 < α_P) (hθ : 0 < θ)
    (hθβ : (d : ℝ) * θ ≤ β / 2) (hθ12 : (d : ℝ) * θ ≤ 1 / 12) {s : ℝ} (hs : 0 < s)
    (hsd : s < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K M X ε Z : ℝ) (m a b : ℕ), 1 ≤ K → 1 ≤ M → 0 ≤ X → 0 < ε → ε ≤ 1 →
      (3 : ℝ) ^ (-(m : ℝ)) ≤ ε → θ * ((d : ℝ) - s) * m + 6 ≤ a →
      θ ^ 2 * ((d : ℝ) - s) * m ≤ b →
      (b : ℝ) < θ ^ 2 * ((d : ℝ) - s) * m + 1 → 0 ≤ Z →
      Z ≤ A * (K + M) * (3 : ℝ) ^ (-((m : ℝ) * (((d : ℝ) - s) * α_P / 8))) +
        (3 : ℝ) ^ (-((m : ℝ) * (s + ((d : ℝ) - s) / 8))) * X →
      C_D * ((K + M) * ((3 : ℝ) ^ (-(b : ℝ) / 2) +
        (3 : ℝ) ^ ((d : ℝ) * b / 2 - β * ((a : ℝ) - b - 1)) + (3 : ℝ) ^ (-((b : ℝ) * δ₂))) + Z +
          Real.sqrt ((K + M) * Z)) ≤
        C * (K + M) * ε ^ (rate θ β δ₂ α_P * ((d : ℝ) - s)) + C * X * ε ^ s := by
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have ht : 0 < (d : ℝ) - s := by linarith
  have hr0 : 0 < rate θ β δ₂ α_P := rate_pos hθ hβ hδ₂ hα_P
  have hr1 : rate θ β δ₂ α_P ≤ θ ^ 2 / 2 := min_le_left _ _
  have hr2 : rate θ β δ₂ α_P ≤ θ * β / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hr3 : rate θ β δ₂ α_P ≤ θ ^ 2 * δ₂ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr4 : rate θ β δ₂ α_P ≤ α_P / 16 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hr5 : rate θ β δ₂ α_P ≤ 1 / 8 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_right _ _)))
  refine ⟨C_D * ((3 : ℝ) ^ ((d : ℝ) / 2) + A + Real.sqrt A + 4), by positivity, ?_⟩
  intro K M X ε Z m a b hK hM hX hε hε1 h3m ha1 hb1 hb2 hZ0 hZ
  generalize hr : rate θ β δ₂ α_P = r at *
  generalize ht' : (d : ℝ) - s = t at *
  have hE0 : 0 < ε ^ (r * t) := Real.rpow_pos_of_pos hε _
  have hE1 : ε ^ (r * t) ≤ 1 := Real.rpow_le_one hε.le hε1 (by positivity)
  have key : ∀ c : ℝ, 0 ≤ c → r ≤ c → (3 : ℝ) ^ (-((m : ℝ) * (c * t))) ≤ ε ^ (r * t) := by
    intro c hc hrc
    refine (rpow_neg_mul_le (by positivity) h3m).trans ?_
    exact Real.rpow_le_rpow_of_exponent_ge hε hε1 (mul_le_mul_of_nonneg_right hrc ht.le)
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hθ1 : θ ≤ 1 / 12 := by nlinarith
  have T1 : (3 : ℝ) ^ (-(b : ℝ) / 2) ≤ ε ^ (r * t) := by
    refine le_trans ?_ (key (θ ^ 2 / 2) (by positivity) hr1)
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have : (m : ℝ) * (θ ^ 2 / 2 * t) = θ ^ 2 * t * m / 2 := by ring
    rw [this]
    linarith
  have T3 : (3 : ℝ) ^ (-((b : ℝ) * δ₂)) ≤ ε ^ (r * t) := by
    refine le_trans ?_ (key (θ ^ 2 * δ₂) (by positivity) hr3)
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have : (m : ℝ) * (θ ^ 2 * δ₂ * t) = θ ^ 2 * t * m * δ₂ := by ring
    rw [this]
    nlinarith
  have T2 : (3 : ℝ) ^ ((d : ℝ) * b / 2 - β * ((a : ℝ) - b - 1)) ≤
      (3 : ℝ) ^ ((d : ℝ) / 2) * ε ^ (r * t) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (key (θ * β / 4) (by positivity) hr2)
      (by positivity))
    rw [← Real.rpow_add (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hu0 : 0 ≤ θ * t * m := by positivity
    have hb3 : (b : ℝ) ≤ θ * (θ * t * m) + 1 := by
      have : θ ^ 2 * t * m = θ * (θ * t * m) := by ring
      linarith
    have := exp_T2 (d := (d : ℝ)) (β := β) (θ := θ) (u := θ * t * m) (b := b) (a := a)
      (by positivity) hβ hθβ hθ1 hu0 hb3 (by linarith)
    have e : (m : ℝ) * (θ * β / 4 * t) = β * (θ * t * m) / 4 := by ring
    rw [e]
    linarith
  -- the random excess
  have hZ1 : (3 : ℝ) ^ (-((m : ℝ) * (t * α_P / 8))) ≤ (ε ^ (r * t)) ^ 2 := by
    have e : t * α_P / 8 = (α_P / 8) * t := by ring
    rw [e]
    refine (rpow_neg_mul_le (by positivity) h3m).trans ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le]
    refine Real.rpow_le_rpow_of_exponent_ge hε hε1 ?_
    push_cast
    nlinarith
  have hZ2 : (3 : ℝ) ^ (-((m : ℝ) * (s + t / 8))) ≤ ε ^ (r * t) * ε ^ s := by
    have e1 : (3 : ℝ) ^ (-((m : ℝ) * (s + t / 8))) =
        (3 : ℝ) ^ (-((m : ℝ) * (t / 8))) * (3 : ℝ) ^ (-((m : ℝ) * s)) := by
      rw [← Real.rpow_add (by norm_num)]
      congr 1
      ring
    rw [e1]
    refine mul_le_mul ?_ (rpow_neg_mul_le hs.le h3m) (by positivity) (by positivity)
    have e2 : t / 8 = (1 / 8) * t := by ring
    rw [e2]
    exact key (1 / 8) (by norm_num) hr5
  have hS : (0 : ℝ) < K + M := by linarith
  have hZ' : Z ≤ A * (K + M) * (ε ^ (r * t)) ^ 2 + ε ^ (r * t) * (X * ε ^ s) := by
    refine hZ.trans (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_left hZ1 (by positivity)
    · calc (3 : ℝ) ^ (-((m : ℝ) * (s + t / 8))) * X ≤ (ε ^ (r * t) * ε ^ s) * X :=
          mul_le_mul_of_nonneg_right hZ2 hX
        _ = _ := by ring
  have := combine (C_D := C_D) (A := A) (S := K + M) (E := ε ^ (r * t)) (W := X * ε ^ s)
    (Z := Z) (c := (3 : ℝ) ^ ((d : ℝ) / 2)) hCD hA hS hE0 hE1 (by positivity) (by positivity)
    T1 T2 T3 hZ'
  convert this using 1
  ring

/-- The number `a(m) = ⌈θ t m⌉ + 6` of scales between the microscopic and the patch scale. -/
private def aa (θ t : ℝ) (m : ℕ) : ℕ := ⌈θ * t * m⌉₊ + 6

/-- The number `b(m) = ⌈θ² t m⌉` of scales of the boundary layer, `r = 3^{-b}`. -/
private def bb (θ t : ℝ) (m : ℕ) : ℕ := ⌈θ ^ 2 * t * m⌉₊

/-- Lower bound for the scale index `aa`. -/
private theorem aa_ge {θ t : ℝ} (m : ℕ) : θ * t * m + 6 ≤ (aa θ t m : ℝ) := by
  unfold aa
  push_cast
  linarith [Nat.le_ceil (θ * t * m)]

/-- Upper bound for the scale index `aa`. -/
private theorem aa_lt {θ t : ℝ} {m : ℕ} (h : 0 ≤ θ * t * m) : (aa θ t m : ℝ) < θ * t * m + 7 := by
  unfold aa
  push_cast
  linarith [Nat.ceil_lt_add_one h]

/-- Lower bound for the layer index `bb`. -/
private theorem bb_ge {θ t : ℝ} (m : ℕ) : θ ^ 2 * t * m ≤ (bb θ t m : ℝ) := Nat.le_ceil _

/-- Upper bound for the layer index `bb`. -/
private theorem bb_lt {θ t : ℝ} {m : ℕ} (h : 0 ≤ θ ^ 2 * t * m) :
    (bb θ t m : ℝ) < θ ^ 2 * t * m + 1 := Nat.ceil_lt_add_one h

/-- The layer index `bb` is at least three below `aa`. -/
private theorem bb_add_three_le {θ t : ℝ} {m : ℕ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (ht : 0 ≤ t) :
    bb θ t m + 3 ≤ aa θ t m := by
  have h0 : 0 ≤ θ ^ 2 * t * m := by positivity
  have h1 := bb_lt (θ := θ) (t := t) h0
  have h2 := aa_ge (θ := θ) (t := t) m
  have h3 : θ ^ 2 * t * m ≤ θ * t * m := by
    have : 0 ≤ θ * t * m := by positivity
    nlinarith
  have : ((bb θ t m + 3 : ℕ) : ℝ) < (aa θ t m : ℝ) := by push_cast; linarith
  exact_mod_cast this.le

/-- For `m ≥ 14` the scale index `aa` is at most `m`. -/
private theorem aa_le {θ t : ℝ} {m : ℕ} (hθ : 0 ≤ θ) (ht : 0 ≤ t) (hθt : θ * t ≤ 1 / 12)
    (hm : 14 ≤ m) : aa θ t m ≤ m := by
  have h0 : 0 ≤ θ * t * m := by positivity
  have h1 := aa_lt (θ := θ) (t := t) h0
  have hm' : (14 : ℝ) ≤ m := by exact_mod_cast hm
  have h2 : θ * t * m ≤ m / 12 := by nlinarith
  have : (aa θ t m : ℝ) ≤ m := by linarith
  exact_mod_cast this

/-- Every `ε ∈ (0, ½]` lies in `[3^{-m}, 3^{1-m}]` for some `m`. -/
private theorem exists_scale_index {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    ∃ m : ℕ, (3 : ℝ) ^ (-(m : ℝ)) ≤ ε ∧ ε ≤ (3 : ℝ) ^ (1 - (m : ℝ)) := by
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near (x := ε⁻¹) (y := (3 : ℝ))
    (by rw [le_inv_comm₀ one_pos hε]; linarith) (by norm_num)
  refine ⟨n + 1, ?_, ?_⟩
  · rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_le_comm₀ (by positivity) hε]
    exact hn2.le
  · have : (3 : ℝ) ^ (1 - ((n + 1 : ℕ) : ℝ)) = ((3 : ℝ) ^ n)⁻¹ := by
      rw [show (1 : ℝ) - ((n + 1 : ℕ) : ℝ) = -(n : ℝ) by push_cast; ring,
        Real.rpow_neg (by norm_num), Real.rpow_natCast]
    rw [this, le_inv_comm₀ hε (by positivity)]
    exact hn1

/-! ## The size of the patch error -/

private theorem card_boxI_le {d : ℕ} (a : ℕ) :
    ((boxI d (3 ^ a + 6)).card : ℝ) ≤ (27 : ℝ) ^ d * (3 : ℝ) ^ ((d : ℝ) * a) := by
  rw [card_boxI]
  have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ a := one_le_pow₀ (by norm_num)
  have h2 : (((2 * (3 ^ a + 6) + 1 : ℕ) : ℝ)) ≤ 27 * (3 : ℝ) ^ a := by
    push_cast
    linarith
  calc ((((2 * (3 ^ a + 6) + 1) ^ d : ℕ) : ℝ)) = (((2 * (3 ^ a + 6) + 1 : ℕ) : ℝ)) ^ d := by
        push_cast; ring
    _ ≤ (27 * (3 : ℝ) ^ a) ^ d := pow_le_pow_left₀ (by positivity) h2 d
    _ = (27 : ℝ) ^ d * (3 : ℝ) ^ ((d : ℝ) * a) := by
        have : (3 : ℝ) ^ ((d : ℝ) * a) = ((3 : ℝ) ^ a) ^ d := by
          rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast, Real.rpow_natCast]
        rw [mul_pow, this]

/-- **Exponent bookkeeping for the patch error.** -/
private theorem patch_scale_bound {d : ℕ} (hd : 0 < d) {C_P C_R θ t e μ Q : ℝ} (hC_P : 0 < C_P)
    (hCR : 1 ≤ C_R) (he : 0 ≤ e)
    (hcoef : ((d : ℝ) + e) * θ * t + d * θ ^ 2 * t / 2 - e ≤ -μ)
    (hQ : 7 * ((d : ℝ) + e) + d / 2 ≤ Q) {K M : ℝ} (hK : 1 ≤ K) (hM : 1 ≤ M) {m a b : ℕ}
    (ham : a ≤ m) (ha : (a : ℝ) ≤ θ * t * m + 7) (hb : (b : ℝ) ≤ θ ^ 2 * t * m + 1) :
    C_P * ((boxI d (3 ^ a + 6)).card : ℝ) * (K + C_R * (3 : ℝ) ^ ((d : ℝ) * b / 2) * M) *
        (3 : ℝ) ^ (-(((m - a : ℕ) : ℝ) * e)) ≤
      C_P * 27 ^ d * C_R * (3 : ℝ) ^ Q * (K + M) * (3 : ℝ) ^ (-((m : ℝ) * μ)) := by
  have hdR : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hmk : (((m - a : ℕ) : ℝ)) = m - a := by rw [Nat.cast_sub ham]
  have h3b : (1 : ℝ) ≤ (3 : ℝ) ^ ((d : ℝ) * b / 2) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have hKR : K + C_R * (3 : ℝ) ^ ((d : ℝ) * b / 2) * M ≤
      C_R * (3 : ℝ) ^ ((d : ℝ) * b / 2) * (K + M) := by
    have : 1 ≤ C_R * (3 : ℝ) ^ ((d : ℝ) * b / 2) := by nlinarith
    nlinarith
  have hcard := card_boxI_le (d := d) a
  -- the exponent
  have hexp : (d : ℝ) * a + (d : ℝ) * b / 2 + (-(((m - a : ℕ) : ℝ) * e)) ≤ Q + -((m : ℝ) * μ) := by
    rw [hmk]
    have h1 : ((d : ℝ) + e) * a ≤ ((d : ℝ) + e) * (θ * t * m + 7) :=
      mul_le_mul_of_nonneg_left ha (by positivity)
    have h2 : (d : ℝ) * b ≤ (d : ℝ) * (θ ^ 2 * t * m + 1) := mul_le_mul_of_nonneg_left hb hdR
    have h3 : (m : ℝ) * (((d : ℝ) + e) * θ * t + d * θ ^ 2 * t / 2 - e) ≤ (m : ℝ) * (-μ) :=
      mul_le_mul_of_nonneg_left hcoef hm0
    nlinarith
  have h4 : (3 : ℝ) ^ ((d : ℝ) * a + (d : ℝ) * b / 2 + (-(((m - a : ℕ) : ℝ) * e))) ≤
      (3 : ℝ) ^ (Q + -((m : ℝ) * μ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num), Real.rpow_add (by norm_num)]
    at h4
  have h5 : (0 : ℝ) ≤ (3 : ℝ) ^ (-(((m - a : ℕ) : ℝ) * e)) := by positivity
  calc C_P * ((boxI d (3 ^ a + 6)).card : ℝ) * (K + C_R * (3 : ℝ) ^ ((d : ℝ) * b / 2) * M) *
        (3 : ℝ) ^ (-(((m - a : ℕ) : ℝ) * e)) ≤
      C_P * ((27 : ℝ) ^ d * (3 : ℝ) ^ ((d : ℝ) * a)) *
        (C_R * (3 : ℝ) ^ ((d : ℝ) * b / 2) * (K + M)) *
        (3 : ℝ) ^ (-(((m - a : ℕ) : ℝ) * e)) := by
        gcongr
    _ = C_P * 27 ^ d * C_R * (K + M) * ((3 : ℝ) ^ ((d : ℝ) * a) * (3 : ℝ) ^ ((d : ℝ) * b / 2) *
        (3 : ℝ) ^ (-(((m - a : ℕ) : ℝ) * e))) := by ring
    _ ≤ C_P * 27 ^ d * C_R * (K + M) * ((3 : ℝ) ^ Q * (3 : ℝ) ^ (-((m : ℝ) * μ))) := by
        gcongr
    _ = _ := by ring

/-- Exponent inequality for the mean part of the patch errors. -/
private theorem coef_mean {d θ t α_P : ℝ} (hθ : 0 < θ) (ht : 0 ≤ t) (hα : 0 < α_P)
    (hθP : d * θ ≤ α_P / 10) (hθt : θ * t ≤ 1 / 12) (hθ1 : θ ≤ 1 / 12) :
    (d + α_P * (t / 2)) * θ * t + d * θ ^ 2 * t / 2 - α_P * (t / 2) ≤ -(t * α_P / 8) := by
  have A1 : d * θ * t ≤ α_P / 10 * t := mul_le_mul_of_nonneg_right hθP ht
  have A2 : α_P * (t / 2) * (θ * t) ≤ α_P * (t / 2) * (1 / 12) :=
    mul_le_mul_of_nonneg_left hθt (by positivity)
  have A3 : d * θ * (θ * t) ≤ α_P / 10 * (1 / 12) :=
    mul_le_mul hθP hθt (by positivity) (by positivity)
  nlinarith [mul_nonneg hα.le ht]

/-- Exponent inequality for the fluctuation part of the patch errors. -/
private theorem coef_fluct {d θ t s' : ℝ} (hd : 1 ≤ d) (hθ : 0 < θ) (ht : 0 ≤ t) (hs' : s' ≤ d)
    (hθ1 : θ ≤ 1 / 12) :
    (d + s') * θ * t + d * θ ^ 2 * t / 2 - s' ≤ -(s' - 3 * d * θ * t) := by
  have h0 : 0 ≤ d * θ * t := by positivity
  have A1 : (d + s') * (θ * t) ≤ (d + d) * (θ * t) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have A2 : d * θ * t * θ ≤ d * θ * t * (1 / 12) := mul_le_mul_of_nonneg_left hθ1 h0
  nlinarith

/-- A measurable constant `≤ 0` is `O_s(θ)` for every scale `θ > 0`. -/
private theorem osBound_const_nonpos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {c θ : ℝ} (hc : c ≤ 0) (hθ : 0 < θ) :
    OsBound P (fun _ : Ω => c) 1 θ := by
  refine ⟨measurable_const, one_pos, hθ, ?_⟩
  simp [max_eq_right hc]

/-- **The excess of the patch errors over the scales** (Step 3 of the proof of Theorem 11.10):
for the scales `a(m)`, `b(m)`, `R_m = C_R 3^{d b/2} M`, the patch errors of
`exists_osBound_patchError` at `k = m - a(m)` on the box `I'_m` are at most
`A (K+M) 3^{-m (d-s) α_P / 8}` plus `3^{-m (s + (d-s)/8)} X`, for all `m ≥ 14`, where
`X ≤ O_1(A (K + M))`. -/
private theorem patchErr_excess [NeZero d] {Λ : ℝ} :
    ∃ α_P : ℝ, 0 < α_P ∧ ∀ θ : ℝ, 0 < θ → (d : ℝ) * θ ≤ α_P / 10 → (d : ℝ) * θ ≤ 1 / 12 →
      ∀ s : ℝ, 0 < s → s < d → ∀ C_R : ℝ, 1 ≤ C_R → ∃ A : ℝ, 0 < A ∧
      ∀ K : ℝ, 1 ≤ K → ∀ P : Measure (Lagrangian d Λ K), LagrangianLawHypotheses P →
      ∀ M : ℝ, 1 ≤ M → ∃ X : Lagrangian d Λ K → ℝ, OsBound P X 1 (A * (K + M)) ∧
        (∀ L, 0 ≤ X L) ∧ ∀ᵐ L ∂P, ∀ m : ℕ, 14 ≤ m →
          patchErr P (C_R * (3 : ℝ) ^ ((d : ℝ) * (bb θ ((d : ℝ) - s) m : ℕ) / 2) * M)
              (m - aa θ ((d : ℝ) - s) m) (boxI d (3 ^ aa θ ((d : ℝ) - s) m + 6)) L ≤
            A * (K + M) * (3 : ℝ) ^ (-((m : ℝ) * (((d : ℝ) - s) * α_P / 8))) +
              (3 : ℝ) ^ (-((m : ℝ) * (s + ((d : ℝ) - s) / 8))) * X L := by
  obtain ⟨α_P, hα_P, hPE⟩ := exists_osBound_patchError (d := d) (Λ := Λ)
  refine ⟨α_P, hα_P, fun θ hθ hθP hθ12 s hs hsd C_R hCR => ?_⟩
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
  have ht : 0 < (d : ℝ) - s := by linarith
  have hθ1 : θ ≤ 1 / 12 := by nlinarith
  have hθt : θ * ((d : ℝ) - s) ≤ 1 / 12 := by nlinarith
  have hs'0 : 0 < (s + d) / 2 := by linarith
  have hs'd : (s + d) / 2 < d := by linarith
  obtain ⟨C_P, hC_P, hPE'⟩ := hPE ((s + d) / 2) hs'0 hs'd
  have hσ : s + ((d : ℝ) - s) / 8 < (s + d) / 2 - 3 * d * θ * ((d : ℝ) - s) := by
    nlinarith
  obtain ⟨C_S, hC_S, hSE⟩ := exists_osBound_scaleExcess hσ
  set t : ℝ := (d : ℝ) - s with htdef
  set s' : ℝ := (s + d) / 2 with hs'def
  set σ : ℝ := s' - 3 * d * θ * t with hσdef
  set γ : ℝ := t * α_P / 8 with hγdef
  set e₁ : ℝ := α_P * (t / 2) with he₁
  set Q : ℝ := (7 * ((d : ℝ) + e₁) + d / 2) + (7 * ((d : ℝ) + s') + d / 2) with hQdef
  have he₁0 : 0 ≤ e₁ := by positivity
  have hQ1 : 7 * ((d : ℝ) + e₁) + d / 2 ≤ Q := by
    have : 0 ≤ 7 * ((d : ℝ) + s') + d / 2 := by positivity
    linarith
  have hQ2 : 7 * ((d : ℝ) + s') + d / 2 ≤ Q := by
    have : 0 ≤ 7 * ((d : ℝ) + e₁) + d / 2 := by positivity
    linarith
  set A₁ : ℝ := C_P * 27 ^ d * C_R * (3 : ℝ) ^ Q with hA₁
  have hA₁0 : 0 < A₁ := by positivity
  refine ⟨A₁ + C_S * A₁, by positivity, ?_⟩
  intro K hK P hP M hM
  have : IsProbabilityMeasure P := hP.1
  have hS : 0 < K + M := by linarith
  have hA₀ : 0 < A₁ * (K + M) := by positivity
  set R : ℕ → ℝ := fun m => C_R * (3 : ℝ) ^ ((d : ℝ) * (bb θ t m : ℕ) / 2) * M with hRdef
  set Y : ℕ → Lagrangian d Λ K → ℝ := fun m L =>
    if 14 ≤ m then patchErr P (R m) (m - aa θ t m) (boxI d (3 ^ aa θ t m + 6)) L else 0 with hY
  have hYos : ∀ m : ℕ, OsBound P (fun L => Y m L - A₁ * (K + M) * (3 : ℝ) ^ (-((m : ℝ) * γ))) 1
      (A₁ * (K + M) * (3 : ℝ) ^ (-((m : ℝ) * σ))) := by
    intro m
    by_cases hm : 14 ≤ m
    · have hYm : ∀ L, Y m L = patchErr P (R m) (m - aa θ t m) (boxI d (3 ^ aa θ t m + 6)) L :=
        fun L => ite_eq_left hm
      simp only [hYm]
      set a := aa θ t m with ha
      set b := bb θ t m with hb
      have ham : a ≤ m := aa_le hθ.le ht.le hθt hm
      have ha1 : (a : ℝ) ≤ θ * t * m + 7 := (aa_lt (by positivity)).le
      have hb1 : (b : ℝ) ≤ θ ^ 2 * t * m + 1 := (bb_lt (by positivity)).le
      have hRge : 1 ≤ R m := by
        have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ ((d : ℝ) * b / 2) :=
          Real.one_le_rpow (by norm_num) (by positivity)
        have : 1 ≤ C_R * (3 : ℝ) ^ ((d : ℝ) * b / 2) := by nlinarith
        simp only [hRdef]
        nlinarith
      have hI : (boxI d (3 ^ a + 6)).Nonempty :=
        ⟨0, mem_boxI.2 fun i => by simp only [Pi.zero_apply, abs_zero]; exact Nat.cast_nonneg _⟩
      obtain ⟨-, hOs⟩ := hPE' K hK P hP (R m) hRge (m - a) (boxI d (3 ^ a + 6)) hI
        (fun n L p => minV (m - a) n L p) (fun n L p => minG (m - a) n L p)
        (fun n _ L p _ => isMinimizer_minG L (m - a) n p)
      -- the mean and the fluctuation bounds
      have hmean : C_P * (boxI d (3 ^ a + 6)).card * (K + R m) *
          (3 : ℝ) ^ (-(((m - a : ℕ) : ℝ) * α_P * ((d : ℝ) - s'))) ≤
          A₁ * (K + M) * (3 : ℝ) ^ (-((m : ℝ) * γ)) := by
        have := patch_scale_bound (d := d) (NeZero.pos d) (C_P := C_P) (C_R := C_R) (θ := θ)
          (t := t) (e := e₁) (μ := γ) (Q := Q) hC_P hCR he₁0
          (by have := coef_mean hθ ht.le hα_P hθP hθt hθ1; rw [hγdef]; exact this) hQ1 hK hM ham
          ha1 hb1
        have e : (((m - a : ℕ) : ℝ) * α_P * ((d : ℝ) - s')) = ((m - a : ℕ) : ℝ) * e₁ := by
          simp only [he₁, hs'def, htdef]; ring
        rw [e]
        simpa only [hRdef, hA₁, mul_assoc] using this
      have hfluct : C_P * (boxI d (3 ^ a + 6)).card * (K + R m) *
          (3 : ℝ) ^ (-(((m - a : ℕ) : ℝ) * s')) ≤
          A₁ * (K + M) * (3 : ℝ) ^ (-((m : ℝ) * σ)) := by
        have := patch_scale_bound (d := d) (NeZero.pos d) (C_P := C_P) (C_R := C_R) (θ := θ)
          (t := t) (e := s') (μ := σ) (Q := Q) hC_P hCR hs'0.le
          (coef_fluct hdR hθ ht.le hs'd.le hθ1) hQ2 hK hM ham ha1 hb1
        simpa only [hRdef, hA₁, mul_assoc] using this
      have hF := hOs.mono_scale hfluct
      have hmeas : Measurable (fun L : Lagrangian d Λ K =>
          patchErr P (R m) (m - a) (boxI d (3 ^ a + 6)) L -
            A₁ * (K + M) * (3 : ℝ) ^ (-((m : ℝ) * γ))) := by
        have := hF.1.add_const (C_P * (boxI d (3 ^ a + 6)).card * (K + R m) *
          (3 : ℝ) ^ (-(((m - a : ℕ) : ℝ) * α_P * ((d : ℝ) - s'))) -
            A₁ * (K + M) * (3 : ℝ) ^ (-((m : ℝ) * γ)))
        convert this using 1
        funext L
        unfold patchErr
        ring
      refine hF.of_le hmeas fun L => ?_
      unfold patchErr
      linarith
    · have hYm : ∀ L, Y m L = 0 := fun L => ite_eq_right hm
      simp only [hYm]
      have hpos : 0 < A₁ * (K + M) * (3 : ℝ) ^ (-((m : ℝ) * γ)) := by positivity
      exact osBound_const_nonpos (by linarith) (by positivity)
  obtain ⟨X, -, hX0, hXos, hXae⟩ := hSE P (A₁ * (K + M)) γ hA₀ Y hYos
  refine ⟨X, hXos.mono_scale ?_, hX0, ?_⟩
  · calc C_S * (A₁ * (K + M)) ≤ C_S * (A₁ * (K + M)) + A₁ * (K + M) :=
        le_add_of_nonneg_right hA₀.le
      _ = (A₁ + C_S * A₁) * (K + M) := by ring
  · filter_upwards [hXae] with L hL m hm
    have := hL m
    simp only [hY, ite_eq_left hm] at this
    refine this.trans ?_
    have h1 : A₁ * (K + M) * (3 : ℝ) ^ (-((m : ℝ) * γ)) ≤
        (A₁ + C_S * A₁) * (K + M) * (3 : ℝ) ^ (-((m : ℝ) * γ)) := by
      have : 0 ≤ C_S * A₁ * (K + M) * (3 : ℝ) ^ (-((m : ℝ) * γ)) := by positivity
      linarith
    linarith

/-! ## The patch scale `ρ = 3^k ε` -/

private theorem rho_le {m a : ℕ} {ε : ℝ} (ham : a ≤ m) (h : ε ≤ (3 : ℝ) ^ (1 - (m : ℝ))) :
    (3 : ℝ) ^ (m - a) * ε ≤ (3 : ℝ) ^ (1 - (a : ℝ)) := by
  have : (3 : ℝ) ^ (m - a) * (3 : ℝ) ^ (1 - (m : ℝ)) = (3 : ℝ) ^ (1 - (a : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num), Nat.cast_sub ham]
    congr 1
    ring
  rw [← this]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- Lower bound for the patch scale `3^{m-a} ε`. -/
private theorem rho_ge {m a : ℕ} {ε : ℝ} (ham : a ≤ m) (h : (3 : ℝ) ^ (-(m : ℝ)) ≤ ε) :
    (3 : ℝ) ^ (-(a : ℝ)) ≤ (3 : ℝ) ^ (m - a) * ε := by
  have : (3 : ℝ) ^ (m - a) * (3 : ℝ) ^ (-(m : ℝ)) = (3 : ℝ) ^ (-(a : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num), Nat.cast_sub ham]
    congr 1
    ring
  rw [← this]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- The square root of a squared-norm integral is the `L²` seminorm. -/
private theorem sqrt_integral_eq_eLpNorm {ν : Measure (Vec d)} {g : Vec d → Vec d}
    (hg : MemLp (fun x => euclideanNorm (g x)) 2 ν) :
    Real.sqrt (∫ x, euclideanSq (g x) ∂ν) =
      (eLpNorm (fun x => euclideanNorm (g x)) 2 ν).toReal := by
  have hI : 0 ≤ ∫ x, ‖euclideanNorm (g x)‖ ^ ((2 : ℝ≥0∞).toReal) ∂ν :=
    integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _
  have hfun : (fun x => euclideanSq (g x)) =
      fun x => ‖euclideanNorm (g x)‖ ^ ((2 : ℝ≥0∞).toReal) := by
    funext x
    rw [ENNReal.toReal_ofNat, Real.norm_of_nonneg (euclideanNorm_nonneg _), Real.rpow_two]
    simp only [euclideanNorm]
    rw [Real.sq_sqrt (euclideanSq_nonneg_of_vec _)]
  rw [hfun, hg.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hI _), Real.sqrt_eq_rpow, ENNReal.toReal_ofNat]
  congr 1
  norm_num

/-- **The `L²` and boundary layer energy of the homogenized solution** (Meyers estimate of
`lemma_11_12_meyers` at the exponent `2 + δ'`, `δ' = min δ δ₀ 1`, and Hölder's inequality with the
boundary layer bound `exists_volume_boundaryLayer_le`):
`‖∇u‖_{L²(U)} ≤ C M` and `‖∇u‖_{L²(U ∩ {dist(·, Uᶜ) ≤ 4r})} ≤ C M r^{δ₂}`,
`δ₂ = δ'/(2(2+δ'))`. -/
private theorem energy_bounds [NeZero d] (hd : 2 ≤ d) {Λ δ : ℝ} (hδ : 0 < δ) (U : Set (Vec d))
    (hU : IsLipschitzDomain U) (hUsub : U ⊆ triadicCube d 0) :
    ∃ C_g δ₂ : ℝ, 0 < C_g ∧ 0 < δ₂ ∧
      ∀ K : ℝ, 1 ≤ K → ∀ P : Measure (Lagrangian d Λ K), LagrangianLawHypotheses P →
      ∀ M : ℝ, 1 ≤ M → ∀ (f : Vec d → ℝ) (F : Vec d → Vec d),
      IsW1p U (ENNReal.ofReal (2 + δ)) f F →
      PDE.eLpMeanNormOn U (ENNReal.ofReal (2 + δ)) (fun x => euclideanNorm (F x)) ≤
        ENNReal.ofReal M →
      ∀ (u : Vec d → ℝ) (g : Vec d → Vec d),
      H01 U (fun x => u x - f x) (fun x => g x - F x) →
      HasWeakDivergence U (fun x => effFlux P (g x)) (fun _ => 0) →
      Real.sqrt (∫ x in U, euclideanSq (g x)) ≤ C_g * M ∧
        ∀ r : ℝ, 0 < r → r ≤ 1 →
          Real.sqrt (∫ x in U ∩ {x | Metric.infDist x Uᶜ ≤ 4 * r}, euclideanSq (g x)) ≤
            C_g * M * r ^ δ₂ := by
  have hUo : IsOpen U := hU.1
  have hU0 : volume U ≠ 0 := (hU.1.measure_pos volume hU.2.1.nonempty).ne'
  have hUb : Bornology.IsBounded U := (isBounded_triadicCube 0).subset hUsub
  have hUt : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have hVU : (volume U).toReal ≤ 1 := by
    have hc : (volume (triadicCube d 0)).toReal = 1 := by
      rw [← measureReal_def, volumeReal_triadicCube]
      simp
    exact (ENNReal.toReal_mono (volume_triadicCube_ne_top d 0) (measure_mono hUsub)).trans hc.le
  have hU1 : volume U ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.le_ofReal_iff_toReal_le hUt zero_le_one).2 hVU
  obtain ⟨δ₀, C_M, hδ₀, hC_M, hmey⟩ := lemma_11_12_meyers (d := d) (Λ := Λ) hd U hU hUb
  obtain ⟨C_L, hC_L, hlay⟩ := exists_volume_boundaryLayer_le hU hUb
  set δ' : ℝ := min δ δ₀ with hδ'
  have hδ'0 : 0 < δ' := lt_min hδ hδ₀
  have hδ'δ : δ' ≤ δ := min_le_left _ _
  have hδ'δ₀ : δ' ≤ δ₀ := min_le_right _ _
  set γ : ℝ := 1 / 2 - 1 / (2 + δ') with hγ
  have hγ0 : 0 < γ := by
    rw [hγ, sub_pos, div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  refine ⟨C_M * (1 + (4 * C_L) ^ γ), γ, by positivity, hγ0, ?_⟩
  intro K hK P hP M hM f F hF hFM u g hu hdiv
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUt
  have hprob : IsProbabilityMeasure (PDE.normalizedVolumeOn U) :=
    PDE.isProbabilityMeasure_normalizedVolumeOn_of_pos_of_lt_top (pos_iff_ne_zero.2 hU0)
      (lt_top_iff_ne_top.2 hUt)
  -- exponents
  have h2δ : ENNReal.ofReal (2 + δ') ≤ ENNReal.ofReal (2 + δ) :=
    ENNReal.ofReal_le_ofReal (by linarith)
  have h22 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (2 + δ') := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hF' : IsW1p U (ENNReal.ofReal (2 + δ')) f F :=
    ⟨hF.1.mono_exponent h2δ, hF.2.1.mono_exponent h2δ, hF.2.2⟩
  have hFL : MemLp F 2 (volume.restrict U) :=
    hF'.2.1.mono_exponent h22
  have hg2 : MemLp g 2 (volume.restrict U) := by
    convert hu.2.1.add hFL using 1
    funext x
    simp
  have hh2 : MemLp (fun x => euclideanNorm (g x)) 2 (volume.restrict U) :=
    memLp_euclideanNorm_of_coord fun i => hg2.eval i
  have hFnorm : PDE.eLpMeanNormOn U (ENNReal.ofReal (2 + δ')) (fun x => euclideanNorm (F x)) ≤
      ENNReal.ofReal M :=
    (eLpNorm_le_eLpNorm_of_exponent_le (μ := PDE.normalizedVolumeOn U) h2δ).trans hFM
  have hgnorm := (hmey K hK P hP δ' hδ'0.le hδ'δ₀ f F hF' u g hu hdiv).trans
    (mul_le_mul' (le_refl (ENNReal.ofReal C_M)) hFnorm)
  rw [← ENNReal.ofReal_mul hC_M.le] at hgnorm
  -- the raw `L^{2+δ'}` norm
  have hraw : eLpNorm (fun x => euclideanNorm (g x)) (ENNReal.ofReal (2 + δ'))
      (volume.restrict U) ≤ ENNReal.ofReal (C_M * M) := by
    refine le_trans ?_ hgnorm
    rw [PDE.eLpMeanNormOn_eq_volume_inv_rpow_mul_eLpNormOn (lt_top_iff_ne_top.2 hUt)]
    refine le_mul_of_one_le_left' ?_
    exact ENNReal.one_le_rpow (ENNReal.one_le_inv.2 hU1)
      (ENNReal.toReal_pos (by rw [one_div]; exact ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top)
        (by rw [one_div]; exact ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 (by linarith)).ne'))
  -- Hölder on a subset
  have KEY : ∀ S : Set (Vec d), S ⊆ U →
      Real.sqrt (∫ x in S, euclideanSq (g x)) ≤ C_M * M * ((volume S).toReal) ^ γ := by
    intro S hSU
    have hν : volume.restrict S ≤ volume.restrict U := Measure.restrict_mono hSU le_rfl
    have hmem2S : MemLp (fun x => euclideanNorm (g x)) 2 (volume.restrict S) := hh2.mono_measure hν
    rw [sqrt_integral_eq_eLpNorm hmem2S]
    have hH := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict S)
      (f := fun x => euclideanNorm (g x)) (p := 2) (q := ENNReal.ofReal (2 + δ')) h22
      hmem2S.aestronglyMeasurable
    have hmono : eLpNorm (fun x => euclideanNorm (g x)) (ENNReal.ofReal (2 + δ'))
        (volume.restrict S) ≤ ENNReal.ofReal (C_M * M) :=
      (eLpNorm_mono_measure _ hν).trans hraw
    have hexp : 1 / (2 : ℝ≥0∞).toReal - 1 / (ENNReal.ofReal (2 + δ')).toReal = γ := by
      rw [ENNReal.toReal_ofReal (by linarith), hγ]
      simp
    rw [hexp, Measure.restrict_apply_univ] at hH
    have hS : volume S ≠ ⊤ := ne_top_of_le_ne_top hUt (measure_mono hSU)
    have hfin : ENNReal.ofReal (C_M * M) * volume S ^ γ ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg hγ0.le hS)
    have h3 := hH.trans (mul_le_mul' hmono le_rfl)
    have h4 := ENNReal.toReal_mono hfin h3
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← ENNReal.toReal_rpow] at h4
    exact h4
  refine ⟨?_, ?_⟩
  · have := KEY U subset_rfl
    refine this.trans ?_
    have h1 : (volume U).toReal ^ γ ≤ 1 :=
      Real.rpow_le_one ENNReal.toReal_nonneg hVU hγ0.le
    have h2 : 0 ≤ C_M * M := by positivity
    calc C_M * M * (volume U).toReal ^ γ ≤ C_M * M * 1 := mul_le_mul_of_nonneg_left h1 h2
      _ ≤ C_M * (1 + (4 * C_L) ^ γ) * M := by
        have : 0 ≤ C_M * ((4 * C_L) ^ γ * M) := by positivity
        nlinarith
  · intro r hr0 hr1
    have hSU : U ∩ {x | Metric.infDist x Uᶜ ≤ 4 * r} ⊆ U := Set.inter_subset_left
    refine (KEY _ hSU).trans ?_
    have hV : (volume (U ∩ {x | Metric.infDist x Uᶜ ≤ 4 * r})).toReal ≤ C_L * (4 * r) :=
      hlay (4 * r) (by positivity)
    have h1 : (volume (U ∩ {x | Metric.infDist x Uᶜ ≤ 4 * r})).toReal ^ γ ≤ (C_L * (4 * r)) ^ γ :=
      Real.rpow_le_rpow ENNReal.toReal_nonneg hV hγ0.le
    have h2 : (C_L * (4 * r)) ^ γ = (4 * C_L) ^ γ * r ^ γ := by
      rw [← Real.mul_rpow (by positivity) hr0.le]
      congr 1
      ring
    rw [h2] at h1
    have h3 : 0 ≤ C_M * M := by positivity
    calc C_M * M * (volume (U ∩ {x | Metric.infDist x Uᶜ ≤ 4 * r})).toReal ^ γ
        ≤ C_M * M * ((4 * C_L) ^ γ * r ^ γ) := mul_le_mul_of_nonneg_left h1 h3
      _ ≤ C_M * (1 + (4 * C_L) ^ γ) * M * r ^ γ := by
        have : 0 ≤ C_M * M * r ^ γ := by positivity
        nlinarith [mul_nonneg this (by positivity : (0 : ℝ) ≤ (4 * C_L) ^ γ)]

/-- **The fixed scale estimate with the patch bookkeeping** (Steps 4–8): the application of
`exists_fixedScale_le` with `r = 3^{-b}`, `k = m - a`, `ρ = 3^k ε ∈ [3^{-a}, 3^{1-a}]`, the slopes
`pₙ = G(ρ n)` (truncated by `0` outside `{r < dist(·, Uᶜ)}`), `I = boxI (3^a)`, the errors `eₙ`
(the negative norm terms of `patchErr`, finite by `exists_osBound_patchError`) and
`Dₙ = Σ_{|h|∞ ≤ 6} μ-deviation(3^k (n + h) + □_k)
  + Σ_{|h|∞ ≤ 2} μ-deviation(3^k (n + h) + □_{k+2})`,
whose sum over `I` is at most `13^d` times the deviation sums of `patchErr` on
`I' = boxI (3^a + 6)`. -/
private theorem fixed_apply [NeZero d] (Λ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : ℝ, 1 ≤ K → ∀ P : Measure (Lagrangian d Λ K),
      LagrangianLawHypotheses P → ∀ (L : Lagrangian d Λ K) (U : Set (Vec d)), IsOpen U →
      U ⊆ triadicCube d 0 → volume U ≠ 0 → ∀ ε : ℝ,
      ∀ (uε u : Vec d → ℝ) (gε g : Vec d → Vec d),
      H01 U (fun x => uε x - u x) (fun x => gε x - g x) → H1 U u g →
      HasWeakDivergence U (fun x => L.flux (gε x) (ε⁻¹ • x)) (fun _ => 0) →
      HasWeakDivergence U (fun x => effFlux P (g x)) (fun _ => 0) →
      ∀ m a b : ℕ, b + 3 ≤ a → a ≤ m → (3 : ℝ) ^ (-(m : ℝ)) ≤ ε → ε ≤ (3 : ℝ) ^ (1 - (m : ℝ)) →
      ∀ R : ℝ, 1 ≤ R → ∀ (G : Vec d → Vec d) (A β : ℝ), 0 ≤ A → 0 ≤ β → β ≤ 1 →
      (∀ᵐ x ∂volume, (3 : ℝ) ^ (-(b : ℝ)) < Metric.infDist x Uᶜ → G x = g x) →
      (∀ x, (3 : ℝ) ^ (-(b : ℝ)) < Metric.infDist x Uᶜ → euclideanNorm (G x) < R) →
      (∀ x y, (3 : ℝ) ^ (-(b : ℝ)) < Metric.infDist x Uᶜ →
        (3 : ℝ) ^ (-(b : ℝ)) < Metric.infDist y Uᶜ →
        euclideanNorm (G x - G y) ≤ A * (euclideanNorm (x - y) / (3 : ℝ) ^ (-(b : ℝ))) ^ β) →
      ∀ Z : ℝ, patchErr P R (m - a) (boxI d (3 ^ a + 6)) L ≤ Z →
      vectorHatNegativeSobolevNorm U (fun x => gε x - g x) +
          vectorHatNegativeSobolevNorm U
            (fun x => L.flux (gε x) (ε⁻¹ • x) - effFlux P (g x)) ≤
        ENNReal.ofReal (C * (volume U).toReal ^ ((-1 : ℝ) / 2) *
          ((K + euclideanNorm (effFlux P 0)) *
              Real.sqrt (volume.real (U ∩ {x | Metric.infDist x Uᶜ ≤ 4 * (3 : ℝ) ^ (-(b : ℝ))})) +
            A * ((3 : ℝ) ^ (m - a) * ε / (3 : ℝ) ^ (-(b : ℝ))) ^ β +
            Real.sqrt (∫ x in U ∩ {x | Metric.infDist x Uᶜ ≤ 4 * (3 : ℝ) ^ (-(b : ℝ))},
              euclideanSq (g x)) +
            Real.sqrt (((3 : ℝ) ^ (m - a) * ε) ^ d * (13 ^ d * ((K + R) * Z))) +
            ((3 : ℝ) ^ (m - a) * ε) ^ ((d : ℝ) / 2 - 1) * Z)) := by
  obtain ⟨C, hC, hfix⟩ := exists_fixedScale_le (d := d) Λ
  refine ⟨C, hC, ?_⟩
  intro K hK P hP L U hUo hUsub hU0 ε uε u gε g hdiff hH1 hdiv₁ hdiv₂ m a b hba ham hε1 hε2 R hR G A
    β hA hβ0 hβ1 hGae hGsup hGhol Z hpatch
  have hε : 0 < ε := lt_of_lt_of_le (by positivity) hε1
  have hR0 : 0 < R := by linarith
  set r : ℝ := (3 : ℝ) ^ (-(b : ℝ)) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by simp)
  set k : ℕ := m - a with hk
  set ρ : ℝ := (3 : ℝ) ^ k * ε with hρ
  have hρ1 : ρ ≤ (3 : ℝ) ^ (1 - (a : ℝ)) := rho_le ham hε2
  have hρ2 : (3 : ℝ) ^ (-(a : ℝ)) ≤ ρ := rho_ge ham hε1
  have hρ4 : 4 * ρ ≤ r := by
    have hba' : (b : ℝ) + 3 ≤ a := by exact_mod_cast hba
    have h1 : (3 : ℝ) ^ (1 - (a : ℝ)) ≤ (3 : ℝ) ^ (-(b : ℝ) - 2) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h2 : (3 : ℝ) ^ (-(b : ℝ) - 2) = r / 9 := by
      rw [Real.rpow_sub (by norm_num), hr]
      norm_num
    linarith
  -- the truncated representative
  set G' : Vec d → Vec d := fun x => if r < Metric.infDist x Uᶜ then G x else 0 with hG'
  have hG'ae : ∀ᵐ x ∂volume, r < Metric.infDist x Uᶜ → G' x = g x := by
    filter_upwards [hGae] with x hx hrx
    simp only [hG', ite_eq_left hrx]
    exact hx hrx
  have hG'hol : ∀ x y, r < Metric.infDist x Uᶜ → r < Metric.infDist y Uᶜ →
      euclideanNorm (G' x - G' y) ≤ A * (euclideanNorm (x - y) / r) ^ β := by
    intro x y hx hy
    simp only [hG', ite_eq_left hx, ite_eq_left hy]
    exact hGhol x y hx hy
  have hG'sup : ∀ x, euclideanNorm (G' x) < R := by
    intro x
    by_cases hx : r < Metric.infDist x Uᶜ
    · simp only [hG', ite_eq_left hx]
      exact hGsup x hx
    · simp only [hG', ite_eq_right hx]
      have : euclideanNorm (0 : Vec d) = 0 := by simp [euclideanNorm, euclideanSq, dot]
      rw [this]
      exact hR0
  -- the index sets and the errors
  set I : Finset (LatticeIndex d) := boxI d (3 ^ a) with hI
  set I' : Finset (LatticeIndex d) := boxI d (3 ^ a + 6) with hI'
  have hII' : I ⊆ I' := by
    intro n hn
    rw [hI, mem_boxI] at hn
    rw [hI', mem_boxI]
    intro i
    have := hn i
    push_cast at this ⊢
    linarith
  set f : ℕ → LatticeIndex d → ℝ := fun j n =>
    muDeviation P R (cubeAt d ((3 ^ k : ℤ) • n) (k + j)) L with hf
  have hf0 : ∀ j n, 0 ≤ f j n := fun j n => muDeviation_nonneg _ _ _ _
  set e : LatticeIndex d → ℝ := fun n => (ENNReal.ofReal (((3 : ℝ) ^ (k + 2))⁻¹) *
    (⨆ p : originBall d R,
      (vectorHatNegativeSobolevNorm (patchCube d k n) (fun x => minG k n L p x - p) +
        vectorHatNegativeSobolevNorm (patchCube d k n)
          (fun x => L.flux (minG k n L p x) x - effFlux P p)))).toReal with he
  set D : LatticeIndex d → ℝ := fun n =>
    ∑ h ∈ boxI d 6, f 0 (n + h) + ∑ h ∈ boxI d 2, f 2 (n + h) with hD
  have he0 : ∀ n, 0 ≤ e n := fun n => ENNReal.toReal_nonneg
  have hD0 : ∀ n, 0 ≤ D n := fun n =>
    add_nonneg (Finset.sum_nonneg fun h _ => hf0 0 _) (Finset.sum_nonneg fun h _ => hf0 2 _)
  -- the hypotheses of the fixed scale estimate
  have hcover : ∀ n : LatticeIndex d, r < Metric.infDist (ρ • latticeShift n) Uᶜ → n ∈ I :=
    fun n hn => mem_boxI_of_interior hUsub hρ2 hr0 hn
  have hehyp : ∀ n ∈ I, ENNReal.ofReal (((3 : ℝ) ^ (k + 2))⁻¹) *
      (vectorHatNegativeSobolevNorm (patchCube d k n)
          (fun y => minG k n L (G' (ρ • latticeShift n)) y - G' (ρ • latticeShift n)) +
        vectorHatNegativeSobolevNorm (patchCube d k n)
          (fun y => L.flux (minG k n L (G' (ρ • latticeShift n)) y) y -
            effFlux P (G' (ρ • latticeShift n)))) ≤ ENNReal.ofReal (e n) := by
    intro n _
    have hp0 : G' (ρ • latticeShift n) ∈ originBall d R := hG'sup _
    calc _ ≤ ENNReal.ofReal (((3 : ℝ) ^ (k + 2))⁻¹) *
          (⨆ p : originBall d R,
            (vectorHatNegativeSobolevNorm (patchCube d k n) (fun x => minG k n L p x - p) +
              vectorHatNegativeSobolevNorm (patchCube d k n)
                (fun x => L.flux (minG k n L p x) x - effFlux P p))) :=
          mul_le_mul' le_rfl (le_iSup (fun p : originBall d R =>
            (vectorHatNegativeSobolevNorm (patchCube d k n) (fun x => minG k n L p x - p) +
              vectorHatNegativeSobolevNorm (patchCube d k n)
                (fun x => L.flux (minG k n L p x) x - effFlux P p))) ⟨_, hp0⟩)
      _ = ENNReal.ofReal (e n) := (ENNReal.ofReal_toReal (patch_term_ne_top hK hP hR k n L)).symm
  have hDhyp : ∀ n ∈ I, ∀ m' : LatticeIndex d, (∀ i, |n i - m' i| ≤ 2) →
      (∀ j : Fin d → Fin (3 ^ 2), |L.mu {x | x - latticeShift ((3 ^ k : ℤ) • m') ∈
        partitionCube k 2 j} (G' (ρ • latticeShift n)) -
          effLagrangian P (G' (ρ • latticeShift n))| ≤ D n) ∧
      |L.mu {x | x - latticeShift ((3 ^ k : ℤ) • m') ∈ triadicCube d (k + 2)}
          (G' (ρ • latticeShift n)) - effLagrangian P (G' (ρ • latticeShift n))| ≤ D n := by
    intro n _ m' hm'
    have hp0 : G' (ρ • latticeShift n) ∈ originBall d R := hG'sup _
    refine ⟨fun j => ?_, ?_⟩
    · rw [partition_cell_eq]
      refine (abs_mu_le_muDev hK hP L _ k hp0).trans ?_
      have hmem : (m' + (fun i => ((j i : ℕ) : ℤ) - 4)) - n ∈ boxI d 6 := by
        rw [mem_boxI]
        intro i
        have h1 := hm' i
        have h2 : ((j i : ℕ) : ℤ) ≤ 8 := by
          have : (j i : ℕ) < 9 := by simp
          omega
        have h3 : 0 ≤ ((j i : ℕ) : ℤ) := Nat.cast_nonneg _
        simp only [Pi.add_apply, Pi.sub_apply]
        rw [abs_le] at h1 ⊢
        push_cast
        constructor <;> linarith [h1.1, h1.2]
      have h1 := Finset.single_le_sum (f := fun h => f 0 (n + h)) (fun h _ => hf0 0 _) hmem
      have e1 : n + ((m' + (fun i => ((j i : ℕ) : ℤ) - 4)) - n) =
          m' + (fun i => ((j i : ℕ) : ℤ) - 4) := by abel
      simp only [e1] at h1
      have h2 : 0 ≤ ∑ h ∈ boxI d 2, f 2 (n + h) := Finset.sum_nonneg fun h _ => hf0 2 _
      calc _ ≤ f 0 (m' + (fun i => ((j i : ℕ) : ℤ) - 4)) := le_rfl
        _ ≤ D n := by simp only [hD]; linarith
    · refine (abs_mu_le_muDev hK hP L ((3 ^ k : ℤ) • m') (k + 2) hp0).trans ?_
      have hmem : m' - n ∈ boxI d 2 := by
        rw [mem_boxI]
        intro i
        have h1 := hm' i
        simp only [Pi.sub_apply]
        rw [abs_le] at h1 ⊢
        push_cast
        constructor <;> linarith [h1.1, h1.2]
      have h1 := Finset.single_le_sum (f := fun h => f 2 (n + h)) (fun h _ => hf0 2 _) hmem
      have e1 : n + (m' - n) = m' := by abel
      simp only [e1] at h1
      have h2 : 0 ≤ ∑ h ∈ boxI d 6, f 0 (n + h) := Finset.sum_nonneg fun h _ => hf0 0 _
      calc _ ≤ f 2 m' := le_rfl
        _ ≤ D n := by simp only [hD]; linarith
  have hmain := hfix K hK P hP L U hUo hUsub hU0 ε hε uε u gε g hdiff hH1 hdiv₁ hdiv₂ k r hρ4 hr1 G'
    A β hA hβ0 hβ1 hG'ae hG'hol (fun n p => minV k n L p) (fun n p => minG k n L p)
    (fun n p => isMinimizer_minG L k n p) I e D hcover (fun n _ => ⟨he0 n, hD0 n⟩) hehyp hDhyp
  -- the sums of the errors
  have hpe : patchErr P R k I' L = (K + R)⁻¹ * (∑ j ∈ Finset.range 3, ∑ n ∈ I', f j n) +
      ∑ n ∈ I', e n := rfl
  have hSe0 : 0 ≤ ∑ n ∈ I', e n := Finset.sum_nonneg fun n _ => he0 n
  have hSD0 : 0 ≤ ∑ j ∈ Finset.range 3, ∑ n ∈ I', f j n :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun n _ => hf0 j n
  have hKR : 0 < K + R := by linarith
  have hSe : ∑ n ∈ I, e n ≤ Z := by
    have h1 : ∑ n ∈ I, e n ≤ ∑ n ∈ I', e n :=
      Finset.sum_le_sum_of_subset_of_nonneg hII' fun n _ _ => he0 n
    have h2 : 0 ≤ (K + R)⁻¹ * (∑ j ∈ Finset.range 3, ∑ n ∈ I', f j n) :=
      mul_nonneg (inv_nonneg.2 hKR.le) hSD0
    rw [hpe] at hpatch
    linarith
  have hSD : ∑ j ∈ Finset.range 3, ∑ n ∈ I', f j n ≤ (K + R) * Z := by
    have h2 : (K + R)⁻¹ * (∑ j ∈ Finset.range 3, ∑ n ∈ I', f j n) ≤ Z := by
      rw [hpe] at hpatch
      linarith
    rw [inv_mul_le_iff₀ hKR] at h2
    exact h2
  have hsumD : ∑ n ∈ I, D n ≤ 13 ^ d * ((K + R) * Z) := by
    have hs6 := sum_nbhd_le (d := d) (N := 3 ^ a) (r := 6) (f := f 0) (hf0 0)
    have hs2 := sum_nbhd_le (d := d) (N := 3 ^ a) (r := 2) (f := f 2) (hf0 2)
    have hsub2 : boxI d (3 ^ a + 2) ⊆ I' := by
      intro n hn
      rw [mem_boxI] at hn
      rw [hI', mem_boxI]
      intro i
      have := hn i
      push_cast at this ⊢
      linarith
    have hs2' : ∑ x ∈ boxI d (3 ^ a + 2), f 2 x ≤ ∑ x ∈ I', f 2 x :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun n _ _ => hf0 2 n
    have hc6 : (((2 * 6 + 1) ^ d : ℕ) : ℝ) = 13 ^ d := by norm_num
    have hc2 : (((2 * 2 + 1) ^ d : ℕ) : ℝ) ≤ 13 ^ d := by
      push_cast
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) d
    have hsum_split : ∑ n ∈ I, D n = ∑ n ∈ I, ∑ h ∈ boxI d 6, f 0 (n + h) +
        ∑ n ∈ I, ∑ h ∈ boxI d 2, f 2 (n + h) := by
      simp only [hD, Finset.sum_add_distrib]
    have hr3 : ∑ j ∈ Finset.range 3, ∑ n ∈ I', f j n =
        ∑ n ∈ I', f 0 n + ∑ n ∈ I', f 1 n + ∑ n ∈ I', f 2 n := by
      simp [Finset.sum_range_succ]
    have h1 : 0 ≤ ∑ n ∈ I', f 1 n := Finset.sum_nonneg fun n _ => hf0 1 n
    have h0 : 0 ≤ ∑ n ∈ I', f 0 n := Finset.sum_nonneg fun n _ => hf0 0 n
    have h2 : 0 ≤ ∑ n ∈ I', f 2 n := Finset.sum_nonneg fun n _ => hf0 2 n
    have hmul2 : (((2 * 2 + 1) ^ d : ℕ) : ℝ) * ∑ x ∈ boxI d (3 ^ a + 2), f 2 x ≤
        13 ^ d * ∑ x ∈ I', f 2 x :=
      mul_le_mul hc2 hs2' (Finset.sum_nonneg fun n _ => hf0 2 n) (by positivity)
    have hpos : (0 : ℝ) ≤ 13 ^ d := by positivity
    have hmul3 : 13 ^ d * (∑ n ∈ I', f 0 n + ∑ n ∈ I', f 1 n + ∑ n ∈ I', f 2 n) ≤
        13 ^ d * ((K + R) * Z) := by
      rw [← hr3]
      exact mul_le_mul_of_nonneg_left hSD hpos
    have hm1 : 13 ^ d * ∑ n ∈ I', f 1 n ≥ 0 := by positivity
    rw [hc6] at hs6
    nlinarith
  refine hmain.trans (ENNReal.ofReal_le_ofReal ?_)
  have hρ0 : 0 ≤ ρ := by positivity
  have hU1 : 0 ≤ C * (volume U).toReal ^ ((-1 : ℝ) / 2) := by positivity
  refine mul_le_mul_of_nonneg_left ?_ hU1
  refine add_le_add (add_le_add le_rfl (Real.sqrt_le_sqrt ?_)) ?_
  · exact mul_le_mul_of_nonneg_left hsumD (by positivity)
  · exact mul_le_mul_of_nonneg_left hSe (by positivity)

/-- Square-root bound for the volume of the boundary layer. -/
private theorem sqrt_layer_le {V C_L : ℝ} {b : ℕ} (hC : 0 ≤ C_L)
    (hV : V ≤ C_L * (4 * (3 : ℝ) ^ (-(b : ℝ)))) :
    Real.sqrt V ≤ Real.sqrt (4 * C_L) * (3 : ℝ) ^ (-(b : ℝ) / 2) := by
  have h1 : Real.sqrt V ≤ Real.sqrt (4 * C_L * (3 : ℝ) ^ (-(b : ℝ))) :=
    Real.sqrt_le_sqrt (by nlinarith)
  rw [Real.sqrt_mul (by positivity)] at h1
  have h2 : Real.sqrt ((3 : ℝ) ^ (-(b : ℝ))) = (3 : ℝ) ^ (-(b : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  rwa [h2] at h1

/-- Bound for the Hölder quotient `(ρ / r)^β` with `r = 3^{-b}`. -/
private theorem rho_over_r_le {ρ : ℝ} {a b : ℕ} {β : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ : ρ ≤ (3 : ℝ) ^ (1 - (a : ℝ)))
    (hβ : 0 ≤ β) :
    (ρ / (3 : ℝ) ^ (-(b : ℝ))) ^ β ≤ (3 : ℝ) ^ (-(β * ((a : ℝ) - b - 1))) := by
  have h1 : ρ / (3 : ℝ) ^ (-(b : ℝ)) ≤ (3 : ℝ) ^ (1 - (a : ℝ) + b) := by
    rw [div_le_iff₀ (by positivity), ← Real.rpow_add (by norm_num)]
    calc ρ ≤ (3 : ℝ) ^ (1 - (a : ℝ)) := hρ
      _ = _ := by congr 1; ring
  refine (Real.rpow_le_rpow (by positivity) h1 hβ).trans_eq ?_
  rw [← Real.rpow_mul (by norm_num)]
  congr 1
  ring

/-- Identity `(3^{-b})^{-d/2} = 3^{d b / 2}`. -/
private theorem rpow_neg_half_eq (b d : ℕ) :
    ((3 : ℝ) ^ (-(b : ℝ))) ^ (-(d : ℝ) / 2) = (3 : ℝ) ^ ((d : ℝ) * b / 2) := by
  rw [← Real.rpow_mul (by norm_num)]
  congr 1
  ring

/-- Volume-factor bound `ρ^d (K + C_R 3^{d b/2} M) ≤ 3^d C_R (K + M)`. -/
private theorem rho_pow_bound {d : ℕ} {ρ C_R K M : ℝ} {a b : ℕ} (hρ0 : 0 ≤ ρ)
    (hρ : ρ ≤ (3 : ℝ) ^ (1 - (a : ℝ))) (hba : b ≤ a) (hCR : 1 ≤ C_R) (hK : 1 ≤ K) (hM : 1 ≤ M) :
    ρ ^ d * (K + C_R * (3 : ℝ) ^ ((d : ℝ) * b / 2) * M) ≤ 3 ^ d * C_R * (K + M) := by
  have hdR : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h3b : (1 : ℝ) ≤ (3 : ℝ) ^ ((d : ℝ) * b / 2) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have hKR : K + C_R * (3 : ℝ) ^ ((d : ℝ) * b / 2) * M ≤
      C_R * (3 : ℝ) ^ ((d : ℝ) * b / 2) * (K + M) := by
    have : 1 ≤ C_R * (3 : ℝ) ^ ((d : ℝ) * b / 2) := by nlinarith
    nlinarith
  have h1 : ρ ^ d ≤ (3 : ℝ) ^ ((d : ℝ) * (1 - a)) := by
    calc ρ ^ d ≤ ((3 : ℝ) ^ (1 - (a : ℝ))) ^ d := pow_le_pow_left₀ hρ0 hρ d
      _ = _ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        congr 1
        ring
  have hba' : (b : ℝ) ≤ a := by exact_mod_cast hba
  have h2 : (3 : ℝ) ^ ((d : ℝ) * (1 - a)) * (3 : ℝ) ^ ((d : ℝ) * b / 2) ≤ 3 ^ d := by
    rw [← Real.rpow_add (by norm_num)]
    calc (3 : ℝ) ^ ((d : ℝ) * (1 - a) + (d : ℝ) * b / 2) ≤ (3 : ℝ) ^ (d : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
      _ = 3 ^ d := Real.rpow_natCast _ _
  have hS : 0 ≤ K + M := by linarith
  calc ρ ^ d * (K + C_R * (3 : ℝ) ^ ((d : ℝ) * b / 2) * M)
      ≤ (3 : ℝ) ^ ((d : ℝ) * (1 - a)) * (C_R * (3 : ℝ) ^ ((d : ℝ) * b / 2) * (K + M)) :=
        mul_le_mul h1 hKR
          (by linarith [show 0 < C_R * (3 : ℝ) ^ ((d : ℝ) * b / 2) * M by positivity])
          (by positivity)
    _ = ((3 : ℝ) ^ ((d : ℝ) * (1 - a)) * (3 : ℝ) ^ ((d : ℝ) * b / 2)) * (C_R * (K + M)) := by ring
    _ ≤ 3 ^ d * (C_R * (K + M)) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = _ := by ring

/-! ## The deterministic scale estimate -/

private theorem sum_terms {Ta Tb Tc Td Te c₁ c₂ c₃ c₄ S₁ S₂ S₃ y Z : ℝ} (hc₁ : 0 ≤ c₁)
    (hc₂ : 0 ≤ c₂)
    (hc₃ : 0 ≤ c₃) (hc₄ : 0 ≤ c₄) (hS₁ : 0 ≤ S₁) (hS₂ : 0 ≤ S₂) (hS₃ : 0 ≤ S₃) (hy : 0 ≤ y)
    (hZ : 0 ≤ Z) (hTa : Ta ≤ c₁ * S₁) (hTb : Tb ≤ c₂ * S₂) (hTc : Tc ≤ c₃ * S₃)
    (hTd : Td ≤ c₄ * y) (hTe : Te ≤ Z) :
    Ta + Tb + Tc + Td + Te ≤ (c₁ + c₂ + c₃ + c₄ + 1) * ((S₁ + S₂ + S₃) + Z + y) := by
  have a1 := mul_nonneg (by linarith : 0 ≤ c₂ + c₃ + c₄ + 1) hS₁
  have a2 := mul_nonneg (by linarith : 0 ≤ c₁ + c₃ + c₄ + 1) hS₂
  have a3 := mul_nonneg (by linarith : 0 ≤ c₁ + c₂ + c₄ + 1) hS₃
  have a4 := mul_nonneg (by linarith : 0 ≤ c₁ + c₂ + c₃ + c₄) hZ
  have a5 := mul_nonneg (by linarith : 0 ≤ c₁ + c₂ + c₃ + 1) hy
  nlinarith

/-- **The estimate at the scale `3^{-m}`** (Steps 4–8 of the proof of Theorem 11.10).
It is the application of `exists_fixedScale_le` with
`r = 3^{-b}`, `k = m - a`, `ρ = 3^k ε ∈ [3^{-a}, 3^{1-a}]`, the interior gradient bound for the
representative `G` of `∇u` (truncated by zero outside `{r < dist(·, Uᶜ)}`), the Meyers estimates
(`lemma_11_12_meyers`) for `‖∇u‖_{L²(U)} ≤ C M`, the boundary layer bound of `∇u`
(Hölder's inequality, `exists_volume_boundaryLayer_le`), and the patch bookkeeping. -/
private theorem scale_estimate [NeZero d] (hd : 2 ≤ d) {Λ δ : ℝ} (hδ : 0 < δ)
    (U : Set (Vec d)) (hU : IsLipschitzDomain U) (hUsub : U ⊆ triadicCube d 0) :
    ∃ β δ₂ C_R C_D : ℝ, 0 < β ∧ β ≤ 1 ∧ 0 < δ₂ ∧ 1 ≤ C_R ∧ 0 < C_D ∧
      ∀ K : ℝ, 1 ≤ K → ∀ P : Measure (Lagrangian d Λ K), LagrangianLawHypotheses P →
      ∀ M : ℝ, 1 ≤ M → ∀ m a b : ℕ, b + 3 ≤ a → a ≤ m →
      ∀ (L : Lagrangian d Λ K) (ε : ℝ), (3 : ℝ) ^ (-(m : ℝ)) ≤ ε → ε ≤ (3 : ℝ) ^ (1 - (m : ℝ)) →
      ∀ (f : Vec d → ℝ) (F : Vec d → Vec d), IsW1p U (ENNReal.ofReal (2 + δ)) f F →
      PDE.eLpMeanNormOn U (ENNReal.ofReal (2 + δ)) (fun x => euclideanNorm (F x)) ≤
        ENNReal.ofReal M →
      ∀ (uε u : Vec d → ℝ) (gε g : Vec d → Vec d),
      H01 U (fun x => uε x - f x) (fun x => gε x - F x) →
      HasWeakDivergence U (fun x => L.flux (gε x) (ε⁻¹ • x)) (fun _ => 0) →
      H01 U (fun x => u x - f x) (fun x => g x - F x) →
      HasWeakDivergence U (fun x => effFlux P (g x)) (fun _ => 0) →
      ∀ Z : ℝ, 0 ≤ Z →
        patchErr P (C_R * (3 : ℝ) ^ ((d : ℝ) * b / 2) * M) (m - a) (boxI d (3 ^ a + 6)) L ≤ Z →
        vectorHatNegativeSobolevNorm U (fun x => gε x - g x) +
            vectorHatNegativeSobolevNorm U
              (fun x => L.flux (gε x) (ε⁻¹ • x) - effFlux P (g x)) ≤
          ENNReal.ofReal (C_D * ((K + M) * ((3 : ℝ) ^ (-(b : ℝ) / 2) +
            (3 : ℝ) ^ ((d : ℝ) * b / 2 - β * ((a : ℝ) - b - 1)) +
            (3 : ℝ) ^ (-((b : ℝ) * δ₂))) + Z + Real.sqrt ((K + M) * Z))) := by
  have hd0 : 0 < d := by omega
  have hUo : IsOpen U := hU.1
  have hU0 : volume U ≠ 0 := (hU.1.measure_pos volume hU.2.1.nonempty).ne'
  have hUb : Bornology.IsBounded U := (isBounded_triadicCube 0).subset hUsub
  obtain ⟨C_F, hC_F, hfix⟩ := fixed_apply (d := d) Λ
  obtain ⟨β, C_I, hβ0, hβ1, hC_I, hint⟩ := exists_interior_gradient_bound hd Λ
  obtain ⟨C_g, δ₂, hC_g, hδ₂, hen⟩ := energy_bounds hd hδ U hU hUsub
  obtain ⟨C_L, hC_L, hlay⟩ := exists_volume_boundaryLayer_le hU hUb
  set C_R : ℝ := 2 * C_I * C_g + 1 with hCRdef
  have hCR : 1 ≤ C_R := by have : 0 < C_I * C_g := by positivity
                           linarith
  have hΦ : 0 < C_F * (volume U).toReal ^ ((-1 : ℝ) / 2) := by
    have : 0 < (volume U).toReal := ENNReal.toReal_pos hU0 hUb.measure_lt_top.ne
    positivity
  set Φ : ℝ := C_F * (volume U).toReal ^ ((-1 : ℝ) / 2) with hΦdef
  set c₁ : ℝ := (1 + 2 * Λ ^ 2) * Real.sqrt (4 * C_L) with hc₁
  set c₂ : ℝ := C_I * C_g with hc₂
  set c₃ : ℝ := C_g with hc₃
  set c₄ : ℝ := Real.sqrt (13 ^ d * (3 ^ d * C_R)) with hc₄
  have hc₁0 : 0 < c₁ := by
    have : 0 < Real.sqrt (4 * C_L) := Real.sqrt_pos.2 (by positivity)
    positivity
  have hc₄0 : 0 < c₄ := Real.sqrt_pos.2 (by positivity)
  have hc₂pos : 0 < c₂ := mul_pos hC_I hC_g
  refine ⟨β, δ₂, C_R, Φ * (c₁ + c₂ + c₃ + c₄ + 1), hβ0, hβ1, hδ₂, hCR, by positivity, ?_⟩
  intro K hK P hP M hM m a b hba ham L ε hε1 hε2 f F hF hFM uε u gε g h1 h2 h3 h4 Z hZ0 hpatch
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUb.measure_lt_top.ne
  have hε : 0 < ε := lt_of_lt_of_le (by positivity) hε1
  -- the Sobolev data
  have h2le : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (2 + δ) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hFL : MemLp F 2 (volume.restrict U) := hF.2.1.mono_exponent h2le
  have hfL : MemLp f 2 (volume.restrict U) := hF.1.mono_exponent h2le
  have hH1f : H1 U f F := ⟨hfL, hFL, hF.2.2⟩
  have hH1 : H1 U u g := by
    have := (h3.h1).add hH1f
    have e1 : (fun x => (u x - f x) + f x) = u := by funext x; ring
    have e2 : (fun x => (g x - F x) + F x) = g := by funext x; simp
    rwa [e1, e2] at this
  have hdiff : H01 U (fun x => uε x - u x) (fun x => gε x - g x) :=
    (h1.sub h3).congr (fun x => by ring) (fun x => by ring)
  -- the energy bounds
  obtain ⟨hN, hlayer⟩ := hen K hK P hP M hM f F hF hFM u g h3 h4
  have hr0 : 0 < (3 : ℝ) ^ (-(b : ℝ)) := by positivity
  have hr1 : (3 : ℝ) ^ (-(b : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by simp)
  -- the interior gradient bound
  obtain ⟨G, hGae, hGsup, hGhol⟩ := hint K hK P hP U u g hH1 h4 _ hr0
  set N : ℝ := Real.sqrt (∫ y in U, euclideanSq (g y)) with hNdef
  have hN0 : 0 ≤ N := Real.sqrt_nonneg _
  have hAH : C_I * ((3 : ℝ) ^ (-(b : ℝ))) ^ (-(d : ℝ) / 2) * N ≤
      C_I * C_g * ((3 : ℝ) ^ ((d : ℝ) * b / 2) * M) := by
    rw [rpow_neg_half_eq]
    have : (0 : ℝ) ≤ (3 : ℝ) ^ ((d : ℝ) * b / 2) := by positivity
    calc C_I * (3 : ℝ) ^ ((d : ℝ) * b / 2) * N ≤ C_I * (3 : ℝ) ^ ((d : ℝ) * b / 2) * (C_g * M) :=
          mul_le_mul_of_nonneg_left hN (by positivity)
      _ = _ := by ring
  have h3b : (1 : ℝ) ≤ (3 : ℝ) ^ ((d : ℝ) * b / 2) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have hRge : 1 ≤ C_R * (3 : ℝ) ^ ((d : ℝ) * b / 2) * M := by
    have : 1 ≤ C_R * (3 : ℝ) ^ ((d : ℝ) * b / 2) := by nlinarith
    nlinarith
  have hGR : ∀ x, (3 : ℝ) ^ (-(b : ℝ)) < Metric.infDist x Uᶜ →
      euclideanNorm (G x) < C_R * (3 : ℝ) ^ ((d : ℝ) * b / 2) * M := by
    intro x hx
    refine lt_of_le_of_lt ((hGsup x hx).trans hAH) ?_
    have : 0 < C_I * C_g * ((3 : ℝ) ^ ((d : ℝ) * b / 2) * M) := by positivity
    have e : C_R * (3 : ℝ) ^ ((d : ℝ) * b / 2) * M =
        2 * (C_I * C_g * ((3 : ℝ) ^ ((d : ℝ) * b / 2) * M)) + (3 : ℝ) ^ ((d : ℝ) * b / 2) * M := by
      rw [hCRdef]; ring
    have h5 : 0 < (3 : ℝ) ^ ((d : ℝ) * b / 2) * M := by positivity
    linarith
  have hmain := hfix K hK P hP L U hUo hUsub hU0 ε uε u gε g hdiff hH1 h2 h4 m a b hba ham hε1 hε2
    (C_R * (3 : ℝ) ^ ((d : ℝ) * b / 2) * M) hRge G
    (C_I * ((3 : ℝ) ^ (-(b : ℝ))) ^ (-(d : ℝ) / 2) * N) β (by positivity) hβ0.le hβ1 hGae hGR
    hGhol Z hpatch
  refine hmain.trans (ENNReal.ofReal_le_ofReal ?_)
  -- the bounds of the five terms
  set ρ : ℝ := (3 : ℝ) ^ (m - a) * ε with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ ≤ (3 : ℝ) ^ (1 - (a : ℝ)) := rho_le ham hε2
  have hρ2 : ρ ≤ 1 := by
    refine hρ1.trans (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) ?_)
    have : (1 : ℝ) ≤ a := by exact_mod_cast (by omega : 1 ≤ a)
    linarith
  have hS : 0 < K + M := by linarith
  have hx₁ : 0 ≤ (3 : ℝ) ^ (-(b : ℝ) / 2) := by positivity
  have hx₂ : 0 ≤ (3 : ℝ) ^ ((d : ℝ) * b / 2 - β * ((a : ℝ) - b - 1)) := by positivity
  have hx₃ : 0 ≤ (3 : ℝ) ^ (-((b : ℝ) * δ₂)) := by positivity
  -- T_a
  have hTa : (K + euclideanNorm (effFlux P 0)) *
      Real.sqrt (volume.real (U ∩ {x | Metric.infDist x Uᶜ ≤ 4 * (3 : ℝ) ^ (-(b : ℝ))})) ≤
      c₁ * ((K + M) * (3 : ℝ) ^ (-(b : ℝ) / 2)) := by
    have hD := euclideanNorm_gradient_effLagrangian_le (d := d) (P := P) hK hP (0 : Vec d)
    have hD0 : euclideanNorm (effFlux P 0) ≤ 2 * Λ ^ 2 * K := by
      change euclideanNorm (gradient (effLagrangian P) 0) ≤ _
      have : euclideanNorm (0 : Vec d) = 0 := by simp [euclideanNorm, euclideanSq, dot]
      rw [this] at hD
      linarith
    have hV := hlay (4 * (3 : ℝ) ^ (-(b : ℝ))) (by positivity)
    have hsq := sqrt_layer_le (b := b) hC_L.le
      (V := volume.real (U ∩ {x | Metric.infDist x Uᶜ ≤ 4 * (3 : ℝ) ^ (-(b : ℝ))})) hV
    have hK2 : K + euclideanNorm (effFlux P 0) ≤ (1 + 2 * Λ ^ 2) * (K + M) := by
      have := mul_nonneg (sq_nonneg Λ) (by linarith : (0 : ℝ) ≤ M)
      linarith
    calc _ ≤ ((1 + 2 * Λ ^ 2) * (K + M)) * (Real.sqrt (4 * C_L) * (3 : ℝ) ^ (-(b : ℝ) / 2)) :=
          mul_le_mul hK2 hsq (Real.sqrt_nonneg _) (by positivity)
      _ = _ := by rw [hc₁]; ring
  -- T_b
  have hTb : C_I * ((3 : ℝ) ^ (-(b : ℝ))) ^ (-(d : ℝ) / 2) * N * (ρ / (3 : ℝ) ^ (-(b : ℝ))) ^ β ≤
      c₂ * ((K + M) * (3 : ℝ) ^ ((d : ℝ) * b / 2 - β * ((a : ℝ) - b - 1))) := by
    have h5 := rho_over_r_le (b := b) hρ0 hρ1 hβ0.le
    have e : (3 : ℝ) ^ ((d : ℝ) * b / 2 - β * ((a : ℝ) - b - 1)) =
        (3 : ℝ) ^ ((d : ℝ) * b / 2) * (3 : ℝ) ^ (-(β * ((a : ℝ) - b - 1))) := by
      rw [← Real.rpow_add (by norm_num)]; congr 1
    rw [e]
    have hMS : M ≤ K + M := by linarith
    calc _ ≤ (C_I * C_g * ((3 : ℝ) ^ ((d : ℝ) * b / 2) * M)) *
            (3 : ℝ) ^ (-(β * ((a : ℝ) - b - 1))) :=
          mul_le_mul hAH h5 (by positivity) (by positivity)
      _ = c₂ * (((3 : ℝ) ^ ((d : ℝ) * b / 2) * (3 : ℝ) ^ (-(β * ((a : ℝ) - b - 1)))) * M) := by
          rw [hc₂]; ring
      _ ≤ c₂ * (((3 : ℝ) ^ ((d : ℝ) * b / 2) * (3 : ℝ) ^ (-(β * ((a : ℝ) - b - 1)))) * (K + M)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMS (by positivity)) (by positivity)
      _ = _ := by ring
  -- T_c
  have hTc : Real.sqrt (∫ x in U ∩ {x | Metric.infDist x Uᶜ ≤ 4 * (3 : ℝ) ^ (-(b : ℝ))},
      euclideanSq (g x)) ≤ c₃ * ((K + M) * (3 : ℝ) ^ (-((b : ℝ) * δ₂))) := by
    have := hlayer _ hr0 hr1
    have e : ((3 : ℝ) ^ (-(b : ℝ))) ^ δ₂ = (3 : ℝ) ^ (-((b : ℝ) * δ₂)) := by
      rw [← Real.rpow_mul (by norm_num)]; congr 1; ring
    rw [e] at this
    refine this.trans ?_
    rw [hc₃]
    have : C_g * M * (3 : ℝ) ^ (-((b : ℝ) * δ₂)) ≤
        C_g * ((K + M) * (3 : ℝ) ^ (-((b : ℝ) * δ₂))) := by
      calc C_g * M * (3 : ℝ) ^ (-((b : ℝ) * δ₂)) =
          C_g * (M * (3 : ℝ) ^ (-((b : ℝ) * δ₂))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hx₃) hC_g.le
    exact this
  -- T_d
  have hTd : Real.sqrt (ρ ^ d * (13 ^ d * ((K + C_R * (3 : ℝ) ^ ((d : ℝ) * b / 2) * M) * Z))) ≤
      c₄ * Real.sqrt ((K + M) * Z) := by
    have h7 := rho_pow_bound (d := d) hρ0 hρ1 (by omega : b ≤ a) hCR hK hM
    rw [hc₄, ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    calc ρ ^ d * (13 ^ d * ((K + C_R * (3 : ℝ) ^ ((d : ℝ) * b / 2) * M) * Z))
        = 13 ^ d * ((ρ ^ d * (K + C_R * (3 : ℝ) ^ ((d : ℝ) * b / 2) * M)) * Z) := by ring
      _ ≤ 13 ^ d * ((3 ^ d * C_R * (K + M)) * Z) := by gcongr
      _ = _ := by ring
  -- T_e
  have hTe : ρ ^ ((d : ℝ) / 2 - 1) * Z ≤ Z := by
    have : ρ ^ ((d : ℝ) / 2 - 1) ≤ 1 := by
      refine Real.rpow_le_one hρ0 hρ2 ?_
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    nlinarith
  -- the sum
  have hy : 0 ≤ Real.sqrt ((K + M) * Z) := Real.sqrt_nonneg _
  have hfin := sum_terms (hc₁0.le) (hc₂pos.le) (hC_g.le) (hc₄0.le) (mul_nonneg hS.le hx₁)
    (mul_nonneg hS.le hx₂) (mul_nonneg hS.le hx₃) hy hZ0 hTa hTb hTc hTd hTe
  calc _ ≤ Φ * ((c₁ + c₂ + c₃ + c₄ + 1) * ((((K + M) * (3 : ℝ) ^ (-(b : ℝ) / 2)) +
        ((K + M) * (3 : ℝ) ^ ((d : ℝ) * b / 2 - β * ((a : ℝ) - b - 1))) +
        ((K + M) * (3 : ℝ) ^ (-((b : ℝ) * δ₂)))) + Z + Real.sqrt ((K + M) * Z))) :=
        mul_le_mul_of_nonneg_left hfin hΦ.le
    _ = _ := by ring

/-! ## Theorem 11.10 -/

/-- **Theorem 11.10**, (11.67)-(11.69): let `δ > 0`.  For every bounded Lipschitz domain
`U ⊆ □_0` there is `α(δ, U, d, Λ) > 0` such that, for every `s ∈ (0, d)`, there is
`C(δ, U, s, d, Λ) < ∞` such that, for every `K ∈ [1, ∞)`, every law `P` satisfying the standing
assumptions and every
`M ∈ [1, ∞)`, there is a random variable `X_s : Ω → [0, ∞)` with `X_s ≤ O_1(C (K + M))` such that
for every `ε ∈ (0, ½]`, `f ∈ W^{1,2+δ}(U)` with `‖∇f‖_{L̲^{2+δ}(U)} ≤ M` and solutions
`u^ε, u ∈ f + H¹₀(U)` of the Dirichlet problems (11.68),
`‖∇u^ε - ∇u‖_{Ĥ⁻¹(U)} + ‖D_p L(∇u^ε, ·/ε) - D L̄(∇u)‖_{Ĥ⁻¹(U)}
  ≤ C (K + M) ε^{α(d-s)} + X_s ε^s`.

Departures and interpretations:
* `2 ≤ d` is the book's standing assumption.  `1 < Λ` is not assumed (`Λ < 1` makes `Ω` empty and
  the statement holds trivially; `theorem_11_4` has the same convention).
* "`U ⊆ 0`" in the OCR text is read `U ⊆ □_0 = (-½, ½)^d` (`triadicCube d 0`), as in
  `theorem_2_18`; boundedness of `U` is then automatic and not repeated.  "Domain" is
  `IsLipschitzDomain` (open, connected, Lipschitz charts), the book's definition B.1.
* The estimate holds for almost every `L` (the book's `X_s` is a function on all of `Ω`), as in
  `theorem_2_18`; the random variable `X_s` is chosen before `ε, f, u^ε, u` and is real valued,
  nonnegative.
* The book prints `H⁻¹(U)`; as in `theorem_2_18` and `proposition_1_10` this is read as the
  normalized `Ĥ⁻¹(U)` norm (dual of `H¹(U)`), which dominates the `H⁻¹(U)` norm (0.32), so this
  statement implies the literal one.  The vector norm is the sum of the component norms.  The
  stochastic bound `O_1` is real, the left side `ℝ≥0∞`-valued (so finiteness is part of the
  conclusion).
* The `L̲^{2+δ}` norm of `∇f` is the normalized one (`PDE.eLpMeanNormOn`), as in `theorem_2_18`.
* `u^ε` solves `-∇·D_p L(∇u^ε, ·/ε) = 0` weakly in `U` (spatial test functions), `u` solves
  `-∇·D L̄(∇u) = 0` weakly, both with `u^ε - f, u - f ∈ H¹₀(U)`; `D L̄ = effFlux P`.

Order of quantifiers.  The book prints `α(δ, d, Λ)`, but its proof (Step 3, the term
`(3^{-m})^{δ/(2+δ)}` after the reduction `δ ≤ δ₀(U, d, Λ)`) only gives `α(δ ∧ δ₀(U), d, Λ)`, and
`δ₀(U)` is the Meyers exponent of `U`.  So `α` is chosen after `U` (and before `s`), as
`theorem_2_18`
does for `β`.  This is what Proposition 11.14 needs: it applies the theorem to the single domain
`U = B_{1/2}`. -/
theorem theorem_11_10 (hd : 2 ≤ d) {Λ : ℝ} {δ : ℝ} (hδ : 0 < δ) :
    ∀ U : Set (Vec d), IsLipschitzDomain U → U ⊆ triadicCube d 0 →
      ∃ α : ℝ, 0 < α ∧ ∀ s : ℝ, 0 < s → s < d → ∃ C : ℝ, 0 < C ∧
      ∀ K : ℝ, 1 ≤ K → ∀ P : Measure (Lagrangian d Λ K), LagrangianLawHypotheses P →
      ∀ M : ℝ, 1 ≤ M →
      ∃ X : Lagrangian d Λ K → ℝ, OsBound P X 1 (C * (K + M)) ∧ (∀ L, 0 ≤ X L) ∧ ∀ᵐ L ∂P,
        ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
        ∀ (f : Vec d → ℝ) (F : Vec d → Vec d), IsW1p U (ENNReal.ofReal (2 + δ)) f F →
        PDE.eLpMeanNormOn U (ENNReal.ofReal (2 + δ)) (fun x => euclideanNorm (F x)) ≤
          ENNReal.ofReal M →
        ∀ (uε u : Vec d → ℝ) (gε g : Vec d → Vec d),
        H01 U (fun x => uε x - f x) (fun x => gε x - F x) →
        HasWeakDivergence U (fun x => L.flux (gε x) (ε⁻¹ • x)) (fun _ => 0) →
        H01 U (fun x => u x - f x) (fun x => g x - F x) →
        HasWeakDivergence U (fun x => effFlux P (g x)) (fun _ => 0) →
        vectorHatNegativeSobolevNorm U (fun x => gε x - g x) +
            vectorHatNegativeSobolevNorm U
              (fun x => L.flux (gε x) (ε⁻¹ • x) - effFlux P (g x)) ≤
          ENNReal.ofReal (C * (K + M) * ε ^ (α * ((d : ℝ) - s)) + X L * ε ^ s) := by
  intro U hU hUsub
  have : NeZero d := ⟨by omega⟩
  have hd0 : 0 < d := by omega
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd0
  obtain ⟨C_ap, hC_ap, hap⟩ := exists_twoScale_apriori_le hd hδ U hU hUsub
  obtain ⟨β, δ₂, C_R, C_D, hβ, hβ1, hδ₂, hCR, hCD, hsc⟩ := scale_estimate hd hδ U hU hUsub
  obtain ⟨α_P, hα_P, hprob⟩ := patchErr_excess (d := d) (Λ := Λ)
  -- the constants before `s`
  set θ : ℝ := min (β / (2 * d)) (min (α_P / (10 * d)) (1 / (12 * d))) with hθdef
  have hθ0 : 0 < θ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hθβ : (d : ℝ) * θ ≤ β / 2 := by
    have : θ ≤ β / (2 * d) := min_le_left _ _
    calc (d : ℝ) * θ ≤ d * (β / (2 * d)) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = β / 2 := by field_simp
  have hθP : (d : ℝ) * θ ≤ α_P / 10 := by
    have : θ ≤ α_P / (10 * d) := (min_le_right _ _).trans (min_le_left _ _)
    calc (d : ℝ) * θ ≤ d * (α_P / (10 * d)) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = α_P / 10 := by field_simp
  have hθ12 : (d : ℝ) * θ ≤ 1 / 12 := by
    have : θ ≤ 1 / (12 * d) := (min_le_right _ _).trans (min_le_right _ _)
    calc (d : ℝ) * θ ≤ d * (1 / (12 * d)) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = 1 / 12 := by field_simp
  have hθ1 : θ ≤ 1 := by nlinarith
  refine ⟨rate θ β δ₂ α_P, rate_pos hθ0 hβ hδ₂ hα_P, fun s hs hsd => ?_⟩
  have ht : 0 < (d : ℝ) - s := by linarith
  have hθt : θ * ((d : ℝ) - s) ≤ 1 / 12 := by nlinarith
  obtain ⟨A, hA, hprob'⟩ := hprob θ hθ0 hθP hθ12 s hs hsd C_R hCR
  obtain ⟨C_A, hC_A, harith⟩ := final_arith hd0 hβ hδ₂ hCD hA hα_P hθ0 hθβ hθ12 hs hsd
  set α : ℝ := rate θ β δ₂ α_P with hαdef
  have hα0 : 0 < α := rate_pos hθ0 hβ hδ₂ hα_P
  set C₀ : ℝ := C_ap * (3 : ℝ) ^ ((14 : ℝ) * (α * d)) with hC₀
  refine ⟨C₀ + C_A + C_A * A, by positivity, ?_⟩
  intro K hK P hP M hM
  obtain ⟨X0, hX0, hX0nn, hX0ae⟩ := hprob' K hK P hP M hM
  refine ⟨fun L => C_A * X0 L, ?_, fun L => mul_nonneg hC_A.le (hX0nn L), ?_⟩
  · refine (hX0.const_mul hC_A).mono_scale ?_
    have : 0 ≤ (C₀ + C_A) * (K + M) := by positivity
    nlinarith
  filter_upwards [hX0ae] with L hL
  intro ε hε hε2 f F hF hFM uε u gε g h1 h2 h3 h4
  have hε1 : ε ≤ 1 := by linarith
  obtain ⟨m, hm1, hm2⟩ := exists_scale_index hε hε2
  have hS : 0 < K + M := by linarith
  have hEpos : 0 < ε ^ (α * ((d : ℝ) - s)) := Real.rpow_pos_of_pos hε _
  have hXs : 0 ≤ C_A * X0 L * ε ^ s := by
    have := hX0nn L
    positivity
  by_cases hm : 14 ≤ m
  · -- the scales `a(m)`, `b(m)` and the estimate at scale `3^{-m}`
    set t : ℝ := (d : ℝ) - s with htdef
    have hba : bb θ t m + 3 ≤ aa θ t m := bb_add_three_le hθ0 hθ1 ht.le
    have ham : aa θ t m ≤ m := aa_le hθ0.le ht.le hθt hm
    have hZ0 : 0 ≤ A * (K + M) * (3 : ℝ) ^ (-((m : ℝ) * (t * α_P / 8))) +
        (3 : ℝ) ^ (-((m : ℝ) * (s + t / 8))) * X0 L := by
      have := hX0nn L
      positivity
    have hpatch := hL m hm
    have hmain := hsc K hK P hP M hM m (aa θ t m) (bb θ t m) hba ham L ε hm1 hm2 f F hF hFM uε u gε
      g h1 h2 h3 h4 _ hZ0 hpatch
    refine hmain.trans (ENNReal.ofReal_le_ofReal ?_)
    have := harith K M (X0 L) ε _ m (aa θ t m) (bb θ t m) hK hM (hX0nn L) hε hε1 hm1
      (aa_ge m) (bb_ge m) (bb_lt (by positivity)) hZ0 le_rfl
    have h18 : 0 ≤ (C₀ + C_A * A) * (K + M) * ε ^ (α * ((d : ℝ) - s)) := by positivity
    show _ ≤ (C₀ + C_A + C_A * A) * (K + M) * ε ^ (α * ((d : ℝ) - s)) + C_A * X0 L * ε ^ s
    linarith
  · -- small `m`: the a priori bound
    have hm14 : (m : ℝ) ≤ 14 := by exact_mod_cast (by omega : m ≤ 14)
    have hap' := hap K hK P hP M hM L ε hε f F hF hFM uε u gε g h1 h2 h3 h4
    refine hap'.trans (ENNReal.ofReal_le_ofReal ?_)
    have hεlow : (3 : ℝ) ^ (-(14 : ℝ)) ≤ ε := by
      refine le_trans ?_ hm1
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h14 : (3 : ℝ) ^ (-(((14 : ℕ) : ℝ) * (α * ((d : ℝ) - s)))) ≤ ε ^ (α * ((d : ℝ) - s)) :=
      rpow_neg_mul_le (m := 14) (by positivity) (by simpa using hεlow)
    have h15 : 1 ≤ (3 : ℝ) ^ ((14 : ℝ) * (α * d)) *
        (3 : ℝ) ^ (-(((14 : ℕ) : ℝ) * (α * ((d : ℝ) - s)))) := by
      rw [← Real.rpow_add (by norm_num)]
      refine Real.one_le_rpow (by norm_num) ?_
      push_cast
      nlinarith
    have : C_ap * (K + M) ≤ C₀ * (K + M) * ε ^ (α * ((d : ℝ) - s)) := by
      have h16 : C_ap ≤ C₀ * ε ^ (α * ((d : ℝ) - s)) := by
        calc C_ap = C_ap * 1 := by ring
          _ ≤ C_ap * ((3 : ℝ) ^ ((14 : ℝ) * (α * d)) *
              (3 : ℝ) ^ (-(((14 : ℕ) : ℝ) * (α * ((d : ℝ) - s))))) :=
            mul_le_mul_of_nonneg_left h15 hC_ap.le
          _ ≤ C_ap * ((3 : ℝ) ^ ((14 : ℝ) * (α * d)) * ε ^ (α * ((d : ℝ) - s))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h14 (by positivity)) hC_ap.le
          _ = _ := by rw [hC₀]; ring
      calc C_ap * (K + M) ≤ (C₀ * ε ^ (α * ((d : ℝ) - s))) * (K + M) :=
            mul_le_mul_of_nonneg_right h16 hS.le
        _ = _ := by ring
    have h17 : C₀ * (K + M) * ε ^ (α * ((d : ℝ) - s)) ≤
        (C₀ + C_A + C_A * A) * (K + M) * ε ^ (α * ((d : ℝ) - s)) := by
      have h18 : 0 ≤ (C_A + C_A * A) * (K + M) * ε ^ (α * ((d : ℝ) - s)) := by positivity
      linarith
    show _ ≤ (C₀ + C_A + C_A * A) * (K + M) * ε ^ (α * ((d : ℝ) - s)) + C_A * X0 L * ε ^ s
    linarith
end QSH

