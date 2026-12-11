import QuantitativeStochasticHomogenization.Ch09.Sec01.Lemma93Partition
import QuantitativeStochasticHomogenization.Ch06.Sec02.CubeLattice
import QuantitativeStochasticHomogenization.Ch03.Sec03.TestMollification
import QuantitativeStochasticHomogenization.Ch04.Sec04.LocalCoefficientRepresentative
import QuantitativeStochasticHomogenization.Ch06.Sec03.Lemma614StepTwo
import QuantitativeStochasticHomogenization.Ch07.Sec01.Statements
import QuantitativeStochasticHomogenization.AppC.GehringBallEstimates

/-!
# Lemma 9.3 for `t` comparable to `r²`: a deterministic bump

ROUTE DEVIATION (erratum L93-norm, approved by lc-coord2 2026-12-09T22:19Z). The proof of
Lemma 9.3 (AKM.txt 21852-21858, 21940-21958) divides by the normalizer
`N = ∫ P̃_r(t, x', y) dx'` and shows
`|N − 1| ⩽ C exp(−r²/(Ct))`; this keeps `N` away from `0` only for `t ⩽ c r²`, and the reindexing
of `r` (AKM.txt 21712-21716) needs the estimates for `t` up to a fixed multiple of the
construction scale squared. For `t ∈ (c r², r²]` the repair takes the deterministic kernel
`P_r(t, x, y) = φ(x − y)`, `φ` a fixed smooth bump of unit mass supported in `B_{r−1}`; (9.13) and
(9.14) then follow from (E.7) and the slice bound (9.9), since `r^{-d} ⩽ C t^{-d/2}` and
`exp(−r²/(Ct))` is bounded below there.

This file builds the bump `bumpProfile s = ζ_s / ∫ ζ_s` from the cutoff `ζ_s = latticeCutoff s`
of Step 3: smooth, nonnegative, of unit mass, supported in `10s□₀`, bounded by `(8s)^{-d}`.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- `ζ_s` vanishes outside the closed cube `{|z_i| ⩽ 5s}`. -/
theorem tsupport_latticeCutoff_subset {s : ℝ} (hs : 0 < s) :
    tsupport (latticeCutoff (d := d) s) ⊆ Set.pi univ fun _ => Icc (-(5 * s)) (5 * s) := by
  refine closure_minimal (fun z hz => ?_) (isClosed_set_pi fun _ _ => isClosed_Icc)
  intro i _
  by_contra h
  have h' : 5 * s ≤ |z i| := by
    rw [mem_Icc, not_and_or, not_le, not_le] at h
    rcases h with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  exact hz (latticeCutoff_eq_zero hs h')

theorem hasCompactSupport_latticeCutoff {s : ℝ} (hs : 0 < s) :
    HasCompactSupport (latticeCutoff (d := d) s) :=
  (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_latticeCutoff_subset hs)

theorem integrable_latticeCutoff {s : ℝ} (hs : 0 < s) : Integrable (latticeCutoff (d := d) s) :=
  (contDiff_latticeCutoff s (n := 0)).continuous.integrable_of_hasCompactSupport
    (hasCompactSupport_latticeCutoff hs)

/-- The mass `∫ ζ_s`. -/
def bumpMass (d : ℕ) (s : ℝ) : ℝ := ∫ z : Vec d, latticeCutoff s z

/-- `(8s)^d ⩽ ∫ ζ_s`, since `ζ_s ≡ 1` on `8s□₀`. -/
theorem pow_le_bumpMass {s : ℝ} (hs : 0 < s) : (8 * s) ^ d ≤ bumpMass d s := by
  have hle : (cube (0 : Vec d) (8 * s)).indicator (fun _ => (1 : ℝ)) ≤ latticeCutoff s := by
    intro z
    by_cases hz : z ∈ cube (0 : Vec d) (8 * s)
    · rw [indicator_of_mem hz, latticeCutoff_eq_one hs hz]
    · rw [indicator_of_notMem hz]; exact latticeCutoff_nonneg _ _
  have hint : ∫ z, (cube (0 : Vec d) (8 * s)).indicator (fun _ => (1 : ℝ)) z = (8 * s) ^ d := by
    rw [integral_indicator (measurableSet_cube_eq _ _), setIntegral_const, smul_eq_mul, mul_one,
      measureReal_def,
      volume_cube_eq_ofReal_pow, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by linarith)]
  rw [← hint]
  refine integral_mono ?_ (integrable_latticeCutoff hs) hle
  exact IntegrableOn.integrable_indicator (integrableOn_const (volume_cube_lt_top _ _).ne)
    (measurableSet_cube_eq _ _)

theorem bumpMass_pos {s : ℝ} (hs : 0 < s) : 0 < bumpMass d s :=
  lt_of_lt_of_le (pow_pos (by linarith) d) (pow_le_bumpMass hs)

/-- **The bump** `φ_s = ζ_s / ∫ ζ_s`. -/
def bumpProfile (s : ℝ) (z : Vec d) : ℝ := latticeCutoff s z / bumpMass d s

theorem bumpProfile_nonneg {s : ℝ} (hs : 0 < s) (z : Vec d) : 0 ≤ bumpProfile s z :=
  div_nonneg (latticeCutoff_nonneg _ _) (bumpMass_pos hs).le

/-- `φ_s ⩽ (8s)^{-d}`. -/
theorem bumpProfile_le {s : ℝ} (hs : 0 < s) (z : Vec d) : bumpProfile s z ≤ ((8 * s) ^ d)⁻¹ := by
  rw [bumpProfile, div_eq_mul_inv]
  calc latticeCutoff s z * (bumpMass d s)⁻¹ ≤ 1 * (bumpMass d s)⁻¹ :=
        mul_le_mul_of_nonneg_right (latticeCutoff_le_one _ _) (inv_nonneg.2 (bumpMass_pos hs).le)
    _ ≤ ((8 * s) ^ d)⁻¹ := by
        rw [one_mul]
        exact inv_anti₀ (pow_pos (by linarith) d) (pow_le_bumpMass hs)

/-- `∫ φ_s = 1`. -/
theorem integral_bumpProfile {s : ℝ} (hs : 0 < s) : ∫ z : Vec d, bumpProfile s z = 1 := by
  simp only [bumpProfile, div_eq_mul_inv]
  rw [integral_mul_const]
  exact mul_inv_cancel₀ (bumpMass_pos hs).ne'

theorem bumpProfile_eq_zero {s : ℝ} (hs : 0 < s) {z : Vec d} (hz : z ∉ cube 0 (10 * s)) :
    bumpProfile s z = 0 := by
  have : latticeCutoff s z = 0 := by
    by_contra h
    exact hz (support_latticeCutoff_subset hs h)
  rw [bumpProfile, this, zero_div]

theorem contDiff_bumpProfile (s : ℝ) {n : ℕ∞} : ContDiff ℝ n (bumpProfile (d := d) s) :=
  (contDiff_latticeCutoff s).div_const _

/-- `ζ_s(z) = ζ_1(s⁻¹ z)`. -/
theorem latticeCutoff_eq_comp {s : ℝ} (hs : s ≠ 0) :
    latticeCutoff (d := d) s = fun z => latticeCutoff 1 (s⁻¹ • z) := by
  funext z
  unfold latticeCutoff
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 1
  simp only [Pi.smul_apply, smul_eq_mul, div_one]
  field_simp

/-- `∂_i ζ_s(z) = s⁻¹ (∂_i ζ_1)(s⁻¹ z)`. -/
theorem coordinateDerivative_latticeCutoff {s : ℝ} (hs : s ≠ 0) (i : Fin d) (z : Vec d) :
    coordinateDerivative i (latticeCutoff s) z =
      s⁻¹ * coordinateDerivative i (latticeCutoff 1) (s⁻¹ • z) := by
  have hf : DifferentiableAt ℝ (latticeCutoff (d := d) 1) (s⁻¹ • z) :=
    ((contDiff_latticeCutoff 1 (n := 1)).differentiable one_ne_zero) _
  have hd : HasFDerivAt (fun z : Vec d => latticeCutoff 1 (s⁻¹ • z))
      ((fderiv ℝ (latticeCutoff 1) (s⁻¹ • z)).comp (s⁻¹ • ContinuousLinearMap.id ℝ (Vec d))) z :=
    hf.hasFDerivAt.comp z ((hasFDerivAt_id z).const_smul s⁻¹)
  unfold coordinateDerivative
  rw [latticeCutoff_eq_comp hs, hd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]

/-- **`|∇φ_s| ⩽ K s⁻¹ (8s)^{-d}`** coordinatewise, with `K` independent of `s`. -/
theorem exists_abs_coordinateDerivative_bumpProfile_le :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ℝ, 0 < s → ∀ (i : Fin d) (z : Vec d),
      |coordinateDerivative i (bumpProfile s) z| ≤ K * s⁻¹ * ((8 * s) ^ d)⁻¹ := by
  have hb : ∀ i : Fin d, ∃ C, ∀ z : Vec d, ‖coordinateDerivative i (latticeCutoff 1) z‖ ≤ C := by
    intro i
    refine (continuous_coordinateDerivative (contDiff_latticeCutoff 1) i
      ).bounded_above_of_compact_support ?_
    exact ((hasCompactSupport_latticeCutoff one_pos).fderiv (𝕜 := ℝ)).comp_left
      (g := fun L : Vec d →L[ℝ] ℝ => L (unitVector i)) (by simp)
  choose C hC using hb
  refine ⟨∑ i, |C i|, Finset.sum_nonneg fun i _ => abs_nonneg _, fun s hs i z => ?_⟩
  have hdiff : DifferentiableAt ℝ (latticeCutoff (d := d) s) z :=
    ((contDiff_latticeCutoff s (n := 1)).differentiable one_ne_zero) _
  have hdiv : coordinateDerivative i (bumpProfile s) z =
      (bumpMass d s)⁻¹ * coordinateDerivative i (latticeCutoff s) z := by
    unfold coordinateDerivative bumpProfile
    simp_rw [div_eq_mul_inv]
    rw [fderiv_mul_const hdiff, smul_apply, smul_eq_mul]
  have hM := bumpMass_pos (d := d) hs
  have hCi : |coordinateDerivative i (latticeCutoff 1) (s⁻¹ • z)| ≤ ∑ j, |C j| := by
    have h1 := hC i (s⁻¹ • z)
    rw [Real.norm_eq_abs] at h1
    exact h1.trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun j => |C j|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ i)))
  rw [hdiv, coordinateDerivative_latticeCutoff hs.ne', abs_mul, abs_mul,
    abs_of_pos (inv_pos.2 hM), abs_of_pos (inv_pos.2 hs)]
  have hinv : (bumpMass d s)⁻¹ ≤ ((8 * s) ^ d)⁻¹ :=
    inv_anti₀ (pow_pos (by linarith) d) (pow_le_bumpMass hs)
  calc (bumpMass d s)⁻¹ * (s⁻¹ * |coordinateDerivative i (latticeCutoff 1) (s⁻¹ • z)|)
      ≤ ((8 * s) ^ d)⁻¹ * (s⁻¹ * ∑ j, |C j|) := by
        gcongr
    _ = (∑ j, |C j|) * s⁻¹ * ((8 * s) ^ d)⁻¹ := by ring

/-! ## The kernel `φ(x − y)` -/

/-- The scale `s = (r − 1)/(5(d + 1))` of the bump, so that `10s□₀ ⊆ B_{r−1}`. -/
def bumpScale (d : ℕ) (r : ℝ) : ℝ := (r - 1) / (5 * (d + 1))

theorem bumpScale_pos {r : ℝ} (hr : 1 < r) : 0 < bumpScale d r := by
  unfold bumpScale; have : (0 : ℝ) < 5 * (d + 1) := by positivity
  exact div_pos (by linarith) this

/-- `10s□₀ ⊆ B_{r−1}(0)` for `s = bumpScale d r`. -/
theorem cube_bumpScale_subset_ball {r : ℝ} (hr : 1 < r) :
    cube (0 : Vec d) (10 * bumpScale d r) ⊆ ball 0 (r - 1) := by
  intro z hz
  have hs := bumpScale_pos (d := d) hr
  have hnorm : ‖z‖ ≤ 5 * bumpScale d r :=
    (pi_norm_le_iff_of_nonneg (by linarith)).2 fun i => by
      have := hz i
      simp only [Pi.zero_apply, sub_zero] at this
      rw [Real.norm_eq_abs]; linarith
  show euclideanNorm (z - 0) < r - 1
  rw [sub_zero]
  have hd : (0 : ℝ) < d + 1 := by positivity
  calc euclideanNorm z ≤ d * ‖z‖ := euclideanNorm_le_mul_norm z
    _ ≤ d * (5 * bumpScale d r) := mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg d)
    _ < r - 1 := by
        unfold bumpScale
        rw [mul_div_assoc', mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith

/-- **The deterministic kernel** `P_r(t, x, y) = φ(x − y)` of the case `t > c r²`. -/
def bumpKernel (d : ℕ) (r : ℝ) (x y : Vec d) : ℝ := bumpProfile (bumpScale d r) (x - y)

/-- (9.11) for the kernel: `φ(x − ·) ≡ 0` outside `B_{r−1}(x)`. -/
theorem bumpKernel_eq_zero {r : ℝ} (hr : 1 < r) {x y : Vec d} (hy : y ∉ ball x (r - 1)) :
    bumpKernel d r x y = 0 := by
  refine bumpProfile_eq_zero (bumpScale_pos hr) fun h => hy ?_
  have := cube_bumpScale_subset_ball (d := d) hr h
  simp only [ball, mem_ofPred_eq, sub_zero] at this ⊢
  rwa [← neg_sub, show euclideanNorm (-(y - x)) = euclideanNorm (y - x) from by
    simp only [euclideanNorm, euclideanSq, dot, Pi.neg_apply, neg_mul_neg]] at this

/-- (9.12) for the kernel: `∫ φ(x' − y) dx' = 1`. -/
theorem integral_bumpKernel {r : ℝ} (hr : 1 < r) (y : Vec d) :
    ∫ x', bumpKernel d r x' y = 1 := by
  unfold bumpKernel
  rw [integral_sub_right_eq_self (fun z => bumpProfile (bumpScale d r) z) y]
  exact integral_bumpProfile (bumpScale_pos hr)

theorem contDiff_bumpKernel (r : ℝ) (x : Vec d) {n : ℕ∞} : ContDiff ℝ n (bumpKernel d r x) :=
  (contDiff_bumpProfile _).comp (contDiff_const.sub contDiff_id)

/-- The kernel has the weak gradient `∇_y φ(x − y)` (its classical gradient). -/
theorem hasWeakGradient_bumpKernel (r : ℝ) (x : Vec d) :
    HasWeakGradient univ (bumpKernel d r x) (gradient (bumpKernel d r x)) :=
  hasWeakGradient_gradient_of_contDiff (contDiff_bumpKernel r x) univ

/-- `∂_{y_i} φ(x − y) = −(∂_i φ)(x − y)`. -/
theorem coordinateDerivative_bumpKernel (r : ℝ) (x : Vec d) (i : Fin d) (y : Vec d) :
    coordinateDerivative i (bumpKernel d r x) y =
      -coordinateDerivative i (bumpProfile (bumpScale d r)) (x - y) := by
  have hf : DifferentiableAt ℝ (bumpProfile (d := d) (bumpScale d r)) (x - y) :=
    ((contDiff_bumpProfile _ (n := 1)).differentiable one_ne_zero) _
  have hd : HasFDerivAt (bumpKernel d r x)
      ((fderiv ℝ (bumpProfile (bumpScale d r)) (x - y)).comp (-ContinuousLinearMap.id ℝ (Vec d)))
      y :=
    hf.hasFDerivAt.comp y ((hasFDerivAt_id y).const_sub x)
  unfold coordinateDerivative
  rw [hd.fderiv]
  simp

/-- `φ(x − y) ⩽ (5(d+1)/4)^d t^{-d/2}` for `t ⩽ r²`, `r ⩾ 2`. -/
theorem bumpKernel_le_rpow {r t : ℝ} (hr : 2 ≤ r) (ht : 0 < t) (htr : t ≤ r ^ 2) (x y : Vec d) :
    bumpKernel d r x y ≤ (5 * (d + 1) / 4) ^ d * t ^ (-(d : ℝ) / 2) := by
  have hs := bumpScale_pos (d := d) (by linarith : (1 : ℝ) < r)
  have hd : (0 : ℝ) < d + 1 := by positivity
  have hrpos : 0 < r := by linarith
  have h8s : 4 * r / (5 * (d + 1)) ≤ 8 * bumpScale d r := by
    unfold bumpScale
    rw [div_le_iff₀ (by positivity)]
    field_simp
    nlinarith
  have hpow : (4 * r / (5 * (d + 1))) ^ d ≤ (8 * bumpScale d r) ^ d :=
    pow_le_pow_left₀ (by positivity) h8s d
  have htr' : t ^ ((d : ℝ) / 2) ≤ r ^ d := by
    calc t ^ ((d : ℝ) / 2) ≤ (r ^ 2) ^ ((d : ℝ) / 2) := Real.rpow_le_rpow ht.le htr (by positivity)
      _ = r ^ d := by
          rw [show (r ^ 2 : ℝ) = r ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul hrpos.le,
            show (2 : ℝ) * (d / 2) = d by ring, Real.rpow_natCast]
  have htpos : 0 < t ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos ht _
  have hneg : t ^ (-(d : ℝ) / 2) = (t ^ ((d : ℝ) / 2))⁻¹ := by
    rw [neg_div, Real.rpow_neg ht.le]
  calc bumpKernel d r x y ≤ ((8 * bumpScale d r) ^ d)⁻¹ := bumpProfile_le hs _
    _ ≤ ((4 * r / (5 * (d + 1))) ^ d)⁻¹ := inv_anti₀ (by positivity) hpow
    _ = (5 * (d + 1) / 4) ^ d * (r ^ d)⁻¹ := by
        rw [← inv_pow, inv_div, div_pow, div_pow, mul_pow, mul_pow]
        field_simp
    _ ≤ (5 * (d + 1) / 4) ^ d * t ^ (-(d : ℝ) / 2) := by
        rw [hneg]
        exact mul_le_mul_of_nonneg_left (inv_anti₀ htpos htr') (by positivity)

/-- **(9.13) for `t ∈ (c r², r²]`** (erratum L93-norm): from (E.7) for `P`,
`|P(t, x, y) − φ(x − y)| ⩽ K t^{-d/2} exp(−(r² + |x − y|²)/(Mt))` with `M = max C₀ 1` and
`K = C₀ e^{1/(cM)} + (5(d+1)/4)^d e^{2/(cM)}`. -/
theorem abs_sub_bumpKernel_le {r t c C₀ : ℝ} (hr : 2 ≤ r) (hc : 0 < c) (hC₀ : 0 < C₀)
    (hct : c * r ^ 2 < t) (htr : t ≤ r ^ 2) {x y : Vec d} {g : ℝ}
    (hE7 : |g| ≤ C₀ * t ^ (-(d : ℝ) / 2) * Real.exp (-euclideanSq (x - y) / (C₀ * t))) :
    |g - bumpKernel d r x y| ≤
      (C₀ * Real.exp (1 / (c * max C₀ 1)) +
          (5 * (d + 1) / 4) ^ d * Real.exp (2 / (c * max C₀ 1))) * t ^ (-(d : ℝ) / 2) *
        Real.exp (-(r ^ 2 + euclideanSq (x - y)) / (max C₀ 1 * t)) := by
  set M := max C₀ 1
  set X := euclideanSq (x - y)
  set T := t ^ (-(d : ℝ) / 2)
  set E := Real.exp (-(r ^ 2 + X) / (M * t))
  have ht : 0 < t := lt_of_le_of_lt (by positivity) hct
  have hM : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hX : 0 ≤ X := Finset.sum_nonneg (s := Finset.univ) fun i _ => mul_self_nonneg ((x - y) i)
  have hT : 0 ≤ T := Real.rpow_nonneg ht.le _
  have hrt : r ^ 2 / (M * t) ≤ 1 / (c * M) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  -- the Green function term
  have h1 : |g| ≤ C₀ * Real.exp (1 / (c * M)) * T * E := by
    refine hE7.trans ?_
    have : Real.exp (-X / (C₀ * t)) ≤ Real.exp (1 / (c * M)) * E := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have hX1 : -X / (C₀ * t) ≤ -X / (M * t) := by
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left hX (by positivity)
          (mul_le_mul_of_nonneg_right (le_max_left _ _) ht.le)
      have : -(r ^ 2 + X) / (M * t) = -(r ^ 2 / (M * t)) + -X / (M * t) := by ring
      linarith
    calc C₀ * T * Real.exp (-X / (C₀ * t)) ≤ C₀ * T * (Real.exp (1 / (c * M)) * E) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = C₀ * Real.exp (1 / (c * M)) * T * E := by ring
  -- the bump term
  have h2 : bumpKernel d r x y ≤ (5 * (d + 1) / 4) ^ d * Real.exp (2 / (c * M)) * T * E := by
    by_cases hy : y ∈ ball x (r - 1)
    · have hXr : X ≤ r ^ 2 := by
        have h := hy
        simp only [ball, mem_ofPred_eq] at h
        have hn : 0 ≤ euclideanNorm (y - x) := Real.sqrt_nonneg _
        have hsq : euclideanNorm (y - x) ^ 2 = X := by
          rw [euclideanNorm, Real.sq_sqrt (show 0 ≤ euclideanSq (y - x) from
            Finset.sum_nonneg (s := Finset.univ) fun i _ => mul_self_nonneg ((y - x) i))]
          simp only [X, euclideanSq, dot, Pi.sub_apply]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [← hsq]
        nlinarith
      have hE : 1 ≤ Real.exp (2 / (c * M)) * E := by
        rw [← Real.exp_add, ← Real.exp_zero]
        refine Real.exp_le_exp.2 ?_
        have : (r ^ 2 + X) / (M * t) ≤ 2 / (c * M) := by
          have h2r : (r ^ 2 + X) / (M * t) ≤ 2 * (r ^ 2 / (M * t)) := by
            rw [mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]; linarith
          have h22 : 2 / (c * M) = 2 * (1 / (c * M)) := by ring
          linarith
        have : -(r ^ 2 + X) / (M * t) = -((r ^ 2 + X) / (M * t)) := by ring
        linarith
      calc bumpKernel d r x y ≤ (5 * (d + 1) / 4) ^ d * T :=
            bumpKernel_le_rpow hr ht htr x y
        _ ≤ (5 * (d + 1) / 4) ^ d * T * (Real.exp (2 / (c * M)) * E) :=
            le_mul_of_one_le_right (by positivity) hE
        _ = _ := by ring
    · rw [bumpKernel_eq_zero (by linarith) hy]; positivity
  have h0 : 0 ≤ bumpKernel d r x y :=
    bumpProfile_nonneg (bumpScale_pos (by linarith)) _
  calc |g - bumpKernel d r x y| ≤ |g| + |bumpKernel d r x y| := abs_sub _ _
    _ ≤ C₀ * Real.exp (1 / (c * M)) * T * E +
          (5 * (d + 1) / 4) ^ d * Real.exp (2 / (c * M)) * T * E := by
        rw [abs_of_nonneg h0]; exact add_le_add h1 h2
    _ = _ := by ring

/-! ## (9.14) for the kernel -/

/-- `|u − v|² ⩽ 2|u|² + 2|v|²`. -/
theorem euclideanNorm_sub_sq_le (u v : Vec d) :
    euclideanNorm (u - v) ^ 2 ≤ 2 * euclideanSq u + 2 * euclideanSq v := by
  rw [euclideanNorm, Real.sq_sqrt (show 0 ≤ euclideanSq (u - v) from
    Finset.sum_nonneg (s := Finset.univ) fun i _ => mul_self_nonneg ((u - v) i))]
  simp only [euclideanSq, dot, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (u i + v i)]

/-- A normalized `L²` bound from a bound of the integral of the square. -/
theorem normalizedLqNorm_two_le_of_lintegral_le {U : Set (Vec d)} (hU0 : volume U ≠ 0)
    (hUt : volume U ≠ ⊤) {h : Vec d → ℝ≥0∞} {b : ℝ} (hb : 0 ≤ b)
    (hI : ∫⁻ x in U, h x ^ (2 : ℝ) ≤ volume U * ENNReal.ofReal (b ^ 2)) :
    normalizedLqNorm U 2 h ≤ ENNReal.ofReal b := by
  unfold normalizedLqNorm
  calc ((volume U)⁻¹ * ∫⁻ x in U, h x ^ (2 : ℝ)) ^ (1 / (2 : ℝ))
      ≤ ((volume U)⁻¹ * (volume U * ENNReal.ofReal (b ^ 2))) ^ (1 / (2 : ℝ)) :=
        ENNReal.rpow_le_rpow (mul_le_mul' le_rfl hI) (by norm_num)
    _ = ENNReal.ofReal b := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hU0 hUt, one_mul,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow,
          Real.sqrt_sq hb]

/-- The gradient of `φ(x − ·)` vanishes outside the closed cube `{|x_i − y_i| ⩽ 5s}`; in particular
`|x − y|² ⩽ r²` where it does not vanish. -/
theorem euclideanSq_le_of_gradient_bumpKernel_ne_zero {r : ℝ} (hr : 1 < r) {x y : Vec d}
    (h : gradient (bumpKernel d r x) y ≠ 0) : euclideanSq (x - y) ≤ r ^ 2 := by
  set s := bumpScale d r
  have hs := bumpScale_pos (d := d) hr
  have hfd : fderiv ℝ (bumpKernel d r x) y ≠ 0 := by
    intro h0; apply h; funext i; simp [gradient, coordinateDerivative, h0]
  have hmem := support_fderiv_subset (𝕜 := ℝ) hfd
  have hcl : tsupport (bumpKernel d r x) ⊆ {y' : Vec d | ∀ i, |x i - y' i| ≤ 5 * s} := by
    refine closure_minimal (fun y' hy' i => ?_) ?_
    · by_contra hlt
      apply hy'
      refine bumpProfile_eq_zero hs fun hc => hlt ?_
      have := hc i
      simp only [Pi.zero_apply, sub_zero, Pi.sub_apply] at this
      linarith
    · simp only [ofPred_forall]
      exact isClosed_iInter fun i =>
        isClosed_le ((continuous_const.sub (continuous_apply i)).abs) continuous_const
  have hy := hcl hmem
  have hnorm : ‖x - y‖ ≤ 5 * s := (pi_norm_le_iff_of_nonneg (by linarith)).2 fun i => by
    rw [Real.norm_eq_abs]; exact hy i
  have hlt : euclideanNorm (x - y) < r - 1 := by
    have hd : (0 : ℝ) < d + 1 := by positivity
    calc euclideanNorm (x - y) ≤ d * ‖x - y‖ := euclideanNorm_le_mul_norm _
      _ ≤ d * (5 * s) := mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg d)
      _ < r - 1 := by
          simp only [s, bumpScale]
          rw [mul_div_assoc', mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith
  have hsq : euclideanSq (x - y) = euclideanNorm (x - y) ^ 2 := by
    rw [euclideanNorm, Real.sq_sqrt (show 0 ≤ euclideanSq (x - y) from
      Finset.sum_nonneg (s := Finset.univ) fun i _ => mul_self_nonneg ((x - y) i))]
  rw [hsq]
  have h0 : 0 ≤ euclideanNorm (x - y) := Real.sqrt_nonneg _
  nlinarith

/-- `s⁻¹ ⩽ 10(d+1) t^{-1/2}` for `s = bumpScale d r`, `r ⩾ 2`, `t ⩽ r²`. -/
theorem inv_bumpScale_le {r t : ℝ} (hr : 2 ≤ r) (ht : 0 < t) (htr : t ≤ r ^ 2) :
    (bumpScale d r)⁻¹ ≤ 10 * (d + 1) * t ^ (-(1 / 2 : ℝ)) := by
  have hs := bumpScale_pos (d := d) (by linarith : (1 : ℝ) < r)
  have hd : (0 : ℝ) < d + 1 := by positivity
  have hsqrt : Real.sqrt t ≤ r := Real.sqrt_le_iff.2 ⟨by linarith, htr⟩
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hneg : t ^ (-(1 / 2 : ℝ)) = (Real.sqrt t)⁻¹ := by
    rw [Real.rpow_neg ht.le, Real.sqrt_eq_rpow]
  rw [hneg]
  have h1 : Real.sqrt t / (10 * (d + 1)) ≤ bumpScale d r := by
    unfold bumpScale
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  calc (bumpScale d r)⁻¹ ≤ (Real.sqrt t / (10 * (d + 1)))⁻¹ := inv_anti₀ (by positivity) h1
    _ = 10 * (d + 1) * (Real.sqrt t)⁻¹ := by rw [inv_div]; ring

/-- **The gradient of the kernel**: `|∇_y φ(x − y)|² ⩽ d (β t^{-1/2-d/2})²` for `t ⩽ r²`. -/
theorem exists_euclideanSq_gradient_bumpKernel_le :
    ∃ β : ℝ, 0 ≤ β ∧ ∀ r t : ℝ, 2 ≤ r → 0 < t → t ≤ r ^ 2 → ∀ x y : Vec d,
      euclideanSq (gradient (bumpKernel d r x) y) ≤
        d * (β * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2)) ^ 2 := by
  obtain ⟨K, hK, hKb⟩ := exists_abs_coordinateDerivative_bumpProfile_le (d := d)
  refine ⟨K * (10 * (d + 1)) * (5 * (d + 1) / 4) ^ d, by positivity, fun r t hr ht htr x y => ?_⟩
  have hs := bumpScale_pos (d := d) (by linarith : (1 : ℝ) < r)
  have hT : t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) = t ^ (-(1 / 2 : ℝ)) * t ^ (-(d : ℝ) / 2) := by
    rw [← Real.rpow_add ht]; congr 1; ring
  have h8 : ((8 * bumpScale d r) ^ d)⁻¹ ≤ (5 * (d + 1) / 4) ^ d * t ^ (-(d : ℝ) / 2) := by
    have hd : (0 : ℝ) < d + 1 := by positivity
    have hrpos : 0 < r := by linarith
    have h8s : 4 * r / (5 * (d + 1)) ≤ 8 * bumpScale d r := by
      unfold bumpScale
      rw [div_le_iff₀ (by positivity)]
      field_simp
      nlinarith
    have hpow : (4 * r / (5 * (d + 1))) ^ d ≤ (8 * bumpScale d r) ^ d :=
      pow_le_pow_left₀ (by positivity) h8s d
    have htr' : t ^ ((d : ℝ) / 2) ≤ r ^ d := by
      calc t ^ ((d : ℝ) / 2) ≤ (r ^ 2) ^ ((d : ℝ) / 2) :=
            Real.rpow_le_rpow ht.le htr (by positivity)
        _ = r ^ d := by
            rw [show (r ^ 2 : ℝ) = r ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul hrpos.le,
              show (2 : ℝ) * (d / 2) = d by ring, Real.rpow_natCast]
    have htpos : 0 < t ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos ht _
    have hneg : t ^ (-(d : ℝ) / 2) = (t ^ ((d : ℝ) / 2))⁻¹ := by
      rw [neg_div, Real.rpow_neg ht.le]
    calc ((8 * bumpScale d r) ^ d)⁻¹ ≤ ((4 * r / (5 * (d + 1))) ^ d)⁻¹ :=
          inv_anti₀ (by positivity) hpow
      _ = (5 * (d + 1) / 4) ^ d * (r ^ d)⁻¹ := by
          rw [← inv_pow, inv_div, div_pow, div_pow, mul_pow, mul_pow]
          field_simp
      _ ≤ (5 * (d + 1) / 4) ^ d * t ^ (-(d : ℝ) / 2) := by
          rw [hneg]
          exact mul_le_mul_of_nonneg_left (inv_anti₀ htpos htr') (by positivity)
  have hi : ∀ i, |gradient (bumpKernel d r x) y i| ≤
      K * (10 * (d + 1)) * (5 * (d + 1) / 4) ^ d * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) := by
    intro i
    show |coordinateDerivative i (bumpKernel d r x) y| ≤ _
    rw [coordinateDerivative_bumpKernel, abs_neg, hT]
    refine (hKb _ hs i (x - y)).trans ?_
    have h1 := inv_bumpScale_le (d := d) hr ht htr
    calc K * (bumpScale d r)⁻¹ * ((8 * bumpScale d r) ^ d)⁻¹
        ≤ K * (10 * (d + 1) * t ^ (-(1 / 2 : ℝ))) *
            ((5 * (d + 1) / 4) ^ d * t ^ (-(d : ℝ) / 2)) := by
          gcongr
      _ = _ := by ring
  set B := K * (10 * (d + 1)) * (5 * (d + 1) / 4) ^ d * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2)
  have hsum : euclideanSq (gradient (bumpKernel d r x) y) ≤ ∑ _i : Fin d, B ^ 2 := by
    show ∑ i, gradient (bumpKernel d r x) y i * gradient (bumpKernel d r x) y i ≤ _
    refine Finset.sum_le_sum fun i _ => ?_
    have := hi i
    rw [← abs_mul_abs_self]
    have h0 := abs_nonneg (gradient (bumpKernel d r x) y i)
    nlinarith
  refine hsum.trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem measurableSet_ball_bump (y : Vec d) (ρ : ℝ) : MeasurableSet (ball y ρ) := by
  have hc : Continuous fun y' : Vec d => euclideanNorm (y' - y) := by
    unfold euclideanNorm euclideanSq dot; fun_prop
  exact measurableSet_lt hc.measurable measurable_const

theorem euclideanSq_sub_comm_l93 (u v : Vec d) : euclideanSq (u - v) = euclideanSq (v - u) := by
  simp only [euclideanSq, dot, Pi.sub_apply]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **(9.14) for `t ∈ (c r², r²]`** (erratum L93-norm): from a bound on the slice gradient of `P`
on `B_√t(y)` (from (9.9)), the deterministic kernel satisfies (9.14), with
`M = max K 1`. -/
theorem exists_normalizedLqNorm_sub_gradient_bumpKernel_le :
    ∃ β : ℝ, 0 ≤ β ∧ ∀ (r t c K : ℝ), 2 ≤ r → 0 < c → 0 < K → c * r ^ 2 < t → t ≤ r ^ 2 →
      ∀ (x y : Vec d) (D : Vec d → Vec d),
      ∫⁻ y' in ball y (Real.sqrt t), ENNReal.ofReal (euclideanSq (D y')) ≤
        volume (ball y (Real.sqrt t)) * ENNReal.ofReal ((K * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) *
          Real.exp (-euclideanSq (x - y) / (K * t))) ^ 2) →
      normalizedLqNorm (ball y (Real.sqrt t)) 2
          (fun y' => ENNReal.ofReal (euclideanNorm (D y' - gradient (bumpKernel d r x) y'))) ≤
        ENNReal.ofReal (2 * (K * Real.exp (1 / (c * max K 1)) +
            (d + 1) * β * Real.exp (5 / (c * max K 1))) * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) *
          Real.exp (-(r ^ 2 + euclideanSq (x - y)) / (max K 1 * t))) := by
  obtain ⟨β, hβ, hg⟩ := exists_euclideanSq_gradient_bumpKernel_le (d := d)
  refine ⟨β, hβ, fun r t c K hr hc hK hct htr x y D hD => ?_⟩
  set M := max K 1
  set X := euclideanSq (x - y)
  set T := t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2)
  set E := Real.exp (-(r ^ 2 + X) / (M * t))
  set g := gradient (bumpKernel d r x)
  have ht : 0 < t := lt_of_le_of_lt (by positivity) hct
  have hM : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hX : 0 ≤ X := Finset.sum_nonneg (s := Finset.univ) fun i _ => mul_self_nonneg ((x - y) i)
  have hT : 0 ≤ T := Real.rpow_nonneg ht.le _
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hrt : r ^ 2 / (M * t) ≤ 1 / (c * M) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  set A := K * Real.exp (1 / (c * M)) * T * E
  set B := (d + 1) * β * Real.exp (5 / (c * M)) * T * E
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  -- the Green function term
  have hA : K * T * Real.exp (-X / (K * t)) ≤ A := by
    have : Real.exp (-X / (K * t)) ≤ Real.exp (1 / (c * M)) * E := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have hX1 : -X / (K * t) ≤ -X / (M * t) := by
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left hX (by positivity)
          (mul_le_mul_of_nonneg_right (le_max_left _ _) ht.le)
      have : -(r ^ 2 + X) / (M * t) = -(r ^ 2 / (M * t)) + -X / (M * t) := by ring
      linarith
    calc K * T * Real.exp (-X / (K * t)) ≤ K * T * (Real.exp (1 / (c * M)) * E) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = A := by ring
  -- the kernel term
  have hB : ∀ y' ∈ ball y (Real.sqrt t), euclideanSq (g y') ≤ B ^ 2 := by
    intro y' hy'
    by_cases h0 : g y' = 0
    · rw [h0, show euclideanSq (0 : Vec d) = 0 by simp [euclideanSq, dot]]; positivity
    have hxy' := euclideanSq_le_of_gradient_bumpKernel_ne_zero (by linarith) h0
    have hyy' : euclideanSq (y - y') < t := by
      have h := hy'
      simp only [ball, mem_ofPred_eq] at h
      have hn : 0 ≤ euclideanNorm (y' - y) := Real.sqrt_nonneg _
      have hsq : euclideanNorm (y' - y) ^ 2 = euclideanSq (y - y') := by
        rw [euclideanNorm, Real.sq_sqrt (show 0 ≤ euclideanSq (y' - y) from
          Finset.sum_nonneg (s := Finset.univ) fun i _ => mul_self_nonneg ((y' - y) i)),
          euclideanSq_sub_comm_l93]
      have hst : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
      rw [← hsq, ← hst]
      exact pow_lt_pow_left₀ h hn two_ne_zero
    have hX4 : X ≤ 4 * r ^ 2 := by
      have h := euclideanNorm_sub_sq_le (x - y') (y - y')
      rw [sub_sub_sub_cancel_right, euclideanNorm, Real.sq_sqrt (show 0 ≤ euclideanSq (x - y) from
        hX)] at h
      nlinarith
    have hE1 : 1 ≤ Real.exp (5 / (c * M)) * E := by
      rw [← Real.exp_add, ← Real.exp_zero]
      refine Real.exp_le_exp.2 ?_
      have h5 : (r ^ 2 + X) / (M * t) ≤ 5 * (r ^ 2 / (M * t)) := by
        rw [mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]; linarith
      have h55 : 5 / (c * M) = 5 * (1 / (c * M)) := by ring
      have : -(r ^ 2 + X) / (M * t) = -((r ^ 2 + X) / (M * t)) := by ring
      linarith
    have hgy := hg r t hr ht htr x y'
    have hd : (d : ℝ) ≤ (d + 1) ^ 2 := by nlinarith
    calc euclideanSq (g y') ≤ d * (β * T) ^ 2 := hgy
      _ ≤ ((d + 1) * β * T) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow]
          exact mul_le_mul_of_nonneg_right hd (by positivity) |>.trans_eq (by ring)
      _ ≤ ((d + 1) * β * T * (Real.exp (5 / (c * M)) * E)) ^ 2 := by
          refine pow_le_pow_left₀ (by positivity) (le_mul_of_one_le_right (by positivity) hE1) 2
      _ = B ^ 2 := by ring
  -- integrate
  have hball := measurableSet_ball_bump y (Real.sqrt t)
  have hpt : ∀ y' ∈ ball y (Real.sqrt t),
      ENNReal.ofReal (euclideanNorm (D y' - g y')) ^ (2 : ℝ) ≤
        ENNReal.ofReal 2 * ENNReal.ofReal (euclideanSq (D y')) + ENNReal.ofReal (2 * B ^ 2) := by
    intro y' hy'
    rw [ENNReal.ofReal_rpow_of_nonneg (x := euclideanNorm (D y' - g y')) (Real.sqrt_nonneg _)
      (by norm_num), Real.rpow_two,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by
        have : 0 ≤ euclideanSq (D y') := Finset.sum_nonneg (s := Finset.univ)
          fun i _ => mul_self_nonneg (D y' i)
        positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := euclideanNorm_sub_sq_le (D y') (g y')
    have := hB y' hy'
    linarith
  have hvol : volume (ball y (Real.sqrt t)) ≠ ⊤ := volume_ball_ne_top' y _
  have hvol0 : volume (ball y (Real.sqrt t)) ≠ 0 := volume_ball_ne_zero' y (Real.sqrt_pos.2 ht)
  refine normalizedLqNorm_two_le_of_lintegral_le hvol0 hvol (by positivity) ?_
  calc ∫⁻ y' in ball y (Real.sqrt t), ENNReal.ofReal (euclideanNorm (D y' - g y')) ^ (2 : ℝ)
      ≤ ∫⁻ y' in ball y (Real.sqrt t), (ENNReal.ofReal 2 * ENNReal.ofReal (euclideanSq (D y')) +
          ENNReal.ofReal (2 * B ^ 2)) := setLIntegral_mono' hball hpt
    _ = ENNReal.ofReal 2 * (∫⁻ y' in ball y (Real.sqrt t), ENNReal.ofReal (euclideanSq (D y'))) +
          ENNReal.ofReal (2 * B ^ 2) * volume (ball y (Real.sqrt t)) := by
        rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          setLIntegral_const]
    _ ≤ ENNReal.ofReal 2 * (volume (ball y (Real.sqrt t)) *
            ENNReal.ofReal ((K * T * Real.exp (-X / (K * t))) ^ 2)) +
          ENNReal.ofReal (2 * B ^ 2) * volume (ball y (Real.sqrt t)) := by
        gcongr
    _ = volume (ball y (Real.sqrt t)) * ENNReal.ofReal
          (2 * (K * T * Real.exp (-X / (K * t))) ^ 2 + 2 * B ^ 2) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_mul (p := 2) (by norm_num)]
        ring
    _ ≤ volume (ball y (Real.sqrt t)) * ENNReal.ofReal
          ((2 * (K * Real.exp (1 / (c * M)) + (d + 1) * β * Real.exp (5 / (c * M))) * T * E) ^ 2) :=
          by
        gcongr
        have hA' : 0 ≤ K * T * Real.exp (-X / (K * t)) := by positivity
        have : (2 * (K * Real.exp (1 / (c * M)) + (d + 1) * β * Real.exp (5 / (c * M))) * T * E) =
            2 * (A + B) := by ring
        rw [this]
        nlinarith

end QSH
