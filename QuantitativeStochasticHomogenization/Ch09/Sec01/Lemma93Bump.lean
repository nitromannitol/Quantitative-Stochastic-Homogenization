import QuantitativeStochasticHomogenization.Ch09.Sec01.Lemma93Partition
import QuantitativeStochasticHomogenization.Ch06.Sec02.CubeLattice
import QuantitativeStochasticHomogenization.Ch03.Sec03.TestMollification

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

end QSH
