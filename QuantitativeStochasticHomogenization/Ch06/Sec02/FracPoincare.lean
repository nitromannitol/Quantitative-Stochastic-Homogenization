import QuantitativeStochasticHomogenization.Ch06.Sec02.CubeLattice
import QuantitativeStochasticHomogenization.Ch06.Sec02.Mollifier
import QuantitativeStochasticHomogenization.Ch03.Sec04.SpatialWeakLocalization
import PDEFoundation.Sobolev.Inequalities.ConvexPoincare

/-!
# Section 6.2: the Poincaré inequality on a cube for the seminorms `sobolevSeminorm`

Armstrong-Kuusi-Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 6, Section 6.2, the inequality
`‖g - (g)_{z + 2ε □₀}‖_{L^p(z + 2ε □₀)} ≤ C ε^α [g]_{W^{α,p}(z + 2ε □₀)}`
used in the proofs of Lemmas 6.8 and 6.9 (Proposition B.11 on a cube).

For a cube `Q = cube z s` of any side `s > 0` and any center `z` (so `Q = z + s □₀`), `1 ≤ p ≤ ∞`
and `α ∈ [0, 1]` there is `C(α, p, d)` with
`‖g - (g)_Q‖_{L^p(Q)} ≤ C s^α [g]_{W^{α,p}(Q)}`
(`exists_eLpNorm_sub_setAverage_cube_le`), where `[·]_{W^{α,p}(Q)}` is `sobolevSeminorm α p Q`:
the `L^p` norm for `α = 0`, the fractional seminorm for `0 < α < 1` and the `L^p` norm of the weak
gradient for `α = 1`. The four cases are:

* `α = 0`: the average is controlled by the `L^p` norm (`eLpNorm_sub_setAverage_cube_le_two_mul`);
* `0 < α < 1`, `p < ∞`: Jensen's inequality for the average, `|x - y| ≤ √d s` on the cube
  (`eLpNorm_sub_setAverage_cube_le_fractional_of_ne_top`);
* `0 < α < 1`, `p = ∞`: the same with an essential supremum
  (`eLpNorm_top_sub_setAverage_cube_le_fractional`);
* `α = 1`: the Poincaré inequality of the elliptic regularity library on an axis cube, with a
  constant `2 ^ d √d s` independent of `p` (`eLpNorm_sub_setAverage_cube_le_gradient`), and the
  passage to `p = ∞` by Chebyshev's inequality and `p → ∞`
  (`eLpNorm_top_sub_setAverage_cube_le_gradient`).

Finally, `tsum_eLpNorm_sub_setAverage_cube_rpow_le` sums the inequality over the cubes `z + κ ε □₀`
of the lattice `εℤ^d` contained in a set `V`, using `CubeLattice.lean`: for `p < ∞`
`∑_z ‖g - (g)_{z + κ ε □₀}‖_{L^p(z + κ ε □₀)}^p ≤ C^p (κ ε)^{αp} ⌈κ⌉₊^d [g]_{W^{α,p}(V)}^p`.
-/

open MeasureTheory Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Real-variable and metric preliminaries -/

theorem le_rpow_mul_div_of_le {a r D b : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) (hrD : r ≤ D) (hb : 0 < b)
    (h0 : r = 0 → a = 0) : a ≤ D ^ b * (a / r ^ b) := by
  rcases hr.eq_or_lt with h | h
  · have ha0 := h0 h.symm
    subst ha0
    simp
  · have h1 : 0 < r ^ b := Real.rpow_pos_of_pos h b
    have h2 : r ^ b ≤ D ^ b := Real.rpow_le_rpow hr hrD hb.le
    rw [← mul_div_assoc, le_div_iff₀ h1]
    nlinarith [mul_nonneg (sub_nonneg.2 h2) ha]

theorem ofReal_le_ofReal_rpow_mul_div {a r D b : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) (hrD : r ≤ D)
    (hb : 0 < b) (h0 : r = 0 → a = 0) :
    ENNReal.ofReal a ≤ ENNReal.ofReal (D ^ b) * ENNReal.ofReal (a / r ^ b) := by
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (hr.trans hrD) b)]
  exact ENNReal.ofReal_le_ofReal (le_rpow_mul_div_of_le ha hr hrD hb h0)

/-- The Euclidean distance between two points of a cube of side `s` is at most `√d s`. -/
theorem euclideanNorm_sub_le_of_mem_cube {x y z : Vec d} {s : ℝ} (hs : 0 < s) (hx : x ∈ cube z s)
    (hy : y ∈ cube z s) : euclideanNorm (x - y) ≤ Real.sqrt d * s := by
  have h1 : ‖x - y‖ ≤ s := (pi_norm_le_iff_of_nonneg hs.le).2 fun i => by
    rw [Pi.sub_apply, Real.norm_eq_abs]
    exact (abs_sub_lt_of_mem_cube hx hy i).le
  calc euclideanNorm (x - y) = PDE.vecEuclideanNorm (x - y) := rfl
    _ ≤ Real.sqrt d * ‖x - y‖ := PDE.vecEuclideanNorm_le_sqrt_natCast_mul_norm _
    _ ≤ Real.sqrt d * s := by gcongr

theorem eq_of_euclideanNorm_sub_eq_zero {x y : Vec d} (h : euclideanNorm (x - y) = 0) : x = y :=
  sub_eq_zero.1 (PDE.vecEuclideanNorm_eq_zero_iff.1 h)

theorem isFiniteMeasure_restrict_cube (z : Vec d) (s : ℝ) :
    IsFiniteMeasure (volume.restrict (cube z s)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact volume_cube_lt_top z s⟩

/-! ## The average -/

/-- **Jensen's inequality for the average**: for `1 ≤ p ≤ ∞` and a constant `c`,
`|c - (g)_Q| ≤ |Q|^{-1/p} ‖c - g‖_{L^p(Q)}`. -/
theorem enorm_sub_setAverage_le {Q : Set (Vec d)} (hQ0 : volume Q ≠ 0) (hQt : volume Q ≠ ⊤)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {g : Vec d → ℝ} (hg : IntegrableOn g Q) (c : ℝ) :
    ‖c - ⨍ y in Q, g y‖ₑ ≤
      (volume Q)⁻¹ ^ (1 / p.toReal) * eLpNorm (fun y => c - g y) p (volume.restrict Q) := by
  have : IsFiniteMeasure (volume.restrict Q) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hQt.lt_top⟩
  have hm0 : 0 < (volume Q).toReal := ENNReal.toReal_pos hQ0 hQt
  have hm0' : (volume Q).toReal ≠ 0 := hm0.ne'
  have hint : Integrable (fun y => c - g y) (volume.restrict Q) := (integrable_const c).sub hg
  have h1 : c - ⨍ y in Q, g y = (volume Q).toReal⁻¹ * ∫ y in Q, (c - g y) := by
    rw [setAverage_eq, smul_eq_mul, integral_sub (integrable_const c) hg, setIntegral_const,
      smul_eq_mul]
    simp only [measureReal_def]
    field_simp
  have h2 : ‖(volume Q).toReal⁻¹‖ₑ = (volume Q)⁻¹ := by
    rw [Real.enorm_eq_ofReal (inv_nonneg.2 hm0.le), ENNReal.ofReal_inv_of_pos hm0,
      ENNReal.ofReal_toReal hQt]
  have h3 : ‖∫ y in Q, (c - g y)‖ₑ ≤ eLpNorm (fun y => c - g y) 1 (volume.restrict Q) := by
    rw [eLpNorm_one_eq_lintegral_enorm hint.aestronglyMeasurable]
    exact enorm_integral_le_lintegral_enorm _
  have h4 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos (μ := volume.restrict Q)
    (f := fun y => c - g y) hp zero_lt_one
  rw [Measure.restrict_apply_univ] at h4
  simp only [ENNReal.toReal_one, div_one] at h4
  have key : (volume Q)⁻¹ * (volume Q) ^ (1 - 1 / p.toReal) = ((volume Q)⁻¹) ^ (1 / p.toReal) := by
    rw [ENNReal.rpow_sub _ _ hQ0 hQt, ENNReal.rpow_one, div_eq_mul_inv, ← mul_assoc,
      ENNReal.inv_mul_cancel hQ0 hQt, one_mul, ENNReal.inv_rpow]
  calc ‖c - ⨍ y in Q, g y‖ₑ = (volume Q)⁻¹ * ‖∫ y in Q, (c - g y)‖ₑ := by
        rw [h1, enorm_mul, h2]
    _ ≤ (volume Q)⁻¹ * (eLpNorm (fun y => c - g y) p (volume.restrict Q) *
          (volume Q) ^ (1 - 1 / p.toReal)) := by gcongr; exact h3.trans h4
    _ = ((volume Q)⁻¹ * (volume Q) ^ (1 - 1 / p.toReal)) *
          eLpNorm (fun y => c - g y) p (volume.restrict Q) := by ring
    _ = _ := by rw [key]

/-- The case `α = 0`: `‖g - (g)_Q‖_{L^p(Q)} ≤ 2 ‖g‖_{L^p(Q)}`. -/
theorem eLpNorm_sub_setAverage_cube_le_two_mul {p : ℝ≥0∞} (hp : 1 ≤ p) {z : Vec d} {s : ℝ}
    (hs : 0 < s) {g : Vec d → ℝ} (hg : MemLp g p (volume.restrict (cube z s))) :
    eLpNorm (fun x => g x - ⨍ y in cube z s, g y) p (volume.restrict (cube z s)) ≤
      2 * eLpNorm g p (volume.restrict (cube z s)) := by
  have := isFiniteMeasure_restrict_cube z s
  have hQ0 := volume_cube_ne_zero z hs
  have hQt := (volume_cube_lt_top z s).ne
  have hgi : IntegrableOn g (cube z s) := hg.integrable hp
  have hp0 : p ≠ 0 := fun h => by simp [h] at hp
  have hμ0 : volume.restrict (cube z s) ≠ 0 := by
    intro h
    have := congrArg (fun m : Measure (Vec d) => m Set.univ) h
    simp only [Measure.restrict_apply_univ, Measure.coe_zero, Pi.zero_apply] at this
    exact hQ0 this
  have h1 := enorm_sub_setAverage_le hQ0 hQt hp hgi 0
  have e : eLpNorm (fun y => (0 : ℝ) - g y) p (volume.restrict (cube z s)) =
      eLpNorm g p (volume.restrict (cube z s)) := by
    rw [← eLpNorm_neg g p (volume.restrict (cube z s))]
    congr 1
    funext y
    simp
  rw [e] at h1
  have h2 : eLpNorm (fun _ : Vec d => ⨍ y in cube z s, g y) p (volume.restrict (cube z s)) ≤
      eLpNorm g p (volume.restrict (cube z s)) := by
    rw [eLpNorm_const _ hp0 hμ0, Measure.restrict_apply_univ]
    have h3 : ‖⨍ y in cube z s, g y‖ₑ ≤
        (volume (cube z s))⁻¹ ^ (1 / p.toReal) * eLpNorm g p (volume.restrict (cube z s)) := by
      simpa only [zero_sub, enorm_neg] using h1
    calc ‖⨍ y in cube z s, g y‖ₑ * (volume (cube z s)) ^ (1 / p.toReal)
        ≤ ((volume (cube z s))⁻¹ ^ (1 / p.toReal) * eLpNorm g p (volume.restrict (cube z s))) *
            (volume (cube z s)) ^ (1 / p.toReal) := by gcongr
      _ = ((volume (cube z s))⁻¹ ^ (1 / p.toReal) * (volume (cube z s)) ^ (1 / p.toReal)) *
            eLpNorm g p (volume.restrict (cube z s)) := by ring
      _ = eLpNorm g p (volume.restrict (cube z s)) := by
        rw [← ENNReal.mul_rpow_of_nonneg _ _ (show (0 : ℝ) ≤ 1 / p.toReal by positivity),
          ENNReal.inv_mul_cancel hQ0 hQt, ENNReal.one_rpow, one_mul]
  calc eLpNorm (fun x => g x - ⨍ y in cube z s, g y) p (volume.restrict (cube z s))
      ≤ eLpNorm g p (volume.restrict (cube z s)) +
          eLpNorm (fun _ : Vec d => ⨍ y in cube z s, g y) p (volume.restrict (cube z s)) :=
        eLpNorm_sub_le (f := g) (g := fun _ => ⨍ y in cube z s, g y) hp
    _ ≤ eLpNorm g p (volume.restrict (cube z s)) + eLpNorm g p (volume.restrict (cube z s)) := by
        gcongr
    _ = 2 * eLpNorm g p (volume.restrict (cube z s)) := (two_mul _).symm

/-! ## The fractional seminorm, `0 < α < 1` -/

/-- The fractional Poincaré inequality on a cube, `p < ∞`: for `0 < α < 1`,
`‖g - (g)_Q‖_{L^p(Q)} ≤ K s^α [g]_{W^{α,p}(Q)}` with
`K = (d^{(d + αp)/2} / (1 - α))^{1/p}`. -/
theorem eLpNorm_sub_setAverage_cube_le_fractional_of_ne_top {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤) {z : Vec d} {s : ℝ} (hs : 0 < s) {g : Vec d → ℝ}
    (hg : MemLp g p (volume.restrict (cube z s))) :
    eLpNorm (fun x => g x - ⨍ y in cube z s, g y) p (volume.restrict (cube z s)) ≤
      ENNReal.ofReal
          ((Real.sqrt d ^ ((d : ℝ) + α * p.toReal) / (1 - α)) ^ (1 / p.toReal) * s ^ α) *
        fractionalSeminormOn α p (cube z s) g := by
  have hp1 : 1 ≤ p.toReal := by
    have := ENNReal.toReal_mono hpt hp
    simpa using this
  have hp0 : 0 < p.toReal := by linarith
  have hα : 0 < 1 - α := by linarith
  have hQ0 := volume_cube_ne_zero z hs
  have hQt := (volume_cube_lt_top z s).ne
  have hmeas := measurableSet_cube_eq z s
  have := isFiniteMeasure_restrict_cube z s
  have hgi : IntegrableOn g (cube z s) := hg.integrable hp
  have hgm : AEStronglyMeasurable g (volume.restrict (cube z s)) := hg.aestronglyMeasurable
  have hmeasd : ∀ x : Vec d, AEStronglyMeasurable (fun y => g x - g y)
      (volume.restrict (cube z s)) := fun x => aestronglyMeasurable_const.sub hgm
  have hmh : AEStronglyMeasurable (fun x => g x - ⨍ y in cube z s, g y)
      (volume.restrict (cube z s)) := hgm.sub aestronglyMeasurable_const
  have ha : ∀ x : Vec d, ‖g x - ⨍ y in cube z s, g y‖ₑ ^ p.toReal ≤
      (volume (cube z s))⁻¹ * ∫⁻ y in cube z s, ‖g x - g y‖ₑ ^ p.toReal := by
    intro x
    have h1 := enorm_sub_setAverage_le hQ0 hQt hp hgi (g x)
    have h2 := ENNReal.rpow_le_rpow h1 hp0.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, one_div,
      inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one,
      eLpNorm_toReal_rpow_eq_lintegral hp0 (hmeasd x)] at h2
    exact h2
  have hb : eLpNorm (fun x => g x - ⨍ y in cube z s, g y) p (volume.restrict (cube z s)) ^
        p.toReal ≤
      (volume (cube z s))⁻¹ * ∫⁻ x in cube z s, ∫⁻ y in cube z s, ‖g x - g y‖ₑ ^ p.toReal := by
    rw [eLpNorm_toReal_rpow_eq_lintegral hp0 hmh,
      ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hQ0)]
    exact lintegral_mono ha
  have hc : ∀ x ∈ cube z s, ∀ y ∈ cube z s, ‖g x - g y‖ₑ ^ p.toReal ≤
      ENNReal.ofReal ((Real.sqrt d * s) ^ ((d : ℝ) + α * p.toReal)) *
        ENNReal.ofReal (|g x - g y| ^ p.toReal /
          euclideanNorm (x - y) ^ ((d : ℝ) + α * p.toReal)) := by
    intro x hx y hy
    have hr0 : 0 ≤ euclideanNorm (x - y) := Real.sqrt_nonneg _
    have hrD := euclideanNorm_sub_le_of_mem_cube hs hx hy
    have hpos : 0 < (d : ℝ) + α * p.toReal := by
      have : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
      nlinarith
    rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
    refine ofReal_le_ofReal_rpow_mul_div (by positivity) hr0 hrD hpos fun h => ?_
    have hxy := eq_of_euclideanNorm_sub_eq_zero h
    rw [hxy, sub_self, abs_zero, Real.zero_rpow hp0.ne']
  have hc2 : ∫⁻ x in cube z s, ∫⁻ y in cube z s, ‖g x - g y‖ₑ ^ p.toReal ≤
      ENNReal.ofReal ((Real.sqrt d * s) ^ ((d : ℝ) + α * p.toReal)) *
        ∫⁻ x in cube z s, ∫⁻ y in cube z s, ENNReal.ofReal (|g x - g y| ^ p.toReal /
          euclideanNorm (x - y) ^ ((d : ℝ) + α * p.toReal)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' hmeas fun x hx => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact setLIntegral_mono' hmeas fun y hy => hc x hx y hy
  have hI := fractionalSeminormOn_rpow_eq (α := α) hp0 (cube z s) g
  set I := ∫⁻ x in cube z s, ∫⁻ y in cube z s, ENNReal.ofReal (|g x - g y| ^ p.toReal /
          euclideanNorm (x - y) ^ ((d : ℝ) + α * p.toReal)) with hIdef
  set K : ℝ := (Real.sqrt d ^ ((d : ℝ) + α * p.toReal) / (1 - α)) ^ (1 / p.toReal) with hK
  have hbase : 0 ≤ Real.sqrt d ^ ((d : ℝ) + α * p.toReal) / (1 - α) :=
    div_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _) hα.le
  have hKnn : 0 ≤ K := Real.rpow_nonneg hbase _
  have hKp : K ^ p.toReal = Real.sqrt d ^ ((d : ℝ) + α * p.toReal) / (1 - α) := by
    rw [hK, ← Real.rpow_mul hbase, one_div, inv_mul_cancel₀ hp0.ne', Real.rpow_one]
  have hKs : 0 ≤ (K * s ^ α) ^ p.toReal :=
    Real.rpow_nonneg (mul_nonneg hKnn (Real.rpow_nonneg hs.le _)) _
  have hDnn : 0 ≤ (Real.sqrt d * s) ^ ((d : ℝ) + α * p.toReal) :=
    Real.rpow_nonneg (mul_nonneg (Real.sqrt_nonneg _) hs.le) _
  have hsd : s ^ d ≠ 0 := (pow_pos hs d).ne'
  have hα' : 1 - α ≠ 0 := hα.ne'
  have hconst : (volume (cube z s))⁻¹ *
      ENNReal.ofReal ((Real.sqrt d * s) ^ ((d : ℝ) + α * p.toReal)) =
      ENNReal.ofReal ((K * s ^ α) ^ p.toReal) * ENNReal.ofReal (1 - α) := by
    rw [volume_cube_eq_ofReal_pow, ← ENNReal.ofReal_pow hs.le,
      ← ENNReal.ofReal_inv_of_pos (pow_pos hs d),
      ← ENNReal.ofReal_mul (inv_nonneg.2 (pow_nonneg hs.le d)), ← ENNReal.ofReal_mul hKs]
    congr 1
    rw [Real.mul_rpow hKnn (Real.rpow_nonneg hs.le _), hKp, ← Real.rpow_mul hs.le,
      Real.mul_rpow (Real.sqrt_nonneg _) hs.le, Real.rpow_add hs, Real.rpow_natCast]
    field_simp
  rw [← ENNReal.rpow_le_rpow_iff hp0, ENNReal.mul_rpow_of_nonneg _ _ hp0.le, hI,
    ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hKnn (Real.rpow_nonneg hs.le _)) hp0.le]
  calc eLpNorm (fun x => g x - ⨍ y in cube z s, g y) p (volume.restrict (cube z s)) ^ p.toReal
      ≤ (volume (cube z s))⁻¹ * (ENNReal.ofReal ((Real.sqrt d * s) ^ ((d : ℝ) + α * p.toReal)) *
          I) := hb.trans (by gcongr)
    _ = ((volume (cube z s))⁻¹ *
          ENNReal.ofReal ((Real.sqrt d * s) ^ ((d : ℝ) + α * p.toReal))) * I := by rw [mul_assoc]
    _ = _ := by rw [hconst, mul_assoc]

/-- The fractional Poincaré inequality on a cube, `p = ∞`: for `0 < α < 1`,
`‖g - (g)_Q‖_{L^∞(Q)} ≤ d^{α/2} s^α [g]_{W^{α,∞}(Q)}`. -/
theorem eLpNorm_top_sub_setAverage_cube_le_fractional {α : ℝ} (hα0 : 0 < α) {z : Vec d} {s : ℝ}
    (hs : 0 < s) {g : Vec d → ℝ} (hg : MemLp g ⊤ (volume.restrict (cube z s))) :
    eLpNorm (fun x => g x - ⨍ y in cube z s, g y) ⊤ (volume.restrict (cube z s)) ≤
      ENNReal.ofReal (Real.sqrt d ^ α * s ^ α) * fractionalSeminormOn α ⊤ (cube z s) g := by
  have hQ0 := volume_cube_ne_zero z hs
  have hQt := (volume_cube_lt_top z s).ne
  have hmeas := measurableSet_cube_eq z s
  have := isFiniteMeasure_restrict_cube z s
  have hgi : IntegrableOn g (cube z s) := hg.integrable le_top
  have hgm : AEStronglyMeasurable g (volume.restrict (cube z s)) := hg.aestronglyMeasurable
  rw [fractionalSeminormOn_of_eq_top rfl]
  set M := essSup (fun q : Vec d × Vec d =>
        ENNReal.ofReal (|g q.1 - g q.2| / euclideanNorm (q.1 - q.2) ^ α))
        ((volume.restrict (cube z s)).prod (volume.restrict (cube z s))) with hM
  have hae : ∀ᵐ q ∂((volume.restrict (cube z s)).prod (volume.restrict (cube z s))),
      ENNReal.ofReal (|g q.1 - g q.2| / euclideanNorm (q.1 - q.2) ^ α) ≤ M :=
    ENNReal.ae_le_essSup _
  have hae2 := Measure.ae_ae_of_ae_prod hae
  have hbound : ∀ᵐ x ∂(volume.restrict (cube z s)),
      ‖g x - ⨍ y in cube z s, g y‖ₑ ≤ ENNReal.ofReal (Real.sqrt d ^ α * s ^ α) * M := by
    filter_upwards [hae2, ae_restrict_mem hmeas] with x hx hxQ
    have h1 := enorm_sub_setAverage_le hQ0 hQt (le_top : (1 : ℝ≥0∞) ≤ ⊤) hgi (g x)
    refine h1.trans ?_
    simp only [ENNReal.toReal_top, div_zero, ENNReal.rpow_zero, one_mul]
    have hmx : AEStronglyMeasurable (fun y => g x - g y) (volume.restrict (cube z s)) :=
      aestronglyMeasurable_const.sub hgm
    refine (eLpNorm_le_of_ae_enorm_bound hmx (C := ENNReal.ofReal (Real.sqrt d ^ α * s ^ α) * M)
      ?_).trans ?_
    · filter_upwards [hx, ae_restrict_mem hmeas] with y hy hyQ
      have hr0 : 0 ≤ euclideanNorm (x - y) := Real.sqrt_nonneg _
      have hrD := euclideanNorm_sub_le_of_mem_cube hs hxQ hyQ
      have h2 := ofReal_le_ofReal_rpow_mul_div (a := |g x - g y|) (abs_nonneg _) hr0 hrD hα0
        (fun h => by
          rw [eq_of_euclideanNorm_sub_eq_zero h, sub_self, abs_zero])
      rw [Real.enorm_eq_ofReal_abs]
      refine h2.trans ?_
      rw [Real.mul_rpow (Real.sqrt_nonneg _) hs.le]
      gcongr
    · simp
  have hmh : AEStronglyMeasurable (fun x => g x - ⨍ y in cube z s, g y)
      (volume.restrict (cube z s)) := hgm.sub aestronglyMeasurable_const
  rw [eLpNorm_exponent_top hmh]
  exact eLpNormEssSup_le_of_ae_enorm_bound hbound

/-! ## The gradient seminorm, `α = 1` -/

theorem hasWeakGradient_sub_const_on {U : Set (Vec d)} {g : Vec d → ℝ} {Dg : Vec d → Vec d}
    (h : HasWeakGradient U g Dg) (c : ℝ) : HasWeakGradient U (fun x => g x - c) Dg := by
  intro i
  obtain ⟨h1, h2, h3⟩ := h i
  refine ⟨h1.sub (locallyIntegrableOn_const c), h2, fun φ hφ => ?_⟩
  have hdφ := isSpatialTest_coordinateDerivative hφ i
  have hint0 : ∫ x in U, coordinateDerivative i φ x = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · exact integral_coordinateDerivative_eq_zero_of_isSmoothCompact ⟨hφ.1, hφ.2.1⟩ i
    · intro x hx
      by_contra hne
      exact hx (hdφ.2.2 (subset_tsupport _ hne))
  have hi1 : IntegrableOn (fun x => g x * coordinateDerivative i φ x) U :=
    integrableOn_mul_spatialTest h1 hdφ
  have hi2 : IntegrableOn (fun x => c * coordinateDerivative i φ x) U :=
    integrableOn_mul_spatialTest (locallyIntegrableOn_const c) hdφ
  simp only [sub_mul]
  rw [integral_sub hi1 hi2, integral_const_mul, hint0, mul_zero, sub_zero]
  exact h3 φ hφ

theorem aestronglyMeasurable_of_hasWeakGradient {U : Set (Vec d)} {g : Vec d → ℝ}
    {Dg : Vec d → Vec d} (hDg : HasWeakGradient U g Dg) :
    AEStronglyMeasurable Dg (volume.restrict U) :=
  (aemeasurable_pi_iff.2 fun i => (hDg i).2.1.aestronglyMeasurable.aemeasurable).aestronglyMeasurable

theorem aestronglyMeasurable_euclideanNorm_of_hasWeakGradient {U : Set (Vec d)} {g : Vec d → ℝ}
    {Dg : Vec d → Vec d} (hDg : HasWeakGradient U g Dg) :
    AEStronglyMeasurable (fun x => euclideanNorm (Dg x)) (volume.restrict U) :=
  mollifier_continuous_euclideanNorm.comp_aestronglyMeasurable
    (aestronglyMeasurable_of_hasWeakGradient hDg)

theorem isW1p_of_eLpNorm_lt_top {U : Set (Vec d)} {p : ℝ≥0∞} {g : Vec d → ℝ}
    {Dg : Vec d → Vec d} (hg : MemLp g p (volume.restrict U)) (hDg : HasWeakGradient U g Dg)
    (hlt : eLpNorm (fun x => euclideanNorm (Dg x)) p (volume.restrict U) < ⊤) :
    IsW1p U p g Dg := by
  refine ⟨hg, ?_, hDg⟩
  have hn : MemLp (fun x => euclideanNorm (Dg x)) p (volume.restrict U) := hlt
  refine hn.of_le (aestronglyMeasurable_of_hasWeakGradient hDg) (Eventually.of_forall fun x => ?_)
  have h0 : 0 ≤ euclideanNorm (Dg x) := Real.sqrt_nonneg _
  rw [Real.norm_of_nonneg h0]
  exact mollifier_norm_le_euclideanNorm (Dg x)

/-- **The Poincaré inequality on a cube**, `1 ≤ p < ∞`, from the library inequality on axis cubes:
`‖g - (g)_Q‖_{L^p(Q)} ≤ 2^d √d s ‖∇g‖_{L^p(Q)}`. -/
theorem eLpNorm_sub_setAverage_cube_le_of_isW1p {z : Vec d} {s : ℝ} (hs : 0 < s) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hpt : p ≠ ⊤) {g : Vec d → ℝ} {Dg : Vec d → Vec d}
    (hW : IsW1p (cube z s) p g Dg) :
    eLpNorm (fun x => g x - ⨍ y in cube z s, g y) p (volume.restrict (cube z s)) ≤
      ENNReal.ofReal (2 ^ d * (Real.sqrt d * s)) *
        eLpNorm (fun x => euclideanNorm (Dg x)) p (volume.restrict (cube z s)) := by
  obtain ⟨q, hq, rfl⟩ : ∃ q : ℝ, 1 ≤ q ∧ p = ENNReal.ofReal q :=
    ⟨p.toReal, by simpa using ENNReal.toReal_mono hpt hp, (ENNReal.ofReal_toReal hpt).symm⟩
  have hQ : cube z s = PDE.axisCube (fun i => z i - s / 2) s := by
    ext x
    simp only [cube_eq_pi_Ioo, PDE.axisCube, Set.mem_pi, Set.mem_Ioo, Set.mem_univ, true_implies]
    refine forall_congr' fun i => ?_
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  rw [hQ] at hW ⊢
  have : IsFiniteMeasure (volume.restrict (PDE.axisCube (fun i => z i - s / 2) s)) := by
    rw [← hQ]; exact isFiniteMeasure_restrict_cube z s
  set c : ℝ := ⨍ y in PDE.axisCube (fun i => z i - s / 2) s, g y with hc
  have hW' : IsW1p (PDE.axisCube (fun i => z i - s / 2) s) (ENNReal.ofReal q)
      (fun x => g x - c) Dg :=
    ⟨hW.1.sub (memLp_const c), hW.2.1, hasWeakGradient_sub_const_on hW.2.2 c⟩
  have hmean : PDE.MeanZeroOn (PDE.axisCube (fun i => z i - s / 2) s) (fun x => g x - c) :=
    integral_sub_average (volume.restrict (PDE.axisCube (fun i => z i - s / 2) s)) g
  have h := PDE.meanZeroPoincare_on_axisCube_unnormalized (p := q) hq (fun i => z i - s / 2) hs
    hW'.toW1pFunction hmean
  exact h

/-- **The Poincaré inequality on a cube**, `1 ≤ p < ∞`, for `g ∈ L^p(Q)` with weak gradient `Dg` in
`Q`: `‖g - (g)_Q‖_{L^p(Q)} ≤ C s ‖∇g‖_{L^p(Q)}` for every `C ≥ 2^d √d`, `C > 0`. -/
theorem eLpNorm_sub_setAverage_cube_le_gradient_of_ne_top {z : Vec d} {s : ℝ} (hs : 0 < s)
    {C : ℝ} (hC : 2 ^ d * Real.sqrt d ≤ C) (hC0 : 0 < C) {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤)
    {g : Vec d → ℝ} {Dg : Vec d → Vec d} (hg : MemLp g p (volume.restrict (cube z s)))
    (hDg : HasWeakGradient (cube z s) g Dg) :
    eLpNorm (fun x => g x - ⨍ y in cube z s, g y) p (volume.restrict (cube z s)) ≤
      ENNReal.ofReal (C * s) *
        eLpNorm (fun x => euclideanNorm (Dg x)) p (volume.restrict (cube z s)) := by
  by_cases hlt : eLpNorm (fun x => euclideanNorm (Dg x)) p (volume.restrict (cube z s)) < ⊤
  · refine (eLpNorm_sub_setAverage_cube_le_of_isW1p hs hp hpt
      (isW1p_of_eLpNorm_lt_top hg hDg hlt)).trans ?_
    have h2 : ENNReal.ofReal (2 ^ d * (Real.sqrt d * s)) ≤ ENNReal.ofReal (C * s) := by
      refine ENNReal.ofReal_le_ofReal ?_
      calc 2 ^ d * (Real.sqrt d * s) = (2 ^ d * Real.sqrt d) * s := by ring
        _ ≤ C * s := mul_le_mul_of_nonneg_right hC hs.le
    exact mul_le_mul' h2 le_rfl
  · rw [not_lt, top_le_iff] at hlt
    rw [hlt, ENNReal.mul_top (ENNReal.ofReal_pos.2 (mul_pos hC0 hs)).ne']
    exact le_top

/-- **The Poincaré inequality on a cube**, `p = ∞`: `‖g - (g)_Q‖_{L^∞(Q)} ≤ C s ‖∇g‖_{L^∞(Q)}`
for every `C ≥ 2^d √d`, `C > 0`. The constant of the case `p < ∞` does not depend on `p`;
Chebyshev's inequality passes to the limit `p → ∞`. -/
theorem eLpNorm_top_sub_setAverage_cube_le_gradient {z : Vec d} {s : ℝ} (hs : 0 < s) {C : ℝ}
    (hC : 2 ^ d * Real.sqrt d ≤ C) (hC0 : 0 < C) {g : Vec d → ℝ} {Dg : Vec d → Vec d}
    (hg : MemLp g ⊤ (volume.restrict (cube z s))) (hDg : HasWeakGradient (cube z s) g Dg) :
    eLpNorm (fun x => g x - ⨍ y in cube z s, g y) ⊤ (volume.restrict (cube z s)) ≤
      ENNReal.ofReal (C * s) *
        eLpNorm (fun x => euclideanNorm (Dg x)) ⊤ (volume.restrict (cube z s)) := by
  have hQ0 := volume_cube_ne_zero z hs
  have hQt := (volume_cube_lt_top z s).ne
  have := isFiniteMeasure_restrict_cube z s
  by_cases hlt : eLpNorm (fun x => euclideanNorm (Dg x)) ⊤ (volume.restrict (cube z s)) < ⊤
  swap
  · rw [not_lt, top_le_iff] at hlt
    rw [hlt, ENNReal.mul_top (ENNReal.ofReal_pos.2 (mul_pos hC0 hs)).ne']
    exact le_top
  obtain ⟨B, hB⟩ : ∃ B : ℝ≥0∞, B = ENNReal.ofReal (C * s) *
      eLpNorm (fun x => euclideanNorm (Dg x)) ⊤ (volume.restrict (cube z s)) := ⟨_, rfl⟩
  rw [← hB]
  have hBt : B ≠ ⊤ := by
    rw [hB]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hlt.ne
  have hFm : AEStronglyMeasurable (fun x => euclideanNorm (Dg x))
      (volume.restrict (cube z s)) :=
    aestronglyMeasurable_euclideanNorm_of_hasWeakGradient hDg
  have hmeash : AEStronglyMeasurable (fun x => g x - ⨍ y in cube z s, g y)
      (volume.restrict (cube z s)) := hg.aestronglyMeasurable.sub aestronglyMeasurable_const
  -- the bound for finite exponents `n`
  have hfin : ∀ n : ℕ, 1 ≤ n →
      eLpNorm (fun x => g x - ⨍ y in cube z s, g y) n (volume.restrict (cube z s)) ≤
        B * (volume (cube z s)) ^ (1 / (n : ℝ)) := by
    intro n hn
    have hn1 : (1 : ℝ≥0∞) ≤ n := by exact_mod_cast hn
    have hnt : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
    have hD := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := (n : ℝ≥0∞)) (q := ⊤)
      le_top hFm (μ := volume.restrict (cube z s))
    simp only [Measure.restrict_apply_univ, ENNReal.toReal_natCast, ENNReal.toReal_top,
      div_zero, sub_zero] at hD
    have h1 := eLpNorm_sub_setAverage_cube_le_gradient_of_ne_top hs hC hC0 hn1 hnt
      (hg.mono_exponent le_top) hDg
    calc eLpNorm (fun x => g x - ⨍ y in cube z s, g y) n (volume.restrict (cube z s))
        ≤ ENNReal.ofReal (C * s) *
            eLpNorm (fun x => euclideanNorm (Dg x)) n (volume.restrict (cube z s)) := h1
      _ ≤ ENNReal.ofReal (C * s) *
            (eLpNorm (fun x => euclideanNorm (Dg x)) ⊤ (volume.restrict (cube z s)) *
              (volume (cube z s)) ^ (1 / (n : ℝ))) := by gcongr
      _ = B * (volume (cube z s)) ^ (1 / (n : ℝ)) := by rw [hB, mul_assoc]
  -- Chebyshev
  have key : ∀ t : ℝ≥0∞, B < t → t ≠ ⊤ →
      (volume.restrict (cube z s)) {x | t ≤ ‖g x - ⨍ y in cube z s, g y‖ₑ} = 0 := by
    intro t hBt' htt
    have ht0 : t ≠ 0 := (lt_of_le_of_lt zero_le hBt').ne'
    have hrat : B / t < 1 := by
      rw [ENNReal.div_lt_iff (Or.inl ht0) (Or.inl htt), one_mul]
      exact hBt'
    have hlim : Tendsto (fun n : ℕ => (B / t) ^ n * volume (cube z s)) atTop (𝓝 0) := by
      have := ENNReal.Tendsto.mul_const (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hrat)
        (Or.inr hQt)
      simpa using this
    refine nonpos_iff_eq_zero.1 (ge_of_tendsto' hlim fun n => ?_)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [pow_zero, one_mul]
      calc (volume.restrict (cube z s)) {x | t ≤ ‖g x - ⨍ y in cube z s, g y‖ₑ}
          ≤ (volume.restrict (cube z s)) Set.univ := measure_mono (Set.subset_univ _)
        _ = volume (cube z s) := Measure.restrict_apply_univ _
    · have hn1 : 1 ≤ n := hn
      have hnt0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
      have hnt : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
      have hn0' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      have h1 := mul_meas_ge_le_pow_eLpNorm' (volume.restrict (cube z s)) hnt0 hnt
        (f := fun x => g x - ⨍ y in cube z s, g y) t
      simp only [ENNReal.toReal_natCast, ENNReal.rpow_natCast] at h1
      have hVn : ((volume (cube z s)) ^ (1 / (n : ℝ))) ^ n = volume (cube z s) := by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hn0',
          ENNReal.rpow_one]
      have h2 : eLpNorm (fun x => g x - ⨍ y in cube z s, g y) n
            (volume.restrict (cube z s)) ^ n ≤ B ^ n * volume (cube z s) := by
        calc eLpNorm (fun x => g x - ⨍ y in cube z s, g y) n (volume.restrict (cube z s)) ^ n
            ≤ (B * (volume (cube z s)) ^ (1 / (n : ℝ))) ^ n := by
              gcongr
              exact hfin n hn1
          _ = B ^ n * volume (cube z s) := by rw [mul_pow, hVn]
      have h3 : t ^ n * (volume.restrict (cube z s)) {x | t ≤ ‖g x - ⨍ y in cube z s, g y‖ₑ} ≤
          B ^ n * volume (cube z s) := h1.trans h2
      have htn0 : t ^ n ≠ 0 := pow_ne_zero _ ht0
      have htnt : t ^ n ≠ ⊤ := ENNReal.pow_ne_top htt
      calc (volume.restrict (cube z s)) {x | t ≤ ‖g x - ⨍ y in cube z s, g y‖ₑ}
          = (t ^ n)⁻¹ * (t ^ n *
              (volume.restrict (cube z s)) {x | t ≤ ‖g x - ⨍ y in cube z s, g y‖ₑ}) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel htn0 htnt, one_mul]
        _ ≤ (t ^ n)⁻¹ * (B ^ n * volume (cube z s)) := by gcongr
        _ = (B / t) ^ n * volume (cube z s) := by
            rw [div_eq_mul_inv, mul_pow, ENNReal.inv_pow]
            ring
  have hae : ∀ᵐ x ∂(volume.restrict (cube z s)),
      ‖g x - ⨍ y in cube z s, g y‖ₑ ≤ B := by
    have h2 : ∀ᵐ x ∂(volume.restrict (cube z s)), ∀ k : ℕ,
        ‖g x - ⨍ y in cube z s, g y‖ₑ < B + ((k : ℝ≥0∞) + 1)⁻¹ := by
      rw [ae_all_iff]
      intro k
      have hk1 : (k : ℝ≥0∞) + 1 ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top k, ENNReal.one_ne_top⟩
      have hpos : (0 : ℝ≥0∞) < ((k : ℝ≥0∞) + 1)⁻¹ := ENNReal.inv_pos.2 hk1
      have hne : B + ((k : ℝ≥0∞) + 1)⁻¹ ≠ ⊤ :=
        ENNReal.add_ne_top.2 ⟨hBt, ENNReal.inv_ne_top.2 (by simp)⟩
      have h0 := key (B + ((k : ℝ≥0∞) + 1)⁻¹) (ENNReal.lt_add_right hBt hpos.ne') hne
      rw [measure_eq_zero_iff_ae_notMem] at h0
      filter_upwards [h0] with x hx
      exact not_le.1 hx
    filter_upwards [h2] with x hx
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt (a := (ε : ℝ≥0∞)) (by simpa using hε.ne')
    refine (hx k).le.trans ?_
    gcongr
    exact (ENNReal.inv_le_inv.2 (le_self_add)).trans hk.le
  rw [eLpNorm_exponent_top hmeash]
  exact eLpNormEssSup_le_of_ae_enorm_bound hae

/-! ## The Poincaré inequality on a cube for `sobolevSeminorm` -/

/-- **The Poincaré inequality on a cube** (Proposition B.11 on the cubes `z + s □₀` used in the
proofs of Lemmas 6.8 and 6.9). For `1 ≤ p ≤ ∞` and `α ∈ [0, 1]` there is `C(α, p, d) > 0` such
that, for every cube `Q = cube z s`, `s > 0`, and every `g ∈ L^p(Q)` (with weak gradient `Dg` in `Q`
if `α = 1`),
`‖g - (g)_Q‖_{L^p(Q)} ≤ C s^α [g]_{W^{α,p}(Q)}`,
where the seminorm is `sobolevSeminorm α p Q g Dg` of `Statements.lean`. -/
theorem exists_eLpNorm_sub_setAverage_cube_le {α : ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Vec d) (s : ℝ), 0 < s → ∀ (g : Vec d → ℝ) (Dg : Vec d → Vec d),
      MemLp g p (volume.restrict (cube z s)) → (α = 1 → HasWeakGradient (cube z s) g Dg) →
      eLpNorm (fun x => g x - ⨍ y in cube z s, g y) p (volume.restrict (cube z s)) ≤
        ENNReal.ofReal (C * s ^ α) * sobolevSeminorm α p (cube z s) g Dg := by
  rcases hα0.eq_or_lt with h0 | h0
  · -- `α = 0`
    refine ⟨2, two_pos, fun z s hs g Dg hg _ => ?_⟩
    rw [sobolevSeminorm_of_eq_zero h0.symm, ← h0, Real.rpow_zero, mul_one,
      ENNReal.ofReal_ofNat]
    exact eLpNorm_sub_setAverage_cube_le_two_mul hp hs hg
  rcases lt_or_ge α 1 with h1 | h1
  · -- `0 < α < 1`
    by_cases hpt : p = ⊤
    · subst hpt
      refine ⟨Real.sqrt d ^ α + 1, by positivity, fun z s hs g Dg hg _ => ?_⟩
      rw [sobolevSeminorm_of_pos_of_lt_one h0 h1]
      refine (eLpNorm_top_sub_setAverage_cube_le_fractional h0 hs hg).trans ?_
      gcongr
      linarith
    · have hα' : 0 < 1 - α := by linarith
      refine ⟨(Real.sqrt d ^ ((d : ℝ) + α * p.toReal) / (1 - α)) ^ (1 / p.toReal) + 1,
        add_pos_of_nonneg_of_pos (Real.rpow_nonneg (div_nonneg
          (Real.rpow_nonneg (Real.sqrt_nonneg _) _) hα'.le) _) one_pos, fun z s hs g Dg hg _ => ?_⟩
      rw [sobolevSeminorm_of_pos_of_lt_one h0 h1]
      refine (eLpNorm_sub_setAverage_cube_le_fractional_of_ne_top h0 h1 hp hpt hs hg).trans ?_
      gcongr
      linarith
  · -- `α = 1`
    have hα : α = 1 := le_antisymm hα1 h1
    have hC : 2 ^ d * Real.sqrt d ≤ 2 ^ d * (Real.sqrt d + 1) := by gcongr; linarith
    have hC0 : 0 < 2 ^ d * (Real.sqrt d + 1) := by positivity
    refine ⟨2 ^ d * (Real.sqrt d + 1), hC0, fun z s hs g Dg hg hDg => ?_⟩
    have hDg' := hDg hα
    rw [sobolevSeminorm_of_one_le h1, hα, Real.rpow_one]
    by_cases hpt : p = ⊤
    · subst hpt
      exact eLpNorm_top_sub_setAverage_cube_le_gradient hs hC hC0 hg hDg'
    · exact eLpNorm_sub_setAverage_cube_le_gradient_of_ne_top hs hC hC0 hp hpt hg hDg'

/-- **Sum of the Poincaré inequalities over the cubes of the lattice** (the step of the proofs of
Lemmas 6.8 and 6.9 combining Proposition B.11 with the bounded overlap of the cubes
`z + κ ε □₀`). With the constant `C(α, p, d)` of `exists_eLpNorm_sub_setAverage_cube_le`, for
`1 ≤ p < ∞`, every set `S` of lattice points `z ∈ εℤ^d` whose cubes `z + κ ε □₀` lie in `V`, and
`g ∈ L^p(V)` (with weak gradient `Dg` in `V` if `α = 1`),
`∑_{z ∈ S} ‖g - (g)_{z + κ ε □₀}‖_{L^p(z + κ ε □₀)}^p ≤
  (C (κ ε)^α)^p ⌈κ⌉₊^d [g]_{W^{α,p}(V)}^p`. -/
theorem tsum_eLpNorm_sub_setAverage_cube_rpow_le {α : ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ε κ : ℝ), 0 < ε → 0 < κ → ∀ (S : Set (LatticeIndex d))
      (V : Set (Vec d)), (∀ n : S, cube (ε • latticeShift n.1) (κ * ε) ⊆ V) →
      ∀ (g : Vec d → ℝ) (Dg : Vec d → Vec d), MemLp g p (volume.restrict V) →
      (α = 1 → HasWeakGradient V g Dg) →
      ∑' n : S, eLpNorm (fun x => g x - ⨍ y in cube (ε • latticeShift n.1) (κ * ε), g y) p
          (volume.restrict (cube (ε • latticeShift n.1) (κ * ε))) ^ p.toReal ≤
        ENNReal.ofReal ((C * (κ * ε) ^ α) ^ p.toReal) * ((⌈κ⌉₊ ^ d : ℕ) : ℝ≥0∞) *
          sobolevSeminorm α p V g Dg ^ p.toReal := by
  obtain ⟨C, hC0, hC⟩ := exists_eLpNorm_sub_setAverage_cube_le (d := d) hp hα0 hα1
  have hp1 : 1 ≤ p.toReal := by
    have := ENNReal.toReal_mono hpt hp
    simpa using this
  have hp0 : 0 < p.toReal := by linarith
  refine ⟨C, hC0, fun ε κ hε hκ S V hSV g Dg hg hDg => ?_⟩
  have hs : 0 < κ * ε := mul_pos hκ hε
  have h1 : ∀ n : S, eLpNorm (fun x => g x - ⨍ y in cube (ε • latticeShift n.1) (κ * ε), g y) p
        (volume.restrict (cube (ε • latticeShift n.1) (κ * ε))) ^ p.toReal ≤
      ENNReal.ofReal ((C * (κ * ε) ^ α) ^ p.toReal) *
        sobolevSeminorm α p (cube (ε • latticeShift n.1) (κ * ε)) g Dg ^ p.toReal := by
    intro n
    have h2 := hC (ε • latticeShift n.1) (κ * ε) hs g Dg
      (hg.mono_measure (Measure.restrict_mono (hSV n) le_rfl))
      (fun h => (hDg h).mono (hSV n))
    calc _ ≤ (ENNReal.ofReal (C * (κ * ε) ^ α) *
          sobolevSeminorm α p (cube (ε • latticeShift n.1) (κ * ε)) g Dg) ^ p.toReal :=
        ENNReal.rpow_le_rpow h2 hp0.le
      _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
          ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hC0.le (Real.rpow_nonneg hs.le _)) hp0.le]
  have h3 := tsum_sobolevSeminorm_rpow_le hε κ (S := S) (V := V) (fun n => cube (ε • latticeShift n.1)
    (κ * ε)) (fun n => Set.subset_inter le_rfl (hSV n)) hp0 hα0 g Dg
    (fun _ => hg.aestronglyMeasurable)
    (fun h => aestronglyMeasurable_euclideanNorm_of_hasWeakGradient
      (hDg (le_antisymm hα1 h)))
  calc _ ≤ ∑' n : S, ENNReal.ofReal ((C * (κ * ε) ^ α) ^ p.toReal) *
        sobolevSeminorm α p (cube (ε • latticeShift n.1) (κ * ε)) g Dg ^ p.toReal :=
      ENNReal.tsum_le_tsum h1
    _ = ENNReal.ofReal ((C * (κ * ε) ^ α) ^ p.toReal) *
        ∑' n : S, sobolevSeminorm α p (cube (ε • latticeShift n.1) (κ * ε)) g Dg ^ p.toReal :=
      ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal ((C * (κ * ε) ^ α) ^ p.toReal) *
        (((⌈κ⌉₊ ^ d : ℕ) : ℝ≥0∞) * sobolevSeminorm α p V g Dg ^ p.toReal) := by gcongr
    _ = _ := by ring

end QSH
