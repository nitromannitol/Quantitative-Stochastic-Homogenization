import QuantitativeStochasticHomogenization.Ch07.Sec01.Statements
import QuantitativeStochasticHomogenization.Ch03.Sec02.Theorem33
import QuantitativeStochasticHomogenization.Ch03.Sec03.Theorem38Round

/-!
# The 2-Lipschitz minimal scale of Remark 3.13

Armstrong-Kuusi-Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Remark 3.13 (stationary extension of `X_s`, the bound (3.84)), applied to Theorem 3.3.

The scale `X₀` of Theorem 3.3 (`theorem_3_3`) controls the Lipschitz estimate (3.17)-(3.18) on
balls centred at the origin. Translating the coefficient field by a lattice vector `k` gives the
estimate on balls centred at `k` above `X₀(T_k a)` (`LipschitzEstimateAt.of_translate`). The scale
of Remark 3.13 is taken in its lattice form
`X(x) = inf_{k ∈ ℤ^d} (3 + 2|x - k| + X₀(T_k a))`,
an infimum over a countable family, which makes the joint measurability immediate. It is
2-Lipschitz (3.84), at least `1`, and at most `3 + 2√d + X₀(T_{⌊x⌉} a)`, which gives the `O_s`
bound at every `x`.
The Lipschitz estimate on balls centred at `x` above `X(x)` follows from the estimate at a lattice
point `k` with `X₀(T_k a) + 2|x - k| ≤ X(x)` by the comparison of the balls `B_r(x) ⊆ B_{2r}(k)` and
`B_{R/2}(k) ⊆ B_R(x)` (`LipschitzEstimateAt.of_nearby_centre`), as in the book.

## Main results

* `LipschitzEstimateAt`: the estimate (3.17)-(3.18) on balls centred at one point above a scale;
* `LipschitzEstimateAt.of_translate`, `LipschitzEstimateAt.of_nearby_centre`;
* `lipschitzScale_exists`: `lipschitzScale_exists_statement`.
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-- **The Lipschitz estimate (3.17)-(3.18) on balls centred at `x` above the scale `t`**, with
constant `C`: the statement of `LipschitzEstimateAbove` at the single centre `x`. -/
def LipschitzEstimateAt (a : Vec d → Mat d) (x : Vec d) (t C : ℝ) : Prop :=
  ∀ R : ℝ, t ≤ R → ∀ (u : Vec d → ℝ) (g : Vec d → Vec d),
    MemLp u 2 (volume.restrict (ball x R)) →
    (∀ i, MemLp (fun y => g y i) 2 (volume.restrict (ball x R))) →
    HasWeakGradient (ball x R) u g →
    HasWeakDivergence (ball x R) (fun y => (a y).mulVec (g y)) (fun _ => 0) →
    ∀ r : ℝ, 0 < r → t ≤ r → r ≤ R →
      1 / r * scalarRms volume (ball x r) (fun y => u y - ⨍ z in ball x r, u z) ≤
          C / R * scalarRms volume (ball x R) (fun y => u y - ⨍ z in ball x R, u z) ∧
        scalarRms volume (ball x r) u ≤ C * scalarRms volume (ball x R) u

theorem lipschitzEstimateAbove_iff (a : Vec d → Mat d) (ρ : Vec d → ℝ) (C : ℝ) :
    LipschitzEstimateAbove a ρ C ↔ ∀ x, LipschitzEstimateAt a x (ρ x) C := Iff.rfl

/-- **Translation**: the estimate for `T_v a` on balls centred at the origin is the estimate for `a`
on balls centred at `v`. -/
theorem LipschitzEstimateAt.of_translate {a : CoefficientField d Λ} {v : Vec d} {t C : ℝ}
    (h : LipschitzEstimateAt (translate v a).field 0 t C) : LipschitzEstimateAt a.field v t C := by
  intro R hR u g hu hg hgrad hdiv r hr htr hrR
  have hsol : IsSolutionBallAt a v R u := ⟨hu, g, hg, hgrad, hdiv⟩
  obtain ⟨hu', g', hg', hgrad', hdiv'⟩ := (isSolutionBall_translate_iff a v R u).2 hsol
  obtain ⟨k1, k2⟩ := h R hR (fun y => u (v + y)) g' hu' hg' hgrad' hdiv' r hr htr hrR
  have hav : ∀ ρ : ℝ, ⨍ z in ball (0 : Vec d) ρ, u (v + z) = ⨍ z in ball v ρ, u z := fun ρ =>
    setAverage_ball_add (c := v) (z := v) (z' := 0) (by simp) ρ u
  have e1 : ∀ ρ : ℝ, scalarRms volume (ball 0 ρ) (fun y => u (v + y) - ⨍ z in ball 0 ρ, u (v + z)) =
      scalarRms volume (ball v ρ) (fun y => u y - ⨍ z in ball v ρ, u z) := fun ρ => by
    rw [hav ρ]
    exact scalarRms_translate_ball v ρ (fun y => u y - ⨍ z in ball v ρ, u z)
  have e2 : ∀ ρ : ℝ, scalarRms volume (ball 0 ρ) (fun y => u (v + y)) =
      scalarRms volume (ball v ρ) u := fun ρ => scalarRms_translate_ball v ρ u
  refine ⟨?_, ?_⟩
  · rw [← e1 r, ← e1 R]
    exact k1
  · rw [← e2 r, ← e2 R]
    exact k2

private theorem ball_subset_ball_of_norm_sub_le {x v : Vec d} {c r ρ : ℝ}
    (h : euclideanNorm (x - v) ≤ c) (hρ : r + c ≤ ρ) : ball x r ⊆ ball v ρ := fun y hy => by
  have h1 : euclideanNorm (y - v) < r + c := ball_subset_ball_add_of_euclideanNorm_le h hy
  show euclideanNorm (y - v) < ρ
  linarith

private theorem ball_subset_ball_of_radius_le {x : Vec d} {r ρ : ℝ} (h : r ≤ ρ) :
    ball x r ⊆ ball x ρ := fun y hy => by
  have h1 : euclideanNorm (y - x) < r := hy
  show euclideanNorm (y - x) < ρ
  linarith

/-- The normalized `L²` norm on `B_r(z)` is at most `√(K^d)` times that on a larger ball `B_ρ(z')`
with `ρ ≤ K r`. -/
private theorem scalarRms_ball_le_sqrt_pow {z z' : Vec d} {r ρ K : ℝ} (hr : 0 < r) (hrρ : r ≤ ρ)
    (hρK : ρ ≤ K * r) (hsub : ball z r ⊆ ball z' ρ) {f : Vec d → ℝ}
    (hf : MemLp f 2 (volume.restrict (ball z' ρ))) :
    scalarRms volume (ball z r) f ≤ Real.sqrt (K ^ d) * scalarRms volume (ball z' ρ) f := by
  refine (scalarRms_ball_le_of_subset hr hsub hf).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (scalarRms_nonneg _ _))
  rw [← div_pow]
  exact pow_le_pow_left₀ (div_nonneg (hr.le.trans hrρ) hr.le) ((div_le_iff₀ hr).2 hρK) d

private theorem one_div_mul_le_div_mul_iff {r R A B K : ℝ} (hr : 0 < r) (hR : 0 < R) :
    1 / r * A ≤ K / R * B ↔ A * R ≤ K * B * r := by
  rw [div_mul_eq_mul_div, one_mul, div_mul_eq_mul_div, div_le_div_iff₀ hr hR]

/-- **The comparison of balls of Remark 3.13**: if the estimate holds on balls centred at `v` above
`ρ ≥ 0` with constant `C ≥ 0`, and `ρ + 2|x - v| ≤ t`, then it holds on balls centred at `x` above
`t` with constant `4 · 2^d (C + 1)`. For `r ≤ R/4` this uses `B_r(x) ⊆ B_{2r}(v)` and
`B_{R/2}(v) ⊆ B_R(x)`; for `r > R/4` it is the comparison of `B_r(x)` with `B_R(x)`. -/
theorem LipschitzEstimateAt.of_nearby_centre {a : CoefficientField d Λ} {x v : Vec d}
    {ρ t C : ℝ} (h : LipschitzEstimateAt a.field v ρ C) (hC : 0 ≤ C) (hρ : 0 ≤ ρ)
    (hρt : ρ + 2 * euclideanNorm (x - v) ≤ t) :
    LipschitzEstimateAt a.field x t (4 * 2 ^ d * (C + 1)) := by
  intro R hR u g hu hg hgrad hdiv r hr htr hrR
  have hD0 : 0 ≤ euclideanNorm (x - v) := euclideanNorm_nonneg _
  have hR0 : 0 < R := hr.trans_le hrR
  have hsol : IsSolutionBallAt a x R u := ⟨hu, g, hg, hgrad, hdiv⟩
  have h2d : (0 : ℝ) < 2 ^ d := by positivity
  have hsub3 : ball x r ⊆ ball x R := ball_subset_ball_of_radius_le hrR
  have hur : MemLp u 2 (volume.restrict (ball x r)) :=
    hu.mono_measure (Measure.restrict_mono hsub3 le_rfl)
  set M := ⨍ z in ball x R, u z
  have hB0 : 0 ≤ scalarRms volume (ball x R) (fun y => u y - M) := scalarRms_nonneg _ _
  have hU0 : 0 ≤ scalarRms volume (ball x R) u := scalarRms_nonneg _ _
  have hA0 := scalarRms_sub_setAverage_le_sub_const (volume_ball_ne_top' x r) hur M
  rw [one_div_mul_le_div_mul_iff hr hR0]
  by_cases hcase : 4 * r ≤ R
  · -- `r ≤ R/4`: balls centred at `v`
    have hvx : euclideanNorm (v - x) ≤ euclideanNorm (x - v) := by rw [euclideanNorm_sub_comm]
    have hsub1 : ball x r ⊆ ball v (2 * r) := ball_subset_ball_of_norm_sub_le le_rfl (by linarith)
    have hsub2 : ball v (R / 2) ⊆ ball x R := ball_subset_ball_of_norm_sub_le hvx (by linarith)
    obtain ⟨hu', g', hg', hgrad', hdiv'⟩ := hsol.mono hsub2
    obtain ⟨hA, hB⟩ := h (R / 2) (by linarith) u g' hu' hg' hgrad' hdiv' (2 * r) (by linarith)
      (by linarith) (by linarith)
    have huv : MemLp u 2 (volume.restrict (ball v (2 * r))) :=
      hu'.mono_measure (Measure.restrict_mono (ball_subset_ball_of_radius_le (by linarith)) le_rfl)
    obtain ⟨s2, hs2⟩ : ∃ s2 : ℝ, s2 = Real.sqrt (2 ^ d) := ⟨_, rfl⟩
    have hs20 : 0 ≤ s2 := by rw [hs2]; exact Real.sqrt_nonneg _
    have hs2sq : s2 * s2 = 2 ^ d := by rw [hs2]; exact Real.mul_self_sqrt h2d.le
    have t1 := scalarRms_ball_le_sqrt_pow (K := 2) hr (by linarith) le_rfl hsub1 huv
    have t2 := scalarRms_ball_le_sqrt_pow (K := 2) (by linarith : (0 : ℝ) < R / 2) (by linarith)
      (by linarith) hsub2 hu
    rw [← hs2] at t1 t2
    refine ⟨?_, ?_⟩
    · set m := ⨍ z in ball v (2 * r), u z
      have s2' := scalarRms_ball_le_sqrt_pow (K := 2) (f := fun y => u y - m) hr (by linarith)
        le_rfl hsub1 (huv.sub (memLp_const m))
      have s1 := scalarRms_sub_setAverage_le_sub_const (volume_ball_ne_top' x r) hur m
      have s3 := scalarRms_sub_setAverage_le_sub_const (volume_ball_ne_top' v (R / 2)) hu' M
      have s4 := scalarRms_ball_le_sqrt_pow (K := 2) (f := fun y => u y - M)
        (by linarith : (0 : ℝ) < R / 2) (by linarith) (by linarith) hsub2 (hu.sub (memLp_const M))
      rw [← hs2] at s2' s4
      rw [one_div_mul_le_div_mul_iff (by linarith) (by linarith)] at hA
      have hQ : scalarRms volume (ball v (2 * r)) (fun y => u y - m) * R ≤
          4 * C * scalarRms volume (ball v (R / 2)) (fun y => u y - ⨍ z in ball v (R / 2), u z) *
            r := by linarith
      calc scalarRms volume (ball x r) (fun y => u y - ⨍ z in ball x r, u z) * R
          ≤ (s2 * scalarRms volume (ball v (2 * r)) (fun y => u y - m)) * R :=
            mul_le_mul_of_nonneg_right (s1.trans s2') hR0.le
        _ = s2 * (scalarRms volume (ball v (2 * r)) (fun y => u y - m) * R) := by ring
        _ ≤ s2 * (4 * C * scalarRms volume (ball v (R / 2))
              (fun y => u y - ⨍ z in ball v (R / 2), u z) * r) :=
            mul_le_mul_of_nonneg_left hQ hs20
        _ ≤ s2 * (4 * C * (s2 * scalarRms volume (ball x R) (fun y => u y - M)) * r) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (s3.trans s4) (by linarith)) hr.le) hs20
        _ = 4 * C * (s2 * s2) * scalarRms volume (ball x R) (fun y => u y - M) * r := by ring
        _ = 4 * C * 2 ^ d * scalarRms volume (ball x R) (fun y => u y - M) * r := by rw [hs2sq]
        _ ≤ 4 * 2 ^ d * (C + 1) * scalarRms volume (ball x R) (fun y => u y - M) * r := by
            nlinarith [mul_nonneg (mul_nonneg h2d.le hB0) hr.le]
    · calc scalarRms volume (ball x r) u
          ≤ s2 * scalarRms volume (ball v (2 * r)) u := t1
        _ ≤ s2 * (C * scalarRms volume (ball v (R / 2)) u) := mul_le_mul_of_nonneg_left hB hs20
        _ ≤ s2 * (C * (s2 * scalarRms volume (ball x R) u)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left t2 hC) hs20
        _ = C * (s2 * s2) * scalarRms volume (ball x R) u := by ring
        _ = C * 2 ^ d * scalarRms volume (ball x R) u := by rw [hs2sq]
        _ ≤ 4 * 2 ^ d * (C + 1) * scalarRms volume (ball x R) u := by
            nlinarith [mul_nonneg h2d.le hU0, mul_nonneg (mul_nonneg hC h2d.le) hU0]
  · -- `r > R/4`: the balls `B_r(x)` and `B_R(x)` are comparable
    have h4 : Real.sqrt ((4 : ℝ) ^ d) = 2 ^ d := by
      rw [show (4 : ℝ) ^ d = (2 ^ d) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
      exact Real.sqrt_sq h2d.le
    have hR4 : R ≤ 4 * r := by linarith
    have a2 := scalarRms_ball_le_sqrt_pow (K := 4) (f := fun y => u y - M) hr hrR hR4 hsub3
      (hu.sub (memLp_const M))
    have b2 := scalarRms_ball_le_sqrt_pow (K := 4) hr hrR hR4 hsub3 hu
    rw [h4] at a2 b2
    refine ⟨?_, ?_⟩
    · calc scalarRms volume (ball x r) (fun y => u y - ⨍ z in ball x r, u z) * R
          ≤ 2 ^ d * scalarRms volume (ball x R) (fun y => u y - M) * R :=
            mul_le_mul_of_nonneg_right (hA0.trans a2) hR0.le
        _ ≤ 2 ^ d * scalarRms volume (ball x R) (fun y => u y - M) * (4 * r) :=
            mul_le_mul_of_nonneg_left hR4 (mul_nonneg h2d.le hB0)
        _ ≤ 4 * 2 ^ d * (C + 1) * scalarRms volume (ball x R) (fun y => u y - M) * r := by
            nlinarith [mul_nonneg (mul_nonneg (mul_nonneg h2d.le hC) hB0) hr.le]
    · calc scalarRms volume (ball x r) u ≤ 2 ^ d * scalarRms volume (ball x R) u := b2
        _ ≤ 4 * 2 ^ d * (C + 1) * scalarRms volume (ball x R) u := by
            nlinarith [mul_nonneg h2d.le hU0, mul_nonneg (mul_nonneg hC h2d.le) hU0]

private theorem continuous_euclideanNorm_sub_const (v : Vec d) :
    Continuous fun x : Vec d => euclideanNorm (x - v) := by
  have h : Continuous (euclideanNorm (d := d)) := by
    unfold euclideanNorm euclideanSq dot
    fun_prop
  exact h.comp (continuous_id.sub continuous_const)

/-- **The 2-Lipschitz scale of Remark 3.13 for Theorem 3.3**, with (3.84). The scale is
`X(a, x) = inf_{k ∈ ℤ^d} (3 + 2|x - k| + X₀(T_k a))` with `X₀` the scale of Theorem 3.3; the
constants are `CX = 2 · 2^{1/s} max(C, (3 + 2√d)/(log 2)^{1/s})` and `CL = 4 · 2^d (C + 1)`, with
`C` the constant of Theorem 3.3. -/
theorem lipschitzScale_exists : lipschitzScale_exists_statement := by
  intro d Λ s hd hΛ hs hsd
  obtain ⟨C, hC, h33⟩ := theorem_3_3 hd hΛ hs hsd
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 3 + 2 * Real.sqrt d := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  have hl : 0 < Real.log 2 ^ s⁻¹ := Real.rpow_pos_of_pos (Real.log_pos one_lt_two) _
  have hmx : 0 < max C (c / Real.log 2 ^ s⁻¹) := lt_max_of_lt_left hC
  refine ⟨2 * (2 ^ s⁻¹ * max C (c / Real.log 2 ^ s⁻¹)), 4 * 2 ^ d * (C + 1), by positivity,
    by positivity, fun P hP => ?_⟩
  obtain ⟨X₀, hX₀, hX1, hae⟩ := h33 P hP
  have : IsProbabilityMeasure P := hP.1
  have hTmp : ∀ k : LatticeIndex d, MeasurePreserving (translate (latticeShift k)) P P :=
    fun k => ⟨measurable_translateCoefficient _, hP.2.1 k⟩
  obtain ⟨F, hFe⟩ : ∃ F : CoefficientField d Λ → Vec d → LatticeIndex d → ℝ, ∀ a x k,
      F a x k = 3 + 2 * euclideanNorm (x - latticeShift k) + X₀ (translate (latticeShift k) a) :=
    ⟨_, fun _ _ _ => rfl⟩
  have hF1 : ∀ a x k, 4 ≤ F a x k := fun a x k => by
    have h1 := hX1 (translate (latticeShift k) a)
    have h2 := euclideanNorm_nonneg (x - latticeShift k)
    rw [hFe]
    linarith
  have hbdd : ∀ a x, BddBelow (Set.range (F a x)) := fun a x =>
    ⟨4, by rintro _ ⟨k, rfl⟩; exact hF1 a x k⟩
  have hmeas : Measurable (Function.uncurry fun a x => ⨅ k, F a x k) := by
    have hk : ∀ k : LatticeIndex d, Measurable fun q : CoefficientField d Λ × Vec d =>
        F q.1 q.2 k := fun k => by
      simp only [hFe]
      have h1 : Measurable fun q : CoefficientField d Λ × Vec d =>
          euclideanNorm (q.2 - latticeShift k) :=
        (continuous_euclideanNorm_sub_const (latticeShift k)).measurable.comp measurable_snd
      have h2 : Measurable fun q : CoefficientField d Λ × Vec d =>
          X₀ (translate (latticeShift k) q.1) :=
        (hX₀.1.comp (measurable_translateCoefficient _)).comp measurable_fst
      exact (measurable_const.add (h1.const_mul 2)).add h2
    exact Measurable.iInf hk
  refine ⟨fun a x => ⨅ k, F a x k, hmeas, fun x => ?_, fun a x => ?_, fun a x y => ?_, ?_⟩
  · -- the `O_s` bound at `x`, from `X(x) ≤ 3 + 2√d + X₀(T_{⌊x⌉} a)`
    have h2 : OsBound P (fun _ : CoefficientField d Λ => c) s (c / Real.log 2 ^ s⁻¹) :=
      osBound_of_le_const measurable_const hs hc0 (Filter.Eventually.of_forall fun _ => le_rfl)
    have hmax := ((osBound_max hX₀ h2).comp_measurePreserving
      (hTmp (latticeRound x))).const_mul two_pos
    refine hmax.of_le hmeas.of_uncurry_right fun a => ?_
    have hk := ciInf_le (hbdd a x) (latticeRound x)
    rw [hFe] at hk
    have hr := euclideanNorm_sub_latticeRound_le x
    have hm1 := le_max_left (X₀ (translate (latticeShift (latticeRound x)) a)) c
    have hm2 := le_max_right (X₀ (translate (latticeShift (latticeRound x)) a)) c
    show (⨅ k, F a x k) ≤ 2 * max (X₀ (translate (latticeShift (latticeRound x)) a)) c
    linarith
  · exact le_ciInf fun k => by linarith [hF1 a x k]
  · -- (3.84)
    have key : ∀ x y : Vec d, (⨅ k, F a x k) ≤ (⨅ k, F a y k) + 2 * euclideanNorm (x - y) := by
      intro x y
      have : (⨅ k, F a x k) - 2 * euclideanNorm (x - y) ≤ ⨅ k, F a y k := by
        refine le_ciInf fun k => ?_
        have h1 := ciInf_le (hbdd a x) k
        rw [hFe] at h1 ⊢
        have h2 := euclideanNorm_add_le (x - y) (y - latticeShift k)
        rw [sub_add_sub_cancel] at h2
        linarith
      linarith
    show |(⨅ k, F a x k) - ⨅ k, F a y k| ≤ 2 * euclideanNorm (x - y)
    rw [abs_sub_le_iff]
    exact ⟨by linarith [key x y], by linarith [key y x, euclideanNorm_sub_comm x y]⟩
  · -- the Lipschitz estimate above the scale at every centre
    have hae0 : ∀ᵐ a ∂P, LipschitzEstimateAt a.field 0 (X₀ a) C := by
      filter_upwards [hae] with a ha
      intro R hR u g hu hg hgrad hdiv r _ htr hrR
      exact ha R hR u g hu hg hgrad hdiv r htr hrR
    have hall : ∀ᵐ a ∂P, ∀ k : LatticeIndex d,
        LipschitzEstimateAt a.field (latticeShift k) (X₀ (translate (latticeShift k) a)) C :=
      ae_all_iff.2 fun k => by
        filter_upwards [(hTmp k).quasiMeasurePreserving.ae hae0] with a ha
        exact ha.of_translate
    filter_upwards [hall] with a ha
    refine (lipschitzEstimateAbove_iff _ _ _).2 fun x => ?_
    obtain ⟨k, hk⟩ := exists_lt_of_ciInf_lt (lt_add_one (⨅ k, F a x k))
    rw [hFe] at hk
    have hX1k := hX1 (translate (latticeShift k) a)
    refine LipschitzEstimateAt.of_nearby_centre (ha k) hC.le (by linarith) ?_
    show _ ≤ ⨅ k, F a x k
    linarith

end QSH
