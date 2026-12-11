import QuantitativeStochasticHomogenization.Ch09.Sec01.Lemma93Step2
import QuantitativeStochasticHomogenization.Ch09.Sec01.Lemma93Gradient

/-!
# Lemma 9.3, Step 3: the gradient estimate (9.19)

Armstrong–Kuusi–Mourrat, proof of Lemma 9.3, Step 3 (AKM.txt 21860-21880): "It is straightforward
to obtain from the construction above, (9.15), (9.17) and the triangle inequality that ...
`‖∇P(t, x, ·) − ∇P̃_r(t, x, ·)‖_{L̲²(B_√t(y))} ⩽ C t^{-1/2-d/2} exp(−(r² + |x − y|²)/(Ct))` (9.19)".

Since `∑_k ψ(x − rk) = 1`,
`∇P − ∇P̃_r = ∑_k ψ(x − rk) v_k` with
`v_k = ζ_k (∇P − ∇P_k) + (1 − ζ_k) ∇P − P_k ∇ζ_k` (`ζ_k = ζ(· − rk)`, `P_k = P_{rk,6r}`), and
`|∑_k ψ_k v_k|² ⩽ ∑_k ψ_k |v_k|²` (`ψ_k ⩾ 0`, Jensen). The three terms: (9.17) for `∇P − ∇P_k`
(`exists_greenGradient_sub_ball_sqrt_le`); `(1 − ζ_k)∇P` and `∇ζ_k` vanish unless
`|y' − x| > 3r` (`three_mul_lt_of_not_inner`), where (9.9) and (E.7) give the factor
`exp(−r²/(Ct))`; `|∇ζ_k| ⩽ C/r` (`exists_euclideanSq_gradient_shiftedCutoff_le`).
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

section Algebra

/-- **Jensen for `|·|²`**: `|∑_k w_k v_k|² ⩽ ∑_k w_k |v_k|²` for weights `w_k ⩾ 0` of sum `1`. -/
theorem euclideanSq_sum_smul_le_jensen {ι : Type*} (W : Finset ι) (w : ι → ℝ)
    (hw0 : ∀ k ∈ W, 0 ≤ w k) (hw1 : ∑ k ∈ W, w k = 1) (v : ι → Vec d) :
    euclideanSq (∑ k ∈ W, w k • v k) ≤ ∑ k ∈ W, w k * euclideanSq (v k) := by
  have key : ∀ i : Fin d, (∑ k ∈ W, w k * v k i) ^ 2 ≤ ∑ k ∈ W, w k * v k i ^ 2 := fun i => by
    have := (even_two.convexOn_pow (𝕜 := ℝ)).map_sum_le hw0 hw1 (p := fun k => v k i)
      (fun _ _ => mem_univ _)
    simpa [smul_eq_mul] using this
  calc euclideanSq (∑ k ∈ W, w k • v k) = ∑ i, (∑ k ∈ W, w k * v k i) ^ 2 := by
        simp only [euclideanSq, dot, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sq]
    _ ≤ ∑ i, ∑ k ∈ W, w k * v k i ^ 2 := Finset.sum_le_sum fun i _ => key i
    _ = ∑ k ∈ W, w k * euclideanSq (v k) := by
        rw [Finset.sum_comm]
        simp only [euclideanSq, dot, Finset.mul_sum, sq]

/-- **The `L²(B)` bound of a convex combination** from bounds of its terms. -/
theorem lintegral_euclideanSq_sum_smul_le {ι : Type*} (W : Finset ι) (w : ι → ℝ)
    (hw0 : ∀ k ∈ W, 0 ≤ w k) (hw1 : ∑ k ∈ W, w k = 1) (v : ι → Vec d → Vec d)
    (hv : ∀ k ∈ W, Measurable (v k)) {B : Set (Vec d)} {A : ℝ≥0∞}
    (hA : ∀ k ∈ W, w k ≠ 0 → ∫⁻ y in B, ENNReal.ofReal (euclideanSq (v k y)) ≤ A) :
    ∫⁻ y in B, ENNReal.ofReal (euclideanSq (∑ k ∈ W, w k • v k y)) ≤ A := by
  have hm : ∀ k ∈ W, Measurable fun y => ENNReal.ofReal (euclideanSq (v k y)) := fun k hk =>
    ENNReal.measurable_ofReal.comp (continuous_euclideanSq.measurable.comp (hv k hk))
  calc ∫⁻ y in B, ENNReal.ofReal (euclideanSq (∑ k ∈ W, w k • v k y))
      ≤ ∫⁻ y in B, ∑ k ∈ W, ENNReal.ofReal (w k) * ENNReal.ofReal (euclideanSq (v k y)) := by
        refine lintegral_mono fun y => ?_
        refine (ENNReal.ofReal_le_ofReal (euclideanSq_sum_smul_le_jensen W w hw0 hw1 _)).trans_eq ?_
        rw [ENNReal.ofReal_sum_of_nonneg fun k hk => mul_nonneg (hw0 k hk) (euclideanSq_nonneg' _)]
        exact Finset.sum_congr rfl fun k hk => ENNReal.ofReal_mul (hw0 k hk)
    _ = ∑ k ∈ W, ENNReal.ofReal (w k) * ∫⁻ y in B, ENNReal.ofReal (euclideanSq (v k y)) := by
        rw [lintegral_finsetSum' _ fun k hk => ((hm k hk).const_mul _).aemeasurable]
        exact Finset.sum_congr rfl fun k hk => lintegral_const_mul _ (hm k hk)
    _ ≤ ∑ k ∈ W, ENNReal.ofReal (w k) * A := by
        refine Finset.sum_le_sum fun k hk => ?_
        by_cases h0 : w k = 0
        · simp [h0]
        · exact mul_le_mul_of_nonneg_left (hA k hk h0) zero_le
    _ = A := by
        rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg hw0, hw1, ENNReal.ofReal_one, one_mul]

/-- `|u + v + w|² ⩽ 3(|u|² + |v|² + |w|²)`. -/
theorem euclideanSq_add_three_le (u v w : Vec d) :
    euclideanSq (u + v + w) ≤ 3 * (euclideanSq u + euclideanSq v + euclideanSq w) := by
  simp only [euclideanSq, dot, Pi.add_apply, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by
    nlinarith [sq_nonneg (u i - v i), sq_nonneg (v i - w i), sq_nonneg (u i - w i)]

end Algebra

section Cutoff

/-- **`|∇ζ(· − rk)| ⩽ C/r`** with `C` independent of `r` and `k` (AKM.txt 21843-21845:
"`‖∇ζ‖_{L∞} ⩽ Cr⁻¹`"). -/
theorem exists_euclideanSq_gradient_shiftedCutoff_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → ∀ (k : LatticeIndex d) (y : Vec d),
      euclideanSq (gradient (shiftedCutoff r k) y) ≤ (C / r) ^ 2 := by
  have hb : ∀ i : Fin d, ∃ C, ∀ z : Vec d, ‖coordinateDerivative i (latticeCutoff 1) z‖ ≤ C := by
    intro i
    refine (continuous_coordinateDerivative (contDiff_latticeCutoff 1) i
      ).bounded_above_of_compact_support ?_
    exact ((hasCompactSupport_latticeCutoff one_pos).fderiv (𝕜 := ℝ)).comp_left
      (g := fun L : Vec d →L[ℝ] ℝ => L (unitVector i)) (by simp)
  choose C hC using hb
  set C₀ := ∑ i, |C i| with hC₀
  have hC₀0 : 0 ≤ C₀ := Finset.sum_nonneg fun i _ => abs_nonneg _
  refine ⟨Real.sqrt d * C₀, by positivity, fun r hr k y => ?_⟩
  have hi : ∀ i, |gradient (shiftedCutoff r k) y i| ≤ C₀ / r := fun i => by
    have htr : coordinateDerivative i (shiftedCutoff r k) y =
        coordinateDerivative i (latticeCutoff r) (y - r • latticeShift k) := by
      simp only [coordinateDerivative]
      rw [show shiftedCutoff r k = fun z => latticeCutoff r (z - r • latticeShift k) from rfl,
        fderiv_comp_sub (f := latticeCutoff r)]
    show |coordinateDerivative i (shiftedCutoff r k) y| ≤ C₀ / r
    rw [htr, coordinateDerivative_latticeCutoff hr.ne', abs_mul, abs_inv, abs_of_pos hr,
      div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hr.le)
    have h1 := hC i (r⁻¹ • (y - r • latticeShift k))
    rw [Real.norm_eq_abs] at h1
    exact h1.trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun j => |C j|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ i)))
  have hsum : euclideanSq (gradient (shiftedCutoff r k) y) ≤ d * (C₀ / r) ^ 2 := by
    calc euclideanSq (gradient (shiftedCutoff r k) y)
        = ∑ i, |gradient (shiftedCutoff r k) y i| ^ 2 := by
          simp only [euclideanSq, dot, sq, abs_mul_abs_self]
      _ ≤ ∑ _i : Fin d, (C₀ / r) ^ 2 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (abs_nonneg _) (hi i) 2
      _ = d * (C₀ / r) ^ 2 := by simp
  refine hsum.trans (le_of_eq ?_)
  rw [mul_div_assoc, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]

/-- On `{|(y − rk)_i| < 4r ∀ i}` the cutoff `ζ(· − rk)` is `1` and its gradient vanishes. -/
theorem shiftedCutoff_eq_one_of_inner {r : ℝ} (hr : 0 < r) {k : LatticeIndex d} {y : Vec d}
    (h : ∀ i, |(y - r • latticeShift k) i| < 4 * r) : shiftedCutoff r k y = 1 :=
  latticeCutoff_eq_one hr fun i => by
    simp only [Pi.zero_apply, sub_zero]
    linarith [h i]

theorem gradient_shiftedCutoff_eq_zero_of_inner {r : ℝ} (hr : 0 < r) {k : LatticeIndex d}
    {y : Vec d} (h : ∀ i, |(y - r • latticeShift k) i| < 4 * r) :
    gradient (shiftedCutoff r k) y = 0 := by
  have hc : ∀ i : Fin d, Continuous fun z : Vec d => |(z - r • latticeShift k) i| := fun i =>
    ((continuous_apply i).comp (continuous_id.sub continuous_const)).abs
  have hev : shiftedCutoff r k =ᶠ[nhds y] fun _ => 1 := by
    filter_upwards [Filter.eventually_all.2 fun i =>
      (hc i).continuousAt.eventually (gt_mem_nhds (h i))] with z hz
    exact shiftedCutoff_eq_one_of_inner hr hz
  funext j
  simp only [gradient, coordinateDerivative, hev.fderiv_eq, fderiv_const_apply, Pi.zero_apply,
    zero_apply]

/-- Outside `{|(y' − rk)_i| < 4r ∀ i}`, for `ψ(x − rk) ≠ 0`: `|y' − x| > 3r`. -/
theorem three_mul_lt_of_not_inner {r : ℝ} (hr : 0 < r) {x y' : Vec d} {k : LatticeIndex d}
    (hk : latticePartition r (x - r • latticeShift k) ≠ 0)
    (h : ¬ ∀ i, |(y' - r • latticeShift k) i| < 4 * r) : 3 * r < euclideanNorm (y' - x) := by
  simp only [not_forall, not_lt] at h
  obtain ⟨i, hi⟩ := h
  have hx := abs_sub_lt_of_latticePartition_ne_zero hr hk i
  have hc := abs_coord_le_euclideanNorm (y' - x) i
  have : (y' - x) i = (y' - r • latticeShift k) i - (x - r • latticeShift k) i := by
    simp only [Pi.sub_apply]; ring
  rw [this] at hc
  have := abs_sub_abs_le_abs_sub ((y' - r • latticeShift k) i) ((x - r • latticeShift k) i)
  linarith

end Cutoff

section Terms

/-- `t^{-1/2-d/2} = t^{-d/2}/√t`. -/
theorem rpow_neg_half_sub_eq {t : ℝ} (ht : 0 < t) :
    t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) = t ^ (-(d : ℝ) / 2) / Real.sqrt t := by
  rw [show -(1 / 2 : ℝ) - (d : ℝ) / 2 = -(d : ℝ) / 2 + -(1 / 2) by ring,
    Real.rpow_add ht, Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow,
    div_eq_mul_inv (t ^ (-(d : ℝ) / 2)) (Real.sqrt t)]

/-- **`∇P` on `{|y' − x| > 3r}`** ((9.9), AKM.txt 21803-21813): on the balls `B_{√t/8}(z)`, the
part of `|∇_yP(t, x, ·)|²` on `{|y' − x| > 3r}` carries the factor
`exp(−(r² + |x − z|²)/(Kt))`: it vanishes for `z ∈ B_{2r}(x)`, and otherwise `|x − z| ⩾ 2r`. -/
theorem exists_lintegral_ball_greenGradient_outer_le (hE1 : propositionE1_statement d Λ)
    (hΛ : 1 ≤ Λ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (a : CoefficientField d Λ) (P : ℝ → Vec d → Vec d → ℝ)
      (DxP DyP : ℝ → Vec d → Vec d → Vec d), IsParabolicGreenFunction a P DxP DyP →
      Measurable (fun p : ℝ × Vec d × Vec d => DyP p.1 p.2.1 p.2.2) →
      (∀ t : ℝ, 0 < t → ∀ x : Vec d, HasWeakGradient univ (P t x) (DyP t x)) →
      ∀ (r : ℝ) (x : Vec d), 0 < r → ∀ t ∈ Ioc (0 : ℝ) (r ^ 2), ∀ z : Vec d,
        ∫⁻ y' in ball z (Real.sqrt t / 8), {y' | 3 * r < euclideanNorm (y' - x)}.indicator
            (fun y' => ENNReal.ofReal (euclideanSq (DyP t x y'))) y' ≤
          ENNReal.ofReal (volume.real (ball (0 : Vec d) (Real.sqrt t / 8)) *
            (K * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) *
              Real.exp (-(r ^ 2 + euclideanSq (x - z)) / (K * t))) ^ 2) := by
  obtain ⟨K₉, hK₉, h99⟩ := exists_greenGradient_ball_bound hE1 hΛ
  have hΛ0 : 0 < Λ := by linarith
  refine ⟨max (2 ^ d * K₉) (10 * Λ), lt_of_lt_of_le (by positivity) (le_max_right _ _), ?_⟩
  intro a P DxP DyP hP hmP hwP r x hr t ht z
  have ht0 : 0 < t := ht.1
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht0
  have hstr : Real.sqrt t ≤ r := by
    rw [← Real.sqrt_sq hr.le]; exact Real.sqrt_le_sqrt ht.2
  set R := Real.sqrt t / 8 with hRdef
  have hR : 0 < R := by positivity
  set T := t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) with hTdef
  have hT : 0 ≤ T := Real.rpow_nonneg ht0.le _
  set X := euclideanSq (x - z) with hX
  have hA : 0 ≤ r ^ 2 + X := add_nonneg (sq_nonneg r) (euclideanSq_nonneg' _)
  by_cases hz : z ∈ ball x (2 * r)
  · have h0 : ∀ y' ∈ ball z R, {y' | 3 * r < euclideanNorm (y' - x)}.indicator
        (fun y' => ENNReal.ofReal (euclideanSq (DyP t x y'))) y' = 0 := fun y' hy' =>
      indicator_of_notMem (fun h => by
        have h1 := euclideanNorm_add_le' (y' - z) (z - x)
        rw [sub_add_sub_cancel] at h1
        have h2 : euclideanNorm (y' - z) < R := hy'
        have h3 : euclideanNorm (z - x) < 2 * r := hz
        have h4 : 3 * r < euclideanNorm (y' - x) := h
        rw [hRdef] at h2
        linarith) _
    rw [setLIntegral_congr_fun (isOpen_ball z R).measurableSet h0]
    simp
  · set Y := K₉ * t ^ (-(d : ℝ) / 2) * Real.exp (-(2 * Λ)⁻¹ * X / (4 * t)) / Real.sqrt t
      with hY
    have hY0 : 0 ≤ Y := by positivity
    have hsub : ball z R ⊆ ball z (Real.sqrt t / 4) := fun w hw =>
      lt_of_lt_of_le hw (show R ≤ Real.sqrt t / 4 by rw [hRdef]; linarith)
    have h9 := h99 a P DxP DyP hP hmP hwP t ht0 x z
    have hVR : volume.real (ball (0 : Vec d) (Real.sqrt t / 4)) =
        2 ^ d * volume.real (ball (0 : Vec d) R) := by
      rw [measureReal_def, measureReal_def,
        show Real.sqrt t / 4 = 2 * R by rw [hRdef]; ring, volume_ball_mul 0 (by norm_num) hR,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    have hX4 : 4 * r ^ 2 ≤ X := by
      have h1 : 2 * r ≤ euclideanNorm (z - x) := not_lt.1 hz
      rw [hX, euclideanSq_sub_comm_l93, euclideanSq_eq_euclideanNorm_sq]
      nlinarith
    have hexp : Real.exp (-(2 * Λ)⁻¹ * X / (4 * t)) ≤
        Real.exp (-(r ^ 2 + X) / (10 * Λ * t)) := by
      refine Real.exp_le_exp.2 ?_
      rw [show -(2 * Λ)⁻¹ * X / (4 * t) = -(X / (8 * Λ * t)) by field_simp; ring_nf, neg_div,
        neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hX4 (by positivity : (0 : ℝ) ≤ Λ * t)]
    have hYle : Y ≤ K₉ * T * Real.exp (-(r ^ 2 + X) / (10 * Λ * t)) := by
      rw [hY, hTdef, rpow_neg_half_sub_eq ht0]
      have : 0 ≤ K₉ * (t ^ (-(d : ℝ) / 2) / Real.sqrt t) := by positivity
      calc K₉ * t ^ (-(d : ℝ) / 2) * Real.exp (-(2 * Λ)⁻¹ * X / (4 * t)) / Real.sqrt t
          = K₉ * (t ^ (-(d : ℝ) / 2) / Real.sqrt t) * Real.exp (-(2 * Λ)⁻¹ * X / (4 * t)) := by
            ring
        _ ≤ K₉ * (t ^ (-(d : ℝ) / 2) / Real.sqrt t) *
              Real.exp (-(r ^ 2 + X) / (10 * Λ * t)) := mul_le_mul_of_nonneg_left hexp this
    have hfin : 2 ^ d * K₉ * T * Real.exp (-(r ^ 2 + X) / (10 * Λ * t)) ≤
        max (2 ^ d * K₉) (10 * Λ) * T * Real.exp (-(r ^ 2 + X) / (max (2 ^ d * K₉) (10 * Λ) * t)) :=
      gaussian_factor_mono (le_max_left _ _) (by positivity) (le_max_right _ _) hT hA ht0
    calc ∫⁻ y' in ball z R, {y' | 3 * r < euclideanNorm (y' - x)}.indicator
            (fun y' => ENNReal.ofReal (euclideanSq (DyP t x y'))) y'
        ≤ ∫⁻ y' in ball z (Real.sqrt t / 4), ENNReal.ofReal (euclideanSq (DyP t x y')) :=
          (lintegral_mono fun y' => indicator_le_self _ _ y').trans (lintegral_mono_set hsub)
      _ ≤ ENNReal.ofReal (volume.real (ball (0 : Vec d) (Real.sqrt t / 4)) * Y ^ 2) := h9
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hVR]
          have hV0 : 0 ≤ volume.real (ball (0 : Vec d) R) := measureReal_nonneg
          have h2d : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
          have hY2 : Y ^ 2 ≤ (K₉ * T * Real.exp (-(r ^ 2 + X) / (10 * Λ * t))) ^ 2 :=
            pow_le_pow_left₀ hY0 hYle 2
          have hZ0 : 0 ≤ K₉ * T * Real.exp (-(r ^ 2 + X) / (10 * Λ * t)) := by positivity
          have hF2 := pow_le_pow_left₀ (by positivity) hfin 2
          calc 2 ^ d * volume.real (ball (0 : Vec d) R) * Y ^ 2
              ≤ 2 ^ d * volume.real (ball (0 : Vec d) R) *
                  (K₉ * T * Real.exp (-(r ^ 2 + X) / (10 * Λ * t))) ^ 2 := by gcongr
            _ ≤ (2 ^ d) ^ 2 * volume.real (ball (0 : Vec d) R) *
                  (K₉ * T * Real.exp (-(r ^ 2 + X) / (10 * Λ * t))) ^ 2 := by
                gcongr; nlinarith
            _ = volume.real (ball (0 : Vec d) R) *
                  (2 ^ d * K₉ * T * Real.exp (-(r ^ 2 + X) / (10 * Λ * t))) ^ 2 := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hF2 hV0

/-- **`P_k ∇ζ_k`** (AKM.txt 21843-21848 and (E.7)): `∇ζ(· − rk)` vanishes unless `|y' − x| > 3r`
(for `ψ(x − rk) ≠ 0`), where (E.7) for the Green function `P` of any field gives the factor
`exp(−r²/(Ct))`, and `|∇ζ| ⩽ C/r ⩽ C/√t`; centred at `y` for `y' ∈ B_√t(y)`. -/
theorem exists_euclideanSq_green_smul_gradient_cutoff_le (hE1 : propositionE1_statement d Λ)
    (hΛ : 1 ≤ Λ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (b : CoefficientField d Λ) (P : ℝ → Vec d → Vec d → ℝ)
      (DxP DyP : ℝ → Vec d → Vec d → Vec d), IsParabolicGreenFunction b P DxP DyP →
      ∀ (r : ℝ) (x : Vec d), 0 < r → ∀ t ∈ Ioc (0 : ℝ) (r ^ 2), ∀ k : LatticeIndex d,
      latticePartition r (x - r • latticeShift k) ≠ 0 → ∀ y y' : Vec d,
      y' ∈ ball y (Real.sqrt t) →
        euclideanSq (P t x y' • gradient (shiftedCutoff r k) y') ≤
          (K * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) *
            Real.exp (-(r ^ 2 + euclideanSq (x - y)) / (K * t))) ^ 2 := by
  obtain ⟨Cf, hCf⟩ := greenBounds_of_propositionE1 hE1
  obtain ⟨Cζ, hCζ, hζ⟩ := exists_euclideanSq_gradient_shiftedCutoff_le (d := d)
  have hΛ0 : 0 < Λ := by linarith
  have hα : (2 * Λ)⁻¹ ∈ Ioo (0 : ℝ) Λ⁻¹ :=
    ⟨by positivity, inv_strictAnti₀ hΛ0 (by linarith)⟩
  set c := |Cf (2 * Λ)⁻¹| + 1 with hc
  have hc0 : 0 < c := by positivity
  set K₀ := c * Cζ * Real.exp (1 / (10 * Λ)) with hK₀
  set K := max K₀ (20 * Λ) with hK
  have hK0 : 0 < K := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨K, hK0, ?_⟩
  intro b P DxP DyP hP r x hr t ht k hk y y' hy'
  have ht0 : 0 < t := ht.1
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht0
  have hstr : Real.sqrt t ≤ r := by
    rw [← Real.sqrt_sq hr.le]; exact Real.sqrt_le_sqrt ht.2
  set T := t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) with hTdef
  have hT : 0 ≤ T := Real.rpow_nonneg ht0.le _
  set X := euclideanSq (x - y) with hX
  have hA : 0 ≤ r ^ 2 + X := add_nonneg (sq_nonneg r) (euclideanSq_nonneg' _)
  by_cases hin : ∀ i, |(y' - r • latticeShift k) i| < 4 * r
  · rw [gradient_shiftedCutoff_eq_zero_of_inner hr hin, smul_zero]
    have : euclideanSq (0 : Vec d) = 0 := by simp [euclideanSq, dot]
    rw [this]
    positivity
  · have hout := three_mul_lt_of_not_inner hr hk hin
    set X' := euclideanSq (x - y') with hX'
    have hX9 : 9 * r ^ 2 < X' := by
      rw [hX', euclideanSq_sub_comm_l93, euclideanSq_eq_euclideanNorm_sq]; nlinarith
    have hyy : euclideanSq (y' - y) ≤ t := by
      have h1 : euclideanNorm (y' - y) < Real.sqrt t := hy'
      have h0 : 0 ≤ euclideanNorm (y' - y) := Real.sqrt_nonneg _
      rw [euclideanSq_eq_euclideanNorm_sq]
      have : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht0.le
      nlinarith
    have htri := euclideanSq_sub_le_two_mid x y y'
    have hP7 := (hCf b P DxP DyP hP _ hα t ht0 x y').1
    set e := Real.exp (-(2 * Λ)⁻¹ * X' / (4 * t)) with he
    have hPc : |P t x y'| ≤ c * t ^ (-(d : ℝ) / 2) * e := by
      refine hP7.trans ?_
      have : Cf (2 * Λ)⁻¹ ≤ c := (le_abs_self _).trans (by linarith)
      have hp : 0 ≤ t ^ (-(d : ℝ) / 2) * e := by positivity
      nlinarith
    have hg' : euclideanSq (gradient (shiftedCutoff r k) y') ≤ (Cζ / Real.sqrt t) ^ 2 :=
      (hζ r hr k y').trans (pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_left hCζ hst hstr) 2)
    have hexp : e ≤ Real.exp (1 / (10 * Λ)) * Real.exp (-(r ^ 2 + X) / (20 * Λ * t)) := by
      rw [he, ← Real.exp_add]
      refine Real.exp_le_exp.2 (le_of_sub_nonneg ?_)
      have hcalc : 1 / (10 * Λ) + -(r ^ 2 + X) / (20 * Λ * t) - -(2 * Λ)⁻¹ * X' / (4 * t) =
          (4 * t - 2 * (r ^ 2 + X) + 5 * X') / (40 * Λ * t) := by
        field_simp
        ring_nf
      rw [hcalc]
      refine div_nonneg ?_ (by positivity)
      nlinarith
    have hP2 : P t x y' ^ 2 ≤ (c * t ^ (-(d : ℝ) / 2) * e) ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) hPc 2
      rwa [sq_abs] at this
    rw [euclideanSq_smul_l93]
    have hfin : K₀ * T * Real.exp (-(r ^ 2 + X) / (20 * Λ * t)) ≤
        K * T * Real.exp (-(r ^ 2 + X) / (K * t)) :=
      gaussian_factor_mono (le_max_left _ _) (by positivity) (le_max_right _ _) hT hA ht0
    calc P t x y' ^ 2 * euclideanSq (gradient (shiftedCutoff r k) y')
        ≤ (c * t ^ (-(d : ℝ) / 2) * e) ^ 2 * (Cζ / Real.sqrt t) ^ 2 :=
          mul_le_mul hP2 hg' (euclideanSq_nonneg' _) (sq_nonneg _)
      _ = (c * Cζ * T * e) ^ 2 := by
          rw [hTdef, rpow_neg_half_sub_eq ht0]; ring
      _ ≤ (K₀ * T * Real.exp (-(r ^ 2 + X) / (20 * Λ * t))) ^ 2 := by
          refine pow_le_pow_left₀ (by positivity) ?_ 2
          rw [hK₀]
          have : 0 ≤ c * Cζ * T := by positivity
          calc c * Cζ * T * e
              ≤ c * Cζ * T * (Real.exp (1 / (10 * Λ)) *
                  Real.exp (-(r ^ 2 + X) / (20 * Λ * t))) := mul_le_mul_of_nonneg_left hexp this
            _ = _ := by ring
      _ ≤ (K * T * Real.exp (-(r ^ 2 + X) / (K * t))) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hfin 2

end Terms

section Estimate919

/-- **(9.19)** (AKM.txt 21860-21880): for `t ∈ (0, r²]` and every `y`,
`∫_{B_√t(y)} |∇_yP(t, x, ·) − ∇_yP̃_r(t, x, ·)|² ⩽ |B_√t| (K t^{-1/2-d/2} e^{-(r²+|x−y|²)/(Kt)})²`,
from (9.15) for the `P_{rk,6r}` with `ψ(x − rk) ≠ 0` (hypothesis, in the form of
`abs_green_sub_preLocalizedGreen_le`), (9.17) (`exists_greenGradient_sub_ball_sqrt_le`; `a = a_k` on
`B_{3r}(x) ⊆ rk + 12r□₀`), (9.9) and (E.7). `∇P − ∇P̃_r = ∑_k ψ_k v_k` with
`v_k = ζ_k(∇P − ∇P_k) + (1 − ζ_k)∇P − P_k∇ζ_k`, and Jensen (`lintegral_euclideanSq_sum_smul_le`). -/
theorem exists_lintegral_ball_greenGradient_sub_preLocalized_le
    (hE1 : propositionE1_statement d Λ) (hΛ : 1 ≤ Λ) (hd : 0 < d) {C₁ : ℝ} (hC₁ : 0 < C₁) :
    ∃ K : ℝ, 0 < K ∧ ∀ (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
      (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d),
      (∀ a, IsParabolicGreenFunction a (G a) (DxG a) (DyG a)) →
      (∀ a, ∀ t : ℝ, 0 < t → ∀ x : Vec d, HasWeakGradient univ (G a t x) (DyG a t x)) →
      Measurable (fun p : CoefficientField d Λ × ℝ × Vec d × Vec d =>
        G p.1 p.2.1 p.2.2.1 p.2.2.2) →
      Measurable (fun p : CoefficientField d Λ × ℝ × Vec d × Vec d =>
        DyG p.1 p.2.1 p.2.2.1 p.2.2.2) →
      ∀ (a : CoefficientField d Λ) (r : ℝ) (x : Vec d), 0 < r →
      (∀ k ∈ latticeWindowVec r x, latticePartition r (x - r • latticeShift k) ≠ 0 →
        ∀ s ∈ Ioc (0 : ℝ) (r ^ 2), ∀ z : Vec d,
          |G a s x z - G (modifiedField hΛ (measurableSet_localizationBox r k) a) s x z| ≤
            C₁ * s ^ (-(d : ℝ) / 2) * Real.exp (-(r ^ 2 + euclideanSq (x - z)) / (C₁ * s))) →
      ∀ t ∈ Ioc (0 : ℝ) (r ^ 2), ∀ y : Vec d,
        ∫⁻ y' in ball y (Real.sqrt t), ENNReal.ofReal
            (euclideanSq (DyG a t x y' - preLocalizedGreenGrad hΛ G DyG r a t x y')) ≤
          volume (ball y (Real.sqrt t)) * ENNReal.ofReal ((K * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) *
            Real.exp (-(r ^ 2 + euclideanSq (x - y)) / (K * t))) ^ 2) := by
  obtain ⟨K₁₇, hK₁₇, h917⟩ := exists_greenGradient_sub_ball_sqrt_le hE1 hΛ hd hC₁
  obtain ⟨Ko, hKo, hout⟩ := exists_lintegral_ball_greenGradient_outer_le hE1 hΛ
  obtain ⟨K₃, hK₃, h3⟩ := exists_euclideanSq_green_smul_gradient_cutoff_le hE1 hΛ
  set Ko' := max ((9 / 8 : ℝ) ^ d * Ko * Real.exp (2 / Ko)) (2 * Ko) with hKo'
  have hKo'0 : 0 < Ko' := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  set Ks := max (max K₁₇ Ko') K₃ with hKs
  have h1s : K₁₇ ≤ Ks := (le_max_left _ _).trans (le_max_left _ _)
  have h2s : Ko' ≤ Ks := (le_max_right _ _).trans (le_max_left _ _)
  have h3s : K₃ ≤ Ks := le_max_right _ _
  have hKs0 : 0 < Ks := hK₃.trans_le h3s
  refine ⟨3 * Ks, by positivity, ?_⟩
  intro G DxG DyG hG hw hmG hmD a r x hr h915 t ht y
  have ht0 : 0 < t := ht.1
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht0
  set T := t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) with hTdef
  have hT : 0 ≤ T := Real.rpow_nonneg ht0.le _
  set X := euclideanSq (x - y) with hX
  have hA : 0 ≤ r ^ 2 + X := add_nonneg (sq_nonneg r) (euclideanSq_nonneg' _)
  set B := ball y (Real.sqrt t) with hBdef
  have hBm : MeasurableSet B := (isOpen_ball y _).measurableSet
  set W := latticeWindowVec r x with hW
  set ψ : LatticeIndex d → ℝ := fun k => latticePartition r (x - r • latticeShift k) with hψ
  set b : LatticeIndex d → CoefficientField d Λ :=
    fun k => modifiedField hΛ (measurableSet_localizationBox r k) a with hb
  -- measurability
  have hmGf : ∀ c : CoefficientField d Λ, Measurable fun y' => G c t x y' := fun c =>
    hmG.comp (measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk
      measurable_id)))
  have hmDf : ∀ c : CoefficientField d Λ, Measurable fun y' => DyG c t x y' := fun c =>
    hmD.comp (measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk
      measurable_id)))
  have hmD3 : ∀ c : CoefficientField d Λ,
      Measurable fun p : ℝ × Vec d × Vec d => DyG c p.1 p.2.1 p.2.2 := fun c =>
    hmD.comp (measurable_const.prodMk measurable_id)
  have hcζ : ∀ k : LatticeIndex d, Continuous (shiftedCutoff r k) := fun k =>
    (contDiff_shiftedCutoff r k (n := 1)).continuous
  have hcg : ∀ k : LatticeIndex d, Continuous (gradient (shiftedCutoff r k)) := fun k =>
    continuous_pi fun i => continuous_coordinateDerivative (contDiff_shiftedCutoff r k) i
  -- the terms `v_k`
  set v : LatticeIndex d → Vec d → Vec d := fun k y' =>
    shiftedCutoff r k y' • (DyG a t x y' - DyG (b k) t x y') +
      (1 - shiftedCutoff r k y') • DyG a t x y' +
      (-G (b k) t x y') • gradient (shiftedCutoff r k) y' with hv
  have hvm : ∀ k ∈ W, Measurable (v k) := fun k _ =>
    (((hcζ k).measurable.smul ((hmDf a).sub (hmDf (b k)))).add
      ((measurable_const.sub (hcζ k).measurable).smul (hmDf a))).add
      ((hmGf (b k)).neg.smul (hcg k).measurable)
  have hid : ∀ y', DyG a t x y' - preLocalizedGreenGrad hΛ G DyG r a t x y' =
      ∑ k ∈ W, ψ k • v k y' := by
    intro y'
    rw [preLocalizedGreenGrad_eq_sum hΛ G DyG hr.ne' a t x y']
    have h1 : DyG a t x y' = ∑ k ∈ W, ψ k • DyG a t x y' := by
      rw [← Finset.sum_smul, sum_latticeWindowVec_latticePartition hr x, one_smul]
    conv_lhs => rw [h1]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← smul_sub]
    congr 1
    ext i
    simp only [hv, hb, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  -- the bound of each term
  set E := Real.exp (-(r ^ 2 + X) / (Ks * t)) with hE
  set q := ENNReal.ofReal ((Ks * T * E) ^ 2) with hq
  have hS : MeasurableSet {y' : Vec d | 3 * r < euclideanNorm (y' - x)} :=
    (isOpen_lt continuous_const
      (continuous_euclideanNorm_vec.comp (continuous_id.sub continuous_const))).measurableSet
  have hterm : ∀ k ∈ W, ψ k ≠ 0 →
      ∫⁻ y' in B, ENNReal.ofReal (euclideanSq (v k y')) ≤
        volume B * ENNReal.ofReal ((3 * Ks * T * Real.exp (-(r ^ 2 + X) / (3 * Ks * t))) ^ 2) := by
    intro k hk hψk
    set f₁ : Vec d → ℝ≥0∞ := fun y' =>
      ENNReal.ofReal (euclideanSq (DyG a t x y' - DyG (b k) t x y')) with hf₁
    set f₂ : Vec d → ℝ≥0∞ := {y' : Vec d | 3 * r < euclideanNorm (y' - x)}.indicator
      (fun y' => ENNReal.ofReal (euclideanSq (DyG a t x y'))) with hf₂
    set f₃ : Vec d → ℝ≥0∞ := fun y' =>
      ENNReal.ofReal (euclideanSq (G (b k) t x y' • gradient (shiftedCutoff r k) y')) with hf₃
    have hm₁ : Measurable f₁ := ENNReal.measurable_ofReal.comp
      (continuous_euclideanSq.measurable.comp ((hmDf a).sub (hmDf (b k))))
    have hm₂ : Measurable f₂ := (ENNReal.measurable_ofReal.comp
      (continuous_euclideanSq.measurable.comp (hmDf a))).indicator hS
    -- pointwise
    have hpt : ∀ y', ENNReal.ofReal (euclideanSq (v k y')) ≤ 3 * (f₁ y' + f₂ y' + f₃ y') := by
      intro y'
      have hζ0 := latticeCutoff_nonneg r (y' - r • latticeShift k)
      have hζ1 := latticeCutoff_le_one r (y' - r • latticeShift k)
      have hζ0' : 0 ≤ shiftedCutoff r k y' := hζ0
      have hζ1' : shiftedCutoff r k y' ≤ 1 := hζ1
      have e1 : euclideanSq (shiftedCutoff r k y' • (DyG a t x y' - DyG (b k) t x y')) ≤
          euclideanSq (DyG a t x y' - DyG (b k) t x y') := by
        rw [euclideanSq_smul_l93]
        have h0 := euclideanSq_nonneg' (DyG a t x y' - DyG (b k) t x y')
        have : shiftedCutoff r k y' ^ 2 ≤ 1 := by nlinarith
        nlinarith
      have e2 : ENNReal.ofReal (euclideanSq ((1 - shiftedCutoff r k y') • DyG a t x y')) ≤
          f₂ y' := by
        rw [euclideanSq_smul_l93]
        by_cases hin : ∀ i, |(y' - r • latticeShift k) i| < 4 * r
        · rw [shiftedCutoff_eq_one_of_inner hr hin, sub_self]
          simp
        · have hy' : y' ∈ {y' : Vec d | 3 * r < euclideanNorm (y' - x)} :=
            three_mul_lt_of_not_inner hr hψk hin
          rw [hf₂, indicator_of_mem hy']
          refine ENNReal.ofReal_le_ofReal ?_
          have h0 := euclideanSq_nonneg' (DyG a t x y')
          have : (1 - shiftedCutoff r k y') ^ 2 ≤ 1 := by nlinarith
          nlinarith
      have e3 : euclideanSq ((-G (b k) t x y') • gradient (shiftedCutoff r k) y') =
          euclideanSq (G (b k) t x y' • gradient (shiftedCutoff r k) y') := by
        rw [euclideanSq_smul_l93, euclideanSq_smul_l93, neg_sq]
      have h3l := euclideanSq_add_three_le
        (shiftedCutoff r k y' • (DyG a t x y' - DyG (b k) t x y'))
        ((1 - shiftedCutoff r k y') • DyG a t x y')
        ((-G (b k) t x y') • gradient (shiftedCutoff r k) y')
      rw [e3] at h3l
      have n1 := euclideanSq_nonneg' (shiftedCutoff r k y' • (DyG a t x y' - DyG (b k) t x y'))
      have n2 := euclideanSq_nonneg' ((1 - shiftedCutoff r k y') • DyG a t x y')
      have n3 := euclideanSq_nonneg' (G (b k) t x y' • gradient (shiftedCutoff r k) y')
      calc ENNReal.ofReal (euclideanSq (v k y'))
          ≤ ENNReal.ofReal (3 * (euclideanSq (shiftedCutoff r k y' •
              (DyG a t x y' - DyG (b k) t x y')) +
              euclideanSq ((1 - shiftedCutoff r k y') • DyG a t x y') +
              euclideanSq (G (b k) t x y' • gradient (shiftedCutoff r k) y'))) :=
            ENNReal.ofReal_le_ofReal h3l
        _ = 3 * (ENNReal.ofReal (euclideanSq (shiftedCutoff r k y' •
              (DyG a t x y' - DyG (b k) t x y'))) +
              ENNReal.ofReal (euclideanSq ((1 - shiftedCutoff r k y') • DyG a t x y')) +
              f₃ y') := by
            rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (by positivity) n3,
              ENNReal.ofReal_add n1 n2, ENNReal.ofReal_ofNat]
        _ ≤ 3 * (f₁ y' + f₂ y' + f₃ y') := by
            gcongr
            exact ENNReal.ofReal_le_ofReal e1
    -- the three integrals
    have hab : ∀ z ∈ ball x (3 * r), a z = (b k) z := fun z hz => by
      refine (modifiedField_apply_of_mem hΛ (measurableSet_localizationBox r k) a ?_).symm
      intro i
      have h1 := abs_coord_le_euclideanNorm (z - x) i
      have h2 : euclideanNorm (z - x) < 3 * r := hz
      have h3 := abs_sub_lt_of_latticePartition_ne_zero hr hψk i
      have h4 : z i - (r • latticeShift k) i = (z - x) i + (x - r • latticeShift k) i := by
        simp only [Pi.sub_apply]; ring
      rw [h4]
      calc |(z - x) i + (x - r • latticeShift k) i|
          ≤ |(z - x) i| + |(x - r • latticeShift k) i| := abs_add_le _ _
        _ < 12 * r / 2 := by linarith
    have I₁ : ∫⁻ y' in B, f₁ y' ≤ volume B * q := by
      refine (h917 a (b k) (G a) (G (b k)) (DxG a) (DyG a) (DxG (b k)) (DyG (b k)) (hG a)
        (hG (b k)) (hmD3 a) (hmD3 (b k)) (hw a) (hw (b k)) r x hr hab (h915 k hk hψk) t ht y).trans
        (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity)
          (gaussian_factor_mono h1s hK₁₇ h1s hT hA ht0) 2)) zero_le)
    have I₂ : ∫⁻ y' in B, f₂ y' ≤ volume B * q := by
      refine (lintegral_ball_sqrt_le_of_small hm₂ ht0 x y hKo hT
        fun z _ => hout a (G a) (DxG a) (DyG a) (hG a) (hmD3 a) (hw a) r x hr t ht z).trans
        (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity)
          ?_ 2)) zero_le)
      calc (9 / 8 : ℝ) ^ d * Ko * Real.exp (2 / Ko) * T * Real.exp (-(r ^ 2 + X) / (2 * Ko * t))
          ≤ Ko' * T * Real.exp (-(r ^ 2 + X) / (Ko' * t)) :=
            gaussian_factor_mono (le_max_left _ _) (by positivity) (le_max_right _ _) hT hA ht0
        _ ≤ Ks * T * E := gaussian_factor_mono h2s hKo'0 h2s hT hA ht0
    have I₃ : ∫⁻ y' in B, f₃ y' ≤ volume B * q := by
      calc ∫⁻ y' in B, f₃ y' ≤ ∫⁻ _ in B, q := by
            refine setLIntegral_mono measurable_const fun y' hy' => ?_
            refine ENNReal.ofReal_le_ofReal ((h3 (b k) (G (b k)) (DxG (b k)) (DyG (b k)) (hG (b k))
              r x hr t ht k hψk y y' hy').trans (pow_le_pow_left₀ (by positivity) ?_ 2))
            exact gaussian_factor_mono h3s hK₃ h3s hT hA ht0
        _ = volume B * q := by rw [setLIntegral_const, mul_comm]
    calc ∫⁻ y' in B, ENNReal.ofReal (euclideanSq (v k y'))
        ≤ ∫⁻ y' in B, 3 * (f₁ y' + f₂ y' + f₃ y') := lintegral_mono hpt
      _ = 3 * ((∫⁻ y' in B, f₁ y') + (∫⁻ y' in B, f₂ y') + ∫⁻ y' in B, f₃ y') := by
          rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
            lintegral_add_left (f := fun y' => f₁ y' + f₂ y') (hm₁.add hm₂),
            lintegral_add_left hm₁]
      _ ≤ 3 * (volume B * q + volume B * q + volume B * q) := by gcongr
      _ = volume B * ENNReal.ofReal ((3 * Ks * T * E) ^ 2) := by
          rw [hq, show (3 * Ks * T * E) ^ 2 = 9 * (Ks * T * E) ^ 2 by ring,
            ENNReal.ofReal_mul (by norm_num)]
          rw [show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, ENNReal.ofReal_natCast]
          ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal
            (pow_le_pow_left₀ (by positivity) ?_ 2)) zero_le
          rw [hE]
          exact gaussian_factor_mono le_rfl hKs0 (by linarith) hT hA ht0
  rw [show (fun y' => ENNReal.ofReal (euclideanSq (DyG a t x y' -
      preLocalizedGreenGrad hΛ G DyG r a t x y'))) =
      fun y' => ENNReal.ofReal (euclideanSq (∑ k ∈ W, ψ k • v k y')) from
      funext fun y' => by rw [hid y']]
  exact lintegral_euclideanSq_sum_smul_le W ψ (fun k _ => latticePartition_nonneg _ _)
    (sum_latticeWindowVec_latticePartition hr x) v hvm hterm

end Estimate919

section Integrability

theorem sq_apply_le_euclideanSq_l93 (v : Vec d) (i : Fin d) : v i ^ 2 ≤ euclideanSq v := by
  simp only [euclideanSq, dot]
  rw [sq]
  exact Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg (v j))
    (Finset.mem_univ i)

/-- (E.7) with `α = (2Λ)⁻¹`, uniformly in the field, at a fixed time `t > 0`. -/
theorem exists_abs_green_le_gaussian (hE1 : propositionE1_statement d Λ) (hΛ : 1 ≤ Λ)
    (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
    (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d)
    (hG : ∀ a, IsParabolicGreenFunction a (G a) (DxG a) (DyG a)) {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, ∀ (b : CoefficientField d Λ) (x y : Vec d),
      |G b t x y| ≤ C * Real.exp (-((2 * Λ)⁻¹ / (4 * t)) * euclideanSq (x - y)) := by
  obtain ⟨Cf, hCf⟩ := greenBounds_of_propositionE1 hE1
  have hΛ0 : 0 < Λ := by linarith
  have hα : (2 * Λ)⁻¹ ∈ Ioo (0 : ℝ) Λ⁻¹ :=
    ⟨by positivity, inv_strictAnti₀ hΛ0 (by linarith)⟩
  refine ⟨Cf (2 * Λ)⁻¹ * t ^ (-(d : ℝ) / 2), fun b x y => ?_⟩
  have h := (hCf b (G b) (DxG b) (DyG b) (hG b) _ hα t ht x y).1
  rwa [show -(2 * Λ)⁻¹ * euclideanSq (x - y) / (4 * t) =
    -((2 * Λ)⁻¹ / (4 * t)) * euclideanSq (x - y) by ring] at h

/-- **The integrability of `(x', y) ↦ P̃_r(t, x', y)` on `K × ℝ^d`** (the hypothesis `hH` of
`hasWeakGradient_normalizer`), from (E.7). -/
theorem integrableOn_preLocalizedGreen_of_green (hE1 : propositionE1_statement d Λ)
    (hΛ : 1 ≤ Λ) (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
    (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d)
    (hG : ∀ a, IsParabolicGreenFunction a (G a) (DxG a) (DyG a))
    (hmG : Measurable (fun p : CoefficientField d Λ × ℝ × Vec d × Vec d =>
      G p.1 p.2.1 p.2.2.1 p.2.2.2))
    {r : ℝ} (hr : 0 < r) (a : CoefficientField d Λ) {t : ℝ} (ht : 0 < t)
    {K : Set (Vec d)} (hK : IsCompact K) :
    IntegrableOn (fun p : Vec d × Vec d => preLocalizedGreen hΛ G r a t p.2 p.1) (K ×ˢ univ)
      (volume.prod volume) := by
  obtain ⟨C, hC⟩ := exists_abs_green_le_gaussian hE1 hΛ G DxG DyG hG ht
  have hΛ0 : 0 < Λ := by linarith
  exact integrableOn_preLocalizedGreen hΛ G hr a t hK
    (fun b => hmG.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
    (by positivity : (0 : ℝ) < (2 * Λ)⁻¹ / (4 * t)) hC

/-- **The integrability of `(x', y) ↦ ∂_iP̃_r(t, x', y)` on `K × ℝ^d`** (the hypothesis `hg` of
`hasWeakGradient_normalizer`), from (E.7) and (9.9) on the balls `B_{√t/4}(z)`. -/
theorem integrableOn_preLocalizedGreenGrad_of_green (hE1 : propositionE1_statement d Λ)
    (hΛ : 1 ≤ Λ) (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
    (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d)
    (hG : ∀ a, IsParabolicGreenFunction a (G a) (DxG a) (DyG a))
    (hw : ∀ a, ∀ t : ℝ, 0 < t → ∀ x : Vec d, HasWeakGradient univ (G a t x) (DyG a t x))
    (hmG : Measurable (fun p : CoefficientField d Λ × ℝ × Vec d × Vec d =>
      G p.1 p.2.1 p.2.2.1 p.2.2.2))
    (hmD : Measurable (fun p : CoefficientField d Λ × ℝ × Vec d × Vec d =>
      DyG p.1 p.2.1 p.2.2.1 p.2.2.2))
    {r : ℝ} (hr : 0 < r) (a : CoefficientField d Λ) {t : ℝ} (ht : 0 < t) (i : Fin d)
    {K : Set (Vec d)} (hK : IsCompact K) :
    IntegrableOn (fun p : Vec d × Vec d => preLocalizedGreenGrad hΛ G DyG r a t p.2 p.1 i)
      (K ×ˢ univ) (volume.prod volume) := by
  obtain ⟨C, hC⟩ := exists_abs_green_le_gaussian hE1 hΛ G DxG DyG hG ht
  obtain ⟨K₉, hK₉, h99⟩ := exists_greenGradient_ball_bound hE1 hΛ
  have hΛ0 : 0 < Λ := by linarith
  have hc : (0 : ℝ) < (2 * Λ)⁻¹ / (4 * t) := by positivity
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hρ : (0 : ℝ) < Real.sqrt t / 4 := by positivity
  have hA : 0 ≤ K₉ * t ^ (-(d : ℝ) / 2) / Real.sqrt t := by
    have := Real.rpow_nonneg ht.le (-(d : ℝ) / 2); positivity
  have hDint : ∀ b : CoefficientField d Λ, IntegrableOn
      (fun p : Vec d × Vec d => DyG b t p.2 p.1 i) (K ×ˢ univ) (volume.prod volume) := by
    intro b
    refine integrableOn_prod_of_ball_sq_le (D := fun x' y => DyG b t x' y i)
      ((measurable_pi_apply i).comp
        (hmD.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))) hρ
      (g := fun w => K₉ * t ^ (-(d : ℝ) / 2) / Real.sqrt t *
        Real.exp (-((2 * Λ)⁻¹ / (4 * t)) * euclideanSq w))
      ((integrable_exp_neg_mul_euclideanSq hc).const_mul _) (fun w => by positivity)
      (fun x' z => ?_) hK
    have h9 := h99 b (G b) (DxG b) (DyG b) (hG b) (hmD.comp (measurable_const.prodMk measurable_id))
      (hw b) t ht x' z
    calc ∫⁻ y in ball z (Real.sqrt t / 4), ENNReal.ofReal (DyG b t x' y i ^ 2)
        ≤ ∫⁻ y in ball z (Real.sqrt t / 4), ENNReal.ofReal (euclideanSq (DyG b t x' y)) :=
          lintegral_mono fun y => ENNReal.ofReal_le_ofReal (sq_apply_le_euclideanSq_l93 _ i)
      _ ≤ _ := h9
      _ = volume (ball z (Real.sqrt t / 4)) * ENNReal.ofReal ((K₉ * t ^ (-(d : ℝ) / 2) /
            Real.sqrt t * Real.exp (-((2 * Λ)⁻¹ / (4 * t)) * euclideanSq (x' - z))) ^ 2) := by
          rw [ENNReal.ofReal_mul measureReal_nonneg, measureReal_def,
            ENNReal.ofReal_toReal (volume_ball_ne_top' 0 _), volume_ball_eq_of_radius z 0 hρ,
            show -(2 * Λ)⁻¹ * euclideanSq (x' - z) / (4 * t) =
              -((2 * Λ)⁻¹ / (4 * t)) * euclideanSq (x' - z) by ring]
          ring_nf
  exact integrableOn_preLocalizedGreenGrad hΛ G DyG hr a t hK i
    (fun b => hmG.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))) hDint hc hC

/-- **The weak gradient of the normalizer `N(y) = ∫ P̃_r(t, x', y) dx'`** with the integrability
hypotheses discharged by (E.7) and (9.9). -/
theorem hasWeakGradient_normalizer_of_green (hE1 : propositionE1_statement d Λ)
    (hΛ : 1 ≤ Λ) (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
    (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d)
    (hG : ∀ a, IsParabolicGreenFunction a (G a) (DxG a) (DyG a))
    (hw : ∀ a, ∀ t : ℝ, 0 < t → ∀ x : Vec d, HasWeakGradient univ (G a t x) (DyG a t x))
    (hmG : Measurable (fun p : CoefficientField d Λ × ℝ × Vec d × Vec d =>
      G p.1 p.2.1 p.2.2.1 p.2.2.2))
    (hmD : Measurable (fun p : CoefficientField d Λ × ℝ × Vec d × Vec d =>
      DyG p.1 p.2.1 p.2.2.1 p.2.2.2))
    {r : ℝ} (hr : 0 < r) (a : CoefficientField d Λ) {t : ℝ} (ht : 0 < t) :
    HasWeakGradient univ (fun y => ∫ x', preLocalizedGreen hΛ G r a t x' y)
      (normalizerGrad hΛ G DyG r a t) :=
  hasWeakGradient_normalizer hΛ G DyG hr.ne' a t (fun b x => hw b t ht x)
    (fun _ hK => integrableOn_preLocalizedGreen_of_green hE1 hΛ G DxG DyG hG hmG hr a ht hK)
    (fun i _ hK => integrableOn_preLocalizedGreenGrad_of_green hE1 hΛ G DxG DyG hG hw hmG hmD hr
      a ht i hK)

end Integrability

end QSH
