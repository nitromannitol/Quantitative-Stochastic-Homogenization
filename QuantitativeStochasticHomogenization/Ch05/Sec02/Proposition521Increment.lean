import QuantitativeStochasticHomogenization.Ch05.Sec02.Proposition521Step1
import QuantitativeStochasticHomogenization.Ch05.Sec02.Proposition521Annulus
import QuantitativeStochasticHomogenization.Ch06.Sec02.SingularIntegrals
import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatHessianL2
import QuantitativeStochasticHomogenization.AppD.PropositionD2Fractional

/-!
# Proposition 5.21, Step 1: the increment estimate (5.54)

Armstrong–Kuusi–Mourrat, Section 5.2, proof of Proposition 5.21, Step 1 (AKM 13389-13399):
"for every `x, y ∈ ℝ^d` satisfying `|y - x| ≤ 1` and `t ∈ (0, 1]`,
`|W(χ₄ P_ā(χ [Φ(t, · - y) - Φ(t, · - x)]))| ≤ X ‖χ [Φ(t, · - y) - Φ(t, · - x)]‖_{W^{d,1}(ℝ^d)}
≤ C X t^{-(d+1)/2} |x - y|`, where the random variable `X` satisfies, by Proposition 5.14,
`X ≤ O₂(C)`."

FORM (checked lc-chk3 2026-12-09T23:34Z): difference of form (lc-chk3, qa-275c). (5.54) (AKM
13389-13399) is taken with the `C^N` norm, `N = ⌊α⌋ + 2`, in place of `W^{d,1}`, because the bound
`‖χ₄P_ā h‖_{W^{α,1}} ≤ C‖h‖_{W^{d,1}}` (`L^p` Calderón-Zygmund theory) is not in the library. The
Lipschitz bound is then `C X t^{-(d+N+1)/2}|x - y|`, and the mesh is `t^M ℤ^d`,
`M = ⌈(d+N+1)/2⌉`. The printed mesh `t^{-d}ℤ^d` (13404) is read `t^d ℤ^d` (erratum E-5.21-mesh,
approved lc-coord 04:55Z, spacing `≤ t^{(d+1)/2}`); in the `C^N` form the mesh is `t^M ℤ^d`.

Filled gap: `X` is the majorant of Proposition 5.14 / Exercise 5.20 on the closed Euclidean ball
`B̄₈ ⊇ supp χ₄` (the print cites Proposition 5.14 for it). Here it is a hypothesis
(`|W(f)| ≤ X ‖f‖_{W^{α,1}}` for the tests supported in `B̄₈`), as the cell majorants are in
`annulus_majorant`; its passage from the unit ball (`SmoothUnitBallVectorWhiteNoiseMajorant`) is
not part of this file.

The steps:
* `exists_fractionalSeminorm_le_of_lipschitz`: `[v]_{W^{β,1}} ≤ C (M + L)` for `v` supported in a
  fixed ball with `|v| ≤ M` and Lipschitz constant `L` (the singular integrals of
  `SingularIntegrals`);
* `exists_smoothSobolevOneNorm_le`: `‖f‖_{W^{α,1}} ≤ C B` for `f` supported in a fixed ball whose
  coordinate derivatives of order `≤ ⌊α⌋ + 1` are bounded by `B`;
* `exists_abs_foldr_cutoffHeat_sub_le`: the derivatives of order `≤ N` of
  `χ [Φ(t, · - y) - Φ(t, · - x)]` are bounded by `C t^{-(d+N+1)/2} |x - y|` for `t ∈ (0, 1]`
  (Leibniz, the heat-kernel derivative bounds and the mean value inequality);
* `exists_abs_cutoffGradientField_cutoffHeat_sub_le`: (5.54) in the `C^N` form, through
  `exists_norm_iteratedFDeriv_cutoffPotentialGrad_le` (`χ₄ P_ā` from `C^{k+1}` to `C^k` on `B₈`).

Here `|x - y|` is the sup norm `‖x - y‖ ≤ |x - y|`, so the bound is the printed one; the hypothesis
`|y - x| ≤ 1` is not needed.
-/

open MeasureTheory Set
open scoped ENNReal NNReal ContDiff

noncomputable section

namespace QSH.WhiteNoise

variable {d : ℕ}

/-! ## Coordinate derivatives and `iteratedFDeriv` -/

theorem iterCoordDeriv_eq_foldr : ∀ (m : ℕ) (s : Fin m → Fin d) (h : Vec d → ℝ),
    iterCoordDeriv m s h = (List.ofFn s).foldr coordinateDerivative h
  | 0, s, h => by simp [iterCoordDeriv]
  | m + 1, s, h => by
    rw [iterCoordDeriv, iterCoordDeriv_eq_foldr m, List.ofFn_succ', List.concat_eq_append,
      List.foldr_append]
    rfl

/-- `|∂_l h(x)| ≤ ‖D^{|l|} h(x)‖`. -/
theorem abs_foldr_le_norm_iteratedFDeriv (l : List (Fin d)) {h : Vec d → ℝ}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (x : Vec d) :
    |l.foldr coordinateDerivative h x| ≤ ‖iteratedFDeriv ℝ l.length h x‖ := by
  have := abs_iterCoordDeriv_le l.length l.get hh x
  rwa [iterCoordDeriv_eq_foldr, List.ofFn_get] at this

/-- `‖D^m h(x)‖ ≤ d^m B` when the coordinate derivatives of order `m` are bounded by `B`. -/
theorem norm_iteratedFDeriv_le_of_foldr_le (m : ℕ) {h : Vec d → ℝ}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (x : Vec d) {B : ℝ}
    (hB : ∀ l : List (Fin d), l.length = m → |l.foldr coordinateDerivative h x| ≤ B) :
    ‖iteratedFDeriv ℝ m h x‖ ≤ (d : ℝ) ^ m * B := by
  refine (norm_iteratedFDeriv_le_sum m hh x).trans ?_
  calc ∑ s : Fin m → Fin d, |iterCoordDeriv m s h x|
      ≤ ∑ _s : Fin m → Fin d, B := Finset.sum_le_sum fun s _ => by
        rw [iterCoordDeriv_eq_foldr]; exact hB _ (List.length_ofFn)
    _ = (d : ℝ) ^ m * B := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring

/-- Iterated coordinate derivatives of a difference. -/
theorem foldr_coordinateDerivative_sub (l : List (Fin d)) {f g : Vec d → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    l.foldr coordinateDerivative (fun y => f y - g y) =
      fun y => l.foldr coordinateDerivative f y - l.foldr coordinateDerivative g y := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    funext x
    have hf' := (foldr_coordinateDerivative_contDiff hf l).differentiable (by simp) x
    have hg' := (foldr_coordinateDerivative_contDiff hg l).differentiable (by simp) x
    simp only [List.foldr_cons, ih, coordinateDerivative]
    rw [fderiv_fun_sub hf' hg']
    rfl

/-! ## The `W^{α,1}` norm by the `C^{⌊α⌋+1}` norm on a fixed ball -/

/-- **The `W^{β,1}` seminorm of a bounded Lipschitz function with bounded support**: for
`β ∈ (0, 1)`, `[v]_{W^{β,1}} ≤ C (M + L)` when `v` vanishes outside `‖x‖ ≤ R`, `|v| ≤ M` and
`|v x - v y| ≤ L |x - y|`. The double integral is split at `|x - y| = 1`. -/
theorem exists_fractionalSeminorm_le_of_lipschitz (hd : 0 < d) {β : ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : Vec d → ℝ, Continuous v → (∀ x, R < ‖x‖ → v x = 0) →
      ∀ M L : ℝ, 0 ≤ M → 0 ≤ L → (∀ x, |v x| ≤ M) →
        (∀ x y, |v x - v y| ≤ L * euclideanNorm (x - y)) →
          fractionalSeminorm β 1 v ≤ ENNReal.ofReal (C * (M + L)) := by
  obtain ⟨c1, hc1, hnear⟩ := exists_lintegral_rpow_lt_le (d := d) hd (γ := 1 - β) (by linarith)
  obtain ⟨c2, hc2, hfar⟩ := exists_lintegral_rpow_ge_le (d := d) hd hβ0
  set K : Set (Vec d) := Metric.closedBall 0 R with hK
  have hKm : MeasurableSet K := measurableSet_closedBall
  set V : ℝ := (volume K).toReal with hV
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  have hKfin : volume K ≠ ⊤ := (measure_closedBall_lt_top).ne
  refine ⟨2 * V * (c1 + 2 * c2), by positivity, ?_⟩
  intro v hv hvR M L hM hL hvM hvL
  have hcont : Continuous (euclideanNorm : Vec d → ℝ) := continuous_euclideanNorm_on_vec
  set S₁ : Set (Vec d) := {z | 0 < euclideanNorm z ∧ euclideanNorm z < 1}
  set S₂ : Set (Vec d) := {z | 1 ≤ euclideanNorm z}
  have hS₁ : MeasurableSet S₁ :=
    (measurableSet_lt measurable_const hcont.measurable).inter
      (measurableSet_lt hcont.measurable measurable_const)
  have hS₂ : MeasurableSet S₂ := measurableSet_le measurable_const hcont.measurable
  set H : Vec d → ℝ≥0∞ := fun z =>
    S₁.indicator (fun z => ENNReal.ofReal (L * euclideanNorm z ^ ((1 - β) - d))) z +
      S₂.indicator (fun z => ENNReal.ofReal (2 * M * euclideanNorm z ^ (-(d : ℝ) - β))) z
    with hH
  have hm1 : Measurable fun z => ENNReal.ofReal (L * euclideanNorm z ^ ((1 - β) - d)) :=
    ((hcont.measurable.pow_const _).const_mul L).ennreal_ofReal
  have hm2 : Measurable fun z => ENNReal.ofReal (2 * M * euclideanNorm z ^ (-(d : ℝ) - β)) :=
    ((hcont.measurable.pow_const _).const_mul (2 * M)).ennreal_ofReal
  have hHm : Measurable H := (hm1.indicator hS₁).add (hm2.indicator hS₂)
  have hIH : ∫⁻ z, H z ≤ ENNReal.ofReal (L * c1 + 2 * M * c2) := by
    simp only [hH]
    rw [lintegral_add_left (hm1.indicator hS₁), lintegral_indicator hS₁, lintegral_indicator hS₂]
    have h1 : ∫⁻ z in S₁, ENNReal.ofReal (L * euclideanNorm z ^ ((1 - β) - d)) ≤
        ENNReal.ofReal (L * c1) := by
      calc ∫⁻ z in S₁, ENNReal.ofReal (L * euclideanNorm z ^ ((1 - β) - d))
          = ENNReal.ofReal L * ∫⁻ z in S₁, ENNReal.ofReal (euclideanNorm z ^ ((1 - β) - d)) := by
            rw [← lintegral_const_mul _ (hcont.measurable.pow_const _).ennreal_ofReal]
            refine lintegral_congr fun z => ?_
            rw [ENNReal.ofReal_mul hL]
        _ ≤ ENNReal.ofReal L * ENNReal.ofReal (c1 * 1 ^ (1 - β)) := by
            gcongr; exact hnear 1 one_pos
        _ = ENNReal.ofReal (L * c1) := by
            rw [Real.one_rpow, mul_one, ← ENNReal.ofReal_mul hL]
    have h2 : ∫⁻ z in S₂, ENNReal.ofReal (2 * M * euclideanNorm z ^ (-(d : ℝ) - β)) ≤
        ENNReal.ofReal (2 * M * c2) := by
      calc ∫⁻ z in S₂, ENNReal.ofReal (2 * M * euclideanNorm z ^ (-(d : ℝ) - β))
          = ENNReal.ofReal (2 * M) *
              ∫⁻ z in S₂, ENNReal.ofReal (euclideanNorm z ^ (-(d : ℝ) - β)) := by
            rw [← lintegral_const_mul _ (hcont.measurable.pow_const _).ennreal_ofReal]
            refine lintegral_congr fun z => ?_
            rw [ENNReal.ofReal_mul (by positivity)]
        _ ≤ ENNReal.ofReal (2 * M) * ENNReal.ofReal (c2 * 1 ^ (-β)) := by
            gcongr; exact hfar 1 one_pos
        _ = ENNReal.ofReal (2 * M * c2) := by
            rw [Real.one_rpow, mul_one, ← ENNReal.ofReal_mul (by positivity)]
    calc _ ≤ ENNReal.ofReal (L * c1) + ENNReal.ofReal (2 * M * c2) := add_le_add h1 h2
      _ = ENNReal.ofReal (L * c1 + 2 * M * c2) := (ENNReal.ofReal_add (by positivity)
          (by positivity)).symm
  -- the pointwise bound of the integrand
  have hpt : ∀ x y, ENNReal.ofReal (|v x - v y| / euclideanNorm (x - y) ^ ((d : ℝ) + β)) ≤
      (K.indicator 1 x + K.indicator 1 y) * H (x - y) := by
    intro x y
    by_cases hxy : x ∉ K ∧ y ∉ K
    · have hx : v x = 0 := hvR x (by simpa [hK, Metric.mem_closedBall, dist_zero_right] using hxy.1)
      have hy : v y = 0 := hvR y (by simpa [hK, Metric.mem_closedBall, dist_zero_right] using hxy.2)
      simp [hx, hy]
    have hone : 1 ≤ K.indicator (1 : Vec d → ℝ≥0∞) x + K.indicator 1 y := by
      rcases not_and_or.1 hxy with h | h <;> push Not at h
      · simp [Set.indicator_of_mem h]
      · simp [Set.indicator_of_mem h]
    refine le_trans ?_ (le_mul_of_one_le_left (zero_le) hone)
    set r := euclideanNorm (x - y)
    have hr0 : 0 ≤ r := euclideanNorm_nonneg _
    rcases hr0.eq_or_lt with hr | hr
    · rw [← hr, Real.zero_rpow (by positivity), div_zero, ENNReal.ofReal_zero]
      exact zero_le
    by_cases h1 : r < 1
    · have hmem : x - y ∈ S₁ := ⟨hr, h1⟩
      have hnot : x - y ∉ S₂ := fun h => absurd (show (1 : ℝ) ≤ r from h) (not_le.2 h1)
      simp only [hH, Set.indicator_of_mem hmem, Set.indicator_of_notMem hnot, add_zero]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [div_le_iff₀ (Real.rpow_pos_of_pos hr _)]
      calc |v x - v y| ≤ L * r := hvL x y
        _ = L * r ^ ((1 - β) - d) * r ^ ((d : ℝ) + β) := by
            rw [mul_assoc, ← Real.rpow_add hr, show (1 - β - d) + ((d : ℝ) + β) = 1 by ring,
              Real.rpow_one]
    · have hmem : x - y ∈ S₂ := (not_lt.1 h1 : (1 : ℝ) ≤ r)
      have hnot : x - y ∉ S₁ := fun h => h1 h.2
      simp only [hH, Set.indicator_of_mem hmem, Set.indicator_of_notMem hnot, zero_add]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [div_le_iff₀ (Real.rpow_pos_of_pos hr _)]
      calc |v x - v y| ≤ |v x| + |v y| := abs_sub _ _
        _ ≤ 2 * M := by linarith [hvM x, hvM y]
        _ = 2 * M * r ^ (-(d : ℝ) - β) * r ^ ((d : ℝ) + β) := by
            rw [mul_assoc, ← Real.rpow_add hr, show (-(d : ℝ) - β) + ((d : ℝ) + β) = 0 by ring,
              Real.rpow_zero, mul_one]
  have hind : Measurable (K.indicator (1 : Vec d → ℝ≥0∞)) := measurable_one.indicator hKm
  have hint : ∫⁻ x, ∫⁻ y, ENNReal.ofReal (|v x - v y| / euclideanNorm (x - y) ^ ((d : ℝ) + β)) ≤
      2 * (volume K * (∫⁻ z, H z)) := by
    calc _ ≤ ∫⁻ x, ∫⁻ y, (K.indicator 1 x * H (x - y) + K.indicator 1 y * H (x - y)) :=
          lintegral_mono fun x => lintegral_mono fun y => (hpt x y).trans_eq (add_mul _ _ _)
      _ = ∫⁻ x, (K.indicator 1 x * (∫⁻ z, H z) + ∫⁻ y, K.indicator 1 y * H (x - y)) := by
          refine lintegral_congr fun x => ?_
          have hm : Measurable fun y => H (x - y) := hHm.comp (measurable_const.sub measurable_id)
          rw [lintegral_add_left (hm.const_mul _), lintegral_const_mul _ hm,
            lintegral_sub_left_eq_self H x]
      _ = volume K * (∫⁻ z, H z) + ∫⁻ x, ∫⁻ y, K.indicator 1 y * H (x - y) := by
          rw [lintegral_add_left (hind.mul_const _), lintegral_mul_const _ hind,
            lintegral_indicator_one hKm]
      _ = volume K * (∫⁻ z, H z) + volume K * (∫⁻ z, H z) := by
          congr 1
          rw [lintegral_lintegral_swap ((hind.comp measurable_snd).mul
            (hHm.comp (measurable_fst.sub measurable_snd))).aemeasurable]
          calc ∫⁻ y, ∫⁻ x, K.indicator 1 y * H (x - y)
              = ∫⁻ y, K.indicator 1 y * (∫⁻ z, H z) := lintegral_congr fun y => by
                have hm : Measurable fun x => H (x - y) :=
                  hHm.comp (measurable_id.sub measurable_const)
                rw [lintegral_const_mul _ hm, lintegral_sub_right_eq_self H y]
            _ = volume K * (∫⁻ z, H z) := by
                rw [lintegral_mul_const _ hind, lintegral_indicator_one hKm]
      _ = 2 * (volume K * (∫⁻ z, H z)) := (two_mul _).symm
  have hfs : fractionalSeminorm β 1 v = ENNReal.ofReal (1 - β) *
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (|v x - v y| / euclideanNorm (x - y) ^ ((d : ℝ) + β)) := by
    rw [fractionalSeminorm]
    simp only [Real.rpow_one, mul_one, div_one, ENNReal.rpow_one]
  rw [hfs]
  have hle1 : ENNReal.ofReal (1 - β) ≤ 1 := ENNReal.ofReal_le_one.2 (by linarith)
  calc ENNReal.ofReal (1 - β) * _ ≤ 1 * (2 * (volume K * ENNReal.ofReal (L * c1 + 2 * M * c2))) :=
        mul_le_mul' hle1 (hint.trans (by gcongr))
    _ = ENNReal.ofReal (2 * V * (L * c1 + 2 * M * c2)) := by
        rw [one_mul, ← ENNReal.ofReal_toReal hKfin, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
          show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
          ← mul_assoc]
    _ ≤ ENNReal.ofReal (2 * V * (c1 + 2 * c2) * (M + L)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hS : L * c1 + 2 * M * c2 ≤ (c1 + 2 * c2) * (M + L) := by
          nlinarith [mul_nonneg hc1.le hM, mul_nonneg hc2.le hL]
        calc 2 * V * (L * c1 + 2 * M * c2) ≤ 2 * V * ((c1 + 2 * c2) * (M + L)) :=
              mul_le_mul_of_nonneg_left hS (by positivity)
          _ = 2 * V * (c1 + 2 * c2) * (M + L) := by ring

/-- **The `W^{α,1}` norm by the `C^{⌊α⌋+1}` norm**: there is `C(d, α, R)` such that
`‖f‖_{W^{α,1}} ≤ C B` for every test `f` supported in `‖x‖ ≤ R` whose coordinate derivatives of
order `≤ ⌊α⌋ + 1` are bounded by `B`. -/
theorem exists_smoothSobolevOneNorm_le (hd : 0 < d) (α : ℝ≥0) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : NoiseTest d, tsupport (f : Vec d → ℝ) ⊆ Metric.closedBall 0 R →
      ∀ B : ℝ, 0 ≤ B → (∀ l : List (Fin d), l.length ≤ ⌊(α : ℝ)⌋₊ + 1 → ∀ x,
        |l.foldr coordinateDerivative (f : Vec d → ℝ) x| ≤ B) →
        smoothSobolevOneNorm α f ≤ ENNReal.ofReal (C * B) := by
  set m := ⌊(α : ℝ)⌋₊ with hm
  set β := (α : ℝ) - m with hβ
  have hfl := Nat.floor_le α.coe_nonneg
  have hfl1 := Nat.lt_floor_add_one (α : ℝ)
  rw [← hm] at hfl hfl1
  have hβ0 : 0 ≤ β := by rw [hβ]; linarith
  have hβ1 : β < 1 := by rw [hβ]; linarith
  set K : Set (Vec d) := Metric.closedBall 0 R
  have hKm : MeasurableSet K := measurableSet_closedBall
  have hKfin : volume K ≠ ⊤ := (measure_closedBall_lt_top).ne
  set V : ℝ := (volume K).toReal
  -- the fractional constant, if `β > 0`
  obtain ⟨C₁, hC₁, hfr⟩ : ∃ C₁ : ℝ, 0 ≤ C₁ ∧ (0 < β → ∀ v : Vec d → ℝ, Continuous v →
      (∀ x, R < ‖x‖ → v x = 0) → ∀ M L : ℝ, 0 ≤ M → 0 ≤ L → (∀ x, |v x| ≤ M) →
        (∀ x y, |v x - v y| ≤ L * euclideanNorm (x - y)) →
          fractionalSeminorm β 1 v ≤ ENNReal.ofReal (C₁ * (M + L))) := by
    by_cases hb : 0 < β
    · obtain ⟨C₁, hC₁, h⟩ := exists_fractionalSeminorm_le_of_lipschitz hd hb hβ1 R
      exact ⟨C₁, hC₁, fun _ => h⟩
    · exact ⟨0, le_rfl, fun h => absurd h hb⟩
  set c : ℝ := V + C₁ * (1 + d)
  have hc : 0 ≤ c := by positivity
  set n : ℕ := Fintype.card (Fin d → Fin (m + 1))
  refine ⟨2 * n * c, by positivity, ?_⟩
  intro f hfR B hB hfB
  have hf : ContDiff ℝ ∞ (f : Vec d → ℝ) := f.contDiff
  -- a derivative of order `≤ m` vanishes off `K` and is bounded by `B`
  have hvan : ∀ (l : List (Fin d)) x, x ∉ K → l.foldr coordinateDerivative (f : Vec d → ℝ) x = 0 :=
    fun l x hx => image_eq_zero_of_notMem_tsupport fun h =>
      hx (hfR (tsupport_foldr_coordinateDerivative_subset _ l h))
  have hL1 : ∀ w : Fin d → Fin (m + 1), ∑ j, (w j).val ≤ m →
      eLpNorm (multiIndexDerivative w (f : Vec d → ℝ)) 1 volume ≤ ENNReal.ofReal (V * B) := by
    intro w hw
    have hlen : (multiIndexList w).length ≤ m + 1 := by rw [length_multiIndexList]; omega
    rw [eLpNorm_one_eq_lintegral_enorm (by
      exact (foldr_coordinateDerivative_contDiff hf
        (multiIndexList w)).continuous.aestronglyMeasurable :
        AEStronglyMeasurable (multiIndexDerivative w (f : Vec d → ℝ)) volume)]
    calc ∫⁻ x, ‖multiIndexDerivative w (f : Vec d → ℝ) x‖ₑ
        ≤ ∫⁻ x, K.indicator (fun _ => ENNReal.ofReal B) x := lintegral_mono fun x => by
          by_cases hx : x ∈ K
          · rw [Set.indicator_of_mem hx, ← ofReal_norm, Real.norm_eq_abs]
            exact ENNReal.ofReal_le_ofReal (hfB (multiIndexList w) hlen x)
          · rw [Set.indicator_of_notMem hx]
            have : multiIndexDerivative w (f : Vec d → ℝ) x = 0 := hvan (multiIndexList w) x hx
            simp [this]
      _ = ENNReal.ofReal B * volume K := by rw [lintegral_indicator_const hKm]
      _ = ENNReal.ofReal (V * B) := by
          rw [← ENNReal.ofReal_toReal hKfin, ← ENNReal.ofReal_mul hB, mul_comm]
  have hFr : ∀ w : Fin d → Fin (m + 1), ∑ j, (w j).val = m → 0 < β →
      fractionalSeminorm β 1 (multiIndexDerivative w (f : Vec d → ℝ)) ≤
        ENNReal.ofReal (C₁ * (1 + d) * B) := by
    intro w hw hb
    set l := multiIndexList w
    have hlen : l.length = m := by rw [length_multiIndexList]; exact hw
    set u := l.foldr coordinateDerivative (f : Vec d → ℝ)
    have hu : ContDiff ℝ ∞ u := foldr_coordinateDerivative_contDiff hf l
    have hlip : ∀ x y, |u x - u y| ≤ (d * B) * euclideanNorm (x - y) := by
      intro x y
      have hder : ∀ z, ‖fderiv ℝ u z‖ ≤ d * B := by
        intro z
        have h1 : ‖fderiv ℝ u z‖ = ‖iteratedFDeriv ℝ 1 u z‖ := by
          have h := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := u) (x := z) (n := 0)
          rw [norm_iteratedFDeriv_zero] at h
          exact h
        rw [h1]
        refine (norm_iteratedFDeriv_le_of_foldr_le 1 hu z (B := B) fun l' hl' => ?_).trans_eq
          (by ring)
        rw [← List.foldr_append]
        exact hfB _ (by rw [List.length_append]; omega) z
      have := Convex.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hu.differentiable
        (by simp) z) (fun z _ => hder z) convex_univ (mem_univ y) (mem_univ x)
      rw [← Real.norm_eq_abs]
      exact this.trans (mul_le_mul_of_nonneg_left (norm_le_euclideanNorm' _) (by positivity))
    have := hfr hb u hu.continuous (fun x hx => hvan l x (by
      simpa [K, Metric.mem_closedBall, dist_zero_right] using hx)) B (d * B) hB (by positivity)
      (fun x => by
        by_cases hx : x ∈ K
        · exact hfB l (by omega) x
        · rw [show u x = 0 from hvan l x hx, abs_zero]; exact hB) hlip
    exact this.trans_eq (by ring_nf)
  have hterm1 : ∀ w : Fin d → Fin (m + 1), (if ∑ j, (w j).val ≤ m then
      eLpNorm (multiIndexDerivative w (f : Vec d → ℝ)) 1 volume else 0) ≤
        ENNReal.ofReal (c * B) := by
    intro w
    split_ifs with hw
    · exact (hL1 w hw).trans (ENNReal.ofReal_le_ofReal (by
        have : 0 ≤ C₁ * (1 + d) * B := by positivity
        nlinarith))
    · exact zero_le
  have hterm2 : β ≠ 0 → ∀ w : Fin d → Fin (m + 1), (if ∑ j, (w j).val = m then
      fractionalSeminorm β 1 (multiIndexDerivative w (f : Vec d → ℝ)) else 0) ≤
        ENNReal.ofReal (c * B) := by
    intro hβne w
    split_ifs with hw
    · exact (hFr w hw (lt_of_le_of_ne hβ0 (Ne.symm hβne))).trans (ENNReal.ofReal_le_ofReal (by
        have : 0 ≤ V * B := by positivity
        nlinarith))
    · exact zero_le
  have hsum : ∀ g : (Fin d → Fin (m + 1)) → ℝ≥0∞, (∀ w, g w ≤ ENNReal.ofReal (c * B)) →
      ∑ w, g w ≤ ENNReal.ofReal (n * (c * B)) := by
    intro g hg
    calc ∑ w, g w ≤ ∑ _w : Fin d → Fin (m + 1), ENNReal.ofReal (c * B) :=
          Finset.sum_le_sum fun w _ => hg w
      _ = ENNReal.ofReal (n * (c * B)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ n), ENNReal.ofReal_natCast]
  simp only [smoothSobolevOneNorm]
  calc _ ≤ ENNReal.ofReal (n * (c * B)) + ENNReal.ofReal (n * (c * B)) := by
        refine add_le_add (hsum _ hterm1) ?_
        split_ifs with h0
        · exact zero_le
        · exact hsum _ (hterm2 h0)
    _ = ENNReal.ofReal (2 * n * c * B) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        ring_nf

/-! ## The derivatives of `χ [Φ(t, · - y) - Φ(t, · - x)]` -/

/-- `t^{-d/2} (√t)^{-(N+1)} = t^{-(d+N+1)/2}`. -/
theorem rpow_neg_half_mul_inv_sqrt_pow {t : ℝ} (ht : 0 < t) (N : ℕ) :
    t ^ (-(d : ℝ) / 2) * (Real.sqrt t)⁻¹ ^ (N + 1) = t ^ (-((d : ℝ) + N + 1) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg ht.le, ← Real.rpow_natCast, ← Real.rpow_mul ht.le,
    ← Real.rpow_add ht]
  congr 1
  push_cast
  ring

/-- **The derivatives of the heat kernel** of order `≤ N + 1` are bounded by
`C t^{-d/2} (√t)^{-(N+1)}` for `t ∈ (0, 1]`. -/
theorem exists_abs_heatKernelDeriv_le (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ l : List (Fin d), l.length ≤ N + 1 → ∀ z,
      |heatKernelDeriv t l z| ≤ C * (t ^ (-(d : ℝ) / 2) * (Real.sqrt t)⁻¹ ^ (N + 1)) := by
  have h := fun (k : ℕ) (w : Fin k → Fin d) => abs_heatKernelDeriv_ofFn_le (d := d) w
  choose Ch hCh0 hCh using h
  set M : ℝ := ∑ k ∈ Finset.range (N + 2), ∑ w : Fin k → Fin d, Ch k w
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun w _ => hCh0 k w
  refine ⟨M, hM0, fun t ht ht1 l hl z => ?_⟩
  have hs : Real.sqrt t ≤ 1 := Real.sqrt_le_one.2 ht1
  have hs0 : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hk := hCh l.length l.get t ht z
  rw [List.ofFn_get] at hk
  have hC : Ch l.length l.get ≤ M := by
    refine le_trans ?_ (Finset.single_le_sum (f := fun k => ∑ w : Fin k → Fin d, Ch k w)
      (fun k _ => Finset.sum_nonneg fun w _ => hCh0 k w)
      (Finset.mem_range.2 (show l.length < N + 2 by omega)))
    exact Finset.single_le_sum (f := fun w => Ch l.length w) (fun w _ => hCh0 _ w)
      (Finset.mem_univ _)
  have hpow : (Real.sqrt (2 * t))⁻¹ ^ l.length ≤ (Real.sqrt t)⁻¹ ^ (N + 1) := by
    have h1 : (Real.sqrt (2 * t))⁻¹ ≤ (Real.sqrt t)⁻¹ :=
      inv_anti₀ hs0 (Real.sqrt_le_sqrt (by linarith))
    have h2 : 1 ≤ (Real.sqrt t)⁻¹ := (one_le_inv₀ hs0).2 hs
    calc (Real.sqrt (2 * t))⁻¹ ^ l.length ≤ (Real.sqrt t)⁻¹ ^ l.length :=
          pow_le_pow_left₀ (by positivity) h1 _
      _ ≤ (Real.sqrt t)⁻¹ ^ (N + 1) := pow_le_pow_right₀ h2 hl
  have hΦ : euclideanHeatKernel (2 * t) z ≤ t ^ (-(d : ℝ) / 2) := by
    refine (euclideanHeatKernel_le_const (by positivity) z).trans ?_
    refine Real.rpow_le_rpow_of_nonpos ht ?_ (by
      have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      linarith)
    nlinarith [Real.pi_gt_three]
  calc |heatKernelDeriv t l z| ≤ Ch l.length l.get * (Real.sqrt (2 * t))⁻¹ ^ l.length *
        euclideanHeatKernel (2 * t) z := hk
    _ ≤ M * (Real.sqrt t)⁻¹ ^ (N + 1) * t ^ (-(d : ℝ) / 2) := by
        gcongr
        exact euclideanHeatKernel_nonneg (by positivity) z
    _ = M * (t ^ (-(d : ℝ) / 2) * (Real.sqrt t)⁻¹ ^ (N + 1)) := by ring

/-- **The `C^N` increment of `χ Φ(t, · - x)` in `x`** (the second inequality of (5.54), `C^N`
form): for `t ∈ (0, 1]` and every list `l` of length `≤ N`,
`|∂_l (χ [Φ(t, · - y) - Φ(t, · - x)])| ≤ C t^{-(d+N+1)/2} |x - y|`. Leibniz's rule, the bounds of
`exists_abs_heatKernelDeriv_le` and the mean value inequality. -/
theorem exists_abs_foldr_cutoffHeat_sub_le (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ x y : Vec d, ∀ l : List (Fin d),
      l.length ≤ N → ∀ z, |l.foldr coordinateDerivative (fun w => euclideanCutoff 1 w *
        (euclideanHeatKernel t (w - y) - euclideanHeatKernel t (w - x))) z| ≤
          C * (t ^ (-((d : ℝ) + N + 1) / 2) * ‖x - y‖) := by
  obtain ⟨Mh, hMh0, hMh⟩ := exists_abs_heatKernelDeriv_le (d := d) N
  have hχb : ∀ n : ℕ, ∃ b, ∀ x, ‖iteratedFDeriv ℝ n (euclideanCutoff (d := d) 1) x‖ ≤ b :=
    fun n => ((contDiff_euclideanCutoff 1).continuous_iteratedFDeriv
      (by exact_mod_cast le_top)).bounded_above_of_compact_support
        ((hasCompactSupport_euclideanCutoff one_pos).iteratedFDeriv n)
  choose b hb using hχb
  set Mχ : ℝ := ∑ n ∈ Finset.range (N + 1), |b n|
  have hMχ0 : 0 ≤ Mχ := Finset.sum_nonneg fun n _ => abs_nonneg _
  have hχ : ContDiff ℝ ∞ (euclideanCutoff (d := d) 1) := contDiff_euclideanCutoff 1
  refine ⟨2 ^ N * Mχ * (d * Mh), by positivity, fun t ht ht1 x y l hl z => ?_⟩
  set T := t ^ (-(d : ℝ) / 2) * (Real.sqrt t)⁻¹ ^ (N + 1)
  have hT0 : 0 ≤ T := by positivity
  have hK : ContDiff ℝ ∞ (euclideanHeatKernel (d := d) t) := contDiff_euclideanHeatKernel t
  have hKy : ContDiff ℝ ∞ fun w => euclideanHeatKernel (d := d) t (w - y) :=
    hK.comp (contDiff_id.sub contDiff_const)
  have hKx : ContDiff ℝ ∞ fun w => euclideanHeatKernel (d := d) t (w - x) :=
    hK.comp (contDiff_id.sub contDiff_const)
  have hD : ContDiff ℝ ∞ fun w => euclideanHeatKernel (d := d) t (w - y) -
      euclideanHeatKernel t (w - x) := hKy.sub hKx
  -- the cutoff factor
  have hAχ : ∀ A : List (Fin d), A.length ≤ N → |A.foldr coordinateDerivative
      (euclideanCutoff (d := d) 1) z| ≤ Mχ := by
    intro A hA
    refine (abs_foldr_le_norm_iteratedFDeriv A hχ z).trans ((hb _ z).trans ?_)
    exact (le_abs_self _).trans (Finset.single_le_sum (f := fun n => |b n|)
      (fun n _ => abs_nonneg _) (Finset.mem_range.2 (by omega)))
  -- the heat factor
  have hBD : ∀ B : List (Fin d), B.length ≤ N → |B.foldr coordinateDerivative
      (fun w => euclideanHeatKernel (d := d) t (w - y) - euclideanHeatKernel t (w - x)) z| ≤
        d * Mh * T * ‖x - y‖ := by
    intro B hB
    rw [foldr_coordinateDerivative_sub B hKy hKx]
    simp only [foldr_coordinateDerivative_comp_sub_const (f := euclideanHeatKernel t)]
    set g := heatKernelDeriv (d := d) t B
    have hg : ContDiff ℝ ∞ g := contDiff_heatKernelDeriv t B
    have hder : ∀ w, ‖fderiv ℝ g w‖ ≤ d * Mh * T := by
      intro w
      have h1 : ‖fderiv ℝ g w‖ = ‖iteratedFDeriv ℝ 1 g w‖ := by
        have h := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := g) (x := w) (n := 0)
        rw [norm_iteratedFDeriv_zero] at h
        exact h
      rw [h1]
      refine (norm_iteratedFDeriv_le_of_foldr_le 1 hg w (B := Mh * T) fun l' hl' => ?_).trans_eq
        (by ring)
      have e : l'.foldr coordinateDerivative g = heatKernelDeriv t (l' ++ B) := by
        simp only [g, heatKernelDeriv, List.foldr_append]
      rw [e]
      exact hMh t ht ht1 _ (by rw [List.length_append]; omega) w
    have := Convex.norm_image_sub_le_of_norm_fderiv_le (fun w _ => hg.differentiable
      (by simp) w) (fun w _ => hder w) convex_univ (mem_univ (z - x)) (mem_univ (z - y))
    rw [sub_sub_sub_cancel_left] at this
    rw [← Real.norm_eq_abs]
    exact this
  have hL := foldr_coordinateDerivative_mul l
  obtain ⟨ι, _, A, B, hcard, hlen, hLe⟩ := hL
  have e := congrFun (hLe (euclideanCutoff 1) _ hχ hD) z
  rw [e]
  calc |∑ k, (A k).foldr coordinateDerivative (euclideanCutoff 1) z *
        (B k).foldr coordinateDerivative (fun w => euclideanHeatKernel t (w - y) -
          euclideanHeatKernel t (w - x)) z|
      ≤ ∑ k, |(A k).foldr coordinateDerivative (euclideanCutoff 1) z *
        (B k).foldr coordinateDerivative (fun w => euclideanHeatKernel t (w - y) -
          euclideanHeatKernel t (w - x)) z| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : ι, Mχ * (d * Mh * T * ‖x - y‖) := Finset.sum_le_sum fun k _ => by
        rw [abs_mul]
        exact mul_le_mul (hAχ _ ((hlen k).1.trans hl)) (hBD _ ((hlen k).2.trans hl))
          (abs_nonneg _) hMχ0
    _ = Fintype.card ι * (Mχ * (d * Mh * T * ‖x - y‖)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ 2 ^ N * (Mχ * (d * Mh * T * ‖x - y‖)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        calc (Fintype.card ι : ℝ) ≤ 2 ^ l.length := by exact_mod_cast hcard
          _ ≤ 2 ^ N := pow_le_pow_right₀ one_le_two hl
    _ = 2 ^ N * Mχ * (d * Mh) * (T * ‖x - y‖) := by ring
    _ = 2 ^ N * Mχ * (d * Mh) * (t ^ (-((d : ℝ) + N + 1) / 2) * ‖x - y‖) := by
        rw [← rpow_neg_half_mul_inv_sqrt_pow ht N]

/-! ## (5.54) -/

theorem vecPairing_sub (w : VecNoiseSample d) (f g : Fin d → NoiseTest d) :
    vecPairing w (f - g) = vecPairing w f - vecPairing w g := by
  simp only [vecPairing, Pi.sub_apply, map_sub, Finset.sum_sub_distrib]

section Projection

variable {a : Mat d} (hd : 0 < d) (hsym : a.IsSymm)
  (ha : ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (a.mulVec ξ))

/-- The components of `χ_r P_ā (g e_j)`: `(χ_r P_ā (g e_j))_i = χ_r ∂_i u_{g e_j}`. -/
theorem cutoffProjection_single {r : ℝ} (hr : 0 < r) (j : Fin d) (g : NoiseTest d) (i : Fin d) :
    cutoffProjection hd hsym ha hr (Pi.single j g) i =
      cutoffPotentialGradCLM hd hsym ha hr i j g := by
  change (∑ j', (cutoffPotentialGradCLM hd hsym ha hr i j').comp (ContinuousLinearMap.proj j'))
    (Pi.single j g) = _
  rw [sum_apply, Finset.sum_eq_single j]
  · simp
  · intro j' _ hj'
    simp [hj']
  · intro h
    exact absurd (Finset.mem_univ j) h

/-- **(5.54), in the `C^N` form** (FORM (checked lc-chk3 2026-12-09T23:34Z), see the module
docstring). Let `N = ⌊α⌋ + 2`. There is `C` such that, for every vector sample `W` and every `X`
with `|W(f)| ≤ X ‖f‖_{W^{α,1}}` for the tests `f` supported in the closed Euclidean ball `B̄₈`
(the majorant of Proposition 5.14 on `B̄₈ ⊇ supp χ₄`), every `t ∈ (0, 1]`, all `x, y` and every
direction `j`,
`|W(χ₄ P_ā(χ [Φ(t, · - y) - Φ(t, · - x)] e_j))| ≤ C X t^{-(d+N+1)/2} |x - y|`.
The proof: the derivatives of order `≤ N` of `χ [Φ(t, · - y) - Φ(t, · - x)]` are
`≤ C t^{-(d+N+1)/2} |x - y|` (`exists_abs_foldr_cutoffHeat_sub_le`), those of order `≤ ⌊α⌋ + 1` of
`χ₄ P_ā` of it are bounded by the same up to `C` on `B₈`
(`exists_norm_iteratedFDeriv_cutoffPotentialGrad_le`), and the `W^{α,1}` norm by them
(`exists_smoothSobolevOneNorm_le`). -/
theorem exists_abs_cutoffGradientField_cutoffHeat_sub_le (α : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : VecNoiseSample d) (X : ℝ),
      (∀ f : Fin d → NoiseTest d, (∀ i, tsupport (f i : Vec d → ℝ) ⊆ {z | euclideanNorm z ≤ 8}) →
        |vecPairing w f| ≤ X * (vecSmoothSobolevOneNorm α f).toReal) →
      ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ (x y : Vec d) (j : Fin d),
        |cutoffGradientField hd hsym ha (by norm_num : (0 : ℝ) < 4) w (cutoffHeatVecTest t y j) -
          cutoffGradientField hd hsym ha (by norm_num : (0 : ℝ) < 4) w (cutoffHeatVecTest t x j)| ≤
          C * max X 0 * (t ^ (-((d : ℝ) + (⌊(α : ℝ)⌋₊ + 2 : ℕ) + 1) / 2) * ‖x - y‖) := by
  set m := ⌊(α : ℝ)⌋₊
  set N := m + 2
  have h4 : (0 : ℝ) < 4 := by norm_num
  obtain ⟨Ch, hCh0, hCh⟩ := exists_abs_foldr_cutoffHeat_sub_le (d := d) N
  have hcp := fun (i j : Fin d) (k : ℕ) =>
    exists_norm_iteratedFDeriv_cutoffPotentialGrad_le hd hsym ha h4 2 i j k
  choose Cp hCp0 hCp using hcp
  set Mp : ℝ := ∑ i, ∑ j, ∑ k ∈ Finset.range (m + 2), Cp i j k
  have hMp0 : 0 ≤ Mp := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    Finset.sum_nonneg fun k _ => hCp0 i j k
  obtain ⟨Cs, hCs0, hCs⟩ := exists_smoothSobolevOneNorm_le hd α 8
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨d * (Cs * (Mp * ((d : ℝ) ^ N * Ch))), by positivity, ?_⟩
  intro w X hX t ht ht1 x y j
  set E := t ^ (-((d : ℝ) + (N : ℕ) + 1) / 2) * ‖x - y‖ with hE
  have hE0 : 0 ≤ E := by positivity
  -- the test `g = χ [Φ(t, · - y) - Φ(t, · - x)]`
  set g : NoiseTest d := cutoffHeatTest t y - cutoffHeatTest t x
  have hgfun : (g : Vec d → ℝ) = fun w => euclideanCutoff 1 w *
      (euclideanHeatKernel t (w - y) - euclideanHeatKernel t (w - x)) := by
    funext z
    simp only [g, FunLike.coe_sub, Pi.sub_apply, cutoffHeatTest_apply]
    ring
  set B₀ := Ch * E
  have hB₀ : 0 ≤ B₀ := by positivity
  have hgl : ∀ l : List (Fin d), l.length ≤ N → ∀ z,
      |l.foldr coordinateDerivative (g : Vec d → ℝ) z| ≤ B₀ := fun l hl z => by
    rw [hgfun]; exact hCh t ht ht1 x y l hl z
  have hgD : ∀ n ≤ N, ∀ z, ‖iteratedFDeriv ℝ n (g : Vec d → ℝ) z‖ ≤ (d : ℝ) ^ N * B₀ :=
    fun n hn z => (norm_iteratedFDeriv_le_of_foldr_le n g.contDiff z fun l hl =>
      hgl l (hl ▸ hn) z).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hd1 hn) hB₀)
  have hgR : tsupport (g : Vec d → ℝ) ⊆ Metric.closedBall 0 2 := by
    refine closure_minimal (fun z hz => ?_) Metric.isClosed_closedBall
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra h
    push Not at h
    apply hz
    rw [hgfun]
    simp [euclideanCutoff_eq_zero_of_norm one_pos (by linarith : 2 * 1 ≤ ‖z‖)]
  -- the components of `χ₄ P_ā (g e_j)`
  set u : Fin d → NoiseTest d := fun i => cutoffPotentialGradCLM hd hsym ha h4 i j g
  have huE : ∀ i, tsupport (u i : Vec d → ℝ) ⊆ {z | euclideanNorm z ≤ 8} := by
    intro i
    refine closure_minimal (fun z hz => ?_)
      (isClosed_le continuous_euclideanNorm_on_vec continuous_const)
    by_contra h
    replace h : 8 < euclideanNorm z := lt_of_not_ge h
    apply hz
    simp only [u, cutoffPotentialGradCLM_apply, cutoffPotentialGrad]
    rw [euclideanCutoff_eq_zero h4 (by linarith), zero_mul]
  have huR : ∀ i, tsupport (u i : Vec d → ℝ) ⊆ Metric.closedBall 0 8 := fun i z hz => by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_le_euclideanNorm' z).trans (huE i hz)
  have huD : ∀ i, ∀ l : List (Fin d), l.length ≤ m + 1 → ∀ z,
      |l.foldr coordinateDerivative (u i : Vec d → ℝ) z| ≤ Mp * ((d : ℝ) ^ N * B₀) := by
    intro i l hl z
    refine (abs_foldr_le_norm_iteratedFDeriv l (u i).contDiff z).trans ?_
    by_cases hz : ‖z‖ ≤ 2 * 4
    · refine (hCp i j l.length g g.contDiff g.hasCompactSupport hgR _ (fun l' hl' z' =>
        hgD l' (by omega) z') z hz).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      refine le_trans ?_ (Finset.single_le_sum (f := fun i => ∑ j, ∑ k ∈ Finset.range (m + 2),
        Cp i j k) (fun i _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ =>
          hCp0 i j k) (Finset.mem_univ i))
      refine le_trans ?_ (Finset.single_le_sum (f := fun j => ∑ k ∈ Finset.range (m + 2),
        Cp i j k) (fun j _ => Finset.sum_nonneg fun k _ => hCp0 i j k) (Finset.mem_univ j))
      exact Finset.single_le_sum (f := fun k => Cp i j k) (fun k _ => hCp0 i j k)
        (Finset.mem_range.2 (by omega))
    · have hz' : z ∉ tsupport (u i : Vec d → ℝ) := fun h => hz (by
        have := huR i h
        rwa [Metric.mem_closedBall, dist_zero_right, show (8 : ℝ) = 2 * 4 by norm_num] at this)
      have h0 : iteratedFDeriv ℝ l.length (u i : Vec d → ℝ) z = 0 :=
        Function.notMem_support.1 fun h => hz' (support_iteratedFDeriv_subset _ h)
      rw [h0, norm_zero]
      positivity
  have huS : ∀ i, (smoothSobolevOneNorm α (u i)).toReal ≤ Cs * (Mp * ((d : ℝ) ^ N * B₀)) :=
    fun i => ENNReal.toReal_le_of_le_ofReal (by positivity)
      (hCs (u i) (huR i) _ (by positivity) (huD i))
  have hnorm : (vecSmoothSobolevOneNorm α u).toReal ≤ d * (Cs * (Mp * ((d : ℝ) ^ N * B₀))) := by
    rw [vecSmoothSobolevOneNorm, ENNReal.toReal_sum fun i _ =>
      (lt_of_le_of_lt (hCs (u i) (huR i) _ (by positivity) (huD i)) ENNReal.ofReal_lt_top).ne]
    calc ∑ i, (smoothSobolevOneNorm α (u i)).toReal
        ≤ ∑ _i : Fin d, Cs * (Mp * ((d : ℝ) ^ N * B₀)) := Finset.sum_le_sum fun i _ => huS i
      _ = d * (Cs * (Mp * ((d : ℝ) ^ N * B₀))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- the pairing
  have hdiff : cutoffGradientField hd hsym ha h4 w (cutoffHeatVecTest t y j) -
      cutoffGradientField hd hsym ha h4 w (cutoffHeatVecTest t x j) = vecPairing w u := by
    rw [cutoffGradientField, cutoffGradientField, ← vecPairing_sub, ← map_sub,
      cutoffHeatVecTest, cutoffHeatVecTest, ← Pi.single_sub]
    congr 1
    funext i
    exact cutoffProjection_single hd hsym ha h4 j g i
  rw [hdiff]
  have hX0 : 0 ≤ max X 0 := le_max_right _ _
  calc |vecPairing w u| ≤ X * (vecSmoothSobolevOneNorm α u).toReal := hX u huE
    _ ≤ max X 0 * (vecSmoothSobolevOneNorm α u).toReal :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) ENNReal.toReal_nonneg
    _ ≤ max X 0 * (d * (Cs * (Mp * ((d : ℝ) ^ N * B₀)))) :=
        mul_le_mul_of_nonneg_left hnorm hX0
    _ = d * (Cs * (Mp * ((d : ℝ) ^ N * Ch))) * max X 0 * E := by ring

end Projection

end QSH.WhiteNoise
