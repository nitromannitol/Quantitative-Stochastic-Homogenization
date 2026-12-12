import QuantitativeStochasticHomogenization.Ch09.Sec01.CorrectorRepresentationSemigroup

/-!
# The representation (9.3) of the corrector: the gradient of `P(T)φ_e` (library, piece E3 of P4)

Filled gap: the derivation of (9.3), which the book gives only formally, behind
`correctorRepresentation_9_3_statement` (named input b23, AKM.txt 21580–21595), in its restated
form (b23r). Route b23r-chk2 (c), lc-chk2: `∫ φ_e P_TK = ∫ v_T K = −∫ F · ∇v_T` with
`v_T = P(T)φ_e` (`correctorSemigroup`, piece E2) and `K = ∇·F` (`kernelFlux`, piece E1).

* `exists_lintegral_gauss_gradY_le`: `∫ e^{-c|y − x|²} |∇_yP(T, z, y)| dy ≤ C e^{-c₁|z − x|²}`, from
  the ball bound (9.9) (`exists_greenGradient_ball_bound`) averaged over the centres
  (`lintegral_gauss_mul_le_of_ball`) and `2ab ≤ εa² + b²/ε`.
* `hasWeakGradient_correctorSemigroup`: `∇v_T(y) = ∫ ∇_yP(T, z, y) φ(z) dz` weakly
  (`hasWeakGradient_superposition_local`).
* `integrable_norm_gradSemigroup_mul_gauss`: `|∇v_T|` times every Gaussian is integrable.
* `pairing_eq_neg_integral_kernelFlux_dot`: `∫ φ P_TK = −∫ F · ∇v_T` (piece E1 for `v_T`).
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

namespace CorrectorRepresentation

variable {d : ℕ} {Λ : ℝ}

/-- `|v| ≤ ∑ |v_i|`. -/
theorem euclideanNorm_le_sum_abs (v : Vec d) : euclideanNorm v ≤ ∑ i, |v i| := by
  have h0 : 0 ≤ ∑ i, |v i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hsq : euclideanSq v ≤ (∑ i, |v i|) ^ 2 := by
    unfold euclideanSq dot
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    calc v i * v i = |v i| * |v i| := (abs_mul_abs_self _).symm
      _ ≤ ∑ j, |v i| * |v j| := Finset.single_le_sum (f := fun j => |v i| * |v j|)
          (fun j _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ i)
  exact (Real.sqrt_le_sqrt hsq).trans (Real.sqrt_sq h0).le

/-- The Gaussian `y ↦ e^{-c|y − x|²}` is integrable. -/
theorem integrable_gauss_sub {c : ℝ} (hc : 0 < c) (x : Vec d) :
    Integrable (fun y : Vec d => Real.exp (-c * euclideanSq (y - x))) :=
  (integrable_exp_neg_mul_euclideanSq_sub hc x).congr (Eventually.of_forall fun y => by
    simp only
    rw [euclideanSq_sub_comm_cr x y])

theorem continuous_gauss_sub (c : ℝ) (x : Vec d) :
    Continuous (fun y : Vec d => Real.exp (-c * euclideanSq (y - x))) :=
  Real.continuous_exp.comp (continuous_const.mul
    (continuous_euclideanSq.comp (continuous_id.sub continuous_const)))

/-- `e^{-a|y − x|²} e^{-b|z − y|²} ≤ e^{-(m/2)|z − x|²} e^{-(a/2)|y − x|²}`, `m = min (a/2) b`. -/
theorem gauss_mul_gauss_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x y z : Vec d) :
    Real.exp (-a * euclideanSq (y - x)) * Real.exp (-b * euclideanSq (z - y)) ≤
      Real.exp (-(min (a / 2) b / 2) * euclideanSq (z - x)) *
        Real.exp (-(a / 2) * euclideanSq (y - x)) := by
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.2
  set m := min (a / 2) b with hmdef
  have hm1 : m ≤ a / 2 := min_le_left _ _
  have hm2 : m ≤ b := min_le_right _ _
  have hm0 : 0 ≤ m := le_min (by positivity) hb.le
  have hA := euclideanSq_nonneg_cr (y - x)
  have hB := euclideanSq_nonneg_cr (z - y)
  have htri : euclideanSq (z - x) ≤ 2 * euclideanSq (z - y) + 2 * euclideanSq (y - x) := by
    have h := euclideanSq_le_two_mul_sub_add (y - x) (z - x)
    rw [show y - x - (z - x) = y - z by abel, euclideanSq_sub_comm_cr z y] at h
    exact h
  nlinarith [mul_le_mul_of_nonneg_left htri hm0, mul_le_mul_of_nonneg_right hm1 hA,
    mul_le_mul_of_nonneg_right hm2 hB]

/-- **Averaging over the centres with a Gaussian weight**: if `∫_{B_ρ(y')} q ≤ B(y')` for every
`y'`, then `|B_ρ| ∫ e^{-c|y − x|²} q ≤ ∫ e^{cρ²} e^{-(c/2)|y' − x|²} B(y') dy'`. -/
theorem lintegral_gauss_mul_le_of_ball {q : Vec d → ℝ} (hq : Measurable q) {ρ c : ℝ}
    (hρ : 0 < ρ) (hc : 0 < c) (x : Vec d) {B : Vec d → ℝ≥0∞}
    (hb : ∀ y', ∫⁻ y in ball y' ρ, ENNReal.ofReal (q y) ≤ B y') :
    volume (ball (0 : Vec d) ρ) *
        ∫⁻ y, ENNReal.ofReal (Real.exp (-c * euclideanSq (y - x)) * q y) ≤
      ∫⁻ y', ENNReal.ofReal (Real.exp (c * ρ ^ 2) * Real.exp (-(c / 2) * euclideanSq (y' - x))) *
        B y' := by
  have hm : Measurable (fun y : Vec d =>
      ENNReal.ofReal (Real.exp (-c * euclideanSq (y - x)) * q y)) :=
    ((continuous_gauss_sub c x).measurable.mul hq).ennreal_ofReal
  rw [← lintegral_lintegral_ball _ hm hρ]
  refine lintegral_mono fun y' => ?_
  calc ∫⁻ y in ball y' ρ, ENNReal.ofReal (Real.exp (-c * euclideanSq (y - x)) * q y)
      ≤ ∫⁻ y in ball y' ρ, ENNReal.ofReal (Real.exp (c * ρ ^ 2) *
          Real.exp (-(c / 2) * euclideanSq (y' - x))) * ENNReal.ofReal (q y) := by
        refine setLIntegral_mono' (measurableSet_ball y' ρ) fun y hy => ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        rcases le_or_gt 0 (q y) with hq0 | hq0
        · refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hq0)
          rw [← Real.exp_add]
          apply Real.exp_le_exp.2
          have h1 := euclideanSq_le_two_mul_sub_add (y - x) (y' - x)
          rw [show y - x - (y' - x) = y - y' by abel] at h1
          have h2 : euclideanSq (y - y') < ρ ^ 2 := by
            rw [← euclideanNorm_sq_cr]
            exact pow_lt_pow_left₀ hy (Real.sqrt_nonneg _) two_ne_zero
          have h3 := euclideanSq_nonneg_cr (y - x)
          nlinarith [mul_le_mul_of_nonneg_left h1 hc.le, mul_lt_mul_of_pos_left h2 hc]
        · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
            hq0.le)]
          exact zero_le
    _ = ENNReal.ofReal (Real.exp (c * ρ ^ 2) * Real.exp (-(c / 2) * euclideanSq (y' - x))) *
          ∫⁻ y in ball y' ρ, ENNReal.ofReal (q y) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := by
        gcongr
        exact hb y'

/-- `∫⁻ e^{-c|y − x|²} = ∫ e^{-c|y − x|²}` (as `ENNReal.ofReal`). -/
theorem lintegral_gauss_sub_eq {c : ℝ} (hc : 0 < c) (x : Vec d) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (-c * euclideanSq (y - x))) =
      ENNReal.ofReal (∫ y, Real.exp (-c * euclideanSq (y - x))) :=
  (ofReal_integral_eq_lintegral_ofReal (integrable_gauss_sub hc x)
    (Eventually.of_forall fun _ => (Real.exp_pos _).le)).symm

/-- `∫ |φ(z)| Φ(z) dz < ∞` when `Φ(z) ≤ C e^{-c|z − x|²}` and `∫ e^{-|z|} φ² < ∞`. -/
theorem lintegral_enorm_mul_lt_top_of_gauss {φ : Vec d → ℝ}
    (hφm : AEStronglyMeasurable φ volume)
    (hφw : ∫⁻ z, ENNReal.ofReal (Real.exp (-euclideanNorm z) * φ z ^ 2) < ⊤)
    {Φ : Vec d → ℝ≥0∞} {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c) (x : Vec d)
    (hΦ : ∀ z, Φ z ≤ ENNReal.ofReal (C * Real.exp (-c * euclideanSq (z - x)))) :
    ∫⁻ z, ‖φ z‖ₑ * Φ z < ⊤ := by
  obtain ⟨C', hC', hb⟩ := exists_gaussBound_of_le (k := fun z : Vec d =>
    C * Real.exp (-c * euclideanSq (z - x))) hC hc x fun z => by
      rw [abs_of_nonneg (by positivity), euclideanSq_sub_comm_cr]
  have hi := integrable_mul_of_expWeight hφm hφw
    ((continuous_const.mul (continuous_gauss_sub c x)).aestronglyMeasurable) hC' hb
  refine lt_of_le_of_lt (lintegral_mono fun z => ?_) hi.2
  rw [enorm_mul]
  show _ ≤ ‖φ z‖ₑ * ‖C * Real.exp (-c * euclideanSq (z - x))‖ₑ
  rw [Real.enorm_eq_ofReal (by positivity : 0 ≤ C * Real.exp (-c * euclideanSq (z - x)))]
  gcongr
  exact hΦ z

/-- **A compact set under a Gaussian**: `∫_S g ≤ e^R ∫ e^{-|y|²} g`. -/
theorem exists_setLIntegral_le_gauss {S : Set (Vec d)} (hS : IsCompact S) :
    ∃ R : ℝ, ∀ g : Vec d → ℝ≥0∞, ∫⁻ y in S, g y ≤ ENNReal.ofReal (Real.exp R) *
      ∫⁻ y, ENNReal.ofReal (Real.exp (-1 * euclideanSq (y - 0))) * g y := by
  obtain ⟨R, hR⟩ := hS.bddAbove_image continuous_euclideanSq.continuousOn
  refine ⟨R, fun g => ?_⟩
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_trans (setLIntegral_mono' hS.isClosed.measurableSet fun y hy => ?_)
    (setLIntegral_le_lintegral _ _)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  have h0 : euclideanSq y ≤ R := hR ⟨y, hy, rfl⟩
  have h1 : 1 ≤ Real.exp (R + -1 * euclideanSq (y - 0)) :=
    Real.one_le_exp (by rw [sub_zero]; linarith)
  calc g y = 1 * g y := (one_mul _).symm
    _ ≤ _ := by
        gcongr
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal h1

/-- **The semigroup gradient applied to `φ`**: `∇v_T(y) = ∫ ∇_yP(T, z, y) φ(z) dz`. -/
def gradSemigroup (D : ℝ → Vec d → Vec d → Vec d) (φ : Vec d → ℝ) (T : ℝ) (y : Vec d) : Vec d :=
  fun i => ∫ z, D T z y i * φ z

section Green

variable {a : CoefficientField d Λ} {G : ℝ → Vec d → Vec d → ℝ}
  {DxG D : ℝ → Vec d → Vec d → Vec d}

/-- **The Green gradient against a Gaussian** (from (9.9), AKM.txt 21667–21675): for `T > 0`,
`x` and `c > 0` there are `C`, `c₁ > 0` with
`∫ e^{-c|y − x|²} |∇_yP(T, z, y)| dy ≤ C e^{-c₁|z − x|²}` for every `z`. -/
theorem exists_lintegral_gauss_gradY_le (hE1 : propositionE1_statement d Λ) (hΛ : 1 ≤ Λ)
    (hG : IsParabolicGreenFunction a G DxG D)
    (hm : Measurable (fun p : ℝ × Vec d × Vec d => D p.1 p.2.1 p.2.2))
    (hY : ∀ t : ℝ, 0 < t → ∀ x : Vec d, HasWeakGradient univ (G t x) (D t x))
    {T : ℝ} (hT : 0 < T) (x : Vec d) {c : ℝ} (hc : 0 < c) :
    ∃ C c₁ : ℝ, 0 ≤ C ∧ 0 < c₁ ∧ ∀ z : Vec d,
      ∫⁻ y, ENNReal.ofReal (Real.exp (-c * euclideanSq (y - x)) * euclideanNorm (D T z y)) ≤
        ENNReal.ofReal (C * Real.exp (-c₁ * euclideanSq (z - x))) := by
  obtain ⟨K, hK, hball⟩ := exists_greenGradient_ball_bound hE1 hΛ
  have hΛ0 : 0 < Λ := by linarith
  set ρ : ℝ := Real.sqrt T / 4 with hρ
  have hρ0 : 0 < ρ := by positivity
  set V : ℝ := volume.real (ball (0 : Vec d) ρ) with hV
  have hV0 : 0 < V := volume_real_ball_pos 0 hρ0
  have hVe : volume (ball (0 : Vec d) ρ) = ENNReal.ofReal V := by
    rw [hV, measureReal_def, ENNReal.ofReal_toReal (volume_ball_ne_top' 0 ρ)]
  set K₁ : ℝ := K * T ^ (-(d : ℝ) / 2) / Real.sqrt T with hK₁
  set b : ℝ := (2 * Λ)⁻¹ / (2 * T) with hbdef
  have hb0 : 0 < b := by positivity
  set m : ℝ := min (c / 2 / 2) b / 2 with hmdef
  have hm0 : 0 < m := by
    have : 0 < min (c / 2 / 2) b := lt_min (by positivity) hb0
    positivity
  set I₀ : ℝ := ∫ y, Real.exp (-c * euclideanSq (y - x)) with hI₀
  set I₁ : ℝ := ∫ y', Real.exp (-(c / 2 / 2) * euclideanSq (y' - x)) with hI₁
  have hI₀0 : 0 ≤ I₀ := integral_nonneg fun _ => (Real.exp_pos _).le
  have hI₁0 : 0 ≤ I₁ := integral_nonneg fun _ => (Real.exp_pos _).le
  set C₂ : ℝ := Real.exp (c * ρ ^ 2) * K₁ ^ 2 * I₁ with hC₂
  have hC₂0 : 0 ≤ C₂ := by positivity
  refine ⟨(I₀ + C₂) / 2, m / 2, by positivity, by positivity, fun z => ?_⟩
  have hDm : Measurable (fun y => D T z y) :=
    hm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hq : Measurable (fun y => euclideanSq (D T z y)) :=
    continuous_euclideanSq.measurable.comp hDm
  -- the ball bound, at every centre
  have hb' : ∀ y', ∫⁻ y in ball y' ρ, ENNReal.ofReal (euclideanSq (D T z y)) ≤
      ENNReal.ofReal (V * K₁ ^ 2 * Real.exp (-b * euclideanSq (z - y'))) := fun y' => by
    refine (hball a G DxG D hG hm hY T hT z y').trans (le_of_eq ?_)
    congr 1
    have hsT : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT.le
    have e : Real.exp (-b * euclideanSq (z - y')) =
        Real.exp (-(2 * Λ)⁻¹ * euclideanSq (z - y') / (4 * T)) ^ 2 := by
      rw [← Real.exp_nat_mul, hbdef]
      congr 1
      field_simp
      ring
    rw [e, hV, hρ, hK₁, div_pow, div_pow, hsT]
    ring
  -- the squared bound
  have hsq : ∫⁻ y, ENNReal.ofReal (Real.exp (-c * euclideanSq (y - x)) *
      euclideanSq (D T z y)) ≤ ENNReal.ofReal (C₂ * Real.exp (-m * euclideanSq (z - x))) := by
    have havg := lintegral_gauss_mul_le_of_ball hq hρ0 hc x hb'
    have hr : ∫⁻ y', ENNReal.ofReal (Real.exp (c * ρ ^ 2) *
        Real.exp (-(c / 2) * euclideanSq (y' - x))) *
          ENNReal.ofReal (V * K₁ ^ 2 * Real.exp (-b * euclideanSq (z - y'))) ≤
        ENNReal.ofReal V * ENNReal.ofReal (C₂ * Real.exp (-m * euclideanSq (z - x))) := by
      calc ∫⁻ y', ENNReal.ofReal (Real.exp (c * ρ ^ 2) *
            Real.exp (-(c / 2) * euclideanSq (y' - x))) *
              ENNReal.ofReal (V * K₁ ^ 2 * Real.exp (-b * euclideanSq (z - y')))
          ≤ ∫⁻ y', ENNReal.ofReal (Real.exp (c * ρ ^ 2) * (V * K₁ ^ 2) *
              Real.exp (-m * euclideanSq (z - x))) *
              ENNReal.ofReal (Real.exp (-(c / 2 / 2) * euclideanSq (y' - x))) := by
            refine lintegral_mono fun y' => ?_
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have h := gauss_mul_gauss_le (by positivity : 0 < c / 2) hb0 x y' z
            have hpos : 0 ≤ Real.exp (c * ρ ^ 2) * (V * K₁ ^ 2) := by positivity
            calc Real.exp (c * ρ ^ 2) * Real.exp (-(c / 2) * euclideanSq (y' - x)) *
                  (V * K₁ ^ 2 * Real.exp (-b * euclideanSq (z - y')))
                = Real.exp (c * ρ ^ 2) * (V * K₁ ^ 2) * (Real.exp (-(c / 2) *
                    euclideanSq (y' - x)) * Real.exp (-b * euclideanSq (z - y'))) := by ring
              _ ≤ Real.exp (c * ρ ^ 2) * (V * K₁ ^ 2) *
                  (Real.exp (-m * euclideanSq (z - x)) *
                    Real.exp (-(c / 2 / 2) * euclideanSq (y' - x))) :=
                  mul_le_mul_of_nonneg_left h hpos
              _ = _ := by ring
        _ = ENNReal.ofReal (Real.exp (c * ρ ^ 2) * (V * K₁ ^ 2) *
              Real.exp (-m * euclideanSq (z - x))) * ENNReal.ofReal I₁ := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              lintegral_gauss_sub_eq (by positivity) x]
        _ = ENNReal.ofReal V * ENNReal.ofReal (C₂ * Real.exp (-m * euclideanSq (z - x))) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hV0.le, hC₂]
            congr 1
            ring
    rw [hVe] at havg
    have h := havg.trans hr
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hV0).ne' ENNReal.ofReal_ne_top).1 h
  -- `2ab ≤ εa² + b²/ε`
  set ε : ℝ := Real.exp (-(m / 2) * euclideanSq (z - x)) with hε
  have hε0 : 0 < ε := Real.exp_pos _
  have hpt : ∀ y, ENNReal.ofReal (Real.exp (-c * euclideanSq (y - x)) * euclideanNorm (D T z y)) ≤
      ENNReal.ofReal (ε / 2 * Real.exp (-c * euclideanSq (y - x))) +
        ENNReal.ofReal (1 / (2 * ε)) * ENNReal.ofReal (Real.exp (-c * euclideanSq (y - x)) *
          euclideanSq (D T z y)) := fun y => by
    rw [← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by
        have := euclideanSq_nonneg_cr (D T z y)
        positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    set w := Real.exp (-c * euclideanSq (y - x)) with hw
    have hw0 : 0 < w := Real.exp_pos _
    have hn : euclideanSq (D T z y) = euclideanNorm (D T z y) ^ 2 := (euclideanNorm_sq_cr _).symm
    rw [hn]
    set n := euclideanNorm (D T z y)
    have key : ε / 2 * w + 1 / (2 * ε) * (w * n ^ 2) - w * n = w * (ε - n) ^ 2 / (2 * ε) := by
      field_simp
      ring
    have : 0 ≤ w * (ε - n) ^ 2 / (2 * ε) := by positivity
    linarith
  have hmeas1 : Measurable (fun y : Vec d =>
      ENNReal.ofReal (ε / 2 * Real.exp (-c * euclideanSq (y - x)))) :=
    (measurable_const.mul (continuous_gauss_sub c x).measurable).ennreal_ofReal
  calc ∫⁻ y, ENNReal.ofReal (Real.exp (-c * euclideanSq (y - x)) * euclideanNorm (D T z y))
      ≤ ∫⁻ y, (ENNReal.ofReal (ε / 2 * Real.exp (-c * euclideanSq (y - x))) +
          ENNReal.ofReal (1 / (2 * ε)) * ENNReal.ofReal (Real.exp (-c * euclideanSq (y - x)) *
            euclideanSq (D T z y))) := lintegral_mono hpt
    _ = ENNReal.ofReal (ε / 2) * ENNReal.ofReal I₀ + ENNReal.ofReal (1 / (2 * ε)) *
          ∫⁻ y, ENNReal.ofReal (Real.exp (-c * euclideanSq (y - x)) * euclideanSq (D T z y)) := by
        rw [lintegral_add_left hmeas1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        simp_rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ ε / 2)]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_gauss_sub_eq hc x]
    _ ≤ ENNReal.ofReal (ε / 2) * ENNReal.ofReal I₀ + ENNReal.ofReal (1 / (2 * ε)) *
          ENNReal.ofReal (C₂ * Real.exp (-m * euclideanSq (z - x))) := by gcongr
    _ = ENNReal.ofReal ((I₀ + C₂) / 2 * Real.exp (-(m / 2) * euclideanSq (z - x))) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        have e : Real.exp (-m * euclideanSq (z - x)) = ε * ε := by
          rw [hε, ← Real.exp_add]
          congr 1
          ring
        rw [e]
        field_simp
        rw [hε]
        ring

/-- **The Green function against a Gaussian** (Gaussian bound (9.8)):
`∫ e^{-|y − x|²}|P(T, z, y)| dy ≤ C e^{-c₁|z − x|²}`. -/
theorem exists_lintegral_gauss_green_le {CG α : ℝ}
    (hGa : SemigroupRegularity.HasGaussianBound G CG α) (hCG : 0 ≤ CG) (hα : 0 < α)
    {T : ℝ} (hT : 0 < T) (x : Vec d) :
    ∃ C c₁ : ℝ, 0 ≤ C ∧ 0 < c₁ ∧ ∀ z : Vec d,
      ∫⁻ y, ENNReal.ofReal (Real.exp (-1 * euclideanSq (y - x))) * ‖G T z y‖ₑ ≤
        ENNReal.ofReal (C * Real.exp (-c₁ * euclideanSq (z - x))) := by
  set M : ℝ := CG * T ^ (-(d : ℝ) / 2) with hMdef
  set β : ℝ := α / (4 * T) with hβdef
  have hβ : 0 < β := by positivity
  have hM : 0 ≤ M := by positivity
  set I : ℝ := ∫ y, Real.exp (-(1 / 2) * euclideanSq (y - x)) with hIdef
  have hI : 0 ≤ I := integral_nonneg fun _ => (Real.exp_pos _).le
  have hmin : 0 < min (1 / 2) β := lt_min (by norm_num) hβ
  refine ⟨M * I, min (1 / 2) β / 2, by positivity, by positivity, fun z => ?_⟩
  calc ∫⁻ y, ENNReal.ofReal (Real.exp (-1 * euclideanSq (y - x))) * ‖G T z y‖ₑ
      ≤ ∫⁻ y, ENNReal.ofReal (M * Real.exp (-(min (1 / 2) β / 2) * euclideanSq (z - x))) *
          ENNReal.ofReal (Real.exp (-(1 / 2) * euclideanSq (y - x))) := by
        refine lintegral_mono fun y => ?_
        rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hg : |G T z y| ≤ M * Real.exp (-β * euclideanSq (z - y)) := by
          refine (hGa T hT z y).trans (le_of_eq ?_)
          rw [hMdef, hβdef]
          congr 2
          ring
        have h := gauss_mul_gauss_le one_pos hβ x y z
        calc Real.exp (-1 * euclideanSq (y - x)) * |G T z y|
            ≤ Real.exp (-1 * euclideanSq (y - x)) * (M * Real.exp (-β * euclideanSq (z - y))) :=
              mul_le_mul_of_nonneg_left hg (Real.exp_pos _).le
          _ = M * (Real.exp (-1 * euclideanSq (y - x)) * Real.exp (-β * euclideanSq (z - y))) := by
              ring
          _ ≤ M * (Real.exp (-(min (1 / 2) β / 2) * euclideanSq (z - x)) *
                Real.exp (-(1 / 2) * euclideanSq (y - x))) := mul_le_mul_of_nonneg_left h hM
          _ = _ := by ring
    _ = ENNReal.ofReal (M * Real.exp (-(min (1 / 2) β / 2) * euclideanSq (z - x))) *
          ENNReal.ofReal I := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_gauss_sub_eq (by norm_num) x]
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring

/-- **The weak gradient of `v_T = P(T)φ`** is `∇v_T = ∫ ∇_yP(T, z, ·) φ(z) dz`
(`hasWeakGradient_superposition_local`: the integrability on compact sets comes from
the two Gaussian bounds above and `∫ e^{-|z|} φ² < ∞`). -/
theorem hasWeakGradient_correctorSemigroup (hE1 : propositionE1_statement d Λ) (hΛ : 1 ≤ Λ)
    (hG : IsParabolicGreenFunction a G DxG D)
    (hm : Measurable (fun p : ℝ × Vec d × Vec d => D p.1 p.2.1 p.2.2))
    (hY : ∀ t : ℝ, 0 < t → ∀ x : Vec d, HasWeakGradient univ (G t x) (D t x))
    {CG α : ℝ} (hGa : SemigroupRegularity.HasGaussianBound G CG α) (hCG : 0 ≤ CG) (hα : 0 < α)
    {φ : Vec d → ℝ} (hφm : AEStronglyMeasurable φ volume)
    (hφw : ∫⁻ z, ENNReal.ofReal (Real.exp (-euclideanNorm z) * φ z ^ 2) < ⊤)
    {T : ℝ} (hT : 0 < T) :
    HasWeakGradient univ (correctorSemigroup G φ T) (gradSemigroup D φ T) := by
  set ψ := hφm.mk φ with hψ
  have hψm : Measurable ψ := hφm.stronglyMeasurable_mk.measurable
  have hψw : ∫⁻ z, ENNReal.ofReal (Real.exp (-euclideanNorm z) * ψ z ^ 2) < ⊤ := by
    refine lt_of_le_of_lt (le_of_eq (lintegral_congr_ae ?_)) hφw
    filter_upwards [hφm.ae_eq_mk] with z hz
    rw [hz]
  have e1 : correctorSemigroup G φ T = fun y => ∫ z, ψ z * G T z y := funext fun y => by
    unfold correctorSemigroup
    refine integral_congr_ae ?_
    filter_upwards [hφm.ae_eq_mk] with z hz
    rw [hz, mul_comm]
  have e2 : gradSemigroup D φ T = fun y i => ∫ z, ψ z * D T z y i := by
    funext y i
    unfold gradSemigroup
    refine integral_congr_ae ?_
    filter_upwards [hφm.ae_eq_mk] with z hz
    rw [hz, mul_comm]
  rw [e1, e2]
  have hDm : Measurable (fun q : Vec d × Vec d => D T q.1 q.2) :=
    hm.comp (measurable_const.prodMk measurable_id)
  obtain ⟨Cg, cg, hCg, hcg, hbg⟩ := exists_lintegral_gauss_green_le hGa hCG hα hT 0
  obtain ⟨Cd, cd, hCd, hcd, hbd⟩ := exists_lintegral_gauss_gradY_le hE1 hΛ hG hm hY hT 0 one_pos
  refine SemigroupRegularity.hasWeakGradient_superposition_local (K := ψ) (F := fun z y => G T z y)
    (DF := fun z y => D T z y) hψm (continuous_green_uncurry hG hT).measurable hDm
    (fun S hS => ?_) (fun S hS => ?_) (Eventually.of_forall fun z => hY T hT z)
  · obtain ⟨R, hR⟩ := exists_setLIntegral_le_gauss hS
    refine lintegral_enorm_mul_lt_top_of_gauss hψm.aestronglyMeasurable hψw
      (C := Real.exp R * Cg) (by positivity) hcg 0 fun z => ?_
    refine (hR _).trans ?_
    rw [mul_assoc (Real.exp R), ENNReal.ofReal_mul (Real.exp_pos _).le]
    gcongr
    exact hbg z
  · obtain ⟨R, hR⟩ := exists_setLIntegral_le_gauss hS
    refine lintegral_enorm_mul_lt_top_of_gauss hψm.aestronglyMeasurable hψw
      (C := Real.exp R * Cd) (by positivity) hcd 0 fun z => ?_
    refine (hR _).trans ?_
    rw [mul_assoc (Real.exp R), ENNReal.ofReal_mul (Real.exp_pos _).le]
    gcongr
    refine le_trans (le_of_eq (lintegral_congr fun y => ?_)) (hbd z)
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le]

/-- `∇v_T` is a.e. strongly measurable. -/
theorem aestronglyMeasurable_gradSemigroup
    (hm : Measurable (fun p : ℝ × Vec d × Vec d => D p.1 p.2.1 p.2.2))
    {φ : Vec d → ℝ} (hφm : AEStronglyMeasurable φ volume) {T : ℝ} :
    AEStronglyMeasurable (gradSemigroup D φ T) volume := by
  have hψm : Measurable (hφm.mk φ) := hφm.stronglyMeasurable_mk.measurable
  have e : gradSemigroup D φ T = fun y i => ∫ z, D T z y i * hφm.mk φ z := by
    funext y i
    unfold gradSemigroup
    refine integral_congr_ae ?_
    filter_upwards [hφm.ae_eq_mk] with z hz
    rw [hz]
  rw [e]
  refine (measurable_pi_iff.2 fun i => ?_).aestronglyMeasurable
  have hF : Measurable (fun p : Vec d × Vec d => D T p.2 p.1 i * hφm.mk φ p.2) :=
    ((measurable_pi_apply i).comp (hm.comp
      (measurable_const.prodMk (measurable_snd.prodMk measurable_fst)))).mul
      (hψm.comp measurable_snd)
  exact (hF.stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure (Vec d)))).measurable

/-- **`|∇v_T|` times a Gaussian is integrable** (Tonelli and `exists_lintegral_gauss_gradY_le`). -/
theorem integrable_norm_gradSemigroup_mul_gauss (hE1 : propositionE1_statement d Λ)
    (hΛ : 1 ≤ Λ) (hG : IsParabolicGreenFunction a G DxG D)
    (hm : Measurable (fun p : ℝ × Vec d × Vec d => D p.1 p.2.1 p.2.2))
    (hY : ∀ t : ℝ, 0 < t → ∀ x : Vec d, HasWeakGradient univ (G t x) (D t x))
    {φ : Vec d → ℝ} (hφm : AEStronglyMeasurable φ volume)
    (hφw : ∫⁻ z, ENNReal.ofReal (Real.exp (-euclideanNorm z) * φ z ^ 2) < ⊤)
    {T : ℝ} (hT : 0 < T) (x : Vec d) {c : ℝ} (hc : 0 < c) :
    Integrable (fun y => euclideanNorm (gradSemigroup D φ T y) *
      Real.exp (-c * euclideanSq (y - x))) := by
  obtain ⟨Cd, cd, hCd, hcd, hbd⟩ := exists_lintegral_gauss_gradY_le hE1 hΛ hG hm hY hT x hc
  have hnm : AEStronglyMeasurable (fun y => euclideanNorm (gradSemigroup D φ T y)) volume :=
    euclideanNorm_continuous.comp_aestronglyMeasurable (aestronglyMeasurable_gradSemigroup hm hφm)
  refine ⟨hnm.mul (continuous_gauss_sub c x).aestronglyMeasurable, ?_⟩
  have hpt : ∀ y, ENNReal.ofReal (euclideanNorm (gradSemigroup D φ T y)) ≤
      (d : ℝ≥0∞) * ∫⁻ z, ENNReal.ofReal (euclideanNorm (D T z y)) * ‖φ z‖ₑ := fun y => by
    calc ENNReal.ofReal (euclideanNorm (gradSemigroup D φ T y))
        ≤ ENNReal.ofReal (∑ i, |gradSemigroup D φ T y i|) :=
          ENNReal.ofReal_le_ofReal (euclideanNorm_le_sum_abs _)
      _ = ∑ i, ‖gradSemigroup D φ T y i‖ₑ := by
          rw [ENNReal.ofReal_sum_of_nonneg fun i _ => abs_nonneg _]
          simp_rw [Real.enorm_eq_ofReal_abs]
      _ ≤ ∑ _i : Fin d, ∫⁻ z, ENNReal.ofReal (euclideanNorm (D T z y)) * ‖φ z‖ₑ := by
          refine Finset.sum_le_sum fun i _ => ?_
          refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun z => ?_)
          rw [enorm_mul, Real.enorm_eq_ofReal_abs]
          gcongr
          exact abs_apply_le_euclideanNorm'' _ _
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hNm : Measurable (fun p : Vec d × Vec d => ENNReal.ofReal
      (Real.exp (-c * euclideanSq (p.1 - x)) * euclideanNorm (D T p.2 p.1))) :=
    (((continuous_gauss_sub c x).measurable.comp measurable_fst).mul
      (euclideanNorm_continuous.measurable.comp (hm.comp
        (measurable_const.prodMk (measurable_snd.prodMk measurable_fst))))).ennreal_ofReal
  have hswap : AEMeasurable (Function.uncurry fun (y z : Vec d) => ‖φ z‖ₑ *
      ENNReal.ofReal (Real.exp (-c * euclideanSq (y - x)) * euclideanNorm (D T z y)))
      ((volume : Measure (Vec d)).prod volume) :=
    (hφm.aemeasurable.enorm.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_snd).mul hNm.aemeasurable
  have hlt := lintegral_enorm_mul_lt_top_of_gauss hφm hφw hCd hcd x hbd
  refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (ENNReal.natCast_lt_top d) hlt)
  calc ∫⁻ y, ‖euclideanNorm (gradSemigroup D φ T y) * Real.exp (-c * euclideanSq (y - x))‖ₑ
      ≤ ∫⁻ y, (d : ℝ≥0∞) * ∫⁻ z, ‖φ z‖ₑ *
          ENNReal.ofReal (Real.exp (-c * euclideanSq (y - x)) * euclideanNorm (D T z y)) := by
        refine lintegral_mono fun y => ?_
        have hn : 0 ≤ euclideanNorm (gradSemigroup D φ T y) := Real.sqrt_nonneg _
        rw [Real.enorm_eq_ofReal (mul_nonneg hn (Real.exp_pos _).le), ENNReal.ofReal_mul hn]
        calc ENNReal.ofReal (euclideanNorm (gradSemigroup D φ T y)) *
              ENNReal.ofReal (Real.exp (-c * euclideanSq (y - x)))
            ≤ (d : ℝ≥0∞) * (∫⁻ z, ENNReal.ofReal (euclideanNorm (D T z y)) * ‖φ z‖ₑ) *
              ENNReal.ofReal (Real.exp (-c * euclideanSq (y - x))) := by
              gcongr
              exact hpt y
          _ = _ := by
              rw [mul_assoc, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
              congr 1
              refine lintegral_congr fun z => ?_
              rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
              ring
    _ = (d : ℝ≥0∞) * ∫⁻ z, ∫⁻ y, ‖φ z‖ₑ *
          ENNReal.ofReal (Real.exp (-c * euclideanSq (y - x)) * euclideanNorm (D T z y)) := by
        rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top d), lintegral_lintegral_swap hswap]
    _ = (d : ℝ≥0∞) * ∫⁻ z, ‖φ z‖ₑ * ∫⁻ y,
          ENNReal.ofReal (Real.exp (-c * euclideanSq (y - x)) * euclideanNorm (D T z y)) := by
        congr 1
        exact lintegral_congr fun z => lintegral_const_mul' _ _ enorm_ne_top

/-- **`∫ φ P_TK = −∫ F · ∇v_T`** for `K = P̄(s', x − ·) − P̄(s, x − ·)` and its flux `F`
(`kernelFlux`): pieces E1 (`integral_mul_kernelDiff_eq`) and E2 for `v_T = P(T)φ`. -/
theorem pairing_eq_neg_integral_kernelFlux_dot {A : Mat d} (hsymm : A.transpose = A)
    (hA : HomogenizedMatrixBounds A Λ) (hE1 : propositionE1_statement d Λ) (hΛ : 1 ≤ Λ)
    (hG : IsParabolicGreenFunction a G DxG D)
    (hm : Measurable (fun p : ℝ × Vec d × Vec d => D p.1 p.2.1 p.2.2))
    (hY : ∀ t : ℝ, 0 < t → ∀ x : Vec d, HasWeakGradient univ (G t x) (D t x))
    {CG α : ℝ} (hGa : SemigroupRegularity.HasGaussianBound G CG α) (hCG : 0 ≤ CG) (hα : 0 < α)
    {φ : Vec d → ℝ} (hφm : AEStronglyMeasurable φ volume)
    (hφw : ∫⁻ z, ENNReal.ofReal (Real.exp (-euclideanNorm z) * φ z ^ 2) < ⊤)
    {T : ℝ} (hT : 0 < T) (x : Vec d) {s s' : ℝ} (hs : 0 < s) (hs' : 0 < s') :
    ∫ z, φ z * ∫ y, G T z y * kernelDiff A x s s' y =
      -∫ y, dot (kernelFlux A x s s' y) (gradSemigroup D φ T y) := by
  obtain ⟨CK, hCK, hKb⟩ := exists_kernelDiff_gaussBound hsymm hΛ hA x hs hs'
  rw [(pairing_eq_integral_correctorSemigroup_mul hG hGa hCG hα hφm hφw
    (continuous_kernelDiff A x s s') hCK hKb hT).2]
  exact integral_mul_kernelDiff_eq hsymm hΛ hA
    (hasWeakGradient_correctorSemigroup hE1 hΛ hG hm hY hGa hCG hα hφm hφw hT)
    (aestronglyMeasurable_correctorSemigroup hG hφm hT) (aestronglyMeasurable_gradSemigroup hm hφm)
    x (fun c hc => integrable_correctorSemigroup_mul_gauss hG hGa hCG hα hφm hφw hT x hc)
    (fun c hc => integrable_norm_gradSemigroup_mul_gauss hE1 hΛ hG hm hY hφm hφw hT x hc) hs hs'

end Green

end CorrectorRepresentation

end QSH
