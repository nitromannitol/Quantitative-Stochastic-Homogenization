import QuantitativeStochasticHomogenization.AppB.FracNearIncrements
import QuantitativeStochasticHomogenization.Ch06.Sec02.FracPoincare

/-!
# Remark B.12, α-uniform `L^{p*}` part: the uniform `L^p` Poincaré inequality on a cube

No printed proof: p. 469 (Remark B.12) cites [96, Sect. 10.2.3]. The route is
reconstructed, not compared with [96], with Lemma 7; `J_Q(u) = gagliardoIntegral α p Q u`.

* Lemma 7: for `Q = cube z s` and measurable `u ∈ L^p(Q)`,
  `‖u − (u)_Q‖^p_{L^p(Q)} ≤ C_P s^{αp} (1 − α) J_Q(u)`, `C_P = 2 p d^d`: Jensen (the step `hb`
  of `eLpNorm_sub_setAverage_cube_le_fractional_of_ne_top`), the substitution `y = x + h`
  (`J_U = ∫ φ_U(h) |h|^{−d−αp} dh`), `φ_Q = 0` off `B_{√d s}`, and Lemma 1 with (1b).

Reading choices: `C_P = poincareUniformConst d p`. Lemma 7 assumes `αp ≤ d`
(the route uses `αp < d` only in `d^{(d+αp)/2} ≤ d^d`), and a measurable `u` (Theorem 10 takes a
measurable representative first).
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- `φ_U(h) = ∫ 1_U(x) 1_U(x + h) |w(x + h) − w(x)|^p dx`. -/
def incrementEnergyOn (p : ℝ) (U : Set (Vec d)) (w : Vec d → ℝ) (h : Vec d) : ℝ≥0∞ :=
  ∫⁻ x, (U ∩ {x | x + h ∈ U}).indicator (fun x => ‖w (x + h) - w x‖ₑ ^ p) x

/-- `C_P = 2 p d^d` (Lemma 7). -/
def poincareUniformConst (d : ℕ) (p : ℝ) : ℝ := 2 * p * (d : ℝ) ^ d

/-- Measurability of the shifted integrand on `U × ℝ^d`. -/
private theorem measurable_shift_fpu {U : Set (Vec d)} (hU : MeasurableSet U)
    {F : Vec d → Vec d → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) :
    Measurable (Function.uncurry fun x h =>
      (U ∩ {x | x + h ∈ U}).indicator (fun x => F x (x + h)) x) := by
  have hS : MeasurableSet {z : Vec d × Vec d | z.1 ∈ U ∧ z.1 + z.2 ∈ U} :=
    (measurable_fst hU).inter ((measurable_fst.add measurable_snd) hU)
  exact (hF.comp (measurable_fst.prodMk (measurable_fst.add measurable_snd))).indicator hS

/-- The substitution `y = x + h` and Tonelli on `U × U`:
`∫_U ∫_U F(x, y) = ∫ ∫ 1_U(x) 1_U(x + h) F(x, x + h) dx dh`. -/
theorem setLIntegral_setLIntegral_eq_lintegral_shift {U : Set (Vec d)} (hU : MeasurableSet U)
    {F : Vec d → Vec d → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) :
    ∫⁻ x in U, ∫⁻ y in U, F x y =
      ∫⁻ h, ∫⁻ x, (U ∩ {x | x + h ∈ U}).indicator (fun x => F x (x + h)) x := by
  have hpt : ∀ h x, U.indicator (fun x => U.indicator (F x) (x + h)) x =
      (U ∩ {x | x + h ∈ U}).indicator (fun x => F x (x + h)) x := fun h x => by
    by_cases hx : x ∈ U <;> by_cases hxh : x + h ∈ U <;> simp [indicator, hx, hxh]
  calc ∫⁻ x in U, ∫⁻ y in U, F x y
      = ∫⁻ x, U.indicator (fun x => ∫⁻ y, U.indicator (F x) y) x := by
        simp_rw [← lintegral_indicator hU]
    _ = ∫⁻ x, ∫⁻ h, U.indicator (fun x => U.indicator (F x) (x + h)) x := by
        refine lintegral_congr fun x => ?_
        by_cases hx : x ∈ U
        · simp only [indicator_of_mem hx]
          exact (lintegral_add_left_eq_self (U.indicator (F x)) x).symm
        · simp [indicator_of_notMem hx]
    _ = _ := by
        simp_rw [hpt]
        exact lintegral_lintegral_swap (measurable_shift_fpu hU hF).aemeasurable

/-- `φ_U` is measurable. -/
theorem measurable_incrementEnergyOn (p : ℝ) {U : Set (Vec d)} (hU : MeasurableSet U)
    {w : Vec d → ℝ} (hw : Measurable w) : Measurable (incrementEnergyOn p U w) :=
  (measurable_shift_fpu hU (F := fun x y => ‖w y - w x‖ₑ ^ p)
    (((hw.comp measurable_snd).sub (hw.comp measurable_fst)).enorm.pow_const p))
    |>.lintegral_prod_left'

/-- `J_U(w) = ∫ φ_U(h) |h|^{−d−αp} dh`. -/
theorem gagliardoIntegral_eq_lintegral_incrementEnergyOn (α p : ℝ) (hp : 0 ≤ p)
    {U : Set (Vec d)} (hU : MeasurableSet U) {w : Vec d → ℝ} (hw : Measurable w) :
    gagliardoIntegral α p U w =
      ∫⁻ h, incrementEnergyOn p U w h * incrementKernel d (α * p) h := by
  have hFm : Measurable (Function.uncurry fun x y : Vec d =>
      ENNReal.ofReal (|w x - w y| ^ p / euclideanNorm (x - y) ^ ((d : ℝ) + α * p))) := by
    have hn : Measurable fun z : Vec d × Vec d => euclideanNorm (z.1 - z.2) :=
      euclideanNorm_continuous.measurable.comp (measurable_fst.sub measurable_snd)
    have hd' : Measurable fun z : Vec d × Vec d => |w z.1 - w z.2| :=
      ((hw.comp measurable_fst).sub (hw.comp measurable_snd)).abs
    exact ENNReal.measurable_ofReal.comp ((hd'.pow_const p).div (hn.pow_const _))
  unfold gagliardoIntegral
  rw [setLIntegral_setLIntegral_eq_lintegral_shift hU hFm]
  refine lintegral_congr fun h => ?_
  have hpt : ∀ x, ENNReal.ofReal (|w x - w (x + h)| ^ p /
      euclideanNorm (x - (x + h)) ^ ((d : ℝ) + α * p)) =
        ‖w (x + h) - w x‖ₑ ^ p * incrementKernel d (α * p) h := fun x => by
    rw [show euclideanNorm (x - (x + h)) = euclideanNorm h by
        rw [show euclideanNorm (x - (x + h)) = PDE.vecEuclideanNorm (x - (x + h)) from rfl,
          PDE.vecEuclideanNorm_sub_comm, add_sub_cancel_left]; rfl,
      incrementKernel, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp,
      Real.norm_eq_abs, abs_sub_comm, div_eq_mul_inv, ← Real.rpow_neg (zero_le_euclideanNorm h),
      ENNReal.ofReal_mul (by positivity)]
  simp_rw [hpt, indicator_mul_const]
  exact lintegral_mul_const' _ _ ENNReal.ofReal_ne_top

/-- The midpoint of `x` and `x + 2h` lies in the cube when both ends do. -/
private theorem add_mem_cube_fpu {z x h : Vec d} {s : ℝ} (hx : x ∈ cube z s)
    (h2 : x + (2 : ℝ) • h ∈ cube z s) : x + h ∈ cube z s := by
  simp only [cube, mem_ofPred_eq] at hx h2 ⊢
  intro i
  have h1 := hx i
  have h3 := h2 i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, abs_lt] at h1 h3 ⊢
  constructor <;> linarith [h1.1, h1.2, h3.1, h3.2]

/-- **(1b)** on a cube: `φ_Q(2h) ≤ 2^p φ_Q(h)`. -/
theorem incrementEnergyOn_two_smul_le {p : ℝ} (hp : 1 ≤ p) (z : Vec d) (s : ℝ)
    {w : Vec d → ℝ} (hw : Measurable w) (h : Vec d) :
    incrementEnergyOn p (cube z s) w ((2 : ℝ) • h) ≤
      (2 : ℝ≥0∞) ^ p * incrementEnergyOn p (cube z s) w h := by
  set Q := cube z s
  have hQ : MeasurableSet Q := measurableSet_cube_eq z s
  set g : Vec d → ℝ≥0∞ :=
    (Q ∩ {x | x + h ∈ Q}).indicator (fun x => ‖w (x + h) - w x‖ₑ ^ p) with hg
  have hgm : Measurable g := (((hw.comp (measurable_id.add_const h)).sub hw).enorm.pow_const
    p).indicator (hQ.inter (measurable_add_const h hQ))
  have hpt : ∀ x, (Q ∩ {x | x + (2 : ℝ) • h ∈ Q}).indicator
      (fun x => ‖w (x + (2 : ℝ) • h) - w x‖ₑ ^ p) x ≤ 2 ^ (p - 1) * (g (x + h) + g x) := by
    intro x
    by_cases hx : x ∈ Q ∩ {x | x + (2 : ℝ) • h ∈ Q}
    · have hm := add_mem_cube_fpu hx.1 hx.2
      have hm2 : x + h + h ∈ Q := by
        have h2 : x + (2 : ℝ) • h ∈ Q := hx.2; rwa [two_smul, ← add_assoc] at h2
      rw [indicator_of_mem hx, hg, indicator_of_mem (show x + h ∈ Q ∩ {x | x + h ∈ Q} from
        ⟨hm, hm2⟩), indicator_of_mem (show x ∈ Q ∩ {x | x + h ∈ Q} from ⟨hx.1, hm⟩)]
      calc ‖w (x + (2 : ℝ) • h) - w x‖ₑ ^ p
          ≤ (‖w (x + h + h) - w (x + h)‖ₑ + ‖w (x + h) - w x‖ₑ) ^ p := by
            refine ENNReal.rpow_le_rpow ?_ (by linarith)
            rw [show w (x + (2 : ℝ) • h) - w x = (w (x + h + h) - w (x + h)) + (w (x + h) - w x) by
              rw [two_smul, ← add_assoc]; ring]
            exact enorm_add_le _ _
        _ ≤ _ := ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp
    · rw [indicator_of_notMem hx]; exact zero_le
  calc incrementEnergyOn p Q w ((2 : ℝ) • h) ≤ ∫⁻ x, 2 ^ (p - 1) * (g (x + h) + g x) :=
        lintegral_mono hpt
    _ = 2 ^ (p - 1) * ((∫⁻ x, g (x + h)) + ∫⁻ x, g x) := by
        rw [lintegral_const_mul _ (show Measurable fun x => g (x + h) + g x from
          (hgm.comp (measurable_add_const h)).add hgm), lintegral_add_left
          (show Measurable fun x => g (x + h) from hgm.comp (measurable_add_const h))]
    _ = 2 ^ (p - 1) * (incrementEnergyOn p Q w h + incrementEnergyOn p Q w h) := by
        rw [lintegral_add_right_eq_self g h]; rfl
    _ = 2 ^ p * incrementEnergyOn p Q w h := by
        rw [← two_mul, ← mul_assoc]
        congr 1
        nth_rewrite 2 [← ENNReal.rpow_one 2]
        rw [← ENNReal.rpow_add _ _ two_ne_zero ENNReal.ofNat_ne_top, sub_add_cancel]

/-- Two points of `cube z s` are at Euclidean distance `< √d s`. -/
private theorem euclideanNorm_sub_lt_fpu (hd : 1 ≤ d) {z x y : Vec d} {s : ℝ} (hs : 0 < s)
    (hx : x ∈ cube z s) (hy : y ∈ cube z s) : euclideanNorm (y - x) < Real.sqrt d * s := by
  have h1 : ‖y - x‖ < s := (pi_norm_lt_iff hs).2 fun i => by
    rw [Pi.sub_apply, Real.norm_eq_abs]; exact abs_sub_lt_of_mem_cube hy hx i
  calc euclideanNorm (y - x) = PDE.vecEuclideanNorm (y - x) := rfl
    _ ≤ Real.sqrt d * ‖y - x‖ := PDE.vecEuclideanNorm_le_sqrt_natCast_mul_norm _
    _ < Real.sqrt d * s := mul_lt_mul_of_pos_left h1 (Real.sqrt_pos.2 (by exact_mod_cast hd))

/-- The constant of Lemma 7: `|Q|^{−1} 2 ln 2 (1 − α) p (√d s)^{d+αp} ≤ C_P s^{αp} (1 − α)`. -/
private theorem const_le_fpu (hd : 1 ≤ d) {α p : ℝ} (hα1 : α < 1) (hp : 1 ≤ p)
    (hαp : α * p ≤ d) {s : ℝ} (hs : 0 < s) :
    (s ^ d)⁻¹ * (nearIncrementConst p * (1 - α) * (Real.sqrt d * s) ^ ((d : ℝ) + α * p)) ≤
      poincareUniformConst d p * s ^ (α * p) * (1 - α) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hsq : Real.sqrt d ^ ((d : ℝ) + α * p) ≤ (d : ℝ) ^ d := by
    calc Real.sqrt d ^ ((d : ℝ) + α * p) ≤ Real.sqrt d ^ ((2 : ℝ) * d) :=
          Real.rpow_le_rpow_of_exponent_le (Real.one_le_sqrt.2 hd1) (by linarith)
      _ = (d : ℝ) ^ d := by
          rw [Real.rpow_mul (Real.sqrt_nonneg _), Real.rpow_two, Real.sq_sqrt (by linarith),
            Real.rpow_natCast]
  have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2)]
  have hA : 0 ≤ p * (1 - α) * s ^ (α * p) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
  have hX : Real.log 2 * Real.sqrt d ^ ((d : ℝ) + α * p) ≤ 1 * (d : ℝ) ^ d :=
    mul_le_mul hlog hsq (by positivity) zero_le_one
  rw [Real.mul_rpow (Real.sqrt_nonneg _) hs.le, Real.rpow_add hs, Real.rpow_natCast]
  calc (s ^ d)⁻¹ * (nearIncrementConst p * (1 - α) *
        (Real.sqrt d ^ ((d : ℝ) + α * p) * (s ^ d * s ^ (α * p))))
      = ((s ^ d)⁻¹ * s ^ d) * (2 * (Real.log 2 * Real.sqrt d ^ ((d : ℝ) + α * p)) *
          (p * (1 - α) * s ^ (α * p))) := by unfold nearIncrementConst; ring
    _ ≤ 1 * (2 * (1 * (d : ℝ) ^ d) * (p * (1 - α) * s ^ (α * p))) := by
        rw [inv_mul_cancel₀ (pow_pos hs d).ne']; gcongr
    _ = _ := by unfold poincareUniformConst; ring

/-- **Lemma 7 (uniform `L^p` Poincaré on a cube)**: for measurable `u ∈ L^p(Q)`, `Q = cube z s`,
`‖u − (u)_Q‖^p_{L^p(Q)} ≤ C_P s^{αp} (1 − α) J_Q(u)`, `C_P = 2 p d^d`. -/
theorem eLpNorm_sub_setAverage_cube_rpow_le_uniform (hd : 1 ≤ d) {α p : ℝ} (hα : 0 < α)
    (hα1 : α < 1) (hp : 1 ≤ p) (hαp : α * p ≤ d) (z : Vec d) {s : ℝ} (hs : 0 < s)
    {u : Vec d → ℝ} (hu : Measurable u)
    (hup : MemLp u (ENNReal.ofReal p) (volume.restrict (cube z s))) :
    eLpNorm (fun x => u x - ⨍ y in cube z s, u y) (ENNReal.ofReal p)
        (volume.restrict (cube z s)) ^ p ≤
      ENNReal.ofReal (poincareUniformConst d p * s ^ (α * p) * (1 - α)) *
        gagliardoIntegral α p (cube z s) u := by
  set Q := cube z s with hQdef
  set P := ENNReal.ofReal p with hP
  have hp0 : 0 < p := by linarith
  have hpr : P.toReal = p := ENNReal.toReal_ofReal hp0.le
  have hP0 : 0 < P.toReal := by rw [hpr]; exact hp0
  have hP1 : 1 ≤ P := by rw [hP, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  have hQ0 := volume_cube_ne_zero z hs
  have hQt := (volume_cube_lt_top z s).ne
  have hQm : MeasurableSet Q := measurableSet_cube_eq z s
  have := isFiniteMeasure_restrict_cube z s
  have hui : IntegrableOn u Q := hup.integrable hP1
  have hum : AEStronglyMeasurable u (volume.restrict Q) := hu.aestronglyMeasurable
  -- step 1: Jensen, as the step `hb` of `eLpNorm_sub_setAverage_cube_le_fractional_of_ne_top`
  have hb : eLpNorm (fun x => u x - ⨍ y in Q, u y) P (volume.restrict Q) ^ P.toReal ≤
      (volume Q)⁻¹ * ∫⁻ x in Q, ∫⁻ y in Q, ‖u x - u y‖ₑ ^ P.toReal := by
    have ha : ∀ x, ‖u x - ⨍ y in Q, u y‖ₑ ^ P.toReal ≤
        (volume Q)⁻¹ * ∫⁻ y in Q, ‖u x - u y‖ₑ ^ P.toReal := fun x => by
      have h2 := ENNReal.rpow_le_rpow (enorm_sub_setAverage_le hQ0 hQt hP1 hui (u x)) hP0.le
      rw [ENNReal.mul_rpow_of_nonneg _ _ hP0.le, ← ENNReal.rpow_mul, one_div,
        inv_mul_cancel₀ hP0.ne', ENNReal.rpow_one,
        eLpNorm_toReal_rpow_eq_lintegral (f := fun y => u x - u y) hP0
          (aestronglyMeasurable_const.sub hum)] at h2
      exact h2
    rw [eLpNorm_toReal_rpow_eq_lintegral (f := fun x => u x - ⨍ y in Q, u y) hP0
        (hum.sub aestronglyMeasurable_const),
      ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hQ0)]
    exact lintegral_mono ha
  rw [hpr] at hb
  -- step 2: `∫_Q ∫_Q |u(x) − u(y)|^p = ∫_{B_ρ} φ_Q`, `ρ = √d s`
  set ρ := Real.sqrt d * s with hρ
  have hρ0 : 0 < ρ := mul_pos (Real.sqrt_pos.2 (by exact_mod_cast hd)) hs
  have hA : ∫⁻ x in Q, ∫⁻ y in Q, ‖u x - u y‖ₑ ^ p =
      ∫⁻ h in ball (0 : Vec d) ρ, incrementEnergyOn p Q u h := by
    rw [show ∫⁻ x in Q, ∫⁻ y in Q, ‖u x - u y‖ₑ ^ p = ∫⁻ x in Q, ∫⁻ y in Q, ‖u y - u x‖ₑ ^ p from
      lintegral_congr fun x => lintegral_congr fun y => by rw [enorm_sub_rev],
      setLIntegral_setLIntegral_eq_lintegral_shift hQm (F := fun x y => ‖u y - u x‖ₑ ^ p)
        (((hu.comp measurable_snd).sub (hu.comp measurable_fst)).enorm.pow_const p)]
    refine (setLIntegral_eq_of_support_subset fun h hh => ?_).symm
    by_contra hnot
    refine (Function.mem_support.1 hh) ?_
    rw [show Q ∩ {x | x + h ∈ Q} = ∅ from eq_empty_of_forall_notMem fun x hx =>
      hnot (show euclideanNorm (h - 0) < ρ by
        simpa only [sub_zero, add_sub_cancel_left] using euclideanNorm_sub_lt_fpu hd hs hx.1 hx.2)]
    simp
  -- step 3: Lemma 1 with (1b); then `∫_{B_ρ} φ_Q k ≤ ∫ φ_Q k = J_Q(u)`
  have hC := lintegral_ball_le_of_doubling hd α p hα hα1 hp _
    (measurable_incrementEnergyOn p hQm hu) (incrementEnergyOn_two_smul_le hp z s hu) ρ hρ0
  have hD : ∫⁻ h in ball (0 : Vec d) ρ, incrementEnergyOn p Q u h * incrementKernel d (α * p) h
      ≤ gagliardoIntegral α p Q u := by
    rw [gagliardoIntegral_eq_lintegral_incrementEnergyOn α p hp0.le hQm hu]
    exact setLIntegral_le_lintegral _ _
  -- step 4: the constant
  have hconst : (volume Q)⁻¹ *
      ENNReal.ofReal (nearIncrementConst p * (1 - α) * ρ ^ ((d : ℝ) + α * p)) ≤
        ENNReal.ofReal (poincareUniformConst d p * s ^ (α * p) * (1 - α)) := by
    rw [hQdef, volume_cube_eq_ofReal_pow, ← ENNReal.ofReal_pow hs.le,
      ← ENNReal.ofReal_inv_of_pos (pow_pos hs d), ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (const_le_fpu hd hα1 hp hαp hs)
  calc eLpNorm (fun x => u x - ⨍ y in Q, u y) P (volume.restrict Q) ^ p
      ≤ (volume Q)⁻¹ * ∫⁻ h in ball (0 : Vec d) ρ, incrementEnergyOn p Q u h := by
        rw [← hA]; exact hb
    _ ≤ (volume Q)⁻¹ * (ENNReal.ofReal (nearIncrementConst p * (1 - α) * ρ ^ ((d : ℝ) + α * p)) *
          gagliardoIntegral α p Q u) := by gcongr; exact hC.trans (by gcongr)
    _ = (volume Q)⁻¹ * ENNReal.ofReal (nearIncrementConst p * (1 - α) * ρ ^ ((d : ℝ) + α * p)) *
          gagliardoIntegral α p Q u := (mul_assoc _ _ _).symm
    _ ≤ _ := by gcongr

end QSH
