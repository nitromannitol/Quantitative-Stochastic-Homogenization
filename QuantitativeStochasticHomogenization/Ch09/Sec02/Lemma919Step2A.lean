import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma919Step2Tools

/-!
# Lemma 9.19, Step 2: the first term `A` of the decomposition

Armstrong–Kuusi–Mourrat, proof of Lemma 9.19, Step 2, AKM.txt 24070-24078:

"It is straightforward to see by (9.90) that, for z ∈ ℝ^d and t′ ∈ (t + s − 2, t + s],
|Q(t′, z, y) − Q(t + s, x, y) − ∇ₓQ(t + s, x, y) · (z − x)| ⩽ C(1 + |x − z|²)(t + s)⁻¹Φ((t + s)/α, x − y)."

ROUTE DEVIATION (erratum L919-S2, approved by lc-coord2, 11 Dec 2026, `teams/C/errata/L919-S2.md`):
the display is false for `|z − x| ≫ √(t + s)` (at `z = y` the left side tends to `P̄(t′, 0) > 0` as
`|x − y| → ∞`, the right side to `0`). It holds on `|z − x| < √(t + s)` (`abs_A_le_near`: (9.90)
and (8.63)); on the rest the bound (9.70) (`abs_A_le_far`) and the Gaussian tail of the
Nash–Aronson bound of `P(t + s − t′, x, ·)` give `e^{−cT}` (`integral_A_le`). Written for one function
`Qf τ w = Q(τ, w, y)` with the bounds (9.70), (9.90) as hypotheses, and `T = t′ + r`, `0 < r ≤ 2`.

* N4 `abs_A_le_near` (R1): `|A(z)| ≤ C(1 + |z − x|²)T⁻¹Φ(T/α, x − y)` for `|z − x| < √T`.
* N5 `abs_A_le_far` (R2): `|A(z)| ≤ C[Φ(t′/β, z − y) + (1 + |z − x|)Φ(T/β, x − y)]` for every `z`.
* N7 `integral_A_le` (R3): `∫|A(z)||P(r, x, z)| dz ≤ C T^{−1/2}Φ(T/α, x − y)`.
* N7′ `integral_A_abs_le` (no split; for the `s < 2` branch of L919-tau, R4 as ruled):
  `∫|A(z)||P(r, x, z)| dz ≤ CΦ(T/α, x − y)`.
-/

open MeasureTheory Set Filter

noncomputable section

namespace QSH

namespace Lemma919

variable {d : ℕ}

/-- `Φ(T/β, w) ≤ Φ(T/α, w)` for `α ≤ β`. -/
theorem phiShort_anti {α β T : ℝ} (hαβ : α ≤ β) (hT : 0 < T) (w : Vec d) :
    phiShort β T w ≤ phiShort α T w := by
  unfold phiShort
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.rpow_nonneg hT.le _)
  have hq := euclideanSq_nonneg_s2 w
  rw [div_le_div_iff_of_pos_right (by positivity)]
  nlinarith

theorem euclideanSq_smul_s2 (θ : ℝ) (v : Vec d) : euclideanSq (θ • v) = θ ^ 2 * euclideanSq v := by
  unfold euclideanSq dot
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem euclideanNorm_smul_s2 {θ : ℝ} (hθ : 0 ≤ θ) (v : Vec d) :
    euclideanNorm (θ • v) = θ * euclideanNorm v := by
  unfold euclideanNorm
  rw [euclideanSq_smul_s2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hθ]

theorem continuous_dot_sub_s2 (v x : Vec d) : Continuous (fun z : Vec d => dot v (z - x)) := by
  unfold dot
  fun_prop

/-! ## N4: the near display -/

/-- **N4, the printed display restricted to `|z − x| < √T`** (AKM.txt 24070-24078; erratum
L919-S2, R1). By (9.90) (`h90`: `τ|∂ₜQ| + τ|∇²Q| ≤ C₀Φ(τ/β, · − y)`), the time increment
(`abs_time_sub_le`, on `[t′, T] ⊂ [T/3, T]`) and the space increment (Taylor, `abs_taylor_two_le`),
then (8.63) on `B_{√T}(x)` (`phiShort_le_of_mem_ball`):
`|Q(t′, z) − Q(T, x) − ∇ₓQ(T, x) · (z − x)| ≤ C(1 + |z − x|²)T⁻¹Φ(T/α, x − y)`. -/
theorem abs_A_le_near {Qf : ℝ → Vec d → ℝ} {α β C₀ t' T : ℝ} (hα : 0 < α) (hαβ : α < β)
    (hC₀ : 0 ≤ C₀) (ht' : 1 ≤ t') (htT : t' ≤ T) (hT2 : T ≤ t' + 2) (y : Vec d)
    (hdiff : ∀ τ ∈ Icc t' T, ∀ w, DifferentiableAt ℝ (fun τ' => Qf τ' w) τ)
    (hsmooth : ContDiff ℝ 2 (Qf T))
    (h90 : ∀ τ ∈ Icc t' T, ∀ w, τ * |deriv (fun τ' => Qf τ' w) τ| + τ * hessianNorm (Qf τ) w ≤
      C₀ * phiShort β τ (w - y))
    (x z : Vec d) (hz : euclideanNorm (z - x) < Real.sqrt T) :
    |Qf t' z - Qf T x - dot (gradient (Qf T) x) (z - x)| ≤
      (6 * 3 ^ ((d : ℝ) / 2) + 1) * nearConst d α β * C₀ * (1 + euclideanSq (z - x)) * T⁻¹ *
        phiShort α T (x - y) := by
  have hT : 0 < T := by linarith
  have hβ : 0 < β := hα.trans hαβ
  have hnc := (nearConst_pos (d := d) hα hαβ).le
  have hΦ := phiShort_nonneg α hT (x - y)
  have hq := euclideanSq_nonneg_s2 (z - x)
  have hH0 : ∀ τ w, 0 ≤ hessianNorm (Qf τ) w := fun τ w => Real.sqrt_nonneg _
  set X := nearConst d α β * C₀ * T⁻¹ * phiShort α T (x - y) with hX
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  -- the time increment
  have htime : |Qf t' z - Qf T z| ≤ 6 * 3 ^ ((d : ℝ) / 2) * X := by
    have h := abs_time_sub_le (g := fun τ => Qf τ z) (C := C₀) hβ.le ht' htT hT2 (z - y)
      (fun τ hτ => hdiff τ hτ z) (fun τ hτ => by
        have h1 := h90 τ hτ z
        have hτ0 : 0 ≤ τ := by linarith [hτ.1]
        have := mul_nonneg hτ0 (hH0 τ z)
        linarith)
    refine h.trans ?_
    have h2 := phiShort_le_of_mem_ball (d := d) hα hαβ hT x y z hz
    have hk : 0 ≤ 6 * 3 ^ ((d : ℝ) / 2) * C₀ * T⁻¹ := by positivity
    calc 6 * 3 ^ ((d : ℝ) / 2) * C₀ * T⁻¹ * phiShort β T (z - y)
        ≤ 6 * 3 ^ ((d : ℝ) / 2) * C₀ * T⁻¹ * (nearConst d α β * phiShort α T (x - y)) :=
          mul_le_mul_of_nonneg_left h2 hk
      _ = _ := by rw [hX]; ring
  -- the space increment
  have hspace : |Qf T z - Qf T x - dot (gradient (Qf T) x) (z - x)| ≤ euclideanSq (z - x) * X := by
    refine abs_taylor_two_le hsmooth x z fun θ hθ => ?_
    set w := x + θ • (z - x)
    have hw : euclideanNorm (w - x) < Real.sqrt T := by
      have e : w - x = θ • (z - x) := by simp [w]
      rw [e, euclideanNorm_smul_s2 hθ.1]
      rcases hθ.1.eq_or_lt with h0 | h0
      · rw [← h0, zero_mul]; exact Real.sqrt_pos.2 hT
      · calc θ * euclideanNorm (z - x) ≤ 1 * euclideanNorm (z - x) :=
              mul_le_mul_of_nonneg_right hθ.2 (Real.sqrt_nonneg _)
          _ < Real.sqrt T := by rw [one_mul]; exact hz
    have h1 := h90 T ⟨htT, le_rfl⟩ w
    have hd0 : 0 ≤ T * |deriv (fun τ' => Qf τ' w) T| := mul_nonneg hT.le (abs_nonneg _)
    have h2 : T * hessianNorm (Qf T) w ≤ C₀ * phiShort β T (w - y) := by linarith
    have h3 := phiShort_le_of_mem_ball (d := d) hα hαβ hT x y w hw
    have h4 : hessianNorm (Qf T) w ≤ T⁻¹ * (C₀ * phiShort β T (w - y)) := by
      rw [le_inv_mul_iff₀ hT]; exact h2
    refine h4.trans ?_
    calc T⁻¹ * (C₀ * phiShort β T (w - y))
        ≤ T⁻¹ * (C₀ * (nearConst d α β * phiShort α T (x - y))) := by
          gcongr
      _ = X := by rw [hX]; ring
  have e : Qf t' z - Qf T x - dot (gradient (Qf T) x) (z - x) =
      (Qf t' z - Qf T z) + (Qf T z - Qf T x - dot (gradient (Qf T) x) (z - x)) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have e2 : (6 * 3 ^ ((d : ℝ) / 2) + 1) * nearConst d α β * C₀ * (1 + euclideanSq (z - x)) * T⁻¹ *
      phiShort α T (x - y) = (6 * 3 ^ ((d : ℝ) / 2) + 1) * (1 + euclideanSq (z - x)) * X := by
    rw [hX]; ring
  rw [e2]
  have h3 : (0 : ℝ) ≤ 3 ^ ((d : ℝ) / 2) := by positivity
  nlinarith [mul_nonneg hq hX0, mul_nonneg (mul_nonneg h3 hq) hX0, mul_nonneg h3 hX0]

/-! ## N5: the far bound -/

/-- **N5, the bound (9.70) for `A` at every `z`** (erratum L919-S2, R2): with `|Q(τ, w)| ≤ C₀Φ(τ/β, w − y)`
and `√T|∇ₓQ(T, x)| ≤ C₀Φ(T/β, x − y)`, `T ≥ 1`,
`|A(z)| ≤ C₀Φ(t′/β, z − y) + C₀(1 + |z − x|)Φ(T/β, x − y)`. -/
theorem abs_A_le_far {Qf : ℝ → Vec d → ℝ} {β C₀ t' T : ℝ} (hT : 1 ≤ T) (x y z : Vec d)
    (hQ1 : |Qf t' z| ≤ C₀ * phiShort β t' (z - y))
    (hQ2 : |Qf T x| + Real.sqrt T * euclideanNorm (gradient (Qf T) x) ≤ C₀ * phiShort β T (x - y)) :
    |Qf t' z - Qf T x - dot (gradient (Qf T) x) (z - x)| ≤
      C₀ * phiShort β t' (z - y) + C₀ * (1 + euclideanNorm (z - x)) * phiShort β T (x - y) := by
  have hs : 1 ≤ Real.sqrt T := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hT
  have hg0 : 0 ≤ euclideanNorm (gradient (Qf T) x) := Real.sqrt_nonneg _
  have hn0 : 0 ≤ euclideanNorm (z - x) := Real.sqrt_nonneg _
  have hg : euclideanNorm (gradient (Qf T) x) ≤ C₀ * phiShort β T (x - y) - |Qf T x| := by
    nlinarith
  have hdot := abs_dot_le (gradient (Qf T) x) (z - x)
  have h1 : |Qf t' z - Qf T x - dot (gradient (Qf T) x) (z - x)| ≤
      |Qf t' z| + |Qf T x| + |dot (gradient (Qf T) x) (z - x)| := by
    have := abs_sub (Qf t' z - Qf T x) (dot (gradient (Qf T) x) (z - x))
    have := abs_sub (Qf t' z) (Qf T x)
    linarith
  have hQ0 := abs_nonneg (Qf T x)
  have h2 : euclideanNorm (gradient (Qf T) x) * euclideanNorm (z - x) ≤
      (C₀ * phiShort β T (x - y) - |Qf T x|) * euclideanNorm (z - x) :=
    mul_le_mul_of_nonneg_right hg hn0
  have h3 : |Qf T x| ≤ C₀ * phiShort β T (x - y) := by nlinarith
  nlinarith [mul_nonneg hQ0 hn0]

/-! ## N7: the integral of `A` against `P`, with the near/far split -/

/-- The constant of `integral_A_le`. -/
def constA (d : ℕ) (α β β' C₀ CN : ℝ) : ℝ :=
  (6 * 3 ^ ((d : ℝ) / 2) + 1) * nearConst d α β * C₀ * CN * (1 + 8 / (β' - β)) *
      (4 * Real.pi / β) ^ ((d : ℝ) / 2) +
    C₀ * CN * (Real.sqrt ((β' - β) / 8))⁻¹ * (4 * Real.pi / β) ^ ((d : ℝ) / 2) +
    C₀ * CN * (Real.sqrt ((β' - β) / 8))⁻¹ * (2 * (1 + 8 / (β - α))) *
      (4 * Real.pi / α) ^ ((d : ℝ) / 2)

/-- **N7, the `A`-part of Step 2 at one time** (erratum L919-S2, R1-R3).

ROUTE DEVIATION (erratum L919-S2): book location AKM.txt 24070-24078, the first pointwise display of
Step 2, "It is straightforward to see by (9.90) that, for z ∈ ℝ^d and t′ ∈ (t + s − 2, t + s],
|Q(t′, z, y) − Q(t + s, x, y) − ∇ₓQ(t + s, x, y) · (z − x)| ⩽ C(1 + |x − z|²)(t + s)⁻¹Φ((t + s)/α, x − y)".
What is wrong: the display fails for `|z − x| ≫ √(t + s)`: at `z = y` the left side tends to
`P̄(t′, 0) > 0` as `|x − y| → ∞` (by (9.70) `Q(T, x, y)` and `∇ₓQ(T, x, y) · (y − x)` tend to `0`),
while the right side tends to `0`; the step "by (9.90)" turns `Φ(T/β, w − y)`, `w ∈ [x, z]`, into
`Φ(T/α, x − y)`, which is (8.63) and needs `|w − x| ≤ √T`. Replacement (near/far split at
`|z − x| = √T`, `T = t′ + r`, `0 < r ≤ 2`): near, the display holds (`abs_A_le_near`, by (9.90) and
(8.63)); far, `|A(z)| ≤ C[Φ(t′/β, z − y) + (1 + |z − x|)Φ(T/β, x − y)]` by (9.70) (`abs_A_le_far`) and
the Nash–Aronson bound at `β′ ∈ (β, Λ⁻¹)` gives the tail `|P(r, x, z)| ≤ Ce^{−(β′−β)T/8}Γ(r/β)`
(`greenGauss_le_tail`); the semigroup property and `e^{−cT} ≤ CT^{−1/2}` close it. Approved by
lc-coord2, 11 Dec 2026 (`teams/C/errata/L919-S2.md`, on lc-chk2's `tasks/coord-check-L919-S2.md`).

Statement: for `1 ≤ t′`, `0 < r ≤ 2`, `T = t′ + r`, the bounds (9.90) (`h90`) and (9.70) (`h70`)
for `Qf τ w = Q(τ, w, y)` and `|P(z)| ≤ C_NA Γ(r/β′)(z)`:
`∫|A(z)||P(z)| dz ≤ C_A T^{−1/2}Φ(T/α, x − y)`, with `C_A = C(α, β, β′, d, C₀, C_NA)`. This is
deterministic (no random factor). -/
theorem integral_A_le {α β β' C₀ CN : ℝ} (hα : 0 < α) (hαβ : α < β) (hββ' : β < β')
    (hC₀ : 0 ≤ C₀) (hCN : 0 ≤ CN) (Qf : ℝ → Vec d → ℝ) (Pf : Vec d → ℝ) {t' r : ℝ} (x y : Vec d)
    (ht' : 1 ≤ t') (hr : 0 < r) (hr2 : r ≤ 2)
    (hdiff : ∀ τ ∈ Icc t' (t' + r), ∀ w, DifferentiableAt ℝ (fun τ' => Qf τ' w) τ)
    (hsmooth : ContDiff ℝ 2 (Qf (t' + r))) (hcont : Continuous (Qf t'))
    (h90 : ∀ τ ∈ Icc t' (t' + r), ∀ w, τ * |deriv (fun τ' => Qf τ' w) τ| +
      τ * hessianNorm (Qf τ) w ≤ C₀ * phiShort β τ (w - y))
    (h70 : ∀ τ ∈ Icc t' (t' + r), ∀ w, |Qf τ w| + Real.sqrt τ * euclideanNorm (gradient (Qf τ) w) ≤
      C₀ * phiShort β τ (w - y))
    (hPm : AEStronglyMeasurable Pf) (hP : ∀ z, |Pf z| ≤ CN * greenGauss β' r x z) :
    Integrable (fun z => |Qf t' z - Qf (t' + r) x - dot (gradient (Qf (t' + r)) x) (z - x)| *
        |Pf z|) ∧
      ∫ z, |Qf t' z - Qf (t' + r) x - dot (gradient (Qf (t' + r)) x) (z - x)| * |Pf z| ≤
        constA d α β β' C₀ CN * ((Real.sqrt (t' + r))⁻¹ * phiShort α (t' + r) (x - y)) := by
  set T := t' + r with hTdef
  have hT1 : 1 ≤ T := by linarith
  have hT : 0 < T := by linarith
  have hβ : 0 < β := hα.trans hαβ
  have htT : t' ≤ T := by linarith
  have hT2 : T ≤ t' + 2 := by linarith
  set Afun : Vec d → ℝ := fun z => Qf t' z - Qf T x - dot (gradient (Qf T) x) (z - x) with hAfun
  set Φα := phiShort α T (x - y) with hΦα
  set Φβ := phiShort β T (x - y) with hΦβ
  have hΦα0 : 0 ≤ Φα := phiShort_nonneg α hT _
  have hΦβ0 : 0 ≤ Φβ := phiShort_nonneg β hT _
  have hΦβα : Φβ ≤ Φα := phiShort_anti hαβ.le hT _
  set E := Real.exp (-((β' - β) / 8 * T)) with hE
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hc8 : 0 < (β' - β) / 8 := by linarith
  have hEle : E ≤ (Real.sqrt ((β' - β) / 8))⁻¹ * (Real.sqrt T)⁻¹ := exp_neg_mul_le_inv_sqrt hc8 hT
  set C1 := (6 * 3 ^ ((d : ℝ) / 2) + 1) * nearConst d α β * C₀ with hC1
  have hnc := (nearConst_pos (d := d) hα hαβ).le
  have hC10 : 0 ≤ C1 := by rw [hC1]; positivity
  set Kn := C1 * CN * (1 + 8 / (β' - β)) * (T⁻¹ * Φα) with hKn
  set Kf1 := C₀ * CN * E with hKf1
  set Kf2 := C₀ * CN * E * Φβ * (2 * (1 + 8 / (β - α))) with hKf2
  have hβ'β : 0 < β' - β := by linarith
  have hβα : 0 < β - α := by linarith
  have hKn0 : 0 ≤ Kn := by rw [hKn]; positivity
  have hKf10 : 0 ≤ Kf1 := by rw [hKf1]; positivity
  have hKf20 : 0 ≤ Kf2 := by rw [hKf2]; positivity
  set D : Vec d → ℝ := fun z => Kn * greenGauss β r x z +
    Kf1 * (phiShort β t' (z - y) * greenGauss β r x z) + Kf2 * greenGauss α r x z with hD
  obtain ⟨hgβ, hgβI⟩ := integral_greenGauss (d := d) hβ hr x
  obtain ⟨hgα, hgαI⟩ := integral_greenGauss (d := d) hα hr x
  obtain ⟨hsg, hsgI⟩ := integral_phiShort_mul_gauss_le (d := d) hβ hr (by linarith : 0 < t') x y
  have hDi : Integrable D := ((hgβ.const_mul Kn).add (hsg.const_mul Kf1)).add (hgα.const_mul Kf2)
  -- the pointwise bound: near and far
  have hpt : ∀ z, |Afun z| * |Pf z| ≤ D z := by
    intro z
    have hg' := greenGauss_pos β' hr x z
    have hgb := greenGauss_pos β hr x z
    have hga := greenGauss_pos α hr x z
    have hsp := phiShort_nonneg β (by linarith : (0 : ℝ) < t') (z - y)
    have hA0 := abs_nonneg (Afun z)
    have hq := euclideanSq_nonneg_s2 (z - x)
    by_cases hz : euclideanNorm (z - x) < Real.sqrt T
    · -- near
      have h1 := abs_A_le_near hα hαβ hC₀ ht' htT hT2 y (fun τ hτ w => hdiff τ hτ w) hsmooth
        (fun τ hτ w => h90 τ hτ w) x z hz
      have h2 := one_add_sq_mul_greenGauss_le hββ' hr hr2 x z
      have hP' := hP z
      calc |Afun z| * |Pf z|
          ≤ (C1 * (1 + euclideanSq (z - x)) * T⁻¹ * Φα) * (CN * greenGauss β' r x z) := by
            refine mul_le_mul ?_ hP' (abs_nonneg _) (by positivity)
            simpa [hC1, hAfun, mul_assoc] using h1
        _ = C1 * CN * T⁻¹ * Φα * ((1 + euclideanSq (z - x)) * greenGauss β' r x z) := by ring
        _ ≤ C1 * CN * T⁻¹ * Φα * ((1 + 8 / (β' - β)) * greenGauss β r x z) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = Kn * greenGauss β r x z := by rw [hKn]; ring
        _ ≤ D z := by
            simp only [hD]
            have := mul_nonneg hKf10 (mul_nonneg hsp hgb.le)
            have := mul_nonneg hKf20 hga.le
            linarith
    · -- far
      have hzx : T ≤ euclideanSq (z - x) := by
        have h := not_lt.1 hz
        have := pow_le_pow_left₀ (Real.sqrt_nonneg T) h 2
        rwa [Real.sq_sqrt hT.le, euclideanNorm_sq_s2] at this
      have h1 := abs_A_le_far (Qf := Qf) (β := β) (C₀ := C₀) (t' := t') hT1 x y z
        (by have := h70 t' ⟨le_rfl, htT⟩ z
            have := mul_nonneg (Real.sqrt_nonneg t') (Real.sqrt_nonneg
              (euclideanSq (gradient (Qf t') z)))
            unfold euclideanNorm at *
            linarith)
        (h70 T ⟨htT, le_rfl⟩ x)
      have htail := greenGauss_le_tail hββ'.le hr hr2 x z hzx
      have hP' : |Pf z| ≤ CN * (E * greenGauss β r x z) := by
        refine (hP z).trans (mul_le_mul_of_nonneg_left ?_ hCN)
        rw [hE, show (β' - β) / 8 * T = (β' - β) * T / 8 by ring]
        exact htail
      have h2 := one_add_sq_mul_greenGauss_le hαβ hr hr2 x z
      have h3 := one_add_norm_le_two_mul (z - x)
      have hn0 : 0 ≤ euclideanNorm (z - x) := Real.sqrt_nonneg _
      have h4 : (1 + euclideanNorm (z - x)) * greenGauss β r x z ≤
          2 * (1 + 8 / (β - α)) * greenGauss α r x z := by
        calc (1 + euclideanNorm (z - x)) * greenGauss β r x z
            ≤ 2 * (1 + euclideanSq (z - x)) * greenGauss β r x z :=
              mul_le_mul_of_nonneg_right h3 hgb.le
          _ = 2 * ((1 + euclideanSq (z - x)) * greenGauss β r x z) := by ring
          _ ≤ 2 * ((1 + 8 / (β - α)) * greenGauss α r x z) := by linarith
          _ = _ := by ring
      calc |Afun z| * |Pf z|
          ≤ (C₀ * phiShort β t' (z - y) + C₀ * (1 + euclideanNorm (z - x)) * Φβ) *
              (CN * (E * greenGauss β r x z)) :=
            mul_le_mul h1 hP' (abs_nonneg _) (by positivity)
        _ = Kf1 * (phiShort β t' (z - y) * greenGauss β r x z) +
              C₀ * CN * E * Φβ * ((1 + euclideanNorm (z - x)) * greenGauss β r x z) := by
            rw [hKf1]; ring
        _ ≤ Kf1 * (phiShort β t' (z - y) * greenGauss β r x z) +
              C₀ * CN * E * Φβ * (2 * (1 + 8 / (β - α)) * greenGauss α r x z) := by
            gcongr
        _ = Kf1 * (phiShort β t' (z - y) * greenGauss β r x z) + Kf2 * greenGauss α r x z := by
            rw [hKf2]; ring
        _ ≤ D z := by
            simp only [hD]
            have := mul_nonneg hKn0 hgb.le
            linarith
  have hAc : Continuous Afun := (hcont.sub continuous_const).sub (continuous_dot_sub_s2 _ x)
  have hmeas : AEStronglyMeasurable (fun z => |Afun z| * |Pf z|) :=
    hAc.abs.aestronglyMeasurable.mul hPm.norm
  have hint : Integrable (fun z => |Afun z| * |Pf z|) :=
    hDi.mono' hmeas (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
      exact hpt z)
  refine ⟨hint, ?_⟩
  have hle : ∫ z, |Afun z| * |Pf z| ≤ ∫ z, D z :=
    integral_mono hint hDi hpt
  have hDint : ∫ z, D z = Kn * (4 * Real.pi / β) ^ ((d : ℝ) / 2) +
      Kf1 * (∫ z, phiShort β t' (z - y) * greenGauss β r x z) +
      Kf2 * (4 * Real.pi / α) ^ ((d : ℝ) / 2) := by
    have i1 : Integrable (fun z => Kn * greenGauss β r x z) := hgβ.const_mul Kn
    have i2 : Integrable (fun z => Kf1 * (phiShort β t' (z - y) * greenGauss β r x z)) :=
      hsg.const_mul Kf1
    have i3 : Integrable (fun z => Kf2 * greenGauss α r x z) := hgα.const_mul Kf2
    have i12 : Integrable (fun z => Kn * greenGauss β r x z +
        Kf1 * (phiShort β t' (z - y) * greenGauss β r x z)) := i1.add i2
    show ∫ z, (Kn * greenGauss β r x z + Kf1 * (phiShort β t' (z - y) * greenGauss β r x z) +
      Kf2 * greenGauss α r x z) = _
    rw [integral_add i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul,
      integral_const_mul, hgβI, hgαI]
  have hsgI' : ∫ z, phiShort β t' (z - y) * greenGauss β r x z ≤
      (4 * Real.pi / β) ^ ((d : ℝ) / 2) * Φβ := by
    refine hsgI.trans (le_of_eq ?_)
    rw [hΦβ, phiShort, show r + t' = T by rw [hTdef]; ring]
    have e : euclideanSq (y - x) = euclideanSq (x - y) := by
      unfold euclideanSq dot
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring
    rw [e]
    ring_nf
  rw [hDint] at hle
  refine hle.trans ?_
  have hsT : 0 < Real.sqrt T := Real.sqrt_pos.2 hT
  have hTinv : T⁻¹ ≤ (Real.sqrt T)⁻¹ := by
    have h1 : Real.sqrt T ≤ T := by
      rw [Real.sqrt_le_left hT.le]
      nlinarith
    exact inv_anti₀ hsT h1
  set cE := (Real.sqrt ((β' - β) / 8))⁻¹ with hcE
  have hcE0 : 0 ≤ cE := by rw [hcE]; positivity
  have hKβ : 0 ≤ (4 * Real.pi / β) ^ ((d : ℝ) / 2) := by positivity
  have hKα : 0 ≤ (4 * Real.pi / α) ^ ((d : ℝ) / 2) := by positivity
  have hsI := mul_le_mul_of_nonneg_left hsgI' hKf10
  have hb1 : Kn * (4 * Real.pi / β) ^ ((d : ℝ) / 2) ≤
      C1 * CN * (1 + 8 / (β' - β)) * (4 * Real.pi / β) ^ ((d : ℝ) / 2) *
        ((Real.sqrt T)⁻¹ * Φα) := by
    rw [hKn]
    have : T⁻¹ * Φα ≤ (Real.sqrt T)⁻¹ * Φα := mul_le_mul_of_nonneg_right hTinv hΦα0
    have h0 : 0 ≤ C1 * CN * (1 + 8 / (β' - β)) := by positivity
    calc C1 * CN * (1 + 8 / (β' - β)) * (T⁻¹ * Φα) * (4 * Real.pi / β) ^ ((d : ℝ) / 2)
        = C1 * CN * (1 + 8 / (β' - β)) * (4 * Real.pi / β) ^ ((d : ℝ) / 2) * (T⁻¹ * Φα) := by
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
  have hEΦ : E * Φβ ≤ cE * ((Real.sqrt T)⁻¹ * Φα) := by
    calc E * Φβ ≤ (cE * (Real.sqrt T)⁻¹) * Φα := mul_le_mul hEle hΦβα hΦβ0 (by positivity)
      _ = _ := by ring
  have hb2 : Kf1 * ((4 * Real.pi / β) ^ ((d : ℝ) / 2) * Φβ) ≤
      C₀ * CN * cE * (4 * Real.pi / β) ^ ((d : ℝ) / 2) * ((Real.sqrt T)⁻¹ * Φα) := by
    rw [hKf1]
    calc C₀ * CN * E * ((4 * Real.pi / β) ^ ((d : ℝ) / 2) * Φβ)
        = C₀ * CN * (4 * Real.pi / β) ^ ((d : ℝ) / 2) * (E * Φβ) := by ring
      _ ≤ C₀ * CN * (4 * Real.pi / β) ^ ((d : ℝ) / 2) * (cE * ((Real.sqrt T)⁻¹ * Φα)) :=
          mul_le_mul_of_nonneg_left hEΦ (by positivity)
      _ = _ := by ring
  have hb3 : Kf2 * (4 * Real.pi / α) ^ ((d : ℝ) / 2) ≤
      C₀ * CN * cE * (2 * (1 + 8 / (β - α))) * (4 * Real.pi / α) ^ ((d : ℝ) / 2) *
        ((Real.sqrt T)⁻¹ * Φα) := by
    rw [hKf2]
    calc C₀ * CN * E * Φβ * (2 * (1 + 8 / (β - α))) * (4 * Real.pi / α) ^ ((d : ℝ) / 2)
        = C₀ * CN * (2 * (1 + 8 / (β - α))) * (4 * Real.pi / α) ^ ((d : ℝ) / 2) * (E * Φβ) := by
          ring
      _ ≤ C₀ * CN * (2 * (1 + 8 / (β - α))) * (4 * Real.pi / α) ^ ((d : ℝ) / 2) *
            (cE * ((Real.sqrt T)⁻¹ * Φα)) :=
          mul_le_mul_of_nonneg_left hEΦ (by positivity)
      _ = _ := by ring
  have e : constA d α β β' C₀ CN * ((Real.sqrt T)⁻¹ * Φα) =
      C1 * CN * (1 + 8 / (β' - β)) * (4 * Real.pi / β) ^ ((d : ℝ) / 2) *
          ((Real.sqrt T)⁻¹ * Φα) +
        C₀ * CN * cE * (4 * Real.pi / β) ^ ((d : ℝ) / 2) * ((Real.sqrt T)⁻¹ * Φα) +
        C₀ * CN * cE * (2 * (1 + 8 / (β - α))) * (4 * Real.pi / α) ^ ((d : ℝ) / 2) *
          ((Real.sqrt T)⁻¹ * Φα) := by
    rw [constA, hC1, hcE]; ring
  rw [e]
  exact add_le_add (add_le_add hb1 (hsI.trans hb2)) hb3

/-! ## N7′: without the split -/

/-- The constant of `integral_A_abs_le`. -/
def constA' (d : ℕ) (α β C₀ CN : ℝ) : ℝ :=
  C₀ * CN * (4 * Real.pi / β) ^ ((d : ℝ) / 2) +
    C₀ * CN * (2 * (1 + 8 / (β - α))) * (4 * Real.pi / α) ^ ((d : ℝ) / 2)

/-- **N7′, the `A`-part without the split** (the `s < 2` branch of L919-tau, R4 as ruled: "`|Q| ⩽
CΦ` by (9.70), then Nash–Aronson and the semigroup property"): with (9.70) for `Qf` and
`|P(z)| ≤ C_NA Γ(r/β)(z)`, `T = t′ + r ≥ 1`,
`∫|A(z)||P(z)| dz ≤ C Φ(T/α, x − y)`. -/
theorem integral_A_abs_le {α β C₀ CN : ℝ} (hα : 0 < α) (hαβ : α < β)
    (hC₀ : 0 ≤ C₀) (hCN : 0 ≤ CN) (Qf : ℝ → Vec d → ℝ) (Pf : Vec d → ℝ) {t' r : ℝ} (x y : Vec d)
    (ht' : 0 < t') (hr : 0 < r) (hr2 : r ≤ 2) (hT1 : 1 ≤ t' + r) (hcont : Continuous (Qf t'))
    (h70 : ∀ τ ∈ Icc t' (t' + r), ∀ w, |Qf τ w| + Real.sqrt τ * euclideanNorm (gradient (Qf τ) w) ≤
      C₀ * phiShort β τ (w - y))
    (hPm : AEStronglyMeasurable Pf) (hP : ∀ z, |Pf z| ≤ CN * greenGauss β r x z) :
    Integrable (fun z => |Qf t' z - Qf (t' + r) x - dot (gradient (Qf (t' + r)) x) (z - x)| *
        |Pf z|) ∧
      ∫ z, |Qf t' z - Qf (t' + r) x - dot (gradient (Qf (t' + r)) x) (z - x)| * |Pf z| ≤
        constA' d α β C₀ CN * phiShort α (t' + r) (x - y) := by
  set T := t' + r with hTdef
  have hT : 0 < T := by linarith
  have hβ : 0 < β := hα.trans hαβ
  have htT : t' ≤ T := by linarith
  set Afun : Vec d → ℝ := fun z => Qf t' z - Qf T x - dot (gradient (Qf T) x) (z - x) with hAfun
  set Φα := phiShort α T (x - y) with hΦα
  set Φβ := phiShort β T (x - y) with hΦβ
  have hΦα0 : 0 ≤ Φα := phiShort_nonneg α hT _
  have hΦβ0 : 0 ≤ Φβ := phiShort_nonneg β hT _
  have hΦβα : Φβ ≤ Φα := phiShort_anti hαβ.le hT _
  have hβα : 0 < β - α := by linarith
  set Kf1 := C₀ * CN with hKf1
  set Kf2 := C₀ * CN * Φβ * (2 * (1 + 8 / (β - α))) with hKf2
  have hKf10 : 0 ≤ Kf1 := by rw [hKf1]; positivity
  have hKf20 : 0 ≤ Kf2 := by rw [hKf2]; positivity
  set D : Vec d → ℝ := fun z => Kf1 * (phiShort β t' (z - y) * greenGauss β r x z) +
    Kf2 * greenGauss α r x z with hD
  obtain ⟨hgα, hgαI⟩ := integral_greenGauss (d := d) hα hr x
  obtain ⟨hsg, hsgI⟩ := integral_phiShort_mul_gauss_le (d := d) hβ hr ht' x y
  have hDi : Integrable D := (hsg.const_mul Kf1).add (hgα.const_mul Kf2)
  have hpt : ∀ z, |Afun z| * |Pf z| ≤ D z := by
    intro z
    have hgb := greenGauss_pos β hr x z
    have hga := greenGauss_pos α hr x z
    have h1 := abs_A_le_far (Qf := Qf) (β := β) (C₀ := C₀) (t' := t') hT1 x y z
      (by have := h70 t' ⟨le_rfl, htT⟩ z
          have := mul_nonneg (Real.sqrt_nonneg t') (Real.sqrt_nonneg
            (euclideanSq (gradient (Qf t') z)))
          unfold euclideanNorm at *
          linarith)
      (h70 T ⟨htT, le_rfl⟩ x)
    have h2 := one_add_sq_mul_greenGauss_le hαβ hr hr2 x z
    have h3 := one_add_norm_le_two_mul (z - x)
    have h4 : (1 + euclideanNorm (z - x)) * greenGauss β r x z ≤
        2 * (1 + 8 / (β - α)) * greenGauss α r x z := by
      calc (1 + euclideanNorm (z - x)) * greenGauss β r x z
          ≤ 2 * (1 + euclideanSq (z - x)) * greenGauss β r x z :=
            mul_le_mul_of_nonneg_right h3 hgb.le
        _ = 2 * ((1 + euclideanSq (z - x)) * greenGauss β r x z) := by ring
        _ ≤ 2 * ((1 + 8 / (β - α)) * greenGauss α r x z) := by linarith
        _ = _ := by ring
    have hn0 : 0 ≤ euclideanNorm (z - x) := Real.sqrt_nonneg _
    calc |Afun z| * |Pf z|
        ≤ (C₀ * phiShort β t' (z - y) + C₀ * (1 + euclideanNorm (z - x)) * Φβ) *
            (CN * greenGauss β r x z) :=
          mul_le_mul h1 (hP z) (abs_nonneg _)
            (by have := phiShort_nonneg β ht' (z - y); positivity)
      _ = Kf1 * (phiShort β t' (z - y) * greenGauss β r x z) +
            C₀ * CN * Φβ * ((1 + euclideanNorm (z - x)) * greenGauss β r x z) := by
          rw [hKf1]; ring
      _ ≤ Kf1 * (phiShort β t' (z - y) * greenGauss β r x z) +
            C₀ * CN * Φβ * (2 * (1 + 8 / (β - α)) * greenGauss α r x z) := by
          gcongr
      _ = D z := by simp only [hD, hKf2]; ring
  have hAc : Continuous Afun := (hcont.sub continuous_const).sub (continuous_dot_sub_s2 _ x)
  have hmeas : AEStronglyMeasurable (fun z => |Afun z| * |Pf z|) :=
    hAc.abs.aestronglyMeasurable.mul hPm.norm
  have hint : Integrable (fun z => |Afun z| * |Pf z|) :=
    hDi.mono' hmeas (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
      exact hpt z)
  refine ⟨hint, ?_⟩
  have hle : ∫ z, |Afun z| * |Pf z| ≤ ∫ z, D z := integral_mono hint hDi hpt
  have hDint : ∫ z, D z = Kf1 * (∫ z, phiShort β t' (z - y) * greenGauss β r x z) +
      Kf2 * (4 * Real.pi / α) ^ ((d : ℝ) / 2) := by
    have i2 : Integrable (fun z => Kf1 * (phiShort β t' (z - y) * greenGauss β r x z)) :=
      hsg.const_mul Kf1
    have i3 : Integrable (fun z => Kf2 * greenGauss α r x z) := hgα.const_mul Kf2
    show ∫ z, (Kf1 * (phiShort β t' (z - y) * greenGauss β r x z) + Kf2 * greenGauss α r x z) = _
    rw [integral_add i2 i3, integral_const_mul, integral_const_mul, hgαI]
  have hsgI' : ∫ z, phiShort β t' (z - y) * greenGauss β r x z ≤
      (4 * Real.pi / β) ^ ((d : ℝ) / 2) * Φβ := by
    refine hsgI.trans (le_of_eq ?_)
    rw [hΦβ, phiShort, show r + t' = T by rw [hTdef]; ring]
    have e : euclideanSq (y - x) = euclideanSq (x - y) := by
      unfold euclideanSq dot
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring
    rw [e]
    ring_nf
  rw [hDint] at hle
  refine hle.trans ?_
  have hKβ : 0 ≤ (4 * Real.pi / β) ^ ((d : ℝ) / 2) := by positivity
  have hKα : 0 ≤ (4 * Real.pi / α) ^ ((d : ℝ) / 2) := by positivity
  have hsI := mul_le_mul_of_nonneg_left hsgI' hKf10
  have hb2 : Kf1 * ((4 * Real.pi / β) ^ ((d : ℝ) / 2) * Φβ) ≤
      C₀ * CN * (4 * Real.pi / β) ^ ((d : ℝ) / 2) * Φα := by
    rw [hKf1]
    calc C₀ * CN * ((4 * Real.pi / β) ^ ((d : ℝ) / 2) * Φβ)
        = C₀ * CN * (4 * Real.pi / β) ^ ((d : ℝ) / 2) * Φβ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hΦβα (by positivity)
  have hb3 : Kf2 * (4 * Real.pi / α) ^ ((d : ℝ) / 2) ≤
      C₀ * CN * (2 * (1 + 8 / (β - α))) * (4 * Real.pi / α) ^ ((d : ℝ) / 2) * Φα := by
    rw [hKf2]
    calc C₀ * CN * Φβ * (2 * (1 + 8 / (β - α))) * (4 * Real.pi / α) ^ ((d : ℝ) / 2)
        = C₀ * CN * (2 * (1 + 8 / (β - α))) * (4 * Real.pi / α) ^ ((d : ℝ) / 2) * Φβ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hΦβα (by positivity)
  have e : constA' d α β C₀ CN * Φα =
      C₀ * CN * (4 * Real.pi / β) ^ ((d : ℝ) / 2) * Φα +
        C₀ * CN * (2 * (1 + 8 / (β - α))) * (4 * Real.pi / α) ^ ((d : ℝ) / 2) * Φα := by
    rw [constA']; ring
  rw [e]
  exact add_le_add (hsI.trans hb2) hb3

end Lemma919

end QSH
