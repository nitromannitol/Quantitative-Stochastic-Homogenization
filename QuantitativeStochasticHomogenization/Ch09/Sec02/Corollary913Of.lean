import QuantitativeStochasticHomogenization.Ch09.HomogenizedKernel
import QuantitativeStochasticHomogenization.Ch04.Sec06.NegativeSobolevSquareFunction
import QuantitativeStochasticHomogenization.AppA.AlmostSureOsBound
import QuantitativeStochasticHomogenization.AppE.GreenUniqueness

/-!
# Corollary 9.13 from Theorem 9.12, the case `d > 2`, and lemmas shared with `d = 2`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Corollary 9.13, AKM.txt 22937–22948. The book prints no proof; its only words are (22937–22938):

"In view of (8.49) and (8.50), Theorem 9.12 implies the following quantitative homogenization
result for the elliptic Green function G."

For `d > 2`, (8.49) is `G(x, y) = ∫_0^∞ P(t, x, y) dt` (`ellipticGreenOf`). Write `r = |x − y| ≥ 1`
and fix `α = 1/(2Λ) ∈ (0, Λ⁻¹)`. Library FILL of the implication:
* the Gaussian bound (E.7) of Proposition E.1 for `P` (through the uniqueness of the Green function)
  and the Gaussian bound of `P̄` (uniform in `ā`, from `1 ≤ ā ≤ Λ`) make both time integrals
  finite, so `G(x, y) − Ḡ(x − y) = ∫_0^∞ (P − P̄)(t, x, y) dt`;
* small times `t ∈ (0, 1]`: `|P − P̄| ≤ C t^{-1/2-d/2} exp(−α r²/(4t))`, deterministic, with
  `∫_0^∞ t^{-1/2-d/2} exp(−α r²/(4t)) dt ≤ C r^{1−d}` (`gaussTime_integral`, split at `t = r²`);
* large times `t > 1`: Theorem 9.12 gives `|P − P̄|(t) ≤ O_σ(C t^{-1/2-d/2} exp(−α r²/(4t)))`, and
  then Lemma A.4 on `(1, ∞)` with a time weight (`osBound_setIntegral_Ioi_one`) integrates it;
* the two pieces are added with `osBound_add_quasi`.

Shared with `d = 2` (`Corollary913Two.lean`): `green_sub_homogenized_bounds` (the small-time bound)
and `osBound_setIntegral_Ioi_one` (Lemma A.4 on `(1, ∞)` with a time weight).

`corollary_9_13_three_le_statement` is the `d > 2` branch of `corollary_9_13_statement`, stated for
`3 ≤ d`; the `d = 2` branch is `corollary_9_13_two_of_unique` (`Corollary913Two.lean`), and
`corollary_9_13_of` there gives `corollary_9_13_statement` by the case split `2 < d` / `d = 2` of
its `if`.
-/

open MeasureTheory Set Filter

noncomputable section

namespace QSH

/-- **The `d > 2` branch of Corollary 9.13** (9.52), AKM.txt 22939–22948, stated for `3 ≤ d`
(the branch `if 2 < d` of `corollary_9_13_statement`). -/
def corollary_9_13_three_le_statement : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ Λ : ℝ, 1 ≤ Λ → ∀ σ ∈ Ioo (0 : ℝ) 2, ∃ C : ℝ,
    ∀ (P : Measure (CoefficientField d Λ)) (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
      (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d),
      IsGreenFunctionData P G DxG DyG →
      ∀ t : ℝ, 1 ≤ t → ∀ x y : Vec d, 1 ≤ euclideanNorm (x - y) →
        AEOsBound P (fun a => |ellipticGreenOf (G a) x y -
            ellipticGreenOf (fun s x' y' => homogenizedHeatKernel (homogenizedMatrix P) s (x' - y'))
              x y|) σ
          (C * euclideanNorm (x - y) ^ (1 - (d : ℝ)))

namespace Corollary913

variable {d : ℕ} {Λ : ℝ}

/-! ## The bounds `1 ≤ ā ≤ Λ` and a bound on `P̄` uniform in `ā` -/

/-- `|ξ|² ≤ ξ·āξ ≤ Λ|ξ|²` for `ā = homogenizedMatrix P` (Definition 1.2, from
`½|ξ|² ≤ μ(□ₙ, ξ) ≤ ½Λ|ξ|²`). -/
theorem homogenizedMatrixBounds_of_law {P : Measure (CoefficientField d Λ)}
    (hP : LawHypotheses P) (hΛ : 0 ≤ Λ) : HomogenizedMatrixBounds (homogenizedMatrix P) Λ := by
  have := hP.1
  intro ξ
  have hμ := limitDirichletEnergy_eq_homogenizedMatrix hP hΛ ξ
  have hlow : (1 / 2 : ℝ) * euclideanSq ξ ≤ limitDirichletEnergy P ξ := by
    unfold limitDirichletEnergy
    refine le_ciInf fun n => ?_
    have h := integral_mono (integrable_const ((1 / 2 : ℝ) * euclideanSq ξ))
      (integrable_dirichletEnergy_triadicCube (P := P) hΛ n ξ)
      fun a => le_dirichletEnergy a (volume_triadicCube_ne_zero d n)
        (volume_triadicCube_ne_top d n) ξ
    simpa [expectedDirichletEnergy] using h
  have hup := limitDirichletEnergy_le hP hΛ ξ
  constructor <;> linarith

/-- **`0 ≤ P̄(t, x) ≤ (4π)^{-d/2} t^{-d/2} exp(−α|x|²/(4t))`** for a symmetric `A` with
`1 ≤ A ≤ Λ` and `α ≤ Λ⁻¹`; the constant does not depend on `A`. -/
theorem homogenizedHeatKernel_bound {A : Mat d} (hsymm : A.transpose = A)
    (hA : HomogenizedMatrixBounds A Λ) {α : ℝ} (hαΛ : α ≤ Λ⁻¹) {t : ℝ} (ht : 0 < t)
    (x : Vec d) :
    |homogenizedHeatKernel A t x| ≤ (4 * Real.pi) ^ (-(d : ℝ) / 2) * t ^ (-(d : ℝ) / 2) *
      Real.exp (-α * euclideanSq x / (4 * t)) := by
  obtain ⟨Q, lam, hQ, hlam, hdet, hinv⟩ := exists_inverse_eigenframe hsymm hA
  have hdet1 := one_le_det_of_frame hlam hdet
  rw [abs_of_nonneg (homogenizedHeatKernel_nonneg (by linarith) ht x)]
  have hq := (homogenizedKernel_frame_bounds hQ hlam hinv x).1
  have hS := euclideanSq_nonneg x
  have hαS : α * euclideanSq x ≤ dot x (A⁻¹.mulVec x) :=
    calc α * euclideanSq x ≤ Λ⁻¹ * euclideanSq x := mul_le_mul_of_nonneg_right hαΛ hS
      _ = euclideanSq x / Λ := by rw [inv_mul_eq_div]
      _ ≤ _ := hq
  have hd1 : A.det ^ (-(1 / 2 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hdet1 (by norm_num)
  have h4t : (0 : ℝ) < 4 * t := by linarith
  have he : Real.exp (-dot x (A⁻¹.mulVec x) / (4 * t)) ≤
      Real.exp (-α * euclideanSq x / (4 * t)) := by
    refine Real.exp_le_exp.mpr ((div_le_div_iff_of_pos_right h4t).mpr ?_)
    linarith [show -α * euclideanSq x = -(α * euclideanSq x) by ring]
  have hc : 0 ≤ (4 * Real.pi) ^ (-(d : ℝ) / 2) * t ^ (-(d : ℝ) / 2) :=
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg ht.le _)
  unfold homogenizedHeatKernel
  rw [Real.mul_rpow (by positivity) ht.le]
  calc (4 * Real.pi) ^ (-(d : ℝ) / 2) * t ^ (-(d : ℝ) / 2) * A.det ^ (-(1 / 2 : ℝ)) *
        Real.exp (-dot x (A⁻¹.mulVec x) / (4 * t))
      ≤ (4 * Real.pi) ^ (-(d : ℝ) / 2) * t ^ (-(d : ℝ) / 2) * 1 *
          Real.exp (-α * euclideanSq x / (4 * t)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hd1 hc) he (Real.exp_pos _).le
          (by rw [mul_one]; exact hc)
    _ = _ := by rw [mul_one]

/-! ## The time integral `∫_0^∞ t^{-m} exp(−α r²/(4t)) dt ≤ C r^{2−2m}` -/

/-- The time profile `t^{-m} exp(−α r²/(4t))`. -/
def gaussTime (m α r t : ℝ) : ℝ := t ^ (-m) * Real.exp (-α * r ^ 2 / (4 * t))

theorem measurable_gaussTime (m α r : ℝ) : Measurable (gaussTime m α r) := by
  unfold gaussTime
  fun_prop

theorem gaussTime_nonneg (m α r : ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ gaussTime m α r t :=
  mul_nonneg (Real.rpow_nonneg ht _) (Real.exp_pos _).le

theorem gaussTime_pos (m α r : ℝ) {t : ℝ} (ht : 0 < t) : 0 < gaussTime m α r t :=
  mul_pos (Real.rpow_pos_of_pos ht _) (Real.exp_pos _)

/-- `e^{-u} ≤ n!/uⁿ` for `u > 0`. -/
theorem exp_neg_le_factorial_div (n : ℕ) {u : ℝ} (hu : 0 < u) :
    Real.exp (-u) ≤ n.factorial / u ^ n := by
  have h := Real.pow_div_factorial_le_exp u hu.le n
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  rw [div_le_iff₀ hf] at h
  rw [le_div_iff₀ (pow_pos hu n), Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos u)]
  exact h

/-- Small times: `t^{-m} e^{−α r²/(4t)} ≤ n! (4/α)ⁿ r^{-2n} t^{n−m}`. -/
theorem gaussTime_le_small (n : ℕ) {m α r t : ℝ} (hα : 0 < α) (hr : 0 < r) (ht : 0 < t) :
    gaussTime m α r t ≤ n.factorial * (4 / α) ^ n / (r ^ 2) ^ n * t ^ (-m + n) := by
  have hα' := hα.ne'
  have hr' := hr.ne'
  have ht' := ht.ne'
  have hu : 0 < α * r ^ 2 / (4 * t) := div_pos (mul_pos hα (pow_pos hr 2)) (by linarith)
  have h1 := exp_neg_le_factorial_div n hu
  have h2 : (n.factorial : ℝ) / (α * r ^ 2 / (4 * t)) ^ n =
      n.factorial * (4 / α) ^ n / (r ^ 2) ^ n * t ^ n := by
    rw [div_pow, mul_pow, mul_pow, div_pow]
    field_simp
  unfold gaussTime
  rw [show -α * r ^ 2 / (4 * t) = -(α * r ^ 2 / (4 * t)) by ring, Real.rpow_add ht,
    Real.rpow_natCast]
  calc t ^ (-m) * Real.exp (-(α * r ^ 2 / (4 * t)))
      ≤ t ^ (-m) * (n.factorial / (α * r ^ 2 / (4 * t)) ^ n) :=
        mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg ht.le _)
    _ = _ := by rw [h2]; ring

/-- Large times: `t^{-m} e^{−α r²/(4t)} ≤ t^{-m}`. -/
theorem gaussTime_le_large {m α r t : ℝ} (hα : 0 ≤ α) (ht : 0 < t) :
    gaussTime m α r t ≤ t ^ (-m) := by
  unfold gaussTime
  refine mul_le_of_le_one_right (Real.rpow_nonneg ht.le _) (Real.exp_le_one_iff.mpr ?_)
  have : 0 ≤ α * r ^ 2 / (4 * t) := div_nonneg (mul_nonneg hα (sq_nonneg r)) (by linarith)
  linarith [show -α * r ^ 2 / (4 * t) = -(α * r ^ 2 / (4 * t)) by ring]

/-- The constant of `gaussTime_integral`. -/
def gaussTimeConst (m α : ℝ) (n : ℕ) : ℝ :=
  n.factorial * (4 / α) ^ n / (-m + n + 1) + -1 / (-m + 1)

theorem gaussTimeConst_pos {m α : ℝ} {n : ℕ} (hm : 1 < m) (hmn : m ≤ n) (hα : 0 < α) :
    0 < gaussTimeConst m α n := by
  unfold gaussTimeConst
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have h1 : 0 < (n.factorial : ℝ) * (4 / α) ^ n / (-m + n + 1) :=
    div_pos (mul_pos hf (pow_pos (div_pos (by norm_num) hα) n)) (by linarith)
  have h2 : 0 < -1 / (-m + 1) := div_pos_of_neg_of_neg (by norm_num) (by linarith)
  linarith

theorem sq_rpow {r : ℝ} (hr : 0 < r) (y : ℝ) : (r ^ 2) ^ y = r ^ (2 * y) := by
  rw [Real.rpow_mul hr.le, Real.rpow_two]

/-- **`∫_0^∞ t^{-m} exp(−α r²/(4t)) dt ≤ C(m, α, n) r^{2−2m}`** for `1 < m ≤ n`: split at `t = r²`,
bound `e^{-u} ≤ n!/uⁿ` below `r²` and `e^{-u} ≤ 1` above. -/
theorem gaussTime_integral {m α r : ℝ} (n : ℕ) (hm : 1 < m) (hmn : m ≤ n) (hα : 0 < α)
    (hr : 0 < r) :
    IntegrableOn (gaussTime m α r) (Ioi 0) ∧
      ∫ t in Ioi 0, gaussTime m α r t ≤ gaussTimeConst m α n * r ^ (2 - 2 * m) := by
  have hT : (0 : ℝ) < r ^ 2 := pow_pos hr 2
  set c : ℝ := n.factorial * (4 / α) ^ n / (r ^ 2) ^ n with hc
  have hq : -1 < -m + n := by linarith
  have hq1 : -m + n + 1 ≠ 0 := by linarith
  have hp : -m < -1 := by linarith
  have hdisj : Disjoint (Ioc 0 (r ^ 2)) (Ioi (r ^ 2)) :=
    Set.disjoint_left.mpr fun t ht1 ht2 => (not_lt.mpr ht1.2) ht2
  have hmeas := measurable_gaussTime m α r
  have hIA : IntegrableOn (fun t => c * t ^ (-m + n)) (Ioc 0 (r ^ 2)) :=
    Integrable.const_mul ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp
      (intervalIntegral.intervalIntegrable_rpow' hq)) c
  have hIB : IntegrableOn (fun t => t ^ (-m)) (Ioi (r ^ 2)) := integrableOn_Ioi_rpow_of_lt hp hT
  have hA : IntegrableOn (gaussTime m α r) (Ioc 0 (r ^ 2)) := by
    refine Integrable.mono' hIA hmeas.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioc).mpr
      (Eventually.of_forall fun t ht => ?_))
    rw [Real.norm_of_nonneg (gaussTime_nonneg m α r ht.1.le)]
    exact gaussTime_le_small n hα hr ht.1
  have hB : IntegrableOn (gaussTime m α r) (Ioi (r ^ 2)) := by
    refine Integrable.mono' hIB hmeas.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioi).mpr
      (Eventually.of_forall fun t ht => ?_))
    have ht0 : 0 < t := hT.trans ht
    rw [Real.norm_of_nonneg (gaussTime_nonneg m α r ht0.le)]
    exact gaussTime_le_large hα.le ht0
  have hunion : Ioc 0 (r ^ 2) ∪ Ioi (r ^ 2) = Ioi (0 : ℝ) := Ioc_union_Ioi_eq_Ioi hT.le
  refine ⟨by rw [← hunion]; exact hA.union hB, ?_⟩
  rw [← hunion, setIntegral_union hdisj measurableSet_Ioi hA hB]
  have hIA' : ∫ t in Ioc 0 (r ^ 2), gaussTime m α r t ≤ ∫ t in Ioc 0 (r ^ 2), c * t ^ (-m + n) :=
    setIntegral_mono_on hA hIA measurableSet_Ioc fun t ht => gaussTime_le_small n hα hr ht.1
  have hIB' : ∫ t in Ioi (r ^ 2), gaussTime m α r t ≤ ∫ t in Ioi (r ^ 2), t ^ (-m) :=
    setIntegral_mono_on hB hIB measurableSet_Ioi fun t ht =>
      gaussTime_le_large hα.le (hT.trans ht)
  have hvA : ∫ t in Ioc 0 (r ^ 2), c * t ^ (-m + n) =
      n.factorial * (4 / α) ^ n / (-m + n + 1) * r ^ (2 - 2 * m) := by
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hT.le, integral_rpow (Or.inl hq),
      Real.zero_rpow hq1, sub_zero, hc]
    have e : (r ^ 2) ^ (-m + n + 1) / (r ^ 2) ^ n = r ^ (2 - 2 * m) := by
      rw [← Real.rpow_natCast (r ^ 2) n, sq_rpow hr, sq_rpow hr, ← Real.rpow_sub hr]
      congr 1
      ring
    rw [← e]
    ring
  have hvB : ∫ t in Ioi (r ^ 2), t ^ (-m) = -1 / (-m + 1) * r ^ (2 - 2 * m) := by
    rw [integral_Ioi_rpow_of_lt hp hT, sq_rpow hr, show 2 * (-m + 1) = 2 - 2 * m by ring]
    ring
  calc _ ≤ _ := add_le_add hIA' hIB'
    _ = gaussTimeConst m α n * r ^ (2 - 2 * m) := by
      rw [hvA, hvB]
      unfold gaussTimeConst
      ring

/-! ## Splitting the time integral at `t = 1` -/

theorem setIntegral_Ioi_zero_split {g : ℝ → ℝ} (hg : IntegrableOn g (Ioi 0)) :
    ∫ t in Ioi 0, g t = (∫ t in Ioc 0 1, g t) + ∫ t in Ioi 1, g t := by
  have hdisj : Disjoint (Ioc (0 : ℝ) 1) (Ioi 1) :=
    Set.disjoint_left.mpr fun t ht1 ht2 => (not_lt.mpr ht1.2) ht2
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
  exact setIntegral_union hdisj measurableSet_Ioi (hg.mono_set Ioc_subset_Ioi_self)
    (hg.mono_set (Ioi_subset_Ioi zero_le_one))

/-- `|∫_0^∞ f₁ − ∫_0^∞ f₂| ≤ ∫_0^∞ k + ∫_1^∞ |f₁ − f₂|` when `|f₁ − f₂| ≤ k` on `(0, 1]`,
`k ≥ 0`. -/
theorem abs_integral_sub_le {f₁ f₂ k : ℝ → ℝ} (h₁ : IntegrableOn f₁ (Ioi 0))
    (h₂ : IntegrableOn f₂ (Ioi 0)) (hk : IntegrableOn k (Ioi 0)) (hk0 : ∀ t, 0 < t → 0 ≤ k t)
    (hsmall : ∀ t ∈ Ioc (0 : ℝ) 1, |f₁ t - f₂ t| ≤ k t) :
    |(∫ t in Ioi 0, f₁ t) - ∫ t in Ioi 0, f₂ t| ≤
      (∫ t in Ioi 0, k t) + ∫ t in Ioi 1, |f₁ t - f₂ t| := by
  rw [← integral_sub h₁ h₂]
  have hf : IntegrableOn (fun t => |f₁ t - f₂ t|) (Ioi 0) := (Integrable.sub h₁ h₂).abs
  refine abs_integral_le_integral_abs.trans ?_
  rw [setIntegral_Ioi_zero_split hf, setIntegral_Ioi_zero_split hk]
  have h1 : ∫ t in Ioc 0 1, |f₁ t - f₂ t| ≤ ∫ t in Ioc 0 1, k t :=
    setIntegral_mono_on (hf.mono_set Ioc_subset_Ioi_self) (hk.mono_set Ioc_subset_Ioi_self)
      measurableSet_Ioc hsmall
  have h2 : 0 ≤ ∫ t in Ioi 1, k t :=
    setIntegral_nonneg measurableSet_Ioi fun t ht => hk0 t (zero_lt_one.trans ht)
  linarith

/-! ## The Gaussian bound of the Green function -/

/-- (E.7) for every Green function of the family: the Green function of Proposition E.1 is the
one of `IsGreenFamily` at every `t > 0` (`parabolicGreenFunction_unique_statement`). -/
theorem exists_green_bound (hE1 : propositionE1_statement d Λ)
    (huniq : parabolicGreenFunction_unique_statement d Λ) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) Λ⁻¹) :
    ∃ C₁ : ℝ, ∀ (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
      (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d), IsGreenFamily G DxG DyG →
      ∀ a, ∀ t : ℝ, 0 < t → ∀ x y : Vec d,
        |G a t x y| ≤ C₁ * t ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq (x - y) / (4 * t)) := by
  obtain ⟨C, hC⟩ := hE1
  refine ⟨C α, fun G DxG DyG hG a t ht x y => ?_⟩
  obtain ⟨P', DxP', DyP', hP', ⟨_, _, hb⟩, _⟩ := hC a
  rw [huniq a (G a) P' (DxG a) (DyG a) DxP' DyP' (hG.green a) hP' t ht x y]
  exact (hb α hα t ht x y).1

/-! ## Small times: the Gaussian bounds of `P` and `P̄` -/

/-- **`P` and `P̄` at small times**: with `r = |x − y|`, (E.7) for `G` and the bound of `P̄` give
`|P(s, x, y)| ⩽ |C₁| s^{-d/2} e^{-αr²/4s}` and `|P̄(s, x − y)| ⩽ (4π)^{-d/2} s^{-d/2} e^{-αr²/4s}`,
so `|P − P̄|(s) ⩽ (|C₁| + (4π)^{-d/2}) s^{-m} e^{-αr²/4s}` on `(0, 1]` for every `m ⩾ d/2`. Used in
both branches of Corollary 9.13. -/
theorem green_sub_homogenized_bounds {Ω : Type*} {G : Ω → ℝ → Vec d → Vec d → ℝ} {C₁ α : ℝ}
    (hC₁ : ∀ a, ∀ t : ℝ, 0 < t → ∀ x y : Vec d,
      |G a t x y| ≤ C₁ * t ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq (x - y) / (4 * t)))
    {A : Mat d} (hsymm : A.transpose = A) (hAb : HomogenizedMatrixBounds A Λ)
    (hα : α ∈ Ioo (0 : ℝ) Λ⁻¹) {m : ℝ} (hm : (d : ℝ) / 2 ≤ m) (x y : Vec d) :
    (∀ a, ∀ s : ℝ, 0 < s →
      |G a s x y| ≤ |C₁| * gaussTime ((d : ℝ) / 2) α (euclideanNorm (x - y)) s) ∧
    (∀ s : ℝ, 0 < s → |homogenizedHeatKernel A s (x - y)| ≤
      (4 * Real.pi) ^ (-(d : ℝ) / 2) * gaussTime ((d : ℝ) / 2) α (euclideanNorm (x - y)) s) ∧
    (∀ a, ∀ s ∈ Ioc (0 : ℝ) 1, |G a s x y - homogenizedHeatKernel A s (x - y)| ≤
      (|C₁| + (4 * Real.pi) ^ (-(d : ℝ) / 2)) * gaussTime m α (euclideanNorm (x - y)) s) := by
  set r := euclideanNorm (x - y) with hr
  have hSq : euclideanSq (x - y) = r ^ 2 := by
    rw [hr, euclideanNorm, Real.sq_sqrt (euclideanSq_nonneg _)]
  have hG : ∀ a, ∀ s : ℝ, 0 < s → |G a s x y| ≤ |C₁| * gaussTime ((d : ℝ) / 2) α r s := by
    intro a s hs
    refine (hC₁ a s hs x y).trans ?_
    unfold gaussTime
    rw [hSq, neg_div, mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_abs_self _)
      (mul_nonneg (Real.rpow_nonneg hs.le _) (Real.exp_pos _).le)
  have hPb : ∀ s : ℝ, 0 < s → |homogenizedHeatKernel A s (x - y)| ≤
      (4 * Real.pi) ^ (-(d : ℝ) / 2) * gaussTime ((d : ℝ) / 2) α r s := by
    intro s hs
    refine (homogenizedHeatKernel_bound hsymm hAb hα.2.le hs (x - y)).trans (le_of_eq ?_)
    unfold gaussTime
    rw [hSq, neg_div]
    ring
  refine ⟨hG, hPb, fun a s hs => ?_⟩
  have hmono : gaussTime ((d : ℝ) / 2) α r s ≤ gaussTime m α r s := by
    unfold gaussTime
    refine mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge hs.1 hs.2 (by linarith)) (Real.exp_pos _).le
  calc |G a s x y - homogenizedHeatKernel A s (x - y)|
      ≤ |G a s x y| + |homogenizedHeatKernel A s (x - y)| := by
        simpa using abs_sub_le (G a s x y) 0 (homogenizedHeatKernel A s (x - y))
    _ ≤ |C₁| * gaussTime ((d : ℝ) / 2) α r s +
        (4 * Real.pi) ^ (-(d : ℝ) / 2) * gaussTime ((d : ℝ) / 2) α r s :=
      add_le_add (hG a s hs.1) (hPb s hs.1)
    _ = (|C₁| + (4 * Real.pi) ^ (-(d : ℝ) / 2)) * gaussTime ((d : ℝ) / 2) α r s := by ring
    _ ≤ (|C₁| + (4 * Real.pi) ^ (-(d : ℝ) / 2)) * gaussTime m α r s :=
      mul_le_mul_of_nonneg_left hmono
        (add_nonneg (abs_nonneg _) (Real.rpow_nonneg (by positivity) _))

/-! ## Lemma A.4 on `(1, ∞)` for the parabolic error -/

/-- **Lemma A.4 on `(1, ∞)` with a time weight `w`**: if `|H(s)| ⩽ O_σ(w(s))` for every `s ⩾ 1`,
with `w` measurable, positive and integrable on `(1, ∞)`, then `H` is a.s. integrable on `(1, ∞)`
and `∫_1^∞ |H| ⩽ O_σ(C_σ ∫_1^∞ w)` (`osBound_integral_lemmaA4`, with the time clamped at `1`). Used
for `H(s) = P(s, x, y) − P̄(s, x − y)` in both branches of Corollary 9.13. -/
theorem osBound_setIntegral_Ioi_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {H : Ω → ℝ → ℝ} (hH : Measurable (Function.uncurry H)) {w : ℝ → ℝ}
    {σ : ℝ} (hwm : Measurable w) (hwi : IntegrableOn w (Ioi 1))
    (hwpos : ∀ s : ℝ, 1 ≤ s → 0 < w s)
    (hb : ∀ s : ℝ, 1 ≤ s → AEOsBound P (fun a => |H a s|) σ (w s)) :
    (∀ᵐ a ∂P, IntegrableOn (H a) (Ioi 1)) ∧
      OsBound P (fun a => ∫ s in Ioi 1, |H a s|) σ (lemmaA4Const σ * ∫ s in Ioi 1, w s) := by
  set X : ℝ → Ω → ℝ := fun s a => |H a (max s 1)| with hX
  set θ : ℝ → ℝ := fun s => w (max s 1) with hθ
  have hmax : Measurable fun s : ℝ => max s 1 := measurable_id.max measurable_const
  have hXm : Measurable (Function.uncurry X) :=
    continuous_abs.measurable.comp (hH.comp (measurable_snd.prodMk (hmax.comp measurable_fst)))
  have hθm : Measurable θ := hwm.comp hmax
  have hθeq : EqOn w θ (Ioi 1) := fun s hs => by
    simp only [hθ, max_eq_left (mem_Ioi.mp hs).le]
  have hθi : IntegrableOn θ (Ioi 1) := hwi.congr_fun hθeq measurableSet_Ioi
  have hθpos : ∀ s, 0 < θ s := fun s => hwpos _ (le_max_right s 1)
  have hθint : 0 < ∫ s in Ioi 1, θ s := by
    refine (integral_pos_iff_support_of_nonneg (fun s => (hθpos s).le) hθi).mpr ?_
    have hsupp : Function.support θ = univ := eq_univ_of_forall fun s => (hθpos s).ne'
    rw [hsupp, Measure.restrict_apply_univ, Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  have hXs : ∀ s, OsBound P (X s) σ (θ s) := fun s =>
    ⟨hXm.comp (measurable_const.prodMk measurable_id), (hb (max s 1) (le_max_right s 1)).2⟩
  obtain ⟨hae, hY⟩ := osBound_integral_lemmaA4 (P := P) (μ := volume.restrict (Ioi (1 : ℝ)))
    hXm (fun _ _ => abs_nonneg _) hθm hθi hθint hXs
  have hXeq : (fun a => ∫ s in Ioi 1, X s a) = fun a => ∫ s in Ioi 1, |H a s| :=
    funext fun a => setIntegral_congr_fun measurableSet_Ioi fun s hs => by
      simp only [hX, max_eq_left (mem_Ioi.mp hs).le]
  have hθeq' : ∫ s in Ioi 1, θ s = ∫ s in Ioi 1, w s :=
    (setIntegral_congr_fun measurableSet_Ioi hθeq).symm
  refine ⟨?_, ?_⟩
  · filter_upwards [hae] with a ha
    have hHa : Measurable (H a) := hH.comp (measurable_const.prodMk measurable_id)
    refine Integrable.mono' ha hHa.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun s hs => ?_))
    rw [Real.norm_eq_abs]
    simp only [hX, max_eq_left (mem_Ioi.mp hs).le, le_refl]
  · rw [hXeq, hθeq'] at hY
    exact hY

end Corollary913

open Corollary913

/-! ## The case `d > 2` -/

/-- **Corollary 9.13 for `d > 2`**, from Theorem 9.12, Proposition E.1 and the uniqueness of the
parabolic Green function (library FILL of AKM.txt 22937–22938, see the module docstring). -/
theorem corollary_9_13_three_le_of_unique (h912 : theorem_9_12_statement)
    (hE1 : ∀ d : ℕ, 3 ≤ d → ∀ Λ : ℝ, 1 ≤ Λ → propositionE1_statement d Λ)
    (huniq : ∀ (d : ℕ) (Λ : ℝ), parabolicGreenFunction_unique_statement d Λ) :
    corollary_9_13_three_le_statement := by
  intro d hd Λ hΛ σ hσ
  have h2d : 2 < d := by omega
  have hdR : (3 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α ∈ Ioo (0 : ℝ) Λ⁻¹ := by
    refine ⟨1 / (2 * Λ), div_pos one_pos (by linarith), ?_⟩
    rw [one_div, inv_lt_inv₀ (by linarith) (by linarith)]
    linarith
  obtain ⟨C912, hC912⟩ := h912 d (by omega) Λ hΛ σ hσ α hα
  obtain ⟨C₁, hC₁⟩ := exists_green_bound (hE1 d hd Λ hΛ) (huniq d Λ) hα
  set m₁ : ℝ := 1 / 2 + (d : ℝ) / 2 with hm₁
  have hm₁1 : 1 < m₁ := by linarith
  have hm₁d : m₁ ≤ d := by linarith
  have hm₀1 : 1 < (d : ℝ) / 2 := by linarith
  have hm₀d : (d : ℝ) / 2 ≤ d := by linarith
  set K := gaussTimeConst m₁ α d with hK
  have hK0 : 0 < K := gaussTimeConst_pos hm₁1 hm₁d hα.1
  set C₂ := |C₁| + (4 * Real.pi) ^ (-(d : ℝ) / 2) with hC₂
  have hC₂0 : 0 ≤ C₂ := add_nonneg (abs_nonneg _) (Real.rpow_nonneg (by positivity) _)
  set C9 := max C912 1 with hC9
  have hC9pos : 0 < C9 := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨quasiTriangleConst σ * ((C₂ * K + 1) / Real.log 2 ^ σ⁻¹ + lemmaA4Const σ * (C9 * K)),
    fun P G DxG DyG hdata _t _ht x y hxy => ?_⟩
  have := hdata.law.1
  set r := euclideanNorm (x - y) with hr
  have hr0 : 0 < r := lt_of_lt_of_le one_pos hxy
  have hSq : euclideanSq (x - y) = r ^ 2 := by
    rw [hr, euclideanNorm, Real.sq_sqrt (euclideanSq_nonneg _)]
  have hexp : r ^ (2 - 2 * m₁) = r ^ (1 - (d : ℝ)) := by
    rw [hm₁]
    congr 1
    ring
  have hrpos : 0 < r ^ (1 - (d : ℝ)) := Real.rpow_pos_of_pos hr0 _
  set A := homogenizedMatrix P with hAdef
  have hsymm : A.transpose = A := homogenizedMatrix_transpose hdata.law (by linarith)
  have hAb : HomogenizedMatrixBounds A Λ := homogenizedMatrixBounds_of_law hdata.law (by linarith)
  -- the deterministic Gaussian bounds of `P` and `P̄`
  obtain ⟨hG, hPb, hsmall⟩ := green_sub_homogenized_bounds (hC₁ G DxG DyG hdata.family) hsymm hAb
    hα (m := m₁) (by linarith) x y
  rw [← hr] at hG hPb hsmall
  rw [← hC₂] at hsmall
  -- integrability in time
  have hgd := gaussTime_integral (m := (d : ℝ) / 2) (α := α) (r := r) d hm₀1 hm₀d hα.1 hr0
  have hg1 := gaussTime_integral (m := m₁) (α := α) (r := r) d hm₁1 hm₁d hα.1 hr0
  rw [← hK, hexp] at hg1
  have hxy2 : Measurable fun _ : ℝ => (x, y) := measurable_const
  have hGm : ∀ a, Measurable fun s => G a s x y := fun a => by
    have ha : Measurable fun _ : ℝ => a := measurable_const
    have h := hdata.family.measurable_green.comp (ha.prodMk (measurable_id.prodMk hxy2))
    exact h
  have hPm : Measurable fun s => homogenizedHeatKernel A s (x - y) := by
    unfold homogenizedHeatKernel
    fun_prop
  have hGi : ∀ a, IntegrableOn (fun s => G a s x y) (Ioi 0) := fun a =>
    Integrable.mono' (Integrable.const_mul hgd.1 |C₁|) (hGm a).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun s hs => by
        rw [Real.norm_eq_abs]
        exact hG a s hs))
  have hPi : IntegrableOn (fun s => homogenizedHeatKernel A s (x - y)) (Ioi 0) :=
    Integrable.mono' (Integrable.const_mul hgd.1 ((4 * Real.pi) ^ (-(d : ℝ) / 2)))
      hPm.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun s hs => by
        rw [Real.norm_eq_abs]
        exact hPb s hs))
  -- large times: Lemma A.4 on `(1, ∞)` (`osBound_setIntegral_Ioi_one`)
  set w : ℝ → ℝ := fun s => C9 * gaussTime m₁ α r s with hw
  have hwm : Measurable w := measurable_const.mul (measurable_gaussTime m₁ α r)
  have hwi : IntegrableOn w (Ioi 1) :=
    (hg1.1.mono_set (Ioi_subset_Ioi zero_le_one)).const_mul C9
  have hwpos : ∀ s : ℝ, 1 ≤ s → 0 < w s := fun s hs =>
    mul_pos hC9pos (gaussTime_pos _ _ _ (by linarith))
  have hHm : Measurable (Function.uncurry fun a s =>
      G a s x y - homogenizedHeatKernel A s (x - y)) := by
    have hc : Measurable fun _ : CoefficientField d Λ × ℝ => (x, y) := measurable_const
    exact (hdata.family.measurable_green.comp
      (measurable_fst.prodMk (measurable_snd.prodMk hc))).sub (hPm.comp measurable_snd)
  have hb : ∀ s : ℝ, 1 ≤ s → AEOsBound P
      (fun a => |G a s x y - homogenizedHeatKernel A s (x - y)|) σ (w s) := by
    intro s hs
    refine (hC912 P G DxG DyG hdata s hs x y).mono_scale ?_
    simp only [dimLog, h2d, ↓reduceIte, mul_one]
    rw [hSq]
    show C912 * s ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) * Real.exp (-α * r ^ 2 / (4 * s)) ≤
      C9 * gaussTime m₁ α r s
    unfold gaussTime
    rw [show -(1 / 2 : ℝ) - (d : ℝ) / 2 = -m₁ by rw [hm₁]; ring, mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _)
      (mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.exp_pos _).le)
  obtain ⟨-, hY⟩ := osBound_setIntegral_Ioi_one (P := P) hHm hwm hwi hwpos hb
  have hθbound : ∫ s in Ioi 1, w s ≤ C9 * (K * r ^ (1 - (d : ℝ))) := by
    show ∫ s in Ioi 1, C9 * gaussTime m₁ α r s ≤ _
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ hC9pos.le
    have hsplit := setIntegral_Ioi_zero_split hg1.1
    have h0 : 0 ≤ ∫ s in Ioc 0 1, gaussTime m₁ α r s :=
      setIntegral_nonneg measurableSet_Ioc fun s hs => gaussTime_nonneg _ _ _ hs.1.le
    linarith [hg1.2]
  -- the pointwise bound `|G − Ḡ| ≤ c + ∫_1^∞ |P − P̄|`
  have hD : ∀ a, |ellipticGreenOf (G a) x y -
      ellipticGreenOf (fun s x' y' => homogenizedHeatKernel A s (x' - y')) x y| ≤
        (C₂ * K + 1) * r ^ (1 - (d : ℝ)) +
          ∫ s in Ioi 1, |G a s x y - homogenizedHeatKernel A s (x - y)| := by
    intro a
    simp only [ellipticGreenOf, h2d, ↓reduceIte]
    have h := abs_integral_sub_le (hGi a) hPi (Integrable.const_mul hg1.1 C₂)
      (fun s hs => mul_nonneg hC₂0 (gaussTime_nonneg _ _ _ hs.le)) (hsmall a)
    have hsm : ∫ s in Ioi 0, C₂ * gaussTime m₁ α r s ≤ (C₂ * K + 1) * r ^ (1 - (d : ℝ)) := by
      rw [integral_const_mul]
      nlinarith [mul_le_mul_of_nonneg_left hg1.2 hC₂0]
    linarith
  have hDm : AEMeasurable (fun a => |ellipticGreenOf (G a) x y -
      ellipticGreenOf (fun s x' y' => homogenizedHeatKernel A s (x' - y')) x y|) P := by
    simp only [ellipticGreenOf, h2d, ↓reduceIte]
    have hc : Measurable fun _ : CoefficientField d Λ × ℝ => (x, y) := measurable_const
    have hF : StronglyMeasurable (Function.uncurry fun a s => G a s x y) := by
      have h := hdata.family.measurable_green.comp
        (measurable_fst.prodMk (measurable_snd.prodMk hc))
      exact h.stronglyMeasurable
    have hm : Measurable fun a => ∫ s in Ioi (0 : ℝ), G a s x y :=
      (StronglyMeasurable.integral_prod_right hF).measurable
    exact (continuous_abs.measurable.comp (hm.sub measurable_const)).aemeasurable
  -- assembly
  have hc0 : 0 < (C₂ * K + 1) * r ^ (1 - (d : ℝ)) :=
    mul_pos (by nlinarith [mul_nonneg hC₂0 hK0.le]) hrpos
  have hconst := osBound_of_le_const (P := P)
    (X := fun _ : CoefficientField d Λ => (C₂ * K + 1) * r ^ (1 - (d : ℝ)))
    measurable_const hσ.1 hc0 (Eventually.of_forall fun _ => le_rfl)
  have hsum := osBound_add_quasi hconst hY
  have hq : 0 ≤ quasiTriangleConst σ := by
    unfold quasiTriangleConst
    positivity
  have hA4 : 0 ≤ lemmaA4Const σ := zero_le_one.trans (one_le_lemmaA4Const hσ.1)
  refine AEOsBound.of_le_ae (AEOsBound.mono_scale
    (hsum.aeOsBound_of_ae_eq (EventuallyEq.refl _ _)) ?_) hDm (Eventually.of_forall hD)
  calc quasiTriangleConst σ * ((C₂ * K + 1) * r ^ (1 - (d : ℝ)) / Real.log 2 ^ σ⁻¹ +
        lemmaA4Const σ * ∫ s in Ioi 1, w s)
      ≤ quasiTriangleConst σ * ((C₂ * K + 1) * r ^ (1 - (d : ℝ)) / Real.log 2 ^ σ⁻¹ +
        lemmaA4Const σ * (C9 * (K * r ^ (1 - (d : ℝ))))) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hθbound hA4)) hq
    _ = _ := by ring

/-- **Corollary 9.13 for `d > 2` from Theorem 9.12** (and Proposition E.1, for the Gaussian
bound (E.7) of the Green function at small times), AKM.txt 22937–22948; the uniqueness of the
parabolic Green function is `parabolicGreenFunction_unique`. -/
theorem corollary_9_13_of_three_le (h912 : theorem_9_12_statement)
    (hE1 : ∀ d : ℕ, 3 ≤ d → ∀ Λ : ℝ, 1 ≤ Λ → propositionE1_statement d Λ) :
    corollary_9_13_three_le_statement :=
  corollary_9_13_three_le_of_unique h912 hE1 parabolicGreenFunction_unique

end QSH
