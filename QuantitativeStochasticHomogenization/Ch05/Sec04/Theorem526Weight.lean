import QuantitativeStochasticHomogenization.Ch04.Opening
import QuantitativeStochasticHomogenization.Ch03.Sec04.EuclideanSqNonneg
import QuantitativeStochasticHomogenization.Ch04.Sec04.CorrectedGramLowerBound
import QuantitativeStochasticHomogenization.Ch03.Sec04.GaussianCorrectorBounds

/-!
# The weight `g` of the proof of Theorem 5.26: the kernel estimate behind (5.123)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Theorem 5.26. The weight `g(y, r) = ∫ f(x/r) Φ(t, x - y) dx`, `t = r^{2η} - r^{2η₁}`,
is locally Lipschitz with a Gaussian factor, (5.123):
`|g(y, r) - g(y', r)| ≤ C |y - y'| t^{-(d+1)/2} ∫ |f(x/r)| exp(-|x - y|² / (C t)) dx`.

This file proves the pointwise estimate on the heat kernel behind it
(`abs_euclideanHeatKernel_add_sub_le`): for `|v|² ≤ t`,
`|Φ(t, w + v) - Φ(t, w)| ≤ 3 e^{1/4} |v| t^{-1/2} (4πt)^{-d/2} exp(-|w|²/(16 t))`.
It follows from `|e^{-A} - e^{-B}| ≤ |A - B| e^{-min(A, B)}` and `a e^{-a²/(16t)} ≤ 4 √t`.
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ}

/-- `e^{-A} - e^{-B} ≤ (B - A) e^{-A}`. -/
private theorem exp_neg_sub_exp_neg_le (A B : ℝ) :
    Real.exp (-A) - Real.exp (-B) ≤ (B - A) * Real.exp (-A) := by
  have h1 := Real.add_one_le_exp (-(B - A))
  have e : Real.exp (-B) = Real.exp (-A) * Real.exp (-(B - A)) := by
    rw [← Real.exp_add]
    ring_nf
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-A)).le]

/-- `|e^{-A} - e^{-B}| ≤ |A - B| e^{-min(A, B)}`. -/
theorem abs_exp_neg_sub_exp_neg_le (A B : ℝ) :
    |Real.exp (-A) - Real.exp (-B)| ≤ |A - B| * Real.exp (-min A B) := by
  rcases le_total A B with h | h
  · rw [min_eq_left h, abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 (by linarith))),
      abs_of_nonpos (by linarith), neg_sub]
    exact exp_neg_sub_exp_neg_le _ _
  · rw [min_eq_right h, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 (by linarith))), abs_of_nonneg (by linarith)]
    exact exp_neg_sub_exp_neg_le _ _

/-- `a e^{-a²/(16 t)} ≤ 4 √t` for `a ≥ 0`. -/
theorem mul_exp_neg_sq_div_le {a t : ℝ} (ha : 0 ≤ a) (ht : 0 < t) :
    a * Real.exp (-(a ^ 2 / (16 * t))) ≤ 4 * Real.sqrt t := by
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  obtain ⟨b, hb⟩ : ∃ b, b = a / (4 * Real.sqrt t) := ⟨_, rfl⟩
  have hab : a = 4 * Real.sqrt t * b := by rw [hb]; field_simp
  have hb0 : 0 ≤ b := by rw [hb]; positivity
  have hb2 : a ^ 2 / (16 * t) = b ^ 2 := by
    rw [hab, mul_pow, mul_pow, Real.sq_sqrt ht.le]
    field_simp
    ring
  have h1 : b ≤ Real.exp (b ^ 2) := by
    have := Real.add_one_le_exp (b ^ 2)
    nlinarith [sq_nonneg (b - 1)]
  have he : 0 < Real.exp (b ^ 2) := Real.exp_pos _
  rw [hb2, Real.exp_neg, hab]
  calc 4 * Real.sqrt t * b * (Real.exp (b ^ 2))⁻¹
      ≤ 4 * Real.sqrt t * Real.exp (b ^ 2) * (Real.exp (b ^ 2))⁻¹ := by gcongr
    _ = 4 * Real.sqrt t := by field_simp

private theorem euclideanSq_add (w v : Vec d) :
    euclideanSq (w + v) = euclideanSq w + 2 * dot w v + euclideanSq v := by
  simp only [euclideanSq, dot, Pi.add_apply]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **The kernel estimate behind (5.123)**: for `|v|² ≤ t`,
`|Φ(t, w + v) - Φ(t, w)| ≤ 3 e^{1/4} (|v| / √t) (4πt)^{-d/2} exp(-|w|²/(16 t))`. -/
theorem abs_euclideanHeatKernel_add_sub_le {t : ℝ} (ht : 0 < t) (w v : Vec d)
    (hv : euclideanSq v ≤ t) :
    |euclideanHeatKernel t (w + v) - euclideanHeatKernel t w| ≤
      3 * Real.exp (1 / 4) * (euclideanNorm v / Real.sqrt t) *
        ((4 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.exp (-(euclideanSq w / (16 * t)))) := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (4 * Real.pi * t) ^ (-(d : ℝ) / 2) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; exact Real.rpow_nonneg (by positivity) _
  have hK : ∀ x : Vec d, euclideanHeatKernel t x = c * Real.exp (-(euclideanSq x / (4 * t))) :=
    fun x => by rw [euclideanHeatKernel, hc, neg_div (4 * t) (euclideanSq x)]
  rw [hK, hK, ← hc, ← mul_sub, abs_mul, abs_of_nonneg hc0]
  obtain ⟨nw, hnwd⟩ : ∃ n, n = euclideanNorm w := ⟨_, rfl⟩
  obtain ⟨nv, hnvd⟩ : ∃ n, n = euclideanNorm v := ⟨_, rfl⟩
  have hnw : nw ^ 2 = euclideanSq w := by rw [hnwd]; exact Real.sq_sqrt (euclideanSq_nonneg w)
  have hnv : nv ^ 2 = euclideanSq v := by rw [hnvd]; exact Real.sq_sqrt (euclideanSq_nonneg v)
  have hnw0 : 0 ≤ nw := by rw [hnwd]; exact Real.sqrt_nonneg _
  have hnv0 : 0 ≤ nv := by rw [hnvd]; exact Real.sqrt_nonneg _
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hst : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  have hnvs : nv ≤ Real.sqrt t := by rw [hnvd]; exact Real.sqrt_le_sqrt hv
  have hcs : |dot w v| ≤ nw * nv := by rw [hnwd, hnvd]; exact abs_dot_le_euclideanNorm_mul w v
  rw [← hnvd]
  have h4t : (0 : ℝ) < 4 * t := by positivity
  obtain ⟨A, hA⟩ : ∃ A, A = euclideanSq (w + v) / (4 * t) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = euclideanSq w / (4 * t) := ⟨_, rfl⟩
  rw [← hA, ← hB]
  have h1 := abs_exp_neg_sub_exp_neg_le A B
  have hAB : |A - B| ≤ (2 * nw * nv + nv ^ 2) / (4 * t) := by
    rw [show A - B = (2 * dot w v + euclideanSq v) / (4 * t) by rw [hA, hB, euclideanSq_add]; ring,
      abs_div, abs_of_pos h4t]
    refine div_le_div_of_nonneg_right ?_ h4t.le
    calc |2 * dot w v + euclideanSq v| ≤ |2 * dot w v| + |euclideanSq v| := abs_add_le _ _
      _ ≤ 2 * nw * nv + nv ^ 2 := by
        rw [abs_mul, abs_two, abs_of_nonneg (euclideanSq_nonneg v), ← hnv]
        nlinarith
  have hmin : euclideanSq w / (8 * t) - 1 / 4 ≤ min A B := by
    have hw8 : euclideanSq w / (8 * t) = euclideanSq w / 2 / (4 * t) := by field_simp; ring
    refine le_min ?_ ?_
    · have hlow : euclideanSq w / 2 - euclideanSq v ≤ euclideanSq (w + v) := by
        rw [euclideanSq_add, ← hnw, ← hnv]
        nlinarith [neg_abs_le (dot w v), sq_nonneg (nw - 2 * nv)]
      have hv' : euclideanSq v / (4 * t) ≤ 1 / 4 := by rw [div_le_iff₀ h4t]; linarith
      calc euclideanSq w / (8 * t) - 1 / 4
          ≤ euclideanSq w / 2 / (4 * t) - euclideanSq v / (4 * t) := by rw [hw8]; linarith
        _ = (euclideanSq w / 2 - euclideanSq v) / (4 * t) := by ring
        _ ≤ A := by rw [hA]; exact div_le_div_of_nonneg_right hlow h4t.le
    · have hw0 := euclideanSq_nonneg w
      have : euclideanSq w / (8 * t) ≤ B := by
        rw [hB, hw8]
        exact div_le_div_of_nonneg_right (by linarith) h4t.le
      linarith
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (-(euclideanSq w / (16 * t))) := ⟨_, rfl⟩
  rw [← hE]
  have hE0 : 0 ≤ E := by rw [hE]; exact (Real.exp_pos _).le
  have hE1 : E ≤ 1 := by
    rw [hE, Real.exp_le_one_iff, neg_nonpos]
    exact div_nonneg (euclideanSq_nonneg w) (by positivity)
  have hexp : Real.exp (-min A B) ≤ Real.exp (1 / 4) * (E * E) := by
    have hEE : E * E = Real.exp (-(euclideanSq w / (8 * t))) := by
      rw [hE, ← Real.exp_add]
      congr 1
      field_simp
      ring
    rw [hEE, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have hwE : nw * E ≤ 4 * Real.sqrt t := by
    have := mul_exp_neg_sq_div_le hnw0 ht
    rwa [hnw, ← hE] at this
  have hvE : nv * E ≤ Real.sqrt t := by nlinarith
  have key : (2 * nw * nv + nv ^ 2) * (E * E) ≤ 9 * nv * Real.sqrt t * E := by
    nlinarith [mul_le_mul_of_nonneg_left hwE (by positivity : 0 ≤ 2 * nv * E),
      mul_le_mul_of_nonneg_left hvE (by positivity : 0 ≤ nv * E)]
  have hq : 9 * nv * Real.sqrt t * E / (4 * t) = 9 / 4 * (nv / Real.sqrt t) * E := by
    have h4 : (4 : ℝ) * t = 4 * (Real.sqrt t * Real.sqrt t) := by
      rw [Real.mul_self_sqrt ht.le]
    rw [h4]
    field_simp
  have he4 : 0 ≤ Real.exp (1 / 4) := (Real.exp_pos _).le
  calc c * |Real.exp (-A) - Real.exp (-B)|
      ≤ c * (|A - B| * Real.exp (-min A B)) := mul_le_mul_of_nonneg_left h1 hc0
    _ ≤ c * ((2 * nw * nv + nv ^ 2) / (4 * t) * (Real.exp (1 / 4) * (E * E))) := by
        gcongr
    _ = c * Real.exp (1 / 4) * ((2 * nw * nv + nv ^ 2) * (E * E) / (4 * t)) := by ring
    _ ≤ c * Real.exp (1 / 4) * (9 * nv * Real.sqrt t * E / (4 * t)) := by gcongr
    _ = 9 / 4 * Real.exp (1 / 4) * (nv / Real.sqrt t) * (c * E) := by rw [hq]; ring
    _ ≤ 3 * Real.exp (1 / 4) * (nv / Real.sqrt t) * (c * E) := by
        gcongr
        norm_num

/-- `(4πt)^{-d/2} exp(-|w|²/(16 t)) = 2^d Φ(4t, w)`. -/
theorem gaussian_sixteen_eq {t : ℝ} (ht : 0 < t) (w : Vec d) :
    (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.exp (-(euclideanSq w / (16 * t))) =
      2 ^ d * euclideanHeatKernel (4 * t) w := by
  have h4 : (4 : ℝ) ^ (-(d : ℝ) / 2) = ((2 : ℝ) ^ d)⁻¹ := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by rw [Real.rpow_two]; norm_num, ← Real.rpow_mul (by norm_num),
      show (2 : ℝ) * (-(d : ℝ) / 2) = -(d : ℝ) by ring, Real.rpow_neg (by norm_num),
      Real.rpow_natCast]
  have hm : (4 * (4 * Real.pi * t)) ^ (-(d : ℝ) / 2) =
      (4 : ℝ) ^ (-(d : ℝ) / 2) * (4 * Real.pi * t) ^ (-(d : ℝ) / 2) :=
    Real.mul_rpow (by norm_num) (by positivity)
  have h2 : (2 : ℝ) ^ d ≠ 0 := by positivity
  rw [euclideanHeatKernel, show 4 * Real.pi * (4 * t) = 4 * (4 * Real.pi * t) by ring, hm, h4,
    show -euclideanSq w / (4 * (4 * t)) = -(euclideanSq w / (16 * t)) by ring]
  field_simp

/-- The weight `g(y, r) = ∫ f(x/r) Φ(t, x - y) dx` of the proof of Theorem 5.26, with
`t = r^{2η} - r^{2η₁}`. -/
def weight526 (f : Vec d → ℝ) (r t : ℝ) (y : Vec d) : ℝ :=
  ∫ x, f (r⁻¹ • x) * euclideanHeatKernel t (x - y)

/-- **(5.123)**: for `|f| ≤ 1` and `|y - y'|² ≤ t`,
`|g(y') - g(y)| ≤ 3 e^{1/4} 2^d (|y - y'| / √t) ∫ |f(x/r)| Φ(4t, x - y) dx`. -/
theorem abs_weight526_sub_le {f : Vec d → ℝ} (hf : Measurable f) (hf1 : ∀ x, |f x| ≤ 1)
    (r : ℝ) {t : ℝ} (ht : 0 < t) (y y' : Vec d) (hyy : euclideanSq (y - y') ≤ t) :
    |weight526 f r t y' - weight526 f r t y| ≤
      3 * Real.exp (1 / 4) * 2 ^ d * (euclideanNorm (y - y') / Real.sqrt t) *
        ∫ x, |f (r⁻¹ • x)| * euclideanHeatKernel (4 * t) (x - y) := by
  have hm : Measurable fun x : Vec d => f (r⁻¹ • x) := hf.comp (measurable_const_smul _)
  have hint : ∀ (s : ℝ), 0 < s → ∀ z : Vec d,
      Integrable (fun x => f (r⁻¹ • x) * euclideanHeatKernel s (x - z)) := fun s hs z => by
    have hI := integrable_euclideanHeatKernel_sub_right hs z
    refine hI.mono' (hm.aestronglyMeasurable.mul hI.1) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (euclideanHeatKernel_nonneg hs.le _)]
    exact mul_le_of_le_one_left (euclideanHeatKernel_nonneg hs.le _) (hf1 _)
  have h4t : (0 : ℝ) < 4 * t := by positivity
  have hR : Integrable (fun x => |f (r⁻¹ • x)| * euclideanHeatKernel (4 * t) (x - y)) := by
    have hI := integrable_euclideanHeatKernel_sub_right h4t y
    refine hI.mono' (hm.aestronglyMeasurable.norm.mul hI.1) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (euclideanHeatKernel_nonneg h4t.le _)]
    exact mul_le_of_le_one_left (euclideanHeatKernel_nonneg h4t.le _) (hf1 _)
  have e : weight526 f r t y' - weight526 f r t y = ∫ x, f (r⁻¹ • x) *
      (euclideanHeatKernel t ((x - y) + (y - y')) - euclideanHeatKernel t (x - y)) := by
    rw [weight526, weight526, ← integral_sub (hint t ht y') (hint t ht y)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only
    rw [show x - y + (y - y') = x - y' by abel]
    ring
  rw [e, ← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
    (ae_of_all _ fun x => abs_nonneg _) (hR.const_mul _) (ae_of_all _ fun x => ?_))
  have hk := abs_euclideanHeatKernel_add_sub_le ht (x - y) (y - y') hyy
  rw [gaussian_sixteen_eq ht] at hk
  simp only
  rw [abs_mul]
  calc |f (r⁻¹ • x)| * |euclideanHeatKernel t (x - y + (y - y')) - euclideanHeatKernel t (x - y)|
      ≤ |f (r⁻¹ • x)| * (3 * Real.exp (1 / 4) * (euclideanNorm (y - y') / Real.sqrt t) *
          (2 ^ d * euclideanHeatKernel (4 * t) (x - y))) :=
        mul_le_mul_of_nonneg_left hk (abs_nonneg _)
    _ = _ := by ring

end QSH
