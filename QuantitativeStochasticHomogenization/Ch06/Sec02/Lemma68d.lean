import QuantitativeStochasticHomogenization.Ch06.Sec02.Lemma68c

/-!
# Section 6.2: the second bound (6.32) of Lemma 6.8, fractional case, `p < ∞`: far pairs and assembly

Armstrong-Kuusi-Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 6, Section 6.2, proof of Lemma 6.8, second step.

For `0 < α ≤ β < 1` and `1 ≤ p < ∞` the integral over the far pairs `|x - y| ≥ ε / 2` of
`|(ζ_ε ∗ g)(x) - (ζ_ε ∗ g)(y)|^p / |x - y|^{d + βp}` is bounded through the splitting
`ζ_ε ∗ g (x) - ζ_ε ∗ g (y) = (ζ_ε ∗ g - g)(x) + (g(x) - g(y)) + (g - ζ_ε ∗ g)(y)`: the first and the
last term by the first bound of Lemma 6.8 and the integral of `|x - y|^{-d - βp}` over `|x - y| ≥ ε/2`,
the middle one by the seminorm of `g` and `|x - y|^{-βp} ≤ (ε/2)^{-(β-α)p} |x - y|^{-αp}`.  Together with
the near pairs (`Lemma68c.lean`) this gives `[ζ_ε ∗ g]_{W^{β,p}(U)} ≤ C ε^{α-β} [g]_{W^{α,p}(U + 3ε □₀)}`.
-/

open MeasureTheory Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-- `|t|^P / r^e = ‖t‖ₑ^P r^{-e}` in `[0, ∞]`, for `r ≥ 0` and `P ≥ 0` (no condition at `r = 0`). -/
theorem ofReal_abs_rpow_div_eq {t r e P : ℝ} (hr : 0 ≤ r) (hP : 0 ≤ P) :
    ENNReal.ofReal (|t| ^ P / r ^ e) = ‖t‖ₑ ^ P * ENNReal.ofReal (r ^ (-e)) := by
  rw [div_eq_mul_inv, ← Real.rpow_neg hr, ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg t) P),
    Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg t) hP]

/-- The pairs `(x, y)` with `|x - y| ≥ θ`. -/
def farPairs (θ : ℝ) : Set (Vec d × Vec d) := {q | θ ≤ euclideanNorm (q.1 - q.2)}

theorem measurableSet_farPairs (θ : ℝ) : MeasurableSet (farPairs (d := d) θ) :=
  measurableSet_le measurable_const
    (measurable_euclideanNorm_vec.comp (measurable_fst.sub measurable_snd))

/-! ## Pointwise bounds -/

private theorem enn_mul_le_left {a b : ℝ≥0∞} (h : a ≤ b) (c : ℝ≥0∞) : c * a ≤ c * b :=
  mul_le_mul' le_rfl h

private theorem enn_mul_le_right {a b : ℝ≥0∞} (h : a ≤ b) (c : ℝ≥0∞) : a * c ≤ b * c :=
  mul_le_mul' h le_rfl

/-- The three-term splitting at a far pair. -/
private theorem far_integrand_le {P : ℝ} (hP : 1 ≤ P) (θ e : ℝ) (g h : Vec d → ℝ)
    (q : Vec d × Vec d) :
    (farPairs θ).indicator (fun q => ‖h q.1 - h q.2‖ₑ ^ P *
        ENNReal.ofReal (euclideanNorm (q.1 - q.2) ^ e)) q ≤
      (2 : ℝ≥0∞) ^ (P - 1) * ((2 : ℝ≥0∞) ^ (P - 1) *
        ((farPairs θ).indicator (fun q => ‖g q.1 - h q.1‖ₑ ^ P *
            ENNReal.ofReal (euclideanNorm (q.1 - q.2) ^ e)) q +
          (farPairs θ).indicator (fun q => ‖g q.1 - g q.2‖ₑ ^ P *
            ENNReal.ofReal (euclideanNorm (q.1 - q.2) ^ e)) q) +
        (farPairs θ).indicator (fun q => ‖g q.2 - h q.2‖ₑ ^ P *
          ENNReal.ofReal (euclideanNorm (q.1 - q.2) ^ e)) q) := by
  by_cases hq : q ∈ farPairs θ
  · simp only [Set.indicator_of_mem hq]
    have h1 : ‖h q.1 - h q.2‖ₑ ≤ (‖g q.1 - h q.1‖ₑ + ‖g q.1 - g q.2‖ₑ) + ‖g q.2 - h q.2‖ₑ := by
      have e1 : h q.1 - h q.2 = -(g q.1 - h q.1) + (g q.1 - g q.2) + (g q.2 - h q.2) := by ring
      rw [e1]
      exact (enorm_add_le _ _).trans (add_le_add ((enorm_add_le _ _).trans
        (add_le_add (enorm_neg _).le le_rfl)) le_rfl)
    have h2 : ‖h q.1 - h q.2‖ₑ ^ P ≤ (2 : ℝ≥0∞) ^ (P - 1) * ((2 : ℝ≥0∞) ^ (P - 1) *
        (‖g q.1 - h q.1‖ₑ ^ P + ‖g q.1 - g q.2‖ₑ ^ P) + ‖g q.2 - h q.2‖ₑ ^ P) :=
      (ENNReal.rpow_le_rpow h1 (by linarith)).trans
        ((ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hP).trans
          (enn_mul_le_left (add_le_add (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hP) le_rfl) _))
    calc _ ≤ ((2 : ℝ≥0∞) ^ (P - 1) * ((2 : ℝ≥0∞) ^ (P - 1) *
          (‖g q.1 - h q.1‖ₑ ^ P + ‖g q.1 - g q.2‖ₑ ^ P) + ‖g q.2 - h q.2‖ₑ ^ P)) *
          ENNReal.ofReal (euclideanNorm (q.1 - q.2) ^ e) := enn_mul_le_right h2 _
      _ = _ := by ring
  · simp only [Set.indicator_of_notMem hq]
    exact zero_le

/-- For a far pair, `|x - y|^{-(d + βP)} ≤ (ε/2)^{-(β-α)P} |x - y|^{-(d + αP)}`. -/
private theorem far_kernel_le {α β P ε r : ℝ} (hε : 0 < ε) (hαβ : α ≤ β) (hP : 0 ≤ P)
    (hr : ε / 2 ≤ r) (A : ℝ≥0∞) :
    A * ENNReal.ofReal (r ^ (-((d : ℝ) + β * P))) ≤
      ENNReal.ofReal ((ε / 2) ^ (-((β - α) * P))) *
        (A * ENNReal.ofReal (r ^ (-((d : ℝ) + α * P)))) := by
  have hδ : 0 < ε / 2 := by positivity
  have hrpos : 0 < r := lt_of_lt_of_le hδ hr
  have e1 : r ^ (-((d : ℝ) + β * P)) = r ^ (-((d : ℝ) + α * P)) * r ^ (-((β - α) * P)) := by
    rw [← Real.rpow_add hrpos]
    congr 1
    ring
  have e2 : r ^ (-((β - α) * P)) ≤ (ε / 2) ^ (-((β - α) * P)) :=
    Real.rpow_le_rpow_of_nonpos hδ hr (by have := mul_nonneg (sub_nonneg.2 hαβ) hP; linarith)
  rw [e1, ENNReal.ofReal_mul (Real.rpow_nonneg hrpos.le _)]
  calc _ ≤ A * (ENNReal.ofReal (r ^ (-((d : ℝ) + α * P))) *
        ENNReal.ofReal ((ε / 2) ^ (-((β - α) * P)))) :=
        enn_mul_le_left (enn_mul_le_left (ENNReal.ofReal_le_ofReal e2) _) _
    _ = _ := by ring

/-- The constants of the first and the last term of the far pairs. -/
private theorem far_const_one_eq {ε C1 c α β P : ℝ} (hε : 0 < ε) (hC1 : 0 ≤ C1) :
    (C1 * ε ^ α) ^ P * (c * (ε / 2) ^ (-(β * P))) =
      (C1 ^ P * c * 2 ^ (β * P)) * ε ^ (P * (α - β)) := by
  have h1 : (C1 * ε ^ α) ^ P = C1 ^ P * ε ^ (α * P) := by
    rw [Real.mul_rpow hC1 (Real.rpow_nonneg hε.le _), ← Real.rpow_mul hε.le]
  have h2 : (ε / 2) ^ (-(β * P)) = ε ^ (-(β * P)) * 2 ^ (β * P) := by
    rw [Real.div_rpow hε.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      div_inv_eq_mul]
  have h3 : ε ^ (α * P) * ε ^ (-(β * P)) = ε ^ (P * (α - β)) := by
    rw [← Real.rpow_add hε]
    congr 1
    ring
  rw [h1, h2, ← h3]
  ring

/-- The constants of the middle term of the far pairs. -/
private theorem far_const_two_eq {ε α β P : ℝ} (hε : 0 < ε) :
    (ε / 2) ^ (-((β - α) * P)) = 2 ^ ((β - α) * P) * ε ^ (P * (α - β)) := by
  rw [Real.div_rpow hε.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
    div_inv_eq_mul, show P * (α - β) = -((β - α) * P) by ring]
  ring

/-! ## The three terms -/

/-- First (and last) term of the far pairs: the bound of `g - ζ_ε ∗ g` in `L^p(U)`. -/
private theorem far_term_one {α β : ℝ} {p : ℝ≥0∞} (hd : 0 < d) (hp : 1 ≤ p) (hpt : p ≠ ⊤)
    (hα0 : 0 < α) (hαβ : α ≤ β) (hβ1 : β < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Set (Vec d)), IsOpen U → Bornology.IsBounded U → ∀ ε : ℝ, 0 < ε →
      ∀ g : Vec d → ℝ, MemLp g p (volume.restrict (cubeThickening U (3 * ε))) →
      ∫⁻ q, (farPairs (ε / 2)).indicator (fun q : Vec d × Vec d =>
        ‖g q.1 - mollifierConv ε g q.1‖ₑ ^ p.toReal *
          ENNReal.ofReal (euclideanNorm (q.1 - q.2) ^ (-((d : ℝ) + β * p.toReal)))) q
          ∂((volume.restrict U).prod (volume.restrict U)) ≤
        ENNReal.ofReal (C * ε ^ (p.toReal * (α - β))) *
          fractionalSeminormOn α p (cubeThickening U (3 * ε)) g ^ p.toReal := by
  have hα1 : α < 1 := hαβ.trans_lt hβ1
  have hP : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hpt hp
  have hP0 : 0 < p.toReal := by linarith
  have hβP : 0 < β * p.toReal := mul_pos (hα0.trans_le hαβ) hP0
  obtain ⟨C1, hC10, hC1⟩ := exists_eLpNorm_sub_mollifierConv_le (d := d) (α := α) (p := p) hp
    hα0.le hα1.le
  obtain ⟨c, hc, hc'⟩ := exists_lintegral_indicator_far_le hd hβP
  refine ⟨C1 ^ p.toReal * c * 2 ^ (β * p.toReal), by positivity, ?_⟩
  intro U hU hUb ε hε g hg
  have hδ : 0 < ε / 2 := by positivity
  set F1 : Vec d × Vec d → ℝ≥0∞ := fun q => ‖g q.1 - mollifierConv ε g q.1‖ₑ ^ p.toReal *
    ENNReal.ofReal (euclideanNorm (q.1 - q.2) ^ (-((d : ℝ) + β * p.toReal))) with hF1
  have hB : ∀ x : Vec d, ∫⁻ y in U, (farPairs (ε / 2)).indicator F1 (x, y) ≤
      ‖g x - mollifierConv ε g x‖ₑ ^ p.toReal *
        ENNReal.ofReal (c * (ε / 2) ^ (-(β * p.toReal))) := by
    intro x
    have hind : ∀ y : Vec d, (farPairs (ε / 2)).indicator F1 (x, y) =
        ‖g x - mollifierConv ε g x‖ₑ ^ p.toReal *
          {y : Vec d | ε / 2 ≤ euclideanNorm (x - y)}.indicator
            (fun y => ENNReal.ofReal (euclideanNorm (x - y) ^ (-(d : ℝ) - β * p.toReal))) y := by
      intro y
      by_cases hy : ε / 2 ≤ euclideanNorm (x - y)
      · rw [Set.indicator_of_mem (show (x, y) ∈ farPairs (ε / 2) from hy),
          Set.indicator_of_mem (show y ∈ {y : Vec d | ε / 2 ≤ euclideanNorm (x - y)} from hy)]
        simp only [hF1, neg_add']
      · rw [Set.indicator_of_notMem (show (x, y) ∉ farPairs (ε / 2) from hy),
          Set.indicator_of_notMem (show y ∉ {y : Vec d | ε / 2 ≤ euclideanNorm (x - y)} from hy)]
        simp
    have hmeas : Measurable (fun y : Vec d => ENNReal.ofReal (euclideanNorm (x - y) ^
        (-(d : ℝ) - β * p.toReal))) :=
      ((measurable_euclideanNorm_vec.comp (measurable_const.sub measurable_id)).pow_const
        _).ennreal_ofReal
    calc ∫⁻ y in U, (farPairs (ε / 2)).indicator F1 (x, y)
        = ∫⁻ y in U, ‖g x - mollifierConv ε g x‖ₑ ^ p.toReal *
          {y : Vec d | ε / 2 ≤ euclideanNorm (x - y)}.indicator
            (fun y => ENNReal.ofReal (euclideanNorm (x - y) ^ (-(d : ℝ) - β * p.toReal))) y :=
          lintegral_congr hind
      _ ≤ ∫⁻ y, ‖g x - mollifierConv ε g x‖ₑ ^ p.toReal *
          {y : Vec d | ε / 2 ≤ euclideanNorm (x - y)}.indicator
            (fun y => ENNReal.ofReal (euclideanNorm (x - y) ^ (-(d : ℝ) - β * p.toReal))) y :=
          setLIntegral_le_lintegral _ _
      _ = ‖g x - mollifierConv ε g x‖ₑ ^ p.toReal *
          ∫⁻ y, {y : Vec d | ε / 2 ≤ euclideanNorm (x - y)}.indicator
            (fun y => ENNReal.ofReal (euclideanNorm (x - y) ^ (-(d : ℝ) - β * p.toReal))) y :=
          lintegral_const_mul _ (hmeas.indicator (measurableSet_far x _))
      _ ≤ _ := enn_mul_le_left (hc' _ hδ x) _
  have hE := hC1 U hU hUb ε hε g (fun _ => 0) hg (fun h => absurd h hα1.ne)
  rw [sobolevSeminorm_of_pos_of_lt_one hα0 hα1] at hE
  have hE' : eLpNorm (fun x => g x - mollifierConv ε g x) p (volume.restrict U) ^ p.toReal ≤
      ENNReal.ofReal ((C1 * ε ^ α) ^ p.toReal) *
        fractionalSeminormOn α p (cubeThickening U (3 * ε)) g ^ p.toReal := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hP0.le, ← ENNReal.mul_rpow_of_nonneg _ _
      hP0.le]
    exact ENNReal.rpow_le_rpow hE hP0.le
  calc ∫⁻ q, (farPairs (ε / 2)).indicator F1 q ∂((volume.restrict U).prod (volume.restrict U))
      ≤ ∫⁻ x in U, ∫⁻ y in U, (farPairs (ε / 2)).indicator F1 (x, y) := lintegral_prod_le _
    _ ≤ ∫⁻ x in U, ‖g x - mollifierConv ε g x‖ₑ ^ p.toReal *
          ENNReal.ofReal (c * (ε / 2) ^ (-(β * p.toReal))) := lintegral_mono hB
    _ = (∫⁻ x in U, ‖g x - mollifierConv ε g x‖ₑ ^ p.toReal) *
          ENNReal.ofReal (c * (ε / 2) ^ (-(β * p.toReal))) :=
        lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
    _ = eLpNorm (fun x => g x - mollifierConv ε g x) p (volume.restrict U) ^ p.toReal *
          ENNReal.ofReal (c * (ε / 2) ^ (-(β * p.toReal))) := by
        rw [eLpNorm_toReal_rpow_eq_lintegral hP0
          (aestronglyMeasurable_sub_mollifierConv hU hUb hε hp hg)]
    _ ≤ (ENNReal.ofReal ((C1 * ε ^ α) ^ p.toReal) *
          fractionalSeminormOn α p (cubeThickening U (3 * ε)) g ^ p.toReal) *
          ENNReal.ofReal (c * (ε / 2) ^ (-(β * p.toReal))) := enn_mul_le_right hE' _
    _ = ENNReal.ofReal ((C1 * ε ^ α) ^ p.toReal * (c * (ε / 2) ^ (-(β * p.toReal)))) *
          fractionalSeminormOn α p (cubeThickening U (3 * ε)) g ^ p.toReal := by
        rw [ENNReal.ofReal_mul (show 0 ≤ (C1 * ε ^ α) ^ p.toReal by positivity)]
        ring
    _ = _ := by rw [far_const_one_eq hε hC10.le]

/-- Middle term of the far pairs: the seminorm of `g`. -/
private theorem far_term_two {α β : ℝ} {p : ℝ≥0∞} (hP0 : 0 < p.toReal) (hαβ : α ≤ β) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Set (Vec d)) (ε : ℝ), 0 < ε → ∀ g : Vec d → ℝ,
      ENNReal.ofReal (1 - β) * ∫⁻ q, (farPairs (ε / 2)).indicator (fun q : Vec d × Vec d =>
        ‖g q.1 - g q.2‖ₑ ^ p.toReal *
          ENNReal.ofReal (euclideanNorm (q.1 - q.2) ^ (-((d : ℝ) + β * p.toReal)))) q
          ∂((volume.restrict U).prod (volume.restrict U)) ≤
        ENNReal.ofReal (C * ε ^ (p.toReal * (α - β))) *
          fractionalSeminormOn α p (cubeThickening U (3 * ε)) g ^ p.toReal := by
  refine ⟨2 ^ ((β - α) * p.toReal), Real.rpow_pos_of_pos (by norm_num) _, ?_⟩
  intro U ε hε g
  have hUV : U ⊆ cubeThickening U (3 * ε) := subset_cubeThickening (by positivity)
  have hθ : ENNReal.ofReal ((ε / 2) ^ (-((β - α) * p.toReal))) ≠ ⊤ := ENNReal.ofReal_ne_top
  obtain ⟨G, hG⟩ : ∃ G : Vec d × Vec d → ℝ≥0∞, G = fun q => ‖g q.1 - g q.2‖ₑ ^ p.toReal *
      ENNReal.ofReal (euclideanNorm (q.1 - q.2) ^ (-((d : ℝ) + α * p.toReal))) := ⟨_, rfl⟩
  have hpt : ∀ q : Vec d × Vec d, (farPairs (ε / 2)).indicator (fun q : Vec d × Vec d =>
      ‖g q.1 - g q.2‖ₑ ^ p.toReal *
        ENNReal.ofReal (euclideanNorm (q.1 - q.2) ^ (-((d : ℝ) + β * p.toReal)))) q ≤
      ENNReal.ofReal ((ε / 2) ^ (-((β - α) * p.toReal))) * G q := by
    intro q
    by_cases hq : q ∈ farPairs (ε / 2)
    · rw [Set.indicator_of_mem hq, hG]
      exact far_kernel_le hε hαβ hP0.le (show ε / 2 ≤ euclideanNorm (q.1 - q.2) from hq) _
    · rw [Set.indicator_of_notMem hq]
      exact zero_le
  have hGeq : ∀ x y : Vec d, G (x, y) = ENNReal.ofReal (|g x - g y| ^ p.toReal /
      euclideanNorm (x - y) ^ ((d : ℝ) + α * p.toReal)) := fun x y => by
    rw [hG]
    exact (ofReal_abs_rpow_div_eq (Real.sqrt_nonneg _) hP0.le).symm
  have hM := fractionalSeminormOn_rpow_eq (α := α) hP0 (cubeThickening U (3 * ε)) g
  simp only [← hGeq] at hM
  calc ENNReal.ofReal (1 - β) * ∫⁻ q, (farPairs (ε / 2)).indicator (fun q : Vec d × Vec d =>
        ‖g q.1 - g q.2‖ₑ ^ p.toReal *
          ENNReal.ofReal (euclideanNorm (q.1 - q.2) ^ (-((d : ℝ) + β * p.toReal)))) q
          ∂((volume.restrict U).prod (volume.restrict U))
      ≤ ENNReal.ofReal (1 - β) * ∫⁻ x in U, ∫⁻ y in U, ENNReal.ofReal
          ((ε / 2) ^ (-((β - α) * p.toReal))) * G (x, y) :=
        enn_mul_le_left ((lintegral_prod_le _).trans
          (lintegral_mono fun x => lintegral_mono fun y => hpt (x, y))) _
    _ = ENNReal.ofReal (1 - β) * (ENNReal.ofReal ((ε / 2) ^ (-((β - α) * p.toReal))) *
          ∫⁻ x in U, ∫⁻ y in U, G (x, y)) := by
        simp only [lintegral_const_mul' _ _ hθ]
    _ ≤ ENNReal.ofReal (1 - β) * (ENNReal.ofReal ((ε / 2) ^ (-((β - α) * p.toReal))) *
          ∫⁻ x in cubeThickening U (3 * ε), ∫⁻ y in cubeThickening U (3 * ε), G (x, y)) :=
        enn_mul_le_left (enn_mul_le_left ((lintegral_mono fun x =>
          lintegral_mono_set hUV).trans (lintegral_mono_set hUV)) _) _
    _ = ENNReal.ofReal ((ε / 2) ^ (-((β - α) * p.toReal))) * (ENNReal.ofReal (1 - β) *
          ∫⁻ x in cubeThickening U (3 * ε), ∫⁻ y in cubeThickening U (3 * ε), G (x, y)) := by
        ring
    _ ≤ ENNReal.ofReal ((ε / 2) ^ (-((β - α) * p.toReal))) * (ENNReal.ofReal (1 - α) *
          ∫⁻ x in cubeThickening U (3 * ε), ∫⁻ y in cubeThickening U (3 * ε), G (x, y)) := by
        exact enn_mul_le_left (enn_mul_le_right (ENNReal.ofReal_le_ofReal (by linarith)) _) _
    _ = ENNReal.ofReal ((ε / 2) ^ (-((β - α) * p.toReal))) *
          fractionalSeminormOn α p (cubeThickening U (3 * ε)) g ^ p.toReal := by rw [hM]
    _ = _ := by rw [far_const_two_eq hε]

/-- Combination of the three terms. -/
private theorem far_combine {M a b : ℝ≥0∞} {cr C1 C2 E β : ℝ} (hcr : 0 ≤ cr) (hC1 : 0 ≤ C1)
    (hC2 : 0 ≤ C2) (hE : 0 ≤ E) (hβ0 : 0 ≤ β) (ha : a ≤ ENNReal.ofReal (C1 * E) * M)
    (hb : ENNReal.ofReal (1 - β) * b ≤ ENNReal.ofReal (C2 * E) * M) :
    ENNReal.ofReal (1 - β) * (ENNReal.ofReal cr * (ENNReal.ofReal cr * (a + b) + a)) ≤
      ENNReal.ofReal ((cr * cr * C1 + cr * cr * C2 + cr * C1) * E) * M := by
  have ha' : ENNReal.ofReal (1 - β) * a ≤ ENNReal.ofReal (C1 * E) * M :=
    ((enn_mul_le_right (ENNReal.ofReal_le_one.2 (by linarith)) a).trans (by rw [one_mul]; exact ha))
  have e1 : ENNReal.ofReal ((cr * cr * C1 + cr * cr * C2 + cr * C1) * E) =
      ENNReal.ofReal cr * ENNReal.ofReal cr * ENNReal.ofReal (C1 * E) +
        ENNReal.ofReal cr * ENNReal.ofReal cr * ENNReal.ofReal (C2 * E) +
        ENNReal.ofReal cr * ENNReal.ofReal (C1 * E) := by
    rw [show (cr * cr * C1 + cr * cr * C2 + cr * C1) * E =
      cr * (cr * (C1 * E)) + cr * (cr * (C2 * E)) + cr * (C1 * E) by ring,
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity)
        (by positivity)]
    simp only [ENNReal.ofReal_mul hcr]
    ring
  calc ENNReal.ofReal (1 - β) * (ENNReal.ofReal cr * (ENNReal.ofReal cr * (a + b) + a))
      = ENNReal.ofReal cr * (ENNReal.ofReal cr * (ENNReal.ofReal (1 - β) * a +
          ENNReal.ofReal (1 - β) * b)) + ENNReal.ofReal cr * (ENNReal.ofReal (1 - β) * a) := by
        ring
    _ ≤ ENNReal.ofReal cr * (ENNReal.ofReal cr * (ENNReal.ofReal (C1 * E) * M +
          ENNReal.ofReal (C2 * E) * M)) + ENNReal.ofReal cr * (ENNReal.ofReal (C1 * E) * M) := by
        exact add_le_add (enn_mul_le_left (enn_mul_le_left (add_le_add ha' hb) _) _)
          (enn_mul_le_left ha' _)
    _ = _ := by rw [e1]; ring

/-- **The far pairs, `p < ∞`**: `(1 - β)` times the integral over the pairs with `|x - y| ≥ ε/2` of
`|(ζ_ε ∗ g)(x) - (ζ_ε ∗ g)(y)|^p / |x - y|^{d + βp}` is at most `C ε^{p(α-β)} [g]_{W^{α,p}(U + 3ε □₀)}^p`. -/
theorem exists_lintegral_far_le {α β : ℝ} {p : ℝ≥0∞} (hd : 0 < d) (hp : 1 ≤ p) (hpt : p ≠ ⊤)
    (hα0 : 0 < α) (hαβ : α ≤ β) (hβ1 : β < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Set (Vec d)), IsOpen U → Bornology.IsBounded U → ∀ ε : ℝ, 0 < ε →
      ∀ g : Vec d → ℝ, MemLp g p (volume.restrict (cubeThickening U (3 * ε))) →
      ENNReal.ofReal (1 - β) * ∫⁻ q, (farPairs (ε / 2)).indicator (fun q : Vec d × Vec d =>
        ‖mollifierConv ε g q.1 - mollifierConv ε g q.2‖ₑ ^ p.toReal *
          ENNReal.ofReal (euclideanNorm (q.1 - q.2) ^ (-((d : ℝ) + β * p.toReal)))) q
          ∂((volume.restrict U).prod (volume.restrict U)) ≤
        ENNReal.ofReal (C * ε ^ (p.toReal * (α - β))) *
          fractionalSeminormOn α p (cubeThickening U (3 * ε)) g ^ p.toReal := by
  have hP : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hpt hp
  have hP0 : 0 < p.toReal := by linarith
  obtain ⟨C1, hC10, hC1⟩ := far_term_one hd hp hpt hα0 hαβ hβ1
  obtain ⟨C2, hC20, hC2⟩ := far_term_two (d := d) (p := p) hP0 hαβ
  obtain ⟨cr, hcr0, hcr⟩ : ∃ cr : ℝ, 0 < cr ∧
      (2 : ℝ≥0∞) ^ (p.toReal - 1) = ENNReal.ofReal cr :=
    ⟨(2 : ℝ) ^ (p.toReal - 1), by positivity, by
      rw [← ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat]⟩
  refine ⟨cr * cr * C1 + cr * cr * C2 + cr * C1, by positivity, ?_⟩
  intro U hU hUb ε hε g hg
  have hUV : U ⊆ cubeThickening U (3 * ε) := subset_cubeThickening (by positivity)
  have hgm : AEStronglyMeasurable g (volume.restrict U) :=
    hg.aestronglyMeasurable.mono_measure (Measure.restrict_mono hUV le_rfl)
  have hmu := aestronglyMeasurable_sub_mollifierConv hU hUb hε hp hg
  set F : Vec d × Vec d → ℝ≥0∞ := (farPairs (ε / 2)).indicator (fun q : Vec d × Vec d =>
    ‖mollifierConv ε g q.1 - mollifierConv ε g q.2‖ₑ ^ p.toReal *
      ENNReal.ofReal (euclideanNorm (q.1 - q.2) ^ (-((d : ℝ) + β * p.toReal)))) 
  set Φ1 : Vec d × Vec d → ℝ≥0∞ := (farPairs (ε / 2)).indicator (fun q : Vec d × Vec d =>
    ‖g q.1 - mollifierConv ε g q.1‖ₑ ^ p.toReal *
      ENNReal.ofReal (euclideanNorm (q.1 - q.2) ^ (-((d : ℝ) + β * p.toReal)))) with hΦ1
  set Φ2 : Vec d × Vec d → ℝ≥0∞ := (farPairs (ε / 2)).indicator (fun q : Vec d × Vec d =>
    ‖g q.1 - g q.2‖ₑ ^ p.toReal *
      ENNReal.ofReal (euclideanNorm (q.1 - q.2) ^ (-((d : ℝ) + β * p.toReal)))) 
  set Φ3 : Vec d × Vec d → ℝ≥0∞ := (farPairs (ε / 2)).indicator (fun q : Vec d × Vec d =>
    ‖g q.2 - mollifierConv ε g q.2‖ₑ ^ p.toReal *
      ENNReal.ofReal (euclideanNorm (q.1 - q.2) ^ (-((d : ℝ) + β * p.toReal)))) with hΦ3
  have hpt' : ∀ q, F q ≤ ENNReal.ofReal cr * (ENNReal.ofReal cr * (Φ1 q + Φ2 q) + Φ3 q) := by
    intro q
    rw [← hcr]
    exact far_integrand_le hP (ε / 2) _ g (mollifierConv ε g) q
  have hΦ3m : AEMeasurable Φ3 ((volume.restrict U).prod (volume.restrict U)) := by
    have h1 : AEStronglyMeasurable (fun q : Vec d × Vec d => g q.2 - mollifierConv ε g q.2)
        ((volume.restrict U).prod (volume.restrict U)) := hmu.comp_snd
    exact (((measurable_enorm.comp_aemeasurable h1.aemeasurable).pow_const _).mul
      (measurable_ofReal_euclideanNorm_rpow _).aemeasurable).indicator
      (measurableSet_farPairs _)
  have hΦ2m : AEMeasurable Φ2 ((volume.restrict U).prod (volume.restrict U)) := by
    have h1 : AEStronglyMeasurable (fun q : Vec d × Vec d => g q.1 - g q.2)
        ((volume.restrict U).prod (volume.restrict U)) := hgm.comp_fst.sub hgm.comp_snd
    exact (((measurable_enorm.comp_aemeasurable h1.aemeasurable).pow_const _).mul
      (measurable_ofReal_euclideanNorm_rpow _).aemeasurable).indicator
      (measurableSet_farPairs _)
  have h3eq : ∫⁻ q, Φ3 q ∂((volume.restrict U).prod (volume.restrict U)) =
      ∫⁻ q, Φ1 q ∂((volume.restrict U).prod (volume.restrict U)) := by
    rw [← lintegral_prod_swap Φ1 (μ := volume.restrict U) (ν := volume.restrict U)]
    refine lintegral_congr fun q => ?_
    simp only [hΦ1, hΦ3, Set.indicator, farPairs, Set.mem_ofPred_eq, Prod.fst_swap, Prod.snd_swap,
      euclideanNorm_sub_swap q.2 q.1]
  have hT1 : ∫⁻ q, Φ1 q ∂((volume.restrict U).prod (volume.restrict U)) ≤
      ENNReal.ofReal (C1 * ε ^ (p.toReal * (α - β))) *
        fractionalSeminormOn α p (cubeThickening U (3 * ε)) g ^ p.toReal :=
    hC1 U hU hUb ε hε g hg
  have hT2 : ENNReal.ofReal (1 - β) * ∫⁻ q, Φ2 q ∂((volume.restrict U).prod (volume.restrict U)) ≤
      ENNReal.ofReal (C2 * ε ^ (p.toReal * (α - β))) *
        fractionalSeminormOn α p (cubeThickening U (3 * ε)) g ^ p.toReal :=
    hC2 U ε hε g
  have hsplit : ∫⁻ q, ENNReal.ofReal cr * (ENNReal.ofReal cr * (Φ1 q + Φ2 q) + Φ3 q)
        ∂((volume.restrict U).prod (volume.restrict U)) =
      ENNReal.ofReal cr * (ENNReal.ofReal cr * (∫⁻ q, Φ1 q ∂((volume.restrict U).prod
        (volume.restrict U)) + ∫⁻ q, Φ2 q ∂((volume.restrict U).prod (volume.restrict U))) +
        ∫⁻ q, Φ3 q ∂((volume.restrict U).prod (volume.restrict U))) := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_right' _ hΦ3m,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_right' _ hΦ2m]
  calc ENNReal.ofReal (1 - β) * ∫⁻ q, F q ∂((volume.restrict U).prod (volume.restrict U))
      ≤ ENNReal.ofReal (1 - β) * ∫⁻ q, ENNReal.ofReal cr * (ENNReal.ofReal cr * (Φ1 q + Φ2 q) +
          Φ3 q) ∂((volume.restrict U).prod (volume.restrict U)) :=
        enn_mul_le_left (lintegral_mono hpt') _
    _ = ENNReal.ofReal (1 - β) * (ENNReal.ofReal cr * (ENNReal.ofReal cr *
          (∫⁻ q, Φ1 q ∂((volume.restrict U).prod (volume.restrict U)) +
            ∫⁻ q, Φ2 q ∂((volume.restrict U).prod (volume.restrict U))) +
          ∫⁻ q, Φ1 q ∂((volume.restrict U).prod (volume.restrict U)))) := by
        rw [hsplit, h3eq]
    _ ≤ _ := far_combine (E := ε ^ (p.toReal * (α - β))) hcr0.le hC10.le hC20.le
          (Real.rpow_nonneg hε.le _) (hα0.le.trans hαβ) hT1 hT2

/-! ## Assembly for `p < ∞` -/

/-- **(6.32) for `0 < α ≤ β < 1`, `p < ∞`**:
`[ζ_ε ∗ g]_{W^{β,p}(U)} ≤ C ε^{α-β} [g]_{W^{α,p}(U + 3ε □₀)}`. -/
theorem exists_fractionalSeminormOn_le_of_ne_top {α β : ℝ} {p : ℝ≥0∞} (hd : 0 < d) (hp : 1 ≤ p)
    (hpt : p ≠ ⊤) (hα0 : 0 < α) (hαβ : α ≤ β) (hβ1 : β < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Set (Vec d)), IsOpen U → Bornology.IsBounded U → ∀ ε : ℝ, 0 < ε →
      ∀ g : Vec d → ℝ, MemLp g p (volume.restrict (cubeThickening U (3 * ε))) →
      fractionalSeminormOn β p U (mollifierConv ε g) ≤
        ENNReal.ofReal (C * ε ^ (α - β)) *
          fractionalSeminormOn α p (cubeThickening U (3 * ε)) g := by
  have hP : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hpt hp
  have hP0 : 0 < p.toReal := by linarith
  obtain ⟨Cn, hCn, hnear⟩ := exists_lintegral_near_le hd hp hpt hα0 hαβ hβ1
  obtain ⟨Cf, hCf, hfar⟩ := exists_lintegral_far_le hd hp hpt hα0 hαβ hβ1
  have hS : 0 < Cn + Cf := add_pos hCn hCf
  refine ⟨(Cn + Cf) ^ (1 / p.toReal), by positivity, ?_⟩
  intro U hU hUb ε hε g hg
  have hUV : U ⊆ cubeThickening U (3 * ε) := subset_cubeThickening (by positivity)
  have hgm : AEStronglyMeasurable g (volume.restrict U) :=
    hg.aestronglyMeasurable.mono_measure (Measure.restrict_mono hUV le_rfl)
  have hmu := aestronglyMeasurable_sub_mollifierConv hU hUb hε hp hg
  have hh : AEStronglyMeasurable (mollifierConv ε g) (volume.restrict U) :=
    (hgm.sub hmu).congr (Filter.Eventually.of_forall fun x => by simp)
  set f : Vec d × Vec d → ℝ≥0∞ := fun q => ‖mollifierConv ε g q.1 - mollifierConv ε g q.2‖ₑ ^
    p.toReal * ENNReal.ofReal (euclideanNorm (q.1 - q.2) ^ (-((d : ℝ) + β * p.toReal))) with hf
  set N : Vec d × Vec d → ℝ≥0∞ :=
    {q : Vec d × Vec d | euclideanNorm (q.1 - q.2) < ε / 2}.indicator f with hN
  set F : Vec d × Vec d → ℝ≥0∞ := (farPairs (ε / 2)).indicator f with hF
  have hfm : AEMeasurable f ((volume.restrict U).prod (volume.restrict U)) := by
    have h1 : AEStronglyMeasurable (fun q : Vec d × Vec d => mollifierConv ε g q.1 -
        mollifierConv ε g q.2) ((volume.restrict U).prod (volume.restrict U)) :=
      hh.comp_fst.sub hh.comp_snd
    exact ((measurable_enorm.comp_aemeasurable h1.aemeasurable).pow_const _).mul
      (measurable_ofReal_euclideanNorm_rpow _).aemeasurable
  have hNm : AEMeasurable N ((volume.restrict U).prod (volume.restrict U)) :=
    hfm.indicator (measurableSet_lt (measurable_euclideanNorm_vec.comp
      (measurable_fst.sub measurable_snd)) measurable_const)
  have hNF : ∀ q, f q = N q + F q := by
    intro q
    by_cases hr : euclideanNorm (q.1 - q.2) < ε / 2
    · have e1 : N q = f q := Set.indicator_of_mem
        (show q ∈ {q : Vec d × Vec d | euclideanNorm (q.1 - q.2) < ε / 2} from hr) f
      have e2 : F q = 0 := Set.indicator_of_notMem
        (show q ∉ farPairs (ε / 2) from not_le.2 hr) f
      rw [e1, e2, add_zero]
    · have e1 : N q = 0 := Set.indicator_of_notMem
        (show q ∉ {q : Vec d × Vec d | euclideanNorm (q.1 - q.2) < ε / 2} from hr) f
      have e2 : F q = f q := Set.indicator_of_mem (show q ∈ farPairs (ε / 2) from not_lt.1 hr) f
      rw [e1, e2, zero_add]
  have hn : ∫⁻ x in U, ∫⁻ y in U, N (x, y) ≤
      ENNReal.ofReal (Cn * ε ^ (p.toReal * (α - β))) *
        fractionalSeminormOn α p (cubeThickening U (3 * ε)) g ^ p.toReal :=
    hnear U hU hUb ε hε g hg
  have hfa : ENNReal.ofReal (1 - β) * ∫⁻ q, F q ∂((volume.restrict U).prod (volume.restrict U)) ≤
      ENNReal.ofReal (Cf * ε ^ (p.toReal * (α - β))) *
        fractionalSeminormOn α p (cubeThickening U (3 * ε)) g ^ p.toReal :=
    hfar U hU hUb ε hε g hg
  have key : fractionalSeminormOn β p U (mollifierConv ε g) ^ p.toReal ≤
      ENNReal.ofReal ((Cn + Cf) * ε ^ (p.toReal * (α - β))) *
        fractionalSeminormOn α p (cubeThickening U (3 * ε)) g ^ p.toReal := by
    rw [fractionalSeminormOn_rpow_eq hP0]
    have e1 : ∫⁻ x in U, ∫⁻ y in U, ENNReal.ofReal (|mollifierConv ε g x - mollifierConv ε g y| ^
        p.toReal / euclideanNorm (x - y) ^ ((d : ℝ) + β * p.toReal)) =
        ∫⁻ x in U, ∫⁻ y in U, f (x, y) :=
      lintegral_congr fun x => lintegral_congr fun y =>
        ofReal_abs_rpow_div_eq (Real.sqrt_nonneg _) hP0.le
    rw [e1, ← lintegral_prod f hfm, lintegral_congr hNF, lintegral_add_left' hNm, mul_add]
    calc _ ≤ ENNReal.ofReal (Cn * ε ^ (p.toReal * (α - β))) *
            fractionalSeminormOn α p (cubeThickening U (3 * ε)) g ^ p.toReal +
          ENNReal.ofReal (Cf * ε ^ (p.toReal * (α - β))) *
            fractionalSeminormOn α p (cubeThickening U (3 * ε)) g ^ p.toReal :=
          add_le_add ((enn_mul_le_right (ENNReal.ofReal_le_one.2 (by linarith)) _).trans
            (by rw [one_mul]; exact (lintegral_prod_le N).trans hn)) hfa
      _ = _ := by
          rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity), add_mul]
  rw [← ENNReal.rpow_le_rpow_iff hP0, ENNReal.mul_rpow_of_nonneg _ _ hP0.le,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) hP0.le]
  have hreal : ((Cn + Cf) ^ (1 / p.toReal) * ε ^ (α - β)) ^ p.toReal =
      (Cn + Cf) * ε ^ (p.toReal * (α - β)) := by
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hS.le,
      one_div_mul_cancel hP0.ne', Real.rpow_one, ← Real.rpow_mul hε.le, mul_comm (α - β)]
  rw [hreal]
  exact key

end QSH
