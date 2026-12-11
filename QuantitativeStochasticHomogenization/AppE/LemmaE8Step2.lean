import QuantitativeStochasticHomogenization.AppE.LemmaE8Region

/-!
# Appendix E: Lemma E.8, Step 2 — the bound (E.30)

Armstrong–Kuusi–Mourrat, proof of Lemma E.8, Step 2 (AKM.txt 30677-30690): "By (E.35) and the
pointwise convergence, we obtain (E.36) ... Replacing α with α' := ½(α + Λ⁻¹) above, we can find a
small enough ε(α, Λ) > 0 such that ‖u‖_{L²((t−εt,t)×B_{(εt)^{1/2}})} ⩽ C t^{-d/2} exp(−α|x−y|²/4t).
Now, the L^∞–L² estimate provided by Proposition E.3 implies (E.30)."

FORM (forced by `propositionE3_balls_statement`): the print applies the interior
L∞–L² estimate of E.3 to the limit u (ψ = cutoff·u); the Lean ball form admits only smooth data
supported in the ball, so the same estimate is applied to u_δ (data vanishing on Q_2r), uniformly
in δ² ≤ ηt, and passed to the pointwise limit.
The ingredients are the printed ones: Proposition E.3 on `Q_r` and (E.35) with `α'` on `Q_{2r}`,
`r = (ηt)^{1/2}`, with the printed convexity `|z|² ⩾ (1 − η')|x|² − |x − z|²/η'·(1 − η')`
(`uDelta_E30`), then the pointwise limit (`E30_limit`).
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

noncomputable section

namespace QSH

namespace E8

variable {d : ℕ}

/-- **Convexity** (AKM.txt 30710-30713): if `X ⩽ p + q` (all `⩾ 0`) and `0 < a < 1`, then
`a X² ⩽ p² + a/(1 − a) q²`. -/
theorem sq_le_convex {p q X a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hX : 0 ≤ X) (h : X ≤ p + q) :
    a * X ^ 2 ≤ p ^ 2 + a / (1 - a) * q ^ 2 := by
  have hb : 0 < 1 - a := by linarith
  have h1 : X ^ 2 ≤ (p + q) ^ 2 := pow_le_pow_left₀ hX h 2
  have h2 : p ^ 2 + a / (1 - a) * q ^ 2 - a * (p + q) ^ 2 =
      ((1 - a) * p - a * q) ^ 2 / (1 - a) := by
    field_simp
    ring
  have h3 : 0 ≤ ((1 - a) * p - a * q) ^ 2 / (1 - a) := by positivity
  nlinarith

/-- `|B_r(x)| = rᵈ |B_1|`. -/
theorem volume_ball_eq_pow (x : Vec d) {r : ℝ} (hr : 0 < r) :
    volume (ball x r) = ENNReal.ofReal (r ^ d) * volume (ball (0 : Vec d) 1) := by
  rw [ball_eq_euclideanBall x hr, PDE.volume_euclideanBall_eq_unit_mul_of_pos x hr,
    ← ball_eq_euclideanBall (0 : Vec d) one_pos]

/-- **The exponent of the weight on `Q_{2r}(t', x)`**: for `|x − y| < 2r`, `r² = ηt`,
`t/2 ⩽ σ ⩽ (1 + 3η/2)t`, `α'(1 − η') ⩾ (1 + 3η/2)α`, we have
`α'|y|²/(2σ) ⩾ α|x|²/(2t) − 4α'η/η'`. -/
theorem exponent_ge {α α' η η' t σ : ℝ} (hα : 0 < α) (hα' : 0 < α') (hη : 0 < η)
    (hη'0 : 0 < η') (hη'1 : η' < 1) (hcomp : (1 + 3 * η / 2) * α ≤ α' * (1 - η'))
    (ht : 0 < t) (hσ1 : t / 2 ≤ σ) (hσ2 : σ ≤ (1 + 3 * η / 2) * t) {x y : Vec d}
    (hxy : euclideanSq (x - y) ≤ 4 * (η * t)) :
    α * euclideanSq x / (2 * t) - 4 * α' * η / η' ≤ α' * euclideanSq y / (2 * σ) := by
  have hσ : 0 < σ := by linarith
  -- convexity with `a = 1 - η'`
  have hX : euclideanNorm x ≤ euclideanNorm y + euclideanNorm (x - y) := by
    have h := euclideanNorm_add_le y (x - y)
    rwa [add_sub_cancel] at h
  have hc := sq_le_convex (a := 1 - η') (X := euclideanNorm x) (by linarith) (by linarith)
    (Real.sqrt_nonneg _) hX
  have hsq : ∀ v : Vec d, euclideanNorm v ^ 2 = euclideanSq v :=
    fun v => Real.sq_sqrt (euclideanSq_nonneg' v)
  rw [hsq, hsq, hsq, show 1 - (1 - η') = η' by ring] at hc
  -- `|y|² ⩾ (1 − η')|x|² − (1 − η')/η' |x − y|² ⩾ (1 − η')|x|² − 4ηt/η'`
  have hy : (1 - η') * euclideanSq x - 4 * (η * t) / η' ≤ euclideanSq y := by
    have h1 : (1 - η') / η' * euclideanSq (x - y) ≤ 4 * (η * t) / η' := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hη'0]
      have := euclideanSq_nonneg' (x - y)
      nlinarith
    linarith
  have hx0 := euclideanSq_nonneg' x
  -- the two terms
  have hA : α * euclideanSq x / (2 * t) ≤ α' * ((1 - η') * euclideanSq x) / (2 * σ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : α * (2 * σ) ≤ α' * (1 - η') * (2 * t) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h1 hx0]
  have hB : α' * (4 * (η * t) / η') / (2 * σ) ≤ 4 * α' * η / η' := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : 4 * (η * t) / η' ≤ 4 * η / η' * (2 * σ) := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hη'0]
      nlinarith
    calc α' * (4 * (η * t) / η') ≤ α' * (4 * η / η' * (2 * σ)) :=
          mul_le_mul_of_nonneg_left h1 hα'.le
      _ = 4 * α' * η / η' * (2 * σ) := by ring
  have hC : α' * ((1 - η') * euclideanSq x) / (2 * σ) - α' * (4 * (η * t) / η') / (2 * σ) ≤
      α' * euclideanSq y / (2 * σ) := by
    rw [← sub_div, div_le_div_iff_of_pos_right (by positivity)]
    nlinarith
  linarith

/-- **Slices on `B_{2r}(x)` in the setting of (E.30)** (from (E.35) with `α'`): for
`t/2 ⩽ τ ⩽ (1 + η/2)t`, `δ² ⩽ ηt`, `r² = ηt`,
`∫_{B_{2r}(x)} u(τ, ·)² ⩽ (2C')² e^{4α'η/η'} (t/2)^{-d/2} e^{-α|x|²/(2t)}`. -/
theorem slice_le_E30 {δ α α' C' η η' t τ r : ℝ} (hα : 0 < α) (hα' : 0 < α') (hη : 0 < η)
    (hη'0 : 0 < η') (hη'1 : η' < 1) (hcomp : (1 + 3 * η / 2) * α ≤ α' * (1 - η'))
    (ht : 0 < t) (hτ1 : t / 2 ≤ τ) (hτ2 : τ ≤ (1 + η / 2) * t) (hδt : δ ^ 2 ≤ η * t)
    (hr2 : r ^ 2 = η * t) {u : Vec d × ℝ → ℝ} {x : Vec d}
    (hE : eLpNorm (fun y => u (y, τ) * greenWeight d α' δ τ y) 2
        (volume.restrict (ball x (2 * r))) ≤
      ENNReal.ofReal (C' * 2 * (τ + δ ^ 2) ^ ((d : ℝ) / 4))) :
    ∫⁻ y in ball x (2 * r), ENNReal.ofReal (u (y, τ) ^ 2) ≤
      ENNReal.ofReal ((C' * 2) ^ 2 * Real.exp (4 * α' * η / η') * (t / 2) ^ (-(d : ℝ) / 2) *
        Real.exp (-(α * euclideanSq x / (2 * t)))) := by
  set σ : ℝ := τ + δ ^ 2 with hσdef
  have hσ1 : t / 2 ≤ σ := by nlinarith
  have hσ2 : σ ≤ (1 + 3 * η / 2) * t := by nlinarith
  have hσ : 0 < σ := by linarith
  set K₀ : ℝ := 4 * α' * η / η'
  set A : ℝ := α * euclideanSq x / (2 * t)
  set c : ℝ := σ ^ ((d : ℝ) / 2) * σ ^ ((d : ℝ) / 2) * Real.exp (A - K₀) with hcdef
  have hc : 0 < c := by positivity
  have hw : ∀ y ∈ ball x (2 * r), c ≤ greenWeight d α' δ τ y ^ 2 := by
    intro y hy
    have hy' : euclideanNorm (y - x) < 2 * r := hy
    have hxy : euclideanSq (x - y) ≤ 4 * (η * t) := by
      rw [HolderRep.euclideanNorm_sub_comm] at hy'
      have h := pow_le_pow_left₀ (Real.sqrt_nonneg _ : 0 ≤ euclideanNorm (x - y)) hy'.le 2
      rw [Real.sq_sqrt (euclideanSq_nonneg' _)] at h
      nlinarith
    have hexp := exponent_ge hα hα' hη hη'0 hη'1 hcomp ht hσ1 hσ2 hxy
    unfold greenWeight
    rw [mul_pow, sq, sq (Real.exp _), ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have h2 : α' * euclideanSq y / (4 * σ) + α' * euclideanSq y / (4 * σ) =
        α' * euclideanSq y / (2 * σ) := by field_simp; ring
    rw [h2]
    linarith
  have hpt : ∀ y ∈ ball x (2 * r), ENNReal.ofReal (u (y, τ) ^ 2) ≤
      ENNReal.ofReal c⁻¹ * ENNReal.ofReal ((u (y, τ) * greenWeight d α' δ τ y) ^ 2) := by
    intro y hy
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc u (y, τ) ^ 2 = c⁻¹ * (u (y, τ) ^ 2 * c) := by field_simp
      _ ≤ c⁻¹ * (u (y, τ) ^ 2 * greenWeight d α' δ τ y ^ 2) := by gcongr; exact hw y hy
      _ = c⁻¹ * (u (y, τ) * greenWeight d α' δ τ y) ^ 2 := by ring
  have hgm := aestronglyMeasurable_of_eLpNorm_ne_top (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hE)
  calc ∫⁻ y in ball x (2 * r), ENNReal.ofReal (u (y, τ) ^ 2)
      ≤ ∫⁻ y in ball x (2 * r), ENNReal.ofReal c⁻¹ *
          ENNReal.ofReal ((u (y, τ) * greenWeight d α' δ τ y) ^ 2) :=
        setLIntegral_mono' (isOpen_ball' x _).measurableSet hpt
    _ = ENNReal.ofReal c⁻¹ *
          eLpNorm (fun y => u (y, τ) * greenWeight d α' δ τ y) 2
            (volume.restrict (ball x (2 * r))) ^ 2 := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_ofReal_sq_eq _ hgm]
    _ ≤ ENNReal.ofReal c⁻¹ * ENNReal.ofReal (C' * 2 * σ ^ ((d : ℝ) / 4)) ^ 2 := by gcongr
    _ ≤ _ := by
        by_cases hC : 0 ≤ C' * 2 * σ ^ ((d : ℝ) / 4)
        · rw [← ENNReal.ofReal_pow hC, ← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          have h1 : (σ ^ ((d : ℝ) / 4)) ^ 2 = σ ^ ((d : ℝ) / 2) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hσ.le]; norm_num; ring_nf
          have hσd : 0 < σ ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hσ _
          have h3 : (σ ^ ((d : ℝ) / 2))⁻¹ ≤ (t / 2) ^ (-(d : ℝ) / 2) := by
            rw [neg_div, Real.rpow_neg (by positivity)]
            exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) hσ1 (by positivity))
          have heA : 0 < Real.exp A := Real.exp_pos _
          have heK : 0 < Real.exp K₀ := Real.exp_pos _
          have hL : c⁻¹ * (C' * 2 * σ ^ ((d : ℝ) / 4)) ^ 2 =
              (C' * 2) ^ 2 * Real.exp K₀ * (Real.exp A)⁻¹ * (σ ^ ((d : ℝ) / 2))⁻¹ := by
            rw [mul_pow, h1, hcdef, Real.exp_sub]
            field_simp
          rw [hL, Real.exp_neg]
          calc (C' * 2) ^ 2 * Real.exp K₀ * (Real.exp A)⁻¹ * (σ ^ ((d : ℝ) / 2))⁻¹
              ≤ (C' * 2) ^ 2 * Real.exp K₀ * (Real.exp A)⁻¹ * (t / 2) ^ (-(d : ℝ) / 2) := by
                gcongr
            _ = _ := by ring
        · rw [ENNReal.ofReal_of_nonpos (not_le.1 hC).le]
          simp

/-- **(E.30) for `u_δ`, uniformly in `δ² ⩽ ηt`** (AKM.txt 30681-30690; difference of form, see the
module docstring): `|u_δ(t, x)| ⩽ K t^{-d/2} exp(−α|x|²/(4t))` for the continuous representative, with
`K, η` depending on `d, Λ, α, α'` and the constants of Proposition E.3 and (E.35) only. -/
theorem uDelta_E30 {Λ γ₃ CE : ℝ} (hγ₃ : 0 < γ₃) (hC : propositionE3_balls_inner d Λ γ₃ CE)
    {α α' C' : ℝ} (hα : 0 < α) (hαα' : α < α') :
    ∃ η : ℝ, 0 < η ∧ ∃ K : ℝ, ∀ δ (hδ : 0 < δ), δ < 1 → ∀ (a : CoefficientField d Λ)
      (u : PDE.ParH1Function (ball (0 : Vec d) (1 / δ)) (Ici 0)), IsUDelta Λ α' C' hδ a u →
      ∀ (x : Vec d) (t : ℝ), 0 < t → δ ^ 2 ≤ η * t →
        euclideanNorm x + 2 * Real.sqrt (η * t) < 1 / δ → Real.sqrt (η * t) ≤ 1 / δ →
        |HolderRep.holderRep u.toFun (x, t)| ≤
          K * t ^ (-(d : ℝ) / 2) * Real.exp (-(α * euclideanSq x / (4 * t))) := by
  have hα' : 0 < α' := hα.trans hαα'
  set η' : ℝ := (α' - α) / (2 * α') with hη'def
  have hη'0 : 0 < η' := div_pos (by linarith) (by positivity)
  have hη'1 : η' < 1 := by rw [hη'def, div_lt_one (by positivity)]; linarith
  set η : ℝ := min (1 / 8) ((α' - α) / (4 * α)) with hηdef
  have hη : 0 < η := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
  have hη8 : η ≤ 1 / 8 := min_le_left _ _
  have hcomp : (1 + 3 * η / 2) * α ≤ α' * (1 - η') := by
    have h1 : η * α ≤ (α' - α) / 4 := by
      have h := mul_le_mul_of_nonneg_right (min_le_right (1 / 8) ((α' - α) / (4 * α))) hα.le
      rwa [div_mul_eq_mul_div, mul_div_mul_right _ _ hα.ne'] at h
    have h2 : α' * (1 - η') = (α + α') / 2 := by rw [hη'def]; field_simp; ring
    rw [h2]
    nlinarith
  set K₀ : ℝ := 4 * α' * η / η'
  set v₁ : ℝ := (volume (ball (0 : Vec d) 1)).toReal
  have hv₁ : 0 < v₁ := ENNReal.toReal_pos (volume_ball_ne_zero' one_pos)
    (volume_ball_zero_lt_top _).ne
  set Kc : ℝ := (max CE 0) ^ 2 * ((C' * 2) ^ 2 * Real.exp K₀ * 2 ^ ((d : ℝ) / 2)) /
    ((4 * η) ^ ((d : ℝ) / 2) * v₁) with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  refine ⟨η, hη, Real.sqrt Kc, ?_⟩
  intro δ hδ hδ1 a u hU x t ht hδt hxr hrδ
  obtain ⟨hu, hH01, hinit, hE⟩ := hU
  set r : ℝ := Real.sqrt (η * t) with hrdef
  have hr : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hr2 : r ^ 2 = η * t := Real.sq_sqrt (by positivity)
  have hηt : η * t ≤ t / 8 := by nlinarith
  have h4 : (2 * r) ^ 2 = 4 * (η * t) := by rw [mul_pow, hr2]; ring
  have hrsq : 0 < r ^ 2 := by positivity
  have hηt0 : 0 < η * t := by positivity
  set t' : ℝ := t + r ^ 2 / 2 with ht'
  set s : ℝ := t / 2 with hsdef
  have hs : 0 < s := by positivity
  have hst : s ≤ t' - 4 * r ^ 2 := by simp only [hsdef, ht']; linarith
  have hball : ball x (2 * r) ⊆ ball (0 : Vec d) (1 / δ) := fun y hy => by
    have hy' : euclideanNorm (y - x) < 2 * r := hy
    show euclideanNorm (y - 0) < 1 / δ
    rw [sub_zero]
    have h := euclideanNorm_add_le (y - x) x
    rw [sub_add_cancel] at h
    linarith
  have hxc : x ∈ ball x r := by
    show euclideanNorm (x - x) < r
    rw [sub_self, euclideanNorm_eq_norm_toLp]
    simpa using hr
  have hx : x ∈ ball (0 : Vec d) (1 / δ) := hball (by
    show euclideanNorm (x - x) < 2 * r
    rw [sub_self, euclideanNorm_eq_norm_toLp]
    simpa using (by positivity : (0 : ℝ) < 2 * r))
  have hb := uDelta_E3_bound hC δ hδ hδ1 a u hu hH01 hinit s hs x hx t' r hr hrδ hst
  set D := ball (0 : Vec d) (1 / δ) ×ˢ Ioo 0 (t' + 4 * r ^ 2) with hD
  have hBig : backwardCylinder x t' (2 * r) ⊆ D := by
    rintro ⟨y, τ⟩ ⟨hy, hτ⟩
    refine ⟨hball hy, ?_, ?_⟩
    · have := hτ.1
      simp only [ht'] at this ⊢
      linarith [h4, hr2, hηt, hrsq, hηt0]
    · have := hτ.2
      linarith [h4, hr2, hηt, hrsq, hηt0]
  rw [inter_eq_left.2 hBig] at hb
  set W := backwardCylinder x t' r ∩ D with hW
  have hWo : IsOpen W :=
    ((isOpen_ball' x r).prod isOpen_Ioo).inter ((isOpen_ball' 0 _).prod isOpen_Ioo)
  have hzW : (x, t) ∈ W := ⟨⟨hxc, by simp only [ht']; linarith [h4, hr2, hηt, hrsq, hηt0],
      by simp only [ht']; linarith [h4, hr2, hηt, hrsq, hηt0]⟩,
    hx, ht, by simp only [ht']; linarith [h4, hr2, hηt, hrsq, hηt0]⟩
  have hWt : volume W ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono (inter_subset_right : W ⊆ D))
    rw [hD, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
    exact ENNReal.mul_ne_top (volume_ball_zero_lt_top _).ne ENNReal.ofReal_ne_top
  have : IsFiniteMeasure (volume.restrict W) := isFiniteMeasure_restrict.2 hWt
  have hWsub : W ⊆ ball (0 : Vec d) (1 / δ) ×ˢ Ici 0 :=
    inter_subset_right.trans (prod_mono subset_rfl fun τ hτ => mem_Ici.2 hτ.1.le)
  have hWi : IntegrableOn u.toFun W :=
    (u.memL2.mono_measure (Measure.restrict_mono hWsub le_rfl)).integrable one_le_two
  -- the mean `L²` norm on `Q_{2r}`
  set Kτ : ℝ := (C' * 2) ^ 2 * Real.exp K₀ * (t / 2) ^ (-(d : ℝ) / 2) *
    Real.exp (-(α * euclideanSq x / (2 * t))) with hKτ
  have hKτ0 : 0 ≤ Kτ := by positivity
  have hS0 : volume (ball x (2 * r)) ≠ 0 := by
    rw [volume_ball_center x (by positivity)]; exact volume_ball_ne_zero' (by positivity)
  have hSt : volume (ball x (2 * r)) ≠ ⊤ := by
    rw [volume_ball_center x (by positivity)]; exact (volume_ball_zero_lt_top _).ne
  have hab : t' - (2 * r) ^ 2 < t' := by linarith [h4, hr2, hηt, hrsq, hηt0]
  have hm2 : AEStronglyMeasurable u.toFun
      (volume.restrict (ball x (2 * r) ×ˢ Ioo (t' - (2 * r) ^ 2) t')) :=
    u.memL2.aestronglyMeasurable.mono_measure (Measure.restrict_mono
      (prod_mono hball fun τ hτ => mem_Ici.2 (by
        have := hτ.1
        simp only [ht'] at this
        linarith [h4, hr2, hηt, hrsq, hηt0])) le_rfl)
  have hsl : ∀ τ ∈ Ioo (t' - (2 * r) ^ 2) t',
      ∫⁻ y in ball x (2 * r), ENNReal.ofReal (u.toFun (y, τ) ^ 2) ≤ ENNReal.ofReal Kτ := by
    intro τ hτ
    have hτ1 : t / 2 ≤ τ := by
      have := hτ.1
      simp only [ht'] at this
      linarith [h4, hr2, hηt, hrsq, hηt0]
    have hτ2 : τ ≤ (1 + η / 2) * t := by
      have := hτ.2
      simp only [ht'] at this
      linarith [h4, hr2, hηt, hrsq, hηt0]
    have hτ0 : 0 < τ := by linarith
    exact slice_le_E30 hα hα' hη hη'0 hη'1 hcomp ht hτ1 hτ2 hδt hr2
      ((eLpNorm_mono_measure _ (Measure.restrict_mono hball le_rfl)).trans
        (le_add_self.trans (hE τ hτ0)))
  have hmean := mean_sq_le_of_slices hab hm2 hS0 hSt hsl
  set mean := spaceTimeMeanLpNorm (backwardCylinder x t' (2 * r)) 2 u.toFun with hmeandef
  have hmeant : mean ≠ ⊤ := by
    intro h
    have h' : mean ^ 2 = ⊤ := by rw [h]; simp
    have := hmean
    rw [show spaceTimeMeanLpNorm (ball x (2 * r) ×ˢ Ioo (t' - (2 * r) ^ 2) t') 2 u.toFun = mean
      from rfl, h'] at this
    exact (ENNReal.div_ne_top ENNReal.ofReal_ne_top hS0) (top_le_iff.1 this)
  have hBv : ENNReal.ofReal CE * mean ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hmeant
  obtain ⟨hs1, hs2⟩ := cyl_of_E3 hBv hr hb
  have hrep := HolderRep.abs_holderRep_le_essSupNorm hWo hWi (lt_min hγ₃ one_pos)
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hs2) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hs1)
    hzW
  have hrep2 : |HolderRep.holderRep u.toFun (x, t)| ≤ max CE 0 * mean.toReal := by
    refine hrep.trans ((ENNReal.toReal_le_of_le_ofReal ENNReal.toReal_nonneg hs1).trans ?_)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal']
  -- squares
  have hvol : (volume (ball x (2 * r))).toReal = (2 * r) ^ d * v₁ := by
    rw [volume_ball_eq_pow x (by positivity), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
  have hm2r : mean.toReal ^ 2 ≤ Kτ / ((2 * r) ^ d * v₁) := by
    have h := ENNReal.toReal_mono (ENNReal.div_ne_top ENNReal.ofReal_ne_top hS0) hmean
    rwa [ENNReal.toReal_pow, ENNReal.toReal_div, ENNReal.toReal_ofReal hKτ0, hvol] at h
  have hsq : |HolderRep.holderRep u.toFun (x, t)| ^ 2 ≤
      (max CE 0) ^ 2 * (Kτ / ((2 * r) ^ d * v₁)) := by
    calc |HolderRep.holderRep u.toFun (x, t)| ^ 2 ≤ (max CE 0 * mean.toReal) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hrep2 2
      _ = (max CE 0) ^ 2 * mean.toReal ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hm2r (by positivity)
  -- the algebra of the constants
  have h2r : (2 * r) ^ d = (4 * η) ^ ((d : ℝ) / 2) * t ^ ((d : ℝ) / 2) := by
    have h1 : ((2 * r) ^ 2) ^ ((d : ℝ) / 2) = (2 * r) ^ d := by
      rw [← Real.rpow_natCast (2 * r) 2, ← Real.rpow_mul (by positivity)]
      push_cast
      rw [show (2 : ℝ) * (d / 2) = d by ring, Real.rpow_natCast]
    rw [← h1, show (2 * r) ^ 2 = (4 * η) * t by rw [mul_pow, hr2]; ring,
      Real.mul_rpow (by positivity) ht.le]
  have ht2 : (t / 2) ^ (-(d : ℝ) / 2) = 2 ^ ((d : ℝ) / 2) * (t ^ ((d : ℝ) / 2))⁻¹ := by
    rw [neg_div, Real.div_rpow ht.le (by norm_num), Real.rpow_neg ht.le,
      Real.rpow_neg (by norm_num)]
    field_simp
  have htneg : t ^ (-(d : ℝ) / 2) = (t ^ ((d : ℝ) / 2))⁻¹ := by
    rw [neg_div, Real.rpow_neg ht.le]
  have hexp2 : Real.exp (-(α * euclideanSq x / (2 * t))) =
      Real.exp (-(α * euclideanSq x / (4 * t))) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    field_simp
    ring
  have hK2 : Real.sqrt Kc ^ 2 = Kc := Real.sq_sqrt hKc0
  have htd : 0 < t ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos ht _
  have h4η : 0 < (4 * η) ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
  have hkey : (max CE 0) ^ 2 * (Kτ / ((2 * r) ^ d * v₁)) =
      (Real.sqrt Kc * t ^ (-(d : ℝ) / 2) * Real.exp (-(α * euclideanSq x / (4 * t)))) ^ 2 := by
    have hR : (Real.sqrt Kc * t ^ (-(d : ℝ) / 2) * Real.exp (-(α * euclideanSq x / (4 * t)))) ^ 2 =
        Kc * (t ^ (-(d : ℝ) / 2)) ^ 2 * Real.exp (-(α * euclideanSq x / (4 * t))) ^ 2 := by
      rw [mul_pow, mul_pow, hK2]
    rw [hR, htneg, hKτ, h2r, ht2, hexp2, hKc]
    field_simp
  rw [hkey] at hsq
  exact (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) two_ne_zero).1 hsq

/-- **(E.30) passes to the limit** (AKM.txt 30681-30690).
FORM (forced by `propositionE3_balls_statement`): the print applies the interior
L∞–L² estimate of E.3 to the limit u (ψ = cutoff·u); the Lean ball form admits only smooth data
supported in the ball, so the same estimate is applied to u_δ (data vanishing on Q_2r), uniformly
in δ² ≤ ηt, and passed to the pointwise limit. -/
theorem E30_limit {Λ γ₃ CE : ℝ} (hγ₃ : 0 < γ₃) (hC : propositionE3_balls_inner d Λ γ₃ CE)
    {α α' C' : ℝ} (hα : 0 < α) (hαα' : α < α') :
    ∃ K : ℝ, ∀ (δs : ℕ → ℝ) (hδs : ∀ k, 0 < δs k), Tendsto δs atTop (𝓝 0) →
      ∀ (a : CoefficientField d Λ)
        (us : ∀ k, PDE.ParH1Function (ball (0 : Vec d) (1 / δs k)) (Ici 0)),
      (∀ k, IsUDelta Λ α' C' (hδs k) a (us k)) → ∀ u : Vec d × ℝ → ℝ,
      (∀ K ⊆ univ ×ˢ Ioi (0 : ℝ), IsCompact K →
        TendstoUniformlyOn (fun k => HolderRep.holderRep (us k).toFun) u atTop K) →
      ∀ (x : Vec d) (t : ℝ), 0 < t →
        |u (x, t)| ≤ K * t ^ (-(d : ℝ) / 2) * Real.exp (-(α * euclideanSq x / (4 * t))) := by
  obtain ⟨η, hη, K, hK⟩ := uDelta_E30 hγ₃ hC hα hαα' (C' := C')
  refine ⟨K, fun δs hδs hlim a us hU u hconv x t ht => ?_⟩
  have hz : (x, t) ∈ univ ×ˢ Ioi (0 : ℝ) := ⟨mem_univ _, ht⟩
  have hpt : Tendsto (fun k => HolderRep.holderRep (us k).toFun (x, t)) atTop (𝓝 (u (x, t))) :=
    (hconv {(x, t)} (singleton_subset_iff.2 hz) isCompact_singleton).tendsto_at
      (mem_singleton _)
  set ρ : ℝ := Real.sqrt (η * t) with hρ
  have hρ0 : 0 < ρ := Real.sqrt_pos.2 (by positivity)
  have hx0 : 0 ≤ euclideanNorm x := Real.sqrt_nonneg _
  set B : ℝ := euclideanNorm x + 2 * ρ + 1 with hB
  have hB0 : 0 < B := by positivity
  have e1 := hlim.eventually (Iio_mem_nhds (one_pos : (0 : ℝ) < 1))
  have e2 := hlim.eventually (Iio_mem_nhds hρ0)
  have e3 := hlim.eventually (Iio_mem_nhds (one_div_pos.2 hB0))
  refine le_of_tendsto ((continuous_abs.tendsto _).comp hpt) ?_
  filter_upwards [e1, e2, e3] with k h1 h2 h3
  have hδ0 := hδs k
  have hBδ : B < 1 / δs k := (lt_one_div hδ0 hB0).1 h3
  have hsq : δs k ^ 2 ≤ η * t := by
    have := pow_le_pow_left₀ hδ0.le h2.le 2
    rwa [hρ, Real.sq_sqrt (by positivity)] at this
  exact hK (δs k) hδ0 h1 a (us k) (hU k) x t ht hsq (by linarith) (by linarith)

/-- **From slices to space-time** (Fubini for a null set): if `f(·, t) ⩾ 0` almost everywhere on
`B` for every `t ∈ S`, then `f ⩾ 0` almost everywhere on `B × S`. -/
theorem ae_nonneg_of_slices {f : Vec d × ℝ → ℝ} {B : Set (Vec d)} {S : Set ℝ}
    (hS : MeasurableSet S) (hf : AEStronglyMeasurable f (volume.restrict (B ×ˢ S)))
    (h : ∀ t ∈ S, ∀ᵐ x ∂(volume.restrict B), 0 ≤ f (x, t)) :
    ∀ᵐ p ∂(volume.restrict (B ×ˢ S)), 0 ≤ f p := by
  have hμ : volume.restrict (B ×ˢ S) = (volume.restrict B).prod (volume.restrict S) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  rw [hμ] at hf ⊢
  set g := hf.mk f
  have hg : StronglyMeasurable g := hf.stronglyMeasurable_mk
  have hfg := hf.ae_eq_mk
  obtain ⟨T, hNT, hTm, hT0⟩ := exists_measurable_superset_of_null (ae_iff.1 hfg)
  have h1 : ∀ᵐ p ∂((volume.restrict B).prod (volume.restrict S)), p ∈ Tᶜ :=
    ae_iff.2 (by simpa using hT0)
  have h2 : ∀ᵐ t ∂(volume.restrict S), ∀ᵐ x ∂(volume.restrict B), (x, t) ∈ Tᶜ :=
    (Measure.ae_ae_comm (p := fun x t => (x, t) ∈ Tᶜ) hTm.compl).1
      ((Measure.ae_prod_iff_ae_ae hTm.compl).1 h1)
  have h3 : ∀ᵐ t ∂(volume.restrict S), ∀ᵐ x ∂(volume.restrict B), 0 ≤ g (x, t) := by
    filter_upwards [h2, ae_restrict_mem hS] with t ht htS
    filter_upwards [ht, h t htS] with x hx hfx
    have he : f (x, t) = g (x, t) := by
      by_contra hne
      exact hx (hNT hne)
    linarith
  have hm : MeasurableSet {p : Vec d × ℝ | 0 ≤ g p} :=
    measurableSet_le measurable_const hg.measurable
  have h4 : ∀ᵐ p ∂((volume.restrict B).prod (volume.restrict S)), 0 ≤ g p :=
    (Measure.ae_prod_iff_ae_ae hm).2
      ((Measure.ae_ae_comm (p := fun x t => 0 ≤ g (x, t)) hm).2 h3)
  filter_upwards [h4, hfg] with p hp hfp
  rw [hfp]
  exact hp

/-- **The representative of an almost everywhere nonnegative function is nonnegative** on `W`
(limit of averages of a nonnegative function). -/
theorem holderRep_nonneg {u : Vec d × ℝ → ℝ} {W : Set (Vec d × ℝ)} {β : ℝ} (hWo : IsOpen W)
    (hβ : 0 < β) (hu : IntegrableOn u W) (hfin : essParabolicHolderSeminorm β W u ≠ ⊤)
    (hpos : ∀ᵐ p ∂(volume.restrict W), 0 ≤ u p) {z : Vec d × ℝ} (hz : z ∈ W) :
    0 ≤ HolderRep.holderRep u z := by
  obtain ⟨N, hN⟩ := HolderRep.exists_ball_subset hWo hz
  refine ge_of_tendsto (HolderRep.tendsto_avgSeq hWo (HolderRep.ae_abs_sub_le_of_ess hfin) hβ
    ENNReal.toReal_nonneg hu hz) ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  unfold HolderRep.avgSeq
  rw [setAverage_eq]
  exact smul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg)
    (integral_nonneg_of_ae (ae_restrict_of_ae_restrict_of_subset (hN n hn) hpos))

/-- **`u_δ ⩾ 0` for the continuous representative** at `(x, t)` with room for the cylinder
`Q_r((x, t + r²/2))`, `8r² ⩽ t`, inside `B_{1/δ}`: the representative is a limit of averages of
`u_δ ⩾ 0` (maximum principle, `uDelta_bounds`), its Hölder seminorm finite by Proposition E.3. -/
theorem uDelta_rep_nonneg {Λ γ₃ CE : ℝ} (hΛ : 1 ≤ Λ) (hγ₃ : 0 < γ₃)
    (hC : propositionE3_balls_inner d Λ γ₃ CE) {α C : ℝ} (hα : 0 < α) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ < 1) (a : CoefficientField d Λ)
    (u : PDE.ParH1Function (ball (0 : Vec d) (1 / δ)) (Ici 0)) (hU : IsUDelta Λ α C hδ a u)
    {x : Vec d} {t r : ℝ} (ht : 0 < t) (hr : 0 < r) (hrt : 8 * r ^ 2 ≤ t)
    (hxr : euclideanNorm x + 2 * r < 1 / δ) (hrδ : r ≤ 1 / δ) :
    0 ≤ HolderRep.holderRep u.toFun (x, t) := by
  obtain ⟨hu, hH01, hinit, hE⟩ := hU
  have hrsq : 0 < r ^ 2 := by positivity
  set t' : ℝ := t + r ^ 2 / 2 with ht'
  set s : ℝ := t / 2 with hsdef
  have hs : 0 < s := by positivity
  have hst : s ≤ t' - 4 * r ^ 2 := by simp only [hsdef, ht']; linarith
  have hball : ball x (2 * r) ⊆ ball (0 : Vec d) (1 / δ) := fun y hy => by
    have hy' : euclideanNorm (y - x) < 2 * r := hy
    show euclideanNorm (y - 0) < 1 / δ
    rw [sub_zero]
    have h := euclideanNorm_add_le (y - x) x
    rw [sub_add_cancel] at h
    linarith
  have hxc : x ∈ ball x r := by
    show euclideanNorm (x - x) < r
    rw [sub_self, euclideanNorm_eq_norm_toLp]
    simpa using hr
  have hx : x ∈ ball (0 : Vec d) (1 / δ) := hball (by
    show euclideanNorm (x - x) < 2 * r
    rw [sub_self, euclideanNorm_eq_norm_toLp]
    simpa using (by positivity : (0 : ℝ) < 2 * r))
  have hb := uDelta_E3_bound hC δ hδ hδ1 a u hu hH01 hinit s hs x hx t' r hr hrδ hst
  set D := ball (0 : Vec d) (1 / δ) ×ˢ Ioo 0 (t' + 4 * r ^ 2) with hD
  have hBig : backwardCylinder x t' (2 * r) ⊆ D := by
    rintro ⟨y, τ⟩ ⟨hy, hτ⟩
    refine ⟨hball hy, ?_, ?_⟩
    · have := hτ.1
      simp only [ht'] at this ⊢
      linarith
    · have := hτ.2
      linarith
  rw [inter_eq_left.2 hBig] at hb
  set W := backwardCylinder x t' r ∩ D with hW
  have hWo : IsOpen W :=
    ((isOpen_ball' x r).prod isOpen_Ioo).inter ((isOpen_ball' 0 _).prod isOpen_Ioo)
  have hzW : (x, t) ∈ W := ⟨⟨hxc, by simp only [ht']; linarith, by simp only [ht']; linarith⟩,
    hx, ht, by simp only [ht']; linarith⟩
  have hWt : volume W ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono (inter_subset_right : W ⊆ D))
    rw [hD, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
    exact ENNReal.mul_ne_top (volume_ball_zero_lt_top _).ne ENNReal.ofReal_ne_top
  have : IsFiniteMeasure (volume.restrict W) := isFiniteMeasure_restrict.2 hWt
  have hWsub : W ⊆ ball (0 : Vec d) (1 / δ) ×ˢ Ici 0 :=
    inter_subset_right.trans (prod_mono subset_rfl fun τ hτ => mem_Ici.2 hτ.1.le)
  have hWi : IntegrableOn u.toFun W :=
    (u.memL2.mono_measure (Measure.restrict_mono hWsub le_rfl)).integrable one_le_two
  -- the mean on `Q_{2r}` is finite
  have hS0 : volume (ball x (2 * r)) ≠ 0 := by
    rw [volume_ball_center x (by positivity)]; exact volume_ball_ne_zero' (by positivity)
  have hSt : volume (ball x (2 * r)) ≠ ⊤ := by
    rw [volume_ball_center x (by positivity)]; exact (volume_ball_zero_lt_top _).ne
  have hmean := uDelta_mean_sq_le hα.le hE hball hS0 hSt hs
    (show s ≤ t' - (2 * r) ^ 2 by rw [mul_pow]; linarith)
    (show t' - (2 * r) ^ 2 < t' by linarith)
  set mean := spaceTimeMeanLpNorm (backwardCylinder x t' (2 * r)) 2 u.toFun with hmeandef
  have hmeant : mean ≠ ⊤ := by
    intro h
    have h' : mean ^ 2 = ⊤ := by rw [h]; simp
    have := hmean
    rw [show spaceTimeMeanLpNorm (ball x (2 * r) ×ˢ Ioo (t' - (2 * r) ^ 2) t') 2 u.toFun = mean
      from rfl, h'] at this
    exact (ENNReal.div_ne_top ENNReal.ofReal_ne_top hS0) (top_le_iff.1 this)
  have hBv : ENNReal.ofReal CE * mean ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hmeant
  obtain ⟨-, hs2⟩ := cyl_of_E3 hBv hr hb
  -- `u_δ ⩾ 0` almost everywhere on `W`
  have hpos : ∀ᵐ p ∂(volume.restrict W), 0 ≤ u.toFun p := by
    have hall := ae_nonneg_of_slices (B := ball (0 : Vec d) (1 / δ)) measurableSet_Ici
      u.memL2.aestronglyMeasurable
      (fun τ hτ => by
        filter_upwards [uDelta_bounds hδ hΛ a hu hH01 hinit (mem_Ici.1 hτ)] with y hy
        exact hy.1)
    exact ae_restrict_of_ae_restrict_of_subset hWsub hall
  exact holderRep_nonneg hWo (lt_min hγ₃ one_pos) hWi
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hs2) hpos hzW

/-- **(E.27) `u ⩾ 0`** for the locally uniform limit of the representatives of `u_δ ⩾ 0`
(AKM.txt 30603-30660: the book gets `u ⩾ 0` from `u_δ ⩾ 0` in the limit). -/
theorem limit_nonneg {Λ γ₃ CE : ℝ} (hΛ : 1 ≤ Λ) (hγ₃ : 0 < γ₃)
    (hC : propositionE3_balls_inner d Λ γ₃ CE) {α C : ℝ} (hα : 0 < α) (δs : ℕ → ℝ)
    (hδs : ∀ k, 0 < δs k) (hlim : Tendsto δs atTop (𝓝 0)) (a : CoefficientField d Λ)
    (us : ∀ k, PDE.ParH1Function (ball (0 : Vec d) (1 / δs k)) (Ici 0))
    (hU : ∀ k, IsUDelta Λ α C (hδs k) a (us k)) (u : Vec d × ℝ → ℝ)
    (hconv : ∀ K ⊆ univ ×ˢ Ioi (0 : ℝ), IsCompact K →
      TendstoUniformlyOn (fun k => HolderRep.holderRep (us k).toFun) u atTop K) :
    ∀ z : Vec d × ℝ, 0 < z.2 → 0 ≤ u z := by
  rintro ⟨x, t⟩ (ht : 0 < t)
  have hz : (x, t) ∈ univ ×ˢ Ioi (0 : ℝ) := ⟨mem_univ _, ht⟩
  have hpt : Tendsto (fun k => HolderRep.holderRep (us k).toFun (x, t)) atTop (𝓝 (u (x, t))) :=
    (hconv {(x, t)} (singleton_subset_iff.2 hz) isCompact_singleton).tendsto_at
      (mem_singleton _)
  set r : ℝ := Real.sqrt (t / 8) with hrdef
  have hr : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hrt : 8 * r ^ 2 ≤ t := by rw [hrdef, Real.sq_sqrt (by positivity)]; linarith
  have hx0 : 0 ≤ euclideanNorm x := Real.sqrt_nonneg _
  set B : ℝ := euclideanNorm x + 2 * r + 1 with hB
  have hB0 : 0 < B := by positivity
  have e1 := hlim.eventually (Iio_mem_nhds (one_pos : (0 : ℝ) < 1))
  have e3 := hlim.eventually (Iio_mem_nhds (one_div_pos.2 hB0))
  refine ge_of_tendsto hpt ?_
  filter_upwards [e1, e3] with k h1 h3
  have hBδ : B < 1 / δs k := (lt_one_div (hδs k) hB0).1 h3
  exact uDelta_rep_nonneg hΛ hγ₃ hC hα (hδs k) h1 a (us k) (hU k) ht hr hrt (by linarith)
    (by linarith)

end E8

end QSH
