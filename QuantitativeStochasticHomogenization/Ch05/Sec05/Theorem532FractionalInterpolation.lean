import QuantitativeStochasticHomogenization.Ch05.Sec05.Theorem532Smoothing

/-!
# Comparing the fractional test norms in Theorem 5.32

Split the integral at distance `δ`. The pairs below `δ` gain a small power of
`δ` from the stronger seminorm, and the remaining pairs are bounded by the
`L²` norm. Thus on a bounded set, an `L²` approximation bounded in the stronger
seminorm also approximates in the weaker seminorm.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The fractional seminorm at the lower order `a` has a near-pair contribution controlled
by the seminorm at `b` and a far-pair contribution controlled by the `L²` norm. -/
theorem fractionalSeminormOn_two_interpolation {a b δ : ℝ}
    (ha : 0 < a) (hab : a < b) (hb : b < 1) (hδ : 0 < δ) (U : Set (Vec d))
    {f : Vec d → ℝ} (hf : Measurable f) :
    fractionalSeminormOn a 2 U f ^ (2 : ℝ) ≤
      ENNReal.ofReal ((1 - a) / (1 - b) * δ ^ ((b - a) * 2)) *
          fractionalSeminormOn b 2 U f ^ (2 : ℝ) +
        ENNReal.ofReal (4 * (1 - a) / δ ^ ((d : ℝ) + a * 2)) * volume U *
          eLpNorm f 2 (volume.restrict U) ^ (2 : ℝ) := by
  have hb0 : 0 < b := ha.trans hab
  have ha1 : a < 1 := hab.trans hb
  have h1a : 0 < 1-a := sub_pos.2 ha1
  have h1b : 0 < 1-b := sub_pos.2 hb
  let μ := volume.restrict U
  let I (s : ℝ) (x y : Vec d) :=
    ENNReal.ofReal (|f x - f y| ^ (2 : ℝ) / euclideanNorm (x - y) ^ ((d : ℝ) + s * 2))
  let J (x : Vec d) := ENNReal.ofReal (|f x| ^ (2 : ℝ))
  let A := δ ^ ((b - a) * 2)
  let B := 2 / δ ^ ((d : ℝ) + a * 2)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hJ : Measurable J := ENNReal.measurable_ofReal.comp (hf.abs.pow_const _)
  have hI (x : Vec d) : Measurable (I b x) :=
    ENNReal.measurable_ofReal.comp
      ((measurable_const.sub hf).abs.pow_const _ |>.div
        ((measurable_euclideanNorm.comp (measurable_const.sub measurable_id)).pow_const _))
  have hpt (x y : Vec d) : I a x y ≤ ENNReal.ofReal A * I b x y +
      ENNReal.ofReal B * (J x + J y) := by
    let r := euclideanNorm (x - y)
    have hr : 0 ≤ r := Real.sqrt_nonneg _
    by_cases hrδ : r ≤ δ
    · refine le_trans ?_ le_self_add
      change ENNReal.ofReal (|f x - f y| ^ (2 : ℝ) / r ^ ((d : ℝ) + a * 2)) ≤
        ENNReal.ofReal A * ENNReal.ofReal (|f x - f y| ^ (2 : ℝ) / r ^ ((d : ℝ) + b * 2))
      rw [← ENNReal.ofReal_mul hA]
      refine ENNReal.ofReal_le_ofReal ?_
      rcases hr.eq_or_lt with h0 | h0
      · simp only [← h0,Real.zero_rpow (by positivity : (d : ℝ)+a*2 ≠ 0),
          Real.zero_rpow (by positivity : (d : ℝ)+b*2 ≠ 0),div_zero,mul_zero,le_rfl]
      · have he : r ^ ((d : ℝ) + b * 2) =
            r ^ ((d : ℝ) + a * 2) * r ^ ((b - a) * 2) := by
          rw [← Real.rpow_add h0]
          ring_nf
        have hm : r ^ ((b - a) * 2) ≤ A := Real.rpow_le_rpow hr hrδ (by linarith)
        rw [he]
        let D := |f x - f y| ^ (2 : ℝ) / r ^ ((d : ℝ) + a * 2)
        calc D = 1 * D := (one_mul _).symm
          _ ≤ A / r ^ ((b - a) * 2) * D :=
            mul_le_mul_of_nonneg_right ((one_le_div (Real.rpow_pos_of_pos h0 _)).2 hm)
              (by dsimp [D]; positivity)
          _ = A * (|f x - f y| ^ (2 : ℝ) /
              (r ^ ((d : ℝ) + a * 2) * r ^ ((b - a) * 2))) := by
            dsimp only [D]
            field_simp [Real.rpow_pos_of_pos h0 ((d : ℝ)+a*2) |>.ne', Real.rpow_pos_of_pos h0 ((b-a)*2) |>.ne']
    · refine le_trans ?_ le_add_self
      change ENNReal.ofReal (|f x - f y| ^ (2 : ℝ) / r ^ ((d : ℝ) + a * 2)) ≤
        ENNReal.ofReal B * (ENNReal.ofReal (|f x| ^ (2 : ℝ)) + ENNReal.ofReal (|f y| ^ (2 : ℝ)))
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hB]
      refine ENNReal.ofReal_le_ofReal ?_
      have hdδ : δ ^ ((d : ℝ) + a * 2) ≤ r ^ ((d : ℝ) + a * 2) :=
        Real.rpow_le_rpow hδ.le (le_of_not_ge hrδ) (by positivity)
      refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hdδ).trans ?_
      rw [show B * (|f x| ^ (2 : ℝ) + |f y| ^ (2 : ℝ)) =
        (2 * (|f x| ^ (2 : ℝ) + |f y| ^ (2 : ℝ))) / δ ^ ((d : ℝ) + a * 2) by
          dsimp [B]; ring]
      apply div_le_div_of_nonneg_right _ (by positivity)
      simpa only [Real.rpow_two, sq_abs] using
        (show (f x - f y) ^ 2 ≤ 2 * (f x ^ 2 + f y ^ 2) from by nlinarith [sq_nonneg (f x + f y)])
  have hinner (x : Vec d) :
      (∫⁻ y, ENNReal.ofReal A * I b x y + ENNReal.ofReal B * (J x + J y) ∂μ) =
        ENNReal.ofReal A * (∫⁻ y, I b x y ∂μ) +
          ENNReal.ofReal B * (J x * μ Set.univ + ∫⁻ y, J y ∂μ) := by
    have hmA : Measurable (fun y => ENNReal.ofReal A * I b x y) := (hI x).const_mul _
    rw [lintegral_add_left hmA,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_add_left (f := fun _ : Vec d => J x) measurable_const,lintegral_const]
  have hmP : Measurable (fun z : Vec d × Vec d => I b z.1 z.2) :=
    ENNReal.measurable_ofReal.comp
      ((((hf.comp measurable_fst).sub (hf.comp measurable_snd)).abs.pow_const _).div
        ((measurable_euclideanNorm.comp (measurable_fst.sub measurable_snd)).pow_const _))
  have hm : Measurable (fun x => ∫⁻ y, I b x y ∂μ) := hmP.lintegral_prod_right'
  have hsplit : (∫⁻ x, ∫⁻ y, I a x y ∂μ ∂μ) ≤
      ENNReal.ofReal A * (∫⁻ x, ∫⁻ y, I b x y ∂μ ∂μ) +
        ENNReal.ofReal B * (2 * volume U * ∫⁻ x, J x ∂μ) := by
    calc _ ≤ ∫⁻ x, ∫⁻ y, ENNReal.ofReal A * I b x y + ENNReal.ofReal B * (J x + J y) ∂μ ∂μ :=
        lintegral_mono fun x => lintegral_mono fun y => hpt x y
      _ = ∫⁻ x, ENNReal.ofReal A * (∫⁻ y, I b x y ∂μ) +
          ENNReal.ofReal B * (J x * μ Set.univ + ∫⁻ y, J y ∂μ) ∂μ := lintegral_congr hinner
      _ = _ := by
        have hmA : Measurable (fun x => ENNReal.ofReal A * ∫⁻ y, I b x y ∂μ) := hm.const_mul _
        have hmJ : Measurable (fun x => J x*μ Set.univ) := hJ.mul_const _
        rw [lintegral_add_left hmA,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_left hmJ,lintegral_mul_const _ hJ,lintegral_const]
        have hμ : μ Set.univ = volume U := Measure.restrict_apply_univ U
        rw [hμ]
        ring
  have hL2 : eLpNorm f 2 μ ^ (2 : ℝ) = ∫⁻ x, J x ∂μ := by
    rw [eLpNorm_two_rpow_two_eq_lintegral hf.aestronglyMeasurable]
    simp [J, sq_abs]
  rw [fractionalSeminormOn_two_rpow_two, fractionalSeminormOn_two_rpow_two, hL2]
  change ENNReal.ofReal (1 - a) * (∫⁻ x, ∫⁻ y, I a x y ∂μ ∂μ) ≤ _
  refine (mul_le_mul' le_rfl hsplit).trans_eq ?_
  have heA : ENNReal.ofReal (1 - a) * ENNReal.ofReal A =
      ENNReal.ofReal ((1 - a) / (1 - b) * A) * ENNReal.ofReal (1 - b) := by
    rw [← ENNReal.ofReal_mul (by linarith : 0 ≤ 1 - a),
      ← ENNReal.ofReal_mul (mul_nonneg (div_nonneg h1a.le h1b.le) hA)]
    congr 1
    field_simp [h1b.ne']
  have heB : ENNReal.ofReal (1 - a) * ENNReal.ofReal B * 2 =
      ENNReal.ofReal (4 * (1 - a) / δ ^ ((d : ℝ) + a * 2)) := by
    rw [← ENNReal.ofReal_mul (by linarith : 0 ≤ 1 - a), ← ENNReal.ofReal_ofNat,
      ← ENNReal.ofReal_mul (mul_nonneg (by linarith : 0 ≤ 1 - a) hB)]
    congr 1
    dsimp [B]
    ring
  calc _ = (ENNReal.ofReal (1 - a) * ENNReal.ofReal A) *
        (∫⁻ x, ∫⁻ y, I b x y ∂μ ∂μ) +
        (ENNReal.ofReal (1 - a) * ENNReal.ofReal B * 2) * volume U *
          ∫⁻ x, J x ∂μ := by ring
    _ = _ := by rw [heA, heB, mul_assoc]

private def squaredDifferenceKernel (b : ℝ) (f : Vec d → ℝ) (x y : Vec d) : ℝ≥0∞ :=
  ENNReal.ofReal (|f x - f y| ^ (2 : ℝ) / euclideanNorm (x - y) ^ ((d : ℝ) + b * 2))

private theorem measurable_squaredDifferenceKernel {b : ℝ} {f : Vec d → ℝ} (hf : Measurable f) :
    Measurable (fun p : Vec d × Vec d => squaredDifferenceKernel b f p.1 p.2) :=
  ENNReal.measurable_ofReal.comp (((hf.comp measurable_fst).sub (hf.comp measurable_snd)).abs.pow_const _ |>.div
    ((measurable_euclideanNorm.comp (measurable_fst.sub measurable_snd)).pow_const _))

private theorem squaredDifferenceKernel_sub_le (b : ℝ) (f g : Vec d → ℝ) (x y : Vec d) :
    squaredDifferenceKernel b (fun x => f x - g x) x y ≤
      2 * (squaredDifferenceKernel b f x y + squaredDifferenceKernel b g x y) := by
  unfold squaredDifferenceKernel
  have hD := Real.rpow_nonneg (zero_le_euclideanNorm (x-y)) ((d : ℝ)+b*2)
  rw [← ENNReal.ofReal_add (div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hD)
    (div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hD), ← ENNReal.ofReal_ofNat,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ← add_div, ← mul_div_assoc]
  apply ENNReal.ofReal_le_ofReal
  apply div_le_div_of_nonneg_right _ hD
  simp only [Real.rpow_two, sq_abs]
  nlinarith [sq_nonneg ((f x - f y) + (g x - g y))]

private theorem squaredDifferenceKernel_integral_sub_le {b : ℝ} (U : Set (Vec d))
    {f g : Vec d → ℝ} (hf : Measurable f) :
    (∫⁻ x in U, ∫⁻ y in U, squaredDifferenceKernel b (fun x => f x-g x) x y) ≤
      2 * ((∫⁻ x in U, ∫⁻ y in U, squaredDifferenceKernel b f x y) +
        ∫⁻ x in U, ∫⁻ y in U, squaredDifferenceKernel b g x y) := by
  have hPair : Measurable (fun z : Vec d × Vec d => squaredDifferenceKernel b f z.1 z.2) :=
    measurable_squaredDifferenceKernel (b := b) hf
  have hI (x : Vec d) : Measurable (squaredDifferenceKernel b f x) := by
    unfold squaredDifferenceKernel
    exact ENNReal.measurable_ofReal.comp
      ((measurable_const.sub hf).abs.pow_const _ |>.div
        ((measurable_euclideanNorm.comp (measurable_const.sub measurable_id)).pow_const _))
  have hI₂ : Measurable (fun x => ∫⁻ y in U, squaredDifferenceKernel b f x y) :=
    hPair.lintegral_prod_right'
  have hinner (x : Vec d) : (∫⁻ y in U, 2 * (squaredDifferenceKernel b f x y +
      squaredDifferenceKernel b g x y)) =
      2 * ((∫⁻ y in U, squaredDifferenceKernel b f x y) +
        ∫⁻ y in U, squaredDifferenceKernel b g x y) := by
    rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, lintegral_add_left (hI x)]
  calc _ ≤ ∫⁻ x in U, ∫⁻ y in U, 2 * (squaredDifferenceKernel b f x y + squaredDifferenceKernel b g x y) :=
      lintegral_mono fun x => lintegral_mono (squaredDifferenceKernel_sub_le b f g x)
    _ = _ := by
      simp_rw [hinner]
      rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, lintegral_add_left hI₂]

/-- The squared fractional seminorm of a difference is at most twice the sum
of the two squared seminorms. This gives a uniform bound on test differences. -/
theorem fractionalSeminormOn_two_sub_sq_le {b : ℝ} (U : Set (Vec d))
    {f g : Vec d → ℝ} (hf : Measurable f) (_hg : Measurable g) :
    fractionalSeminormOn b 2 U (fun x => f x - g x) ^ (2 : ℝ) ≤
      2 * (fractionalSeminormOn b 2 U f ^ (2 : ℝ) + fractionalSeminormOn b 2 U g ^ (2 : ℝ)) := by
  rw [fractionalSeminormOn_two_rpow_two, fractionalSeminormOn_two_rpow_two,
    fractionalSeminormOn_two_rpow_two]
  change ENNReal.ofReal (1-b) * (∫⁻ x in U, ∫⁻ y in U, squaredDifferenceKernel b (fun x => f x-g x) x y) ≤
    2 * (ENNReal.ofReal (1-b) * (∫⁻ x in U, ∫⁻ y in U, squaredDifferenceKernel b f x y) +
      ENNReal.ofReal (1-b) * (∫⁻ x in U, ∫⁻ y in U, squaredDifferenceKernel b g x y))
  refine (mul_le_mul' le_rfl (squaredDifferenceKernel_integral_sub_le (b := b) U hf)).trans_eq ?_
  ring

/-- Given a finite upper bound on the stronger seminorm, a sufficiently small
L² error makes the lower-order fractional seminorm arbitrarily small. -/
theorem exists_fractionalSeminormOn_two_le_of_small_eLpNorm {a b R ε : ℝ} (ha : 0 < a)
    (hab : a < b) (hb : b < 1) (_hR : 0 < R) (hε : 0 < ε) {M : ℝ≥0∞} (hM : M ≠ ⊤) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ f : Vec d → ℝ, Measurable f →
      fractionalSeminormOn b 2 (ball 0 R) f ^ (2 : ℝ) ≤ M →
      eLpNorm f 2 (volume.restrict (ball 0 R)) ≤ ENNReal.ofReal δ →
      fractionalSeminormOn a 2 (ball 0 R) f ≤ ENNReal.ofReal ε := by
  let A := (1 - a) / (1 - b)
  have hA : 0 < A := div_pos (by linarith) (by linarith)
  let r := (ε ^ 2 / (2 * A * (M.toReal + 1))) ^ ((b - a) * 2)⁻¹
  have hr : 0 < r := Real.rpow_pos_of_pos (by positivity) _
  have hr' : r ^ ((b-a)*2) = ε ^ 2 / (2 * A * (M.toReal + 1)) := by
    dsimp [r]
    rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ (by positivity : (b-a)*2 ≠ 0), Real.rpow_one]
  let B := 4 * (1-a) / r ^ ((d : ℝ) + a * 2) * (volume (ball (0 : Vec d) R)).toReal
  have hB : 0 ≤ B := by
    dsimp [B]
    exact mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (by linarith)) (Real.rpow_nonneg hr.le _)) ENNReal.toReal_nonneg
  let δ := Real.sqrt (ε ^ 2 / (2 * (B+1)))
  have hδ : 0 < δ := Real.sqrt_pos.2 (by positivity)
  refine ⟨δ, hδ, fun f hf hbM hfδ => ?_⟩
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).1
  refine (fractionalSeminormOn_two_interpolation ha hab hb hr (ball 0 R) hf).trans ?_
  have hV : volume (ball (0 : Vec d) R) ≠ ⊤ := volume_ball_ne_top' _ _
  have h1 : ENNReal.ofReal (A * r ^ ((b-a)*2)) * M ≤ ENNReal.ofReal (ε^2/2) := by
    rw [← ENNReal.ofReal_toReal hM, ← ENNReal.ofReal_mul (by positivity), hr']
    apply ENNReal.ofReal_le_ofReal
    have he : A * (ε^2 / (2*A*(M.toReal+1))) * M.toReal = (ε^2/2) * (M.toReal / (M.toReal+1)) := by
      field_simp
    rw [he]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
  have h2 : ENNReal.ofReal (4 * (1-a) / r ^ ((d : ℝ) + a * 2)) * volume (ball (0 : Vec d) R) *
      eLpNorm f 2 (volume.restrict (ball 0 R)) ^ (2 : ℝ) ≤ ENNReal.ofReal (ε^2/2) := by
    rw [← ENNReal.ofReal_toReal hV, ← ENNReal.ofReal_mul (div_nonneg (mul_nonneg (by norm_num) (by linarith)) (Real.rpow_nonneg hr.le _))]
    refine (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hfδ (by norm_num))).trans ?_
    rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow hδ.le, ← ENNReal.ofReal_mul hB,
      show δ ^ 2 = ε ^ 2 / (2 * (B+1)) from Real.sq_sqrt (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have he : B * (ε^2 / (2*(B+1))) = (ε^2/2) * (B / (B+1)) := by field_simp
    rw [he]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
  calc _ ≤ ENNReal.ofReal (ε^2/2) + ENNReal.ofReal (ε^2/2) :=
      add_le_add ((mul_le_mul' le_rfl hbM).trans h1) h2
    _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.rpow_two,
      ← ENNReal.ofReal_pow hε.le]; congr 1; ring

end QSH
