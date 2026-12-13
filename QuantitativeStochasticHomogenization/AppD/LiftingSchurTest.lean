import QuantitativeStochasticHomogenization.AppD.LiftingTaylorKernel

/-!
# Appendix D, the observation of Proposition D.5, `α ∉ ℕ`: a Schur test with power weights

Part of the filled gap d5l, conjunct F (`α = m + β`, `β ∈ (0, 1)`) of `liftingObservation_statement`
(AKM.txt 30018-30020; FILL ROUTE check lc-chk2 d5l: SOUND), step 5 of the route.

* **Schur's test** in `[0, ∞]` (`lintegral_schur_le`): if `∫ M(x, y) h(y)^{p'} dy ≤ A g(x)^{p'}` and
  `∫ M(x, y) g(x)^p dx ≤ B h(y)^p`, then `‖∫ M(·, y) a(y) dy‖_{L^p}^p ≤ A^{p/p'} B ‖a‖_{L^p}^p`
  (Hölder in `y` with the weight `h`, then Tonelli).
* **The power kernel** (`schurKernel`), homogeneous of degree `-d` in two regions:
  `|z|^{-d/p - κ₁} |y|^{-d/p' + κ₁}` on `|y| < |z|` and `|z|^{-d/p + κ₂} |y|^{-d/p' - κ₂}` on
  `|z| ≤ |y|`, `κ₁, κ₂ > 0`. With `g = h = |·|^{-d/(pp')}` the four power integrals over balls and
  their complements converge (`exists_lintegral_rpow_ge_le`, `exists_lintegral_rpow_le_le`), which
  gives `exists_lintegral_schurKernel_le`. In the application `κ₁ = σ - ε` and `κ₂ = β - ε`, which
  is where `0 < β < 1` is used.
-/

open MeasureTheory Filter Set
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **Schur's test** in `[0, ∞]`, with weights and almost everywhere hypotheses. -/
theorem lintegral_schur_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν] {p p' : ℝ}
    (hpp : p.HolderConjugate p') {M : X → Y → ℝ≥0∞} (hM : Measurable (Function.uncurry M))
    {g : X → ℝ≥0∞} (hg : Measurable g) {h : Y → ℝ≥0∞} (hh : Measurable h)
    (hh0 : ∀ᵐ y ∂ν, h y ≠ 0 ∧ h y ≠ ⊤) {A B : ℝ≥0∞}
    (h1 : ∀ᵐ x ∂μ, ∫⁻ y, M x y * h y ^ p' ∂ν ≤ A * g x ^ p')
    (h2 : ∀ᵐ y ∂ν, ∫⁻ x, M x y * g x ^ p ∂μ ≤ B * h y ^ p)
    {a : Y → ℝ≥0∞} (ha : Measurable a) :
    ∫⁻ x, (∫⁻ y, M x y * a y ∂ν) ^ p ∂μ ≤ A ^ (p / p') * B * ∫⁻ y, a y ^ p ∂ν := by
  have hp := hpp.pos
  have hp' := hpp.symm.pos
  have hsum : 1 / p' + 1 / p = 1 := by
    rw [add_comm, one_div, one_div]; exact hpp.inv_add_inv_eq_one
  have hMx : ∀ x, Measurable (M x) := fun x => hM.comp (measurable_const.prodMk measurable_id)
  set W : X → Y → ℝ≥0∞ := fun x y => M x y * a y ^ p * (h y)⁻¹ ^ p with hW
  have hWx : ∀ x, Measurable (W x) := fun x =>
    ((hMx x).mul (ha.pow_const _)).mul (hh.inv.pow_const _)
  have hpt : ∀ᵐ x ∂μ, (∫⁻ y, M x y * a y ∂ν) ^ p ≤
      A ^ (p / p') * g x ^ p * ∫⁻ y, W x y ∂ν := by
    filter_upwards [h1] with x hx
    have hfac : ∫⁻ y, M x y * a y ∂ν =
        ∫⁻ y, (M x y ^ (1 / p') * h y) * (M x y ^ (1 / p) * a y * (h y)⁻¹) ∂ν := by
      refine lintegral_congr_ae ?_
      filter_upwards [hh0] with y hy
      calc M x y * a y = (M x y ^ (1 / p') * M x y ^ (1 / p)) * a y * (h y * (h y)⁻¹) := by
            rw [← ENNReal.rpow_add_of_nonneg (x := M x y) _ _ (by positivity : (0 : ℝ) ≤ 1 / p')
              (by positivity : (0 : ℝ) ≤ 1 / p), hsum,
              ENNReal.rpow_one, ENNReal.mul_inv_cancel hy.1 hy.2, mul_one]
        _ = _ := by ring
    have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hpp.symm
      (f := fun y => M x y ^ (1 / p') * h y) (g := fun y => M x y ^ (1 / p) * a y * (h y)⁻¹)
      (((hMx x).pow_const (1 / p')).mul hh).aemeasurable
      ((((hMx x).pow_const (1 / p)).mul ha).mul hh.inv).aemeasurable
    have e1 : ∀ y, (M x y ^ (1 / p') * h y) ^ p' = M x y * h y ^ p' := fun y => by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp'.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp'.ne',
        ENNReal.rpow_one]
    have e2 : ∀ y, (M x y ^ (1 / p) * a y * (h y)⁻¹) ^ p = W x y := fun y => by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ENNReal.mul_rpow_of_nonneg _ _ hp.le,
        ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
    simp only [Pi.mul_apply, e1, e2] at hH
    rw [hfac]
    calc (∫⁻ y, (M x y ^ (1 / p') * h y) * (M x y ^ (1 / p) * a y * (h y)⁻¹) ∂ν) ^ p
        ≤ ((∫⁻ y, M x y * h y ^ p' ∂ν) ^ (1 / p') * (∫⁻ y, W x y ∂ν) ^ (1 / p)) ^ p := by
          gcongr
      _ = (∫⁻ y, M x y * h y ^ p' ∂ν) ^ (p / p') * ∫⁻ y, W x y ∂ν := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
            one_div_mul_cancel hp.ne', ENNReal.rpow_one, one_div_mul_eq_div]
      _ ≤ (A * g x ^ p') ^ (p / p') * ∫⁻ y, W x y ∂ν := by gcongr
      _ = _ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            show p' * (p / p') = p by field_simp]
  have hWm : Measurable fun q : X × Y => g q.1 ^ p * W q.1 q.2 :=
    ((hg.comp measurable_fst).pow_const _).mul ((hM.mul ((ha.comp measurable_snd).pow_const _)).mul
      ((hh.comp measurable_snd).inv.pow_const _))
  calc ∫⁻ x, (∫⁻ y, M x y * a y ∂ν) ^ p ∂μ
      ≤ ∫⁻ x, A ^ (p / p') * ∫⁻ y, g x ^ p * W x y ∂ν ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hpt] with x hx
        rw [lintegral_const_mul _ (hWx x), ← mul_assoc]
        exact hx
    _ = A ^ (p / p') * ∫⁻ y, ∫⁻ x, g x ^ p * W x y ∂μ ∂ν := by
        rw [lintegral_const_mul _ hWm.lintegral_prod_right',
          lintegral_lintegral_swap hWm.aemeasurable]
    _ ≤ A ^ (p / p') * ∫⁻ y, B * a y ^ p ∂ν := by
        refine mul_le_mul' le_rfl (lintegral_mono_ae ?_)
        filter_upwards [h2, hh0] with y hy hy0
        calc ∫⁻ x, g x ^ p * W x y ∂μ
            = a y ^ p * (h y)⁻¹ ^ p * ∫⁻ x, M x y * g x ^ p ∂μ := by
              have hmx : Measurable fun x => M x y * g x ^ p :=
                (hM.comp (measurable_id.prodMk measurable_const)).mul (hg.pow_const _)
              rw [← lintegral_const_mul _ hmx]
              refine lintegral_congr fun x => ?_
              simp only [hW]
              ring
          _ ≤ a y ^ p * (h y)⁻¹ ^ p * (B * h y ^ p) := by gcongr
          _ = B * a y ^ p := by
              rw [mul_comm B, ← mul_assoc, mul_assoc (a y ^ p),
                ← ENNReal.mul_rpow_of_nonneg _ _ hp.le, ENNReal.inv_mul_cancel hy0.1 hy0.2,
                ENNReal.one_rpow, mul_one, mul_comm]
    _ = A ^ (p / p') * B * ∫⁻ y, a y ^ p ∂ν := by
        rw [lintegral_const_mul _ (ha.pow_const _), mul_assoc]

/-! ## Power integrals -/

/-- **The power integral over a closed ball**: for `γ > 0`, `∫_{|y| ≤ θ} |y|^{γ - d} ≤ c θ^γ`. -/
theorem exists_lintegral_rpow_le_le (hd : 0 < d) {γ : ℝ} (hγ : 0 < γ) :
    ∃ c : ℝ, 0 < c ∧ ∀ θ : ℝ, 0 < θ →
      ∫⁻ y in {y : Vec d | euclideanNorm y ≤ θ},
          ENNReal.ofReal (euclideanNorm y ^ (γ - d)) ≤ ENNReal.ofReal (c * θ ^ γ) := by
  obtain ⟨c, hc, h⟩ := exists_lintegral_rpow_lt_le (d := d) hd hγ
  refine ⟨c * 2 ^ γ, by positivity, fun θ hθ => ?_⟩
  have : NullSingletonClass (volume : Measure (Vec d)) :=
    Measure.pi_nullSingletonClass (μ := fun _ : Fin d => (volume : Measure ℝ)) ⟨0, hd⟩
  have hsub : {y : Vec d | euclideanNorm y ≤ θ} ⊆
      {y | 0 < euclideanNorm y ∧ euclideanNorm y < 2 * θ} ∪ {0} := by
    intro y hy
    rcases (zero_le_euclideanNorm y).eq_or_lt with h0 | h0
    · exact Or.inr (eq_zero_of_euclideanNorm_eq_zero h0.symm)
    · exact Or.inl ⟨h0, by change euclideanNorm y ≤ θ at hy; linarith⟩
  calc _ ≤ ∫⁻ y in {y | 0 < euclideanNorm y ∧ euclideanNorm y < 2 * θ} ∪ {0},
        ENNReal.ofReal (euclideanNorm y ^ (γ - d)) := lintegral_mono_set hsub
    _ ≤ (∫⁻ y in {y : Vec d | 0 < euclideanNorm y ∧ euclideanNorm y < 2 * θ},
          ENNReal.ofReal (euclideanNorm y ^ (γ - d))) +
        ∫⁻ y in ({0} : Set (Vec d)), ENNReal.ofReal (euclideanNorm y ^ (γ - d)) :=
        lintegral_union_le _ _ _
    _ ≤ ENNReal.ofReal (c * (2 * θ) ^ γ) + 0 := by
        gcongr
        · exact h _ (by positivity)
        · exact (setLIntegral_measure_zero _ _ (measure_singleton 0)).le
    _ = _ := by
        rw [add_zero, Real.mul_rpow zero_le_two hθ.le, mul_assoc]

/-! ## The power kernel -/

/-- **The two-region power kernel**, homogeneous of degree `-d`. -/
def schurKernel (p p' κ₁ κ₂ : ℝ) (z y : Vec d) : ℝ≥0∞ :=
  (if euclideanNorm y < euclideanNorm z then
      ENNReal.ofReal (euclideanNorm z ^ (-(d : ℝ) / p - κ₁) *
        euclideanNorm y ^ (-(d : ℝ) / p' + κ₁)) else 0) +
    (if euclideanNorm z ≤ euclideanNorm y then
      ENNReal.ofReal (euclideanNorm z ^ (-(d : ℝ) / p + κ₂) *
        euclideanNorm y ^ (-(d : ℝ) / p' - κ₂)) else 0)

theorem measurable_schurKernel (p p' κ₁ κ₂ : ℝ) :
    Measurable (Function.uncurry (schurKernel (d := d) p p' κ₁ κ₂)) := by
  have hn := (euclideanNorm_continuous (d := d)).measurable
  have h1 : Measurable fun q : Vec d × Vec d => euclideanNorm q.1 := hn.comp measurable_fst
  have h2 : Measurable fun q : Vec d × Vec d => euclideanNorm q.2 := hn.comp measurable_snd
  refine Measurable.add ?_ ?_
  · exact Measurable.ite (measurableSet_lt h2 h1)
      ((h1.pow_const _).mul (h2.pow_const _)).ennreal_ofReal measurable_const
  · exact Measurable.ite (measurableSet_le h1 h2)
      ((h1.pow_const _).mul (h2.pow_const _)).ennreal_ofReal measurable_const

/-- `t^a t^b = t^{a+b}` in `[0, ∞]` for `t > 0`. -/
private theorem ofReal_rpow_mul_ofReal_rpow {t : ℝ} (ht : 0 < t) (a b : ℝ) :
    ENNReal.ofReal (t ^ a) * ENNReal.ofReal (t ^ b) = ENNReal.ofReal (t ^ (a + b)) := by
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), Real.rpow_add ht]

/-- `(t^a)^e = t^{ae}` in `[0, ∞]` for `t ≥ 0`, `e ≥ 0`. -/
theorem ofReal_rpow_rpow {t : ℝ} (ht : 0 ≤ t) (a : ℝ) {e : ℝ} (he : 0 ≤ e) :
    ENNReal.ofReal (t ^ a) ^ e = ENNReal.ofReal (t ^ (a * e)) := by
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg ht _) he, ← Real.rpow_mul ht]

/-- The kernel against a power on one region: `ofReal (r^a t^b) · t^c = r^a t^{b+c}`. -/
private theorem ofReal_mul_rpow_mul {r t : ℝ} (ht : 0 < t) (a b c : ℝ) :
    ENNReal.ofReal (r ^ a * t ^ b) * ENNReal.ofReal (t ^ c) =
      ENNReal.ofReal (r ^ a) * ENNReal.ofReal (t ^ (b + c)) := by
  rcases le_or_gt 0 (r ^ a) with hr | hr
  · rw [ENNReal.ofReal_mul hr, mul_assoc, ofReal_rpow_mul_ofReal_rpow ht]
  · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hr.le
      (Real.rpow_nonneg ht.le _)), ENNReal.ofReal_of_nonpos hr.le, zero_mul, zero_mul]

/-- **Schur's test for the power kernel**: for `κ₁, κ₂ > 0`,
`‖∫ K(·, y) a(y) dy‖_{L^p}^p ≤ C ‖a‖_{L^p}^p`. -/
theorem exists_lintegral_schurKernel_le (hd : 0 < d) {p p' : ℝ} (hpp : p.HolderConjugate p')
    {κ₁ κ₂ : ℝ} (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : Vec d → ℝ≥0∞, Measurable a →
      ∫⁻ z, (∫⁻ y, schurKernel p p' κ₁ κ₂ z y * a y) ^ p ≤
        ENNReal.ofReal C * ∫⁻ y, a y ^ p := by
  have hp := hpp.pos
  have hp' := hpp.symm.pos
  have hdd : (d : ℝ) / p + d / p' = d := by
    have := hpp.inv_add_inv_eq_one
    rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_add, this, mul_one]
  obtain ⟨c₁, hc₁, H₁⟩ := exists_lintegral_rpow_le_le (d := d) hd hκ₁
  obtain ⟨c₂, hc₂, H₂⟩ := exists_lintegral_rpow_ge_le (d := d) hd hκ₂
  obtain ⟨c₃, hc₃, H₃⟩ := exists_lintegral_rpow_ge_le (d := d) hd hκ₁
  obtain ⟨c₄, hc₄, H₄⟩ := exists_lintegral_rpow_le_le (d := d) hd hκ₂
  refine ⟨(c₁ + c₂) ^ (p / p') * (c₃ + c₄), by positivity, fun a ha => ?_⟩
  have hn := (euclideanNorm_continuous (d := d)).measurable
  set c : ℝ := (d : ℝ) / (p * p') with hc
  set w : Vec d → ℝ≥0∞ := fun y => ENNReal.ofReal (euclideanNorm y ^ (-c)) with hw
  have : NullSingletonClass (volume : Measure (Vec d)) :=
    Measure.pi_nullSingletonClass (μ := fun _ : Fin d => (volume : Measure ℝ)) ⟨0, hd⟩
  have hne : ∀ᵐ y : Vec d, y ≠ 0 := by
    simp [ae_iff, measure_singleton]
  have hpos : ∀ᵐ y : Vec d, 0 < euclideanNorm y := by
    filter_upwards [hne] with y hy using euclideanNorm_pos_of_ne_zero hy
  have hwp : ∀ y, 0 < euclideanNorm y → ∀ e, 0 ≤ e →
      w y ^ e = ENNReal.ofReal (euclideanNorm y ^ (-c * e)) := fun y _ e he =>
    ofReal_rpow_rpow (zero_le_euclideanNorm y) _ he
  have hcp' : -c * p' = -(d : ℝ) / p := by rw [hc]; field_simp
  have hcp : -c * p = -(d : ℝ) / p' := by rw [hc]; field_simp
  refine (lintegral_schur_le hpp (measurable_schurKernel p p' κ₁ κ₂) (g := w) (h := w)
    (hn.pow_const _).ennreal_ofReal (hn.pow_const _).ennreal_ofReal ?_
    (A := ENNReal.ofReal (c₁ + c₂)) (B := ENNReal.ofReal (c₃ + c₄)) ?_ ?_ ha).trans
    (le_of_eq ?_)
  · filter_upwards [hpos] with y hy
    exact ⟨(ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hy _)).ne', ENNReal.ofReal_ne_top⟩
  · -- the integral in `y`
    filter_upwards [hpos] with z hz
    set r := euclideanNorm z
    rw [hwp z hz _ hp'.le, hcp']
    calc ∫⁻ y, schurKernel p p' κ₁ κ₂ z y * w y ^ p'
        ≤ ∫⁻ y, (ENNReal.ofReal (r ^ (-(d : ℝ) / p - κ₁)) *
            {y : Vec d | euclideanNorm y ≤ r}.indicator
              (fun y => ENNReal.ofReal (euclideanNorm y ^ (κ₁ - d))) y +
          ENNReal.ofReal (r ^ (-(d : ℝ) / p + κ₂)) *
            {y : Vec d | r ≤ euclideanNorm y}.indicator
              (fun y => ENNReal.ofReal (euclideanNorm y ^ (-(d : ℝ) - κ₂))) y) := by
          refine lintegral_mono_ae ?_
          filter_upwards [hpos] with y hy
          rw [hwp y hy _ hp'.le, hcp', schurKernel, add_mul]
          refine add_le_add ?_ ?_
          · split_ifs with h
            · rw [indicator_of_mem (show y ∈ {y : Vec d | euclideanNorm y ≤ r} from h.le),
                ofReal_mul_rpow_mul hy]
              refine le_of_eq ?_
              congr 3
              linarith [neg_div p (d : ℝ), neg_div p' (d : ℝ)]
            · exact (zero_mul _).le.trans zero_le
          · split_ifs with h
            · rw [indicator_of_mem (show y ∈ {y : Vec d | r ≤ euclideanNorm y} from h),
                ofReal_mul_rpow_mul hy]
              refine le_of_eq ?_
              congr 3
              linarith [neg_div p (d : ℝ), neg_div p' (d : ℝ)]
            · exact (zero_mul _).le.trans zero_le
      _ = ENNReal.ofReal (r ^ (-(d : ℝ) / p - κ₁)) *
            (∫⁻ y in {y : Vec d | euclideanNorm y ≤ r},
              ENNReal.ofReal (euclideanNorm y ^ (κ₁ - d))) +
          ENNReal.ofReal (r ^ (-(d : ℝ) / p + κ₂)) *
            ∫⁻ y in {y : Vec d | r ≤ euclideanNorm y},
              ENNReal.ofReal (euclideanNorm y ^ (-(d : ℝ) - κ₂)) := by
          rw [lintegral_add_left (((hn.pow_const _).ennreal_ofReal.indicator
            (measurableSet_le hn measurable_const)).const_mul _),
            lintegral_const_mul _ ((hn.pow_const _).ennreal_ofReal.indicator
              (measurableSet_le hn measurable_const)),
            lintegral_const_mul _ ((hn.pow_const _).ennreal_ofReal.indicator
              (measurableSet_le measurable_const hn)),
            lintegral_indicator (measurableSet_le hn measurable_const),
            lintegral_indicator (measurableSet_le measurable_const hn)]
      _ ≤ ENNReal.ofReal (r ^ (-(d : ℝ) / p - κ₁)) * ENNReal.ofReal (c₁ * r ^ κ₁) +
          ENNReal.ofReal (r ^ (-(d : ℝ) / p + κ₂)) * ENNReal.ofReal (c₂ * r ^ (-κ₂)) := by
          gcongr
          · exact H₁ r hz
          · exact H₂ r hz
      _ = ENNReal.ofReal (c₁ + c₂) * ENNReal.ofReal (r ^ (-(d : ℝ) / p)) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have e1 : r ^ (-(d : ℝ) / p - κ₁) * (c₁ * r ^ κ₁) = c₁ * r ^ (-(d : ℝ) / p) := by
            rw [mul_left_comm, ← Real.rpow_add hz]; ring_nf
          have e2 : r ^ (-(d : ℝ) / p + κ₂) * (c₂ * r ^ (-κ₂)) = c₂ * r ^ (-(d : ℝ) / p) := by
            rw [mul_left_comm, ← Real.rpow_add hz]; ring_nf
          rw [e1, e2]
          ring
  · -- the integral in `z`
    filter_upwards [hpos] with y hy
    set ρ := euclideanNorm y
    rw [hwp y hy _ hp.le, hcp]
    calc ∫⁻ z, schurKernel p p' κ₁ κ₂ z y * w z ^ p
        ≤ ∫⁻ z, (ENNReal.ofReal (ρ ^ (-(d : ℝ) / p' + κ₁)) *
            {z : Vec d | ρ ≤ euclideanNorm z}.indicator
              (fun z => ENNReal.ofReal (euclideanNorm z ^ (-(d : ℝ) - κ₁))) z +
          ENNReal.ofReal (ρ ^ (-(d : ℝ) / p' - κ₂)) *
            {z : Vec d | euclideanNorm z ≤ ρ}.indicator
              (fun z => ENNReal.ofReal (euclideanNorm z ^ (κ₂ - d))) z) := by
          refine lintegral_mono_ae ?_
          filter_upwards [hpos] with z hz
          rw [hwp z hz _ hp.le, hcp, schurKernel, add_mul]
          refine add_le_add ?_ ?_
          · split_ifs with h
            · rw [indicator_of_mem (show z ∈ {z : Vec d | ρ ≤ euclideanNorm z} from h.le),
                mul_comm (euclideanNorm z ^ _), ofReal_mul_rpow_mul hz]
              refine le_of_eq ?_
              congr 3
              linarith [neg_div p (d : ℝ), neg_div p' (d : ℝ)]
            · exact (zero_mul _).le.trans zero_le
          · split_ifs with h
            · rw [indicator_of_mem (show z ∈ {z : Vec d | euclideanNorm z ≤ ρ} from h),
                mul_comm (euclideanNorm z ^ _), ofReal_mul_rpow_mul hz]
              refine le_of_eq ?_
              congr 3
              linarith [neg_div p (d : ℝ), neg_div p' (d : ℝ)]
            · exact (zero_mul _).le.trans zero_le
      _ = ENNReal.ofReal (ρ ^ (-(d : ℝ) / p' + κ₁)) *
            (∫⁻ z in {z : Vec d | ρ ≤ euclideanNorm z},
              ENNReal.ofReal (euclideanNorm z ^ (-(d : ℝ) - κ₁))) +
          ENNReal.ofReal (ρ ^ (-(d : ℝ) / p' - κ₂)) *
            ∫⁻ z in {z : Vec d | euclideanNorm z ≤ ρ},
              ENNReal.ofReal (euclideanNorm z ^ (κ₂ - d)) := by
          rw [lintegral_add_left (((hn.pow_const _).ennreal_ofReal.indicator
            (measurableSet_le measurable_const hn)).const_mul _),
            lintegral_const_mul _ ((hn.pow_const _).ennreal_ofReal.indicator
              (measurableSet_le measurable_const hn)),
            lintegral_const_mul _ ((hn.pow_const _).ennreal_ofReal.indicator
              (measurableSet_le hn measurable_const)),
            lintegral_indicator (measurableSet_le measurable_const hn),
            lintegral_indicator (measurableSet_le hn measurable_const)]
      _ ≤ ENNReal.ofReal (ρ ^ (-(d : ℝ) / p' + κ₁)) * ENNReal.ofReal (c₃ * ρ ^ (-κ₁)) +
          ENNReal.ofReal (ρ ^ (-(d : ℝ) / p' - κ₂)) * ENNReal.ofReal (c₄ * ρ ^ κ₂) := by
          gcongr
          · exact H₃ ρ hy
          · exact H₄ ρ hy
      _ = ENNReal.ofReal (c₃ + c₄) * ENNReal.ofReal (ρ ^ (-(d : ℝ) / p')) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have e1 : ρ ^ (-(d : ℝ) / p' + κ₁) * (c₃ * ρ ^ (-κ₁)) = c₃ * ρ ^ (-(d : ℝ) / p') := by
            rw [mul_left_comm, ← Real.rpow_add hy]; ring_nf
          have e2 : ρ ^ (-(d : ℝ) / p' - κ₂) * (c₄ * ρ ^ κ₂) = c₄ * ρ ^ (-(d : ℝ) / p') := by
            rw [mul_left_comm, ← Real.rpow_add hy]; ring_nf
          rw [e1, e2]
          ring
  · rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]

end QSH
