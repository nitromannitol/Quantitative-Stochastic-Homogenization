import QuantitativeStochasticHomogenization.Ch04.Sec04.MultiscalePoincareIdentity

/-!
# Lemma 4.19 for smooth compactly supported data: inequality (4.72) and the weighted energy bound

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 4.4 (localization estimates), Lemma 4.19 (multiscale Poincaré inequality, heat kernel
version) and its proof, for the heat extension `w(t) = Φ(t) ∗ ψ` of a smooth compactly supported
`ψ`. The book's proof is followed: the weighted energy identity
`∫ Ψ̃_R ψ² = ∫ Ψ̃_R w(T)² + 2 ∫_0^T (∫ Ψ̃_R |∇w|² + ∫ w ∇Ψ̃_R · ∇w) dt`
(`MultiscalePoincareIdentity.lean`), Young's inequality on the cross term with `|∇Ψ̃_R| ≤ Ψ̃_R / R`,
and the absorption of `ε R⁻² ∫_0^T ∫ Ψ̃_R w² ≤ ε sup_t ∫ Ψ̃_R w(t)²` for `T ≤ R²`.

Proved here, with `E(t) = weightedHeatEnergy R t ψ`, `X(t) = weightedHeatCross R t ψ` and
`W(t) = ∫ Ψ̃_R w(t)²`:
* Young's inequality on the cross term: `2 |X(t)| ≤ ε⁻¹ E(t) + ε R⁻² W(t)`
  (`two_mul_abs_weightedHeatCross_le`);
* the absorption, for abstract `W`, `E`, `X` satisfying the energy identity
  (`multiscalePoincare_absorption`);
* for `0 < T ≤ R²`: `∫ Ψ̃_R ψ² ≤ 2 ∫ Ψ̃_R w(T)² + 8 ∫_0^T E` (`integral_smoothExpMask_mul_sq_le`)
  and the weighted energy bound `∫_0^T E ≤ 3 ∫ Ψ̃_R ψ²` (`integral_weightedHeatEnergy_le`);
* both in the form of Lemma 4.19, with the weight `Ψ_R` of (4.71), lower integrals and the time set
  `(0, (σR)²]`: `lemma_4_19_smooth` (inequality (4.72) for smooth compactly supported data) and
  `lemma_4_19_smooth_energy` (the weighted energy bound).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Young's inequality on the cross term -/

/-- Young's inequality `2 |u b a| ≤ ε⁻¹ p a² + ε u² b² / p` for `ε, p > 0`. -/
theorem two_mul_abs_mul_le_young {ε p u a b : ℝ} (hε : 0 < ε) (hp : 0 < p) :
    2 * |u * (b * a)| ≤ ε⁻¹ * (p * a ^ 2) + ε * (u ^ 2 * b ^ 2 / p) := by
  have hrhs : ε⁻¹ * (p * a ^ 2) + ε * (u ^ 2 * b ^ 2 / p) =
      ((p * |a|) ^ 2 + (ε * (|u| * |b|)) ^ 2) / (ε * p) := by
    rw [mul_pow, mul_pow, mul_pow, sq_abs, sq_abs, sq_abs]
    field_simp
  rw [hrhs, le_div_iff₀ (by positivity), abs_mul, abs_mul]
  nlinarith [sq_nonneg (p * |a| - ε * (|u| * |b|)), abs_nonneg u, abs_nonneg a, abs_nonneg b]

/-- The pointwise form of Young's inequality on the cross term, with `|∇Ψ̃_R| ≤ Ψ̃_R / R`:
`2 |w ∇Ψ̃_R · g| ≤ ε⁻¹ Ψ̃_R |g|² + ε R⁻² Ψ̃_R w²`. -/
theorem two_mul_abs_mul_sum_coordinateDerivative_smoothExpMask_le {R ε : ℝ} (hR : 0 < R)
    (hε : 0 < ε) (u : ℝ) (g : Fin d → ℝ) (x : Vec d) :
    2 * |u * ∑ j, coordinateDerivative j (smoothExpMask d R) x * g j| ≤
      ε⁻¹ * (smoothExpMask d R x * ∑ j, g j ^ 2) + ε / R ^ 2 * (smoothExpMask d R x * u ^ 2) := by
  set p := smoothExpMask d R x with hpdef
  have hp : 0 < p := smoothExpMask_pos hR x
  have hb := sum_sq_coordinateDerivative_smoothExpMask_le (d := d) hR x
  rw [← hpdef] at hb
  calc 2 * |u * ∑ j, coordinateDerivative j (smoothExpMask d R) x * g j|
      ≤ ∑ j, 2 * |u * (coordinateDerivative j (smoothExpMask d R) x * g j)| := by
        have h := Finset.abs_sum_le_sum_abs
          (fun j => u * (coordinateDerivative j (smoothExpMask d R) x * g j)) Finset.univ
        rw [← Finset.mul_sum] at h
        rw [← Finset.mul_sum]
        linarith
    _ ≤ ∑ j, (ε⁻¹ * (p * g j ^ 2) +
          ε * (u ^ 2 * coordinateDerivative j (smoothExpMask d R) x ^ 2 / p)) :=
        Finset.sum_le_sum fun j _ => two_mul_abs_mul_le_young hε hp
    _ = ε⁻¹ * (p * ∑ j, g j ^ 2) +
          ε * (u ^ 2 / p) * ∑ j, coordinateDerivative j (smoothExpMask d R) x ^ 2 := by
        rw [Finset.sum_add_distrib]
        simp only [Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ ε⁻¹ * (p * ∑ j, g j ^ 2) + ε * (u ^ 2 / p) * (p / R) ^ 2 := by gcongr
    _ = ε⁻¹ * (p * ∑ j, g j ^ 2) + ε / R ^ 2 * (p * u ^ 2) := by
        field_simp

section TestFunction

variable {ψ : Vec d → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ)

include hψ hcψ

/-- **Young's inequality on the cross term** (proof of Lemma 4.19, Section 4.4): for `t > 0` and
`ε > 0`, `2 |∫ w(t) ∇Ψ̃_R · ∇w(t)| ≤ ε⁻¹ ∫ Ψ̃_R |∇w(t)|² + ε R⁻² ∫ Ψ̃_R w(t)²`. -/
theorem two_mul_abs_weightedHeatCross_le {R t ε : ℝ} (hR : 0 < R) (ht : 0 < t) (hε : 0 < ε) :
    2 * |weightedHeatCross R t ψ| ≤
      ε⁻¹ * weightedHeatEnergy R t ψ +
        ε / R ^ 2 * ∫ x, smoothExpMask d R x * heatSmooth t ψ x ^ 2 := by
  have hX := integrable_heatSmooth_mul_sum_coordinateDerivative_smoothExpMask hψ hcψ hR ht
  have hE := integrable_smoothExpMask_mul_sum_heatSmooth_sq hψ hcψ hR ht
  have hW := integrable_smoothExpMask_mul_heatSmooth_sq hψ hcψ hR ht
  unfold weightedHeatCross weightedHeatEnergy
  calc 2 * |∫ x, heatSmooth t ψ x * ∑ j, coordinateDerivative j (smoothExpMask d R) x *
        heatSmooth t (coordinateDerivative j ψ) x|
      ≤ 2 * ∫ x, |heatSmooth t ψ x * ∑ j, coordinateDerivative j (smoothExpMask d R) x *
        heatSmooth t (coordinateDerivative j ψ) x| := by
        gcongr
        exact abs_integral_le_integral_abs
    _ = ∫ x, 2 * |heatSmooth t ψ x * ∑ j, coordinateDerivative j (smoothExpMask d R) x *
        heatSmooth t (coordinateDerivative j ψ) x| := (integral_const_mul _ _).symm
    _ ≤ ∫ x, (ε⁻¹ * (smoothExpMask d R x * ∑ j, heatSmooth t (coordinateDerivative j ψ) x ^ 2) +
          ε / R ^ 2 * (smoothExpMask d R x * heatSmooth t ψ x ^ 2)) :=
        integral_mono (hX.abs.const_mul 2) ((hE.const_mul _).add (hW.const_mul _)) fun x =>
          two_mul_abs_mul_sum_coordinateDerivative_smoothExpMask_le hR hε _ _ x
    _ = _ := by
        rw [integral_add (hE.const_mul _) (hW.const_mul _), integral_const_mul, integral_const_mul]

end TestFunction

/-! ## The absorption -/

/-- **The absorption** (proof of Lemma 4.19, Section 4.4), for abstract `W(t) = ∫ Ψ̃_R w(t)²`,
`E(t) = ∫ Ψ̃_R |∇w(t)|²`, `X(t) = ∫ w(t) ∇Ψ̃_R · ∇w(t)` and `W₀ = ∫ Ψ̃_R w(0)²`, on `(0, T]` with
`T ≤ R²`: if `E ≥ 0`, `W ≥ 0` is bounded, `2 |X| ≤ ε⁻¹ E + ε R⁻² W` for every `ε > 0`, and
`W(t) = W(T) + 2 ∫_t^T (E + X)` for `t ∈ (0, T]` and for `t = 0` (with `W₀` in place of `W(0)`),
then `W₀ ≤ 2 W(T) + 8 ∫_0^T E` and `∫_0^T E ≤ 3 W₀`. The supremum `S = sup_{(0,T]} W` is
absorbed, as `ε R⁻² ∫ W ≤ ε S`. -/
theorem multiscalePoincare_absorption {T R W₀ : ℝ} {W E X : ℝ → ℝ} (hT : 0 < T) (hR : 0 < R)
    (hTR : T ≤ R ^ 2) (hE0 : ∀ t ∈ Ioc 0 T, 0 ≤ E t) (hW0 : ∀ t ∈ Ioc 0 T, 0 ≤ W t)
    (hWB : BddAbove (W '' Ioc 0 T))
    (hX : ∀ t ∈ Ioc 0 T, ∀ ε : ℝ, 0 < ε → 2 * |X t| ≤ ε⁻¹ * E t + ε / R ^ 2 * W t)
    (hEi : IntegrableOn E (Ioc 0 T)) (hXi : IntegrableOn X (Ioc 0 T))
    (hid : ∀ t ∈ Ioc 0 T, W t = W T + 2 * ∫ s in t..T, (E s + X s))
    (hid₀ : W₀ = W T + 2 * ∫ s in (0 : ℝ)..T, (E s + X s)) :
    W₀ ≤ 2 * W T + 8 * (∫ s in (0 : ℝ)..T, E s) ∧ (∫ s in (0 : ℝ)..T, E s) ≤ 3 * W₀ := by
  set S := sSup (W '' Ioc 0 T) with hSdef
  set I := ∫ s in (0 : ℝ)..T, E s with hIdef
  have hTmem : T ∈ Ioc 0 T := ⟨hT, le_rfl⟩
  have hWS : ∀ t ∈ Ioc 0 T, W t ≤ S := fun t ht => le_csSup hWB (mem_image_of_mem W ht)
  have hS0 : 0 ≤ S := (hW0 T hTmem).trans (hWS T hTmem)
  have hR2 : 0 < R ^ 2 := by positivity
  have hII : ∀ {f : ℝ → ℝ}, IntegrableOn f (Ioc 0 T) → ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ T →
      IntervalIntegrable f volume a b := fun hf a b ha hab hb =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr (hf.mono_set (Ioc_subset_Ioc ha hb))
  -- the energy on a subinterval is at most `I`
  have hEI : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ T → ∫ s in a..b, E s ≤ I := fun ha hab hb =>
    intervalIntegral.integral_mono_interval ha hab hb
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall hE0))
      (hII hEi le_rfl hT.le le_rfl)
  -- Young's inequality integrated over a subinterval
  have hXab : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ T → ∀ ε : ℝ, 0 < ε →
      2 * |∫ s in a..b, X s| ≤ ε⁻¹ * (∫ s in a..b, E s) + ε * (1 / R ^ 2 * ((b - a) * S)) := by
    intro a b ha hab hb ε hε
    calc 2 * |∫ s in a..b, X s| ≤ 2 * ∫ s in a..b, |X s| := by
          gcongr
          exact intervalIntegral.abs_integral_le_integral_abs hab
      _ = ∫ s in a..b, 2 * |X s| := (intervalIntegral.integral_const_mul _ _).symm
      _ ≤ ∫ s in a..b, (ε⁻¹ * E s + ε / R ^ 2 * S) := by
          refine intervalIntegral.integral_mono_on_of_le_Ioo hab
            ((hII hXi ha hab hb).abs.const_mul 2)
            (((hII hEi ha hab hb).const_mul _).add intervalIntegrable_const) fun s hs => ?_
          have hs' : s ∈ Ioc 0 T := ⟨ha.trans_lt hs.1, hs.2.le.trans hb⟩
          refine (hX s hs' ε hε).trans ?_
          gcongr
          exact hWS s hs'
      _ = ε⁻¹ * (∫ s in a..b, E s) + ε * (1 / R ^ 2 * ((b - a) * S)) := by
          rw [intervalIntegral.integral_add ((hII hEi ha hab hb).const_mul _)
              intervalIntegrable_const, intervalIntegral.integral_const_mul,
              intervalIntegral.integral_const, smul_eq_mul]
          ring
  -- `(b - a) S / R² ≤ S` on `[0, T]`
  have hTS : ∀ {a b : ℝ}, 0 ≤ a → b ≤ T → 1 / R ^ 2 * ((b - a) * S) ≤ S := by
    intro a b ha hb
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hR2]
    have : b - a ≤ R ^ 2 := by linarith
    nlinarith
  have hsplit : ∀ {a : ℝ}, 0 ≤ a → a ≤ T →
      ∫ s in a..T, (E s + X s) = (∫ s in a..T, E s) + ∫ s in a..T, X s := fun ha haT =>
    intervalIntegral.integral_add (hII hEi ha haT le_rfl) (hII hXi ha haT le_rfl)
  have hne : (W '' Ioc 0 T).Nonempty := ⟨W T, mem_image_of_mem W hTmem⟩
  -- the upper bound for the supremum, with `ε = 1/2`
  have hSup : S ≤ 2 * W T + 8 * I := by
    have h : S ≤ W T + 4 * I + S / 2 := by
      refine csSup_le hne ?_
      rintro y ⟨t, ht, rfl⟩
      rw [hid t ht, hsplit ht.1.le ht.2]
      have h1 := hXab (a := t) (b := T) ht.1.le ht.2 le_rfl (1 / 2) (by norm_num)
      have h2 := hEI (a := t) (b := T) ht.1.le ht.2 le_rfl
      have h3 := hTS (a := t) (b := T) ht.1.le le_rfl
      have h5 := le_abs_self (∫ s in t..T, X s)
      rw [show ((1 : ℝ) / 2)⁻¹ = 2 by norm_num] at h1
      linarith
    linarith
  -- the upper bound for `W₀`
  have hW₀ : W₀ ≤ 2 * W T + 8 * I := by
    rw [hid₀, hsplit le_rfl hT.le]
    have h1 := hXab (a := 0) (b := T) le_rfl hT.le le_rfl (1 / 2) (by norm_num)
    have h3 := hTS (a := 0) (b := T) le_rfl le_rfl
    have h5 := le_abs_self (∫ s in (0 : ℝ)..T, X s)
    rw [show ((1 : ℝ) / 2)⁻¹ = 2 by norm_num] at h1
    linarith
  refine ⟨hW₀, ?_⟩
  -- the supremum is at most `2 W₀`, from the identity between `0` and `t`, with `ε = 1/2`
  have hSup₀ : S ≤ 2 * W₀ := by
    have h : S ≤ W₀ + S / 2 := by
      refine csSup_le hne ?_
      rintro y ⟨t, ht, rfl⟩
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hII (hEi.add hXi) le_rfl ht.1.le ht.2) (hII (hEi.add hXi) ht.1.le ht.2 le_rfl)
      have hfwd : W t = W₀ - 2 * ((∫ s in (0 : ℝ)..t, E s) + ∫ s in (0 : ℝ)..t, X s) := by
        rw [← intervalIntegral.integral_add (hII hEi le_rfl ht.1.le ht.2)
          (hII hXi le_rfl ht.1.le ht.2)]
        simp only [Pi.add_apply] at hadd
        rw [hid t ht, hid₀, ← hadd]
        ring
      rw [hfwd]
      have h1 := hXab (a := 0) (b := t) le_rfl ht.1.le ht.2 (1 / 2) (by norm_num)
      have h3 := hTS (a := 0) (b := t) le_rfl ht.2
      have h4 := neg_abs_le (∫ s in (0 : ℝ)..t, X s)
      rw [show ((1 : ℝ) / 2)⁻¹ = 2 by norm_num] at h1
      linarith
    linarith
  -- the energy bound, from the identity from time `0` with `ε = 1`
  rw [hid₀, hsplit le_rfl hT.le]
  have h1 := hXab (a := 0) (b := T) le_rfl hT.le le_rfl 1 one_pos
  have h3 := hTS (a := 0) (b := T) le_rfl le_rfl
  have h4 := neg_abs_le (∫ s in (0 : ℝ)..T, X s)
  have hWT := hW0 T hTmem
  rw [inv_one, one_mul, one_mul] at h1
  rw [hid₀, hsplit le_rfl hT.le] at hSup₀
  linarith

/-! ## Integrability in time -/

/-- `t ↦ ∫ Ψ̃_R g(t)` is integrable on `(a, b]`, `0 ≤ a`, for `g` jointly measurable and bounded on
`(0, ∞) × ℝ^d`. -/
theorem integrableOn_integral_smoothExpMask_mul {R a b : ℝ} (hR : 0 < R) (ha : 0 ≤ a)
    {g : ℝ → Vec d → ℝ} (hg : StronglyMeasurable (Function.uncurry g)) {K : ℝ}
    (hK : ∀ t, 0 < t → ∀ x, |g t x| ≤ K) :
    IntegrableOn (fun t => ∫ x, smoothExpMask d R x * g t x) (Ioc a b) := by
  have : IsFiniteMeasure (volume.restrict (Ioc a b)) := by
    rw [isFiniteMeasure_restrict, Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  have hdom : Integrable (fun p : ℝ × Vec d => K * smoothExpMask d R p.2)
      ((volume.restrict (Ioc a b)).prod volume) :=
    (integrable_const _).mul_prod (integrable_smoothExpMask hR)
  have hmeas : AEStronglyMeasurable (Function.uncurry fun (t : ℝ) (x : Vec d) =>
      smoothExpMask d R x * g t x) ((volume.restrict (Ioc a b)).prod volume) :=
    ((((continuous_smoothExpMask R).comp continuous_snd).stronglyMeasurable).mul
      hg).aestronglyMeasurable
  have hint : Integrable (Function.uncurry fun (t : ℝ) (x : Vec d) => smoothExpMask d R x * g t x)
      ((volume.restrict (Ioc a b)).prod volume) := by
    refine hdom.mono' hmeas ?_
    have hprod : (volume.restrict (Ioc a b)).prod (volume : Measure (Vec d)) =
        ((volume : Measure ℝ).prod (volume : Measure (Vec d))).restrict (Ioc a b ×ˢ univ) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    rw [hprod]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with p hp
    have hΨ0 := (smoothExpMask_pos hR p.2).le
    simp only [Function.uncurry, Real.norm_eq_abs, abs_mul, abs_of_nonneg hΨ0]
    rw [mul_comm K]
    exact mul_le_mul_of_nonneg_left (hK p.1 (ha.trans_lt hp.1.1) p.2) hΨ0
  exact hint.integral_prod_left

section TestFunction

variable {ψ : Vec d → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ)

include hψ hcψ

/-- `t ↦ ∫ Ψ̃_R w(t)²` is integrable on `(a, b]`, `0 ≤ a`. -/
theorem integrableOn_integral_smoothExpMask_mul_heatSmooth_sq {R a b : ℝ} (hR : 0 < R)
    (ha : 0 ≤ a) :
    IntegrableOn (fun t => ∫ x, smoothExpMask d R x * heatSmooth t ψ x ^ 2) (Ioc a b) := by
  obtain ⟨M, -, hM⟩ := exists_abs_heatSmooth_le (⟨hψ, hcψ⟩ : IsSmoothCompact ψ)
  refine integrableOn_integral_smoothExpMask_mul (g := fun t x => heatSmooth t ψ x ^ 2) hR ha
    (K := M ^ 2) ?_ fun t ht x => ?_
  · exact (((stronglyMeasurable_heatSmooth_uncurry hψ.continuous.measurable).measurable.comp
      measurable_swap).pow_const 2).stronglyMeasurable
  · rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hM t ht x) 2

/-- The weighted energy `t ↦ ∫ Ψ̃_R |∇w(t)|²` is integrable on `(a, b]`, `0 ≤ a`. -/
theorem integrableOn_weightedHeatEnergy {R a b : ℝ} (hR : 0 < R) (ha : 0 ≤ a) :
    IntegrableOn (fun t => weightedHeatEnergy R t ψ) (Ioc a b) := by
  have hs : IsSmoothCompact ψ := ⟨hψ, hcψ⟩
  choose M hM0 hM using fun j : Fin d => exists_abs_heatSmooth_le (hs.coordinateDerivative j)
  refine integrableOn_integral_smoothExpMask_mul
    (g := fun t x => ∑ j, heatSmooth t (coordinateDerivative j ψ) x ^ 2) hR ha
    (K := ∑ j, M j ^ 2) ?_ fun t ht x => ?_
  · refine Measurable.stronglyMeasurable ?_
    exact Finset.measurable_sum _ fun j _ =>
      ((stronglyMeasurable_heatSmooth_uncurry
        (hs.coordinateDerivative j).1.continuous.measurable).measurable.comp
          measurable_swap).pow_const 2
  · rw [abs_of_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg _)]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hM j t ht x) 2

/-- The cross term `t ↦ ∫ w(t) ∇Ψ̃_R · ∇w(t)` is integrable on `(a, b]`, `0 ≤ a`. -/
theorem integrableOn_weightedHeatCross {R a b : ℝ} (hR : 0 < R) (ha : 0 ≤ a) :
    IntegrableOn (fun t => weightedHeatCross R t ψ) (Ioc a b) := by
  refine ((integrableOn_weightedHeatEnergy_add_cross hψ hcψ (b := b) hR ha).sub
    (integrableOn_weightedHeatEnergy hψ hcψ hR ha)).congr_fun
      (fun t _ => add_sub_cancel_left _ _) measurableSet_Ioc

/-! ## Inequality (4.72) and the weighted energy bound with the smooth weight -/

/-- The absorption applied to the heat extension of `ψ`, for `0 < T ≤ R²`:
`∫ Ψ̃_R ψ² ≤ 2 ∫ Ψ̃_R w(T)² + 8 ∫_0^T E` and `∫_0^T E ≤ 3 ∫ Ψ̃_R ψ²`. -/
theorem integral_smoothExpMask_mul_sq_le_and {R T : ℝ} (hR : 0 < R) (hT : 0 < T)
    (hTR : T ≤ R ^ 2) :
    (∫ x, smoothExpMask d R x * ψ x ^ 2) ≤
        2 * (∫ x, smoothExpMask d R x * heatSmooth T ψ x ^ 2) +
          8 * (∫ t in (0 : ℝ)..T, weightedHeatEnergy R t ψ) ∧
      (∫ t in (0 : ℝ)..T, weightedHeatEnergy R t ψ) ≤ 3 * ∫ x, smoothExpMask d R x * ψ x ^ 2 := by
  obtain ⟨M, -, hM⟩ := exists_abs_heatSmooth_le (⟨hψ, hcψ⟩ : IsSmoothCompact ψ)
  refine multiscalePoincare_absorption
    (W := fun t => ∫ x, smoothExpMask d R x * heatSmooth t ψ x ^ 2)
    (X := fun t => weightedHeatCross R t ψ) hT hR hTR (fun t ht => ?_) (fun t ht => ?_) ?_
    (fun t ht ε hε => two_mul_abs_weightedHeatCross_le hψ hcψ hR ht.1 hε)
    (integrableOn_weightedHeatEnergy hψ hcψ hR le_rfl)
    (integrableOn_weightedHeatCross hψ hcψ hR le_rfl) (fun t ht => ?_)
    (integral_smoothExpMask_mul_sq_eq hψ hcψ hR hT)
  · exact integral_nonneg fun x => mul_nonneg (smoothExpMask_pos hR x).le
      (Finset.sum_nonneg fun j _ => sq_nonneg _)
  · exact integral_nonneg fun x => mul_nonneg (smoothExpMask_pos hR x).le (sq_nonneg _)
  · refine ⟨M ^ 2 * ∫ x, smoothExpMask d R x, ?_⟩
    rintro y ⟨t, ht, rfl⟩
    rw [← integral_const_mul]
    refine integral_mono (integrable_smoothExpMask_mul_heatSmooth_sq hψ hcψ hR ht.1)
      ((integrable_smoothExpMask hR).const_mul _) fun x => ?_
    have hΨ0 := (smoothExpMask_pos hR x).le
    have h2 : heatSmooth t ψ x ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hM t ht.1 x) 2
    simp only
    rw [mul_comm (M ^ 2)]
    exact mul_le_mul_of_nonneg_left h2 hΨ0
  · have h := integral_smoothExpMask_mul_heatSmooth_sq_sub_eq hψ hcψ hR ht.1 ht.2
    linarith

/-- **Inequality (4.72) with the smooth weight**, for smooth compactly supported `ψ` and
`0 < T ≤ R²`: `∫ Ψ̃_R ψ² ≤ 2 ∫ Ψ̃_R w(T)² + 8 ∫_0^T ∫ Ψ̃_R |∇w(t)|² dt`. -/
theorem integral_smoothExpMask_mul_sq_le {R T : ℝ} (hR : 0 < R) (hT : 0 < T) (hTR : T ≤ R ^ 2) :
    (∫ x, smoothExpMask d R x * ψ x ^ 2) ≤
      2 * (∫ x, smoothExpMask d R x * heatSmooth T ψ x ^ 2) +
        8 * ∫ t in (0 : ℝ)..T, weightedHeatEnergy R t ψ :=
  (integral_smoothExpMask_mul_sq_le_and hψ hcψ hR hT hTR).1

/-- **The weighted energy bound with the smooth weight**, for smooth compactly supported `ψ` and
`0 < T ≤ R²`: `∫_0^T ∫ Ψ̃_R |∇w(t)|² dt ≤ 3 ∫ Ψ̃_R ψ²`. -/
theorem integral_weightedHeatEnergy_le {R T : ℝ} (hR : 0 < R) (hT : 0 < T) (hTR : T ≤ R ^ 2) :
    ∫ t in (0 : ℝ)..T, weightedHeatEnergy R t ψ ≤ 3 * ∫ x, smoothExpMask d R x * ψ x ^ 2 :=
  (integral_smoothExpMask_mul_sq_le_and hψ hcψ hR hT hTR).2

end TestFunction

/-! ## From the smooth weight to the weight `Ψ_R` of (4.71), in lower integrals -/

/-- `Ψ_R ≤ e Ψ̃_R`. -/
theorem expMask_le_exp_one_mul_smoothExpMask {R : ℝ} (hR : 0 < R) (x : Vec d) :
    expMask d R x ≤ Real.exp 1 * smoothExpMask d R x := by
  have h := exp_neg_one_mul_expMask_le_smoothExpMask hR x
  calc expMask d R x = Real.exp 1 * (Real.exp (-1) * expMask d R x) := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp 1 * smoothExpMask d R x := by gcongr

/-- `∫ Ψ̃_R g ≤ ∫⁻ Ψ_R g` for `g ≥ 0` with `Ψ̃_R g` integrable. -/
theorem ofReal_integral_smoothExpMask_mul_le {R : ℝ} (hR : 0 < R) {g : Vec d → ℝ}
    (hg : ∀ x, 0 ≤ g x) (hi : Integrable (fun x => smoothExpMask d R x * g x)) :
    ENNReal.ofReal (∫ x, smoothExpMask d R x * g x) ≤
      ∫⁻ x, ENNReal.ofReal (expMask d R x * g x) := by
  rw [ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun x => mul_nonneg (smoothExpMask_pos hR x).le (hg x))]
  exact lintegral_mono fun x => ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (smoothExpMask_le_expMask hR x) (hg x))

/-- `∫⁻ Ψ_R g ≤ e ∫ Ψ̃_R g` for `g ≥ 0` with `Ψ̃_R g` integrable. -/
theorem lintegral_expMask_mul_le_ofReal_integral {R : ℝ} (hR : 0 < R) {g : Vec d → ℝ}
    (hg : ∀ x, 0 ≤ g x) (hi : Integrable (fun x => smoothExpMask d R x * g x)) :
    ∫⁻ x, ENNReal.ofReal (expMask d R x * g x) ≤
      ENNReal.ofReal (Real.exp 1) * ENNReal.ofReal (∫ x, smoothExpMask d R x * g x) := by
  rw [ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun x => mul_nonneg (smoothExpMask_pos hR x).le (hg x)),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x => ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos 1).le, ← mul_assoc]
  exact ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (expMask_le_exp_one_mul_smoothExpMask hR x) (hg x))

section TestFunction

variable {ψ : Vec d → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ)

include hψ hcψ

/-- The weighted energy at `t > 0` in the form of Lemma 4.19: `|∇w(t)|² = ∑ⱼ (∂ⱼ w(t))²` with
`∂ⱼ (Φ(t) ∗ ψ) = Φ(t) ∗ ∂ⱼψ` (`coordinateDerivative_heatSmooth`). -/
theorem weightedHeatEnergy_eq {R t : ℝ} (ht : 0 < t) :
    weightedHeatEnergy R t ψ =
      ∫ x, smoothExpMask d R x * ∑ j, coordinateDerivative j (heatSmooth t ψ) x ^ 2 := by
  simp only [weightedHeatEnergy, coordinateDerivative_heatSmooth ht hψ hcψ]

/-- `∫_0^T E` as a lower integral in time, with the weight `Ψ_R` in space:
`∫_0^T E ≤ ∫⁻_{(0,T]} ∫⁻ Ψ_R |∇w(t)|²`. -/
theorem ofReal_integral_weightedHeatEnergy_le {R T : ℝ} (hR : 0 < R) (hT : 0 ≤ T) :
    ENNReal.ofReal (∫ t in (0 : ℝ)..T, weightedHeatEnergy R t ψ) ≤
      ∫⁻ t in Ioc 0 T, ∫⁻ y, ENNReal.ofReal
        (expMask d R y * ∑ j, coordinateDerivative j (heatSmooth t ψ) y ^ 2) := by
  rw [intervalIntegral.integral_of_le hT,
    ofReal_integral_eq_lintegral_ofReal (integrableOn_weightedHeatEnergy hψ hcψ hR le_rfl)
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht =>
        integral_nonneg fun x => mul_nonneg (smoothExpMask_pos hR x).le
          (Finset.sum_nonneg fun j _ => sq_nonneg _)))]
  refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioc).mpr
    (Eventually.of_forall fun t ht => ?_))
  rw [weightedHeatEnergy_eq hψ hcψ ht.1]
  refine ofReal_integral_smoothExpMask_mul_le hR (fun x => Finset.sum_nonneg fun j _ => sq_nonneg _)
    ?_
  have h := integrable_smoothExpMask_mul_sum_heatSmooth_sq hψ hcψ hR ht.1
  simp only [← coordinateDerivative_heatSmooth ht.1 hψ hcψ] at h
  exact h

/-- `∫⁻_{(0,T]} ∫⁻ Ψ_R |∇w(t)|² ≤ e ∫_0^T E`. -/
theorem lintegral_expMask_mul_sum_sq_le {R T : ℝ} (hR : 0 < R) (hT : 0 ≤ T) :
    ∫⁻ t in Ioc 0 T, ∫⁻ y, ENNReal.ofReal
        (expMask d R y * ∑ j, coordinateDerivative j (heatSmooth t ψ) y ^ 2) ≤
      ENNReal.ofReal (Real.exp 1) *
        ENNReal.ofReal (∫ t in (0 : ℝ)..T, weightedHeatEnergy R t ψ) := by
  rw [intervalIntegral.integral_of_le hT,
    ofReal_integral_eq_lintegral_ofReal (integrableOn_weightedHeatEnergy hψ hcψ hR le_rfl)
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht =>
        integral_nonneg fun x => mul_nonneg (smoothExpMask_pos hR x).le
          (Finset.sum_nonneg fun j _ => sq_nonneg _))),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioc).mpr
    (Eventually.of_forall fun t ht => ?_))
  rw [weightedHeatEnergy_eq hψ hcψ ht.1]
  refine lintegral_expMask_mul_le_ofReal_integral hR
    (fun x => Finset.sum_nonneg fun j _ => sq_nonneg _) ?_
  have h := integrable_smoothExpMask_mul_sum_heatSmooth_sq hψ hcψ hR ht.1
  simp only [← coordinateDerivative_heatSmooth ht.1 hψ hcψ] at h
  exact h

end TestFunction

/-! ## Lemma 4.19 for smooth compactly supported data -/

/-- **Lemma 4.19 for smooth compactly supported data** (multiscale Poincaré inequality, heat kernel
version, (4.72)): there is `C` such that for every `R > 0`, `σ ∈ (0, 1]` and every smooth compactly
supported `ψ`, with `w(t) = Φ(t) ∗ ψ`,
`∫ Ψ_R ψ² ≤ C ∫ Ψ_R w((σR)²)² + C ∫₀^{(σR)²} ∫ Ψ_R |∇w(t)|² dt`, in the lower-integral form of
`lemma_4_19`. A library lemma for the density argument; `C = 8e`. -/
theorem lemma_4_19_smooth :
    ∃ C : ℝ, 0 < C ∧ ∀ (R σ : ℝ), 0 < R → 0 < σ → σ ≤ 1 →
      ∀ ψ : Vec d → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        ∫⁻ y, ENNReal.ofReal (expMask d R y * ψ y ^ 2) ≤
          ENNReal.ofReal C * (∫⁻ y, ENNReal.ofReal
              (expMask d R y * heatSmooth ((σ * R) ^ 2) ψ y ^ 2)) +
          ENNReal.ofReal C * (∫⁻ t in Set.Ioc (0 : ℝ) ((σ * R) ^ 2), ∫⁻ y, ENNReal.ofReal
              (expMask d R y * ∑ j, coordinateDerivative j (heatSmooth t ψ) y ^ 2)) := by
  refine ⟨8 * Real.exp 1, by positivity, fun R σ hR hσ hσ1 ψ hψ hcψ => ?_⟩
  set T := (σ * R) ^ 2 with hTdef
  have hT : 0 < T := by positivity
  have hTR : T ≤ R ^ 2 := by
    rw [hTdef, mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg R) (pow_le_one₀ hσ.le hσ1)
  set I := ∫ t in (0 : ℝ)..T, weightedHeatEnergy R t ψ with hIdef
  have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg hT.le fun t ht =>
    integral_nonneg fun x => mul_nonneg (smoothExpMask_pos hR x).le
      (Finset.sum_nonneg fun j _ => sq_nonneg _)
  have hWT0 : 0 ≤ ∫ x, smoothExpMask d R x * heatSmooth T ψ x ^ 2 :=
    integral_nonneg fun x => mul_nonneg (smoothExpMask_pos hR x).le (sq_nonneg _)
  have hmain := integral_smoothExpMask_mul_sq_le hψ hcψ hR hT hTR
  have hA := ofReal_integral_smoothExpMask_mul_le hR (g := fun y => heatSmooth T ψ y ^ 2)
    (fun x => sq_nonneg _) (integrable_smoothExpMask_mul_heatSmooth_sq hψ hcψ hR hT)
  have hB := ofReal_integral_weightedHeatEnergy_le hψ hcψ hR hT.le
  rw [← hIdef] at hB
  calc ∫⁻ y, ENNReal.ofReal (expMask d R y * ψ y ^ 2)
      ≤ ENNReal.ofReal (Real.exp 1) *
          ENNReal.ofReal (∫ x, smoothExpMask d R x * ψ x ^ 2) :=
        lintegral_expMask_mul_le_ofReal_integral hR (g := fun y => ψ y ^ 2)
          (fun x => sq_nonneg _) (integrable_smoothExpMask_mul_sq hψ hcψ hR)
    _ ≤ ENNReal.ofReal (Real.exp 1) * (ENNReal.ofReal 2 *
          ENNReal.ofReal (∫ x, smoothExpMask d R x * heatSmooth T ψ x ^ 2) +
          ENNReal.ofReal 8 * ENNReal.ofReal I) := by
        gcongr
        rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal hmain
    _ = ENNReal.ofReal (Real.exp 1 * 2) *
          ENNReal.ofReal (∫ x, smoothExpMask d R x * heatSmooth T ψ x ^ 2) +
        ENNReal.ofReal (Real.exp 1 * 8) * ENNReal.ofReal I := by
        rw [mul_add, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos 1).le,
          ← ENNReal.ofReal_mul (Real.exp_pos 1).le]
    _ ≤ _ := by
        have he := Real.exp_pos 1
        exact add_le_add (mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) hA)
          (mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) hB)

/-- **The weighted energy bound for smooth compactly supported data** (proof of Lemma 4.19,
Section 4.4), in the lower-integral form of `lemma_4_19`: there is `C` such that for every `R > 0`,
`σ ∈ (0, 1]` and every smooth compactly supported `ψ`, with `w(t) = Φ(t) ∗ ψ`,
`∫₀^{(σR)²} ∫ Ψ_R |∇w(t)|² dt ≤ C ∫ Ψ_R ψ²`; `C = 3e`. -/
theorem lemma_4_19_smooth_energy :
    ∃ C : ℝ, 0 < C ∧ ∀ (R σ : ℝ), 0 < R → 0 < σ → σ ≤ 1 →
      ∀ ψ : Vec d → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        ∫⁻ t in Set.Ioc (0 : ℝ) ((σ * R) ^ 2), ∫⁻ y, ENNReal.ofReal
            (expMask d R y * ∑ j, coordinateDerivative j (heatSmooth t ψ) y ^ 2) ≤
          ENNReal.ofReal C * ∫⁻ y, ENNReal.ofReal (expMask d R y * ψ y ^ 2) := by
  refine ⟨3 * Real.exp 1, by positivity, fun R σ hR hσ hσ1 ψ hψ hcψ => ?_⟩
  set T := (σ * R) ^ 2 with hTdef
  have hT : 0 < T := by positivity
  have hTR : T ≤ R ^ 2 := by
    rw [hTdef, mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg R) (pow_le_one₀ hσ.le hσ1)
  have hE := integral_weightedHeatEnergy_le hψ hcψ hR hT hTR
  have hW := ofReal_integral_smoothExpMask_mul_le hR (g := fun y => ψ y ^ 2)
    (fun x => sq_nonneg _) (integrable_smoothExpMask_mul_sq hψ hcψ hR)
  calc ∫⁻ t in Set.Ioc (0 : ℝ) T, ∫⁻ y, ENNReal.ofReal
          (expMask d R y * ∑ j, coordinateDerivative j (heatSmooth t ψ) y ^ 2)
      ≤ ENNReal.ofReal (Real.exp 1) *
          ENNReal.ofReal (∫ t in (0 : ℝ)..T, weightedHeatEnergy R t ψ) :=
        lintegral_expMask_mul_sum_sq_le hψ hcψ hR hT.le
    _ ≤ ENNReal.ofReal (Real.exp 1) *
          (ENNReal.ofReal 3 * ENNReal.ofReal (∫ x, smoothExpMask d R x * ψ x ^ 2)) := by
        gcongr
        rw [← ENNReal.ofReal_mul (by norm_num)]
        exact ENNReal.ofReal_le_ofReal hE
    _ ≤ ENNReal.ofReal (3 * Real.exp 1) * ∫⁻ y, ENNReal.ofReal (expMask d R y * ψ y ^ 2) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos 1).le, mul_comm (Real.exp 1)]
        gcongr

end QSH

end
