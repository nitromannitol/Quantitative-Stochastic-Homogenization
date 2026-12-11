import QuantitativeStochasticHomogenization.Ch08.Sec03.InteriorParabolicMeyersProof
import QuantitativeStochasticHomogenization.Ch08.Sec03.Statements
import QuantitativeStochasticHomogenization.Ch08.Sec05.CentredCaccioppoli
import QuantitativeStochasticHomogenization.Ch07.Sec01.Lemma76
import QuantitativeStochasticHomogenization.Ch03.Sec04.EuclideanNormToLp

/-!
# The interior parabolic Meyers estimate in the form (3.14)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 8.3: `interior_parabolic_meyers_statement`, the parabolic analogue of (3.14) used in the
proof of Theorem 8.7: for a solution of `∂ₜu - ∇·(a∇u) = 0` in `Q_R`,
`‖∇u‖_{L̲^{2+δ}(Q_{R/2})} ≤ C R⁻¹ ‖u - (u)_{Q_R}‖_{L̲²(Q_R)}`.

The route is that of (3.14) in the proof of Proposition 3.2, from the divergence form
`interior_parabolic_meyers_divergence` (with `F = 0`) and the Caccioppoli inequality:
* `Q_{R/2}` is covered by the `16 |T|` cylinders `Q_{R/8}(t_k, R z)`, `t_k = -k (R/8)²`,
  `k < 16`, with `T` the finite cover of `B_{1/2}` by balls `B_{1/8}(z)`, `|z| ≤ 1/2`
  (`exists_finset_ball_cover_half`); each `Q_{R/2}(t_k, R z)` lies in `Q_R`;
* on each, the divergence form applied to the translate of `u` gives
  `‖∇u‖_{L̲^{2+δ}(Q_{R/8}(t_k, R z))} ≤ C ‖∇u‖_{L̲²(Q_{R/4}(t_k, R z))}`
  (`interior_parabolic_meyers_translated`);
* the Caccioppoli inequality (Lemma 8.1, `parabolicCaccioppoli_energy_cylinderAt`) with the
  constant `c = (u)_{Q_R}` bounds `‖∇u‖_{L̲²(Q_{R/4}(t_k, R z))}` by `C R⁻¹ ‖u - c‖_{L̲²(Q_R)}`.

The solution is given on the open time interval `(-R², 0)`, while the Caccioppoli inequality
is stated on cylinders closed at the top. For cylinders reaching `t = 0` it is applied at the
tops `t - h`, `h > 0`, and `h → 0` by monotone convergence (`lintegral_grad_sq_top_le`).
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

open InteriorMeyers

variable {d : ℕ}

/-! ## Translation of the normalized norms -/

/-- The normalized `L^p` norm is invariant under the space-time translation. -/
theorem spaceTimeMeanLpNorm_comp_spaceTimeShift (x₀ : Vec d) (t₀ : ℝ) (V : Set (Vec d × ℝ))
    (p : ℝ≥0∞) (f : Vec d × ℝ → ℝ) :
    spaceTimeMeanLpNorm (spaceTimeShift x₀ t₀ ⁻¹' V) p (fun z => f (spaceTimeShift x₀ t₀ z)) =
      spaceTimeMeanLpNorm V p f := by
  have hmp := measurePreserving_spaceTimeShift x₀ t₀
  have hme := measurableEmbedding_spaceTimeShift x₀ t₀
  have hvol : volume (spaceTimeShift x₀ t₀ ⁻¹' V) = volume V := hmp.measure_preimage_emb hme V
  have hmap : Measure.map (spaceTimeShift x₀ t₀)
      ((volume V)⁻¹ • volume.restrict (spaceTimeShift x₀ t₀ ⁻¹' V)) =
      (volume V)⁻¹ • volume.restrict V := by
    rw [Measure.map_smul, ← hme.restrict_map volume V, hmp.map_eq]
    all_goals exact hme.measurable.aemeasurable
  unfold spaceTimeMeanLpNorm
  rw [hvol, ← hmap, hme.eLpNorm_map_measure]
  rfl

theorem spaceTimeMeanLpNorm_cylinder_translate (x₀ : Vec d) (t₀ ρ : ℝ) (p : ℝ≥0∞)
    (f : Vec d × ℝ → ℝ) :
    spaceTimeMeanLpNorm (parabolicCylinder d ρ) p (fun z => f (spaceTimeShift x₀ t₀ z)) =
      spaceTimeMeanLpNorm (ball x₀ ρ ×ˢ Ioc (t₀ - ρ ^ 2) t₀) p f := by
  rw [← spaceTimeMeanLpNorm_comp_spaceTimeShift x₀ t₀ (ball x₀ ρ ×ˢ Ioc (t₀ - ρ ^ 2) t₀) p f,
    preimage_spaceTimeShift_cylinder]
  rfl

/-! ## Elementary facts on balls, cylinders and norms -/

theorem ball_subset_ball_zero_of_add_le {x : Vec d} {ρ R : ℝ} (h : euclideanNorm x + ρ ≤ R) :
    ball x ρ ⊆ ball 0 R := by
  intro y hy
  have hy' : euclideanNorm (y - x) < ρ := hy
  show euclideanNorm (y - 0) < R
  rw [sub_zero]
  have htri := euclideanNorm_add_le (y - x) x
  rw [sub_add_cancel] at htri
  linarith

/-- The volume of `B_r(x) × (a, b]` is `r^d (b - a) |B_1|`. -/
theorem volume_ball_prod_Ioc_eq_mul (x : Vec d) {r : ℝ} (hr : 0 < r) (a b : ℝ) :
    volume (ball x r ×ˢ Ioc a b) =
      ENNReal.ofReal (r ^ d * (b - a)) * volume (ball (0 : Vec d) 1) := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, volume_ball_eq_ofReal_pow_mul x hr,
    Real.volume_Ioc, ENNReal.ofReal_mul (by positivity), mul_right_comm]

theorem ofReal_mul_inv_mul_ofReal_mul {ω : ℝ≥0∞} (hω0 : ω ≠ 0) (hωt : ω ≠ ⊤) {α β : ℝ}
    (hα : 0 < α) :
    (ENNReal.ofReal α * ω)⁻¹ * (ENNReal.ofReal β * ω) = ENNReal.ofReal (β / α) := by
  rw [← ENNReal.div_eq_inv_mul, ENNReal.mul_div_mul_right _ _ hω0 hωt,
    ENNReal.ofReal_div_of_pos hα]

theorem enorm_euclideanNorm_rpow_two (v : Vec d) :
    ‖euclideanNorm v‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (euclideanSq v) := by
  have hn : 0 ≤ euclideanNorm v := Real.sqrt_nonneg _
  rw [Real.enorm_of_nonneg hn, ENNReal.ofReal_rpow_of_nonneg hn (by norm_num), Real.rpow_two]
  exact congrArg ENNReal.ofReal (Real.sq_sqrt (euclideanSq_nonneg _))

/-- `‖|G|‖_{L̲²(Q)} ≤ y` from `|Q|⁻¹ ∫_Q |G|² ≤ y²`. -/
theorem spaceTimeMeanLpNorm_two_le_of_lintegral {Q : Set (Vec d × ℝ)} {G : Vec d × ℝ → Vec d}
    (hG : AEStronglyMeasurable (fun z => euclideanNorm (G z)) (volume.restrict Q)) {y : ℝ}
    (hy : 0 ≤ y)
    (hB : (volume Q)⁻¹ * ∫⁻ z in Q, ENNReal.ofReal (euclideanSq (G z)) ≤ ENNReal.ofReal (y ^ 2)) :
    spaceTimeMeanLpNorm Q 2 (fun z => euclideanNorm (G z)) ≤ ENNReal.ofReal y := by
  rw [meanNorm_two_eq_of_aesm hG]
  simp_rw [enorm_euclideanNorm_rpow_two]
  calc _ ≤ ENNReal.ofReal (y ^ 2) ^ (1 / (2 : ℝ)) := ENNReal.rpow_le_rpow hB (by norm_num)
    _ = ENNReal.ofReal y := by
      rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg y) (by norm_num), ← Real.sqrt_eq_rpow,
        Real.sqrt_sq hy]

/-- `∫_V g² = |V| ‖g‖²_{L̲²(V)}`. -/
theorem lintegral_sq_eq_volume_mul_scalarRms_sq {V : Set (Vec d × ℝ)} (hV0 : volume V ≠ 0)
    (hVt : volume V ≠ ⊤) {g : Vec d × ℝ → ℝ} (hg : IntegrableOn (fun z => g z ^ 2) V) :
    ∫⁻ z in V, ENNReal.ofReal (g z ^ 2) =
      volume V * ENNReal.ofReal (scalarRms volume V g ^ 2) := by
  rw [scalarRms, setAverage_eq, smul_eq_mul,
    Real.sq_sqrt (mul_nonneg (inv_nonneg.2 measureReal_nonneg)
      (integral_nonneg fun _ => sq_nonneg _)),
    ENNReal.ofReal_mul (inv_nonneg.2 measureReal_nonneg),
    ← ofReal_integral_eq_lintegral_ofReal hg (ae_of_all _ fun _ => sq_nonneg _), ← mul_assoc,
    measureReal_def, ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hV0 hVt),
    ENNReal.ofReal_toReal hVt, ENNReal.mul_inv_cancel hV0 hVt, one_mul]

/-! ## The finite cover of `Q_{R/2}` -/

/-- **`Q_{R/2}` is covered by the cylinders `Q_{R/8}(t_k, R z)`**, `z ∈ T`, `t_k = -k (R/8)²`,
`k < 16`, when the balls `B_{1/8}(z)`, `z ∈ T`, cover `B_{1/2}`. -/
theorem parabolicCylinder_half_subset_iUnion {R : ℝ} (hR : 0 < R) {T : Finset (Vec d)}
    (hT : ball (0 : Vec d) (1 / 2) ⊆ ⋃ i : T, ball (i : Vec d) (1 / 8)) :
    parabolicCylinder d (R / 2) ⊆ ⋃ j : T × Fin 16,
      ball (R • (j.1 : Vec d)) (R / 8) ×ˢ
        Ioc (-((j.2 : ℕ) : ℝ) * (R / 8) ^ 2 - (R / 8) ^ 2) (-((j.2 : ℕ) : ℝ) * (R / 8) ^ 2) := by
  rintro ⟨y, τ⟩ ⟨hy, hτ1, hτ2⟩
  have hy0 : euclideanNorm (y - 0) < R / 2 := hy
  rw [sub_zero] at hy0
  have hy' : R⁻¹ • y ∈ ball (0 : Vec d) (1 / 2) := by
    show euclideanNorm (R⁻¹ • y - 0) < 1 / 2
    rw [sub_zero, euclideanNorm_smul_abs, abs_of_pos (inv_pos.2 hR), inv_mul_lt_iff₀ hR]
    linarith
  obtain ⟨⟨i, hi⟩, hyi⟩ := mem_iUnion.1 (hT hy')
  have hyi' : euclideanNorm (R⁻¹ • y - i) < 1 / 8 := hyi
  have hball : y ∈ ball (R • i) (R / 8) := by
    show euclideanNorm (y - R • i) < R / 8
    have e : y - R • i = R • (R⁻¹ • y - i) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
    rw [e, euclideanNorm_smul_abs, abs_of_pos hR]
    nlinarith
  have hs2 : 0 < (R / 8) ^ 2 := by positivity
  have hτ1' : -(R / 2) ^ 2 < τ := hτ1
  have hq0 : 0 ≤ -τ / (R / 8) ^ 2 := div_nonneg (by linarith) hs2.le
  have hq16 : -τ / (R / 8) ^ 2 < 16 := by
    rw [div_lt_iff₀ hs2]
    nlinarith
  have hk16 : ⌊-τ / (R / 8) ^ 2⌋₊ < 16 := (Nat.floor_lt hq0).2 (by exact_mod_cast hq16)
  have hk1 : (⌊-τ / (R / 8) ^ 2⌋₊ : ℝ) ≤ -τ / (R / 8) ^ 2 := Nat.floor_le hq0
  have hk2 : -τ / (R / 8) ^ 2 < (⌊-τ / (R / 8) ^ 2⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ hs2] at hk1
  rw [div_lt_iff₀ hs2] at hk2
  refine mem_iUnion.2 ⟨(⟨i, hi⟩, ⟨⌊-τ / (R / 8) ^ 2⌋₊, hk16⟩), hball, ?_, ?_⟩
  · show -((⌊-τ / (R / 8) ^ 2⌋₊ : ℕ) : ℝ) * (R / 8) ^ 2 - (R / 8) ^ 2 < τ
    nlinarith
  · show τ ≤ -((⌊-τ / (R / 8) ^ 2⌋₊ : ℕ) : ℝ) * (R / 8) ^ 2
    nlinarith

/-- The normalized `L^s` norm on `V` from bounds on finitely many cylinders covering `V`, each
of volume at most `|V|`. -/
theorem spaceTimeMeanLpNorm_le_of_cover {ι : Type*} [Fintype ι] {V : Set (Vec d × ℝ)}
    {P : ι → Set (Vec d × ℝ)} (hcov : V ⊆ ⋃ i, P i) (hvol : ∀ i, volume (P i) ≤ volume V)
    {s : ℝ} (hs : 1 ≤ s) {f : Vec d × ℝ → ℝ} (hfV : AEStronglyMeasurable f (volume.restrict V))
    (hf : ∀ i, AEStronglyMeasurable f (volume.restrict (P i))) {M : ℝ≥0∞}
    (hM : ∀ i, spaceTimeMeanLpNorm (P i) (ENNReal.ofReal s) f ≤ M) :
    spaceTimeMeanLpNorm V (ENNReal.ofReal s) f ≤ ENNReal.ofReal (Fintype.card ι + 1) * M := by
  have hs0 : 0 < s := by linarith
  have hpiece : ∀ i, (volume V)⁻¹ * ∫⁻ x in P i, ‖f x‖ₑ ^ s ≤ M ^ s := fun i => by
    have h := hM i
    rw [meanNorm_eq_of_aesm hs0 (hf i)] at h
    calc (volume V)⁻¹ * ∫⁻ x in P i, ‖f x‖ₑ ^ s
        ≤ (volume (P i))⁻¹ * ∫⁻ x in P i, ‖f x‖ₑ ^ s :=
          mul_le_mul' (ENNReal.inv_le_inv.2 (hvol i)) le_rfl
      _ = (((volume (P i))⁻¹ * ∫⁻ x in P i, ‖f x‖ₑ ^ s) ^ (1 / s)) ^ s := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hs0.ne', ENNReal.rpow_one]
      _ ≤ M ^ s := ENNReal.rpow_le_rpow h hs0.le
  have hsum : (volume V)⁻¹ * ∫⁻ x in V, ‖f x‖ₑ ^ s ≤
      ENNReal.ofReal (Fintype.card ι + 1) * M ^ s := by
    calc (volume V)⁻¹ * ∫⁻ x in V, ‖f x‖ₑ ^ s
        ≤ (volume V)⁻¹ * ∑ i, ∫⁻ x in P i, ‖f x‖ₑ ^ s := by
          refine mul_le_mul' le_rfl ?_
          calc ∫⁻ x in V, ‖f x‖ₑ ^ s ≤ ∫⁻ x in ⋃ i, P i, ‖f x‖ₑ ^ s := lintegral_mono_set hcov
            _ ≤ ∑' i, ∫⁻ x in P i, ‖f x‖ₑ ^ s := lintegral_iUnion_le _ _
            _ = ∑ i, ∫⁻ x in P i, ‖f x‖ₑ ^ s := tsum_fintype _
      _ = ∑ i, (volume V)⁻¹ * ∫⁻ x in P i, ‖f x‖ₑ ^ s := Finset.mul_sum _ _ _
      _ ≤ ∑ _i : ι, M ^ s := Finset.sum_le_sum fun i _ => hpiece i
      _ = (Fintype.card ι : ℝ≥0∞) * M ^ s := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      _ ≤ ENNReal.ofReal (Fintype.card ι + 1) * M ^ s := by
          refine mul_le_mul' ?_ le_rfl
          rw [← ENNReal.ofReal_natCast]
          exact ENNReal.ofReal_le_ofReal (by linarith)
  rw [meanNorm_eq_of_aesm hs0 hfV]
  calc _ ≤ (ENNReal.ofReal (Fintype.card ι + 1) * M ^ s) ^ (1 / s) :=
        ENNReal.rpow_le_rpow hsum (by positivity)
    _ ≤ ENNReal.ofReal (Fintype.card ι + 1) * (M ^ s) ^ (1 / s) :=
        rpow_ofReal_mul_le (by linarith [(Fintype.card ι).cast_nonneg (α := ℝ)]) hs _
    _ = ENNReal.ofReal (Fintype.card ι + 1) * M := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hs0.ne', ENNReal.rpow_one]

/-! ## The Caccioppoli inequality up to the top time -/

/-- **Lemma 8.1 on `B_r(x) × (t - r², t)`** for a solution on `B_R × (-R², 0)` and `t ≤ 0`:
`∫_{B_r(x) × (t - r², t)} |∇u|² ≤ C r⁻² ∫_{Q_R} (u - c)²` whenever `B_{2r}(x) ⊆ B_R` and
`t - 5r² > -R²`. The Caccioppoli inequality is applied on `Q_{2r}(t - h, x)`, `0 < h ≤ r²`, and
`h → 0` by monotone convergence. -/
theorem lintegral_grad_sq_top_le {Λ : ℝ} (hΛ : 1 ≤ Λ) (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (R : ℝ)
      (u : PDE.ParH1Function (ball (0 : Vec d) R) (Ioo (-(R ^ 2)) 0)),
      IsParabolicSolution a (ball 0 R) (Ioo (-(R ^ 2)) 0) u (fun _ => 0) →
      ∀ (c : ℝ) (x : Vec d) (t r : ℝ), 0 < r → ball x (2 * r) ⊆ ball 0 R → t ≤ 0 →
        -(R ^ 2) < t - 5 * r ^ 2 →
        ∫⁻ z in ball x r ×ˢ Ioo (t - r ^ 2) t, ENNReal.ofReal (euclideanSq (u.grad z)) ≤
          ENNReal.ofReal (C * (r ^ 2)⁻¹) *
            ∫⁻ z in parabolicCylinder d R, ENNReal.ofReal ((u.toFun z - c) ^ 2) := by
  obtain ⟨C, hC, hcac⟩ := parabolicCaccioppoli_energy_cylinderAt (d := d) hΛ hd
  refine ⟨C, hC, fun a R u hu c x t r hr hB ht htR => ?_⟩
  have hr2 : 0 < r ^ 2 := by positivity
  have hstep : ∀ h : ℝ, 0 < h → h ≤ r ^ 2 →
      ∫⁻ z in ball x r ×ˢ Ioc (t - r ^ 2) (t - h), ENNReal.ofReal (euclideanSq (u.grad z)) ≤
        ENNReal.ofReal (C * (r ^ 2)⁻¹) *
          ∫⁻ z in parabolicCylinder d R, ENNReal.ofReal ((u.toFun z - c) ^ 2) := by
    intro h hh0 hhr
    have e4 : (2 * r) ^ 2 = 4 * r ^ 2 := by ring
    have hI : Ioc (t - h - (2 * r) ^ 2) (t - h) ⊆ Ioo (-(R ^ 2)) 0 := fun τ hτ =>
      ⟨by rw [e4] at hτ; linarith [hτ.1], by linarith [hτ.2]⟩
    have hF : ∀ i, MemLp (fun z => (fun _ => (0 : Vec d)) z i) 2
        (volume.restrict (parabolicCylinderAt x (t - h) (2 * r))) := fun _ => MemLp.zero'
    obtain ⟨-, hgi, hui, -, hle⟩ := hcac a (ball 0 R) (Ioo (-(R ^ 2)) 0) measurableSet_Ioo u
      (fun _ => 0) hu x (t - h) r hr hB hI hF c (t - h) ⟨by linarith, le_rfl⟩
    have hF0 : ∫ z in parabolicCylinderAt x (t - h) (2 * r),
        euclideanSq ((fun _ => (0 : Vec d)) z) = 0 := by
      simp [euclideanSq, dot]
    have hslice : 0 ≤ ∫ y in ball x r, (u.toFun (y, t - h) - c) ^ 2 :=
      integral_nonneg fun _ => sq_nonneg _
    rw [hF0, mul_zero, add_zero] at hle
    have hle' : ∫ z in ball x r ×ˢ Ioc (t - h - r ^ 2) (t - h), euclideanSq (u.grad z) ≤
        C * (r ^ 2)⁻¹ * ∫ z in parabolicCylinderAt x (t - h) (2 * r), (u.toFun z - c) ^ 2 := by
      linarith
    have hsub1 : ball x r ×ˢ Ioc (t - r ^ 2) (t - h) ⊆ ball x r ×ˢ Ioc (t - h - r ^ 2) (t - h) :=
      prod_mono le_rfl (Ioc_subset_Ioc (by linarith) le_rfl)
    have hsub2 : parabolicCylinderAt x (t - h) (2 * r) ⊆ parabolicCylinder d R :=
      prod_mono hB fun τ hτ => ⟨by rw [e4] at hτ; linarith [hτ.1], by linarith [hτ.2]⟩
    calc ∫⁻ z in ball x r ×ˢ Ioc (t - r ^ 2) (t - h), ENNReal.ofReal (euclideanSq (u.grad z))
        ≤ ∫⁻ z in ball x r ×ˢ Ioc (t - h - r ^ 2) (t - h),
            ENNReal.ofReal (euclideanSq (u.grad z)) := lintegral_mono_set hsub1
      _ = ENNReal.ofReal (∫ z in ball x r ×ˢ Ioc (t - h - r ^ 2) (t - h),
            euclideanSq (u.grad z)) :=
          (ofReal_integral_eq_lintegral_ofReal hgi
            (ae_of_all _ fun _ => euclideanSq_nonneg _)).symm
      _ ≤ ENNReal.ofReal (C * (r ^ 2)⁻¹ *
            ∫ z in parabolicCylinderAt x (t - h) (2 * r), (u.toFun z - c) ^ 2) :=
          ENNReal.ofReal_le_ofReal hle'
      _ = ENNReal.ofReal (C * (r ^ 2)⁻¹) *
            ∫⁻ z in parabolicCylinderAt x (t - h) (2 * r), ENNReal.ofReal ((u.toFun z - c) ^ 2) := by
          rw [ENNReal.ofReal_mul (by positivity),
            ofReal_integral_eq_lintegral_ofReal hui (ae_of_all _ fun _ => sq_nonneg _)]
      _ ≤ _ := mul_le_mul' le_rfl (lintegral_mono_set hsub2)
  set T : ℕ → Set (Vec d × ℝ) :=
    fun n => ball x r ×ˢ Ioc (t - r ^ 2) (t - r ^ 2 / ((n : ℝ) + 2)) with hT
  have hmono : Monotone T := by
    intro n m hnm
    have hnm' : (n : ℝ) ≤ m := by exact_mod_cast hnm
    have h1 : r ^ 2 / ((m : ℝ) + 2) ≤ r ^ 2 / ((n : ℝ) + 2) :=
      div_le_div_of_nonneg_left hr2.le (by positivity) (by linarith)
    exact prod_mono le_rfl (Ioc_subset_Ioc le_rfl (by linarith))
  have hcov : ball x r ×ˢ Ioo (t - r ^ 2) t ⊆ ⋃ n, T n := by
    rintro ⟨y, τ⟩ ⟨hy, hτ1, hτ2⟩
    have hpos : 0 < t - τ := by linarith
    obtain ⟨n, hn⟩ := exists_nat_gt (r ^ 2 / (t - τ))
    rw [div_lt_iff₀ hpos] at hn
    have h2 : r ^ 2 / ((n : ℝ) + 2) ≤ t - τ := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    exact mem_iUnion.2 ⟨n, hy, hτ1, by linarith⟩
  calc ∫⁻ z in ball x r ×ˢ Ioo (t - r ^ 2) t, ENNReal.ofReal (euclideanSq (u.grad z))
      ≤ ∫⁻ z in ⋃ n, T n, ENNReal.ofReal (euclideanSq (u.grad z)) := lintegral_mono_set hcov
    _ = ⨆ n, ∫⁻ z in T n, ENNReal.ofReal (euclideanSq (u.grad z)) :=
        setLIntegral_iUnion_of_directed _ hmono.directed_le
    _ ≤ _ := iSup_le fun n => hstep _ (by positivity)
        (div_le_self hr2.le (by linarith [Nat.cast_nonneg (α := ℝ) n]))

/-! ## The divergence form on translated cylinders -/

theorem ball_zero_subset_preimage_add_left {x : Vec d} {ρ R : ℝ} (hB : ball x ρ ⊆ ball 0 R) :
    ball (0 : Vec d) ρ ⊆ (x + ·) ⁻¹' ball 0 R := by
  intro y hy
  have hy' : euclideanNorm (y - 0) < ρ := hy
  rw [sub_zero] at hy'
  have hxy : x + y ∈ ball x ρ := by
    show euclideanNorm (x + y - x) < ρ
    rw [add_sub_cancel_left]
    exact hy'
  exact mem_preimage.2 (hB hxy)

theorem Ioo_subset_preimage_add_const {t S R : ℝ} (ht : t ≤ 0) (htR : -(R ^ 2) ≤ t - S) :
    Ioo (-S) (0 : ℝ) ⊆ (· + t) ⁻¹' Ioo (-(R ^ 2)) 0 := by
  intro τ hτ
  rw [mem_Ioo] at hτ
  rw [mem_preimage, mem_Ioo]
  constructor <;> linarith [hτ.1, hτ.2]

/-- The translate `(y, τ) ↦ u(x + y, t + τ)` of a solution on `B_R × (-R², 0)`, restricted to
`Q_{2s} = B_{2s} × (-(2s)², 0)`, is a solution there with the coefficient field `a(x + ·)`, when
`B_{2s}(x) ⊆ B_R`, `t ≤ 0` and `t - (2s)² ≥ -R²`. -/
theorem exists_translate_restrict_solution {Λ : ℝ} (a : CoefficientField d Λ) {R : ℝ}
    (u : PDE.ParH1Function (ball (0 : Vec d) R) (Ioo (-(R ^ 2)) 0))
    (hu : IsParabolicSolution a (ball 0 R) (Ioo (-(R ^ 2)) 0) u (fun _ => 0))
    {x : Vec d} {t s : ℝ} (hB : ball x (2 * s) ⊆ ball 0 R) (ht : t ≤ 0)
    (htR : -(R ^ 2) ≤ t - (2 * s) ^ 2) :
    ∃ v : PDE.ParH1Function (ball (0 : Vec d) (2 * s)) (Ioo (-(2 * s) ^ 2) 0),
      (∀ z, v.grad z = u.grad (spaceTimeShift x t z)) ∧
      IsParabolicSolution (translate x a) (ball 0 (2 * s)) (Ioo (-(2 * s) ^ 2) 0) v
        (fun _ => 0) := by
  have hU : MeasurableSet (ball (0 : Vec d) R) := measurableSet_ball' 0 R
  have hI : MeasurableSet (Ioo (-(R ^ 2)) (0 : ℝ)) := measurableSet_Ioo
  have hw := isParabolicSolution_translate a x t hU hI hu
  have hVU : ball (0 : Vec d) (2 * s) ⊆ (x + ·) ⁻¹' ball 0 R :=
    ball_zero_subset_preimage_add_left hB
  have hJI : Ioo (-(2 * s) ^ 2) (0 : ℝ) ⊆ (· + t) ⁻¹' Ioo (-(R ^ 2)) 0 :=
    Ioo_subset_preimage_add_const ht htR
  refine ⟨PDE.Parabolic.NashLower.restrictParH1 hVU hJI (parH1Translate x t hU hI u),
    fun z => rfl, ?_⟩
  exact isParabolicFluxSolution_restrict hVU hJI hw

/-- `interior_parabolic_meyers_divergence` with `F = 0` and `p = 3`:
`‖∇v‖_{L̲^{2+δ}(Q_s)} ≤ C ‖∇v‖_{L̲²(Q_{2s})}`. -/
theorem interior_parabolic_meyers_zero_rhs {Λ : ℝ} (hΛ : 1 ≤ Λ) (hd : 1 ≤ d) :
    ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 ≤ C ∧ ∀ (a : CoefficientField d Λ) (s : ℝ), 0 < s →
      ∀ v : PDE.ParH1Function (ball (0 : Vec d) (2 * s)) (Ioo (-(2 * s) ^ 2) 0),
      IsParabolicSolution a (ball 0 (2 * s)) (Ioo (-(2 * s) ^ 2) 0) v (fun _ => 0) →
      spaceTimeMeanLpNorm (parabolicCylinder d s) (ENNReal.ofReal (2 + δ))
          (fun z => euclideanNorm (v.grad z)) ≤
        ENNReal.ofReal C * spaceTimeMeanLpNorm (parabolicCylinder d (2 * s)) 2
          (fun z => euclideanNorm (v.grad z)) := by
  obtain ⟨δ, C, hδ0, hδ1, hC, hM⟩ := interior_parabolic_meyers_divergence d Λ hd hΛ
  refine ⟨δ, C, hδ0, hδ1, hC, fun a s hs v hv => ?_⟩
  have hF : ∀ i, MemLp (fun z => (fun _ => (0 : Vec d)) z i) (ENNReal.ofReal 3)
      (volume.restrict (parabolicCylinder d (2 * s))) := fun _ => MemLp.zero'
  have h0 := hM 3 (2 * s) (by norm_num) (by positivity) a v (fun _ => 0) hF hv
  have hmin : min (2 + δ) 3 = 2 + δ := min_eq_left (by linarith)
  have e0 : euclideanNorm (0 : Vec d) = 0 := by simp [euclideanNorm, euclideanSq, dot]
  have hz : spaceTimeMeanLpNorm (parabolicCylinder d (2 * s)) (ENNReal.ofReal (2 + δ))
      (fun z => euclideanNorm ((fun _ => (0 : Vec d)) z)) = 0 := by
    simp only [e0]
    unfold spaceTimeMeanLpNorm
    exact eLpNorm_fun_zero
  rw [hmin, show 2 * s / 2 = s by ring, hz, add_zero] at h0
  exact h0

/-- **`interior_parabolic_meyers_divergence` with `F = 0` on `Q_{2s}(t, x) ⊆ Q_R`**:
`‖∇u‖_{L̲^{2+δ}(Q_s(t, x))} ≤ C ‖∇u‖_{L̲²(Q_{2s}(t, x))}`, by translation of the solution to the
origin. -/
theorem interior_parabolic_meyers_translated {Λ : ℝ} (hΛ : 1 ≤ Λ) (hd : 1 ≤ d) :
    ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 ≤ C ∧ ∀ (a : CoefficientField d Λ) (R : ℝ)
      (u : PDE.ParH1Function (ball (0 : Vec d) R) (Ioo (-(R ^ 2)) 0)),
      IsParabolicSolution a (ball 0 R) (Ioo (-(R ^ 2)) 0) u (fun _ => 0) →
      ∀ (x : Vec d) (t s : ℝ), 0 < s → ball x (2 * s) ⊆ ball 0 R → t ≤ 0 →
        -(R ^ 2) ≤ t - (2 * s) ^ 2 →
        spaceTimeMeanLpNorm (ball x s ×ˢ Ioc (t - s ^ 2) t) (ENNReal.ofReal (2 + δ))
            (fun z => euclideanNorm (u.grad z)) ≤
          ENNReal.ofReal C * spaceTimeMeanLpNorm (ball x (2 * s) ×ˢ Ioc (t - (2 * s) ^ 2) t) 2
            (fun z => euclideanNorm (u.grad z)) := by
  obtain ⟨δ, C, hδ0, hδ1, hC, hM⟩ := interior_parabolic_meyers_zero_rhs (d := d) hΛ hd
  refine ⟨δ, C, hδ0, hδ1, hC, fun a R u hu x t s hs hB ht htR => ?_⟩
  obtain ⟨v, hvg, hv⟩ := exists_translate_restrict_solution a u hu hB ht htR
  have h := hM (translate x a) s hs v hv
  have hfun : (fun z => euclideanNorm (v.grad z)) =
      fun z => euclideanNorm (u.grad (spaceTimeShift x t z)) :=
    funext fun z => by rw [hvg z]
  rw [hfun, spaceTimeMeanLpNorm_cylinder_translate x t s _ fun z => euclideanNorm (u.grad z),
    spaceTimeMeanLpNorm_cylinder_translate x t (2 * s) 2 fun z => euclideanNorm (u.grad z)] at h
  exact h

/-! ## The estimate (3.14) -/

/-- **The interior parabolic Meyers estimate in the form (3.14)**
(`interior_parabolic_meyers_statement`): for a solution of `∂ₜu - ∇·(a∇u) = 0` in `Q_R`,
`‖∇u‖_{L̲^{2+δ}(Q_{R/2})} ≤ C R⁻¹ ‖u - (u)_{Q_R}‖_{L̲²(Q_R)}`, with `δ` that of
`interior_parabolic_meyers_divergence`. -/
theorem interior_parabolic_meyers : interior_parabolic_meyers_statement := by
  intro d Λ hd hΛ
  obtain ⟨δ, CM, hδ0, hδ1, hCM, hM⟩ :=
    interior_parabolic_meyers_translated (d := d) hΛ (by omega)
  obtain ⟨Cc, hCc, hcac⟩ := lintegral_grad_sq_top_le (d := d) hΛ (by omega)
  obtain ⟨T, hTn, hTcov⟩ := exists_finset_ball_cover_half (d := d)
  set N : ℕ := Fintype.card (T × Fin 16) with hN
  set K : ℝ := Real.sqrt (256 * 4 ^ d * Cc) with hK
  have hK0 : 0 ≤ K := Real.sqrt_nonneg _
  refine ⟨δ, ((N : ℝ) + 1) * (CM * K) + 1, hδ0, by positivity, ?_⟩
  intro a R hR u hu
  set c : ℝ := ⨍ y in parabolicCylinder d R, u.toFun y with hc
  set S : ℝ := scalarRms volume (parabolicCylinder d R) (fun z => u.toFun z - c) with hS
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hω0 : volume (ball (0 : Vec d) 1) ≠ 0 := (volume_ball_pos (0 : Vec d) one_pos).ne'
  have hωt : volume (ball (0 : Vec d) 1) ≠ ⊤ := (volume_ball_lt_top (0 : Vec d) 1).ne
  have hR2 : 0 < R ^ 2 := by positivity
  have hQR : volume (parabolicCylinder d R) =
      ENNReal.ofReal (R ^ d * (0 - -R ^ 2)) * volume (ball (0 : Vec d) 1) :=
    volume_ball_prod_Ioc_eq_mul 0 hR _ _
  have hQR0 : volume (parabolicCylinder d R) ≠ 0 := by
    rw [hQR]
    exact mul_ne_zero (by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact mul_pos (pow_pos hR d) (by linarith)) hω0
  have hQRt : volume (parabolicCylinder d R) ≠ ⊤ := by
    rw [hQR]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hωt
  have hQr : volume.restrict (parabolicCylinder d R) =
      volume.restrict (ball (0 : Vec d) R ×ˢ Ioo (-R ^ 2) 0) :=
    restrict_prod_Ioc_eq_Ioo _ _ _
  have hNu : MemLp (fun z => euclideanNorm (u.grad z)) 2
      (volume.restrict (parabolicCylinder d R)) := by
    rw [hQr]
    exact memLp_euclideanNorm_of_coord_any u.gradMemL2
  have hgint : IntegrableOn (fun z => (u.toFun z - c) ^ 2) (parabolicCylinder d R) := by
    have : IsFiniteMeasure (volume.restrict (parabolicCylinder d R)) :=
      isFiniteMeasure_restrict.2 hQRt
    have hu2 : MemLp u.toFun 2 (volume.restrict (parabolicCylinder d R)) := by
      rw [hQr]
      exact u.memL2
    exact (hu2.sub (memLp_const c)).integrable_sq
  have hE : ∫⁻ z in parabolicCylinder d R, ENNReal.ofReal ((u.toFun z - c) ^ 2) =
      volume (parabolicCylinder d R) * ENNReal.ofReal (S ^ 2) :=
    lintegral_sq_eq_volume_mul_scalarRms_sq hQR0 hQRt hgint
  -- the bound on each cylinder of the cover
  have hpiece : ∀ j : T × Fin 16,
      spaceTimeMeanLpNorm (ball (R • (j.1 : Vec d)) (R / 8) ×ˢ
          Ioc (-((j.2 : ℕ) : ℝ) * (R / 8) ^ 2 - (R / 8) ^ 2) (-((j.2 : ℕ) : ℝ) * (R / 8) ^ 2))
          (ENNReal.ofReal (2 + δ)) (fun z => euclideanNorm (u.grad z)) ≤
        ENNReal.ofReal (CM * (K / R * S)) := by
    rintro ⟨⟨i, hi⟩, ⟨k, hk⟩⟩
    set x : Vec d := R • i with hx
    set t : ℝ := -(k : ℝ) * (R / 8) ^ 2 with ht
    have hxR : euclideanNorm x ≤ R / 2 := by
      rw [hx, euclideanNorm_smul_abs, abs_of_pos hR]
      nlinarith [hTn i hi]
    have hk15 : (k : ℝ) ≤ 15 := by
      have : k ≤ 15 := by omega
      exact_mod_cast this
    have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
    have ht0 : t ≤ 0 := by rw [ht]; nlinarith
    have ht15 : -(15 * (R / 8) ^ 2) ≤ t := by rw [ht]; nlinarith
    have hB1 : ball x (2 * (R / 8)) ⊆ ball 0 R := ball_subset_ball_zero_of_add_le (by linarith)
    have hB2 : ball x (2 * (2 * (R / 8))) ⊆ ball 0 R :=
      ball_subset_ball_zero_of_add_le (by linarith)
    have hMe := hM a R u hu x t (R / 8) (by positivity) hB1 ht0 (by nlinarith)
    -- the Caccioppoli bound on `Q_{R/4}(t, x)`
    set Q' := ball x (2 * (R / 8)) ×ˢ Ioc (t - (2 * (R / 8)) ^ 2) t with hQ'
    have hQ'R : Q' ⊆ parabolicCylinder d R :=
      prod_mono hB1 fun τ hτ => ⟨by nlinarith [hτ.1], by linarith [hτ.2]⟩
    have hvol' : volume Q' = ENNReal.ofReal ((2 * (R / 8)) ^ d * (t - (t - (2 * (R / 8)) ^ 2))) *
        volume (ball (0 : Vec d) 1) :=
      volume_ball_prod_Ioc_eq_mul x (by positivity) _ _
    have hcac' := hcac a R u hu c x t (2 * (R / 8)) (by positivity) hB2 ht0 (by nlinarith)
    have hreal : Cc * ((2 * (R / 8)) ^ 2)⁻¹ *
        ((R ^ d * (0 - -R ^ 2)) / ((2 * (R / 8)) ^ d * (t - (t - (2 * (R / 8)) ^ 2)))) * S ^ 2 =
        (K / R * S) ^ 2 := by
      have hK2 : K ^ 2 = 256 * 4 ^ d * Cc := by rw [hK]; exact Real.sq_sqrt (by positivity)
      have hR0 : R ≠ 0 := hR.ne'
      rw [show 2 * (R / 8) = R / 4 by ring, sub_sub_cancel, div_pow R 4 d,
        show (K / R * S) ^ 2 = K ^ 2 * S ^ 2 / R ^ 2 by ring, hK2]
      field_simp
      ring
    have hN2 : spaceTimeMeanLpNorm Q' 2 (fun z => euclideanNorm (u.grad z)) ≤
        ENNReal.ofReal (K / R * S) := by
      refine spaceTimeMeanLpNorm_two_le_of_lintegral
        (hNu.aestronglyMeasurable.mono_measure (Measure.restrict_mono hQ'R le_rfl))
        (by positivity) ?_
      rw [hQ', restrict_prod_Ioc_eq_Ioo]
      calc (volume Q')⁻¹ * ∫⁻ z in ball x (2 * (R / 8)) ×ˢ Ioo (t - (2 * (R / 8)) ^ 2) t,
            ENNReal.ofReal (euclideanSq (u.grad z))
          ≤ (volume Q')⁻¹ * (ENNReal.ofReal (Cc * ((2 * (R / 8)) ^ 2)⁻¹) *
              (volume (parabolicCylinder d R) * ENNReal.ofReal (S ^ 2))) :=
            mul_le_mul' le_rfl (hcac'.trans_eq (by rw [hE]))
        _ = ENNReal.ofReal (Cc * ((2 * (R / 8)) ^ 2)⁻¹) *
              ((volume Q')⁻¹ * volume (parabolicCylinder d R)) * ENNReal.ofReal (S ^ 2) := by
            ring
        _ = ENNReal.ofReal (Cc * ((2 * (R / 8)) ^ 2)⁻¹) *
              ENNReal.ofReal ((R ^ d * (0 - -R ^ 2)) /
                ((2 * (R / 8)) ^ d * (t - (t - (2 * (R / 8)) ^ 2)))) *
              ENNReal.ofReal (S ^ 2) := by
            rw [hvol', hQR, ofReal_mul_inv_mul_ofReal_mul hω0 hωt
              (by rw [sub_sub_cancel]; positivity)]
        _ = ENNReal.ofReal ((K / R * S) ^ 2) := by
            have hB0 : 0 ≤ (R ^ d * (0 - -R ^ 2)) /
                ((2 * (R / 8)) ^ d * (t - (t - (2 * (R / 8)) ^ 2))) :=
              div_nonneg (mul_nonneg (by positivity) (by linarith))
                (by rw [sub_sub_cancel]; positivity)
            rw [← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (mul_nonneg (by positivity) hB0), hreal]
    calc _ ≤ ENNReal.ofReal CM * spaceTimeMeanLpNorm Q' 2 (fun z => euclideanNorm (u.grad z)) :=
          hMe
      _ ≤ ENNReal.ofReal CM * ENNReal.ofReal (K / R * S) := mul_le_mul' le_rfl hN2
      _ = ENNReal.ofReal (CM * (K / R * S)) := (ENNReal.ofReal_mul hCM).symm
  -- the cover
  have hcov := parabolicCylinder_half_subset_iUnion hR hTcov
  have hQ2R : parabolicCylinder d (R / 2) ⊆ parabolicCylinder d R :=
    prod_mono (ball_subset_ball_of_le' 0 (by linarith)) fun τ hτ =>
      ⟨by nlinarith [hτ.1], hτ.2⟩
  have hvolP : ∀ j : T × Fin 16,
      volume (ball (R • (j.1 : Vec d)) (R / 8) ×ˢ
          Ioc (-((j.2 : ℕ) : ℝ) * (R / 8) ^ 2 - (R / 8) ^ 2) (-((j.2 : ℕ) : ℝ) * (R / 8) ^ 2)) ≤
        volume (parabolicCylinder d (R / 2)) := fun j => by
    rw [volume_ball_prod_Ioc_eq_mul _ (by positivity) _ _,
      show parabolicCylinder d (R / 2) = ball 0 (R / 2) ×ˢ Ioc (-(R / 2) ^ 2) 0 from rfl,
      volume_ball_prod_Ioc_eq_mul _ (by positivity) _ _]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    have h1 : (R / 8) ^ d ≤ (R / 2) ^ d := pow_le_pow_left₀ (by positivity) (by linarith) d
    have h2 : -((j.2 : ℕ) : ℝ) * (R / 8) ^ 2 - (-((j.2 : ℕ) : ℝ) * (R / 8) ^ 2 - (R / 8) ^ 2) ≤
        0 - -(R / 2) ^ 2 := by nlinarith
    exact mul_le_mul h1 h2 (by nlinarith) (by positivity)
  have hfP : ∀ j : T × Fin 16, AEStronglyMeasurable (fun z => euclideanNorm (u.grad z))
      (volume.restrict (ball (R • (j.1 : Vec d)) (R / 8) ×ˢ
          Ioc (-((j.2 : ℕ) : ℝ) * (R / 8) ^ 2 - (R / 8) ^ 2) (-((j.2 : ℕ) : ℝ) * (R / 8) ^ 2))) :=
    fun j => by
      refine hNu.aestronglyMeasurable.mono_measure (Measure.restrict_mono ?_ le_rfl)
      have hk : ((j.2 : ℕ) : ℝ) ≤ 15 := by
        have : (j.2 : ℕ) ≤ 15 := by omega
        exact_mod_cast this
      have hk0 : (0 : ℝ) ≤ ((j.2 : ℕ) : ℝ) := Nat.cast_nonneg _
      refine prod_mono (ball_subset_ball_zero_of_add_le ?_) fun τ hτ =>
        ⟨by nlinarith [hτ.1], by nlinarith [hτ.2]⟩
      rw [euclideanNorm_smul_abs, abs_of_pos hR]
      nlinarith [hTn _ j.1.2]
  have hmain := spaceTimeMeanLpNorm_le_of_cover hcov hvolP (by linarith : (1 : ℝ) ≤ 2 + δ)
    (hNu.aestronglyMeasurable.mono_measure (Measure.restrict_mono hQ2R le_rfl)) hfP hpiece
  rw [← hN, ← ENNReal.ofReal_mul (by positivity)] at hmain
  refine hmain.trans (ENNReal.ofReal_le_ofReal ?_)
  have e : (((N : ℝ) + 1) * (CM * K) + 1) / R * S = ((N : ℝ) + 1) * (CM * (K / R * S)) + S / R := by
    field_simp
  rw [e]
  linarith [div_nonneg hS0 hR.le]

end QSH
