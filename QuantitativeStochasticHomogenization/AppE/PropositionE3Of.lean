import QuantitativeStochasticHomogenization.AppE.PropositionE3Oscillation
import QuantitativeStochasticHomogenization.AppE.PropositionE3Balls

/-!
# Proposition E.3, card E3-7: the assembly

FILL (library; Proposition E.3 is stated at AKM.txt 30267-30287, and its proof, AKM.txt 30288,
is "based on the parabolic De Giorgi–Nash–Moser theory", without details). Plan ref e3plan, card
E3-7 (step 6, "Glue"):
`propositionE3_statement` (with the ranges of errata E3-r and E3-gamma) from

* the oscillation decay at interior and boundary points and the Hölder iteration (cards E3-5 and
  E3-6, `essParabolicHolderSeminorm_le_of_truncationWeakHarnack`), which bound
  `r^{γ∧β} [u]_{C^{0,γ∧β}_par(Q_r ∩ Ω)}` by `‖u‖_{L^∞(Q_{3r/2} ∩ Ω)}` and `r^β [ψ]_β`;
* the local `L^∞` bound (card E3-4 applied to `(±u - k)₊` extended by zero, cards E3-2, E3-3), as
  the named hypothesis `LocalLinftyBound`, and a covering of `Q_{3r/2} ∩ Ω` by the cylinders
  `Q_{r/4}(z)` with `Q_{r/2}(z) ⊆ Q_{2r}`, `z` in a countable dense set
  (`essSupNorm_le_of_localLinftyBound`), with the mean normalized on `Ω_{2r} = Q_{2r} ∩ Ω`.

The inputs of the other cards are collected in the named hypothesis `PropositionE3Inputs`:
for each bounded Lipschitz domain `U` there are `η, C, C₂` such that for every interval
`(t₀, t₁)` the exterior density holds for `Ω = U × (t₀, t₁)` and, for every solution as in E.3,
the weak Harnack inequality for the truncations of `±u` and the local `L^∞` bound hold, up to the
time `t₁` and the radius `diam U`. Then `propositionE3_of` gives Proposition E.3 with
`γ = decayExponent (1/(2C))` and a constant depending on `U` only through `η, C, C₂` and `diam U`.
For `d = 0`, `diam U = 0` and the range `0 < r ≤ diam U ∧ |I|^{1/2}` of erratum E3-r is empty.
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Definitions: the inputs -/

/-- The Euclidean diameter `sup_{x, y ∈ U} |x - y|` of erratum E3-r. -/
def e3Diam (U : Set (Vec d)) : ℝ :=
  sSup ((fun p : Vec d × Vec d => euclideanNorm (p.1 - p.2)) '' (U ×ˢ U))

/-- **The local `L^∞` bound** (input of card E3-4, the De Giorgi bound
`ess sup_{Q_{ρ/2}} w ≤ C (⨍_{Q_ρ} w²)^{1/2}` for nonnegative subsolutions on full cylinders,
applied to `w = (±u - k)₊` extended by zero off `Ω` with `k = sup_{Q_ρ(z) ∩ Ω} |ψ|`, cards E3-2
and E3-3): for centers `z` with `z_t ≤ T` and radii `ρ ≤ ρ₀`, a.e. on `Q_{ρ/2}(z) ∩ Ω`,
`|u| ≤ C₂ ((|Q_ρ(z)|⁻¹ ∫_{Q_ρ(z) ∩ Ω} u²)^{1/2} + sup_{Q_ρ(z) ∩ Ω} |ψ|)`. -/
def LocalLinftyBound (Ω : Set (Vec d × ℝ)) (u ψ : Vec d × ℝ → ℝ) (T ρ₀ C₂ : ℝ) : Prop :=
  ∀ z : Vec d × ℝ, z.2 ≤ T → ∀ ρ ∈ Ioc (0 : ℝ) ρ₀,
    ∀ᵐ w ∂(volume.restrict (backwardCylinder z.1 z.2 (ρ / 2) ∩ Ω)),
      ENNReal.ofReal |u w| ≤ ENNReal.ofReal C₂ *
        (eLpNorm u 2 ((volume (backwardCylinder z.1 z.2 ρ))⁻¹ •
            volume.restrict (backwardCylinder z.1 z.2 ρ ∩ Ω)) +
          ⨆ w' ∈ backwardCylinder z.1 z.2 ρ ∩ Ω, ENNReal.ofReal |ψ w'|)

/-- **The inputs of Proposition E.3** (cards E3-1 to E3-4 and the exterior density of AppC, as
one named hypothesis; AKM.txt 30267-30287, proof 30288): for each bounded Lipschitz domain `U`
there are `η ∈ (0, 1/2]`, `C ≥ 2` and `C₂ ≥ 0` such that, for every interval `(t₀, t₁)` and
`Ω = U × (t₀, t₁)`, the exterior density `ExteriorDensity Ω t₁ (diam U) η` holds, and for every
`β`, coefficient field `a` and `ψ, u` as in E.3 (`ψ ∈ C^{0,β}_par`, `u` a weak solution with
`u - ψ ∈ H¹_par,⊔`), the weak Harnack inequality for the truncations of `u` and of `-u`
(`TruncationWeakHarnack`) and the local `L^∞` bound (`LocalLinftyBound`) hold up to the time
`t₁` and the radius `diam U`. -/
def PropositionE3Inputs (d : ℕ) (Λ : ℝ) : Prop :=
  ∀ U : Set (Vec d), IsLipschitzDomain U → Bornology.IsBounded U →
    ∃ η C C₂ : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧ 2 ≤ C ∧ 0 ≤ C₂ ∧
      ∀ t₀ t₁ : ℝ, t₀ < t₁ →
        ExteriorDensity (U ×ˢ Ioo t₀ t₁) t₁ (e3Diam U) η ∧
        ∀ β ∈ Ioc (0 : ℝ) 1, ∀ (a : CoefficientField d Λ)
          (ψ u : PDE.ParH1Function U (Ioo t₀ t₁)),
          IsParabolicHolder β (U ×ˢ Ioo t₀ t₁) ψ.toFun →
          IsParabolicSolution a U (Ioo t₀ t₁) u (fun _ => 0) →
          IsParabolicDirichletZero U t₀ t₁ (fun z => u.toFun z - ψ.toFun z)
            (fun z => u.grad z - ψ.grad z) →
          TruncationWeakHarnack (U ×ˢ Ioo t₀ t₁) u.toFun ψ.toFun t₁ (e3Diam U) η C ∧
          TruncationWeakHarnack (U ×ˢ Ioo t₀ t₁) (-u.toFun) (-ψ.toFun) t₁ (e3Diam U) η C ∧
          LocalLinftyBound (U ×ˢ Ioo t₀ t₁) u.toFun ψ.toFun t₁ (e3Diam U) C₂

/-! ## Volumes of cylinders -/

private theorem volume_prod_e37 (A : Set (Vec d)) (B : Set ℝ) :
    volume (A ×ˢ B) = volume A * volume B := by
  rw [Measure.volume_eq_prod, Measure.prod_prod]

open PDE PDE.Parabolic.Rescale in
/-- `|Q_R(y, s)| = R^{d+2} |B₁|`, from the parabolic rescaling of `B₁ × (s/R² - 1, s/R²)`. -/
theorem volume_backwardCylinder (y : Vec d) (s : ℝ) {R : ℝ} (hR : 0 < R) :
    volume (backwardCylinder y s R) =
      ENNReal.ofReal (R ^ (d + 2)) * volume (ball (0 : Vec d) 1) := by
  have hR2 : (0 : ℝ) < R ^ 2 := by positivity
  have h := congrArg (fun μ : Measure (Vec d × ℝ) => μ univ)
    (E3Balls.map_restrict_cyl y hR (s - R ^ 2) s)
  simp only [(cylMap_measurableEmbedding y hR 0).map_apply, preimage_univ,
    Measure.restrict_apply_univ, Measure.smul_apply, smul_eq_mul] at h
  rw [volume_prod_e37, volume_prod_e37, Real.volume_Ioo, Real.volume_Ioo, sub_sub_cancel,
    ← sub_div, sub_sub_cancel, div_self hR2.ne', ENNReal.ofReal_one, mul_one] at h
  rw [backwardCylinder, volume_prod_e37, Real.volume_Ioo, sub_sub_cancel, h, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one,
    one_mul]

/-- `|Q_{2r}(x, t)| = 4^{d+2} |Q_{r/2}(y, s)|`. -/
theorem volume_backwardCylinder_two_mul (x : Vec d) (t : ℝ) (y : Vec d) (s : ℝ) {r : ℝ}
    (hr : 0 < r) :
    volume (backwardCylinder x t (2 * r)) =
      ENNReal.ofReal (4 ^ (d + 2)) * volume (backwardCylinder y s (r / 2)) := by
  rw [volume_backwardCylinder x t (by positivity : (0 : ℝ) < 2 * r),
    volume_backwardCylinder y s (by positivity : (0 : ℝ) < r / 2), ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), ← mul_pow, show (4 : ℝ) * (r / 2) = 2 * r by ring]

/-! ## The local `L^∞` bound on `Q_{3r/2} ∩ Ω` -/

private theorem continuous_euclideanNorm_e37 : Continuous (euclideanNorm : Vec d → ℝ) := by
  unfold euclideanNorm euclideanSq dot
  fun_prop

/-- A cylinder `Q_{r/2}(z)` with `|z_x - x| < 3r/2` and `t - 15r²/4 ≤ z_t ≤ t` lies in
`Q_{2r}(x, t)`. -/
theorem backwardCylinder_half_subset {x : Vec d} {t r : ℝ} {z : Vec d × ℝ}
    (hz1 : z.2 ≤ t) (hz2 : euclideanNorm (z.1 - x) < 3 * r / 2)
    (hz3 : t - 15 * r ^ 2 / 4 ≤ z.2) :
    backwardCylinder z.1 z.2 (r / 2) ⊆ backwardCylinder x t (2 * r) := by
  intro w hw
  obtain ⟨h1, h2, h3⟩ := mem_backwardCylinder_iff.1 hw
  have htri : euclideanNorm (w.1 - x) ≤ euclideanNorm (w.1 - z.1) + euclideanNorm (z.1 - x) := by
    have := PDE.vecEuclideanNorm_add_le (w.1 - z.1) (z.1 - x)
    rwa [sub_add_sub_cancel] at this
  refine mem_backwardCylinder_iff.2 ⟨by linarith, by nlinarith, by linarith⟩

/-- **The mean on a small cylinder by the mean on `Ω_{2r}`**: for `Q_{r/2}(z) ⊆ Q_{2r}(x, t)`,
`(|Q_{r/2}(z)|⁻¹ ∫_{Q_{r/2}(z) ∩ Ω} f²)^{1/2} ≤ 4^{d+2} ‖f‖_{L̲²(Q_{2r}(x, t) ∩ Ω)}`, since
`|Q_{2r} ∩ Ω| ≤ |Q_{2r}| = 4^{d+2} |Q_{r/2}|`. -/
theorem eLpNorm_cylinder_le_spaceTimeMean {Ω : Set (Vec d × ℝ)} {x : Vec d} {t r : ℝ}
    {z : Vec d × ℝ} (hr : 0 < r)
    (hsub : backwardCylinder z.1 z.2 (r / 2) ⊆ backwardCylinder x t (2 * r))
    {f : Vec d × ℝ → ℝ} (hf : AEStronglyMeasurable f (volume.restrict
      (backwardCylinder x t (2 * r) ∩ Ω))) :
    eLpNorm f 2 ((volume (backwardCylinder z.1 z.2 (r / 2)))⁻¹ •
        volume.restrict (backwardCylinder z.1 z.2 (r / 2) ∩ Ω)) ≤
      ENNReal.ofReal (4 ^ (d + 2)) *
        spaceTimeMeanLpNorm (backwardCylinder x t (2 * r) ∩ Ω) 2 f := by
  set c : ℝ≥0∞ := ENNReal.ofReal (4 ^ (d + 2)) with hc
  have hc1 : 1 ≤ c := ENNReal.one_le_ofReal.2 (one_le_pow₀ (by norm_num))
  have hc0 : c ≠ 0 := (zero_lt_one.trans_le hc1).ne'
  have hctop : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hvol := volume_backwardCylinder_two_mul x t z.1 z.2 hr
  rw [← hc] at hvol
  set V := backwardCylinder x t (2 * r) ∩ Ω with hV
  set Qs := backwardCylinder z.1 z.2 (r / 2) with hQs
  have hVle : volume V ≤ c * volume Qs := (measure_mono inter_subset_left).trans hvol.le
  have hs : (volume Qs)⁻¹ ≤ c * (volume V)⁻¹ := by
    calc (volume Qs)⁻¹ = c * (c * volume Qs)⁻¹ := by
          rw [ENNReal.mul_inv (Or.inl hc0) (Or.inl hctop), ← mul_assoc,
            ENNReal.mul_inv_cancel hc0 hctop, one_mul]
      _ ≤ c * (volume V)⁻¹ := mul_le_mul' le_rfl (ENNReal.inv_le_inv.2 hVle)
  have hμ : (volume Qs)⁻¹ • volume.restrict (Qs ∩ Ω) ≤
      c • ((volume V)⁻¹ • volume.restrict V) := by
    refine Measure.le_iff'.2 fun A => ?_
    simp only [Measure.smul_apply, smul_eq_mul]
    rw [← mul_assoc]
    exact mul_le_mul' hs
      (Measure.le_iff'.1 (Measure.restrict_mono (inter_subset_inter_left Ω hsub) le_rfl) A)
  have hν : AEStronglyMeasurable f ((volume V)⁻¹ • volume.restrict V) :=
    hf.smul_measure _
  have h2 : (1 : ℝ) ≤ (2 : ℝ≥0∞).toReal := by
    have := ENNReal.toReal_mono (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    rwa [ENNReal.toReal_one] at this
  have hhalf : 1 / (2 : ℝ≥0∞).toReal ≤ 1 := by
    rw [div_le_one (by linarith)]
    exact h2
  calc eLpNorm f 2 ((volume Qs)⁻¹ • volume.restrict (Qs ∩ Ω))
      ≤ eLpNorm f 2 (c • ((volume V)⁻¹ • volume.restrict V)) := eLpNorm_mono_measure f hμ
    _ = c ^ (1 / (2 : ℝ≥0∞).toReal) * eLpNorm f 2 ((volume V)⁻¹ • volume.restrict V) := by
        rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num),
          eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num)]
        simp only [eLpNorm', lintegral_smul_measure, smul_eq_mul]
        · exact ENNReal.mul_rpow_of_nonneg _ _ (div_nonneg zero_le_one ENNReal.toReal_nonneg)
        all_goals first
          | exact hν
          | exact hν.smul_measure c
    _ ≤ c * spaceTimeMeanLpNorm V 2 f := by
        refine mul_le_mul' ?_ le_rfl
        calc c ^ (1 / (2 : ℝ≥0∞).toReal) ≤ c ^ (1 : ℝ) :=
              ENNReal.rpow_le_rpow_of_exponent_le hc1 hhalf
          _ = c := ENNReal.rpow_one c

/-- **The `L^∞` bound on `Q_{3r/2} ∩ Ω`** from the local bound (plan step 6): if
`LocalLinftyBound Ω u ψ T ρ₀ C₂` holds with `t ≤ T` and `r/2 ≤ ρ₀`, then
`‖u‖_{L^∞(Q_{3r/2}(x, t) ∩ Ω)} ≤ C₂ (4^{d+2} ‖u‖_{L̲²(Q_{2r} ∩ Ω)} + sup_{Q_{2r} ∩ Ω} |ψ|)`.
The local bound is used on `Q_{r/2}(z)`, `z` in a countable dense set, with `Q_{r/2}(z) ⊆ Q_{2r}`;
every point of `Q_{3r/2}` lies in some `Q_{r/4}(z)` of this family. -/
theorem essSupNorm_le_of_localLinftyBound {Ω : Set (Vec d × ℝ)} (hΩ : MeasurableSet Ω)
    {u ψ : Vec d × ℝ → ℝ} (hu : AEStronglyMeasurable u (volume.restrict Ω)) {T ρ₀ C₂ : ℝ}
    (hL : LocalLinftyBound Ω u ψ T ρ₀ C₂) {x : Vec d}
    {t r : ℝ} (hr : 0 < r) (htT : t ≤ T) (hρ₀ : r / 2 ≤ ρ₀) :
    essSupNorm (backwardCylinder x t (3 * r / 2) ∩ Ω) u ≤
      ENNReal.ofReal C₂ * (ENNReal.ofReal (4 ^ (d + 2)) *
          spaceTimeMeanLpNorm (backwardCylinder x t (2 * r) ∩ Ω) 2 u +
        ⨆ w ∈ backwardCylinder x t (2 * r) ∩ Ω, ENNReal.ofReal |ψ w|) := by
  set L := ENNReal.ofReal C₂ * (ENNReal.ofReal (4 ^ (d + 2)) *
      spaceTimeMeanLpNorm (backwardCylinder x t (2 * r) ∩ Ω) 2 u +
    ⨆ w ∈ backwardCylinder x t (2 * r) ∩ Ω, ENNReal.ofReal |ψ w|) with hLdef
  have hgood : ∀ z : Vec d × ℝ, z.2 ≤ t → euclideanNorm (z.1 - x) < 3 * r / 2 →
      t - 15 * r ^ 2 / 4 ≤ z.2 →
      ∀ᵐ w ∂(volume.restrict (backwardCylinder z.1 z.2 (r / 2 / 2) ∩ Ω)),
        ENNReal.ofReal |u w| ≤ L := by
    intro z hz1 hz2 hz3
    have hsub := backwardCylinder_half_subset hz1 hz2 hz3
    filter_upwards [hL z (hz1.trans htT) (r / 2) ⟨by positivity, hρ₀⟩] with w hw
    refine hw.trans (mul_le_mul' le_rfl
      (add_le_add (eLpNorm_cylinder_le_spaceTimeMean hr hsub
        (hu.mono_measure (Measure.restrict_mono inter_subset_right le_rfl))) ?_))
    exact biSup_mono fun w' hw' => inter_subset_inter_left Ω hsub hw'
  rw [essSupNorm]
  refine essSup_le_of_ae_le _ ?_
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (Vec d × ℝ)
  have : Countable D := hDc.to_subtype
  have hall : ∀ᵐ w ∂(volume : Measure (Vec d × ℝ)), ∀ z : D,
      ((z : Vec d × ℝ).2 ≤ t ∧ euclideanNorm ((z : Vec d × ℝ).1 - x) < 3 * r / 2 ∧
        t - 15 * r ^ 2 / 4 ≤ (z : Vec d × ℝ).2) →
      w ∈ backwardCylinder (z : Vec d × ℝ).1 (z : Vec d × ℝ).2 (r / 2 / 2) ∩ Ω →
      ENNReal.ofReal |u w| ≤ L := by
    refine ae_all_iff.2 fun z => ?_
    by_cases hz : (z : Vec d × ℝ).2 ≤ t ∧ euclideanNorm ((z : Vec d × ℝ).1 - x) < 3 * r / 2 ∧
        t - 15 * r ^ 2 / 4 ≤ (z : Vec d × ℝ).2
    · have h := hgood z hz.1 hz.2.1 hz.2.2
      rw [ae_restrict_iff' ((measurableSet_backwardCylinder_E3 _ _ _).inter hΩ)] at h
      filter_upwards [h] with w hw _ hw'
      exact hw hw'
    · exact Eventually.of_forall fun w h => absurd h hz
  filter_upwards [ae_restrict_of_ae hall,
    ae_restrict_mem ((measurableSet_backwardCylinder_E3 x t (3 * r / 2)).inter hΩ)] with w hw hwV
  obtain ⟨hw1, hw2, hw3⟩ := mem_backwardCylinder_iff.1 hwV.1
  have hr2 : (0 : ℝ) < r ^ 2 := by positivity
  set m := min t (w.2 + r ^ 2 / 16) with hm
  have hm1 : w.2 < m := lt_min hw3 (by linarith)
  set O := {z : Vec d × ℝ | euclideanNorm (z.1 - w.1) < r / 4 ∧
    euclideanNorm (z.1 - x) < 3 * r / 2 ∧ w.2 < z.2 ∧ z.2 < m} with hO
  have hOopen : IsOpen O :=
    (isOpen_lt (continuous_euclideanNorm_e37.comp (continuous_fst.sub continuous_const))
      continuous_const).inter
      ((isOpen_lt (continuous_euclideanNorm_e37.comp (continuous_fst.sub continuous_const))
        continuous_const).inter
        ((isOpen_lt continuous_const continuous_snd).inter
          (isOpen_lt continuous_snd continuous_const)))
  have hOne : O.Nonempty := by
    refine ⟨(w.1, (w.2 + m) / 2), ?_, hw1, ?_, ?_⟩
    · show euclideanNorm (w.1 - w.1) < r / 4
      have h0 : PDE.vecEuclideanNorm (0 : Vec d) = 0 := PDE.vecEuclideanNorm_eq_zero_iff.2 rfl
      rw [sub_self]
      exact h0.trans_lt (by linarith)
    · show w.2 < (w.2 + m) / 2
      linarith
    · show (w.2 + m) / 2 < m
      linarith
  obtain ⟨z, hzD, hz1, hz2, hz3, hz4⟩ := hDd.exists_mem_open hOopen hOne
  have hzt : z.2 < t := hz4.trans_le (min_le_left _ _)
  have hzw : z.2 < w.2 + r ^ 2 / 16 := hz4.trans_le (min_le_right _ _)
  have hz5 : t - 15 * r ^ 2 / 4 ≤ z.2 := by nlinarith
  have hwc : w ∈ backwardCylinder z.1 z.2 (r / 2 / 2) ∩ Ω := by
    refine ⟨mem_backwardCylinder_iff.2 ⟨?_, by nlinarith, hz3⟩, hwV.2⟩
    have hsymm : euclideanNorm (w.1 - z.1) = euclideanNorm (z.1 - w.1) :=
      PDE.vecEuclideanNorm_sub_comm _ _
    rw [hsymm]
    linarith
  exact hw ⟨z, hzD⟩ ⟨hzt.le, hz2, hz5⟩ hwc

/-! ## Proposition E.3 -/

private theorem parabolicHolderSeminorm_mono_e37 {β : ℝ} {V W : Set (Vec d × ℝ)} (h : V ⊆ W)
    (ψ : Vec d × ℝ → ℝ) : parabolicHolderSeminorm β V ψ ≤ parabolicHolderSeminorm β W ψ := by
  unfold parabolicHolderSeminorm
  exact iSup₂_le fun z hz => iSup₂_le fun w hw =>
    le_iSup₂_of_le z (h hz) (le_iSup₂_of_le w (h hw) le_rfl)

/-- **Proposition E.3 from its inputs** (card E3-7; library FILL for AKM.txt 30267-30287, proof
30288, with errata E3-r and E3-gamma): `PropositionE3Inputs d Λ` gives
`propositionE3_statement d Λ`, with `γ = decayExponent (1/(2C))` and
`C(U) = (1 + C') C₂ 4^{d+2} + (1 + C') C₂ + C' max(1, diam U)`, where `C'` is the constant of
the Hölder bound from the truncations (cards E3-5, E3-6). The sum
`‖u‖_{L^∞(Q_r ∩ Ω)} + r^{γ∧β} [u]_{γ∧β}` is bounded by `(1 + C') ‖u‖_{L^∞(Q_{3r/2} ∩ Ω)}` plus
`C' r^β [ψ]_β`, with `r^β ≤ max(1, diam U)`, and the `L^∞` norm on `Q_{3r/2} ∩ Ω` by the mean
on `Q_{2r} ∩ Ω` and `sup |ψ|` (`essSupNorm_le_of_localLinftyBound`). -/
theorem propositionE3_of (d : ℕ) (Λ : ℝ) (h : PropositionE3Inputs d Λ) :
    propositionE3_statement d Λ := by
  intro U hU hUb
  obtain ⟨η, C, C₂, hη0, hη, hC, hC₂, hin⟩ := h U hU hUb
  have hUo : IsOpen U := by
    rcases hU with ⟨hUo, -⟩
    exact hUo
  obtain ⟨C', hC', hHol⟩ :=
    essParabolicHolderSeminorm_le_of_truncationWeakHarnack (d := d) hη0 hη hC
  have hθ0 : 0 < 1 / (2 * C) := div_pos one_pos (by linarith)
  have hθ1 : 1 / (2 * C) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  set D := e3Diam U with hD
  set Cf := (1 + C') * C₂ * 4 ^ (d + 2) + (1 + C') * C₂ + C' * max 1 D with hCf
  refine ⟨decayExponent (1 / (2 * C)), decayExponent_pos hθ0 hθ1, Cf, ?_⟩
  intro t₀ t₁ ht β hβ a ψ u hψ hu hbd x _hx t ht' r hr hrD
  obtain ⟨hext, hrest⟩ := hin t₀ t₁ ht
  obtain ⟨hW, hW', hL⟩ := hrest β hβ a ψ u hψ hu hbd
  have hrD' : r ≤ D := hrD.trans (min_le_left _ _)
  have hΩ : MeasurableSet (U ×ˢ Ioo t₀ t₁) := hUo.measurableSet.prod measurableSet_Ioo
  have hHol' := hHol β hβ (U ×ˢ Ioo t₀ t₁) hΩ u.toFun ψ.toFun x t r t₁ D hr ht'.2.le
    (by linarith) hext hW hW'
  have hE := essSupNorm_le_of_localLinftyBound hΩ u.memL2.aestronglyMeasurable hL (x := x) hr
    ht'.2.le (by linarith)
  have hsub1 : backwardCylinder x t r ∩ U ×ˢ Ioo t₀ t₁ ⊆
      backwardCylinder x t (3 * r / 2) ∩ U ×ˢ Ioo t₀ t₁ :=
    inter_subset_inter_left _ (backwardCylinder_mono hr.le (by linarith))
  have hsub2 : backwardCylinder x t (3 * r / 2) ∩ U ×ˢ Ioo t₀ t₁ ⊆
      backwardCylinder x t (2 * r) ∩ U ×ˢ Ioo t₀ t₁ :=
    inter_subset_inter_left _ (backwardCylinder_mono (by positivity) (by linarith))
  have hA : essSupNorm (backwardCylinder x t r ∩ U ×ˢ Ioo t₀ t₁) u.toFun ≤
      essSupNorm (backwardCylinder x t (3 * r / 2) ∩ U ×ˢ Ioo t₀ t₁) u.toFun := by
    unfold essSupNorm
    exact essSup_mono_measure (Measure.absolutelyContinuous_of_le
      (Measure.restrict_mono hsub1 le_rfl))
  have hS' := parabolicHolderSeminorm_mono_e37 (β := β) hsub2 ψ.toFun
  have hrβ : ENNReal.ofReal (r ^ β) ≤ ENNReal.ofReal (max 1 D) := by
    refine ENNReal.ofReal_le_ofReal ?_
    rcases le_or_gt r 1 with h1 | h1
    · exact (Real.rpow_le_one hr.le h1 hβ.1.le).trans (le_max_left _ _)
    · calc r ^ β ≤ r ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1.le hβ.2
        _ = r := Real.rpow_one r
        _ ≤ max 1 D := hrD'.trans (le_max_right _ _)
  have h1C' : (0 : ℝ) ≤ 1 + C' := by linarith
  have hM : (0 : ℝ) ≤ max 1 D := zero_le_one.trans (le_max_left _ _)
  have hA0 : 0 ≤ (1 + C') * C₂ * 4 ^ (d + 2) :=
    mul_nonneg (mul_nonneg h1C' hC₂) (by positivity)
  have hB0 : 0 ≤ (1 + C') * C₂ := mul_nonneg h1C' hC₂
  have hC0 : 0 ≤ C' * max 1 D := mul_nonneg hC' hM
  have e1 : ENNReal.ofReal ((1 + C') * C₂ * 4 ^ (d + 2)) =
      (1 + ENNReal.ofReal C') * ENNReal.ofReal C₂ * ENNReal.ofReal (4 ^ (d + 2)) := by
    rw [ENNReal.ofReal_mul hB0, ENNReal.ofReal_mul h1C', ENNReal.ofReal_add zero_le_one hC',
      ENNReal.ofReal_one]
  have e2 : ENNReal.ofReal ((1 + C') * C₂) = (1 + ENNReal.ofReal C') * ENNReal.ofReal C₂ := by
    rw [ENNReal.ofReal_mul h1C', ENNReal.ofReal_add zero_le_one hC', ENNReal.ofReal_one]
  have e3 : ENNReal.ofReal (C' * max 1 D) = ENNReal.ofReal C' * ENNReal.ofReal (max 1 D) :=
    ENNReal.ofReal_mul hC'
  rw [parabolicHolderNorm]
  set E := essSupNorm (backwardCylinder x t (3 * r / 2) ∩ U ×ˢ Ioo t₀ t₁) u.toFun with hEdef
  set m := spaceTimeMeanLpNorm (backwardCylinder x t (2 * r) ∩ U ×ˢ Ioo t₀ t₁) 2 u.toFun
    with hm
  set P := ⨆ w ∈ backwardCylinder x t (2 * r) ∩ U ×ˢ Ioo t₀ t₁, ENNReal.ofReal |ψ.toFun w|
    with hP
  set S := parabolicHolderSeminorm β (backwardCylinder x t (2 * r) ∩ U ×ˢ Ioo t₀ t₁) ψ.toFun
    with hS
  set K := ENNReal.ofReal (4 ^ (d + 2)) with hK
  calc _ ≤ E + ENNReal.ofReal C' * (E + ENNReal.ofReal (max 1 D) * S) :=
        add_le_add hA (hHol'.trans (mul_le_mul' le_rfl (add_le_add le_rfl (mul_le_mul' hrβ hS'))))
    _ ≤ ENNReal.ofReal C₂ * (K * m + P) +
          ENNReal.ofReal C' * (ENNReal.ofReal C₂ * (K * m + P) + ENNReal.ofReal (max 1 D) * S) :=
        add_le_add hE (mul_le_mul' le_rfl (add_le_add hE le_rfl))
    _ = ENNReal.ofReal ((1 + C') * C₂ * 4 ^ (d + 2)) * m + ENNReal.ofReal ((1 + C') * C₂) * P +
          ENNReal.ofReal (C' * max 1 D) * S := by
        rw [e1, e2, e3]
        ring
    _ ≤ ENNReal.ofReal Cf * m + ENNReal.ofReal Cf * P + ENNReal.ofReal Cf * S :=
        add_le_add (add_le_add
          (mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl)
          (mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl))
          (mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl)
    _ = ENNReal.ofReal Cf * (m + (P + S)) := by ring

end QSH
