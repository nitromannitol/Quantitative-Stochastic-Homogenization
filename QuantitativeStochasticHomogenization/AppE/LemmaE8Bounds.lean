import QuantitativeStochasticHomogenization.AppE.LemmaE8Of

/-!
# Appendix E: Lemma E.8, Step 1 — the bounds on `u_δ` uniform in `δ`

Armstrong–Kuusi–Mourrat, proof of Lemma E.8, AKM.txt 30671-30672: "by Lemma E.4 and
Proposition E.3, the norm of u_δ in the spaces indicated in (E.28) is uniformly bounded in δ".

* `uDelta_local_bounds`: on `{|x| ⩽ R₀, t ⩾ t₀}` (`t₀ > 0`), the continuous representative
  `HolderRep.holderRep u_δ` is bounded and parabolic `β`-Hölder with a constant `M` independent of
  `δ ⩽ 1/(R₀ + 3)`. Proof: Proposition E.3 (ball case) on `Q_r(x, t + r²/2)`, `r² ⩽ t₀/8`, whose
  datum vanishes there (`uDelta_E3_bound`), with the mean `L²` norm on `Q_{2r}` from (E.35)
  (`uDelta_mean_sq_le`); pairs at parabolic distance `⩾ r/2` by the bound `2M`. This is the
  hypothesis of the local Arzelà–Ascoli theorem (`localArzelaAscoli_statement`).
* `uDelta_energy_le`: `∫∫_{B_R × [t₀, t₁]} |∇u_δ|²` bounded uniformly in `δ` (first term of
  (E.35)), the energy hypothesis of `weakL2Compactness_statement`.

Lemma E.4 is not needed: the energy bound uniform in `δ` comes from the first term of (E.35)
(`uDelta_energy_le`), and the sup and Hölder bounds from Proposition E.3.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

noncomputable section

namespace QSH

namespace E8

variable {d : ℕ}

/-- The book's balls `B_r(x)` are open. -/
theorem isOpen_ball' (x : Vec d) (r : ℝ) : IsOpen (ball x r) :=
  isOpen_lt (continuous_euclideanNorm.comp (continuous_id.sub continuous_const)) continuous_const

/-- `|B_r(x)| = |B_r(0)|`. -/
theorem volume_ball_center (x : Vec d) {r : ℝ} (hr : 0 < r) :
    volume (ball x r) = volume (ball (0 : Vec d) r) := by
  rw [ball_eq_euclideanBall x hr, PDE.volume_euclideanBall_eq_unit_mul_of_pos x hr,
    ball_eq_euclideanBall (0 : Vec d) hr, PDE.volume_euclideanBall_eq_unit_mul_of_pos _ hr]

theorem volume_ball_ne_zero' {r : ℝ} (hr : 0 < r) : volume (ball (0 : Vec d) r) ≠ 0 :=
  (isOpen_ball' 0 r).measure_ne_zero volume ⟨0, by
    show euclideanNorm ((0 : Vec d) - 0) < r
    rw [sub_self, euclideanNorm_eq_norm_toLp]
    simpa using hr⟩

/-- **The bounds uniform in `δ`** (AKM.txt 30671-30672, the `C^{0,β}_par` part of (E.28) on the
compacts of `(0, ∞) × ℝ^d`). -/
theorem uDelta_local_bounds {Λ : ℝ} (hE3 : propositionE3_balls_statement d Λ) :
    ∃ β : ℝ, 0 < β ∧ ∀ C α : ℝ, 0 ≤ α → ∀ t₀ R₀ : ℝ, 0 < t₀ → 0 ≤ R₀ → ∃ M : ℝ,
      ∀ δ (hδ : 0 < δ), δ ≤ 1 / (R₀ + 3) → ∀ (a : CoefficientField d Λ)
        (u : PDE.ParH1Function (ball (0 : Vec d) (1 / δ)) (Ici 0)),
        IsParabolicSolution a (ball (0 : Vec d) (1 / δ)) (Ici 0) u (fun _ => 0) →
        (∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
          H01 (ball (0 : Vec d) (1 / δ)) (PDE.parSlice u.toFun t) (PDE.parSlice u.grad t)) →
        (∀ᵐ x ∂(volume.restrict (ball (0 : Vec d) (1 / δ))),
          u.toFun (x, 0) = gammaDelta hδ x) →
        (∀ t : ℝ, 0 < t →
          eLpNorm (fun z => greenWeight d α δ z.2 z.1 * euclideanNorm (u.grad z)) 2
              (volume.restrict (ball (0 : Vec d) (1 / δ) ×ˢ Ioo 0 t)) +
            eLpNorm (fun x => u.toFun (x, t) * greenWeight d α δ t x) 2
              (volume.restrict (ball (0 : Vec d) (1 / δ))) ≤
          ENNReal.ofReal (C * 2 * (t + δ ^ 2) ^ ((d : ℝ) / 4))) →
        ∀ z w : Vec d × ℝ, euclideanNorm z.1 ≤ R₀ → t₀ ≤ z.2 → euclideanNorm w.1 ≤ R₀ →
          t₀ ≤ w.2 →
          |HolderRep.holderRep u.toFun z| ≤ M ∧
            |HolderRep.holderRep u.toFun z - HolderRep.holderRep u.toFun w| ≤
              M * parabolicDist z w ^ β := by
  obtain ⟨γ₃, hγ₃, CE, hC⟩ := hE3
  have hCE := uDelta_E3_bound (d := d) hC
  set β := min γ₃ 1 with hβdef
  have hβ : 0 < β := lt_min hγ₃ one_pos
  refine ⟨β, hβ, fun C α hα t₀ R₀ ht₀ hR₀ => ?_⟩
  set r : ℝ := min 1 (Real.sqrt (t₀ / 8)) with hrdef
  have hr : 0 < r := lt_min one_pos (Real.sqrt_pos.2 (by positivity))
  have hr1 : r ≤ 1 := min_le_left _ _
  have hr2 : r ^ 2 ≤ t₀ / 8 := by
    have h := pow_le_pow_left₀ hr.le (min_le_right 1 (Real.sqrt (t₀ / 8))) 2
    rwa [Real.sq_sqrt (by positivity)] at h
  set s : ℝ := t₀ / 2 with hsdef
  have hs : 0 < s := by positivity
  set X₀ : ℝ≥0∞ := ENNReal.ofReal ((C * 2) ^ 2 * s ^ (-(d : ℝ) / 2)) /
    volume (ball (0 : Vec d) (2 * r)) with hX₀
  have hX₀t : X₀ ≠ ⊤ :=
    ENNReal.div_ne_top ENNReal.ofReal_ne_top (volume_ball_ne_zero' (by positivity))
  set Y : ℝ≥0∞ := X₀ ^ (((2 : ℕ) : ℝ)⁻¹) with hYdef
  have hYt : Y ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hX₀t
  set B : ℝ≥0∞ := ENNReal.ofReal CE * Y with hBdef
  have hB : B ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hYt
  have hrβ0 : ENNReal.ofReal (r ^ β) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hr β)).ne'
  have hBr : B / ENNReal.ofReal (r ^ β) ≠ ⊤ := ENNReal.div_ne_top hB hrβ0
  set M₁ : ℝ := B.toReal with hM₁
  set M₂ : ℝ := (B / ENNReal.ofReal (r ^ β)).toReal with hM₂
  have hM₁0 : 0 ≤ M₁ := ENNReal.toReal_nonneg
  refine ⟨max M₁ (max M₂ (2 * M₁ * (2 / r) ^ β)), ?_⟩
  intro δ hδ hδR a u hu hH01 hinit hE
  have hR3 : (0 : ℝ) < R₀ + 3 := by linarith
  have hRδ : R₀ + 3 ≤ 1 / δ := (le_one_div hR3 hδ).2 hδR
  have hδ1 : δ < 1 := by
    have h3 : (3 : ℝ) ≤ 1 / δ := by linarith
    rw [le_div_iff₀ hδ] at h3
    linarith
  -- the cylinder around a point of the region
  have key : ∀ z : Vec d × ℝ, euclideanNorm z.1 ≤ R₀ → t₀ ≤ z.2 →
      z ∈ backwardCylinder z.1 (z.2 + r ^ 2 / 2) r ∧
      IsOpen (backwardCylinder z.1 (z.2 + r ^ 2 / 2) r) ∧
      IntegrableOn u.toFun (backwardCylinder z.1 (z.2 + r ^ 2 / 2) r) ∧
      essSupNorm (backwardCylinder z.1 (z.2 + r ^ 2 / 2) r) u.toFun ≤ B ∧
      essParabolicHolderSeminorm β (backwardCylinder z.1 (z.2 + r ^ 2 / 2) r) u.toFun ≤
        B / ENNReal.ofReal (r ^ β) := by
    intro z hz1 hz2
    set x := z.1
    set t' := z.2 + r ^ 2 / 2 with ht'
    have hball : ball x (2 * r) ⊆ ball (0 : Vec d) (1 / δ) := fun y hy => by
      have hy' : euclideanNorm (y - x) < 2 * r := hy
      show euclideanNorm (y - 0) < 1 / δ
      rw [sub_zero]
      have h := euclideanNorm_add_le (y - x) x
      rw [sub_add_cancel] at h
      linarith
    have hBig : backwardCylinder x t' (2 * r) ⊆
        ball (0 : Vec d) (1 / δ) ×ˢ Ioo 0 (t' + 4 * r ^ 2) := by
      rintro ⟨y, τ⟩ ⟨hy, hτ⟩
      refine ⟨hball hy, ?_, ?_⟩
      · have := hτ.1
        nlinarith
      · have := hτ.2
        nlinarith
    have hW2 : backwardCylinder x t' r ⊆ backwardCylinder x t' (2 * r) := by
      refine prod_mono (fun y hy => ?_) (Ioo_subset_Ioo (by nlinarith) le_rfl)
      have hy' : euclideanNorm (y - x) < r := hy
      show euclideanNorm (y - x) < 2 * r
      linarith
    have hx : x ∈ ball (0 : Vec d) (1 / δ) := hball (by
      show euclideanNorm (x - x) < 2 * r
      rw [sub_self, euclideanNorm_eq_norm_toLp]
      simpa using (by positivity : (0 : ℝ) < 2 * r))
    have hst : s ≤ t' - 4 * r ^ 2 := by simp only [hsdef, ht']; nlinarith
    have hb := hCE δ hδ hδ1 a u hu hH01 hinit s hs x hx t' r hr (by linarith) hst
    rw [inter_eq_left.2 (hW2.trans hBig), inter_eq_left.2 hBig] at hb
    have hS0 : volume (ball x (2 * r)) ≠ 0 := by
      rw [volume_ball_center x (by positivity)]; exact volume_ball_ne_zero' (by positivity)
    have hSt : volume (ball x (2 * r)) ≠ ⊤ := by
      rw [volume_ball_center x (by positivity)]; exact (volume_ball_zero_lt_top _).ne
    have hm := uDelta_mean_sq_le hα hE hball hS0 hSt hs (a := t' - (2 * r) ^ 2) (b := t')
      (by simp only [hsdef, ht']; nlinarith) (by nlinarith)
    rw [volume_ball_center x (by positivity)] at hm
    have hmean : spaceTimeMeanLpNorm (backwardCylinder x t' (2 * r)) 2 u.toFun ≤ Y := by
      calc spaceTimeMeanLpNorm (backwardCylinder x t' (2 * r)) 2 u.toFun
          = (spaceTimeMeanLpNorm (backwardCylinder x t' (2 * r)) 2 u.toFun ^ 2) ^
              (((2 : ℕ) : ℝ)⁻¹) := (ENNReal.pow_rpow_inv_natCast two_ne_zero _).symm
        _ ≤ X₀ ^ (((2 : ℕ) : ℝ)⁻¹) := ENNReal.rpow_le_rpow hm (by positivity)
    have hEB : essSupNorm (backwardCylinder x t' r) u.toFun + ENNReal.ofReal (r ^ β) *
        essParabolicHolderSeminorm β (backwardCylinder x t' r) u.toFun ≤ B :=
      hb.trans (by rw [hBdef]; gcongr)
    have hWsub : backwardCylinder x t' r ⊆ ball (0 : Vec d) (1 / δ) ×ˢ Ici 0 :=
      (hW2.trans hBig).trans (prod_mono subset_rfl fun τ hτ => mem_Ici.2 hτ.1.le)
    have hWt : volume (backwardCylinder x t' r) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (measure_mono (hW2.trans hBig))
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
      exact ENNReal.mul_ne_top (volume_ball_zero_lt_top _).ne ENNReal.ofReal_ne_top
    have : IsFiniteMeasure (volume.restrict (backwardCylinder x t' r)) :=
      isFiniteMeasure_restrict.2 hWt
    refine ⟨⟨?_, ?_, ?_⟩, (isOpen_ball' x r).prod isOpen_Ioo,
      (u.memL2.mono_measure (Measure.restrict_mono hWsub le_rfl)).integrable one_le_two,
      le_self_add.trans hEB, ?_⟩
    · show euclideanNorm (x - x) < r
      rw [sub_self, euclideanNorm_eq_norm_toLp]
      simpa using hr
    · simp only [ht']; nlinarith
    · simp only [ht']; nlinarith
    · rw [ENNReal.le_div_iff_mul_le (Or.inl hrβ0) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
      exact le_add_self.trans hEB
  -- the bounds
  have hpt : ∀ z : Vec d × ℝ, euclideanNorm z.1 ≤ R₀ → t₀ ≤ z.2 →
      |HolderRep.holderRep u.toFun z| ≤ M₁ := by
    intro z hz1 hz2
    obtain ⟨hzW, hWo, hWi, hWs, hWh⟩ := key z hz1 hz2
    exact (HolderRep.abs_holderRep_le_essSupNorm hWo hWi hβ (ne_top_of_le_ne_top hBr hWh)
      (ne_top_of_le_ne_top hB hWs) hzW).trans (ENNReal.toReal_mono hB hWs)
  intro z w hz1 hz2 hw1 hw2
  refine ⟨(hpt z hz1 hz2).trans (le_max_left _ _), ?_⟩
  have hρ0 : 0 ≤ parabolicDist z w := HolderRep.parabolicDist_nonneg z w
  have hρβ : 0 ≤ parabolicDist z w ^ β := Real.rpow_nonneg hρ0 β
  by_cases hρ : parabolicDist z w < r / 2
  · obtain ⟨hzW, hWo, hWi, hWs, hWh⟩ := key z hz1 hz2
    have hx : euclideanNorm (z.1 - w.1) < r / 2 :=
      lt_of_le_of_lt (le_add_of_nonneg_right (Real.sqrt_nonneg _)) hρ
    have ht : Real.sqrt |z.2 - w.2| < r / 2 :=
      lt_of_le_of_lt (le_add_of_nonneg_left
        (Real.sqrt_nonneg _ : 0 ≤ euclideanNorm (z.1 - w.1))) hρ
    rw [Real.sqrt_lt' (by positivity), abs_lt] at ht
    have hwW : w ∈ backwardCylinder z.1 (z.2 + r ^ 2 / 2) r := by
      refine ⟨?_, ?_, ?_⟩
      · show euclideanNorm (w.1 - z.1) < r
        rw [HolderRep.euclideanNorm_sub_comm]
        linarith
      · nlinarith [ht.2]
      · nlinarith [ht.1]
    refine (HolderRep.abs_holderRep_sub_le hWo hβ hWi (ne_top_of_le_ne_top hBr hWh) hzW
      hwW).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ hρβ
    exact (ENNReal.toReal_mono hBr hWh).trans ((le_max_left _ _).trans (le_max_right _ _))
  · push Not at hρ
    have h2 : 1 ≤ (2 / r) ^ β * parabolicDist z w ^ β := by
      rw [← Real.mul_rpow (by positivity) hρ0]
      refine Real.one_le_rpow ?_ hβ.le
      rw [div_mul_eq_mul_div, le_div_iff₀ hr]
      linarith
    calc |HolderRep.holderRep u.toFun z - HolderRep.holderRep u.toFun w|
        ≤ |HolderRep.holderRep u.toFun z| + |HolderRep.holderRep u.toFun w| := abs_sub _ _
      _ ≤ M₁ + M₁ := add_le_add (hpt z hz1 hz2) (hpt w hw1 hw2)
      _ = 2 * M₁ * 1 := by ring
      _ ≤ 2 * M₁ * ((2 / r) ^ β * parabolicDist z w ^ β) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 2 * M₁ * (2 / r) ^ β * parabolicDist z w ^ β := by ring
      _ ≤ max M₁ (max M₂ (2 * M₁ * (2 / r) ^ β)) * parabolicDist z w ^ β :=
          mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hρβ

/-- **The energy of `u_δ` on cylinders after a time `t₀ > 0`, uniformly in `δ ⩽ 1`** (the
`L²(∇)` part of (E.28)): from the first term of (E.35) (constant `C ⩾ 0`), since
`ψ_{α,δ}(t, x) ⩾ (t + δ²)^{d/2} ⩾ t₀^{d/2}` for `t ⩾ t₀`. -/
theorem uDelta_energy_le {δ α C t₀ t₁ R : ℝ} (hα : 0 ≤ α) (hC : 0 ≤ C) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (ht₀ : 0 < t₀) (ht : t₀ ≤ t₁) (hR : R ≤ 1 / δ)
    {u : PDE.ParH1Function (ball (0 : Vec d) (1 / δ)) (Ici 0)}
    (hE : ∀ t : ℝ, 0 < t →
        eLpNorm (fun z => greenWeight d α δ z.2 z.1 * euclideanNorm (u.grad z)) 2
            (volume.restrict (ball (0 : Vec d) (1 / δ) ×ˢ Ioo 0 t)) +
          eLpNorm (fun x => u.toFun (x, t) * greenWeight d α δ t x) 2
            (volume.restrict (ball (0 : Vec d) (1 / δ))) ≤
        ENNReal.ofReal (C * 2 * (t + δ ^ 2) ^ ((d : ℝ) / 4))) :
    ∫⁻ z in ball (0 : Vec d) R ×ˢ Icc t₀ t₁, ENNReal.ofReal (euclideanSq (u.grad z)) ≤
      ENNReal.ofReal (((t₀ ^ ((d : ℝ) / 2)) ^ 2)⁻¹ *
        (C * 2 * (t₁ + 2) ^ ((d : ℝ) / 4)) ^ 2) := by
  set T : ℝ := t₁ + 1
  have hT : 0 < T := by simp only [T]; linarith
  set g : Vec d × ℝ → ℝ := fun z => greenWeight d α δ z.2 z.1 * euclideanNorm (u.grad z)
  set big := ball (0 : Vec d) (1 / δ) ×ˢ Ioo 0 T
  have hg : eLpNorm g 2 (volume.restrict big) ≤
      ENNReal.ofReal (C * 2 * (T + δ ^ 2) ^ ((d : ℝ) / 4)) := le_self_add.trans (hE T hT)
  set c : ℝ := t₀ ^ ((d : ℝ) / 2)
  have hc0 : 0 < c := Real.rpow_pos_of_pos ht₀ _
  have hSbig : ball (0 : Vec d) R ×ˢ Icc t₀ t₁ ⊆ big := by
    refine prod_mono (fun y hy => ?_) fun τ hτ => ⟨by linarith [hτ.1], by
      simp only [T]; linarith [hτ.2]⟩
    have hy' : euclideanNorm (y - 0) < R := hy
    show euclideanNorm (y - 0) < 1 / δ
    linarith
  have hSm : MeasurableSet (ball (0 : Vec d) R ×ˢ Icc t₀ t₁) :=
    (isOpen_ball' 0 R).measurableSet.prod measurableSet_Icc
  have hpt : ∀ z ∈ ball (0 : Vec d) R ×ˢ Icc t₀ t₁, ENNReal.ofReal (euclideanSq (u.grad z)) ≤
      ENNReal.ofReal ((c ^ 2)⁻¹) * ENNReal.ofReal (g z ^ 2) := by
    intro z hz
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hτ : t₀ ≤ z.2 := hz.2.1
    have hw : c ≤ greenWeight d α δ z.2 z.1 := by
      unfold greenWeight
      calc c ≤ (z.2 + δ ^ 2) ^ ((d : ℝ) / 2) :=
            Real.rpow_le_rpow ht₀.le (by nlinarith) (by positivity)
        _ ≤ _ := le_mul_of_one_le_right (Real.rpow_nonneg (by nlinarith) _) (Real.one_le_exp (by
            have := euclideanSq_nonneg' z.1
            have : 0 < z.2 + δ ^ 2 := by nlinarith
            positivity))
    have hw2 : c ^ 2 ≤ greenWeight d α δ z.2 z.1 ^ 2 := pow_le_pow_left₀ hc0.le hw 2
    have hn : euclideanNorm (u.grad z) ^ 2 = euclideanSq (u.grad z) :=
      Real.sq_sqrt (euclideanSq_nonneg' _)
    have hs0 : 0 ≤ euclideanSq (u.grad z) := euclideanSq_nonneg' _
    simp only [g, mul_pow, hn]
    calc euclideanSq (u.grad z) = (c ^ 2)⁻¹ * (c ^ 2 * euclideanSq (u.grad z)) := by
          field_simp
      _ ≤ (c ^ 2)⁻¹ * (greenWeight d α δ z.2 z.1 ^ 2 * euclideanSq (u.grad z)) := by gcongr
  have hgm : AEStronglyMeasurable g (volume.restrict big) :=
    aestronglyMeasurable_of_eLpNorm_ne_top (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hg)
  have hb0 : 0 ≤ C * 2 * (T + δ ^ 2) ^ ((d : ℝ) / 4) := by
    have : 0 < T + δ ^ 2 := by positivity
    positivity
  calc ∫⁻ z in ball (0 : Vec d) R ×ˢ Icc t₀ t₁, ENNReal.ofReal (euclideanSq (u.grad z))
      ≤ ∫⁻ z in ball (0 : Vec d) R ×ˢ Icc t₀ t₁,
          ENNReal.ofReal ((c ^ 2)⁻¹) * ENNReal.ofReal (g z ^ 2) := setLIntegral_mono' hSm hpt
    _ ≤ ∫⁻ z in big, ENNReal.ofReal ((c ^ 2)⁻¹) * ENNReal.ofReal (g z ^ 2) :=
        lintegral_mono_set hSbig
    _ = ENNReal.ofReal ((c ^ 2)⁻¹) * eLpNorm g 2 (volume.restrict big) ^ 2 := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_ofReal_sq_eq _ hgm]
    _ ≤ ENNReal.ofReal ((c ^ 2)⁻¹) *
          ENNReal.ofReal (C * 2 * (T + δ ^ 2) ^ ((d : ℝ) / 4)) ^ 2 := by gcongr
    _ = ENNReal.ofReal ((c ^ 2)⁻¹ * (C * 2 * (T + δ ^ 2) ^ ((d : ℝ) / 4)) ^ 2) := by
        rw [← ENNReal.ofReal_pow hb0, ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have hT2 : T + δ ^ 2 ≤ t₁ + 2 := by simp only [T]; nlinarith
        have h4 := Real.rpow_le_rpow (by positivity) hT2 (by positivity : 0 ≤ (d : ℝ) / 4)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb0
          (mul_le_mul_of_nonneg_left h4 (by positivity)) 2) (by positivity)

/-- `s^{d/2} e^{a/s} ⩾ aᵈ/d! · 2^{-d/2}` for `0 < s ⩽ 2`, `a ⩾ 0` (from `e^x ⩾ xᵈ/d!`): the weight
`ψ_{α,δ}` of (E.35) is bounded below near `t = 0` away from the pole. -/
theorem rpow_mul_exp_ge {a s : ℝ} (ha : 0 ≤ a) (hs : 0 < s) (hs2 : s ≤ 2) :
    a ^ d / d.factorial * 2 ^ (-(d : ℝ) / 2) ≤ s ^ ((d : ℝ) / 2) * Real.exp (a / s) := by
  have he := Real.pow_div_factorial_le_exp (a / s) (div_nonneg ha hs.le) d
  have hsd : s ^ ((d : ℝ) / 2) * (a / s) ^ d = a ^ d * s ^ (-(d : ℝ) / 2) := by
    rw [div_pow, ← Real.rpow_natCast s d, mul_div_assoc', mul_comm, mul_div_assoc,
      ← Real.rpow_sub hs]
    ring_nf
  calc a ^ d / d.factorial * 2 ^ (-(d : ℝ) / 2)
      ≤ a ^ d / d.factorial * s ^ (-(d : ℝ) / 2) := by
        have hz : -(d : ℝ) / 2 ≤ 0 := by
          have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
          linarith
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hs hs2 hz) (by positivity)
    _ = s ^ ((d : ℝ) / 2) * ((a / s) ^ d / d.factorial) := by
        rw [mul_div_assoc', hsd]; ring
    _ ≤ s ^ ((d : ℝ) / 2) * Real.exp (a / s) := by gcongr

/-- `s^{d/2} e^{a/s} ⩾ min(1, aᵈ/d! · 2^{-d/2})` for every `s > 0`, `a ⩾ 0`. -/
theorem rpow_mul_exp_ge' {a s : ℝ} (ha : 0 ≤ a) (hs : 0 < s) :
    min 1 (a ^ d / d.factorial * 2 ^ (-(d : ℝ) / 2)) ≤ s ^ ((d : ℝ) / 2) * Real.exp (a / s) := by
  by_cases hs2 : s ≤ 2
  · exact (min_le_right _ _).trans (rpow_mul_exp_ge ha hs hs2)
  · refine (min_le_left _ _).trans (one_le_mul_of_one_le_of_one_le ?_ ?_)
    · exact Real.one_le_rpow (by linarith) (by positivity)
    · exact Real.one_le_exp (div_nonneg ha hs.le)

/-- **Proposition E.3 (ball case) for `u_δ` away from the pole, down to `t = 0`**: with the datum
`ψ = γ_δ(x)`, which vanishes on `B_{2r}(x)` when `δ + 2r ⩽ |x|`, the `L^∞` and Hölder norms of `u_δ`
on `Q_r(t, x) ∩ (B_{1/δ} × (0, t + 4r²))` are bounded by its mean `L²` norm on the same
intersection with `Q_{2r}(t, x)`, for every `t > 0`. -/
theorem uDelta_E3_bound_far {Λ γ₃ C : ℝ} (hC : propositionE3_balls_inner d Λ γ₃ C) :
    ∀ δ (hδ : 0 < δ), δ < 1 → ∀ (a : CoefficientField d Λ)
      (u : PDE.ParH1Function (ball (0 : Vec d) (1 / δ)) (Ici 0)),
      IsParabolicSolution a (ball (0 : Vec d) (1 / δ)) (Ici 0) u (fun _ => 0) →
      (∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
        H01 (ball (0 : Vec d) (1 / δ)) (PDE.parSlice u.toFun t) (PDE.parSlice u.grad t)) →
      (∀ᵐ x ∂(volume.restrict (ball (0 : Vec d) (1 / δ))), u.toFun (x, 0) = gammaDelta hδ x) →
      ∀ x ∈ ball (0 : Vec d) (1 / δ), ∀ t r : ℝ, 0 < r → r ≤ 1 / δ → 0 < t →
        δ + 2 * r ≤ euclideanNorm x →
        essSupNorm (backwardCylinder x t r ∩ ball (0 : Vec d) (1 / δ) ×ˢ Ioo 0 (t + 4 * r ^ 2))
            u.toFun +
          ENNReal.ofReal (r ^ min γ₃ 1) * essParabolicHolderSeminorm (min γ₃ 1)
            (backwardCylinder x t r ∩ ball (0 : Vec d) (1 / δ) ×ˢ Ioo 0 (t + 4 * r ^ 2)) u.toFun ≤
        ENNReal.ofReal C * spaceTimeMeanLpNorm
          (backwardCylinder x t (2 * r) ∩ ball (0 : Vec d) (1 / δ) ×ˢ Ioo 0 (t + 4 * r ^ 2)) 2
          u.toFun := by
  intro δ hδ hδ1 a u hu hH01 hinit x hx t r hr hrR ht hxδ
  have hR : 0 < 1 / δ := one_div_pos.2 hδ
  set t₁ : ℝ := t + 4 * r ^ 2
  have ht₁ : 0 < t₁ := by simp only [t₁]; positivity
  have hsub : Ioo (0 : ℝ) t₁ ⊆ Ici 0 := fun τ hτ => mem_Ici.2 hτ.1.le
  set v := PDE.Parabolic.NashLower.restrictParH1 subset_rfl hsub u
  have hv : IsParabolicSolution a (ball (0 : Vec d) (1 / δ)) (Ioo 0 t₁) v (fun _ => 0) :=
    E7.isParabolicSolution_restrict subset_rfl hsub hu
  set ψ : Vec d × ℝ → ℝ := fun z => (fun _ : ℝ => (1 : ℝ)) z.2 * gammaDelta hδ z.1 with hψ
  have hψc : ContDiff ℝ ∞ ψ := contDiff_const.mul ((gammaDelta_contDiff hδ).comp contDiff_fst)
  have hK : ∃ K : Set (Vec d), IsCompact K ∧ K ⊆ ball (0 : Vec d) (1 / δ) ∧
      ∀ z : Vec d × ℝ, z.1 ∉ K → ψ z = 0 :=
    ⟨tsupport (gammaDelta hδ), hasCompactSupport_gammaDelta hδ,
      tsupport_gammaDelta_subset_ball hδ hδ1, fun z hz => by
        simp only [hψ, image_eq_zero_of_notMem_tsupport hz, mul_zero]⟩
  have htmem : t ∈ Ioo (0 : ℝ) t₁ := ⟨ht, by simp only [t₁]; nlinarith⟩
  have hr' : r ≤ min (2 * (1 / δ)) (Real.sqrt (t₁ - 0)) := by
    refine le_min (by linarith) ?_
    rw [sub_zero]
    refine Real.le_sqrt_of_sq_le ?_
    simp only [t₁]
    nlinarith
  have hbound := hC 0 (1 / δ) hR 0 t₁ ht₁ 1 ⟨one_pos, le_rfl⟩ a ψ hψc hK v hv
    (uDelta_dirichletZero_eta hδ hδ1 continuous_const rfl hH01 hinit)
    x hx t htmem r hr hr'
  have hzero : ∀ z ∈ backwardCylinder x t (2 * r) ∩ ball (0 : Vec d) (1 / δ) ×ˢ Ioo 0 t₁,
      ψ z = 0 := by
    intro z hz
    have h1 : euclideanNorm (z.1 - x) < 2 * r := hz.1.1
    have h2 : z.1 ∉ ball (0 : Vec d) δ := fun h => by
      have h3 : euclideanNorm (z.1 - 0) < δ := h
      rw [sub_zero] at h3
      have h4 := euclideanNorm_add_le z.1 (x - z.1)
      rw [add_sub_cancel, HolderRep.euclideanNorm_sub_comm] at h4
      linarith
    simp only [hψ, gammaDelta_eq_zero hδ h2, mul_zero]
  have hsup0 : (⨆ z ∈ backwardCylinder x t (2 * r) ∩ ball (0 : Vec d) (1 / δ) ×ˢ Ioo 0 t₁,
      ENNReal.ofReal |ψ z|) = 0 :=
    le_antisymm (iSup₂_le fun z hz => by rw [hzero z hz]; simp) bot_le
  have hhol0 : parabolicHolderSeminorm 1
      (backwardCylinder x t (2 * r) ∩ ball (0 : Vec d) (1 / δ) ×ˢ Ioo 0 t₁) ψ = 0 :=
    le_antisymm (iSup₂_le fun z hz => iSup₂_le fun w hw => by
      rw [hzero z hz, hzero w hw]; simp) bot_le
  rw [hsup0, hhol0, mul_zero, add_zero, add_zero] at hbound
  exact hbound

/-- **Sup and Hölder bounds of the representative from cylinders**: if every point `z` of `V` has
an open neighbourhood `W` containing the points of `V` at parabolic distance `< r`, on which `u` is
integrable with `‖u‖_{L^∞(W)} ⩽ B` and `[u]_{C^{0,β}_par(W)} ⩽ B'` (essential), then
`holderRep u` is bounded by `B` on `V` and `β`-Hölder on `V` with constant
`max B (max B' (2B(2/r)^β))` (pairs at distance `⩾ r/2` by the bound `2B`). -/
theorem holderRep_bounds_of_cylinders {u : Vec d × ℝ → ℝ} {V : Set (Vec d × ℝ)} {β r B B' : ℝ}
    (hβ : 0 < β) (hr : 0 < r) (hB : 0 ≤ B) (hB' : 0 ≤ B')
    (hcyl : ∀ z ∈ V, ∃ W : Set (Vec d × ℝ), IsOpen W ∧ z ∈ W ∧ IntegrableOn u W ∧
      essSupNorm W u ≤ ENNReal.ofReal B ∧
      essParabolicHolderSeminorm β W u ≤ ENNReal.ofReal B' ∧
      ∀ w ∈ V, parabolicDist z w < r / 2 → w ∈ W) :
    ∀ z ∈ V, ∀ w ∈ V, |HolderRep.holderRep u z| ≤ B ∧
      |HolderRep.holderRep u z - HolderRep.holderRep u w| ≤
        max B (max B' (2 * B * (2 / r) ^ β)) * parabolicDist z w ^ β := by
  have hpt : ∀ z ∈ V, |HolderRep.holderRep u z| ≤ B := by
    intro z hz
    obtain ⟨W, hWo, hzW, hWi, hWs, hWh, -⟩ := hcyl z hz
    exact (HolderRep.abs_holderRep_le_essSupNorm hWo hWi hβ
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hWh)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hWs) hzW).trans
      (ENNReal.toReal_le_of_le_ofReal hB hWs)
  intro z hz w hw
  refine ⟨hpt z hz, ?_⟩
  have hρ0 : 0 ≤ parabolicDist z w := HolderRep.parabolicDist_nonneg z w
  have hρβ : 0 ≤ parabolicDist z w ^ β := Real.rpow_nonneg hρ0 β
  by_cases hρ : parabolicDist z w < r / 2
  · obtain ⟨W, hWo, hzW, hWi, hWs, hWh, hnear⟩ := hcyl z hz
    refine (HolderRep.abs_holderRep_sub_le hWo hβ hWi
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hWh) hzW (hnear w hw hρ)).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ hρβ
    exact (ENNReal.toReal_le_of_le_ofReal hB' hWh).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · push Not at hρ
    have h2 : 1 ≤ (2 / r) ^ β * parabolicDist z w ^ β := by
      rw [← Real.mul_rpow (by positivity) hρ0]
      refine Real.one_le_rpow ?_ hβ.le
      rw [div_mul_eq_mul_div, le_div_iff₀ hr]
      linarith
    calc |HolderRep.holderRep u z - HolderRep.holderRep u w|
        ≤ |HolderRep.holderRep u z| + |HolderRep.holderRep u w| := abs_sub _ _
      _ ≤ B + B := add_le_add (hpt z hz) (hpt w hw)
      _ = 2 * B * 1 := by ring
      _ ≤ 2 * B * ((2 / r) ^ β * parabolicDist z w ^ β) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 2 * B * (2 / r) ^ β * parabolicDist z w ^ β := by ring
      _ ≤ max B (max B' (2 * B * (2 / r) ^ β)) * parabolicDist z w ^ β :=
          mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hρβ

/-- **Slices of `u_δ` away from the pole, uniformly in `t > 0` and `δ`** (from (E.35)): on a set `S`
where `|x| ⩾ ε' > 0`, `∫_S u_δ(t, ·)² ⩽ (2C)²/m` with `m = min(1, aᵈ/d!·2^{-d/2})`, `a = αε'²/8`,
since `ψ_{α,δ}(t, x)² ⩾ m (t + δ²)^{d/2}` there (`rpow_mul_exp_ge'`). -/
theorem slice_lintegral_le_far {δ α C t ε' : ℝ} (hα : 0 < α) (ht : 0 < t) (hε' : 0 < ε')
    {u : Vec d × ℝ → ℝ} {S : Set (Vec d)} (hS : ∀ x ∈ S, ε' ≤ euclideanNorm x)
    (hSm : MeasurableSet S)
    (hE : eLpNorm (fun x => u (x, t) * greenWeight d α δ t x) 2 (volume.restrict S) ≤
      ENNReal.ofReal (C * 2 * (t + δ ^ 2) ^ ((d : ℝ) / 4))) :
    ∫⁻ x in S, ENNReal.ofReal (u (x, t) ^ 2) ≤
      ENNReal.ofReal ((C * 2) ^ 2 /
        min 1 ((α * ε' ^ 2 / 8) ^ d / d.factorial * 2 ^ (-(d : ℝ) / 2))) := by
  set a : ℝ := α * ε' ^ 2 / 8
  set m : ℝ := min 1 (a ^ d / d.factorial * 2 ^ (-(d : ℝ) / 2))
  have ha : 0 < a := by positivity
  have hm : 0 < m := lt_min one_pos (by positivity)
  set σ : ℝ := t + δ ^ 2
  have hσ : 0 < σ := by positivity
  set c : ℝ := m * σ ^ ((d : ℝ) / 2)
  have hc : 0 < c := mul_pos hm (Real.rpow_pos_of_pos hσ _)
  have hw : ∀ x ∈ S, c ≤ greenWeight d α δ t x ^ 2 := by
    intro x hx
    have hx2 : ε' ^ 2 ≤ euclideanSq x := by
      have h := pow_le_pow_left₀ hε'.le (hS x hx) 2
      rwa [show euclideanNorm x ^ 2 = euclideanSq x from Real.sq_sqrt (euclideanSq_nonneg' x)] at h
    have hm' := rpow_mul_exp_ge' (d := d) ha.le hσ
    have hexp : Real.exp (a / σ) ≤ Real.exp (α * euclideanSq x / (4 * σ)) ^ 2 := by
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 ?_
      push_cast
      rw [div_le_iff₀ hσ, show 2 * (α * euclideanSq x / (4 * σ)) * σ = α * euclideanSq x / 2 by
        field_simp; ring]
      simp only [a]
      nlinarith
    have hσd : (σ ^ ((d : ℝ) / 2)) ^ 2 = σ ^ ((d : ℝ) / 2) * σ ^ ((d : ℝ) / 2) := sq _
    unfold greenWeight
    rw [mul_pow, hσd]
    have h0 : 0 ≤ σ ^ ((d : ℝ) / 2) := by positivity
    calc c = m * σ ^ ((d : ℝ) / 2) := rfl
      _ ≤ σ ^ ((d : ℝ) / 2) * Real.exp (a / σ) * σ ^ ((d : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right hm' h0
      _ ≤ σ ^ ((d : ℝ) / 2) * Real.exp (α * euclideanSq x / (4 * σ)) ^ 2 *
            σ ^ ((d : ℝ) / 2) := by gcongr
      _ = σ ^ ((d : ℝ) / 2) * σ ^ ((d : ℝ) / 2) *
            Real.exp (α * euclideanSq x / (4 * σ)) ^ 2 := by ring
  have hpt : ∀ x ∈ S, ENNReal.ofReal (u (x, t) ^ 2) ≤
      ENNReal.ofReal c⁻¹ * ENNReal.ofReal ((u (x, t) * greenWeight d α δ t x) ^ 2) := by
    intro x hx
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc u (x, t) ^ 2 = c⁻¹ * (u (x, t) ^ 2 * c) := by field_simp
      _ ≤ c⁻¹ * (u (x, t) ^ 2 * greenWeight d α δ t x ^ 2) := by gcongr; exact hw x hx
      _ = c⁻¹ * (u (x, t) * greenWeight d α δ t x) ^ 2 := by ring
  have hgm := aestronglyMeasurable_of_eLpNorm_ne_top (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hE)
  calc ∫⁻ x in S, ENNReal.ofReal (u (x, t) ^ 2)
      ≤ ∫⁻ x in S, ENNReal.ofReal c⁻¹ *
          ENNReal.ofReal ((u (x, t) * greenWeight d α δ t x) ^ 2) := setLIntegral_mono' hSm hpt
    _ = ENNReal.ofReal c⁻¹ *
          eLpNorm (fun x => u (x, t) * greenWeight d α δ t x) 2 (volume.restrict S) ^ 2 := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_ofReal_sq_eq _ hgm]
    _ ≤ ENNReal.ofReal c⁻¹ * ENNReal.ofReal (C * 2 * σ ^ ((d : ℝ) / 4)) ^ 2 := by gcongr
    _ ≤ ENNReal.ofReal ((C * 2) ^ 2 / m) := by
        by_cases hC : 0 ≤ C * 2 * σ ^ ((d : ℝ) / 4)
        · rw [← ENNReal.ofReal_pow hC, ← ENNReal.ofReal_mul (by positivity)]
          apply le_of_eq
          congr 1
          have h1 : (σ ^ ((d : ℝ) / 4)) ^ 2 = σ ^ ((d : ℝ) / 2) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hσ.le]; norm_num; ring_nf
          have hσ0 : 0 < σ ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hσ _
          rw [mul_pow, mul_pow, h1]
          simp only [c]
          field_simp
        · rw [ENNReal.ofReal_of_nonpos (not_le.1 hC).le]
          simp

end E8

end QSH
