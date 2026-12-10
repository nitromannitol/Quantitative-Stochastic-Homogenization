import QuantitativeStochasticHomogenization.Ch05.Sec02.Proposition521Step1Bound

/-!
# Proposition 5.21, Step 3: (5.56) and (5.51) as random bounds

Armstrong–Kuusi–Mourrat, Section 5.2, proof of Proposition 5.21, Step 3 (AKM 13456-13497): "it
suffices to show
`∫_0^1 t^{α/2-1} sup_x |(G_{2r} − G_r)(Φ(t, · - x))| dt ≤ O₂(C r^{-d/2} log^{1/2} r)`"
(5.56), proved by the maximum over the mesh `t r^{-d/2} ℤ^d` (the first display after the Green
bounds, `exists_abs_annulusGradientField_cutoffHeat_le_mesh`; its `O₂` bound
`exists_osBound_iSup_annulus_mesh`), the majorant `Y` of (5.55) and Lemma A.4
(`exists_osBound_timeIntegral_of_majorant`). With the endpoint duality bound
(`exists_abs_map_cutoffTest_le_heatTimeIntegral`) this is (5.51).

Here `α > 0` suffices: the variance of the annulus field carries no negative power of `t`; the
`log^{1/2} r` comes from the number of points of the mesh.
-/

open MeasureTheory Filter Set
open scoped ENNReal NNReal

noncomputable section

namespace QSH.WhiteNoise

variable {d : ℕ}

theorem sqrt_add_le_add_sqrt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy, Real.sqrt_nonneg x, Real.sqrt_nonneg y]

theorem one_le_sqrt_log {r : ℝ} (hr : 4 ≤ r) : 1 ≤ Real.sqrt (Real.log r) := by
  have h : 1 ≤ Real.log r := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
  exact Real.sqrt_le_sqrt h

section Bound

variable {a : Mat d} (hd : 0 < d) (hsym : a.IsSymm)
  (ha : ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (a.mulVec ξ))

theorem annulusGradientFieldCLM_cutoffHeatTest {r : ℝ} (hr : 0 < r) (w : VecNoiseSample d)
    (j : Fin d) (t : ℝ) (x : Vec d) :
    annulusGradientFieldCLM hd hsym ha hr w j (cutoffHeatTest t x) =
      annulusGradientField hd hsym ha hr w (cutoffHeatVecTest t x j) :=
  annulusGradientFieldCLM_apply hd hsym ha hr w j _

/-- **(5.56) as a random bound** (AKM 13456-13497): for a vector white noise `W` of covariance
`Q`, `|Q| ≤ 1`, every `r ≥ 4` with the majorant `Y ≤ O₂(θ_Y)` of (5.55) on `B_{4r}`, and every
direction `j`, the random factor of the endpoint duality bound for `(G_{2r} − G_r)(· e_j)`,
`∫_0^1 t^{α/2-1} sup_x |(G_{2r} − G_r)(χΦ(t, · - x) e_j)| dt`
`+ sup_x |(G_{2r} − G_r)(χΦ(1, · - x) e_j)|`,
is at most `R ≤ O₂(C r^{-d/2}(log^{1/2} r + θ_Y))`, `C = C(d, α, ā)`. -/
theorem exists_osBound_annulusGradientField_heatTimeIntegral (α : ℝ≥0) (hα : 0 < (α : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {Q : Mat d}, Q.PosSemidef → matrixSize Q ≤ 1 → ∀ W : Ω → VecNoiseSample d, Measurable W →
      IsVectorWhiteNoiseLaw Q (P.map W) → ∀ (r : ℝ) (hr : 4 ≤ r) (Y : Ω → ℝ) (θY : ℝ),
      OsBound P Y 2 θY →
      (∀ᵐ ω ∂P, ∀ f : Fin d → NoiseTest d,
        (∀ i, tsupport (f i : Vec d → ℝ) ⊆ Metric.closedBall 0 (4 * r)) →
          |vecPairing (W ω) f| ≤ Y ω * (vecSmoothSobolevOneNorm (d : ℝ≥0) f).toReal) →
      ∀ j : Fin d, ∃ R : Ω → ℝ,
        OsBound P R 2 (C * r ^ (-(d : ℝ) / 2) * (Real.sqrt (Real.log r) + θY)) ∧
        ∀ᵐ ω ∂P, (∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ ((α : ℝ) / 2 - 1)) *
              ⨆ x, ENNReal.ofReal |annulusGradientFieldCLM hd hsym ha (by linarith : (0 : ℝ) < r)
                (W ω) j (cutoffHeatTest t x)|) +
            ⨆ x, ENNReal.ofReal |annulusGradientFieldCLM hd hsym ha (by linarith : (0 : ℝ) < r)
                (W ω) j (cutoffHeatTest 1 x)| ≤ ENNReal.ofReal (R ω) := by
  obtain ⟨Cm, hCm0, hmesh⟩ := exists_abs_annulusGradientField_cutoffHeat_le_mesh hd hsym ha (d := d)
  obtain ⟨K, hK, hK'⟩ := exists_osBound_iSup_annulus_mesh hd hsym ha (d := d)
  have hβ : 0 < (α : ℝ) / 2 := by linarith
  have hA₀i := integrableOn_rpow_mul_sqrt_log (γ := (α : ℝ) / 2 - 1) (by linarith)
  set A₀ : ℝ := ∫ t in Ioc (0 : ℝ) 1, t ^ ((α : ℝ) / 2 - 1) * Real.sqrt (Real.log (1 + t⁻¹))
  have hA₀ : 0 ≤ A₀ := setIntegral_nonneg measurableSet_Ioc fun t ht =>
    mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.sqrt_nonneg _)
  set c₈ : ℝ := (8 : ℝ) ^ (2 : ℝ)⁻¹
  have hc₈ : 0 < c₈ := by positivity
  refine ⟨c₈ * K * (A₀ + ((α : ℝ) / 2)⁻¹ + 2) + (((α : ℝ) / 2)⁻¹ + 1) * (Cm + 1),
    by positivity, ?_⟩
  intro Ω _ P _ Q hQ hQ1 W hW hlaw r hr Y θY hY hYae j
  have hr0 : (0 : ℝ) < r := by linarith
  have hθY : 0 < θY := hY.2.2.1
  have hlr : 0 ≤ Real.log r := Real.log_nonneg (by linarith)
  have hsl := one_le_sqrt_log hr
  set ρ : ℝ := r ^ (-(d : ℝ) / 2)
  have hρ : 0 < ρ := Real.rpow_pos_of_pos hr0 _
  set θ : ℝ → ℝ := fun t =>
    c₈ * (K * (ρ * Real.sqrt (Real.log (1 + t⁻¹) + Real.log r))) with hθ
  have hθm : Measurable θ := by fun_prop
  -- the majorant of the integrand of the scale
  set g : ℝ → ℝ := fun t => c₈ * K * ρ * (t ^ ((α : ℝ) / 2 - 1) * Real.sqrt (Real.log (1 + t⁻¹)) +
    t ^ ((α : ℝ) / 2 - 1) * Real.sqrt (Real.log r))
  have hgi : IntegrableOn g (Ioc 0 1) :=
    (hA₀i.add ((integrableOn_Ioc_rpow_sub_one hβ).mul_const _)).const_mul _
  have hθg : ∀ t ∈ Ioc (0 : ℝ) 1, 0 ≤ t ^ ((α : ℝ) / 2 - 1) * θ t ∧
      t ^ ((α : ℝ) / 2 - 1) * θ t ≤ g t := by
    intro t ht
    have ht0 := ht.1
    have hl1 : 0 ≤ Real.log (1 + t⁻¹) := Real.log_nonneg (by
      have : 0 < t⁻¹ := inv_pos.2 ht0
      linarith)
    have hp := Real.rpow_nonneg ht0.le ((α : ℝ) / 2 - 1)
    refine ⟨mul_nonneg hp (by positivity), ?_⟩
    have := sqrt_add_le_add_sqrt hl1 hlr
    simp only [θ, g]
    have hK0 : 0 ≤ c₈ * K * ρ := by positivity
    calc t ^ ((α : ℝ) / 2 - 1) * (c₈ * (K * (ρ * Real.sqrt (Real.log (1 + t⁻¹) + Real.log r))))
        = c₈ * K * ρ * (t ^ ((α : ℝ) / 2 - 1) * Real.sqrt (Real.log (1 + t⁻¹) + Real.log r)) := by
          ring
      _ ≤ c₈ * K * ρ * (t ^ ((α : ℝ) / 2 - 1) *
            (Real.sqrt (Real.log (1 + t⁻¹)) + Real.sqrt (Real.log r))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this hp) hK0
      _ = _ := by ring
  have hθi : IntegrableOn (fun t => t ^ ((α : ℝ) / 2 - 1) * θ t) (Ioc 0 1) := by
    refine hgi.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hθg t ht).1]
    exact (hθg t ht).2
  have hint_g : ∫ t in Ioc (0 : ℝ) 1, g t =
      c₈ * K * ρ * (A₀ + ((α : ℝ) / 2)⁻¹ * Real.sqrt (Real.log r)) := by
    simp only [g]
    rw [integral_const_mul, integral_add hA₀i ((integrableOn_Ioc_rpow_sub_one hβ).mul_const _),
      integral_mul_const, integral_Ioc_rpow_sub_one hβ]
  have hA : (∫ t in Ioc (0 : ℝ) 1, t ^ ((α : ℝ) / 2 - 1) * θ t) ≤
      c₈ * K * ρ * ((A₀ + ((α : ℝ) / 2)⁻¹) * Real.sqrt (Real.log r)) := by
    refine (setIntegral_mono_on hθi hgi measurableSet_Ioc fun t ht => (hθg t ht).2).trans ?_
    rw [hint_g]
    have : A₀ ≤ A₀ * Real.sqrt (Real.log r) := le_mul_of_one_le_right hA₀ hsl
    have hK0 : 0 ≤ c₈ * K * ρ := by positivity
    nlinarith
  have h4r : (0 : ℝ) < r := hr0
  set L : Ω → NoiseTest d →L[ℝ] ℝ := fun ω => annulusGradientFieldCLM hd hsym ha h4r (W ω) j
  have hLm : ∀ φ, Measurable fun ω => L ω φ := fun φ =>
    (measurable_annulusGradientFieldCLM hd hsym ha h4r j φ).comp hW
  set F : LatticeIndex d → ℝ → Ω → ℝ := fun k t ω =>
    |L ω (cutoffHeatTest (Real.exp (Real.log t)) ((Real.exp (Real.log t) * ρ) • latticeShift k))|
  have hFm : ∀ k, Measurable (Function.uncurry (F k)) := fun k =>
    continuous_abs.measurable.comp ((measurable_map_cutoffHeatTest_exp L hLm
      (c := fun s => (Real.exp s * ρ) • latticeShift k) (by fun_prop)).comp
        ((Real.measurable_log.comp measurable_fst).prodMk measurable_snd))
  have hF : ∀ k, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ ω, F k t ω =
      |annulusGradientField hd hsym ha h4r (W ω)
        (cutoffHeatVecTest t ((t * ρ) • latticeShift k) j)| :=
    fun k t ht ω => by
      simp only [F, L, Real.exp_log ht.1, annulusGradientFieldCLM_cutoffHeatTest]
  set S : ℝ → Ω → ℝ := fun t ω => ⨆ k, F k t ω
  have hSm : Measurable (Function.uncurry S) := Measurable.iSup fun k => hFm k
  have hS0 : ∀ t ω, 0 ≤ S t ω := fun t ω => Real.iSup_nonneg fun k => abs_nonneg _
  set B : Set (ℝ × Ω) := {p | BddAbove (range fun k => F k p.1 p.2)}
  have hB : MeasurableSet B := measurableSet_bddAbove_range hFm
  have hSt : ∀ t ∈ Ioc (0 : ℝ) 1, S t = fun ω => ⨆ k : LatticeIndex d,
      |annulusGradientField hd hsym ha h4r (W ω)
        (cutoffHeatVecTest t ((t * ρ) • latticeShift k) j)| :=
    fun t ht => funext fun ω => iSup_congr fun k => hF k t ht ω
  have hBt : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ ω, (t, ω) ∈ B ↔ BddAbove (range fun k : LatticeIndex d =>
      |annulusGradientField hd hsym ha h4r (W ω)
        (cutoffHeatVecTest t ((t * ρ) • latticeShift k) j)|) :=
    fun t ht ω => by
      change BddAbove (range fun k => F k t ω) ↔ _
      simp only [hF _ t ht ω]
  have hBae : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ᵐ ω ∂P, (t, ω) ∈ B := fun t ht => by
    filter_upwards [(hK' P hQ hQ1 W hW hlaw r hr t ht.1 ht.2 j).2] with ω hω
    exact (hBt t ht ω).2 hω
  have hS : ∀ t ∈ Ioc (0 : ℝ) 1, OsBound P (S t) 2 (θ t) := fun t ht => by
    rw [hSt t ht]
    exact (hK' P hQ hQ1 W hW hlaw r hr t ht.1 ht.2 j).1
  set Z : Ω → ℝ := fun ω => (Cm + 1) * ρ * max (Y ω) 0
  have hZ0 : ∀ ω, 0 ≤ Z ω := fun ω => mul_nonneg (by positivity) (le_max_right _ _)
  have hZ : OsBound P Z 2 ((Cm + 1) * ρ * θY) :=
    (osBound_max_zero hY).const_mul (by positivity)
  have hI : ∀ᵐ ω ∂P, ∀ t ∈ Ioc (0 : ℝ) 1, (t, ω) ∈ B →
      (⨆ x, ENNReal.ofReal |L ω (cutoffHeatTest t x)|) ≤ ENNReal.ofReal (S t ω + Z ω) := by
    filter_upwards [hYae] with ω hω t ht htB
    refine iSup_le fun x => ENNReal.ofReal_le_ofReal ?_
    have h := hmesh (W ω) (Y ω) r hr hω t ht.1 ht.2 j ((hBt t ht ω).1 htB) x
    rw [← annulusGradientFieldCLM_cutoffHeatTest hd hsym ha h4r] at h
    have hS' : S t ω = ⨆ k : LatticeIndex d, |annulusGradientField hd hsym ha h4r (W ω)
        (cutoffHeatVecTest t ((t * ρ) • latticeShift k) j)| := congrFun (hSt t ht) ω
    have : Cm * max (Y ω) 0 * ρ ≤ Z ω := by
      have h0 : 0 ≤ max (Y ω) 0 * ρ := mul_nonneg (le_max_right _ _) hρ.le
      simp only [Z]
      nlinarith
    rw [hS']
    exact h.trans (by linarith)
  obtain ⟨R₁, hR₁, hR₁ae⟩ := exists_osBound_timeIntegral_of_majorant P hβ
    (fun t ω => ⨆ x, ENNReal.ofReal |L ω (cutoffHeatTest t x)|) S Z θ ((Cm + 1) * ρ * θY) hSm
    hS0 hZ0 B hB hBae hI hθm hθi hS hZ
  have h1 : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨one_pos, le_rfl⟩
  have hR₂ : OsBound P (fun ω => S 1 ω + Z ω) 2 (θ 1 + (Cm + 1) * ρ * θY) :=
    osBound_add (hS 1 h1) hZ (by norm_num)
  refine ⟨fun ω => max (R₁ ω) 0 + (S 1 ω + Z ω), ?_, ?_⟩
  · refine (osBound_add (osBound_max_zero hR₁) hR₂ (by norm_num)).mono_scale ?_
    have hθ1 : θ 1 ≤ c₈ * K * ρ * (2 * Real.sqrt (Real.log r)) := by
      have hl2 : Real.sqrt (Real.log (1 + 1)) ≤ Real.sqrt (Real.log r) :=
        Real.sqrt_le_sqrt (Real.log_le_log (by norm_num) (by linarith))
      have := sqrt_add_le_add_sqrt (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 1 + 1)) hlr
      simp only [θ, inv_one]
      have hK0 : 0 ≤ c₈ * K * ρ := by positivity
      nlinarith
    have hiβ : 0 ≤ ((α : ℝ) / 2)⁻¹ := by positivity
    have hCm : 0 ≤ (Cm + 1) * ρ * θY := by positivity
    have hsr : 0 ≤ Real.sqrt (Real.log r) := Real.sqrt_nonneg _
    have hK0 : 0 ≤ c₈ * K * ρ := by positivity
    have e : (c₈ * K * (A₀ + ((α : ℝ) / 2)⁻¹ + 2) + (((α : ℝ) / 2)⁻¹ + 1) * (Cm + 1)) * ρ *
        (Real.sqrt (Real.log r) + θY) =
        c₈ * K * ρ * ((A₀ + ((α : ℝ) / 2)⁻¹) * Real.sqrt (Real.log r)) +
          c₈ * K * ρ * (2 * Real.sqrt (Real.log r)) +
          ((α : ℝ) / 2)⁻¹ * ((Cm + 1) * ρ * θY) + (Cm + 1) * ρ * θY +
          (c₈ * K * (A₀ + ((α : ℝ) / 2)⁻¹ + 2) * ρ * θY +
            (((α : ℝ) / 2)⁻¹ + 1) * (Cm + 1) * ρ * Real.sqrt (Real.log r)) := by ring
    have hextra : 0 ≤ c₈ * K * (A₀ + ((α : ℝ) / 2)⁻¹ + 2) * ρ * θY +
        (((α : ℝ) / 2)⁻¹ + 1) * (Cm + 1) * ρ * Real.sqrt (Real.log r) := by positivity
    rw [e]
    linarith
  · filter_upwards [hR₁ae, hI, hBae 1 h1] with ω h₁ hIω hB1
    rw [ENNReal.ofReal_add (le_max_right _ _) (add_nonneg (hS0 1 ω) (hZ0 ω))]
    refine add_le_add (h₁.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))) ?_
    exact hIω 1 h1 hB1

/-- **(5.51)** (AKM 13366-13371, 13456-13460): for a vector white noise `W` of covariance `Q`,
`|Q| ≤ 1`, every `r ≥ 4` with the majorant `Y ≤ O₂(θ_Y)` of (5.55) on `B_{4r}`, and every
direction `j`, there is `R ≤ O₂(C r^{-d/2}(log^{1/2} r + θ_Y))`, `C = C(d, α, ā)`, such that almost
surely `|(G_{2r} − G_r)(f e_j)| ≤ R ‖f‖_{W^{α,1}}` for every test `f` with bounded support. -/
theorem exists_osBound_annulusGradientField_dual (α : ℝ≥0) (hα : 0 < (α : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {Q : Mat d}, Q.PosSemidef → matrixSize Q ≤ 1 → ∀ W : Ω → VecNoiseSample d, Measurable W →
      IsVectorWhiteNoiseLaw Q (P.map W) → ∀ (r : ℝ) (hr : 4 ≤ r) (Y : Ω → ℝ) (θY : ℝ),
      OsBound P Y 2 θY →
      (∀ᵐ ω ∂P, ∀ f : Fin d → NoiseTest d,
        (∀ i, tsupport (f i : Vec d → ℝ) ⊆ Metric.closedBall 0 (4 * r)) →
          |vecPairing (W ω) f| ≤ Y ω * (vecSmoothSobolevOneNorm (d : ℝ≥0) f).toReal) →
      ∀ j : Fin d, ∃ R : Ω → ℝ,
        OsBound P R 2 (C * r ^ (-(d : ℝ) / 2) * (Real.sqrt (Real.log r) + θY)) ∧
        ∀ᵐ ω ∂P, ∀ {ρ : ℝ}, 0 ≤ ρ → ∀ f : NoiseTest d,
          (∀ z ∈ tsupport (f : Vec d → ℝ), ‖z‖ ≤ ρ) →
          ENNReal.ofReal |annulusGradientField hd hsym ha (by linarith : (0 : ℝ) < r) (W ω)
            (Pi.single j (cutoffTest f))| ≤ ENNReal.ofReal (R ω) * smoothSobolevOneNorm α f := by
  obtain ⟨CH, hCH0, hHD⟩ := exists_abs_map_cutoffTest_le_heatTimeIntegral (d := d) α
  obtain ⟨C, hC, hmain⟩ := exists_osBound_annulusGradientField_heatTimeIntegral hd hsym ha α hα
  refine ⟨(CH + 1) * C, by positivity, ?_⟩
  intro Ω _ P _ Q hQ hQ1 W hW hlaw r hr Y θY hY hYae j
  obtain ⟨R, hR, hRae⟩ := hmain P hQ hQ1 W hW hlaw r hr Y θY hY hYae j
  refine ⟨fun ω => (CH + 1) * max (R ω) 0, ?_, ?_⟩
  · have e : (CH + 1) * C * r ^ (-(d : ℝ) / 2) * (Real.sqrt (Real.log r) + θY) =
        (CH + 1) * (C * r ^ (-(d : ℝ) / 2) * (Real.sqrt (Real.log r) + θY)) := by ring
    rw [e]
    exact (osBound_max_zero hR).const_mul (by linarith)
  · filter_upwards [hRae] with ω hω ρ hρ f hf
    rw [← annulusGradientFieldCLM_apply hd hsym ha]
    refine (hHD hρ _ f hf).trans (mul_le_mul' ?_ le_rfl)
    rw [ENNReal.ofReal_mul (by linarith : (0 : ℝ) ≤ CH + 1)]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith))
      (hω.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))

end Bound

end QSH.WhiteNoise
