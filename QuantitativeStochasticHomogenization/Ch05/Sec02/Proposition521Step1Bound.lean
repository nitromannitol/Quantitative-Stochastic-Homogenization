import QuantitativeStochasticHomogenization.Ch05.Sec02.Proposition521RandomFactor
import QuantitativeStochasticHomogenization.Ch05.Sec02.Proposition521HeatMeasurability

/-!
# Proposition 5.21, Step 1: (5.52) and (5.50) as random bounds

Armstrong–Kuusi–Mourrat, Section 5.2, proof of Proposition 5.21, Step 1 (AKM 13373-13410):
"it suffices to show `∫_0^1 t^{α/2-1} sup_x |G₄(Φ(t, · - x))| dt ≤ O₂(C)`" (5.52), proved by the
maximum over the mesh (the first display after (5.54),
`exists_abs_cutoffGradientField_cutoffHeat_le_mesh`;
its `O₂` bound `exists_osBound_iSup_mesh`), the majorant `X` of (5.54) and Lemma A.4
(`exists_osBound_timeIntegral_of_majorant`). With the endpoint duality bound
(`exists_abs_map_cutoffTest_le_heatTimeIntegral`) this is (5.50): for every direction `j`,
`|G₄(f e_j)| ≤ R ‖f‖_{W^{α,1}}` for all tests `f` at once, with `R ≤ O₂(C(1 + θ_X))`.

The integrability in `t` of `t^{α/2-1} · t^{-d/4} log^{1/2}(1 + t^{-1})` is where `α > d/2` is used
(`integrableOn_rpow_mul_sqrt_log`).
-/

open MeasureTheory Filter Set
open scoped ENNReal NNReal

noncomputable section

namespace QSH.WhiteNoise

variable {d : ℕ}

/-- `max X 0 ≤ O_s(θ)` when `X ≤ O_s(θ)` (the definition of `O_s` sees only `X₊`). -/
theorem osBound_max_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    {s θ : ℝ} (h : OsBound P X s θ) : OsBound P (fun ω => max (X ω) 0) s θ := by
  obtain ⟨hX, hs, hθ, hint⟩ := h
  exact ⟨hX.max measurable_const, hs, hθ, by simpa only [max_assoc, max_self] using hint⟩

/-- `t^γ log^{1/2}(1 + t⁻¹)` is integrable on `(0, 1]` for `γ > -1`: `log(1 + t⁻¹) ≤ (2/t)^ε/ε`. -/
theorem integrableOn_rpow_mul_sqrt_log {γ : ℝ} (hγ : -1 < γ) :
    IntegrableOn (fun t : ℝ => t ^ γ * Real.sqrt (Real.log (1 + t⁻¹))) (Ioc 0 1) := by
  set ε : ℝ := (γ + 1) / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  set c : ℝ := Real.sqrt (2 ^ ε / ε)
  have hg : IntegrableOn (fun t : ℝ => c * t ^ (γ - ε / 2)) (Ioc 0 1) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      (intervalIntegral.intervalIntegrable_rpow' (by rw [hε]; linarith))).const_mul c
  refine hg.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht => ?_)
  have ht0 := ht.1
  have hlog : Real.log (1 + t⁻¹) ≤ 2 ^ ε / ε * t ^ (-ε) := by
    have h1 := Real.log_le_rpow_div (by positivity : (0 : ℝ) ≤ 1 + t⁻¹) hε0
    have h2 : 1 + t⁻¹ ≤ 2 * t⁻¹ := by
      have : 1 ≤ t⁻¹ := (one_le_inv₀ ht0).2 ht.2
      linarith
    calc Real.log (1 + t⁻¹) ≤ (1 + t⁻¹) ^ ε / ε := h1
      _ ≤ (2 * t⁻¹) ^ ε / ε := by gcongr
      _ = 2 ^ ε / ε * t ^ (-ε) := by
        rw [Real.mul_rpow (by norm_num) (by positivity), Real.inv_rpow ht0.le,
          Real.rpow_neg ht0.le]
        ring
  have hsq : Real.sqrt (Real.log (1 + t⁻¹)) ≤ c * t ^ (-ε / 2) := by
    have e : c * t ^ (-ε / 2) = Real.sqrt (2 ^ ε / ε * t ^ (-ε)) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (t ^ (-ε)), ← Real.rpow_mul ht0.le,
        show -ε * (1 / 2) = -ε / 2 by ring]
    rw [e]
    exact Real.sqrt_le_sqrt hlog
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg ht0.le _)
    (Real.sqrt_nonneg _))]
  calc t ^ γ * Real.sqrt (Real.log (1 + t⁻¹)) ≤ t ^ γ * (c * t ^ (-ε / 2)) :=
        mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg ht0.le _)
    _ = c * t ^ (γ - ε / 2) := by
        rw [sub_eq_add_neg, Real.rpow_add ht0, neg_div]
        ring

section Bound

variable {a : Mat d} (hd : 0 < d) (hsym : a.IsSymm)
  (ha : ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (a.mulVec ξ))

/-- `∇₄(χ Φ(t, · - x) e_j)` through the functional `cutoffGradientFieldCLM`. -/
theorem cutoffGradientFieldCLM_cutoffHeatTest {r : ℝ} (hr : 0 < r) (w : VecNoiseSample d)
    (j : Fin d) (t : ℝ) (x : Vec d) :
    cutoffGradientFieldCLM hd hsym ha hr w j (cutoffHeatTest t x) =
      cutoffGradientField hd hsym ha hr w (cutoffHeatVecTest t x j) :=
  cutoffGradientFieldCLM_apply hd hsym ha hr w j _

/-- **(5.52) as a random bound** (AKM 13375-13410): for a vector white noise `W` of covariance
`Q`, `|Q| ≤ 1`, with the majorant `X ≤ O₂(θ_X)` of (5.54) on `B̄₈`, and every direction `j`, the
random factor of the endpoint duality bound for `G₄(· e_j)`,
`∫_0^1 t^{α/2-1} sup_x |G₄(χΦ(t, · - x) e_j)| dt + sup_x |G₄(χΦ(1, · - x) e_j)|`, is at most
`R ≤ O₂(C(1 + θ_X))`, `C = C(d, α, ā)`. -/
theorem exists_osBound_cutoffGradientField_heatTimeIntegral (α : ℝ≥0) (hα : (d : ℝ) / 2 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {Q : Mat d}, Q.PosSemidef → matrixSize Q ≤ 1 → ∀ W : Ω → VecNoiseSample d, Measurable W →
      IsVectorWhiteNoiseLaw Q (P.map W) → ∀ (X : Ω → ℝ) (θX : ℝ), OsBound P X 2 θX →
      (∀ᵐ ω ∂P, ∀ f : Fin d → NoiseTest d,
        (∀ i, tsupport (f i : Vec d → ℝ) ⊆ {z | euclideanNorm z ≤ 8}) →
          |vecPairing (W ω) f| ≤ X ω * (vecSmoothSobolevOneNorm α f).toReal) →
      ∀ j : Fin d, ∃ R : Ω → ℝ, OsBound P R 2 (C * (1 + θX)) ∧
        ∀ᵐ ω ∂P, (∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ ((α : ℝ) / 2 - 1)) *
              ⨆ x, ENNReal.ofReal |cutoffGradientFieldCLM hd hsym ha (by norm_num : (0 : ℝ) < 4)
                (W ω) j (cutoffHeatTest t x)|) +
            ⨆ x, ENNReal.ofReal |cutoffGradientFieldCLM hd hsym ha (by norm_num : (0 : ℝ) < 4)
                (W ω) j (cutoffHeatTest 1 x)| ≤ ENNReal.ofReal (R ω) := by
  have h4 : (0 : ℝ) < 4 := by norm_num
  obtain ⟨Cm, hCm0, hmesh⟩ := exists_abs_cutoffGradientField_cutoffHeat_le_mesh hd hsym ha α
  set M : ℕ := ⌈((d : ℝ) + (⌊(α : ℝ)⌋₊ + 2 : ℕ) + 1) / 2⌉₊ with hM
  obtain ⟨K, hK, hK'⟩ := exists_osBound_iSup_mesh hd hsym ha M
  set θ : ℝ → ℝ := fun t =>
    (8 : ℝ) ^ (2 : ℝ)⁻¹ * (K * (t ^ (-(d : ℝ) / 4) * Real.sqrt (Real.log (1 + t⁻¹)))) with hθ
  have hβ : 0 < (α : ℝ) / 2 := by
    have : (0 : ℝ) ≤ d / 2 := by positivity
    linarith
  have hθm : Measurable θ := by fun_prop
  have hθi : IntegrableOn (fun t => t ^ ((α : ℝ) / 2 - 1) * θ t) (Ioc 0 1) := by
    have h : IntegrableOn (fun t : ℝ => (8 : ℝ) ^ (2 : ℝ)⁻¹ * K *
        (t ^ ((α : ℝ) / 2 - 1 + -(d : ℝ) / 4) * Real.sqrt (Real.log (1 + t⁻¹)))) (Ioc 0 1) :=
      (integrableOn_rpow_mul_sqrt_log (γ := (α : ℝ) / 2 - 1 + -(d : ℝ) / 4)
        (by linarith)).const_mul ((8 : ℝ) ^ (2 : ℝ)⁻¹ * K)
    refine IntegrableOn.congr_fun h (fun t ht => ?_) measurableSet_Ioc
    simp only [θ]
    rw [Real.rpow_add ht.1]
    ring
  set A : ℝ := ∫ t in Ioc (0 : ℝ) 1, t ^ ((α : ℝ) / 2 - 1) * θ t
  have hA : 0 ≤ A := setIntegral_nonneg measurableSet_Ioc fun t ht =>
    mul_nonneg (Real.rpow_nonneg ht.1.le _) (mul_nonneg (by positivity) (mul_nonneg hK.le
      (mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.sqrt_nonneg _))))
  have hθ1 : 0 < θ 1 := by
    simp only [θ, Real.one_rpow, inv_one]
    have : 0 < Real.log (1 + 1) := Real.log_pos (by norm_num)
    positivity
  refine ⟨A + θ 1 + (((α : ℝ) / 2)⁻¹ + 1) * (Cm + 1), by positivity, ?_⟩
  intro Ω _ P _ Q hQ hQ1 W hW hlaw X θX hX hXae j
  have hθX : 0 < θX := hX.2.2.1
  set L : Ω → NoiseTest d →L[ℝ] ℝ := fun ω => cutoffGradientFieldCLM hd hsym ha h4 (W ω) j
  have hLm : ∀ φ, Measurable fun ω => L ω φ := fun φ =>
    (measurable_cutoffGradientFieldCLM hd hsym ha h4 j φ).comp hW
  -- the mesh terms, written with `exp (log t)` to be measurable in `(t, ω)` on all of `ℝ × Ω`
  set F : LatticeIndex d → ℝ → Ω → ℝ := fun k t ω =>
    |L ω (cutoffHeatTest (Real.exp (Real.log t)) (Real.exp (Real.log t) ^ M • latticeShift k))|
  have hFm : ∀ k, Measurable (Function.uncurry (F k)) := fun k =>
    continuous_abs.measurable.comp ((measurable_map_cutoffHeatTest_exp L hLm
      (c := fun s => Real.exp s ^ M • latticeShift k) (by fun_prop)).comp
        ((Real.measurable_log.comp measurable_fst).prodMk measurable_snd))
  have hF : ∀ k, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ ω, F k t ω =
      |cutoffGradientField hd hsym ha h4 (W ω) (cutoffHeatVecTest t (t ^ M • latticeShift k) j)| :=
    fun k t ht ω => by
      simp only [F, L, Real.exp_log ht.1, cutoffGradientFieldCLM_cutoffHeatTest]
  set S : ℝ → Ω → ℝ := fun t ω => ⨆ k, F k t ω
  have hSm : Measurable (Function.uncurry S) := Measurable.iSup fun k => hFm k
  have hS0 : ∀ t ω, 0 ≤ S t ω := fun t ω => Real.iSup_nonneg fun k => abs_nonneg _
  set B : Set (ℝ × Ω) := {p | BddAbove (range fun k => F k p.1 p.2)}
  have hB : MeasurableSet B := measurableSet_bddAbove_range hFm
  have hSt : ∀ t ∈ Ioc (0 : ℝ) 1, S t = fun ω => ⨆ k : LatticeIndex d,
      |cutoffGradientField hd hsym ha h4 (W ω) (cutoffHeatVecTest t (t ^ M • latticeShift k) j)| :=
    fun t ht => funext fun ω => iSup_congr fun k => hF k t ht ω
  have hBt : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ ω, (t, ω) ∈ B ↔ BddAbove (range fun k : LatticeIndex d =>
      |cutoffGradientField hd hsym ha h4 (W ω) (cutoffHeatVecTest t (t ^ M • latticeShift k) j)|) :=
    fun t ht ω => by
      change BddAbove (range fun k => F k t ω) ↔ _
      simp only [hF _ t ht ω]
  have hBae : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ᵐ ω ∂P, (t, ω) ∈ B := fun t ht => by
    filter_upwards [(hK' P hQ hQ1 W hW hlaw t ht.1 ht.2 j).2] with ω hω
    exact (hBt t ht ω).2 hω
  have hS : ∀ t ∈ Ioc (0 : ℝ) 1, OsBound P (S t) 2 (θ t) := fun t ht => by
    rw [hSt t ht]
    exact (hK' P hQ hQ1 W hW hlaw t ht.1 ht.2 j).1
  set Z : Ω → ℝ := fun ω => (Cm + 1) * max (X ω) 0
  have hZ0 : ∀ ω, 0 ≤ Z ω := fun ω => mul_nonneg (by linarith) (le_max_right _ _)
  have hZ : OsBound P Z 2 ((Cm + 1) * θX) := (osBound_max_zero hX).const_mul (by linarith)
  -- the pathwise majorant of the integrand
  have hI : ∀ᵐ ω ∂P, ∀ t ∈ Ioc (0 : ℝ) 1, (t, ω) ∈ B →
      (⨆ x, ENNReal.ofReal |L ω (cutoffHeatTest t x)|) ≤ ENNReal.ofReal (S t ω + Z ω) := by
    filter_upwards [hXae] with ω hω t ht htB
    refine iSup_le fun x => ENNReal.ofReal_le_ofReal ?_
    have h := hmesh (W ω) (X ω) hω t ht.1 ht.2 j ((hBt t ht ω).1 htB) x
    rw [← cutoffGradientFieldCLM_cutoffHeatTest hd hsym ha h4] at h
    have hS' : S t ω = ⨆ k : LatticeIndex d, |cutoffGradientField hd hsym ha h4 (W ω)
        (cutoffHeatVecTest t (t ^ M • latticeShift k) j)| := congrFun (hSt t ht) ω
    have : Cm * max (X ω) 0 ≤ Z ω :=
      mul_le_mul_of_nonneg_right (by linarith) (le_max_right _ _)
    rw [hS']
    exact h.trans (by linarith)
  obtain ⟨R₁, hR₁, hR₁ae⟩ := exists_osBound_timeIntegral_of_majorant P hβ
    (fun t ω => ⨆ x, ENNReal.ofReal |L ω (cutoffHeatTest t x)|) S Z θ ((Cm + 1) * θX) hSm hS0
    hZ0 B hB hBae hI hθm hθi hS hZ
  have h1 : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨one_pos, le_rfl⟩
  have hR₂ : OsBound P (fun ω => S 1 ω + Z ω) 2 (θ 1 + (Cm + 1) * θX) :=
    osBound_add (hS 1 h1) hZ (by norm_num)
  refine ⟨fun ω => max (R₁ ω) 0 + (S 1 ω + Z ω), ?_, ?_⟩
  · refine (osBound_add (osBound_max_zero hR₁) hR₂ (by norm_num)).mono_scale ?_
    have e : (A + θ 1 + (((α : ℝ) / 2)⁻¹ + 1) * (Cm + 1)) * (1 + θX) =
        (A + ((α : ℝ) / 2)⁻¹ * ((Cm + 1) * θX)) + (θ 1 + (Cm + 1) * θX) +
          ((((α : ℝ) / 2)⁻¹ + 1) * (Cm + 1) + A * θX + θ 1 * θX) := by ring
    have h0 : 0 ≤ (((α : ℝ) / 2)⁻¹ + 1) * (Cm + 1) + A * θX + θ 1 * θX := by
      have : 0 ≤ (((α : ℝ) / 2)⁻¹ + 1) * (Cm + 1) := by positivity
      have : 0 ≤ A * θX := mul_nonneg hA hθX.le
      have : 0 ≤ θ 1 * θX := mul_nonneg hθ1.le hθX.le
      linarith
    rw [e]
    linarith
  · filter_upwards [hR₁ae, hI, hBae 1 h1] with ω h₁ hIω hB1
    rw [ENNReal.ofReal_add (le_max_right _ _) (add_nonneg (hS0 1 ω) (hZ0 ω))]
    refine add_le_add (h₁.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))) ?_
    exact hIω 1 h1 hB1

/-- **(5.50)** (AKM 13366-13382): for a vector white noise `W` of covariance `Q`, `|Q| ≤ 1`, with
the majorant `X ≤ O₂(θ_X)` of (5.54) on `B̄₈`, and every direction `j`, there is
`R ≤ O₂(C(1 + θ_X))`, `C = C(d, α, ā)`, such that almost surely
`|G₄(f e_j)| = |∇₄(χ f e_j)| ≤ R ‖f‖_{W^{α,1}}` for every test `f` with bounded support: the
`W^{-α,∞}` norm of `G₄(· e_j)` as the dual norm on tests is at most `R`. -/
theorem exists_osBound_cutoffGradientField_dual (α : ℝ≥0) (hα : (d : ℝ) / 2 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {Q : Mat d}, Q.PosSemidef → matrixSize Q ≤ 1 → ∀ W : Ω → VecNoiseSample d, Measurable W →
      IsVectorWhiteNoiseLaw Q (P.map W) → ∀ (X : Ω → ℝ) (θX : ℝ), OsBound P X 2 θX →
      (∀ᵐ ω ∂P, ∀ f : Fin d → NoiseTest d,
        (∀ i, tsupport (f i : Vec d → ℝ) ⊆ {z | euclideanNorm z ≤ 8}) →
          |vecPairing (W ω) f| ≤ X ω * (vecSmoothSobolevOneNorm α f).toReal) →
      ∀ j : Fin d, ∃ R : Ω → ℝ, OsBound P R 2 (C * (1 + θX)) ∧
        ∀ᵐ ω ∂P, ∀ {ρ : ℝ}, 0 ≤ ρ → ∀ f : NoiseTest d,
          (∀ z ∈ tsupport (f : Vec d → ℝ), ‖z‖ ≤ ρ) →
          ENNReal.ofReal |cutoffGradientField hd hsym ha (by norm_num : (0 : ℝ) < 4) (W ω)
            (Pi.single j (cutoffTest f))| ≤ ENNReal.ofReal (R ω) * smoothSobolevOneNorm α f := by
  obtain ⟨CH, hCH0, hHD⟩ := exists_abs_map_cutoffTest_le_heatTimeIntegral (d := d) α
  obtain ⟨C, hC, hmain⟩ := exists_osBound_cutoffGradientField_heatTimeIntegral hd hsym ha α hα
  refine ⟨(CH + 1) * C, by positivity, ?_⟩
  intro Ω _ P _ Q hQ hQ1 W hW hlaw X θX hX hXae j
  obtain ⟨R, hR, hRae⟩ := hmain P hQ hQ1 W hW hlaw X θX hX hXae j
  refine ⟨fun ω => (CH + 1) * max (R ω) 0, ?_, ?_⟩
  · rw [mul_assoc]
    exact (osBound_max_zero hR).const_mul (by linarith)
  · filter_upwards [hRae] with ω hω ρ hρ f hf
    rw [← cutoffGradientFieldCLM_apply hd hsym ha]
    refine (hHD hρ _ f hf).trans (mul_le_mul' ?_ le_rfl)
    rw [ENNReal.ofReal_mul (by linarith : (0 : ℝ) ≤ CH + 1)]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith))
      (hω.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))

end Bound

end QSH.WhiteNoise
