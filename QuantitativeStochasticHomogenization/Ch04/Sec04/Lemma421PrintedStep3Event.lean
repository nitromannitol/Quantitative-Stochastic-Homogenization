import QuantitativeStochasticHomogenization.Ch04.Sec04.Lemma421PrintedStep3Assembly
import QuantitativeStochasticHomogenization.Ch04.Sec04.Lemma420
import QuantitativeStochasticHomogenization.Ch03.Sec03.Theorem38AllK
import QuantitativeStochasticHomogenization.Ch03.Sec03.Theorem38IIIPrimeOne
import QuantitativeStochasticHomogenization.Ch03.Sec04.GaussianCorrectorBounds

/-!
# Lemma 4.21 by the printed route: Step 3 on one event of full measure

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 4.4, proof of Lemma 4.21, Step 3 (AKM.txt 10319-10376).
* `Step3Event`: the realizations on which the printed tools of Step 3 hold above the scale `X`:
  - Theorem 3.8 (i)_m, (3.40);
  - Theorem 3.8 (iii)_m;
  - Lemma 4.20 at `k = m`;
  - `C_I R^{-δ} ≤ ½` for `R ≥ X`.
* `ae_step3Event`: one scale `X ≤ O_s(C)` with `Step3Event` almost surely. `X` is the maximum of
  the scales of the three results and of a deterministic `H`, as in `lemma_4_20` (E-4.20-scale).
* `estimate_4_99_on_event`: (4.99) on the event, for `w = w_j ∈ K` and the normalized maximizer
  `v_j - c` ((4.96)), with `ũ_j ∈ A_m` from (4.100). On the event, `ũ_j - (v_j - c) ∈ A_m`
  (`v_j ∈ A_1 ⊂ A_m`, `m ≥ 1`).
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

theorem neg_mem_solutionGrowthSpace {a : CoefficientField d Λ} {k : ℕ} {ψ : Vec d → ℝ}
    (hψ : ψ ∈ solutionGrowthSpace a k) : (fun x => -ψ x) ∈ solutionGrowthSpace a k := by
  have e : (fun x => -ψ x) = fun x => -1 * ψ x := funext fun x => by ring
  have e2 : ∀ r : ℝ, scalarRms volume (ball 0 r) (fun x => -1 * ψ x) =
      scalarRms volume (ball 0 r) ψ := fun r => by
    rw [scalarRms_const_mul, abs_neg, abs_one, one_mul]
  rw [e]
  exact ⟨fun R hR => (isSolutionBall_of_mem_solutionGrowthSpace hψ hR).const_mul (-1),
    by simpa only [e2] using hψ.2⟩

theorem sub_mem_solutionGrowthSpace {a : CoefficientField d Λ} {k : ℕ} {φ ψ : Vec d → ℝ}
    (hφ : φ ∈ solutionGrowthSpace a k) (hψ : ψ ∈ solutionGrowthSpace a k) :
    (fun x => φ x - ψ x) ∈ solutionGrowthSpace a k := by
  have h := add_mem_solutionGrowthSpace hφ (neg_mem_solutionGrowthSpace hψ)
  simpa only [← sub_eq_add_neg] using h

/-- The event of Step 3 above the scale `X`: Theorem 3.8 (i)_m and (iii)_m, Lemma 4.20 at
`k = m`, and `C_I R^{-δ} ≤ ½` for `R ≥ X`. -/
structure Step3Event (a : CoefficientField d Λ) (m : ℕ) (A : Mat d)
    (CI δ CIII C20 σ₀ θ X : ℝ) : Prop where
  one_le : 1 ≤ X
  small : ∀ R : ℝ, X ≤ R → CI * R ^ (-δ) ≤ 1 / 2
  statementI : ∀ u ∈ solutionGrowthSpace a m, ∃ p ∈ harmonicPolys A m, ∀ R : ℝ, X ≤ R →
    scalarRms volume (ball 0 R) (fun x => u x - p x) ≤
      CI * R ^ (-δ) * scalarRms volume (ball 0 R) p
  statementIII : ∀ R : ℝ, X ≤ R → ∀ u, IsSolutionBall a R u → ∃ φ ∈ solutionGrowthSpace a m,
    ∀ r : ℝ, X ≤ r → r ≤ R → scalarRms volume (ball 0 r) (fun x => u x - φ x) ≤
      CIII * (r / R) ^ (m + 1) * scalarRms volume (ball 0 R) u
  lemma420 : ∀ v ∈ solutionGrowthSpace a m, ∀ r : ℝ, X ≤ r →
    ∫⁻ y, ENNReal.ofReal (expMask d r y * v y ^ 2) < ⊤ ∧
    ∀ σ : ℝ, 0 < σ → σ ≤ σ₀ →
      ∫⁻ y, ENNReal.ofReal (expMask d r y * v y ^ 2) ≤
        ENNReal.ofReal (C20 * r ^ (-(d : ℝ))) *
          ∫⁻ y in ball 0 (r / θ), ENNReal.ofReal (heatSmooth ((σ * r) ^ 2) v y ^ 2)

/-- **The event of Step 3 has full measure above one scale `X ≤ O_s(C)`**. -/
theorem ae_step3Event (hd : 2 ≤ d) (hΛ : 1 < Λ) (m : ℕ) :
    ∃ σ₀ C20 θ : ℝ, 0 < σ₀ ∧ σ₀ ≤ 1 / 2 ∧ 0 < C20 ∧ 0 < θ ∧ θ ≤ 1 / 2 ∧
      ∀ s : ℝ, 0 < s → s < d → ∃ CI δ CIII CX : ℝ, 0 ≤ CI ∧ 0 < δ ∧ 0 ≤ CIII ∧ 0 < CX ∧
        ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
        ∃ X : CoefficientField d Λ → ℝ, OsBound P X s CX ∧ ∀ᵐ a ∂P,
          Step3Event a m (homogenizedMatrix P) CI δ CIII C20 σ₀ θ (X a) := by
  obtain ⟨σ₀, C20, θ, hσ₀, hσ₀2, hC20, hθ, hθ2, h420⟩ := lemma_4_20 hd hΛ m
  refine ⟨σ₀, C20, θ, hσ₀, hσ₀2, hC20, hθ, hθ2, fun s hs hsd => ?_⟩
  obtain ⟨hI, -, hIII⟩ := theorem_3_8 hd hΛ hs hsd m
  obtain ⟨δ, hδ, -, CI, CXI, hCI, hCXI, hIP⟩ := hI
  obtain ⟨CIII, CXIII, hCIII, hCXIII, hIIIP⟩ := hIII
  obtain ⟨CX20, hCX20, h420s⟩ := h420 s hs hsd
  obtain ⟨H, hH1, hHs⟩ := exists_scale_rpow_le CI (by norm_num : (0 : ℝ) < 1 / 2) hδ
  have hCH : 0 < H / Real.log 2 ^ s⁻¹ :=
    div_pos (by linarith) (Real.rpow_pos_of_pos (Real.log_pos one_lt_two) _)
  have hm1 : 0 < max CXI CXIII := lt_max_of_lt_left hCXI
  have hm2 : 0 < max CX20 (H / Real.log 2 ^ s⁻¹) := lt_max_of_lt_left hCX20
  refine ⟨CI, δ, CIII, (2 : ℝ) ^ s⁻¹ * max ((2 : ℝ) ^ s⁻¹ * max CXI CXIII)
    ((2 : ℝ) ^ s⁻¹ * max CX20 (H / Real.log 2 ^ s⁻¹)), hCI, hδ, hCIII, ?_, fun P hP => ?_⟩
  · have h2 : (0 : ℝ) < (2 : ℝ) ^ s⁻¹ := by positivity
    exact mul_pos h2 (lt_max_of_lt_left (mul_pos h2 hm1))
  have : IsProbabilityMeasure P := hP.1
  obtain ⟨XI, hXI, -, hIa⟩ := hIP P hP
  obtain ⟨XIII, hXIII, -, hIIIa⟩ := hIIIP P hP
  obtain ⟨X20, hX20, -, h420a⟩ := h420s P hP
  have hHos : OsBound P (fun _ => H) s (H / Real.log 2 ^ s⁻¹) :=
    osBound_of_le_const measurable_const hs (by linarith) (Eventually.of_forall fun _ => le_rfl)
  refine ⟨fun a => max (max (XI a) (XIII a)) (max (X20 a) H),
    osBound_max (osBound_max hXI hXIII) (osBound_max hX20 hHos), ?_⟩
  filter_upwards [hIa, hIIIa, h420a] with a ha hb hc
  have h1 : XI a ≤ max (max (XI a) (XIII a)) (max (X20 a) H) :=
    (le_max_left _ _).trans (le_max_left _ _)
  have h2 : XIII a ≤ max (max (XI a) (XIII a)) (max (X20 a) H) :=
    (le_max_right _ _).trans (le_max_left _ _)
  have h3 : X20 a ≤ max (max (XI a) (XIII a)) (max (X20 a) H) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have h4 : H ≤ max (max (XI a) (XIII a)) (max (X20 a) H) :=
    (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨hH1.trans h4, fun R hR => hHs R (h4.trans hR), fun u hu => ?_, fun R hR u hu => ?_,
    fun v hv r hr => hc v hv r (h3.trans hr)⟩
  · obtain ⟨p, hp, hpb⟩ := ha u hu
    exact ⟨p, hp, fun R hR => hpb R (h1.trans hR)⟩
  · obtain ⟨φ, hφ, hφb⟩ := hb R (h2.trans hR) u hu
    exact ⟨φ, hφ, fun r hr hrR => hφb r (h2.trans hr) hrR⟩

private theorem lintegral_ball_sq_lt_top_s3e {T : ℝ} {g : Vec d → ℝ}
    (hg : MemLp g 2 (volume.restrict (ball (0 : Vec d) T))) :
    ∫⁻ x in ball 0 T, ENNReal.ofReal (g x ^ 2) < ⊤ := by
  rw [lintegral_ball_sq_eq_scalarRms hg]
  exact ENNReal.ofReal_lt_top

/-- **(4.99) on the event of Step 3** (AKM.txt 10329-10376): on `Step3Event` above `X`, for
`X ≤ S ≤ T`, `w = w_j ∈ K` (`‖∇w‖_{L̲²(B_T)} ≤ C_w`), `v ∈ A_1` normalized by `c` ((4.96)) and
(4.94) in the form `I[w - (v - c)] ≤ B` (`estimate_4_94` with
`localizationObjective_le_sq_of_sqrt_le`), there is `ũ ∈ A_m` ((4.100))
with `∫_{B_S} (w - (v - c))² ≤ C (1 + C₂₀) S^d (B + (K₀ C_III C_w)² (S/T)^{2m} S²
  + K₁ (1 + C_I)² ‖ũ - (v - c)‖²_{L̲²(B_T)} (S/T)^{2m} e^{-(T/S)²/(2c)})`. -/
theorem estimate_4_99_on_event (hd : 2 ≤ d) {σ θ : ℝ} (hσ : 0 < σ) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    {m : ℕ} (hm : 1 ≤ m) :
    ∃ C c K₁ K₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 ≤ K₁ ∧ 0 < K₀ ∧
    ∀ (a : CoefficientField d Λ) (A : Mat d) (CI δ CIII C20 σ₀ X S T Cw B c₀ : ℝ),
      Step3Event a m A CI δ CIII C20 σ₀ θ X → 0 ≤ CI → 0 < δ → 0 ≤ CIII → 0 ≤ C20 →
      σ ≤ σ₀ → 0 < S → X ≤ S → S ≤ T → 0 ≤ B →
      ∀ (w : LocalHarmonic a 0 T) (v : HarmonicA1 a), IsLocalizationAdmissible Cw w →
      (volume (ball (0 : Vec d) (S / θ)))⁻¹ * ∫⁻ y in ball 0 (S / θ),
          ENNReal.ofReal (heatSmooth ((σ * S) ^ 2)
            ((ball 0 T).indicator fun x => w.potential x - (v.potential x - c₀)) y ^ 2) ≤
        ENNReal.ofReal B →
      ∃ u ∈ solutionGrowthSpace a m,
        ∫⁻ x in ball 0 S, ENNReal.ofReal ((w.potential x - (v.potential x - c₀)) ^ 2) ≤
          ENNReal.ofReal (C * (1 + C20) * S ^ d * (B +
            (K₀ * CIII * Cw) ^ 2 * (S / T) ^ (2 * m) * S ^ 2 +
            K₁ * (1 + CI) ^ 2 *
              scalarRms volume (ball 0 T) (fun x => u x - (v.potential x - c₀)) ^ 2 *
              (S / T) ^ (2 * m) * Real.exp (-(T / S) ^ 2 / (2 * c)))) := by
  obtain ⟨K₀, hK₀, h100⟩ := estimate_4_100 (d := d) hd
  obtain ⟨C, c, K₁, hC, hc, hK₁, h99⟩ := estimate_4_99_of_statementI (d := d) hσ hθ hθ1 m
  refine ⟨C, c, K₁, K₀, hC, hc, hK₁, hK₀, fun a A CI δ CIII C20 σ₀ X S T Cw B c₀ hE hCI hδ
    hCIII hC20 hσσ₀ hS hXS hST hB w v hw h94 => ?_⟩
  have hT : 0 < T := lt_of_lt_of_le hS hST
  have hXT : X ≤ T := hXS.trans hST
  obtain ⟨u, hu, hu100⟩ := h100 a m CIII X S T Cw hCIII hS hXS hST hE.statementIII w hw
  set v' : Vec d → ℝ := fun x => v.potential x - c₀ with hv'
  set w' : Vec d → ℝ := (ball 0 T).indicator w.potential with hw'
  have hvA : v' ∈ solutionGrowthSpace a m :=
    sub_mem_solutionGrowthSpace (solutionGrowthSpace_mono hm v.potential_mem_solutionGrowthSpace)
      (solutionGrowthSpace_mono (Nat.zero_le m) (const_mem_solutionGrowthSpace a c₀))
  have hf : (fun x => u x - v' x) ∈ solutionGrowthSpace a m := sub_mem_solutionGrowthSpace hu hvA
  have hball : ∀ {g : Vec d → ℝ}, g ∈ solutionGrowthSpace a m → ∀ R : ℝ, 0 < R →
      MemLp g 2 (volume.restrict (ball 0 R)) :=
    fun hg R _ => memLp_ball_of_mem_solutionGrowthSpace hg 0 R
  have hmeas : ∀ {g : Vec d → ℝ}, g ∈ solutionGrowthSpace a m → AEStronglyMeasurable g volume :=
    fun hg => aestronglyMeasurable_of_forall_ball fun R hR => (hball hg R hR).aestronglyMeasurable
  -- `w'` agrees with `w` on `B_T`
  have hin : ∀ t, t ≤ T → ∀ x ∈ ball (0 : Vec d) t, w' x = w.potential x := fun t ht x hx => by
    have hxT : x ∈ ball (0 : Vec d) T := lt_of_lt_of_le hx ht
    rw [hw', indicator_of_mem hxT]
  have hwm : MemLp w' 2 (volume.restrict (ball (0 : Vec d) T)) :=
    w.square_integrable.ae_eq ((ae_restrict_iff' (measurableSet_ball' 0 T)).2
      (Eventually.of_forall fun x hx => (hin T le_rfl x hx).symm))
  have hwA : AEStronglyMeasurable w' volume :=
    (aestronglyMeasurable_indicator_iff (measurableSet_ball' 0 T)).2
      w.square_integrable.aestronglyMeasurable
  have h100w : ∀ t, S ≤ t → t ≤ T → ∫⁻ x in ball 0 t, ENNReal.ofReal ((w' x - u x) ^ 2) ≤
      ENNReal.ofReal (t ^ d * (K₀ * CIII * Cw * (t / T) ^ (m + 1) * T) ^ 2) := by
    intro t hSt htT
    rw [setLIntegral_congr_fun (measurableSet_ball' 0 t) fun x hx => by rw [hin t htT x hx]]
    exact hu100 t hSt htT
  have hind : (ball 0 T).indicator (fun x => w' x - v' x) =
      (ball 0 T).indicator (fun x => w.potential x - (v.potential x - c₀)) := by
    funext x
    by_cases hx : x ∈ ball (0 : Vec d) T
    · rw [indicator_of_mem hx, indicator_of_mem hx, hin T le_rfl x hx]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]
  have h94' : (volume (ball (0 : Vec d) (S / θ)))⁻¹ * ∫⁻ y in ball 0 (S / θ),
      ENNReal.ofReal (heatSmooth ((σ * S) ^ 2)
        ((ball 0 T).indicator fun x => w' x - v' x) y ^ 2) ≤ ENNReal.ofReal B := by
    rw [hind]
    exact h94
  obtain ⟨hfin, h473⟩ := hE.lemma420 _ hf S hXS
  obtain ⟨p, hp, hpb⟩ := hE.statementI _ hf
  have h := h99 S T (K₀ * CIII * Cw) B C20 hS hST hB hC20 w' u v' hwA (hmeas hu) (hmeas hvA)
    (lintegral_ball_sq_lt_top_s3e hwm) (lintegral_ball_sq_lt_top_s3e (hball hu T hT))
    (lintegral_ball_sq_lt_top_s3e (hball hvA T hT)) h100w h94' hfin (h473 σ hσ hσσ₀)
    A CI δ X p hCI hδ hE.one_le hXT (hE.small T hXT) (hball hf) hp hpb
  refine ⟨u, hu, Eq.trans_le ?_ h⟩
  refine setLIntegral_congr_fun (measurableSet_ball' 0 S) fun x hx => ?_
  rw [hin S hST x hx]

end QSH
