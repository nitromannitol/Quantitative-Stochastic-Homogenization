import QuantitativeStochasticHomogenization.Ch05.Sec02.Proposition514

/-!
# Majorants of scalar white noise on every ball

Proposition 5.14 of Armstrong–Kuusi–Mourrat asserts that white noise is a random element of
`W^{-α,∞}_loc(ℝ^d)` for `α > d/2`. Its proof (Step 2) bounds the noise cell by cell, against tests
supported in one unit cell. Summing the cell majorants over the cells that meet the ball
`B_{R+1}` gives, on one event, a majorant `M_R` for every `R ∈ ℕ`: `|W(f)| ≤ M_R` for every smooth
test `f` supported in `B_{R+1}` with `‖f‖_{W^{α,1}(ℝ^d)} ≤ 1`. Here `M_0` is the majorant of (5.20)
and is `O₂(C(d, α))`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal Distributions

noncomputable section

namespace QSH.WhiteNoise

variable {d : ℕ}

private theorem norm_le_of_mem_ball {R : ℝ} {x : Vec d} (hx : x ∈ ball 0 R) : ‖x‖ ≤ R := by
  have h1 : euclideanNorm (x - 0) < R := hx
  rw [sub_zero] at h1
  exact (norm_le_euclideanNorm x).trans h1.le

/-- **Reduction to single tests, on every ball.** A measurable random distribution `W` with the
white-noise law and majorants `M · R` with `|W(f)| ≤ M R` almost surely for each test `f` of the
ball `B_{R+1}` with `‖f‖_{W^{α,1}} ≤ 1` gives a joint law carrying all the majorants. -/
private theorem ballMajorants_of_sample {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {α : ℝ≥0} {W : Ω → NoiseSample d} {M : Ω → ℕ → ℝ} (hW : Measurable W)
    (hMm : ∀ R, Measurable fun ω => M ω R) {θ : ℝ} (hlaw : IsWhiteNoiseLaw (μ.map W))
    (hM : OsBound μ (fun ω => M ω 0) 2 θ) (hMR : ∀ R, ∃ θ', OsBound μ (fun ω => M ω R) 2 θ')
    (hb : ∀ (R : ℕ) (f : NoiseTest d), tsupport (f : Vec d → ℝ) ⊆ ball 0 (R + 1) →
      smoothSobolevOneNorm α f ≤ 1 → ∀ᵐ ω ∂μ, |W ω f| ≤ M ω R) :
    ∃ P : Measure (NoiseSample d × (ℕ → ℝ)), IsWhiteNoiseLaw (P.map Prod.fst) ∧
      OsBound P (fun w => w.2 0) 2 θ ∧ (∀ R, ∃ θ', OsBound P (fun w => w.2 R) 2 θ') ∧
      ∀ᵐ w ∂P, ∀ (R : ℕ) (f : NoiseTest d),
        tsupport (f : Vec d → ℝ) ⊆ ball 0 (R + 1) → smoothSobolevOneNorm α f ≤ 1 →
          |w.1 f| ≤ w.2 R := by
  classical
  have hMpi : Measurable M := Measurable.of_eval hMm
  have hΦ : Measurable fun ω => (W ω, M ω) := hW.prodMk hMpi
  let K : ℕ → TopologicalSpace.Compacts (Vec d) := fun R =>
    ⟨Metric.closedBall 0 (R + 1), isCompact_closedBall 0 _⟩
  have hKΩ (R : ℕ) : (K R : Set (Vec d)) ⊆ (⊤ : TopologicalSpace.Opens (Vec d)) :=
    fun _ _ => trivial
  let ι (R : ℕ) := TestFunction.ofSupportedInCLM ℝ (n := (⊤ : ℕ∞)) (F := ℝ) (hKΩ R)
  let s (R : ℕ) : Set (ContDiffMapSupportedIn (Vec d) ℝ (⊤ : ℕ∞) (K R)) :=
    {g | tsupport (ι R g : Vec d → ℝ) ⊆ ball 0 (R + 1) ∧ smoothSobolevOneNorm α (ι R g) ≤ 1}
  choose D hDs hDc hD using fun R => exists_countable_seq_dense (K R) (s R)
  let T : Set (NoiseSample d × (ℕ → ℝ)) := ⋂ R, ⋂ g ∈ D R, {w | |w.1 (ι R g)| ≤ w.2 R}
  have hT : MeasurableSet T := MeasurableSet.iInter fun R =>
    MeasurableSet.biInter (hDc R) fun g _ => measurableSet_le
      ((measurable_noiseSample_eval (ι R g)).comp measurable_fst).abs
      ((measurable_pi_apply R).comp measurable_snd)
  refine ⟨μ.map fun ω => (W ω, M ω), ?_, ?_, fun R => ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hΦ]
    exact hlaw
  · exact OsBound.map_of_comp hΦ ((measurable_pi_apply 0).comp measurable_snd) hM
  · obtain ⟨θ', h⟩ := hMR R
    exact ⟨θ', OsBound.map_of_comp hΦ ((measurable_pi_apply R).comp measurable_snd) h⟩
  · have hae : ∀ᵐ ω ∂μ, (W ω, M ω) ∈ T := by
      have h : ∀ R, ∀ᵐ ω ∂μ, ∀ g ∈ D R, |W ω (ι R g)| ≤ M ω R := fun R =>
        (ae_ball_iff (hDc R)).2 fun g hg => hb R (ι R g) (hDs R hg).1 (hDs R hg).2
      filter_upwards [ae_all_iff.2 h] with ω hω
      exact Set.mem_iInter.2 fun R => Set.mem_iInter₂.2 (hω R)
    filter_upwards [(ae_map_iff hΦ.aemeasurable hT).2 hae] with w hw R f hf hfn
    have hsupp : Function.support (f : Vec d → ℝ) ⊆ K R := fun x hx => by
      change x ∈ Metric.closedBall (0 : Vec d) (R + 1)
      rw [Metric.mem_closedBall, dist_zero_right]
      exact norm_le_of_mem_ball (hf (subset_tsupport _ hx))
    let g : ContDiffMapSupportedIn (Vec d) ℝ (⊤ : ℕ∞) (K R) :=
      ContDiffMapSupportedIn.of_support_subset f.contDiff hsupp
    have hg : ι R g = f := TestFunction.ext fun x => rfl
    obtain ⟨u, huD, hu⟩ := hD R g ⟨by rw [hg]; exact hf, by rw [hg]; exact hfn⟩
    have hlim : Tendsto (fun k => |w.1 (ι R (u k))|) atTop (𝓝 |w.1 (ι R g)|) :=
      ((continuous_abs.comp (w.1.continuous.comp (ι R).continuous)).tendsto g).comp hu
    rw [← hg]
    have hwR := Set.mem_iInter.1 hw R
    exact le_of_tendsto' hlim fun k => Set.mem_iInter₂.1 hwR (u k) (huD k)

/-- **White noise on every ball, with the tails of every majorant**: `whiteNoise_ballMajorants`
together with `M_R ≤ O₂(θ_R)` for every `R` (the sum of the cell majorants over `B_{R+1}`). -/
theorem whiteNoise_ballMajorants_osBound (hd : 0 < d) (α : ℝ) (hα : (d : ℝ) / 2 < α) :
    ∃ C : ℝ, 0 < C ∧
      ∃ P : Measure (NoiseSample d × (ℕ → ℝ)), IsWhiteNoiseLaw (P.map Prod.fst) ∧
        OsBound P (fun w => w.2 0) 2 C ∧ (∀ R, ∃ θ, OsBound P (fun w => w.2 R) 2 θ) ∧
        ∀ᵐ w ∂P, ∀ (R : ℕ) (f : NoiseTest d), tsupport (f : Vec d → ℝ) ⊆ ball 0 (R + 1) →
            smoothSobolevOneNorm ⟨α, (by positivity : 0 ≤ (d : ℝ) / 2).trans hα.le⟩ f ≤ 1 →
              |w.1 f| ≤ w.2 R := by
  set α' : ℝ≥0 := ⟨α, (by positivity : 0 ≤ (d : ℝ) / 2).trans hα.le⟩
  have hα0 : 0 < α := lt_of_le_of_lt (by positivity) hα
  obtain ⟨W, hW, hWae⟩ := exists_measurable_noiseSample hd
  obtain ⟨C₁, hC₁, h⟩ := globalWhiteNoise_ae hd (α := α') hα
  set μ := gaussSeq (DyadicHaarGlobalIndex d)
  let S : (DyadicHaarGlobalIndex d → ℝ) → ℕ → ℝ := fun ξ R =>
    ∑ z ∈ cellBox ((R : ℝ) + 1), unitCubeWhiteNoiseMajorant d α (ξ ∘ dyadicHaarShift d z)
  have hS0 : ∀ ξ R, 0 ≤ S ξ R := fun ξ R => Finset.sum_nonneg fun z _ =>
    add_nonneg (abs_nonneg _)
      (tsum_nonneg fun n => unitCubeHeatHaarTimeIntegralMajorant_nonneg d n hα0 _)
  have hSm : ∀ R, Measurable fun ξ => C₁ * S ξ R := fun R => measurable_const.mul
    (Finset.measurable_sum _ fun z _ => (measurable_unitCubeWhiteNoiseMajorant d α).comp
      (by fun_prop))
  choose θ hθ using fun z : Fin d → ℤ => osBound_unitCubeWhiteNoiseMajorant_comp_shift hd hα z
  have h0 : ∀ R : ℕ, (0 : Fin d → ℤ) ∈ cellBox ((R : ℝ) + 1) := fun R => by
    rw [cellBox, Finset.mem_Icc]
    exact ⟨fun _ => by simp, fun _ => Int.ceil_nonneg (by positivity)⟩
  have hSosR : ∀ R : ℕ, OsBound μ (fun ξ => S ξ R) 2 (∑ z ∈ cellBox ((R : ℝ) + 1), θ z) :=
    fun R => osBound_finset_sum _ ⟨0, h0 R⟩ one_le_two fun z _ => hθ z
  have hSos := hSosR 0
  have hlaw : IsWhiteNoiseLaw (μ.map W) := by
    refine ⟨(Measure.isProbabilityMeasure_map_iff hW.aemeasurable).2 inferInstance,
      fun f r => ?_⟩
    rw [integral_map hW.aemeasurable
      ((by fun_prop : Continuous fun t : ℝ => Complex.exp (Complex.I * r * (t : ℂ))
        ).comp_aestronglyMeasurable (measurable_noiseSample_eval f).aestronglyMeasurable),
      ← integral_cexp_globalWhiteNoise hd f r]
    refine integral_congr_ae ?_
    filter_upwards [hWae] with ξ hξ
    rw [hξ f]
  obtain ⟨P, hP1, hP2, hP4, hP3⟩ := ballMajorants_of_sample μ (α := α') (M := fun ξ R => C₁ * S ξ R)
    hW hSm hlaw (hSos.const_mul hC₁) (fun R => ⟨_, (hSosR R).const_mul hC₁⟩) fun R f hf hfn => by
      filter_upwards [hWae, h] with ξ h1 h2
      have hsupp : ∀ y ∈ tsupport (f : Vec d → ℝ), ‖y‖ ≤ (R : ℝ) + 1 :=
        fun y hy => norm_le_of_mem_ball (hf hy)
      have hfin : smoothSobolevOneNorm α' f ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hfn
      have h1' : (smoothSobolevOneNorm α' f).toReal ≤ 1 := by
        simpa using ENNReal.toReal_mono ENNReal.one_ne_top hfn
      rw [h1 f]
      calc |globalWhiteNoise d ξ f| ≤ C₁ * S ξ R * (smoothSobolevOneNorm α' f).toReal :=
            h2.2.2 f hsupp hfin
        _ ≤ C₁ * S ξ R * 1 :=
            mul_le_mul_of_nonneg_left h1' (mul_nonneg hC₁.le (hS0 ξ R))
        _ = C₁ * S ξ R := mul_one _
  exact ⟨_, (hSos.const_mul hC₁).2.2.1, P, hP1, hP2, hP4, hP3⟩

/-- **White noise on every ball** (Proposition 5.14, Step 2 summed over the unit cells). Let
`α > d/2`. There are `C = C(d, α)` and a joint law of scalar white noise `W` and majorants
`(M_R)_{R ∈ ℕ}` such that almost surely, for every `R` and every smooth test `f` supported in
`B_{R+1}` with `‖f‖_{W^{α,1}(ℝ^d)} ≤ 1`, `|W(f)| ≤ M_R`; and `M_0 ≤ O₂(C)` ((5.20)). -/
theorem whiteNoise_ballMajorants (hd : 0 < d) (α : ℝ) (hα : (d : ℝ) / 2 < α) :
    ∃ C : ℝ, 0 < C ∧
      ∃ P : Measure (NoiseSample d × (ℕ → ℝ)), IsWhiteNoiseLaw (P.map Prod.fst) ∧
        OsBound P (fun w => w.2 0) 2 C ∧ ∀ᵐ w ∂P, ∀ (R : ℕ) (f : NoiseTest d),
          tsupport (f : Vec d → ℝ) ⊆ ball 0 (R + 1) →
            smoothSobolevOneNorm ⟨α, (by positivity : 0 ≤ (d : ℝ) / 2).trans hα.le⟩ f ≤ 1 →
              |w.1 f| ≤ w.2 R := by
  obtain ⟨C, hC, P, h1, h2, -, h3⟩ := whiteNoise_ballMajorants_osBound hd α hα
  exact ⟨C, hC, P, h1, h2, h3⟩

end QSH.WhiteNoise
