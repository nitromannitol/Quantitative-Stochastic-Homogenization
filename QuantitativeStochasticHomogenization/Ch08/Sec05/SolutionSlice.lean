import QuantitativeStochasticHomogenization.Ch08.Sec05.GreenSliceLargeRadius
import QuantitativeStochasticHomogenization.Ch08.Sec05.Theorem815Mixed

/-!
# Section 8.5: the slice bound for a general solution (step 2 of the proof of (8.53))

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 8, Section 8.5, pp. 325–326: "Theorem 8.7 (see Remark 8.8) give us that ...
`‖∇_y ∂_{x_i}P(t, x, ·)‖_{L̲²(Q_r(s,y))}
⩽ C (t − s)^{−1/2} ‖∂_{x_i}P(t, x, ·)‖_{L̲²(Q_{½√(t−s)}(s,y))}`",
for a general solution in place of `∂_{x_i}P`: `solutionSliceBound`, the proof of
`Theorem815Mixed.SolutionSliceBound`.

The route is that of the proof of (8.51) (`green_slice_small`, `green_slice_large`), with a
general solution `v` in place of `P(·, ·, y)` and the `L²` norm of `v` on the cylinder
`B_{2√t}(y) × (t/2, (1+ε)t)` in place of the Nash–Aronson bound (8.47):
* radii `r' ∈ [X(y), √t/8]` (`solution_slice_small`): Lemma 8.2 at the centre `(t + δ, y)`,
  Lemma 8.1 for `v - c`, (8.24) above the scale from `4r'` to `R = √t/2`
  (`ParabolicLipschitzEstimateAbove`); the mean subtracted on `Q_R` is dropped
  (`scalarRms_sub_average_le_self`) and `Q_R` lies in the cylinder (`scalarRms_cyl_le`);
* the exact time `t` (filled gap 8.5-c (i)): the lower semicontinuity
  (`integral_euclideanSq_le_of_tendsto_weakGradient`), with the weak continuity in time of
  `H¹_par` (`PDE.ParH1Function.weakCont`) in place of the continuity of `P`
  (`solution_slice_le_of_ae`);
* Departure from the printed proof (erratum 8.5-c (ii)): radii `r' ∈ [√t/8, √t]` (`solution_slice_large`), which
  the printed display does not reach: `B_{r'}(y)` is covered by the lattice balls `B_{√t/8}(c_k)`
  that meet it, and on each Lemmas 8.2 and 8.1 are used at the centre `(t + δ, c_k)` with no
  constant subtracted.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

namespace SolutionSlice

variable {d : ℕ}

/-! ## Normalized norms -/

/-- The mean minimizes the normalized `L²` distance to constants; in particular
`‖f - (f)_S‖_{L̲²(S)} ≤ ‖f‖_{L̲²(S)}`. -/
theorem scalarRms_sub_average_le_self {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {S : Set X} (hS : μ S ≠ ⊤) {f : X → ℝ} (hf : MemLp f 2 (μ.restrict S)) :
    scalarRms μ S (fun z => f z - ⨍ w in S, f w ∂μ) ≤ scalarRms μ S f := by
  unfold scalarRms
  apply Real.sqrt_le_sqrt
  by_cases h0 : μ S = 0
  · have hz : μ.restrict S = 0 := Measure.restrict_eq_zero.mpr h0
    simp only [hz, average_zero_measure, le_refl]
  have hfin : IsFiniteMeasure (μ.restrict S) := isFiniteMeasure_restrict.2 hS
  have hA : 0 < μ.real S := ENNReal.toReal_pos h0 hS
  set c := ⨍ w in S, f w ∂μ with hc
  have hi1 : Integrable f (μ.restrict S) := hf.integrable one_le_two
  have hi2 : Integrable (fun z => f z ^ 2) (μ.restrict S) := hf.integrable_sq
  have hcI : ∫ z in S, f z ∂μ = c * μ.real S := by
    rw [hc, setAverage_eq, smul_eq_mul, inv_mul_eq_div, div_mul_cancel₀ _ hA.ne']
  have hexp : ∫ z in S, (f z - c) ^ 2 ∂μ =
      ∫ z in S, f z ^ 2 ∂μ - 2 * c * ∫ z in S, f z ∂μ + c ^ 2 * μ.real S := by
    have e : (fun z => (f z - c) ^ 2) = fun z => (f z ^ 2 - 2 * c * f z) + c ^ 2 := by
      funext z
      ring
    have hi3 : Integrable (fun z => f z ^ 2 - 2 * c * f z) (μ.restrict S) :=
      hi2.sub (hi1.const_mul (2 * c))
    rw [e, integral_add hi3 (integrable_const (c ^ 2)),
      integral_sub hi2 (hi1.const_mul _), integral_const_mul, setIntegral_const, smul_eq_mul]
    ring
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hA.le)
  rw [hexp, hcI]
  nlinarith [sq_nonneg c, hA]

/-- Normalized `L²` norms on nested sets of comparable measure. -/
theorem scalarRms_le_sqrt_mul_of_subset' {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {U V : Set X} {g : X → ℝ} {κ : ℝ} (hUV : U ⊆ V) (hU0 : μ U ≠ 0) (hVt : μ V ≠ ⊤)
    (hκ : μ.real V ≤ κ * μ.real U) (hκ0 : 0 ≤ κ) (hg : IntegrableOn (fun x => g x ^ 2) V μ) :
    scalarRms μ U g ≤ Real.sqrt κ * scalarRms μ V g := by
  unfold scalarRms
  rw [← Real.sqrt_mul hκ0]
  apply Real.sqrt_le_sqrt
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  have hUt : μ U ≠ ⊤ := ne_top_of_le_ne_top hVt (measure_mono hUV)
  have hUr : 0 < μ.real U := ENNReal.toReal_pos hU0 hUt
  have hVr : 0 < μ.real V := ENNReal.toReal_pos (fun h => hU0 (measure_mono_null hUV h)) hVt
  have hint : ∫ x in U, g x ^ 2 ∂μ ≤ ∫ x in V, g x ^ 2 ∂μ :=
    setIntegral_mono_set hg (ae_of_all _ fun x => sq_nonneg _) (ae_of_all _ hUV)
  have hnn : 0 ≤ ∫ x in V, g x ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  have key : (μ.real U)⁻¹ ≤ κ * (μ.real V)⁻¹ := by
    have h1 : (μ.real U)⁻¹ * μ.real V ≤ κ := by
      rw [inv_mul_le_iff₀ hUr]
      linarith
    calc (μ.real U)⁻¹ = (μ.real U)⁻¹ * μ.real V * (μ.real V)⁻¹ := by field_simp
      _ ≤ κ * (μ.real V)⁻¹ := mul_le_mul_of_nonneg_right h1 (inv_nonneg.2 hVr.le)
  calc (μ.real U)⁻¹ * ∫ x in U, g x ^ 2 ∂μ ≤ (μ.real U)⁻¹ * ∫ x in V, g x ^ 2 ∂μ :=
        mul_le_mul_of_nonneg_left hint (inv_nonneg.2 hUr.le)
    _ ≤ κ * (μ.real V)⁻¹ * ∫ x in V, g x ^ 2 ∂μ := mul_le_mul_of_nonneg_right key hnn
    _ = κ * ((μ.real V)⁻¹ * ∫ x in V, g x ^ 2 ∂μ) := by ring

/-- `‖f‖_{L̲²(V)}` (the norm `spaceTimeMeanLpNorm`) is `scalarRms` for `f ∈ L²(V)`. -/
theorem spaceTimeMeanLpNorm_eq_ofReal_scalarRms {V : Set (Vec d × ℝ)} (hV0 : volume V ≠ 0)
    {f : Vec d × ℝ → ℝ} (hf : MemLp f 2 (volume.restrict V)) :
    spaceTimeMeanLpNorm V 2 f = ENNReal.ofReal (scalarRms volume V f) := by
  unfold spaceTimeMeanLpNorm
  have hint : ∫ z in V, ‖f z‖ ^ (2 : ℝ) = ∫ z in V, f z ^ 2 :=
    integral_congr_ae (ae_of_all _ fun z => by
      simp only [Real.norm_eq_abs, Real.rpow_two, sq_abs])
  rw [(hf.smul_measure (ENNReal.inv_ne_top.2 hV0)).eLpNorm_eq_integral_rpow_norm two_ne_zero
    ENNReal.ofNat_ne_top, integral_smul_measure, ENNReal.toReal_ofNat, hint, scalarRms,
    setAverage_eq, ENNReal.toReal_inv, ← measureReal_def, Real.sqrt_eq_rpow, one_div]

/-! ## Cylinders -/

theorem volume_real_cyl (c : Vec d) {s a b : ℝ} (hs : 0 < s) (hab : a ≤ b) :
    volume.real (ball c s ×ˢ Ioo a b) =
      s ^ d * (volume (PDE.euclideanBall (0 : Vec d) 1)).toReal * (b - a) := by
  rw [measureReal_def, Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul,
    Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.2 hab), ← measureReal_def,
    volBall_t815 c hs]

theorem volume_cyl_ne_zero (c : Vec d) {s a b : ℝ} (hs : 0 < s) (hab : a < b) :
    volume (ball c s ×ˢ Ioo a b) ≠ 0 := by
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  refine mul_ne_zero (volume_ball_pos c hs).ne' ?_
  rw [Real.volume_Ioo]
  exact (ENNReal.ofReal_pos.2 (sub_pos.2 hab)).ne'

/-- **The cylinder `Q_{√t/2}(t + δ, c)` in `B_{2√t}(y) × (t/2, (1+ε)t)`**, for `|c - y| ≤ 3√t/2`
and `0 < δ ≤ εt`, `ε ≤ 1`: the normalized norm on it is at most `√(6·4^d)` times the one on the
cylinder of `SolutionSliceBound`. -/
theorem scalarRms_cyl_le {v : Vec d × ℝ → ℝ} {y c : Vec d} {t ε δ : ℝ} (ht : 0 < t)
    (hε1 : ε ≤ 1) (hδ : 0 < δ) (hδt : δ ≤ ε * t)
    (hc : euclideanNorm (c - y) ≤ 3 * Real.sqrt t / 2)
    (hvS : MemLp v 2 (volume.restrict (Theorem815Mixed.sliceCylinder y t ε))) :
    scalarRms volume (backwardCylinder c (t + δ) (Real.sqrt t / 2)) v ≤
      Real.sqrt (6 * 4 ^ d) * scalarRms volume (Theorem815Mixed.sliceCylinder y t ε) v := by
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  have hR2 : (Real.sqrt t / 2) ^ 2 = t / 4 := by rw [div_pow, hsq]; norm_num
  have e1 : (1 + ε) * t = t + ε * t := by ring
  have hω : 0 < (volume (PDE.euclideanBall (0 : Vec d) 1)).toReal :=
    PDE.volume_euclideanBall_toReal_pos 0 one_pos
  unfold Theorem815Mixed.sliceCylinder at hvS ⊢
  show scalarRms volume (ball c (Real.sqrt t / 2) ×ˢ
    Ioo (t + δ - (Real.sqrt t / 2) ^ 2) (t + δ)) v ≤ _
  rw [hR2]
  have hsub : ball c (Real.sqrt t / 2) ×ˢ Ioo (t + δ - t / 4) (t + δ) ⊆
      ball y (2 * Real.sqrt t) ×ˢ Ioo (t / 2) ((1 + ε) * t) := by
    rintro ⟨z1, z2⟩ ⟨hz1, hz2⟩
    refine ⟨?_, ?_, ?_⟩
    · show euclideanNorm (z1 - y) < 2 * Real.sqrt t
      have hz1' : euclideanNorm (z1 - c) < Real.sqrt t / 2 := hz1
      have htri := euclideanNorm_add_le (z1 - c) (c - y)
      rw [show z1 - c + (c - y) = z1 - y by abel] at htri
      linarith
    · linarith [hz2.1]
    · linarith [hz2.2]
  have hU0 := volume_cyl_ne_zero c (show 0 < Real.sqrt t / 2 by positivity)
    (show t + δ - t / 4 < t + δ by linarith)
  have hVt : volume (ball y (2 * Real.sqrt t) ×ˢ Ioo (t / 2) ((1 + ε) * t)) ≠ ⊤ :=
    volume_ball_prod_ne_top y _ (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hκ : volume.real (ball y (2 * Real.sqrt t) ×ˢ Ioo (t / 2) ((1 + ε) * t)) ≤
      6 * 4 ^ d * volume.real (ball c (Real.sqrt t / 2) ×ˢ Ioo (t + δ - t / 4) (t + δ)) := by
    rw [volume_real_cyl y (by positivity) (by nlinarith),
      volume_real_cyl c (by positivity) (by linarith)]
    have e4 : (2 * Real.sqrt t) ^ d = 4 ^ d * (Real.sqrt t / 2) ^ d := by
      rw [← mul_pow]
      congr 1
      ring
    rw [e4]
    have key : (1 + ε) * t - t / 2 ≤ 6 * (t + δ - (t + δ - t / 4)) := by nlinarith
    calc 4 ^ d * (Real.sqrt t / 2) ^ d * (volume (PDE.euclideanBall (0 : Vec d) 1)).toReal *
          ((1 + ε) * t - t / 2)
        ≤ 4 ^ d * (Real.sqrt t / 2) ^ d * (volume (PDE.euclideanBall (0 : Vec d) 1)).toReal *
          (6 * (t + δ - (t + δ - t / 4))) := mul_le_mul_of_nonneg_left key (by positivity)
      _ = _ := by ring
  exact scalarRms_le_sqrt_mul_of_subset' hsub hU0 hVt hκ (by positivity) hvS.integrable_sq

/-! ## A solution in `(0, ∞) × ℝ^d` on cylinders -/

section Solution

variable {Λ : ℝ} {a : CoefficientField d Λ} {v : Vec d × ℝ → ℝ} {Dv : Vec d × ℝ → Vec d}

/-- **`v` on a cylinder above time `0`**: on `B_ρ(x₀) × J` with `J ⊆ [T₀, T₁]`, `T₀ > 0`, a
solution in `(0, ∞) × ℝ^d` is an `H¹_par` solution (as `exists_green_cylinder`). -/
theorem exists_solution_cylinder (hv : IsHalfSpaceParabolicSolution a v Dv) (x₀ : Vec d)
    (ρ : ℝ) {T₀ T₁ : ℝ} (hT₀ : 0 < T₀) (hT : T₀ < T₁) {J : Set ℝ} (hJ : J ⊆ Icc T₀ T₁) :
    ∃ u : PDE.ParH1Function (ball x₀ ρ) J,
      (∀ z ∈ ball x₀ ρ ×ˢ J, u.toFun z = v z ∧ u.grad z = Dv z) ∧
      IsParabolicSolution a (ball x₀ ρ) J u (fun _ => 0) := by
  have hR : 0 < euclideanNorm x₀ + |ρ| + 1 := by
    have := euclideanNorm_nonneg x₀
    positivity
  obtain ⟨u, hu1, hu2⟩ := hv _ hR T₀ T₁ hT₀ hT
  have hsub : ball x₀ ρ ⊆ ball (0 : Vec d) (euclideanNorm x₀ + |ρ| + 1) :=
    ball_subset_ball_of_add_le (by rw [sub_zero]; linarith [le_abs_self ρ])
  exact ⟨PDE.Parabolic.NashLower.restrictParH1 hsub hJ u,
    fun z hz => hu1 z ⟨hsub hz.1, hJ hz.2⟩, E7.isParabolicSolution_restrict hsub hJ hu2⟩

/-- Almost every slice of `Dv` in `(t, t + δ)` is in `L²(B_ρ(x₀))`. -/
theorem solution_slice_memLp_ae (hv : IsHalfSpaceParabolicSolution a v Dv) (x₀ : Vec d)
    (ρ : ℝ) {t δ : ℝ} (ht : 0 < t) (hδ : 0 < δ) :
    ∀ᵐ τ ∂(volume.restrict (Ioo t (t + δ))),
      ∀ j, MemLp (fun x => Dv (x, τ) j) 2 (volume.restrict (ball x₀ ρ)) := by
  obtain ⟨u, hu1, -⟩ := exists_solution_cylinder hv x₀ ρ ht (by linarith : t < t + δ)
    (subset_refl (Icc t (t + δ)))
  have hsl := ae_all_iff.2 fun i =>
    ae_slice_memLp_restrict (measurableSet_ball' x₀ ρ) (u.gradMemL2 i)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hsl,
    ae_restrict_mem measurableSet_Ioo] with τ h2 h3 j
  refine (h2 j).ae_eq ((ae_restrict_iff' (measurableSet_ball' x₀ ρ)).2
    (ae_of_all _ fun x hx => ?_))
  simp only
  rw [(hu1 (x, τ) ⟨hx, Ioo_subset_Icc_self h3⟩).2]

end Solution

/-! ## The exact-time slice with the weak continuity in time -/

/-- **The gradient at an exact time slice, from the weak continuity** (fill of erratum 8.5-c (i)):
`slice_integral_euclideanSq_le_of_ae` with the continuity of `v` replaced by the continuity at
`t₀` of `s ↦ ∫_U v(·, s) ∂_iφ` on `[t₀, t₀ + δ]`, for every test function `φ`. -/
theorem slice_integral_le_of_ae_weak {U : Set (Vec d)} (hU : IsOpen U)
    {v : Vec d × ℝ → ℝ} {Dv : Vec d × ℝ → Vec d} {t₀ δ M : ℝ} (hδ : 0 < δ)
    (hwc : ∀ φ, IsSpatialTest U φ → ∀ i,
      ContinuousWithinAt (fun s => ∫ x in U, v (x, s) * coordinateDerivative i φ x)
        (Icc t₀ (t₀ + δ)) t₀)
    (h₀ : HasWeakGradient U (fun x => v (x, t₀)) (fun x => Dv (x, t₀)))
    (hae : ∀ᵐ τ ∂(volume.restrict (Ioo t₀ (t₀ + δ))),
      HasWeakGradient U (fun x => v (x, τ)) (fun x => Dv (x, τ)) ∧
        (∀ i, MemLp (fun x => Dv (x, τ) i) 2 (volume.restrict U)) ∧
        ∫ x in U, euclideanSq (Dv (x, τ)) ≤ M) :
    (∀ i, MemLp (fun x => Dv (x, t₀) i) 2 (volume.restrict U)) ∧
      ∫ x in U, euclideanSq (Dv (x, t₀)) ≤ M := by
  have hle : ∀ n : ℕ, δ * (1 / ((n : ℝ) + 1)) ≤ δ := fun n => by
    have : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    nlinarith
  have hgood : ∀ n : ℕ, ∃ τ, τ ∈ Ioo t₀ (t₀ + δ * (1 / ((n : ℝ) + 1))) ∧
      (HasWeakGradient U (fun x => v (x, τ)) (fun x => Dv (x, τ)) ∧
        (∀ i, MemLp (fun x => Dv (x, τ) i) 2 (volume.restrict U)) ∧
        ∫ x in U, euclideanSq (Dv (x, τ)) ≤ M) := by
    intro n
    have hpos : 0 < δ * (1 / ((n : ℝ) + 1)) := by positivity
    have hsub : Ioo t₀ (t₀ + δ * (1 / ((n : ℝ) + 1))) ⊆ Ioo t₀ (t₀ + δ) :=
      Ioo_subset_Ioo_right (by linarith [hle n])
    refine Measure.exists_mem_of_measure_ne_zero_of_ae ?_
      (ae_restrict_of_ae_restrict_of_subset hsub hae)
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.2 (by linarith)).ne'
  choose τ hτ hτg using hgood
  have hτI : ∀ n, τ n ∈ Icc t₀ (t₀ + δ) := fun n =>
    ⟨(hτ n).1.le, by linarith [(hτ n).2, hle n]⟩
  have hτt : Tendsto τ atTop (𝓝 t₀) := by
    have hup : Tendsto (fun n : ℕ => t₀ + δ * (1 / ((n : ℝ) + 1))) atTop (𝓝 t₀) := by
      have := (tendsto_const_nhds (x := t₀)).add
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul δ)
      simpa using this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun n => (hτ n).1.le) (fun n => (hτ n).2.le)
  have hT : Tendsto τ atTop (𝓝[Icc t₀ (t₀ + δ)] t₀) :=
    tendsto_nhdsWithin_iff.2 ⟨hτt, Eventually.of_forall hτI⟩
  exact integral_euclideanSq_le_of_tendsto_weakGradient hU h₀ (fun n => (hτg n).1)
    (fun n => (hτg n).2.1) (fun φ hφ i => (hwc φ hφ i).tendsto.comp hT) (fun n => (hτg n).2.2)

/-- The same in the normalized norm `‖·‖_{L̲²(U)}` (as `slice_vectorRms_le_of_ae`). -/
theorem slice_vectorRms_le_of_ae_weak {U : Set (Vec d)} (hU : IsOpen U) (hU0 : volume U ≠ 0)
    (hUt : volume U ≠ ⊤) {v : Vec d × ℝ → ℝ} {Dv : Vec d × ℝ → Vec d} {t₀ δ m : ℝ}
    (hδ : 0 < δ) (hm : 0 ≤ m)
    (hwc : ∀ φ, IsSpatialTest U φ → ∀ i,
      ContinuousWithinAt (fun s => ∫ x in U, v (x, s) * coordinateDerivative i φ x)
        (Icc t₀ (t₀ + δ)) t₀)
    (h₀ : HasWeakGradient U (fun x => v (x, t₀)) (fun x => Dv (x, t₀)))
    (hae : ∀ᵐ τ ∂(volume.restrict (Ioo t₀ (t₀ + δ))),
      HasWeakGradient U (fun x => v (x, τ)) (fun x => Dv (x, τ)) ∧
        (∀ i, MemLp (fun x => Dv (x, τ) i) 2 (volume.restrict U)) ∧
        vectorRms volume U (fun x => Dv (x, τ)) ≤ m) :
    (∀ i, MemLp (fun x => Dv (x, t₀) i) 2 (volume.restrict U)) ∧
      vectorRms volume U (fun x => Dv (x, t₀)) ≤ m := by
  set c := volume.real U with hc
  have hc0 : 0 < c := ENNReal.toReal_pos hU0 hUt
  have hiff : ∀ G : Vec d → Vec d,
      vectorRms volume U G ≤ m ↔ ∫ x in U, euclideanSq (G x) ≤ m ^ 2 * c := by
    intro G
    have hI0 : 0 ≤ ∫ x in U, euclideanSq (G x) := integral_nonneg fun x => by
      simp only [euclideanSq, dot]
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have hA : ⨍ x in U, euclideanSq (G x) = c⁻¹ * ∫ x in U, euclideanSq (G x) := by
      rw [setAverage_eq, smul_eq_mul]
    have hA0 : 0 ≤ ⨍ x in U, euclideanSq (G x) := by
      rw [hA]
      exact mul_nonneg (inv_nonneg.2 hc0.le) hI0
    unfold vectorRms
    constructor
    · intro h
      have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
      rw [Real.sq_sqrt hA0, hA] at h2
      rwa [inv_mul_le_iff₀ hc0, mul_comm] at h2
    · intro h
      refine (Real.sqrt_le_sqrt (?_ : ⨍ x in U, euclideanSq (G x) ≤ m ^ 2)).trans_eq
        (Real.sqrt_sq hm)
      rw [hA, inv_mul_le_iff₀ hc0, mul_comm]
      exact h
  have h := slice_integral_le_of_ae_weak (M := m ^ 2 * c) hU hδ hwc h₀
    (hae.mono fun τ hτ => ⟨hτ.1, hτ.2.1, (hiff _).1 hτ.2.2⟩)
  exact ⟨h.1, (hiff _).2 h.2⟩

section Solution

variable {Λ : ℝ} {a : CoefficientField d Λ} {v : Vec d × ℝ → ℝ} {Dv : Vec d × ℝ → Vec d}

/-- **The slice at the exact time `t`** for a solution in `(0, ∞) × ℝ^d` with weak gradients at
every time (filled gap 8.5-c (i), with `integral_euclideanSq_le_of_tendsto_weakGradient` and
`PDE.ParH1Function.weakCont`): a bound for
almost every time of `(t, t + δ)` on `B_ρ(x₀)` gives `L²` and the bound at time `t`. -/
theorem solution_slice_le_of_ae (hv : IsHalfSpaceParabolicSolution a v Dv)
    (hw : ∀ τ, 0 < τ → HasWeakGradient univ (fun y' => v (y', τ)) (fun y' => Dv (y', τ)))
    (x₀ : Vec d) {ρ t δ m : ℝ} (hρ : 0 < ρ) (ht : 0 < t) (hδ : 0 < δ) (hm : 0 ≤ m)
    (hae : ∀ᵐ τ ∂(volume.restrict (Ioo t (t + δ))),
      vectorRms volume (ball x₀ ρ) (fun x => Dv (x, τ)) ≤ m) :
    (∀ i, MemLp (fun x => Dv (x, t) i) 2 (volume.restrict (ball x₀ ρ))) ∧
      vectorRms volume (ball x₀ ρ) (fun x => Dv (x, t)) ≤ m := by
  obtain ⟨u, hu1, -⟩ := exists_solution_cylinder hv x₀ ρ ht (by linarith : t < t + δ)
    (subset_refl (Icc t (t + δ)))
  have hwc : ∀ φ, IsSpatialTest (ball x₀ ρ) φ → ∀ i,
      ContinuousWithinAt (fun s => ∫ x in ball x₀ ρ, v (x, s) * coordinateDerivative i φ x)
        (Icc t (t + δ)) t := by
    intro φ hφ i
    have hψc : Continuous (coordinateDerivative i φ) :=
      (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
    have hψs : HasCompactSupport (coordinateDerivative i φ) :=
      hφ.2.1.fderiv_apply (𝕜 := ℝ) (unitVector i)
    have hz : ∀ x, x ∉ tsupport φ → coordinateDerivative i φ x = 0 := fun x hx => by
      have : fderiv ℝ φ x = 0 := by
        by_contra hne
        exact hx (support_fderiv_subset ℝ (Function.mem_support.2 hne))
      simp [coordinateDerivative, this]
    have hL2 : PDE.IsL2c (ball x₀ ρ) (coordinateDerivative i φ) :=
      ⟨(hψc.memLp_of_hasCompactSupport hψs).restrict _, tsupport φ, hφ.2.1, hφ.2.2, hz⟩
    have hc := u.weakCont _ hL2 t ⟨le_rfl, by linarith⟩
    have heq : ∀ s ∈ Icc t (t + δ),
        ∫ x in ball x₀ ρ, v (x, s) * coordinateDerivative i φ x =
          ∫ x in ball x₀ ρ, u.toFun (x, s) * coordinateDerivative i φ x := fun s hs =>
      setIntegral_congr_fun (measurableSet_ball' x₀ ρ) fun x hx => by
        rw [(hu1 (x, s) ⟨hx, hs⟩).1]
    exact hc.congr heq (heq t ⟨le_rfl, by linarith⟩)
  refine slice_vectorRms_le_of_ae_weak (isOpen_ball x₀ ρ) (volume_ball_pos x₀ hρ).ne'
    (volume_ball_lt_top x₀ ρ).ne hδ hm hwc ((hw t ht).mono (subset_univ _)) ?_
  filter_upwards [hae, solution_slice_memLp_ae hv x₀ ρ ht hδ,
    ae_restrict_mem measurableSet_Ioo] with τ h1 h2 h3
  exact ⟨(hw τ (ht.trans h3.1)).mono (subset_univ _), h2, h1⟩

/-! ## Radii `r' ∈ [X(y), √t/8]`: the printed display -/

/-- **Radii `r' ∈ [X(y), √t/8]`** (pp. 325–326, as `green_slice_small`): Lemma 8.2 at the
centre `(t + δ, y)`, Lemma 8.1 for `v - c`, (8.24) from `4r'` to `√t/2`, and the cylinder
`Q_{√t/2}(t + δ, y)` inside `B_{2√t}(y) × (t/2, (1+ε)t)`; the exact time `t` by
`solution_slice_le_of_ae`. -/
theorem solution_slice_small {C₁ C₂ CL ε : ℝ} (h81 : CentredLemma81 d Λ C₁)
    (h82 : CentredLemma82 d Λ C₂) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hCL : 0 ≤ CL) (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hv : IsHalfSpaceParabolicSolution a v Dv)
    (hw : ∀ τ, 0 < τ → HasWeakGradient univ (fun y' => v (y', τ)) (fun y' => Dv (y', τ)))
    {X : Vec d → ℝ} (hX : ParabolicLipschitzEstimateAbove a X CL) {y : Vec d} {t r : ℝ}
    (ht : 0 < t) (hr : 0 < r) (hXr : X y ≤ r) (hr8 : r ≤ Real.sqrt t / 8)
    (hvS : MemLp v 2 (volume.restrict (Theorem815Mixed.sliceCylinder y t ε))) :
    (∀ i, MemLp (fun y' => Dv (y', t) i) 2 (volume.restrict (ball y r))) ∧
      vectorRms volume (ball y r) (fun y' => Dv (y', t)) ≤
        4 * C₁ * C₂ * CL * (Real.sqrt (6 * 4 ^ d) *
          scalarRms volume (Theorem815Mixed.sliceCylinder y t ε) v) / Real.sqrt t := by
  set N := Real.sqrt (6 * 4 ^ d) * scalarRms volume (Theorem815Mixed.sliceCylinder y t ε) v
    with hNdef
  have hN : 0 ≤ N := by rw [hNdef]; unfold scalarRms; positivity
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  have hr2 : r ^ 2 ≤ t / 64 := by
    have := pow_le_pow_left₀ hr.le hr8 2
    rw [div_pow, hsq] at this
    linarith
  set δ := min (ε * t) (r ^ 2) with hδdef
  have hδ : 0 < δ := lt_min (mul_pos hε ht) (pow_pos hr 2)
  have hδt : δ ≤ ε * t := min_le_left _ _
  have hδr : δ ≤ r ^ 2 := min_le_right _ _
  set t₀ := t + δ with ht₀
  set R := Real.sqrt t / 2 with hRdef
  have hR0 : 0 < R := by positivity
  have hR2 : R ^ 2 = t / 4 := by rw [hRdef, div_pow, hsq]; norm_num
  have h4r : 2 * (2 * r) ≤ R := by rw [hRdef]; linarith
  -- Theorem 8.7 from `4r` to `R`
  obtain ⟨uR, huR1, huR2⟩ := exists_solution_cylinder hv y R (T₀ := t₀ - R ^ 2) (T₁ := t₀)
    (by linarith) (by linarith) Ioo_subset_Icc_self
  have h87 := hX y t₀ R (hXr.trans (by linarith)) uR huR2 (2 * (2 * r)) (by positivity)
    (hXr.trans (by linarith)) h4r
  have hfinR : volume (backwardCylinder y t₀ R) ≠ ⊤ :=
    volume_ball_prod_ne_top y R (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hB : scalarRms volume (backwardCylinder y t₀ R)
      (fun z => uR.toFun z - ⨍ w in backwardCylinder y t₀ R, uR.toFun w) ≤ N := by
    refine (scalarRms_sub_average_le_self hfinR uR.memL2).trans ?_
    rw [scalarRms_congr_on (measurableSet_backwardCylinder _ _ _) fun z hz => (huR1 z hz).1]
    exact scalarRms_cyl_le ht hε1 hδ hδt
      (by rw [sub_self, Theorem815Mixed.euclideanNorm_zero']; positivity) hvS
  set A := scalarRms volume (backwardCylinder y t₀ (2 * (2 * r)))
    (fun z => uR.toFun z - ⨍ w in backwardCylinder y t₀ (2 * (2 * r)), uR.toFun w) with hAdef
  have hA : A ≤ 2 * (2 * r) * (CL / R * N) := by
    have h1 : 1 / (2 * (2 * r)) * A ≤ CL / R * N :=
      h87.trans (mul_le_mul_of_nonneg_left hB (by positivity))
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)] at h1
    linarith
  -- Lemma 8.1 for `v - c` at radius `2r`
  have hQ4 : backwardCylinder y t₀ (2 * (2 * r)) ⊆ backwardCylinder y t₀ R := by
    refine prod_mono (fun w hw => lt_of_lt_of_le hw h4r) (Ioo_subset_Ioo_left ?_)
    have := pow_le_pow_left₀ (by positivity) h4r 2
    linarith
  have h16 : (2 * (2 * r)) ^ 2 = 16 * r ^ 2 := by ring
  have h4 : (2 * r) ^ 2 = 4 * r ^ 2 := by ring
  have hr2p : 0 < r ^ 2 := pow_pos hr 2
  obtain ⟨u₁, hu₁1, hu₁2⟩ := exists_solution_cylinder hv y (2 * (2 * r))
    (T₀ := t₀ - (2 * (2 * r)) ^ 2) (T₁ := t₀) (by linarith) (by linarith) Ioc_subset_Icc_self
  have hfin : volume (ball y (2 * (2 * r)) ×ˢ Ioc (t₀ - (2 * (2 * r)) ^ 2) t₀) ≠ ⊤ :=
    volume_ball_prod_ne_top y _ (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  set c := ⨍ w in backwardCylinder y t₀ (2 * (2 * r)), uR.toFun w
  set w := subConstParH1Fin (measurableSet_ball' y _) hfin u₁ c
  have h1 := vectorRms_grad_le_of_centredLemma81 h81 hC₁ a y t₀ (2 * r) (by positivity) w
    (isParabolicSolution_subConstParH1Fin _ hfin hu₁2 c)
  have hwA : scalarRms volume (backwardCylinder y t₀ (2 * (2 * r))) w.toFun = A := by
    refine scalarRms_congr_on (measurableSet_backwardCylinder _ _ _) fun z hz => ?_
    rw [subConstParH1Fin_toFun, (hu₁1 z ⟨hz.1, Ioo_subset_Ioc_self hz.2⟩).1, (huR1 z (hQ4 hz)).1]
  rw [hwA] at h1
  -- Lemma 8.2 at radius `r`
  obtain ⟨u₂, hu₂1, hu₂2⟩ := exists_solution_cylinder hv y (2 * r)
    (T₀ := t₀ - (2 * r) ^ 2) (T₁ := t₀) (by linarith) (by linarith) Ioc_subset_Icc_self
  have h2 := h82 a y t₀ r hr u₂ hu₂2
  have hgrad : vectorRms volume (backwardCylinder y t₀ (2 * r)) u₂.grad =
      vectorRms volume (backwardCylinder y t₀ (2 * r)) w.grad := by
    refine vectorRms_congr_on (measurableSet_backwardCylinder _ _ _) fun z hz => ?_
    have hz1 : z.1 ∈ ball y (2 * (2 * r)) := ball_subset_ball_t815 (by linarith) hz.1
    have hz2 : z.2 ∈ Ioc (t₀ - (2 * (2 * r)) ^ 2) t₀ :=
      ⟨by linarith [hz.2.1], hz.2.2.le⟩
    rw [subConstParH1Fin_grad, (hu₂1 z ⟨hz.1, Ioo_subset_Ioc_self hz.2⟩).2, (hu₁1 z ⟨hz1, hz2⟩).2]
  set m := C₂ * (C₁ * (2 * r)⁻¹ * (2 * (2 * r) * (CL / R * N))) with hmdef
  have hm : 0 ≤ m := by
    rw [hmdef]
    have := inv_nonneg.2 (show (0 : ℝ) ≤ 2 * r by positivity)
    positivity
  have hsub : Ioo t (t + δ) ⊆ Ioc (t₀ - r ^ 2) t₀ := fun τ hτ =>
    ⟨by linarith [hτ.1], hτ.2.le⟩
  have hae : ∀ᵐ τ ∂(volume.restrict (Ioo t (t + δ))),
      vectorRms volume (ball y r) (fun x' => Dv (x', τ)) ≤ m := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub h2,
      ae_restrict_mem measurableSet_Ioo] with τ hτ hτm
    have hball : ∀ x' ∈ ball y r, Dv (x', τ) = u₂.grad (x', τ) := fun x' hx' =>
      ((hu₂1 (x', τ) ⟨ball_subset_ball_t815 (by linarith) hx',
        ⟨by linarith [hτm.1], by linarith [hτm.2]⟩⟩).2).symm
    rw [vectorRms_congr_on (measurableSet_ball' y r) hball]
    refine hτ.trans (mul_le_mul_of_nonneg_left ?_ hC₂)
    rw [hgrad]
    refine h1.trans (mul_le_mul_of_nonneg_left hA ?_)
    have := inv_nonneg.2 (show (0 : ℝ) ≤ 2 * r by positivity)
    positivity
  have key := solution_slice_le_of_ae hv hw y hr ht hδ hm hae
  refine ⟨key.1, key.2.trans (le_of_eq ?_)⟩
  rw [hmdef, hRdef]
  field_simp
  ring

/-! ## Radii `r' ∈ [√t/8, √t]`: erratum 8.5-c (ii) -/

/-- On one ball `B_ρ(x₀)`, `ρ = √t/8`, `|x₀ - y| ≤ 3√t/2` (as `green_ball_ae_large`; erratum
8.5-c (ii)): Lemma 8.2 at the centre `(t + δ, x₀)` and Lemma 8.1 at radius `2ρ`, for almost every
time of `(t, t + δ)`. -/
theorem solution_ball_ae_large {C₁ C₂ ε : ℝ} (h81 : CentredLemma81 d Λ C₁)
    (h82 : CentredLemma82 d Λ C₂) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hε1 : ε ≤ 1)
    (hv : IsHalfSpaceParabolicSolution a v Dv) {y x₀ : Vec d} {t δ : ℝ} (ht : 0 < t)
    (hδ : 0 < δ) (hδt : δ ≤ ε * t) (hδρ : δ ≤ (Real.sqrt t / 8) ^ 2)
    (hx₀ : euclideanNorm (x₀ - y) ≤ 3 * Real.sqrt t / 2)
    (hvS : MemLp v 2 (volume.restrict (Theorem815Mixed.sliceCylinder y t ε))) :
    ∀ᵐ τ ∂(volume.restrict (Ioo t (t + δ))),
      vectorRms volume (ball x₀ (Real.sqrt t / 8)) (fun x' => Dv (x', τ)) ≤
        C₂ * (C₁ * (2 * (Real.sqrt t / 8))⁻¹ * (Real.sqrt (6 * 4 ^ d) *
          scalarRms volume (Theorem815Mixed.sliceCylinder y t ε) v)) := by
  set N := Real.sqrt (6 * 4 ^ d) * scalarRms volume (Theorem815Mixed.sliceCylinder y t ε) v
    with hNdef
  have hN : 0 ≤ N := by rw [hNdef]; unfold scalarRms; positivity
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  set ρ := Real.sqrt t / 8 with hρdef
  have hρ : 0 < ρ := by positivity
  have hρ2 : ρ ^ 2 = t / 64 := by rw [hρdef, div_pow, hsq]; norm_num
  set t₀ := t + δ with ht₀
  have h16 : (2 * (2 * ρ)) ^ 2 = 16 * ρ ^ 2 := by ring
  have h4 : (2 * ρ) ^ 2 = 4 * ρ ^ 2 := by ring
  have hρ2p : 0 < ρ ^ 2 := pow_pos hρ 2
  obtain ⟨u₁, hu₁1, hu₁2⟩ := exists_solution_cylinder hv x₀ (2 * (2 * ρ))
    (T₀ := t₀ - (2 * (2 * ρ)) ^ 2) (T₁ := t₀) (by linarith) (by linarith) Ioc_subset_Icc_self
  have h1 := vectorRms_grad_le_of_centredLemma81 h81 hC₁ a x₀ t₀ (2 * ρ) (by positivity) u₁ hu₁2
  have hsup : scalarRms volume (backwardCylinder x₀ t₀ (2 * (2 * ρ))) u₁.toFun ≤ N := by
    rw [scalarRms_congr_on (measurableSet_backwardCylinder _ _ _) fun z hz =>
      (hu₁1 z ⟨hz.1, Ioo_subset_Ioc_self hz.2⟩).1]
    have e : 2 * (2 * ρ) = Real.sqrt t / 2 := by rw [hρdef]; ring
    rw [e]
    exact scalarRms_cyl_le ht hε1 hδ hδt hx₀ hvS
  obtain ⟨u₂, hu₂1, hu₂2⟩ := exists_solution_cylinder hv x₀ (2 * ρ)
    (T₀ := t₀ - (2 * ρ) ^ 2) (T₁ := t₀) (by linarith) (by linarith) Ioc_subset_Icc_self
  have h2 := h82 a x₀ t₀ ρ hρ u₂ hu₂2
  have hgrad : vectorRms volume (backwardCylinder x₀ t₀ (2 * ρ)) u₂.grad =
      vectorRms volume (backwardCylinder x₀ t₀ (2 * ρ)) u₁.grad := by
    refine vectorRms_congr_on (measurableSet_backwardCylinder _ _ _) fun z hz => ?_
    have hz1 : z.1 ∈ ball x₀ (2 * (2 * ρ)) := ball_subset_ball_t815 (by linarith) hz.1
    have hz2 : z.2 ∈ Ioc (t₀ - (2 * (2 * ρ)) ^ 2) t₀ := ⟨by linarith [hz.2.1], hz.2.2.le⟩
    rw [(hu₂1 z ⟨hz.1, Ioo_subset_Ioc_self hz.2⟩).2, (hu₁1 z ⟨hz1, hz2⟩).2]
  have hsub : Ioo t (t + δ) ⊆ Ioc (t₀ - ρ ^ 2) t₀ := fun τ hτ => ⟨by linarith [hτ.1], hτ.2.le⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub h2,
    ae_restrict_mem measurableSet_Ioo] with τ hτ hτm
  have hball : ∀ x' ∈ ball x₀ ρ, Dv (x', τ) = u₂.grad (x', τ) := fun x' hx' =>
    ((hu₂1 (x', τ) ⟨ball_subset_ball_t815 (by linarith) hx',
      ⟨by linarith [hτm.1], by linarith [hτm.2]⟩⟩).2).symm
  rw [vectorRms_congr_on (measurableSet_ball' x₀ ρ) hball]
  refine hτ.trans (mul_le_mul_of_nonneg_left ?_ hC₂)
  rw [hgrad]
  refine h1.trans (mul_le_mul_of_nonneg_left hsup ?_)
  have := inv_nonneg.2 (show (0 : ℝ) ≤ 2 * ρ by positivity)
  positivity

/-- Departure from the printed proof (erratum 8.5-c (ii)): the printed display reaches only `r' ⩽ ½√(t − s)`
(pp. 325–326), while (8.53) claims `r' ∈ [X(y), √t]`.

**Radii `r' ∈ [√t/8, √t]`** (as `green_slice_large`): `B_{r'}(y)` is covered by the lattice
balls `B_{√t/8}(c_k)` within `9√t/8` of `y`, on each of which `solution_ball_ae_large` holds; the
exact time `t` by `solution_slice_le_of_ae`. -/
theorem solution_slice_large {C₁ C₂ ε : ℝ} (hd : 0 < d) (h81 : CentredLemma81 d Λ C₁)
    (h82 : CentredLemma82 d Λ C₂) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hv : IsHalfSpaceParabolicSolution a v Dv)
    (hw : ∀ τ, 0 < τ → HasWeakGradient univ (fun y' => v (y', τ)) (fun y' => Dv (y', τ)))
    {y : Vec d} {t r : ℝ} (ht : 0 < t) (hr1 : Real.sqrt t / 8 ≤ r) (hr2 : r ≤ Real.sqrt t)
    (hvS : MemLp v 2 (volume.restrict (Theorem815Mixed.sliceCylinder y t ε))) :
    (∀ i, MemLp (fun y' => Dv (y', t) i) 2 (volume.restrict (ball y r))) ∧
      vectorRms volume (ball y r) (fun y' => Dv (y', t)) ≤
        Real.sqrt ((16 * d + 1) ^ d) * (4 * C₁ * C₂ * (Real.sqrt (6 * 4 ^ d) *
          scalarRms volume (Theorem815Mixed.sliceCylinder y t ε) v) / Real.sqrt t) := by
  classical
  set N := Real.sqrt (6 * 4 ^ d) * scalarRms volume (Theorem815Mixed.sliceCylinder y t ε) v
    with hNdef
  have hN : 0 ≤ N := by rw [hNdef]; unfold scalarRms; positivity
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  set ρ := Real.sqrt t / 8 with hρdef
  have hρ : 0 < ρ := by positivity
  have hr : 0 < r := hρ.trans_le hr1
  set δ := min (ε * t) (ρ ^ 2) with hδdef
  have hδ : 0 < δ := lt_min (mul_pos hε ht) (pow_pos hρ 2)
  set m₁ := C₂ * (C₁ * (2 * ρ)⁻¹ * N) with hm₁
  have hm₁0 : 0 ≤ m₁ := by
    rw [hm₁]
    have := inv_nonneg.2 (show (0 : ℝ) ≤ 2 * ρ by positivity)
    positivity
  let ι := {i : Fin d → Fin (16 * d + 1) // euclideanNorm (latticeCentre y ρ i - y) < 9 * ρ}
  have hb : ∀ i : ι, ∀ᵐ τ ∂(volume.restrict (Ioo t (t + δ))),
      vectorRms volume (ball (latticeCentre y ρ i.1) ρ) (fun x' => Dv (x', τ)) ≤ m₁ := by
    intro i
    refine solution_ball_ae_large h81 h82 hC₁ hC₂ hε1 hv ht hδ (min_le_left _ _)
      (min_le_right _ _) ?_ hvS
    have := i.2
    linarith
  have hcov : ball y r ⊆ ⋃ i : ι, ball (latticeCentre y ρ i.1) ρ := by
    intro z hz
    have hz8 : z ∈ ball y (8 * ρ) := ball_subset_ball_t815 (by linarith) hz
    obtain ⟨i, hi⟩ := mem_iUnion.1 (ball_subset_iUnion_latticeCentre hd y hρ hz8)
    have hzc : euclideanNorm (z - latticeCentre y ρ i) < ρ := hi
    have hzy : euclideanNorm (z - y) < r := hz
    have hcy : euclideanNorm (latticeCentre y ρ i - y) < 9 * ρ := by
      have h := euclideanNorm_add_le (latticeCentre y ρ i - z) (z - y)
      rw [show latticeCentre y ρ i - z + (z - y) = latticeCentre y ρ i - y by abel,
        euclideanNorm_sub_comm (latticeCentre y ρ i) z] at h
      linarith
    exact mem_iUnion.2 ⟨⟨i, hcy⟩, hi⟩
  have hsubB : ∀ i : ι, ball (latticeCentre y ρ i.1) ρ ⊆ ball y (10 * ρ) := fun i =>
    ball_subset_ball_of_add_le (by linarith [i.2])
  have hmem := solution_slice_memLp_ae hv y (10 * ρ) ht hδ
  have hae : ∀ᵐ τ ∂(volume.restrict (Ioo t (t + δ))),
      vectorRms volume (ball y r) (fun x' => Dv (x', τ)) ≤
        Real.sqrt (Fintype.card ι) * m₁ := by
    filter_upwards [ae_all_iff.2 hb, hmem] with τ hτb hτm
    exact vectorRms_le_of_cover (volBallPos_t815 y hr) hcov
      (fun i => volBallLe_t815 _ _ hρ hr1) (fun i => volBallPos_t815 _ hρ)
      (fun i j => (hτm j).mono_measure (Measure.restrict_mono (hsubB i) le_rfl)) hm₁0 hτb
  have key := solution_slice_le_of_ae hv hw y hr ht hδ (by positivity) hae
  have hcard : Real.sqrt (Fintype.card ι) ≤ Real.sqrt ((16 * d + 1) ^ d) := by
    apply Real.sqrt_le_sqrt
    have h := Fintype.card_subtype_le
      (fun i : Fin d → Fin (16 * d + 1) => euclideanNorm (latticeCentre y ρ i - y) < 9 * ρ)
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h
    exact_mod_cast h
  refine ⟨key.1, key.2.trans ?_⟩
  calc Real.sqrt (Fintype.card ι) * m₁ ≤ Real.sqrt ((16 * d + 1) ^ d) * m₁ :=
        mul_le_mul_of_nonneg_right hcard hm₁0
    _ = _ := by
        rw [hm₁, hρdef]
        field_simp
        ring

end Solution

/-! ## `SolutionSliceBound` -/

/-- **Step 2 of the proof of (8.53)** (pp. 325–326), the hypothesis `SolutionSliceBound` of
`theorem_8_15_mixed_of_parts`: Theorem 8.7 with Remark 8.8 for a solution in `(0, ∞) × ℝ^d`, at the
exact time `t`, for `r' ∈ [X(y), √t]`, with the constant
`4 C₁ C₂ (CL + 1) √(6·4^d) √((16d+1)^d)` (`C₁`, `C₂` of Lemmas 8.1 and 8.2). -/
theorem solutionSliceBound : Theorem815Mixed.SolutionSliceBound := by
  intro d Λ CL ε hd hΛ hCL hε hε1
  obtain ⟨C₁, hC₁, h81⟩ := lemma_8_1_at (d := d) hΛ (by omega)
  obtain ⟨C₂, hC₂, h82⟩ := lemma_8_2_at d Λ
  have hL : 1 ≤ Real.sqrt ((16 * (d : ℝ) + 1) ^ d) :=
    Real.one_le_sqrt.2 (one_le_pow₀ (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]))
  refine ⟨4 * C₁ * C₂ * (CL + 1) * Real.sqrt (6 * 4 ^ d) * Real.sqrt ((16 * d + 1) ^ d),
    by positivity, ?_⟩
  intro a X v Dv hX1 hLip hv hw y t ht hXt r' hXr hr'
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hr0 : 0 < r' := lt_of_lt_of_le one_pos ((hX1 y).trans hXr)
  have hvS : MemLp v 2 (volume.restrict (Theorem815Mixed.sliceCylinder y t ε)) := by
    obtain ⟨u, hu1, -⟩ := exists_solution_cylinder hv y (2 * Real.sqrt t) (T₀ := t / 2)
      (T₁ := (1 + ε) * t) (by positivity) (by nlinarith) (subset_refl _)
    have hm := u.memL2.mono_measure
      (Measure.restrict_mono (prod_mono subset_rfl Ioo_subset_Icc_self) le_rfl)
    unfold Theorem815Mixed.sliceCylinder
    exact hm.ae_eq ((ae_restrict_iff' ((measurableSet_ball' y _).prod measurableSet_Ioo)).2
      (ae_of_all _ fun z hz => (hu1 z ⟨hz.1, Ioo_subset_Icc_self hz.2⟩).1))
  set S := scalarRms volume (Theorem815Mixed.sliceCylinder y t ε) v with hSdef
  have hS0 : 0 ≤ S := by rw [hSdef]; unfold scalarRms; positivity
  set K := 4 * C₁ * C₂ * Real.sqrt (6 * 4 ^ d) * S / Real.sqrt t with hKdef
  have hK : 0 ≤ K := by rw [hKdef]; positivity
  obtain ⟨hmem, hb⟩ : (∀ i, MemLp (fun y' => Dv (y', t) i) 2 (volume.restrict (ball y r'))) ∧
      vectorRms volume (ball y r') (fun y' => Dv (y', t)) ≤
        K * ((CL + 1) * Real.sqrt ((16 * d + 1) ^ d)) := by
    rcases le_or_gt r' (Real.sqrt t / 8) with h8 | h8
    · obtain ⟨h1, h2⟩ := solution_slice_small h81 h82 hC₁.le hC₂.le hCL.le hε hε1 hv hw hLip
        ht hr0 hXr h8 hvS
      refine ⟨h1, h2.trans ?_⟩
      calc 4 * C₁ * C₂ * CL * (Real.sqrt (6 * 4 ^ d) * S) / Real.sqrt t = K * CL := by
            rw [hKdef]; ring
        _ ≤ K * ((CL + 1) * Real.sqrt ((16 * d + 1) ^ d)) :=
            mul_le_mul_of_nonneg_left (by
              nlinarith [mul_le_mul_of_nonneg_left hL (by linarith : (0 : ℝ) ≤ CL + 1)]) hK
    · obtain ⟨h1, h2⟩ := solution_slice_large (by omega) h81 h82 hC₁.le hC₂.le hε hε1 hv hw ht
        h8.le hr' hvS
      refine ⟨h1, h2.trans ?_⟩
      calc Real.sqrt ((16 * d + 1) ^ d) * (4 * C₁ * C₂ * (Real.sqrt (6 * 4 ^ d) * S) /
            Real.sqrt t) = K * (1 * Real.sqrt ((16 * d + 1) ^ d)) := by rw [hKdef]; ring
        _ ≤ K * ((CL + 1) * Real.sqrt ((16 * d + 1) ^ d)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)) hK
  have hV0 : volume (Theorem815Mixed.sliceCylinder y t ε) ≠ 0 :=
    volume_cyl_ne_zero y (by positivity) (by nlinarith)
  have hc0 : (0 : ℝ) ≤ 4 * C₁ * C₂ * (CL + 1) * Real.sqrt (6 * 4 ^ d) *
      Real.sqrt ((16 * d + 1) ^ d) / Real.sqrt t := by positivity
  rw [setMeanLpNorm_eq_ofReal_vectorRms (volume_ball_pos y hr0).ne' hmem,
    spaceTimeMeanLpNorm_eq_ofReal_scalarRms hV0 hvS, ← hSdef, ← ENNReal.ofReal_mul hc0]
  refine ENNReal.ofReal_le_ofReal (hb.trans (le_of_eq ?_))
  rw [hKdef]
  ring

end SolutionSlice

end QSH
