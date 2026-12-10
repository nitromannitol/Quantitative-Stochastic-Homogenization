import QuantitativeStochasticHomogenization.Ch03.Sec03.RellichBall
import QuantitativeStochasticHomogenization.Ch03.Sec03.H1WeakLimit
import QuantitativeStochasticHomogenization.Ch03.Sec03.SolutionLimit
import QuantitativeStochasticHomogenization.Ch03.Sec03.Lemma39
import QuantitativeStochasticHomogenization.Ch03.Sec04.WeakDivergenceZero
import QuantitativeStochasticHomogenization.Ch03.Sec04.EuclideanSqNonneg

/-!
# The limit of Step 2 of the proof of (3.46) with the right-hand side of Lemma 3.9, by compactness

Armstrong–Kuusi–Mourrat, Section 3.3, proof of (3.46), Step 2 (AKM.txt 6120-6140), as used in the
proof of Lemma 3.9 (AKM.txt 6736-6744): the functions `v_n ∈ A[p](B_{r_n})`, `r_n = 2^n r₀`, are
bounded in `L²(B_{r_j})` for `n ≥ j`; by the Caccioppoli inequality (applied to differences, which
solve the equation without right-hand side) their gradients are bounded in `L²(B_{r_j})`; by
Rellich's theorem (`totallyBounded_range_toLp_ball`) and the weak compactness of `H¹`
(`exists_weakGradient_of_tendsto`) a subsequence converges strongly in `L²(B_{r_j})` for every `j`
to some `u ∈ A[p](B_R)` for every `R`. The diagonal extraction of the book is the sequential
compactness of the countable product `∏_j L²(B_{r_j})`.
-/

open MeasureTheory Filter Topology Set

noncomputable section

namespace QSH

variable {d : ℕ}

private theorem memLp_euclideanNorm_of_coord' {μ : Measure (Vec d)} {G : Vec d → Vec d}
    (hG : ∀ i, MemLp (fun x => G x i) 2 μ) : MemLp (fun x => euclideanNorm (G x)) 2 μ := by
  have hm : AEStronglyMeasurable (fun x => euclideanNorm (G x)) μ := by
    unfold euclideanNorm euclideanSq dot
    exact Real.continuous_sqrt.comp_aestronglyMeasurable
      (Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
        (hG i).aestronglyMeasurable.mul (hG i).aestronglyMeasurable)
  refine (memLp_two_iff_integrable_sq hm).2 ?_
  have hpt : (fun x => euclideanNorm (G x) ^ 2) = fun x => ∑ i, (G x i) ^ 2 := by
    funext x
    rw [euclideanNorm, Real.sq_sqrt (euclideanSq_nonneg _)]
    simp only [euclideanSq, dot, sq]
  rw [hpt]
  exact integrable_finsetSum _ fun i _ => (hG i).integrable_sq

/-- The `L²` norm of `|G|` on `U` is `|U|^{1/2}` times the normalized `L̲²` norm of `G`. -/
theorem eLpNorm_euclideanNorm_eq_vectorRms {U : Set (Vec d)} (hU0 : 0 < volume.real U)
    {G : Vec d → Vec d} (hG : ∀ i, MemLp (fun x => G x i) 2 (volume.restrict U)) :
    eLpNorm (fun x => euclideanNorm (G x)) 2 (volume.restrict U) =
      ENNReal.ofReal (Real.sqrt (volume.real U) * vectorRms volume U G) := by
  rw [eLpNorm_eq_ofReal_sqrt_mul_scalarRms hU0 (memLp_euclideanNorm_of_coord' hG)]
  have e : ∀ v : Vec d, euclideanNorm v ^ 2 = euclideanSq v := fun v =>
    Real.sq_sqrt (euclideanSq_nonneg v)
  unfold vectorRms scalarRms
  simp only [e]

/-- The Caccioppoli inequality for the difference of two elements of `A[p](B_r)` given with their
gradients: the difference solves the equation without right-hand side. -/
theorem vectorRms_grad_sub_le_of_source {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ Cc : ℝ, 0 < Cc ∧ ∀ (a : CoefficientField d Λ) (A : Mat d) (p : Vec d → ℝ) (r : ℝ), 0 < r →
      ∀ (v w : Vec d → ℝ) (g h : Vec d → Vec d),
      MemLp v 2 (volume.restrict (ball 0 r)) → MemLp w 2 (volume.restrict (ball 0 r)) →
      (∀ i, MemLp (fun x => g x i) 2 (volume.restrict (ball 0 r))) →
      (∀ i, MemLp (fun x => h x i) 2 (volume.restrict (ball 0 r))) →
      HasWeakGradient (ball 0 r) v g → HasWeakGradient (ball 0 r) w h →
      HasWeakDivergence (ball 0 r) (fun x => (a x).mulVec (g x) - A.mulVec (gradient p x))
        (fun _ => 0) →
      HasWeakDivergence (ball 0 r) (fun x => (a x).mulVec (h x) - A.mulVec (gradient p x))
        (fun _ => 0) →
      vectorRms volume (ball 0 (r / 2)) (fun x => g x - h x) ≤
        Cc * (r⁻¹ * scalarRms volume (ball 0 r) (fun x => v x - w x)) := by
  obtain ⟨Cc, hCc, hcacc⟩ := vectorRms_grad_sub_le (d := d) hΛ
  refine ⟨Cc, hCc, fun a A p r hr v w g h hv hw hg hh hvg hwh hdg hdh => ?_⟩
  have hdiff : HasWeakDivergence (ball 0 r) (fun x => (a x).mulVec (g x - h x)) (fun _ => 0) := by
    have h1 := hasWeakDivergence_add hdg (hasWeakDivergence_const_smul hdh (-1))
    convert h1 using 1
    · funext x
      rw [Matrix.mulVec_sub]
      ext i
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · funext x; simp
  have h0g : HasWeakGradient (ball (0 : Vec d) r) (fun _ => (0 : ℝ)) (fun _ => 0) := fun j =>
    hasWeakPartialDerivative_zero (ball 0 r) j
  have h0d : HasWeakDivergence (ball (0 : Vec d) r) (fun x => (a x).mulVec ((fun _ => 0) x))
      (fun _ => 0) := by
    simpa only [Matrix.mulVec_zero] using hasWeakDivergence_zero (ball (0 : Vec d) r)
  have hb := hcacc a r hr (fun x => v x - w x) (fun _ => 0) (fun x => g x - h x) (fun _ => 0)
    (hv.sub hw) MemLp.zero (fun i => (hg i).sub (hh i)) (fun _ => MemLp.zero)
    (hasWeakGradient_sub hvg hwh) h0g hdiff h0d
  simpa only [sub_zero] using hb

theorem IsSourceSolutionBall.mono {Λ : ℝ} {a : CoefficientField d Λ} {A : Mat d}
    {p : Vec d → ℝ} {r R : ℝ} {u : Vec d → ℝ} (hu : IsSourceSolutionBall a A p R u)
    (hrR : r ≤ R) : IsSourceSolutionBall a A p r u := by
  obtain ⟨hL2, g, hg, hgrad, hdiv⟩ := hu
  have hsub := ball_zero_subset_ball_zero (d := d) hrR
  exact ⟨hL2.mono_measure (Measure.restrict_mono hsub le_rfl), g,
    fun i => (hg i).mono_measure (Measure.restrict_mono hsub le_rfl), hgrad.mono hsub,
    hdiv.mono' hsub⟩

/-- The equation `-∇·(a∇v - ā∇p) = 0` passes to weak limits of the gradients. -/
theorem hasWeakDivergence_source_of_weak_limit {Λ : ℝ} (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ)
    (A : Mat d) {p : Vec d → ℝ} (hp : Continuous (gradient p)) {U : Set (Vec d)}
    (hUm : MeasurableSet U) (hUf : volume U ≠ ⊤) {g : ℕ → Vec d → Vec d} {G : Vec d → Vec d}
    (hg : ∀ n i, MemLp (fun x => g n x i) 2 (volume.restrict U))
    (hG : ∀ i, MemLp (fun x => G x i) 2 (volume.restrict U))
    (hdiv : ∀ n, HasWeakDivergence U (fun x => (a x).mulVec (g n x) - A.mulVec (gradient p x))
      (fun _ => 0))
    (hweak : ∀ i (H : Vec d → ℝ), MemLp H 2 (volume.restrict U) →
      Tendsto (fun n => ∫ x in U, g n x i * H x) atTop (𝓝 (∫ x in U, G x i * H x))) :
    HasWeakDivergence U (fun x => (a x).mulVec (G x) - A.mulVec (gradient p x)) (fun _ => 0) := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUf
  have hΛ0 : (0 : ℝ) ≤ Λ := by linarith
  have hAp : Continuous fun x => A.mulVec (gradient p x) := continuous_const.matrix_mulVec hp
  refine ⟨fun i => ?_, locallyIntegrableOn_zero, fun φ hφ => ?_⟩
  · have h1 : LocallyIntegrableOn (fun x => ((a x).mulVec (G x)) i) U volume :=
      IntegrableOn.locallyIntegrableOn
        ((memLp_coefficient_mulVec_apply_of_coord hΛ0 a hG i).integrable one_le_two)
    have h2 : LocallyIntegrableOn (fun x => (A.mulVec (gradient p x)) i) U volume :=
      ((continuous_apply i).comp hAp).continuousOn.locallyIntegrableOn hUm
    exact h1.sub h2
  simp only [zero_mul, integral_zero, neg_zero]
  have hdφc : ∀ i, Continuous (coordinateDerivative i φ) := fun i =>
    continuous_coordinateDerivative (hφ.1.of_le (by exact_mod_cast le_top)) i
  choose M hM using fun i => (hdφc i).bounded_above_of_compact_support
    (hasCompactSupport_coordinateDerivative hφ.2.1 i)
  have hψm : ∀ k, AEStronglyMeasurable (fun x => ∑ i, a x i k * coordinateDerivative i φ x)
      (volume.restrict U) := fun k =>
    Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
      ((a.locally_integrable i k).aestronglyMeasurable.restrict).mul
        (hdφc i).aestronglyMeasurable
  have hψb : ∀ k x, ‖∑ i, a x i k * coordinateDerivative i φ x‖ ≤ ∑ i, Λ * M i := fun k x => by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul (abs_coefficient_entry_le a x i k) (hM i x) (norm_nonneg _) hΛ0
  have hψ2 : ∀ k, MemLp (fun x => ∑ i, a x i k * coordinateDerivative i φ x) 2
      (volume.restrict U) := fun k =>
    MemLp.of_bound (hψm k) _ (Eventually.of_forall (hψb k))
  have hint : ∀ (h : Vec d → Vec d), (∀ k, MemLp (fun x => h x k) 2 (volume.restrict U)) →
      ∀ k, Integrable (fun x => h x k * ∑ i, a x i k * coordinateDerivative i φ x)
        (volume.restrict U) := fun h hh k =>
    Integrable.mono' (((hh k).integrable one_le_two).norm.mul_const (∑ i, Λ * M i))
      ((hh k).aestronglyMeasurable.mul (hψm k)) (Eventually.of_forall fun x => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hψb k x) (norm_nonneg _))
  have hc : Integrable (fun x => dot (A.mulVec (gradient p x)) (gradient φ x))
      (volume.restrict U) := by
    have e : (fun x => dot (A.mulVec (gradient p x)) (gradient φ x)) =
        fun x => ∑ i, (A.mulVec (gradient p x)) i * coordinateDerivative i φ x := by
      funext x
      simp only [dot, gradient]
    rw [e]
    refine (integrable_finsetSum _ fun i _ => ?_).restrict
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact ((continuous_apply i).comp hAp).mul (hdφc i)
    · exact (hasCompactSupport_coordinateDerivative hφ.2.1 i).mul_left
  set c := ∫ x in U, dot (A.mulVec (gradient p x)) (gradient φ x) with hcdef
  have hsplit : ∀ (h : Vec d → Vec d), (∀ k, MemLp (fun x => h x k) 2 (volume.restrict U)) →
      ∫ x in U, dot ((a x).mulVec (h x) - A.mulVec (gradient p x)) (gradient φ x) =
        (∑ k, ∫ x in U, h x k * ∑ i, a x i k * coordinateDerivative i φ x) - c := by
    intro h hh
    have e : (fun x => dot ((a x).mulVec (h x) - A.mulVec (gradient p x)) (gradient φ x)) =
        fun x => ∑ k, h x k * ∑ i, a x i k * coordinateDerivative i φ x -
          dot (A.mulVec (gradient p x)) (gradient φ x) := by
      funext x
      rw [← dot_mulVec_gradient_eq a h φ x]
      simp only [dot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    rw [e, integral_sub (integrable_finsetSum _ fun k _ => hint h hh k) hc,
      integral_finsetSum _ fun k _ => hint h hh k]
  have hzero : ∀ n, (∑ k, ∫ x in U, g n x k *
      ∑ i, a x i k * coordinateDerivative i φ x) - c = 0 := fun n => by
    rw [← hsplit _ (hg n)]
    have h := (hdiv n).2.2 φ hφ
    simpa only [zero_mul, integral_zero, neg_zero] using h
  have hlimk : ∀ k, Tendsto (fun n => ∫ x in U, g n x k *
      ∑ i, a x i k * coordinateDerivative i φ x) atTop
      (𝓝 (∫ x in U, G x k * ∑ i, a x i k * coordinateDerivative i φ x)) := fun k =>
    hweak k _ (hψ2 k)
  have hsum := (tendsto_finsetSum (Finset.univ : Finset (Fin d)) fun k _ => hlimk k).sub_const c
  have h0 := tendsto_nhds_unique hsum (tendsto_const_nhds.congr fun n => (hzero n).symm)
  rw [hsplit G hG]
  exact h0

/-- Transfer of a statement about the restriction to `B_{r_{j+1}/2}` to `B_{r_j}`. -/
theorem ball_two_pow_succ_div_two (j : ℕ) (r₀ : ℝ) :
    ball (0 : Vec d) (2 ^ (j + 1) * r₀ / 2) = ball 0 (2 ^ j * r₀) := by
  congr 1
  rw [pow_succ]
  ring

/-- Limits in `L²(B_{2^j r₀})` of one sequence, for every `j`, agree a.e. on the smaller balls. -/
theorem ae_eq_of_tendsto_dyadic {r₀ : ℝ} (hr₀ : 0 < r₀) {w F : ℕ → Vec d → ℝ}
    (hw : ∀ j k, j ≤ k → MemLp (w k) 2 (volume.restrict (ball (0 : Vec d) (2 ^ j * r₀))))
    (hF : ∀ j, MemLp (F j) 2 (volume.restrict (ball (0 : Vec d) (2 ^ j * r₀))))
    (hconv : ∀ j, Tendsto (fun k => eLpNorm (fun x => w k x - F j x) 2
      (volume.restrict (ball (0 : Vec d) (2 ^ j * r₀)))) atTop (𝓝 0)) :
    ∀ m J, m ≤ J → ∀ᵐ x ∂volume, x ∈ ball (0 : Vec d) (2 ^ m * r₀) → F m x = F J x := by
  have hres : ∀ m n : ℕ, m ≤ n → volume.restrict (ball (0 : Vec d) (2 ^ m * r₀)) ≤
      volume.restrict (ball 0 (2 ^ n * r₀)) := fun m n h => by
    refine Measure.restrict_mono (ball_zero_subset_ball_zero ?_) le_rfl
    have : (2 : ℝ) ^ m ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) h
    nlinarith
  intro m J hmJ
  set μm := volume.restrict (ball (0 : Vec d) (2 ^ m * r₀))
  have hFJm : MemLp (F J) 2 μm := (hF J).mono_measure (hres m J hmJ)
  have hlimJ : Tendsto (fun k => eLpNorm (fun x => w k x - F J x) 2 μm) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hconv J)
      (fun _ => zero_le) fun k => eLpNorm_mono_measure _ (hres m J hmJ)
  have hzero : eLpNorm (fun x => F m x - F J x) 2 μm = 0 := by
    have h := (hconv m).add hlimJ
    rw [add_zero] at h
    refine le_antisymm (ge_of_tendsto h ?_) zero_le
    filter_upwards [eventually_ge_atTop m] with k hk
    have hvk : MemLp (w k) 2 μm := hw m k hk
    have e : (fun x => F m x - F J x) =
        fun x => (w k x - F J x) - (w k x - F m x) := by
      funext x; ring
    rw [e, add_comm]
    exact eLpNorm_sub_le (f := fun x => w k x - F J x) (g := fun x => w k x - F m x)
      (by norm_num)
  have hae := (eLpNorm_eq_zero_iff two_ne_zero).1 hzero
  filter_upwards [(ae_restrict_iff' (measurableSet_ball (0 : Vec d) (2 ^ m * r₀))).1 hae]
    with x hx hxm
  exact sub_eq_zero.1 (hx hxm)

/-- **The gradient bound of Step 2**: for `v_n ∈ A[p](B_{2^n r₀})` bounded in `L̲²(B_{2^j r₀})` by
`B_j` for `n ≥ j`, the Caccioppoli inequality for `v_n - v_{j+1}` (which solve the equation without
right-hand side) bounds the gradients in `L²(B_{2^j r₀})` for `n ≥ j + 1`. -/
theorem exists_gradient_bound_of_source {Λ : ℝ} (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ)
    (A : Mat d) {p : Vec d → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (v : ℕ → Vec d → ℝ) (g : ℕ → Vec d → Vec d)
    (hv : ∀ n, MemLp (v n) 2 (volume.restrict (ball 0 (2 ^ n * r₀))) ∧
      (∀ i, MemLp (fun x => g n x i) 2 (volume.restrict (ball 0 (2 ^ n * r₀)))) ∧
      HasWeakGradient (ball 0 (2 ^ n * r₀)) (v n) (g n) ∧
      HasWeakDivergence (ball 0 (2 ^ n * r₀))
        (fun x => (a x).mulVec (g n x) - A.mulVec (gradient p x)) (fun _ => 0))
    (B : ℕ → ℝ) (hB : ∀ j n, j ≤ n → scalarRms volume (ball 0 (2 ^ j * r₀)) (v n) ≤ B j) :
    ∃ Mg : ℕ → ℝ, ∀ j n, j + 1 ≤ n → eLpNorm (fun x => euclideanNorm (g n x)) 2
      (volume.restrict (ball (0 : Vec d) (2 ^ j * r₀))) ≤ ENNReal.ofReal (Mg j) := by
  obtain ⟨Cc, hCc, hcacc⟩ := vectorRms_grad_sub_le_of_source (d := d) hΛ
  have hρ : ∀ j : ℕ, 0 < (2 : ℝ) ^ j * r₀ := fun j => by positivity
  have hρmono : ∀ m n : ℕ, m ≤ n → (2 : ℝ) ^ m * r₀ ≤ 2 ^ n * r₀ := fun m n h => by
    have : (2 : ℝ) ^ m ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) h
    nlinarith
  have hsub : ∀ m n : ℕ, m ≤ n → ball (0 : Vec d) (2 ^ m * r₀) ⊆ ball 0 (2 ^ n * r₀) :=
    fun m n h => ball_zero_subset_ball_zero (hρmono m n h)
  have hres : ∀ m n : ℕ, m ≤ n → volume.restrict (ball (0 : Vec d) (2 ^ m * r₀)) ≤
      volume.restrict (ball 0 (2 ^ n * r₀)) := fun m n h =>
    Measure.restrict_mono (hsub m n h) le_rfl
  have hV : ∀ j : ℕ, 0 < volume.real (ball (0 : Vec d) (2 ^ j * r₀)) := fun j =>
    volume_real_ball_pos 0 (hρ j)
  have hρ2 : ∀ j : ℕ, (2 : ℝ) ^ (j + 1) * r₀ / 2 = 2 ^ j * r₀ := fun j => by
    rw [pow_succ]; ring
  have hgj : ∀ j n, j ≤ n → ∀ i,
      MemLp (fun x => g n x i) 2 (volume.restrict (ball (0 : Vec d) (2 ^ j * r₀))) :=
    fun j n h i => ((hv n).2.1 i).mono_measure (hres j n h)
  -- the bound of the gradients in `L²(B_{r_j})` (Caccioppoli for `v_n - v_{j+1}`)
  obtain ⟨Mg, hMg⟩ : ∃ Mg : ℕ → ℝ, ∀ j, Mg j =
      Real.sqrt (volume.real (ball (0 : Vec d) (2 ^ j * r₀))) *
        (Cc * (((2 : ℝ) ^ (j + 1) * r₀)⁻¹ * (B (j + 1) + B (j + 1)))) +
      (eLpNorm (fun x => euclideanNorm (g (j + 1) x)) 2
        (volume.restrict (ball (0 : Vec d) (2 ^ j * r₀)))).toReal := ⟨_, fun _ => rfl⟩
  have hgM : ∀ j n, j + 1 ≤ n → eLpNorm (fun x => euclideanNorm (g n x)) 2
      (volume.restrict (ball (0 : Vec d) (2 ^ j * r₀))) ≤ ENNReal.ofReal (Mg j) := by
    intro j n hjn
    set μ := volume.restrict (ball (0 : Vec d) (2 ^ j * r₀))
    have hc := hcacc a A p _ (hρ (j + 1)) (v n) (v (j + 1)) (g n) (g (j + 1))
      ((hv n).1.mono_measure (hres _ _ hjn)) (hv (j + 1)).1
      (fun i => ((hv n).2.1 i).mono_measure (hres _ _ hjn)) (hv (j + 1)).2.1
      ((hv n).2.2.1.mono (hsub _ _ hjn)) (hv (j + 1)).2.2.1
      ((hv n).2.2.2.mono' (hsub _ _ hjn)) (hv (j + 1)).2.2.2
    rw [hρ2] at hc
    have hs : scalarRms volume (ball 0 (2 ^ (j + 1) * r₀)) (fun x => v n x - v (j + 1) x) ≤
        B (j + 1) + B (j + 1) :=
      (scalarRms_sub_le ((hv n).1.mono_measure (hres _ _ hjn)) (hv (j + 1)).1).trans
        (add_le_add (hB _ _ hjn) (hB _ _ le_rfl))
    have hc' : vectorRms volume (ball 0 (2 ^ j * r₀)) (fun x => g n x - g (j + 1) x) ≤
        Cc * (((2 : ℝ) ^ (j + 1) * r₀)⁻¹ * (B (j + 1) + B (j + 1))) := by
      refine hc.trans ?_
      gcongr
    have hdiffm : ∀ i, MemLp (fun x => (g n x - g (j + 1) x) i) 2 μ := fun i =>
      (hgj j n (by omega) i).sub (hgj j (j + 1) (by omega) i)
    have h1 : eLpNorm (fun x => euclideanNorm (g n x - g (j + 1) x)) 2 μ ≤
        ENNReal.ofReal (Real.sqrt (volume.real (ball (0 : Vec d) (2 ^ j * r₀))) *
          (Cc * (((2 : ℝ) ^ (j + 1) * r₀)⁻¹ * (B (j + 1) + B (j + 1))))) := by
      rw [eLpNorm_euclideanNorm_eq_vectorRms (hV j) hdiffm]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hc' (Real.sqrt_nonneg _))
    have hm1 := memLp_euclideanNorm_of_coord' (μ := μ) hdiffm
    have hm2 := memLp_euclideanNorm_of_coord' (μ := μ) (hgj j (j + 1) (by omega))
    have hpt : ∀ x, ‖euclideanNorm (g n x)‖ ≤
        ‖euclideanNorm (g n x - g (j + 1) x) + euclideanNorm (g (j + 1) x)‖ := fun x => by
      have hn : ∀ w : Vec d, 0 ≤ euclideanNorm w := fun w => Real.sqrt_nonneg _
      rw [Real.norm_of_nonneg (hn _), Real.norm_of_nonneg (add_nonneg (hn _) (hn _))]
      have h := euclideanNorm_add_le (g n x - g (j + 1) x) (g (j + 1) x)
      rwa [sub_add_cancel] at h
    calc eLpNorm (fun x => euclideanNorm (g n x)) 2 μ
        ≤ eLpNorm (fun x => euclideanNorm (g n x - g (j + 1) x) +
            euclideanNorm (g (j + 1) x)) 2 μ :=
          eLpNorm_mono (memLp_euclideanNorm_of_coord' (μ := μ)
            (hgj j n (by omega))).aestronglyMeasurable hpt
      _ ≤ eLpNorm (fun x => euclideanNorm (g n x - g (j + 1) x)) 2 μ +
            eLpNorm (fun x => euclideanNorm (g (j + 1) x)) 2 μ :=
          eLpNorm_add_le (by norm_num)
      _ ≤ ENNReal.ofReal (Real.sqrt (volume.real (ball (0 : Vec d) (2 ^ j * r₀))) *
            (Cc * (((2 : ℝ) ^ (j + 1) * r₀)⁻¹ * (B (j + 1) + B (j + 1))))) +
          ENNReal.ofReal (eLpNorm (fun x => euclideanNorm (g (j + 1) x)) 2 μ).toReal := by
          rw [ENNReal.ofReal_toReal hm2.eLpNorm_ne_top]
          exact add_le_add h1 le_rfl
      _ = ENNReal.ofReal (Mg j) := by
          have hBj : 0 ≤ B (j + 1) := (scalarRms_nonneg _ _).trans (hB _ _ le_rfl)
          rw [hMg j, ENNReal.ofReal_add (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hCc.le
            (mul_nonneg (inv_nonneg.2 (hρ (j + 1)).le) (add_nonneg hBj hBj))))
            ENNReal.toReal_nonneg]
  exact ⟨Mg, hgM⟩

/-- **The limit of Step 2 with a right-hand side, by compactness**: if `v_n ∈ A[p](B_{2^n r₀})`
with gradient `g_n`, `∇p` is continuous, and `‖v_n‖_{L̲²(B_{2^j r₀})} ≤ B_j` for `j ≤ n`, then a
subsequence `v_{φ(k)}` converges in `L̲²(B_{2^j r₀})` for every `j` to some `u ∈ A[p](B_R)` for every
`R > 0`. -/
theorem solution_limit_source_compact {Λ : ℝ} (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ)
    (A : Mat d) {p : Vec d → ℝ} (hp : Continuous (gradient p)) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (v : ℕ → Vec d → ℝ) (g : ℕ → Vec d → Vec d)
    (hv : ∀ n, MemLp (v n) 2 (volume.restrict (ball 0 (2 ^ n * r₀))) ∧
      (∀ i, MemLp (fun x => g n x i) 2 (volume.restrict (ball 0 (2 ^ n * r₀)))) ∧
      HasWeakGradient (ball 0 (2 ^ n * r₀)) (v n) (g n) ∧
      HasWeakDivergence (ball 0 (2 ^ n * r₀))
        (fun x => (a x).mulVec (g n x) - A.mulVec (gradient p x)) (fun _ => 0))
    (B : ℕ → ℝ) (hB : ∀ j n, j ≤ n → scalarRms volume (ball 0 (2 ^ j * r₀)) (v n) ≤ B j) :
    ∃ u : Vec d → ℝ, (∀ R : ℝ, 0 < R → IsSourceSolutionBall a A p R u) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ j, Tendsto (fun k => scalarRms volume (ball 0 (2 ^ j * r₀))
        (fun x => v (φ k) x - u x)) atTop (𝓝 0) := by
  have hρ : ∀ j : ℕ, 0 < (2 : ℝ) ^ j * r₀ := fun j => by positivity
  have hρmono : ∀ m n : ℕ, m ≤ n → (2 : ℝ) ^ m * r₀ ≤ 2 ^ n * r₀ := fun m n h => by
    have : (2 : ℝ) ^ m ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) h
    nlinarith
  have hsub : ∀ m n : ℕ, m ≤ n → ball (0 : Vec d) (2 ^ m * r₀) ⊆ ball 0 (2 ^ n * r₀) :=
    fun m n h => ball_zero_subset_ball_zero (hρmono m n h)
  have hres : ∀ m n : ℕ, m ≤ n → volume.restrict (ball (0 : Vec d) (2 ^ m * r₀)) ≤
      volume.restrict (ball 0 (2 ^ n * r₀)) := fun m n h =>
    Measure.restrict_mono (hsub m n h) le_rfl
  have hV : ∀ j : ℕ, 0 < volume.real (ball (0 : Vec d) (2 ^ j * r₀)) := fun j =>
    volume_real_ball_pos 0 (hρ j)
  have hρ2 : ∀ j : ℕ, (2 : ℝ) ^ (j + 1) * r₀ / 2 = 2 ^ j * r₀ := fun j => by
    rw [pow_succ]; ring
  -- the values on `B_{r_j}` and `B_{r_j}` restrictions of `v n`, `g n`, `n ≥ j`
  have hvj : ∀ j n, j ≤ n → MemLp (v n) 2 (volume.restrict (ball (0 : Vec d) (2 ^ j * r₀))) :=
    fun j n h => (hv n).1.mono_measure (hres j n h)
  have hgj : ∀ j n, j ≤ n → ∀ i,
      MemLp (fun x => g n x i) 2 (volume.restrict (ball (0 : Vec d) (2 ^ j * r₀))) :=
    fun j n h i => ((hv n).2.1 i).mono_measure (hres j n h)
  -- the bound of the values in `L²(B_{r_j})`
  have hvM : ∀ j n, j ≤ n → eLpNorm (v n) 2 (volume.restrict (ball (0 : Vec d) (2 ^ j * r₀))) ≤
      ENNReal.ofReal (Real.sqrt (volume.real (ball (0 : Vec d) (2 ^ j * r₀))) * B j) :=
    fun j n h => by
      rw [eLpNorm_eq_ofReal_sqrt_mul_scalarRms (hV j) (hvj j n h)]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (hB j n h) (Real.sqrt_nonneg _))
  -- the bound of the gradients in `L²(B_{r_j})` (Caccioppoli for `v_n - v_{j+1}`)
  obtain ⟨Mg, hgM⟩ := exists_gradient_bound_of_source hΛ a A hr₀ v g hv B hB
  -- the sequences in `L²(B_{r_{j+1}/2})`
  have hf : ∀ j n, MemLp (v (max n (j + 2))) 2
      (volume.restrict (ball (0 : Vec d) (2 ^ (j + 1) * r₀ / 2))) := fun j n => by
    rw [hρ2]; exact hvj j _ (by omega)
  have hfR : ∀ j n, MemLp (v (max n (j + 2))) 2
      (volume.restrict (ball (0 : Vec d) (2 ^ (j + 1) * r₀))) := fun j n => hvj _ _ (by omega)
  have hgR : ∀ j n, HasWeakGradient (ball (0 : Vec d) (2 ^ (j + 1) * r₀)) (v (max n (j + 2)))
      (g (max n (j + 2))) := fun j n => (hv _).2.2.1.mono (hsub _ _ (by omega))
  set Mx : ℕ → ℝ := fun j => max (Real.sqrt (volume.real (ball (0 : Vec d) (2 ^ j * r₀))) * B j)
    (Mg (j + 1)) with hMx
  have hfM : ∀ j n, eLpNorm (v (max n (j + 2))) 2
      (volume.restrict (ball (0 : Vec d) (2 ^ (j + 1) * r₀ / 2))) ≤ ENNReal.ofReal (Mx j) :=
    fun j n => by
      rw [hρ2]
      exact (hvM j _ (by omega)).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hgM' : ∀ j n, eLpNorm (fun x => euclideanNorm (g (max n (j + 2)) x)) 2
      (volume.restrict (ball (0 : Vec d) (2 ^ (j + 1) * r₀))) ≤ ENNReal.ofReal (Mx j) :=
    fun j n => (hgM (j + 1) _ (by omega)).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  have htb : ∀ j, TotallyBounded (Set.range fun n => (hf j n).toLp (v (max n (j + 2)))) :=
    fun j => totallyBounded_range_toLp_ball (hρ (j + 1)) (hf j) (hfR j) (hgR j) (hfM j) (hgM' j)
  -- sequential compactness of the product
  set X : ℕ → ((j : ℕ) → Lp ℝ 2 (volume.restrict (ball (0 : Vec d) (2 ^ (j + 1) * r₀ / 2)))) :=
    fun n j => (hf j n).toLp (v (max n (j + 2))) with hX
  have hK : IsCompact (Set.pi Set.univ fun j => closure (Set.range fun n => X n j)) :=
    isCompact_univ_pi fun j => (htb j).closure.isCompact_of_isClosed isClosed_closure
  obtain ⟨L, -, φ, hφ, hL⟩ := hK.tendsto_subseq (x := X)
    (fun n => Set.mem_univ_pi.2 fun j => subset_closure ⟨n, rfl⟩)
  have hLj := tendsto_pi_nhds.1 hL
  -- the limits as functions, with their properties on `B_{r_j}`
  obtain ⟨F, hF⟩ : ∃ F : ℕ → Vec d → ℝ, ∀ j, F j = ⇑(L j) := ⟨fun j => ⇑(L j), fun _ => rfl⟩
  have hFmem : ∀ j, MemLp (F j) 2 (volume.restrict (ball (0 : Vec d) (2 ^ j * r₀))) := by
    intro j
    have h : ∀ f : Vec d → ℝ, MemLp f 2 (volume.restrict (ball (0 : Vec d) (2 ^ (j + 1) * r₀ / 2)))
        → MemLp f 2 (volume.restrict (ball (0 : Vec d) (2 ^ j * r₀))) := fun f hf => by
      rwa [hρ2] at hf
    rw [hF j]
    exact h _ (Lp.memLp (L j))
  have hconvF : ∀ j, Tendsto (fun k => eLpNorm (fun x => v (φ k) x - F j x) 2
      (volume.restrict (ball (0 : Vec d) (2 ^ j * r₀)))) atTop (𝓝 0) := by
    intro j
    have hnorm : ∀ k, ‖X (φ k) j - L j‖ = (eLpNorm (fun x => v (max (φ k) (j + 2)) x - F j x) 2
        (volume.restrict (ball (0 : Vec d) (2 ^ (j + 1) * r₀ / 2)))).toReal := fun k => by
      rw [Lp.norm_def, hF j]
      congr 1
      refine eLpNorm_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (X (φ k) j) (L j), (hf j (φ k)).coeFn_toLp] with x h1 h2
      rw [h1, Pi.sub_apply]
      simp only [hX]
      rw [h2]
    have h1 : Tendsto (fun k => ‖X (φ k) j - L j‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.1 (hLj j)
    have hfin : ∀ k, eLpNorm (fun x => v (max (φ k) (j + 2)) x - F j x) 2
        (volume.restrict (ball (0 : Vec d) (2 ^ (j + 1) * r₀ / 2))) ≠ ⊤ := fun k => by
      have hFm : MemLp (F j) 2 (volume.restrict (ball (0 : Vec d) (2 ^ (j + 1) * r₀ / 2))) := by
        rw [hF j]; exact Lp.memLp (L j)
      exact ((hf j (φ k)).sub hFm).eLpNorm_ne_top
    have h2 : Tendsto (fun k => eLpNorm (fun x => v (max (φ k) (j + 2)) x - F j x) 2
        (volume.restrict (ball (0 : Vec d) (2 ^ (j + 1) * r₀ / 2)))) atTop (𝓝 0) := by
      have h3 := (ENNReal.continuous_ofReal.tendsto 0).comp h1
      rw [ENNReal.ofReal_zero] at h3
      refine h3.congr fun k => ?_
      simp only [Function.comp_apply]
      rw [hnorm k, ENNReal.ofReal_toReal (hfin k)]
    rw [hρ2] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop (j + 2)] with k hk
    rw [max_eq_left (hk.trans (hφ.id_le k))]
  -- the limits agree on the smaller balls
  have hcons := ae_eq_of_tendsto_dyadic hr₀ (w := fun k => v (φ k))
    (fun j k h => hvj j (φ k) (h.trans (hφ.id_le k))) hFmem hconvF
  -- the limit `u`
  have hex : ∀ x : Vec d, ∃ j : ℕ, x ∈ ball (0 : Vec d) (2 ^ j * r₀) := fun x => by
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (euclideanNorm (x - 0) / r₀)
      (one_lt_two : (1 : ℝ) < 2)
    refine ⟨j, ?_⟩
    show euclideanNorm (x - 0) < 2 ^ j * r₀
    rwa [div_lt_iff₀ hr₀] at hj
  classical
  obtain ⟨u, hu⟩ : ∃ u : Vec d → ℝ, u = fun x => F (Nat.find (hex x)) x := ⟨_, rfl⟩
  have huF : ∀ J, u =ᵐ[volume.restrict (ball (0 : Vec d) (2 ^ J * r₀))] F J := by
    intro J
    have hall : ∀ᵐ x ∂volume, ∀ m, m ≤ J → x ∈ ball (0 : Vec d) (2 ^ m * r₀) →
        F m x = F J x :=
      ae_all_iff.2 fun m => by
        by_cases hm : m ≤ J
        · filter_upwards [hcons m J hm] with x hx _ h
          exact hx h
        · exact Eventually.of_forall fun x h => absurd h hm
    refine (ae_restrict_iff' (measurableSet_ball (0 : Vec d) (2 ^ J * r₀))).2 ?_
    filter_upwards [hall] with x hx hxJ
    rw [hu]
    exact hx _ (Nat.find_min' (hex x) hxJ) (Nat.find_spec (hex x))
  have humem : ∀ J, MemLp u 2 (volume.restrict (ball (0 : Vec d) (2 ^ J * r₀))) := fun J =>
    (hFmem J).ae_eq (huF J).symm
  have hconvu : ∀ J, Tendsto (fun k => eLpNorm (fun x => v (φ k) x - u x) 2
      (volume.restrict (ball (0 : Vec d) (2 ^ J * r₀)))) atTop (𝓝 0) := fun J =>
    (hconvF J).congr fun k => eLpNorm_congr_ae (by
      filter_upwards [huF J] with x hx
      rw [hx])
  -- `u ∈ A[p](B_{r_J})`
  have hsolJ : ∀ J, IsSourceSolutionBall a A p (2 ^ J * r₀) u := by
    intro J
    have hk : ∀ k, J + 1 ≤ φ (k + (J + 1)) := fun k =>
      (by omega : J + 1 ≤ k + (J + 1)).trans (hφ.id_le _)
    have hgi : ∀ k i, eLpNorm (fun x => g (φ (k + (J + 1))) x i) 2
        (volume.restrict (ball (0 : Vec d) (2 ^ J * r₀))) ≤ ENNReal.ofReal (Mg J) := by
      intro k i
      refine (eLpNorm_mono (hgj J _ (by have := hk k; omega) i).aestronglyMeasurable
        fun x => ?_).trans (hgM J _ (hk k))
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (show 0 ≤ euclideanNorm (g (φ (k + (J + 1))) x)
        from Real.sqrt_nonneg _)]
      exact abs_apply_le_euclideanNorm' _ _
    obtain ⟨G, hGm, hGg, hGw⟩ := exists_weakGradient_of_tendsto
      (isOpen_ball (0 : Vec d) (2 ^ J * r₀))
      (f := fun k => v (φ (k + (J + 1)))) (g := fun k => g (φ (k + (J + 1)))) (F := u)
      (fun k => hvj J _ (by have := hk k; omega)) (humem J)
      (fun k => (hv _).2.2.1.mono (hsub J (φ (k + (J + 1))) (by have := hk k; omega)))
      (fun k i => hgj J _ (by have := hk k; omega) i) hgi
      ((tendsto_add_atTop_iff_nat (J + 1)).2 (hconvu J))
    refine ⟨humem J, G, hGm, hGg, ?_⟩
    exact hasWeakDivergence_source_of_weak_limit hΛ a A hp
      (measurableSet_ball (0 : Vec d) (2 ^ J * r₀)) (volume_ball_ne_top' 0 _)
      (fun k i => hgj J _ (by have := hk k; omega) i) hGm
      (fun k => (hv _).2.2.2.mono' (hsub J (φ (k + (J + 1))) (by have := hk k; omega))) hGw
  refine ⟨u, fun R hR => ?_, φ, hφ, fun j => ?_⟩
  · obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (R / r₀) (one_lt_two : (1 : ℝ) < 2)
    have hRJ : R ≤ 2 ^ J * r₀ := by rw [div_lt_iff₀ hr₀] at hJ; linarith
    exact (hsolJ J).mono hRJ
  · have hs0 := Real.sqrt_pos.2 (hV j)
    have h := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hconvu j)).div_const
      (Real.sqrt (volume.real (ball (0 : Vec d) (2 ^ j * r₀))))
    rw [ENNReal.toReal_zero, zero_div] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop j] with k hk
    simp only [Function.comp_apply]
    rw [eLpNorm_eq_ofReal_sqrt_mul_scalarRms (f := fun x => v (φ k) x - u x) (hV j)
      ((hvj j (φ k) (hk.trans (hφ.id_le k))).sub (humem j)),
      ENNReal.toReal_ofReal (mul_nonneg (Real.sqrt_nonneg _) (scalarRms_nonneg _ _))]
    field_simp

end QSH

