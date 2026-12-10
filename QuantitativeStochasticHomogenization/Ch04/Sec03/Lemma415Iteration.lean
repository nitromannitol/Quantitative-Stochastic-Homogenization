import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma415Regularity
import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma415Energy
import QuantitativeStochasticHomogenization.Ch01.Sec05.Theorem117
import QuantitativeStochasticHomogenization.Ch04.Sec04.HighContrastBallExcess

/-!
# Step 2 of the proof of Lemma 4.15: the iteration (4.52)–(4.53) and the Gaussian summation

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 4.3, Step 2 of the proof of Lemma 4.15, after (4.50). The statements are deterministic, with
abstract inputs: a locally square-integrable field `G` (standing for `∇w`, `w = v ∗ Φ_r`), a centre
`z`, a scale `T > 0`, a function `E` (`E(t)` stands for
`⨍_{B_t(z)} ‖∇v‖²_{L²(Φ_{x,r})} H_r(x)² dx`),
and, for every `t ≥ T`, an `ā`-harmonic `h_t` in `B_t(z)` with gradient `g_t` and
`‖G - g_t‖²_{L̲²(B_t(z))} ≤ C₀ E(t)` (the normalized form of (4.50)). The minimizing slope of
`inf_ξ ‖G - ξ‖_{L̲²(B_t(z))}` is the mean `(G)_{B_t(z)}` (`vectorMean`).

* `oscillation_step`: (4.50) and (4.51) (`gradient_regularity_homogenized`) give, with
  `a(t) = ‖G - (G)_{B_t}‖_{L̲²(B_t)}`,
  `a(θt) ≤ C θ a(t) + (θ^{-d/2} + Cθ) ‖G - g_t‖_{L̲²(B_t)}`; with
  `ω(t) = t^{-1/2} a(t)` and `θ = (2C)^{-2}` this is `ω(θt) ≤ ½ ω(t) + C t^{-1/2} E(t)^{1/2}`.
* `sum_le_of_half_step`: the summation giving (4.52) from `ω(t_j) → 0`.
* `gaussian_oscillation_le`: the conclusion of Step 2,
  `‖G - (G)_{B_T(z)}‖²_{L²(Φ_{z,T})} ≤ C C₀ H²` with
  `H = ∑_{n ≥ 1} θ^{n/2} E(θ^{-n} T)^{1/2}` (4.53): the slopes `ξ_j = (G)_{B_{t_j}}`,
  `t_j = θ^{-j} T`, satisfy `|ξ_m - ξ_0| ≤ C θ^{-m/2} H`, so
  `‖G - ξ_0‖_{L̲²(B_t)} ≤ C (t/T)^{1/2} H`
  for `t ≥ T`, and the Gaussian shell sum `integral_heatKernel_mul_le_of_ball_growth_univ`
  concludes.
-/

open MeasureTheory Filter Set Topology

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

namespace Lemma415Iteration

open Lemma415Energy

/-! ## Normalized norms of vector fields -/

/-- The mean `(G)_U`, coordinatewise. -/
def vectorMean (U : Set (Vec d)) (G : Vec d → Vec d) : Vec d := fun i => ⨍ y in U, G y i

theorem vectorRms_sub_comm (U : Set (Vec d)) (F H : Vec d → Vec d) :
    vectorRms volume U (fun y => F y - H y) = vectorRms volume U (fun y => H y - F y) := by
  simp only [vectorRms, euclideanSq_sub_comm (F _)]

theorem vectorRms_const {U : Set (Vec d)} (h0 : volume U ≠ 0) (ht : volume U ≠ ⊤) (c : Vec d) :
    vectorRms volume U (fun _ => c) = euclideanNorm c := by
  unfold vectorRms euclideanNorm
  rw [setAverage_const h0 ht]

/-- The triangle inequality for `‖·‖_{L̲²(U)}`. -/
theorem vectorRms_add_le {U : Set (Vec d)} (h0 : volume U ≠ 0) (ht : volume U ≠ ⊤)
    {F H : Vec d → Vec d} (hF : MemLp F 2 (volume.restrict U))
    (hH : MemLp H 2 (volume.restrict U)) :
    vectorRms volume U (fun y => F y + H y) ≤ vectorRms volume U F + vectorRms volume U H := by
  have h := TwoScale.vectorRms_le_sub_add h0 ht (G := fun y => F y + H y) (H := H)
    (fun i => MemLp.eval (hF.add hH) i) (fun i => MemLp.eval hH i)
  simpa only [add_sub_cancel_right] using h

/-- `‖F‖²_{L̲²(U)} = ∑_i ‖F_i‖²_{L̲²(U)}`. -/
theorem vectorRms_sq_eq_sum {U : Set (Vec d)} {F : Vec d → Vec d}
    (hF : MemLp F 2 (volume.restrict U)) :
    vectorRms volume U F ^ 2 = ∑ i, scalarRms volume U (fun y => F y i) ^ 2 := by
  rw [vectorRms_sq_eq]
  simp_rw [scalarRms_sq_eq]
  rw [← Finset.mul_sum, ← integral_finsetSum _ fun i _ => (MemLp.eval hF i).integrable_sq]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp [euclideanSq, dot, sq]

/-- The mean minimizes the `L̲²(U)` distance of `G` to constant vectors. -/
theorem vectorRms_sub_vectorMean_le {U : Set (Vec d)} (hU : volume U ≠ ⊤) {G : Vec d → Vec d}
    (hG : MemLp G 2 (volume.restrict U)) (ξ : Vec d) :
    vectorRms volume U (fun y => G y - vectorMean U G) ≤ vectorRms volume U (fun y => G y - ξ) := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hU
  have h1 := vectorRms_sq_eq_sum (F := fun y => G y - vectorMean U G)
    (hG.sub (memLp_const (vectorMean U G)))
  have h2 := vectorRms_sq_eq_sum (F := fun y => G y - ξ) (hG.sub (memLp_const ξ))
  refine (pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) two_ne_zero).1 ?_
  show vectorRms volume U (fun y => G y - vectorMean U G) ^ 2 ≤
    vectorRms volume U (fun y => G y - ξ) ^ 2
  rw [h1, h2]
  refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (Real.sqrt_nonneg _) ?_ 2
  exact scalarRms_sub_setAverage_le_sub_const hU (MemLp.eval hG i) (ξ i)

/-- `‖F‖_{L̲²(B_ρ(z))} ≤ ((ρ'/ρ)^d)^{1/2} ‖F‖_{L̲²(B_{ρ'}(z))}` for `ρ ≤ ρ'`. -/
theorem vectorRms_ball_le_of_le {F : Vec d → Vec d} (z : Vec d) {ρ ρ' : ℝ} (hρ : 0 < ρ)
    (hρρ' : ρ ≤ ρ') (hF : IntegrableOn (fun y => euclideanSq (F y)) (ball z ρ')) :
    vectorRms volume (ball z ρ) F ≤ Real.sqrt ((ρ' / ρ) ^ d) * vectorRms volume (ball z ρ') F := by
  have hρ' : 0 < ρ' := hρ.trans_le hρρ'
  have hsub : ball z ρ ⊆ ball z ρ' := fun y (hy : euclideanNorm (y - z) < ρ) =>
    (lt_of_lt_of_le hy hρρ' : euclideanNorm (y - z) < ρ')
  have hI : ∫ y in ball z ρ, euclideanSq (F y) ≤ ∫ y in ball z ρ', euclideanSq (F y) :=
    setIntegral_mono_set hF (Eventually.of_forall fun y => euclideanSq_nonneg _) hsub.eventuallyLE
  refine (pow_le_pow_iff_left₀ (Real.sqrt_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) two_ne_zero).1 ?_
  show vectorRms volume (ball z ρ) F ^ 2 ≤
    (Real.sqrt ((ρ' / ρ) ^ d) * vectorRms volume (ball z ρ') F) ^ 2
  rw [mul_pow, Real.sq_sqrt (by positivity), vectorRms_sq_eq, vectorRms_sq_eq,
    volume_real_ball_eq_mul z hρ, volume_real_ball_eq_mul z hρ']
  have hV1 : 0 < volume.real (ball (0 : Vec d) 1) := by
    have := volume_real_ball_pos' (0 : Vec d) one_pos
    rwa [volume_real_ball_eq_mul 0 one_pos, one_pow, one_mul] at this
  calc (ρ ^ d * volume.real (ball (0 : Vec d) 1))⁻¹ * ∫ y in ball z ρ, euclideanSq (F y)
      ≤ (ρ ^ d * volume.real (ball (0 : Vec d) 1))⁻¹ * ∫ y in ball z ρ', euclideanSq (F y) :=
        mul_le_mul_of_nonneg_left hI (by positivity)
    _ = (ρ' / ρ) ^ d * ((ρ' ^ d * volume.real (ball (0 : Vec d) 1))⁻¹ *
          ∫ y in ball z ρ', euclideanSq (F y)) := by
        rw [div_pow]
        field_simp

theorem volume_ball_ne_zero'' (z : Vec d) {t : ℝ} (ht : 0 < t) : volume (ball z t) ≠ 0 := by
  intro h
  have := volume_real_ball_pos' z ht
  rw [measureReal_def, h, ENNReal.toReal_zero] at this
  exact lt_irrefl _ this

/-! ## (4.50)–(4.51): one step -/

/-- **One step of the iteration, from (4.50) and (4.51).** There is `C ≥ 1` depending on `d` and
`Λ` such that, if `h ∈ H¹(B_t(z))` with weak gradient `g` solves `-∇·(ā g) = 0` in `B_t(z)`, then
for `θ ∈ (0, 1]`, with `a(s) = ‖G - (G)_{B_s(z)}‖_{L̲²(B_s(z))}`,
`a(θt) ≤ C θ a(t) + (θ^{-d/2} + C θ) ‖G - g‖_{L̲²(B_t(z))}`. -/
theorem oscillation_step (hd : 2 ≤ d) (hΛ : 1 ≤ Λ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ A : Mat d, A.transpose = A → HomogenizedMatrixBounds A Λ →
      ∀ (G : Vec d → Vec d) (z : Vec d) (t : ℝ), 0 < t → MemLp G 2 (volume.restrict (ball z t)) →
      ∀ (h : Vec d → ℝ) (g : Vec d → Vec d), H1 (ball z t) h g →
      HasWeakDivergence (ball z t) (fun y => A.mulVec (g y)) (fun _ => 0) →
      ∀ θ : ℝ, 0 < θ → θ ≤ 1 →
        vectorRms volume (ball z (θ * t)) (fun y => G y - vectorMean (ball z (θ * t)) G) ≤
          C * θ * vectorRms volume (ball z t) (fun y => G y - vectorMean (ball z t) G) +
            (Real.sqrt (θ⁻¹ ^ d) + C * θ) * vectorRms volume (ball z t) (fun y => G y - g y) := by
  obtain ⟨C₁, hC₁, hreg⟩ := gradient_regularity_homogenized hd hΛ
  refine ⟨max C₁ 1, le_max_right _ _, ?_⟩
  intro A hsym hA G z t ht hG h g hH hdiv θ hθ hθ1
  set C := max C₁ 1 with hCdef
  have hC₁C : C₁ ≤ C := le_max_left _ _
  have hθt : 0 < θ * t := mul_pos hθ ht
  have hθtt : θ * t ≤ t := mul_le_of_le_one_left ht.le hθ1
  have hsub : ball z (θ * t) ⊆ ball z t := fun y (hy : euclideanNorm (y - z) < θ * t) =>
    (lt_of_lt_of_le hy hθtt : euclideanNorm (y - z) < t)
  have hle : volume.restrict (ball z (θ * t)) ≤ volume.restrict (ball z t) :=
    Measure.restrict_mono hsub le_rfl
  have h0s := volume_ball_ne_zero'' z hθt
  have hts := volume_ball_ne_top' z (θ * t)
  have h0t := volume_ball_ne_zero'' z ht
  have htt := volume_ball_ne_top' z t
  set m := vectorMean (ball z t) G with hm
  obtain ⟨ξ, hξ⟩ := hreg A hsym hA z t ht h g hH hdiv θ hθ hθ1 m
  have hg := hH.2.1
  have hGs := hG.mono_measure hle
  have hgs := hg.mono_measure hle
  -- the mean minimizes on `B_{θt}`
  have h1 := vectorRms_sub_vectorMean_le hts hGs ξ
  -- `G - ξ = (G - g) + (g - ξ)` on `B_{θt}`
  have h2 : vectorRms volume (ball z (θ * t)) (fun y => G y - ξ) ≤
      vectorRms volume (ball z (θ * t)) (fun y => G y - g y) +
        vectorRms volume (ball z (θ * t)) (fun y => g y - ξ) := by
    have e : (fun y => G y - ξ) = fun y => (G y - g y) + (g y - ξ) :=
      funext fun y => (sub_add_sub_cancel _ _ _).symm
    rw [e]
    exact vectorRms_add_le h0s hts (F := fun y => G y - g y) (H := fun y => g y - ξ)
      (hGs.sub hgs) (hgs.sub (memLp_const ξ))
  -- the volume factor
  have h3 := vectorRms_ball_le_of_le z hθt hθtt
    (integrableOn_euclideanSq_of_memLp (F := fun y => G y - g y) fun k =>
      MemLp.eval (hG.sub hg) k)
  have hratio : t / (θ * t) = θ⁻¹ := by field_simp
  rw [hratio] at h3
  -- `g - m = (g - G) + (G - m)` on `B_t`
  have h4 : vectorRms volume (ball z t) (fun y => g y - m) ≤
      vectorRms volume (ball z t) (fun y => G y - g y) +
        vectorRms volume (ball z t) (fun y => G y - m) := by
    have e : (fun y => g y - m) = fun y => (g y - G y) + (G y - m) :=
      funext fun y => (sub_add_sub_cancel _ _ _).symm
    rw [e, vectorRms_sub_comm (ball z t) G g]
    exact vectorRms_add_le h0t htt (F := fun y => g y - G y) (H := fun y => G y - m)
      (hg.sub hG) (hG.sub (memLp_const m))
  set X := vectorRms volume (ball z t) (fun y => G y - g y)
  set a := vectorRms volume (ball z t) (fun y => G y - m)
  have hX0 : 0 ≤ X := Real.sqrt_nonneg _
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hC₁θ : C₁ * θ * (X + a) ≤ C * θ * (X + a) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₁C hθ.le) (by positivity)
  have h5 : C₁ * θ * vectorRms volume (ball z t) (fun y => g y - m) ≤ C₁ * θ * (X + a) :=
    mul_le_mul_of_nonneg_left h4 (by positivity)
  calc vectorRms volume (ball z (θ * t)) (fun y => G y - vectorMean (ball z (θ * t)) G)
      ≤ vectorRms volume (ball z (θ * t)) (fun y => G y - g y) +
          vectorRms volume (ball z (θ * t)) (fun y => g y - ξ) := h1.trans h2
    _ ≤ Real.sqrt (θ⁻¹ ^ d) * X + C₁ * θ * vectorRms volume (ball z t) (fun y => g y - m) :=
        add_le_add h3 hξ
    _ ≤ C * θ * a + (Real.sqrt (θ⁻¹ ^ d) + C * θ) * X := by nlinarith

/-! ## (4.52): the summation -/

/-- **The summation of the iteration**: if `ω ≥ 0`, `ω_j ≤ ½ ω_{j+1} + b_{j+1}`, `ω_j → 0` and
`∑_{n ≥ 1} b_n < ∞`, then `∑_{j < m} ω_j ≤ 2 ∑_{n ≥ 1} b_n` for every `m`. -/
theorem sum_le_of_half_step {ω b : ℕ → ℝ} (hω : ∀ j, 0 ≤ ω j) (hb : ∀ n, 0 ≤ b n)
    (hstep : ∀ j, ω j ≤ ω (j + 1) / 2 + b (j + 1)) (hlim : Tendsto ω atTop (𝓝 0))
    (hsum : Summable fun n => b (n + 1)) (m : ℕ) :
    ∑ j ∈ Finset.range m, ω j ≤ 2 * ∑' n, b (n + 1) := by
  set B := ∑' n, b (n + 1) with hB
  have hN : ∀ N : ℕ, ∑ j ∈ Finset.range N, ω j ≤ ω N + 2 * B := by
    intro N
    have h1 : ∑ j ∈ Finset.range N, ω j ≤
        (∑ j ∈ Finset.range N, ω (j + 1)) / 2 + ∑ j ∈ Finset.range N, b (j + 1) := by
      rw [Finset.sum_div, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ => hstep j
    have h2 : ∑ j ∈ Finset.range N, ω (j + 1) + ω 0 = ∑ j ∈ Finset.range N, ω j + ω N := by
      rw [← Finset.sum_range_succ', Finset.sum_range_succ]
    have h3 : ∑ j ∈ Finset.range N, b (j + 1) ≤ B :=
      hsum.sum_le_tsum _ fun n _ => hb (n + 1)
    linarith [hω 0]
  have hev : ∀ᶠ N in atTop, ∑ j ∈ Finset.range m, ω j ≤ ω N + 2 * B :=
    eventually_atTop.2 ⟨m, fun N hN' =>
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN') fun j _ _ => hω j).trans
        (hN N)⟩
  have ht : Tendsto (fun N => ω N + 2 * B) atTop (𝓝 (0 + 2 * B)) := hlim.add_const _
  rw [zero_add] at ht
  exact ge_of_tendsto ht hev

/-! ## The Gaussian summation -/

theorem aestronglyMeasurable_of_memLp_ball {G : Vec d → Vec d} {z : Vec d}
    (hG : ∀ R : ℝ, MemLp G 2 (volume.restrict (ball z R))) : AEStronglyMeasurable G volume := by
  have hU : (⋃ n : ℕ, ball z (n : ℝ)) = Set.univ := by
    refine Set.eq_univ_of_forall fun y => Set.mem_iUnion.mpr ?_
    obtain ⟨n, hn⟩ := exists_nat_gt (euclideanNorm (y - z))
    exact ⟨n, hn⟩
  have h : AEStronglyMeasurable G (volume.restrict (⋃ n : ℕ, ball z (n : ℝ))) :=
    aestronglyMeasurable_iUnion_iff.2 fun n => (hG n).aestronglyMeasurable
  rwa [hU, Measure.restrict_univ] at h

/-- `Φ_{z,r} f` is integrable if `f ≥ 0` is locally integrable with
`∫_{B_t(z)} f ≤ A (t/r)^k |B_t|` for `t ≥ r`. -/
theorem integrable_heatKernel_mul_of_ball_growth {f : Vec d → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (hfm : AEStronglyMeasurable f volume) {z : Vec d} {r : ℝ} (hr : 0 < r)
    (hfi : ∀ R : ℝ, IntegrableOn f (ball z R)) {A : ℝ} (hA : 0 ≤ A) (k : ℕ)
    (hgrowth : ∀ t : ℝ, r ≤ t → ∫ x in ball z t, f x ≤ A * (t / r) ^ k * volume.real (ball z t)) :
    Integrable (fun x => heatKernel z r x * f x) := by
  have hball : ∀ n : ℕ, ∫ x in ball z n, heatKernel z r x * f x ≤ heatShellConstant d k * A :=
    fun n => integral_heatKernel_mul_le_of_ball_growth hf0 (hfi n) hr hA k fun t ht =>
      (setIntegral_mono_set (hfi t) (Eventually.of_forall fun x => hf0 x)
        Set.inter_subset_right.eventuallyLE).trans (hgrowth t ht)
  have hKfn : ∀ n : ℕ, IntegrableOn (fun x => heatKernel z r x * f x) (ball z n) := fun n => by
    refine (hfi n).bdd_mul (c := heatKernelPeak d r)
      (continuous_heatKernel_right z r).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (heatKernel_pos_of_ne z hr.ne' x).le]
    exact heatKernel_le_peak z hr.ne' x
  have hnn : ∀ x, 0 ≤ heatKernel z r x * f x := fun x =>
    mul_nonneg (heatKernel_nonneg z r x) (hf0 x)
  refine ⟨(continuous_heatKernel_right z r).aestronglyMeasurable.mul hfm, ?_⟩
  have hmono : Monotone fun n : ℕ => ball z (n : ℝ) := fun n m hnm x hx =>
    (lt_of_lt_of_le hx (Nat.cast_le.mpr hnm) : euclideanNorm (x - z) < m)
  have hU : (⋃ n : ℕ, ball z (n : ℝ)) = Set.univ := by
    refine Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ?_
    obtain ⟨n, hn⟩ := exists_nat_gt (euclideanNorm (x - z))
    exact ⟨n, hn⟩
  unfold HasFiniteIntegral
  have e : ∫⁻ x, ‖heatKernel z r x * f x‖ₑ =
      ⨆ n : ℕ, ∫⁻ x in ball z n, ‖heatKernel z r x * f x‖ₑ := by
    rw [← setLIntegral_iUnion_of_directed _ hmono.directed_le, hU, Measure.restrict_univ]
  rw [e]
  refine lt_of_le_of_lt (iSup_le fun n => ?_)
    (ENNReal.ofReal_lt_top (r := heatShellConstant d k * A))
  calc ∫⁻ x in ball z n, ‖heatKernel z r x * f x‖ₑ
      = ∫⁻ x in ball z n, ENNReal.ofReal (heatKernel z r x * f x) :=
        lintegral_congr fun x => Real.enorm_of_nonneg (hnn x)
    _ = ENNReal.ofReal (∫ x in ball z n, heatKernel z r x * f x) :=
        (ofReal_integral_eq_lintegral_ofReal (hKfn n) (Eventually.of_forall fun x => hnn x)).symm
    _ ≤ ENNReal.ofReal (heatShellConstant d k * A) := ENNReal.ofReal_le_ofReal (hball n)

/-! ## The conclusion of Step 2 -/

/-- **Step 2 of the proof of Lemma 4.15: the iteration (4.52)–(4.53) and the Gaussian summation.**
There are `θ ∈ (0, 1)` and `C > 0` depending on `d` and `Λ` with the following property. Let `ā` be
symmetric with `I ≤ ā ≤ Λ I`, `G` a locally square-integrable field (standing for `∇w`), `z` a
centre, `T > 0`, `C₀ ≥ 0` and `E : ℝ → ℝ`. Suppose `‖G‖_{L̲²(B_t(z))} ≤ K` for `t ≥ T` (from (4.55);
it gives `ω(t) → 0`), and that for every `t ≥ T` there is an `ā`-harmonic `h_t ∈ H¹(B_t(z))` with
gradient `g_t` and `‖G - g_t‖²_{L̲²(B_t(z))} ≤ C₀ E(t)` (the normalized (4.50)). If
`H = ∑_{n ≥ 1} θ^{n/2} E(θ^{-n} T)^{1/2}` (4.53) converges, then, with `ξ₀ = (G)_{B_T(z)}`,
`Φ_{z,T} |G - ξ₀|²` is integrable and `‖G - ξ₀‖²_{L²(Φ_{z,T})} ≤ C C₀ H²`. -/
theorem gaussian_oscillation_le (hd : 2 ≤ d) (hΛ : 1 ≤ Λ) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∃ C : ℝ, 0 < C ∧
      ∀ A : Mat d, A.transpose = A → HomogenizedMatrixBounds A Λ →
      ∀ (G : Vec d → Vec d) (z : Vec d) (T C₀ K : ℝ) (E : ℝ → ℝ), 0 < T → 0 ≤ C₀ →
      (∀ R : ℝ, MemLp G 2 (volume.restrict (ball z R))) →
      (∀ t : ℝ, T ≤ t → vectorRms volume (ball z t) G ≤ K) →
      (∀ t : ℝ, T ≤ t → ∃ (h : Vec d → ℝ) (g : Vec d → Vec d), H1 (ball z t) h g ∧
        HasWeakDivergence (ball z t) (fun y => A.mulVec (g y)) (fun _ => 0) ∧
        vectorRms volume (ball z t) (fun y => G y - g y) ^ 2 ≤ C₀ * E t) →
      Summable (fun n : ℕ => Real.sqrt θ ^ (n + 1) * Real.sqrt (E (θ⁻¹ ^ (n + 1) * T))) →
      Integrable (fun y => heatKernel z T y * euclideanSq (G y - vectorMean (ball z T) G)) ∧
        ∫ y, heatKernel z T y * euclideanSq (G y - vectorMean (ball z T) G) ≤
          C * C₀ * (∑' n : ℕ, Real.sqrt θ ^ (n + 1) * Real.sqrt (E (θ⁻¹ ^ (n + 1) * T))) ^ 2 := by
  obtain ⟨C, hC1, hstep⟩ := oscillation_step hd hΛ
  set σ : ℝ := (2 * C)⁻¹ with hσdef
  have hσ0 : 0 < σ := by rw [hσdef]; positivity
  have hσ2 : σ ≤ 2⁻¹ := inv_anti₀ (by norm_num) (by linarith)
  set θ : ℝ := σ ^ 2 with hθdef
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ < 1 := by rw [hθdef]; nlinarith
  have hsqθ : Real.sqrt θ = σ := Real.sqrt_sq hσ0.le
  have hCθ : C * θ = σ / 2 := by
    rw [hθdef, hσdef]
    field_simp
  have hθinv1 : 1 < θ⁻¹ := (one_lt_inv₀ hθ0).2 hθ1
  clear_value σ θ
  set Kd : ℝ := Real.sqrt (θ⁻¹ ^ d) with hKd
  have hKd0 : 0 ≤ Kd := Real.sqrt_nonneg _
  set K₁ : ℝ := (Kd + C * θ) / σ with hK₁
  have hK₁0 : 0 < K₁ := by rw [hK₁, hCθ]; positivity
  set Cf : ℝ := heatShellConstant d 1 * (θ⁻¹ ^ (d + 1) * (1 + Kd) ^ 2 * 4 * K₁ ^ 2) with hCf
  have hCf0 : 0 < Cf := by
    have := heatShellConstant_pos d 1
    rw [hCf]
    positivity
  refine ⟨θ, hθ0, hθ1, Cf, hCf0, ?_⟩
  intro A hsym hA G z T C₀ K E hT hC₀ hG hK hharm hsum
  rw [hsqθ] at hsum ⊢
  choose! hh hg hH hdiv hX using hharm
  -- the scales `t_j = θ^{-j} T`
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℝ, ∀ j, t j = θ⁻¹ ^ j * T := ⟨_, fun j => rfl⟩
  have ht0 : ∀ j, 0 < t j := fun j => by rw [ht j]; positivity
  have hTt : ∀ j, T ≤ t j := fun j => by
    rw [ht j]
    exact le_mul_of_one_le_left hT.le (one_le_pow₀ hθinv1.le)
  have htsucc : ∀ j, θ * t (j + 1) = t j := fun j => by
    rw [ht, ht, pow_succ]
    field_simp
  have htmono : ∀ i j, i ≤ j → t i ≤ t j := fun i j hij => by
    rw [ht, ht]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hθinv1.le hij) hT.le
  have hsqrt_t : ∀ j, Real.sqrt (t j) = Real.sqrt T / σ ^ j := fun j => by
    have e : θ⁻¹ ^ j = ((σ ^ j)⁻¹) ^ 2 := by
      rw [hθdef, inv_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm]
    rw [ht j, e, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    field_simp
  have hsT : 0 < Real.sqrt T := Real.sqrt_pos.2 hT
  -- slopes, oscillations and the weights
  obtain ⟨ξ, hξ⟩ : ∃ ξ : ℕ → Vec d, ∀ j, ξ j = vectorMean (ball z (t j)) G := ⟨_, fun j => rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ, ∀ j,
      a j = vectorRms volume (ball z (t j)) (fun y => G y - ξ j) := ⟨_, fun j => rfl⟩
  have ha0 : ∀ j, 0 ≤ a j := fun j => by rw [ha j]; exact Real.sqrt_nonneg _
  obtain ⟨ω, hω⟩ : ∃ ω : ℕ → ℝ, ∀ j, ω j = a j / Real.sqrt (t j) := ⟨_, fun j => rfl⟩
  have hω0 : ∀ j, 0 ≤ ω j := fun j => by rw [hω j]; exact div_nonneg (ha0 j) (Real.sqrt_nonneg _)
  obtain ⟨W, hW⟩ : ∃ W : ℕ → ℝ, ∀ n, W n = σ ^ n * Real.sqrt (E (θ⁻¹ ^ n * T)) :=
    ⟨_, fun n => rfl⟩
  have hW0 : ∀ n, 0 ≤ W n := fun n => by rw [hW n]; positivity
  set c : ℝ := K₁ * Real.sqrt C₀ / Real.sqrt T with hc
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  obtain ⟨b, hb⟩ : ∃ b : ℕ → ℝ, ∀ n, b n = c * W n := ⟨_, fun n => rfl⟩
  have hb0 : ∀ n, 0 ≤ b n := fun n => by rw [hb n]; exact mul_nonneg hc0 (hW0 n)
  set H : ℝ := ∑' n : ℕ, σ ^ (n + 1) * Real.sqrt (E (θ⁻¹ ^ (n + 1) * T)) with hHdef
  have hWfun : (fun n => W (n + 1)) =
      fun n : ℕ => σ ^ (n + 1) * Real.sqrt (E (θ⁻¹ ^ (n + 1) * T)) :=
    funext fun n => hW (n + 1)
  have hbfun : (fun n => b (n + 1)) = fun n => c * W (n + 1) := funext fun n => hb (n + 1)
  have hWsum : Summable fun n => W (n + 1) := by
    rw [hWfun]
    exact hsum
  have hbsum : Summable fun n => b (n + 1) := by
    rw [hbfun]
    exact hWsum.mul_left c
  set B : ℝ := ∑' n, b (n + 1) with hBdef
  have hBH : B = c * H := by rw [hBdef, hbfun, tsum_mul_left, hWfun]
  -- `‖G - g_t‖ ≤ (C₀ E(t))^{1/2}`
  have hXle : ∀ j, vectorRms volume (ball z (t j)) (fun y => G y - hg (t j) y) ≤
      Real.sqrt C₀ * Real.sqrt (E (t j)) := fun j => by
    rw [← Real.sqrt_mul hC₀]
    calc vectorRms volume (ball z (t j)) (fun y => G y - hg (t j) y)
        = Real.sqrt (vectorRms volume (ball z (t j)) (fun y => G y - hg (t j) y) ^ 2) :=
          (Real.sqrt_sq (Real.sqrt_nonneg _)).symm
      _ ≤ Real.sqrt (C₀ * E (t j)) := Real.sqrt_le_sqrt (hX (t j) (hTt j))
  -- the step `ω(t_j) ≤ ½ ω(t_{j+1}) + b_{j+1}`
  have hKC : 0 ≤ Kd + C * θ := by rw [hCθ]; positivity
  have hrec : ∀ j, ω j ≤ ω (j + 1) / 2 + b (j + 1) := by
    intro j
    have h1 := hstep A hsym hA G z (t (j + 1)) (ht0 _) (hG _) (hh (t (j + 1))) (hg (t (j + 1)))
      (hH _ (hTt _)) (hdiv _ (hTt _)) θ hθ0 hθ1.le
    rw [htsucc j, ← hξ j, ← ha j, ← hξ (j + 1), ← ha (j + 1)] at h1
    have key : a j ≤
        C * θ * a (j + 1) + (Kd + C * θ) * (Real.sqrt C₀ * Real.sqrt (E (t (j + 1)))) :=
      h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hXle (j + 1)) hKC))
    have e : (ω (j + 1) / 2 + b (j + 1)) * Real.sqrt (t j) =
        C * θ * a (j + 1) + (Kd + C * θ) * (Real.sqrt C₀ * Real.sqrt (E (t (j + 1)))) := by
      rw [hω, hb, hW, hc, hK₁, hsqrt_t, hsqrt_t, ← ht (j + 1), hCθ]
      field_simp
      ring
    rw [hω j, div_le_iff₀ (Real.sqrt_pos.2 (ht0 j)), e]
    exact key
  -- `ω(t_j) → 0`
  have hlim : Tendsto ω atTop (𝓝 0) := by
    have hup : ∀ j, ω j ≤ K / Real.sqrt (t j) := fun j => by
      rw [hω j]
      refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      have h1 := vectorRms_sub_vectorMean_le (volume_ball_ne_top' z (t j)) (hG (t j)) 0
      simp only [sub_zero] at h1
      rw [ha j, hξ j]
      exact h1.trans (hK (t j) (hTt j))
    have htop : Tendsto (fun j => Real.sqrt (t j)) atTop atTop := by
      have e : (fun j => Real.sqrt (t j)) = fun j => Real.sqrt (θ⁻¹ ^ j * T) :=
        funext fun j => by rw [ht j]
      rw [e]
      exact Real.tendsto_sqrt_atTop.comp
        ((tendsto_pow_atTop_atTop_of_one_lt hθinv1).atTop_mul_const hT)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_const_nhds.div_atTop htop) hω0 hup
  -- (4.52): `∑_{j ≤ m} ω(t_j) ≤ 2 B`
  have hS := sum_le_of_half_step hω0 hb0 hrec hlim hbsum
  -- the slopes: `|ξ_j - ξ_{j+1}| ≤ a_j + θ^{-d/2} a_{j+1}`
  have hξstep : ∀ j, euclideanNorm (ξ j - ξ (j + 1)) ≤ a j + Kd * a (j + 1) := by
    intro j
    have h0 := volume_ball_ne_zero'' z (ht0 j)
    have htop := volume_ball_ne_top' z (t j)
    have hsub : ball z (t j) ⊆ ball z (t (j + 1)) := fun y (hy : euclideanNorm (y - z) < t j) =>
      (lt_of_lt_of_le hy (htmono j (j + 1) (Nat.le_succ j)) : euclideanNorm (y - z) < t (j + 1))
    have hGj : MemLp G 2 (volume.restrict (ball z (t j))) := hG _
    rw [← vectorRms_const h0 htop]
    have e : (fun _ : Vec d => ξ j - ξ (j + 1)) = fun y => (G y - ξ (j + 1)) + (ξ j - G y) :=
      funext fun y => by abel
    rw [e]
    refine (vectorRms_add_le h0 htop (F := fun y => G y - ξ (j + 1)) (H := fun y => ξ j - G y)
      (hGj.sub (memLp_const _)) ((memLp_const _).sub hGj)).trans ?_
    have hc1 := vectorRms_sub_comm (ball z (t j)) (fun _ => ξ j) G
    rw [hc1, ← ha j, add_comm]
    refine add_le_add le_rfl ?_
    have h2 := vectorRms_ball_le_of_le (F := fun y => G y - ξ (j + 1)) z (ht0 j)
      (htmono j (j + 1) (Nat.le_succ j))
      (integrableOn_euclideanSq_of_memLp fun k =>
        MemLp.eval ((hG (t (j + 1))).sub (memLp_const _)) k)
    have hratio : t (j + 1) / t j = θ⁻¹ := by
      rw [← htsucc j]
      field_simp [(ht0 (j + 1)).ne']
    rw [hratio, ← ha (j + 1)] at h2
    exact h2
  have hD : ∀ m, euclideanNorm (ξ m - ξ 0) ≤
      ∑ j ∈ Finset.range m, (a j + Kd * a (j + 1)) := by
    intro m
    induction m with
    | zero => simp [euclideanNorm, euclideanSq, dot]
    | succ m ih =>
      rw [← sub_add_sub_cancel (ξ (m + 1)) (ξ m) (ξ 0), Finset.sum_range_succ]
      have h1 := euclideanNorm_add_le' (ξ (m + 1) - ξ m) (ξ m - ξ 0)
      rw [euclideanNorm_sub_comm (ξ (m + 1))] at h1
      linarith [hξstep m]
  -- `‖G - ξ₀‖_{L̲²(B_{t_m})} ≤ 2 (1 + θ^{-d/2}) B t_m^{1/2}`
  have hP : ∀ m, vectorRms volume (ball z (t m)) (fun y => G y - ξ 0) ≤
      2 * (1 + Kd) * B * Real.sqrt (t m) := by
    intro m
    have h0 := volume_ball_ne_zero'' z (ht0 m)
    have htop := volume_ball_ne_top' z (t m)
    have hGm : MemLp G 2 (volume.restrict (ball z (t m))) := hG _
    have e : (fun y => G y - ξ 0) = fun y => (G y - ξ m) + (ξ m - ξ 0) :=
      funext fun y => (sub_add_sub_cancel _ _ _).symm
    have h1 : vectorRms volume (ball z (t m)) (fun y => G y - ξ 0) ≤
        a m + euclideanNorm (ξ m - ξ 0) := by
      rw [e, ha m, ← vectorRms_const h0 htop]
      exact vectorRms_add_le h0 htop (F := fun y => G y - ξ m) (H := fun _ => ξ m - ξ 0)
        (hGm.sub (memLp_const _)) (memLp_const _)
    have hsum1 : ∑ j ∈ Finset.range m, (a j + Kd * a (j + 1)) ≤
        ∑ j ∈ Finset.range m, a j + Kd * ∑ j ∈ Finset.range (m + 1), a j := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hKd0)
      rw [Finset.sum_range_succ' a m]
      linarith [ha0 0]
    have hsum2 : ∑ j ∈ Finset.range (m + 1), a j ≤
        Real.sqrt (t m) * ∑ j ∈ Finset.range (m + 1), ω j := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      have hsj := Real.sqrt_pos.2 (ht0 j)
      have e2 : a j = Real.sqrt (t j) * ω j := by
        rw [hω j]
        field_simp
      rw [e2]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (htmono j m hjm)) (hω0 j)
    have hS1 := hS (m + 1)
    have hsplit : a m + ∑ j ∈ Finset.range m, a j = ∑ j ∈ Finset.range (m + 1), a j := by
      rw [Finset.sum_range_succ, add_comm]
    have hst := Real.sqrt_nonneg (t m)
    have hKd1 : 0 ≤ 1 + Kd := by linarith
    calc vectorRms volume (ball z (t m)) (fun y => G y - ξ 0)
        ≤ a m + euclideanNorm (ξ m - ξ 0) := h1
      _ ≤ (1 + Kd) * ∑ j ∈ Finset.range (m + 1), a j := by nlinarith [hD m]
      _ ≤ (1 + Kd) * (Real.sqrt (t m) * (2 * B)) :=
          mul_le_mul_of_nonneg_left (hsum2.trans (mul_le_mul_of_nonneg_left hS1 hst)) hKd1
      _ = 2 * (1 + Kd) * B * Real.sqrt (t m) := by ring
  -- the growth of `∫_{B_s(z)} |G - ξ₀|²`, shell by shell
  have hB0 : 0 ≤ B := tsum_nonneg fun n => hb0 (n + 1)
  set Agr : ℝ := θ⁻¹ ^ (d + 1) * (2 * (1 + Kd) * B) ^ 2 * T with hAgr
  have hAgr0 : 0 ≤ Agr := by rw [hAgr]; positivity
  have hfi : ∀ R : ℝ, IntegrableOn (fun y => euclideanSq (G y - ξ 0)) (ball z R) := fun R =>
    integrableOn_euclideanSq_of_memLp (F := fun y => G y - ξ 0) fun k =>
      MemLp.eval ((hG R).sub (memLp_const _)) k
  have hgrowth : ∀ s : ℝ, T ≤ s → ∫ y in ball z s, euclideanSq (G y - ξ 0) ≤
      Agr * (s / T) ^ 1 * volume.real (ball z s) := by
    intro s hs
    have hs0 : 0 < s := hT.trans_le hs
    obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near ((one_le_div hT).2 hs) hθinv1
    have hsm : s ≤ t (n + 1) := by
      rw [ht]
      exact ((div_lt_iff₀ hT).1 hn2).le
    have hms : t (n + 1) ≤ θ⁻¹ * s := by
      rw [ht, pow_succ]
      have h1 := (le_div_iff₀ hT).1 hn1
      have h2 : 0 < θ⁻¹ := inv_pos.2 hθ0
      nlinarith
    have hsub : ball z s ⊆ ball z (t (n + 1)) := fun y (hy : euclideanNorm (y - z) < s) =>
      (lt_of_lt_of_le hy hsm : euclideanNorm (y - z) < t (n + 1))
    have hI : ∫ y in ball z s, euclideanSq (G y - ξ 0) ≤
        ∫ y in ball z (t (n + 1)), euclideanSq (G y - ξ 0) :=
      setIntegral_mono_set (hfi _) (Eventually.of_forall fun y => euclideanSq_nonneg _)
        hsub.eventuallyLE
    have hV := volume_real_ball_pos' z (ht0 (n + 1))
    have hI2 : ∫ y in ball z (t (n + 1)), euclideanSq (G y - ξ 0) =
        volume.real (ball z (t (n + 1))) *
          vectorRms volume (ball z (t (n + 1))) (fun y => G y - ξ 0) ^ 2 := by
      rw [vectorRms_sq_eq]
      field_simp
    have hP2 : vectorRms volume (ball z (t (n + 1))) (fun y => G y - ξ 0) ^ 2 ≤
        (2 * (1 + Kd) * B) ^ 2 * t (n + 1) := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hP (n + 1)) 2
      rwa [mul_pow, Real.sq_sqrt (ht0 _).le] at this
    have hVs : volume.real (ball z (t (n + 1))) ≤ θ⁻¹ ^ d * volume.real (ball z s) := by
      rw [volume_real_ball_eq_mul z (ht0 _), volume_real_ball_eq_mul z hs0, ← mul_assoc,
        ← mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (ht0 _).le hms d) measureReal_nonneg
    have hts : t (n + 1) ≤ θ⁻¹ * T * (s / T) := by
      have : θ⁻¹ * T * (s / T) = θ⁻¹ * s := by field_simp
      rw [this]
      exact hms
    calc ∫ y in ball z s, euclideanSq (G y - ξ 0)
        ≤ ∫ y in ball z (t (n + 1)), euclideanSq (G y - ξ 0) := hI
      _ = volume.real (ball z (t (n + 1))) *
            vectorRms volume (ball z (t (n + 1))) (fun y => G y - ξ 0) ^ 2 := hI2
      _ ≤ volume.real (ball z (t (n + 1))) * ((2 * (1 + Kd) * B) ^ 2 * t (n + 1)) :=
          mul_le_mul_of_nonneg_left hP2 hV.le
      _ ≤ (θ⁻¹ ^ d * volume.real (ball z s)) *
            ((2 * (1 + Kd) * B) ^ 2 * (θ⁻¹ * T * (s / T))) :=
          mul_le_mul hVs (mul_le_mul_of_nonneg_left hts (sq_nonneg _))
            (mul_nonneg (sq_nonneg _) (ht0 _).le)
            (mul_nonneg (pow_nonneg (inv_nonneg.2 hθ0.le) d) measureReal_nonneg)
      _ = Agr * (s / T) ^ 1 * volume.real (ball z s) := by
          rw [hAgr]
          ring
  -- the Gaussian shell sum
  have hξ0 : ξ 0 = vectorMean (ball z T) G := by rw [hξ 0, ht 0, pow_zero, one_mul]
  have hsq : Continuous (euclideanSq : Vec d → ℝ) := by
    unfold euclideanSq dot
    fun_prop
  have hfm : AEStronglyMeasurable (fun y => euclideanSq (G y - ξ 0)) volume :=
    hsq.comp_aestronglyMeasurable
      ((aestronglyMeasurable_of_memLp_ball hG).sub aestronglyMeasurable_const)
  have hint := integrable_heatKernel_mul_of_ball_growth (fun y => euclideanSq_nonneg _) hfm hT
    hfi hAgr0 1 hgrowth
  have hbound := integral_heatKernel_mul_le_of_ball_growth_univ (fun y => euclideanSq_nonneg _)
    hT hint hfi hAgr0 1 hgrowth
  rw [← hξ0]
  refine ⟨hint, hbound.trans (le_of_eq ?_)⟩
  have h1 : Real.sqrt C₀ ^ 2 = C₀ := Real.sq_sqrt hC₀
  have h2 : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT.le
  have e1 : (2 * (1 + Kd) * B) ^ 2 * T = 4 * (1 + Kd) ^ 2 * K₁ ^ 2 * C₀ * H ^ 2 := by
    rw [hBH, hc, show (2 * (1 + Kd) * (K₁ * Real.sqrt C₀ / Real.sqrt T * H)) ^ 2 * T =
      4 * (1 + Kd) ^ 2 * K₁ ^ 2 * Real.sqrt C₀ ^ 2 * H ^ 2 * (T / Real.sqrt T ^ 2) by ring,
      h1, h2, div_self hT.ne', mul_one]
  rw [hAgr, hCf]
  calc heatShellConstant d 1 * (θ⁻¹ ^ (d + 1) * (2 * (1 + Kd) * B) ^ 2 * T)
      = heatShellConstant d 1 * θ⁻¹ ^ (d + 1) * ((2 * (1 + Kd) * B) ^ 2 * T) := by ring
    _ = _ := by
        rw [e1]
        ring

end Lemma415Iteration

end QSH

end
