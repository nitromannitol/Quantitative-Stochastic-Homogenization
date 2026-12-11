import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma413Step3
import QuantitativeStochasticHomogenization.Ch03.Sec04.Lemma317
import QuantitativeStochasticHomogenization.Ch04.Sec04.TranslatedCorrectorBounds
import QuantitativeStochasticHomogenization.Ch04.Sec04.SlopeLocalization
import QuantitativeStochasticHomogenization.Ch04.Sec06.NegativeSobolevLinearEstimates

/-!
# Lemma 4.13, Step 4: the energy bound from (3.86)

Armstrong–Kuusi–Mourrat, Section 4.3, proof of Lemma 4.13, Step 4 (AKM 8957-8960): "by Lemma 3.17,
namely (3.86), `r ≥ 𝒴_{sα}(x)` implies `sup_{e ∈ ∂B₁} ‖e + ∇φ_e‖_{L²(Φ_{x,r})} ≤ C`".

* (3.86) is the last clause of `lemma_3_17`: for `t ≥ X` and `|e| = 1`,
  `√(⨍_{B_t} |∇φ_e|²) ≤ C`, at the origin, at the scale `X_σ` of Theorem 3.8 with `X_σ = O_σ(C)`.
* Filled gap (the translation): Definition 4.5 takes the scale "appropriately translated by x". With
  `y` a lattice point near `x`, the gradients are stationary, `∇φ(a)(· + y) = ∇φ(T_y a)`, and the
  law is invariant under `T_y`. So (3.86) for `T_y a` holds on the balls `B_t(x)`, `t ≥ X(T_y a)`:
  `∫_{B_t(x)} |e + ∇φ_e|² ≤ 2(1 + C²)(1 + d)^d |B_t|`
  (`integral_ball_euclideanSq_add_le_l413`).
* Filled gap (the annulus sum): the bounds on the balls `B_t(x)`, `t ≥ r`, give the bound in
  `L²(Φ_{x,r})` by the dyadic shells of the heat kernel
  (`integral_heatKernel_mul_le_of_ball_growth_univ` with `k = 0`).

The result, `integral_heatKernel_mul_sq_correctedField_le_l413`, is used in Step 4 on the event
`{r ≥ X(T_y a)}`.
-/

open MeasureTheory Filter

noncomputable section

namespace QSH

open BaseExponent

variable {d : ℕ}

/-- The squared norm of a locally `L²` vector field is integrable. -/
theorem integrableOn_euclideanSq_of_memLp_l413 {g : Vec d → Vec d} {U : Set (Vec d)}
    (hg : MemLp g 2 (volume.restrict U)) (hgm : Measurable g) :
    IntegrableOn (fun x => euclideanSq (g x)) U := by
  have hk : ∀ k, MemLp (fun x => g x k) 2 (volume.restrict U) := fun k =>
    hg.of_le ((measurable_pi_apply k).comp hgm).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]
        exact norm_le_pi_norm (g x) k)
  exact (integrable_finsetSum Finset.univ fun k _ => (hk k).integrable_sq).congr
    (Eventually.of_forall fun x => by simp only [euclideanSq, dot, sq])

/-- Filled gap (the translation of (3.86)): **the energy on `B_t(z)`** from the bound (3.86) at
the origin for the translated gradient on `B_{(1+d)t}`, for `|z - y| ≤ d t` and `|e| = 1`. -/
theorem integral_ball_euclideanSq_add_le_l413 {G G' : Vec d → Vec d} {y z e : Vec d}
    (he : euclideanNorm e = 1) (hG : ∀ᵐ x, G x = G' (x - y)) {t C : ℝ} (ht : 0 < t)
    (hzy : euclideanNorm (z - y) ≤ d * t)
    (hint : IntegrableOn (fun x => euclideanSq (G' x)) (ball 0 ((1 + d) * t)))
    (hE : Real.sqrt (⨍ x in ball (0 : Vec d) ((1 + d) * t), euclideanSq (G' x)) ≤ C) :
    ∫ x in ball z t, euclideanSq (e + G x) ≤
      2 * (1 + C ^ 2) * (1 + d) ^ d * volume.real (ball z t) := by
  have he2 : euclideanSq e = 1 := by rw [← euclideanNorm_sq, he]; norm_num
  have hlam : 0 < (1 + (d : ℝ)) * t := by positivity
  have h1 : ∫ x in ball z t, euclideanSq (e + G x) =
      ∫ u in ball (z - y) t, euclideanSq (e + G' u) := by
    rw [← setIntegral_ball_comp_sub (fun u => euclideanSq (e + G' u)) z y t]
    refine setIntegral_congr_ae (measurableSet_ball z t) ?_
    filter_upwards [hG] with x hx _
    rw [hx]
  have hsub : ball (z - y) t ⊆ ball 0 ((1 + d) * t) := by
    refine ball_subset_ball_of_add_le ?_
    rw [sub_zero]
    have : (1 + (d : ℝ)) * t = t + d * t := by ring
    linarith
  have hc2 : IntegrableOn (fun _ : Vec d => (2 : ℝ)) (ball (0 : Vec d) ((1 + d) * t)) :=
    integrableOn_const (volume_ball_lt_top _ _).ne
  have hint2 : IntegrableOn (fun u => 2 + 2 * euclideanSq (G' u))
      (ball (0 : Vec d) ((1 + d) * t)) := hc2.add (hint.const_mul 2)
  have h2 : ∫ u in ball (z - y) t, euclideanSq (e + G' u) ≤
      ∫ u in ball (z - y) t, (2 + 2 * euclideanSq (G' u)) := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun u => zero_le_euclideanSq _)
      (hint2.mono_set hsub) (Eventually.of_forall fun u => ?_)
    have := euclideanSq_add_le e (G' u)
    rw [he2] at this
    linarith
  have h3 : ∫ u in ball (z - y) t, (2 + 2 * euclideanSq (G' u)) ≤
      ∫ u in ball (0 : Vec d) ((1 + d) * t), (2 + 2 * euclideanSq (G' u)) :=
    setIntegral_mono_set hint2
      (Eventually.of_forall fun u => by
        show (0 : ℝ) ≤ 2 + 2 * euclideanSq (G' u)
        have := zero_le_euclideanSq (G' u)
        linarith)
      hsub.eventuallyLE
  have hav0 : 0 ≤ ⨍ x in ball (0 : Vec d) ((1 + d) * t), euclideanSq (G' x) :=
    setAverage_nonneg_of_nonneg fun x => zero_le_euclideanSq _
  have h4 := setIntegral_le_mul_of_sqrt_setAverage_le hlam hE hav0
  have h5 : ∫ u in ball (0 : Vec d) ((1 + d) * t), (2 + 2 * euclideanSq (G' u)) =
      2 * volume.real (ball (0 : Vec d) ((1 + d) * t)) +
        2 * ∫ u in ball (0 : Vec d) ((1 + d) * t), euclideanSq (G' u) := by
    rw [integral_add hc2 (hint.const_mul 2),
      integral_const_mul, setIntegral_const, smul_eq_mul, mul_comm]
  have hV : volume.real (ball (0 : Vec d) ((1 + d) * t)) =
      (1 + d) ^ d * volume.real (ball z t) := by
    rw [volume_real_ball_eq_mul 0 hlam, volume_real_ball_eq_mul z ht, mul_pow]
    ring
  rw [h1]
  have hfin : 2 * volume.real (ball (0 : Vec d) ((1 + d) * t)) +
      2 * (C ^ 2 * volume.real (ball (0 : Vec d) ((1 + d) * t))) =
      2 * (1 + C ^ 2) * (1 + d) ^ d * volume.real (ball z t) := by
    rw [hV]
    ring
  linarith

/-- **The bound of (3.86) used in Lemma 4.13, Step 4** (AKM 8957-8960): there is `K(d, Λ)` such
that for every `σ ∈ (0, d)` there is `C_σ` with: for every law, homogenization data `S` and center
`z` there is a scale `Y ≥ 1`, `Y = O_σ(C_σ)` (the scale of Lemma 3.17 translated to `z`), with
`∫ Φ_{z,r} |e + ∇φ_e|² ≤ K` for `|e| = 1` and `r ≥ Y`, almost surely.

The proof is the printed one: Lemma 3.17, (3.86) (`lemma_3_17`), at the scale of Theorem 3.8.
Filled gap: (3.86) is moved to `z` by stationarity (`integral_ball_euclideanSq_add_le_l413`), and
passed from the balls `B_t(z)`, `t ≥ r`, to `L²(Φ_{z,r})` by the dyadic annuli of the heat kernel
(`integral_heatKernel_mul_le_of_ball_growth_univ`, `k = 0`). -/
theorem integral_heatKernel_mul_sq_correctedField_le_l413 (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) :
    ∃ K : ℝ, 0 < K ∧ ∀ σ : ℝ, 0 < σ → σ < d → ∃ Cσ : ℝ, 0 < Cσ ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P → ∀ S : HomogenizationData P,
        ∀ z : Vec d, ∃ Y : CoefficientField d Λ → ℝ, OsBound P Y σ Cσ ∧ (∀ a, 1 ≤ Y a) ∧
          ∀ e : Vec d, euclideanNorm e = 1 → ∀ᵐ a ∂P, ∀ r : ℝ, Y a ≤ r →
            ∫ y, heatKernel z r y * euclideanNorm (correctedField S a e y) ^ 2 ≤ K := by
  obtain ⟨_β, C, _ε, _D, _α, -, -, -, -, -, h317⟩ := lemma_3_17 d hd Λ hΛ
  set A : ℝ := 2 * (1 + C ^ 2) * (1 + d) ^ d with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨max (heatShellConstant d 0 * A) 1, lt_max_of_lt_right one_pos, fun σ hσ hσd => ?_⟩
  obtain ⟨_δ, _A', _Cα, Cs, -, -, -, -, hCs, hP317⟩ := h317 σ hσ hσd
  refine ⟨Cs, hCs, fun P hP S z => ?_⟩
  obtain ⟨X, _Y, hXos, hX1, -, hXae⟩ := hP317 P hP S
  obtain ⟨m, hm⟩ := exists_latticeShift_near z
  have hT : MeasurePreserving (translate (latticeShift m)) P P :=
    ⟨measurable_translateCoefficient _, hP.2.1 m⟩
  refine ⟨fun a => X (translate (latticeShift m) a), hXos.comp_measurePreserving hT,
    fun a => hX1 _, fun e he => ?_⟩
  have h8 := hT.quasiMeasurePreserving.ae hXae
  have hlocT :=
    hT.quasiMeasurePreserving.ae (S.linearize.corrector e).locally_square_integrable
  have hen := hasGaussianCorrectorEnergy_of_lawHypotheses hd hΛ hP S
  have he2 : euclideanSq e = 1 := by rw [← euclideanNorm_sq, he]; norm_num
  filter_upwards [h8, hlocT, (S.linearize.corrector e).stationary m, hen,
    (S.linearize.corrector e).locally_square_integrable] with a h8a hlocTa hsta hena hloca
  intro r hr
  have hr1 : 1 ≤ r := (hX1 _).trans hr
  have hr0 : 0 < r := by linarith
  have hgm : ∀ b : CoefficientField d Λ,
      Measurable fun x => (S.linearize.corrector e).grad b x := fun b =>
    (S.linearize.corrector e).measurable_grad.comp (measurable_const.prodMk measurable_id)
  have hG : ∀ᵐ x, (S.linearize.corrector e).grad a x =
      (S.linearize.corrector e).grad (translate (latticeShift m) a) (x - latticeShift m) := by
    have := (measurePreserving_sub_right volume (latticeShift m)).quasiMeasurePreserving.ae hsta
    filter_upwards [this] with x hx
    simpa only [sub_add_cancel] using hx
  have hfx : ∀ x, euclideanNorm (correctedField S a e x) ^ 2 =
      euclideanSq (e + (S.linearize.corrector e).grad a x) := by
    intro x
    rw [euclideanNorm_sq, HomogenizationData.linearize_grad_eq_sub]
    congr 1
    abel
  -- (3.86) on the balls `B_t(z)`, `t ≥ r`
  have hgrowth : ∀ t : ℝ, r ≤ t → ∫ x in ball z t, euclideanNorm (correctedField S a e x) ^ 2 ≤
      A * (t / r) ^ 0 * volume.real (ball z t) := by
    intro t ht
    have ht1 : 1 ≤ t := hr1.trans ht
    have ht0 : 0 < t := by linarith
    have hlam : 0 < (1 + (d : ℝ)) * t := by positivity
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have htlam : t ≤ (1 + (d : ℝ)) * t := le_mul_of_one_le_left ht0.le (by linarith)
    have hXt : X (translate (latticeShift m) a) ≤ (1 + d) * t := hr.trans (ht.trans htlam)
    have hzy : euclideanNorm (z - latticeShift m) ≤ d * t := by
      have : (d : ℝ) ≤ d * t := le_mul_of_one_le_right hd0 ht1
      linarith [hm]
    have hE := (h8a.2.2.1 ((1 + d) * t) hXt e he).2
    have hint := integrableOn_euclideanSq_of_memLp_l413 (hlocTa ((1 + d) * t) hlam).2
      (hgm (translate (latticeShift m) a))
    have h := integral_ball_euclideanSq_add_le_l413 he hG ht0 hzy hint hE
    rw [pow_zero, mul_one]
    simp_rw [hfx]
    exact h
  -- integrability on the balls and against the heat kernel
  have hfi : ∀ R : ℝ,
      IntegrableOn (fun x => euclideanNorm (correctedField S a e x) ^ 2) (ball z R) := by
    intro R
    have hz0 := zero_le_euclideanNorm z
    have hR' : 0 < euclideanNorm z + |R| + 1 := by linarith [abs_nonneg R, hz0]
    have hsub : ball z R ⊆ ball 0 (euclideanNorm z + |R| + 1) := by
      refine ball_subset_ball_of_add_le ?_
      rw [sub_zero]
      linarith [le_abs_self R]
    have hg := integrableOn_euclideanSq_of_memLp_l413 (hloca _ hR').2 (hgm a)
    have hc2 : IntegrableOn (fun _ : Vec d => (2 : ℝ))
        (ball (0 : Vec d) (euclideanNorm z + |R| + 1)) :=
      integrableOn_const (volume_ball_lt_top _ _).ne
    have hb : IntegrableOn (fun x => 2 + 2 * euclideanSq ((S.linearize.corrector e).grad a x))
        (ball z R) := (hc2.add (hg.const_mul 2)).mono_set hsub
    refine Integrable.mono' hb ((continuous_euclideanNorm.measurable.comp
      (measurable_correctedField_apply S a e)).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hfx]
    have := euclideanSq_add_le e ((S.linearize.corrector e).grad a x)
    rw [he2] at this
    linarith
  have hKf : Integrable
      (fun x => heatKernel z r x * euclideanNorm (correctedField S a e x) ^ 2) := by
    have hG2 := integrable_heatKernel_mul_euclideanSq_correctedField S z hr0
      (fun i => hena i z r hr0) e
    simpa only [euclideanNorm_sq] using hG2
  -- the dyadic annuli of the heat kernel
  have h := integral_heatKernel_mul_le_of_ball_growth_univ (fun x => sq_nonneg _) hr0 hKf hfi
    hA0 0 hgrowth
  exact h.trans (le_max_left _ _)

end QSH
