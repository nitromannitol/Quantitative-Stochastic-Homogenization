import QuantitativeStochasticHomogenization.Ch09.Sec01.Lemma99Step1Bound
import QuantitativeStochasticHomogenization.AppE.LemmaE8Bounds
import QuantitativeStochasticHomogenization.AppE.PropositionE1Gradient
import QuantitativeStochasticHomogenization.Ch09.Sec01.Lemma93Step1Local
import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma918Bridges
import QuantitativeStochasticHomogenization.AppE.LemmaE8Step2
import QuantitativeStochasticHomogenization.AppE.LemmaE8Every
import QuantitativeStochasticHomogenization.Ch04.Opening.Theorem41
import QuantitativeStochasticHomogenization.Ch04.Sec03.TrialGapCore
import QuantitativeStochasticHomogenization.Ch06.Sec02.Lemma68b
import QuantitativeStochasticHomogenization.Ch01.Sec04.Proposition110Core
import QuantitativeStochasticHomogenization.Ch03.Sec04.GaussianCorrectorBounds

/-!
# Lemma 9.9, Step 2: the cover and the pairing against `∇P̄(s, x − ·)`

Armstrong–Kuusi–Mourrat, proof of Lemma 9.9, Step 2 ((9.43), AKM.txt 22563-22566), with the fill
(F2) of erratum L99-step2 and its refinement (ruling L99-F2far, lc-chk2, confirmed by lc-coord2).

ROUTE DEVIATION (erratum L99-step2): printed justification of (9.43) incomplete: (8.71) needs
Y(z′) ⩽ r ⩽ √t/2 at all centres; fill by the reach envelope (F1) in 9.9's own Y and the cover (F2).
(F2) far region corrected (lc-chk2 ruling L99-F2far): (F1) does not control X_σ(z′), so ∇φ_k and the
corrector increment are bounded on B_{√t/8}(z′) ⊆ B_{2|z′−y|}(y) by (3.86) and Lemma 3.17 at the
centre y, above X_σ(y) ⩽ √t; fixed radius √t/8 on the whole cover; ∇P by Lemma 8.2 + (E.7).

* `lintegral_lintegral_ball_eq`: the cover by all balls `B_ρ(z′)` (Fubini; overlap exactly one), the
form
  of (F2)'s "cover with bounded overlap" confirmed in ruling L99-F2far;
* `lintegral_mul_le_of_ball`: the `L¹`–sup pairing on each ball of the cover;
* `gaussianDecay_add_le`: the ball shift of the Gaussian, `|w|² ⩽ (1+η)|w+u|² + (1+η⁻¹)|u|²`;
* `lintegral_pairing_le`: with `ρ = √t/8` and `t ⩽ s` (L99-ts), an `L̲²` bound `A G_{α₁}(t, z′ − y)`
on every
  ball of the cover gives `∫ F |∇P̄(s, x − ·)| ⩽ C A B G_{α₁}(t + s, y − x)` (the Gaussian
  convolution `lintegral_heatKernel_mul_gaussianDecay`);
* `lintegral_near_le`: the near balls, (8.71) at `r = √t/2` restricted to `B_{√t/8}(z′)` (not (8.71)
at
  `r = √t/8`), as ruling L99-F2far requires;
* `euclideanNorm_greenTwoScaleExpansionGrad_le`, `exists_far_gradH_le`: `∇ₓH` on the far balls
  `B_{√t/8}(z′) ⊆ B_R(y)`, `R ⩾ √t ⩾ X_σ(y)`, by (3.86) and Lemma 3.17 at the centre `y` (ruling
  L99-F2far);
* `exists_one_add_pow_mul_exp_le`, `exists_exp_neg_le_rpow_l99s`: the polynomial factors absorbed by
  the Gaussian and the far gain `e^{−ct} ⩽ C t^{−p}`, as printed in (F2);
* `exists_far_gradP_le`: `∇P` on the far balls by Lemma 8.2 at the time slice and (E.7) (ruling
L99-F2far);
* `exists_far_ball_le`: the far balls `|z′ − y| > R₀`, far threshold `K ⩾ 1/2` (`R₀ ⩾ √t/2`, so
  `B_{√t/8}(z′) ⊆ B_{2|z′−y|}(y)` and `2|z′ − y| ⩾ √t ⩾ X_σ(y)`; condition of lc-coord2 in ruling
  L99-F2far): `∇P` and `∇ₓH` combined, the polynomial factors absorbed and the far gain;
* `abs_integral_le_of_ball`: the pairing against `∇P̄(s, x − ·)`;
* `exists_step2_bound`: Step 2, `|∫ (a − ā)(∇ₓP − ∇ₓH)(t, ·, y) · ∇P̄(s, x − ·)|` bounded by the
right side of
  (9.40) ((9.43) read as the right side of (9.40), erratum L99-step2), for `t ⩽ s`.
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

namespace Lemma99Step2

variable {d : ℕ}

theorem measurableSet_ball_pair (ρ : ℝ) :
    MeasurableSet {p : Vec d × Vec d | euclideanNorm (p.2 - p.1) < ρ} :=
  (isOpen_lt (continuous_euclideanNorm.comp (continuous_snd.sub continuous_fst))
    continuous_const).measurableSet

/-- **The cover by all balls of radius `ρ`** (Fubini; overlap exactly one):
`∫_{z'} ∫_{B_ρ(z')} h = |B_ρ| ∫ h`. -/
theorem lintegral_lintegral_ball_eq {ρ : ℝ} (hρ : 0 < ρ) {h : Vec d → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ z', ∫⁻ z in ball z' ρ, h z = volume (ball (0 : Vec d) ρ) * ∫⁻ z, h z := by
  have hS := measurableSet_ball_pair (d := d) ρ
  have hind : ∀ z', ∫⁻ z in ball z' ρ, h z =
      ∫⁻ z, {p : Vec d × Vec d | euclideanNorm (p.2 - p.1) < ρ}.indicator
        (fun p => h p.2) (z', z) := fun z' => by
    rw [← lintegral_indicator (measurableSet_ball' z' ρ)]
    rfl
  simp_rw [hind]
  rw [lintegral_lintegral_swap
      (f := fun z' z => {p : Vec d × Vec d | euclideanNorm (p.2 - p.1) < ρ}.indicator
        (fun p => h p.2) (z', z)) (by exact ((hh.comp measurable_snd).indicator hS).aemeasurable)]
  rw [← lintegral_const_mul' _ _ (volume_ball_lt_top 0 ρ).ne]
  refine lintegral_congr fun z => ?_
  have h1 : ∀ z', {p : Vec d × Vec d | euclideanNorm (p.2 - p.1) < ρ}.indicator
      (fun p => h p.2) (z', z) = (ball z ρ).indicator (fun _ => h z) z' := fun z' => by
    simp only [Set.indicator, Set.mem_ofPred_eq, ball]
    rw [euclideanNorm_sub_comm z z']
    exact if_congr Iff.rfl rfl rfl
  simp_rw [h1]
  rw [lintegral_indicator (measurableSet_ball' z ρ), setLIntegral_const, E8.volume_ball_center z hρ,
    mul_comm]

/-- **The `L¹`–sup pairing on the cover** (the near and far regions of (F2), ruling L99-F2far):
if `∫_{B_ρ(z')} F² ⩽ |B_ρ| M(z')²` and `g ⩽ N(z')` on `B_ρ(z')` for every centre `z'`, then
`∫ F g ⩽ ∫ M N`. -/
theorem lintegral_mul_le_of_ball {ρ : ℝ} (hρ : 0 < ρ) {F g M N : Vec d → ℝ} (hF : Measurable F) (hF0
    : ∀ z, 0 ≤ F z)
    (hg : Measurable g) (hM0 : ∀ z', 0 ≤ M z')
    (hM : ∀ z', ∫⁻ z in ball z' ρ, ENNReal.ofReal (F z ^ 2) ≤
      ENNReal.ofReal (volume.real (ball (0 : Vec d) ρ) * M z' ^ 2))
    (hN : ∀ z', ∀ z ∈ ball z' ρ, g z ≤ N z') :
    ∫⁻ z, ENNReal.ofReal (F z) * ENNReal.ofReal (g z) ≤
      ∫⁻ z', ENNReal.ofReal (M z') * ENNReal.ofReal (N z') := by
  set V := volume (ball (0 : Vec d) ρ) with hV
  have hV0 : V ≠ 0 := volume_ball_ne_zero' 0 hρ
  have hVt : V ≠ ⊤ := (volume_ball_lt_top 0 ρ).ne
  have hmeas : Measurable fun z => ENNReal.ofReal (F z) * ENNReal.ofReal (g z) :=
    (ENNReal.measurable_ofReal.comp hF).mul (ENNReal.measurable_ofReal.comp hg)
  have key : ∀ z', ∫⁻ z in ball z' ρ, ENNReal.ofReal (F z) * ENNReal.ofReal (g z) ≤
      V * (ENNReal.ofReal (M z') * ENNReal.ofReal (N z')) := fun z' => by
    calc ∫⁻ z in ball z' ρ, ENNReal.ofReal (F z) * ENNReal.ofReal (g z)
        ≤ ∫⁻ z in ball z' ρ, ENNReal.ofReal (F z) * ENNReal.ofReal (N z') :=
          setLIntegral_mono' (measurableSet_ball' z' ρ) fun z hz =>
            mul_le_mul_right (ENNReal.ofReal_le_ofReal (hN z' z hz)) _
      _ = (∫⁻ z in ball z' ρ, ENNReal.ofReal (F z) * 1) * ENNReal.ofReal (N z') := by
          rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]; simp
      _ ≤ ((∫⁻ z in ball z' ρ, ENNReal.ofReal (F z) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
            (∫⁻ z in ball z' ρ, (1 : ℝ≥0∞) ^ (2 : ℝ)) ^ (1 / (2 : ℝ))) * ENNReal.ofReal (N z') := by
          gcongr
          exact ENNReal.lintegral_mul_le_Lp_mul_Lq _ Real.HolderConjugate.two_two
            (ENNReal.measurable_ofReal.comp hF).aemeasurable aemeasurable_const
      _ ≤ ((V * ENNReal.ofReal (M z' ^ 2)) ^ (1 / (2 : ℝ)) * V ^ (1 / (2 : ℝ))) *
            ENNReal.ofReal (N z') := by
          gcongr
          · calc ∫⁻ z in ball z' ρ, ENNReal.ofReal (F z) ^ (2 : ℝ)
                = ∫⁻ z in ball z' ρ, ENNReal.ofReal (F z ^ 2) := by
                  refine lintegral_congr fun z => ?_
                  rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (hF0 z)]
              _ ≤ _ := hM z'
              _ = V * ENNReal.ofReal (M z' ^ 2) := by
                  rw [ENNReal.ofReal_mul measureReal_nonneg, measureReal_def,
                    ENNReal.ofReal_toReal hVt]
          · simp [E8.volume_ball_center z' hρ, hV]
      _ = V * (ENNReal.ofReal (M z') * ENNReal.ofReal (N z')) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.ofReal_rpow_of_nonneg
            (sq_nonneg _) (by norm_num), ← Real.sqrt_eq_rpow, Real.sqrt_sq (hM0 z')]
          have hVV : V ^ (1 / (2 : ℝ)) * V ^ (1 / (2 : ℝ)) = V := by
            rw [← ENNReal.rpow_add _ _ hV0 hVt]; norm_num
          calc V ^ (1 / (2 : ℝ)) * ENNReal.ofReal (M z') * V ^ (1 / (2 : ℝ)) * ENNReal.ofReal (N z')
              = (V ^ (1 / (2 : ℝ)) * V ^ (1 / (2 : ℝ))) * (ENNReal.ofReal (M z') *
                  ENNReal.ofReal (N z')) := by ring
            _ = _ := by rw [hVV]
  have hsum := lintegral_lintegral_ball_eq hρ hmeas
  have h2 : V * ∫⁻ z, ENNReal.ofReal (F z) * ENNReal.ofReal (g z) ≤
      V * ∫⁻ z', ENNReal.ofReal (M z') * ENNReal.ofReal (N z') := by
    rw [← hsum, ← lintegral_const_mul' _ _ hVt]
    exact lintegral_mono key
  exact (ENNReal.mul_le_mul_iff_right hV0 hVt).1 h2

/-- **The ball shift of the Gaussian**: `G_γ(τ, w + u) ⩽ e^{γ|u|²/(4ητ)} G_{γ/(1+η)}(τ, w)`. -/
theorem gaussianDecay_add_le {γ τ η : ℝ} (hγ : 0 ≤ γ) (hτ : 0 < τ) (hη : 0 < η) (w u : Vec d) :
    gaussianDecay γ τ (w + u) ≤
      Real.exp (γ * euclideanSq u / (4 * η * τ)) * gaussianDecay (γ / (1 + η)) τ w := by
  have h := PropositionE1.euclideanSq_add_le_weighted hη (w + u) (-u)
  rw [add_neg_cancel_right] at h
  have hneg : euclideanSq (-u) = euclideanSq u := by
    unfold euclideanSq dot; simp
  rw [hneg] at h
  unfold gaussianDecay
  rw [mul_left_comm, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  have hη1 : 0 < 1 + η := by linarith
  have this : euclideanSq w / (1 + η) ≤ euclideanSq (w + u) + euclideanSq u / η := by
    rw [div_le_iff₀ hη1]
    have : (1 + η⁻¹) * euclideanSq u = (1 + η) * (euclideanSq u / η) := by field_simp; ring
    nlinarith
  have hdiff : γ * euclideanSq u / (4 * η * τ) + -(γ / (1 + η) * euclideanSq w) / (4 * τ) -
      -(γ * euclideanSq (w + u)) / (4 * τ) =
      γ * (euclideanSq (w + u) + euclideanSq u / η - euclideanSq w / (1 + η)) / (4 * τ) := by
    field_simp; ring
  have h0 : 0 ≤ γ * (euclideanSq (w + u) + euclideanSq u / η - euclideanSq w / (1 + η)) / (4 * τ) :=
    div_nonneg (mul_nonneg hγ (by linarith)) (by positivity)
  linarith

/-- **The pairing against `∇P̄(s, x − ·)` on the cover** (Step 2, (F2) with ruling L99-F2far, fixed
radius `ρ = √t/8`): if on every ball `B_ρ(z')` the `L̲²` norm of `F` is at most
`A G_{α₁}(t, z' − y)` and `g ⩽ B G_{(1+η)α₁}(s, x − ·)`, then for `t ⩽ s`,
`∫ F g ⩽ A B e^{(1+η)α₁/(256η)} (4π/α₁)^{d/2} G_{α₁}(t + s, y − x)`. -/
theorem lintegral_pairing_le {t s α₁ η A B : ℝ} (ht : 0 < t) (hts : t ≤ s) (hα₁ : 0 < α₁) (hη : 0 <
    η)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (x y : Vec d) {F g : Vec d → ℝ} (hF : Measurable F) (hF0 : ∀ z, 0 ≤ F
        z)
    (hg : Measurable g)
    (hFb : ∀ z', ∫⁻ z in ball z' (Real.sqrt t / 8), ENNReal.ofReal (F z ^ 2) ≤
      ENNReal.ofReal (volume.real (ball (0 : Vec d) (Real.sqrt t / 8)) *
        (A * gaussianDecay α₁ t (z' - y)) ^ 2))
    (hgb : ∀ z, g z ≤ B * gaussianDecay ((1 + η) * α₁) s (x - z)) :
    ∫⁻ z, ENNReal.ofReal (F z) * ENNReal.ofReal (g z) ≤
      ENNReal.ofReal (A * B * Real.exp ((1 + η) * α₁ / (256 * η)) * (4 * Real.pi / α₁) ^
          ((d : ℝ) / 2) *
        gaussianDecay α₁ (t + s) (y - x)) := by
  have hs : 0 < s := ht.trans_le hts
  have hρ : 0 < Real.sqrt t / 8 := by positivity
  set E := Real.exp ((1 + η) * α₁ / (256 * η)) with hE
  have hG0 : ∀ τ, 0 < τ → ∀ w : Vec d, 0 ≤ gaussianDecay α₁ τ w := fun τ hτ w =>
    gaussianDecay_nonneg hτ w
  have hshift : ∀ z', ∀ z ∈ ball z' (Real.sqrt t / 8), g z ≤ B * E * gaussianDecay α₁ s (x - z') :=
    fun z' z hz => by
    refine (hgb z).trans ?_
    have hu : euclideanSq (z' - z) ≤ t / 64 := by
      have h1 : euclideanNorm (z' - z) < Real.sqrt t / 8 := by
        rw [euclideanNorm_sub_comm]; exact hz
      rw [← sq_euclideanNorm]
      have h0 := euclideanNorm_nonneg (z' - z)
      calc euclideanNorm (z' - z) ^ 2 ≤ (Real.sqrt t / 8) ^ 2 := by gcongr
        _ = t / 64 := by rw [div_pow, Real.sq_sqrt ht.le]; norm_num
    have h := gaussianDecay_add_le (γ := (1 + η) * α₁) (τ := s) (by positivity) hs hη (x - z') (z' -
        z)
    rw [show x - z' + (z' - z) = x - z by abel, show (1 + η) * α₁ / (1 + η) = α₁ by
      field_simp] at h
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_right ?_ (hG0 _ hs _))) hB
    rw [hE]
    refine Real.exp_le_exp.2 ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : euclideanSq (z' - z) ≤ s / 64 := hu.trans (by linarith)
    have h0 : 0 ≤ (1 + η) * α₁ := by positivity
    nlinarith [mul_le_mul_of_nonneg_left this h0]
  have hmain := lintegral_mul_le_of_ball hρ hF hF0 hg (M := fun z' => A * gaussianDecay α₁ t
      (z' - y))
    (N := fun z' => B * E * gaussianDecay α₁ s (x - z')) (fun z' => mul_nonneg hA
        (hG0 _ ht _)) hFb hshift
  refine hmain.trans (le_of_eq ?_)
  set K := (4 * Real.pi / α₁) ^ ((d : ℝ) / 2) with hK
  have hK0 : 0 ≤ K := by positivity
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hpt : ∀ z', ENNReal.ofReal (A * gaussianDecay α₁ t (z' - y)) *
      ENNReal.ofReal (B * E * gaussianDecay α₁ s (x - z')) =
      ENNReal.ofReal (A * B * E * K) * (ENNReal.ofReal (euclideanHeatKernel (t / α₁) (y - z')) *
        ENNReal.ofReal (gaussianDecay α₁ s (z' - x))) := fun z' => by
    have hΦ := euclideanHeatKernel_nonneg (d := d) (div_pos ht hα₁).le (y - z')
    rw [← ENNReal.ofReal_mul (mul_nonneg hA (hG0 _ ht _)), ← ENNReal.ofReal_mul hΦ,
      ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (mul_nonneg hA hB) hE0) hK0)]
    congr 1
    rw [gaussianDecay_eq_mul_euclideanHeatKernel hα₁ ht, Lemma99Step1.euclideanHeatKernel_sub_comm,
      Lemma99Step1.gaussianDecay_sub_comm _ _ x z']
    ring
  simp_rw [hpt]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_heatKernel_mul_gaussianDecay hα₁ ht hs x y,
    ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (mul_nonneg hA hB) hE0) hK0)]

/-- **`∇P` on the far balls** ((F2) far region, ruling L99-F2far: "∇P by Lemma 8.2 + (E.7)"):
Lemma 8.2 at the time slice (`exists_lintegral_ball_slice_le_of_osc`) on `B_{√t/8}(z′)`, with the
sup of `|P|` on `B_{√t/2}(z′) × [3t/4, t]` from the Aronson bound (E.7)
(`Lemma918Bridges.green_gaussian_bound`) and the ball shift; written for `∇_yP(t, y, ·)`, which is
`∇ₓP(t, ·, y)` almost everywhere (E.3). -/
theorem exists_far_gradP_le (hd : 0 < d) {Λ : ℝ} (hΛ : 1 ≤ Λ) (hE1 : propositionE1_statement d Λ) :
    ∃ CA : ℝ → ℝ, ∃ K : ℝ, 0 < K ∧ ∀ (a : CoefficientField d Λ) (G : ℝ → Vec d → Vec d → ℝ)
      (DxG DyG : ℝ → Vec d → Vec d → Vec d), IsParabolicGreenFunction a G DxG DyG →
      Measurable (fun p : ℝ × Vec d × Vec d => DyG p.1 p.2.1 p.2.2) →
      (∀ t : ℝ, 0 < t → ∀ x : Vec d, HasWeakGradient univ (G t x) (DyG t x)) →
      ∀ α η : ℝ, 0 < α → α < Λ⁻¹ → 0 < η → ∀ t : ℝ, 0 < t → ∀ y z' : Vec d,
      ∫⁻ z in ball z' (Real.sqrt t / 8), ENNReal.ofReal (euclideanSq (DyG t y z)) ≤
        ENNReal.ofReal (volume.real (ball (0 : Vec d) (Real.sqrt t / 8)) *
          (8 * K * max (CA α) 0 * (4 / 3) ^ ((d : ℝ) / 2) * Real.exp (α / (16 * η)) *
            t ^ (-(1 / 2 : ℝ)) * gaussianDecay (α / (1 + η)) t (z' - y)) ^ 2) := by
  obtain ⟨CA, hCA⟩ := Lemma918Bridges.green_gaussian_bound hE1
  obtain ⟨K, hK, hsl⟩ := exists_lintegral_ball_slice_le_of_osc (d := d) hΛ hd
  refine ⟨CA, K, hK, fun a G DxG DyG hG hm hsg α η hα hαΛ hη t ht y z' => ?_⟩
  set R := Real.sqrt t / 8 with hR
  have hR0 : 0 < R := by positivity
  have hsqt : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  have h4R : (4 * R) ^ 2 < t := by
    have : (4 * R) ^ 2 = t / 4 := by rw [hR]; ring_nf; rw [hsqt]
    rw [this]; linarith
  set M := max (CA α) 0 * (4 / 3) ^ ((d : ℝ) / 2) * Real.exp (α / (16 * η)) *
    gaussianDecay (α / (1 + η)) t (z' - y) with hM
  have hM0 : 0 ≤ M := by
    have := gaussianDecay_nonneg (α := α / (1 + η)) ht (z' - y)
    positivity
  have hv := hG.solves_snd y
  have hDm : Measurable fun z : Vec d × ℝ => DyG z.2 y z.1 :=
    hm.comp (measurable_snd.prodMk (measurable_const.prodMk measurable_fst))
  have hosc : ∀ z ∈ ball z' (4 * R), ∀ s ∈ Icc (t - (4 * R) ^ 2) t, |G s y z - 0| ≤ M := by
    intro z hz s hs
    have hs4 : (4 * R) ^ 2 = t / 4 := by rw [hR]; ring_nf; rw [hsqt]
    rw [hs4] at hs
    obtain ⟨hs1, hs2⟩ := hs
    have hs0 : 0 < s := by linarith
    rw [sub_zero]
    refine (hCA a G DxG DyG hG α hα hαΛ s hs0 y z).trans ?_
    -- s^{-d/2} ≤ (4/3)^{d/2} t^{-d/2}, exp(-α|w|²/4s) ≤ exp(-α|w|²/4t)
    have hpow : s ^ (-(d : ℝ) / 2) ≤ (4 / 3) ^ ((d : ℝ) / 2) * t ^ (-(d : ℝ) / 2) := by
      have h34 : 3 * t / 4 ≤ s := by linarith
      calc s ^ (-(d : ℝ) / 2) ≤ (3 * t / 4) ^ (-(d : ℝ) / 2) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) h34 (by
              have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
              linarith)
        _ = (4 / 3) ^ ((d : ℝ) / 2) * t ^ (-(d : ℝ) / 2) := by
            rw [show 3 * t / 4 = (4 / 3)⁻¹ * t by ring, Real.mul_rpow (by norm_num) ht.le,
              Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
            ring_nf
    have hexp : Real.exp (-(α * euclideanSq (y - z)) / (4 * s)) ≤
        Real.exp (-(α * euclideanSq (z - y)) / (4 * t)) := by
      rw [Lemma99Step1.euclideanSq_sub_comm_l99 y z]
      refine Real.exp_le_exp.2 ?_
      have hq := mul_nonneg hα.le (euclideanSq_nonneg (z - y))
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hshift := gaussianDecay_add_le (γ := α) (τ := t) hα.le ht hη (z' - y) (z - z')
    rw [show z' - y + (z - z') = z - y by abel] at hshift
    have hzz : euclideanSq (z - z') ≤ t / 4 := by
      have h1 : euclideanNorm (z - z') < Real.sqrt t / 2 := by
        have : 4 * R = Real.sqrt t / 2 := by rw [hR]; ring
        rw [← this]; exact hz
      rw [← sq_euclideanNorm]
      calc euclideanNorm (z - z') ^ 2 ≤ (Real.sqrt t / 2) ^ 2 := by
            gcongr; exact euclideanNorm_nonneg _
        _ = t / 4 := by rw [div_pow, hsqt]; norm_num
    have hE : Real.exp (α * euclideanSq (z - z') / (4 * η * t)) ≤ Real.exp (α / (16 * η)) := by
      refine Real.exp_le_exp.2 ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hzz hα.le]
    have hG1 : t ^ (-(d : ℝ) / 2) * Real.exp (-(α * euclideanSq (z - y)) / (4 * t)) ≤
        Real.exp (α / (16 * η)) * gaussianDecay (α / (1 + η)) t (z' - y) :=
      hshift.trans (mul_le_mul_of_nonneg_right hE (gaussianDecay_nonneg ht _))
    have hCAm : CA α ≤ max (CA α) 0 := le_max_left _ _
    have hmax0 : 0 ≤ max (CA α) 0 := le_max_right _ _
    calc CA α * (s ^ (-(d : ℝ) / 2) * Real.exp (-(α * euclideanSq (y - z)) / (4 * s)))
        ≤ max (CA α) 0 * (s ^ (-(d : ℝ) / 2) * Real.exp (-(α * euclideanSq (y - z)) / (4 * s))) :=
          mul_le_mul_of_nonneg_right hCAm (by positivity)
      _ ≤ max (CA α) 0 * ((4 / 3) ^ ((d : ℝ) / 2) * t ^ (-(d : ℝ) / 2) *
            Real.exp (-(α * euclideanSq (z - y)) / (4 * t))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hpow hexp (by positivity) (by positivity)) hmax0
      _ = max (CA α) 0 * (4 / 3) ^ ((d : ℝ) / 2) *
            (t ^ (-(d : ℝ) / 2) * Real.exp (-(α * euclideanSq (z - y)) / (4 * t))) := by ring
      _ ≤ max (CA α) 0 * (4 / 3) ^ ((d : ℝ) / 2) *
            (Real.exp (α / (16 * η)) * gaussianDecay (α / (1 + η)) t (z' - y)) :=
          mul_le_mul_of_nonneg_left hG1 (by positivity)
      _ = M := by rw [hM]; ring
  have h := hsl a (fun z => G z.2 y z.1) (fun z => DyG z.2 y z.1) hv hDm t z' R hR0 h4R
    (hsg t ht y) 0 M hM0 hosc
  refine h.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  congr 1
  have hRinv : K * M / R = 8 * K * M * t ^ (-(1 / 2 : ℝ)) := by
    rw [hR, Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow]
    field_simp
  rw [hRinv, hM]
  ring

/-- `|B_{4ρ}| = 4^d |B_ρ|`. -/
theorem volume_ball_four_mul {ρ : ℝ} (hρ : 0 < ρ) :
    volume.real (ball (0 : Vec d) (4 * ρ)) = 4 ^ d * volume.real (ball (0 : Vec d) ρ) := by
  rw [measureReal_def, measureReal_def, E8.volume_ball_eq_pow 0 (by positivity : (0:ℝ) < 4 * ρ),
    E8.volume_ball_eq_pow 0 hρ, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity), mul_pow]
  ring

/-- **The near balls** ((F2) near region, ruling L99-F2far): (8.71) at `r = √t/2` restricted to
`B_{√t/8}(z′) ⊆ B_{√t/2}(z′)`, at the cost `4^{d/2}` in `L̲²`. -/
theorem lintegral_near_le {t m : ℝ} (ht : 0 < t) (hm0 : 0 ≤ m) {f : Vec d → Vec d} (z' : Vec d)
    (hf : ∀ i, MemLp (fun z => f z i) 2 (volume.restrict (ball z' (Real.sqrt t / 2))))
    (hrms : vectorRms volume (ball z' (Real.sqrt t / 2)) f ≤ m) :
    ∫⁻ z in ball z' (Real.sqrt t / 8), ENNReal.ofReal (euclideanSq (f z)) ≤
      ENNReal.ofReal (volume.real (ball (0 : Vec d) (Real.sqrt t / 8)) * (2 ^ d * m) ^ 2) := by
  have hρ : 0 < Real.sqrt t / 8 := by positivity
  have hsub : ball z' (Real.sqrt t / 8) ⊆ ball z' (Real.sqrt t / 2) := fun z (hz : euclideanNorm _ <
      _) =>
    show euclideanNorm _ < _ by linarith [Real.sqrt_nonneg t]
  have h := E8.lintegral_euclideanSq_le_of_vectorRms_le (volume_ball_lt_top z' _).ne hf hm0 hrms
  refine (lintegral_mono_set hsub).trans (h.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_)))
  rw [measureReal_def, E8.volume_ball_center z' (by positivity), ← measureReal_def,
    show Real.sqrt t / 2 = 4 * (Real.sqrt t / 8) by ring, volume_ball_four_mul hρ,
    show (4 : ℝ) ^ d = (2 ^ d) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
  ring

/-- **The pointwise bound of `∇ₓH`** (8.68): with `|∂_iP̄(t)| ⩽ C_g t^{-1/2}G_β(t)` and
`|∂_i∂_jP̄(t)| ⩽ C_2 t^{-1}G_β(t)`,
`|∇ₓH(t, z, y)| ⩽ d(C_g + C_2) t^{-1/2} G_β(t, z − y)`
`(1 + Σ_k |∇φ_k(z)| + t^{-1/2} Σ_k |φ_k(z) − c_k|)`. -/
theorem euclideanNorm_greenTwoScaleExpansionGrad_le (ā : Mat d) (φ : Vec d → Vec d → ℝ)
    (Dφ : Vec d → Vec d → Vec d) {β Cg C2 t : ℝ} (ht : 0 < t) (hCg : 0 ≤ Cg) (hC2 : 0 ≤ C2)
    (hPg : ∀ w i, |coordinateDerivative i (homogenizedHeatKernel ā t) w| ≤
      Cg * t ^ (-(1 / 2 : ℝ)) * gaussianDecay β t w)
    (hP2 : ∀ w i j, |coordinateDerivative i (coordinateDerivative j (homogenizedHeatKernel ā t)) w|
        ≤
      C2 * t ^ (-(1 : ℝ)) * gaussianDecay β t w) (z y : Vec d) :
    euclideanNorm (greenTwoScaleExpansionGrad ā φ Dφ t z y) ≤
      d * (Cg + C2) * t ^ (-(1 / 2 : ℝ)) * gaussianDecay β t (z - y) *
        (1 + ∑ k : Fin d, euclideanNorm (Dφ (unitVector k) z) +
          t ^ (-(1 / 2 : ℝ)) * ∑ k : Fin d,
            |φ (unitVector k) z - heatKernelConvolution t (φ (unitVector k)) y|) := by
  set G := gaussianDecay β t (z - y) with hG
  have hG0 : 0 ≤ G := gaussianDecay_nonneg ht _
  have hth : 0 ≤ t ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg ht.le _
  have htt : t ^ (-(1 : ℝ)) = t ^ (-(1 / 2 : ℝ)) * t ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_add ht]; norm_num
  have hgrad : ∀ (f : Vec d → ℝ) (B : ℝ), (∀ i, |coordinateDerivative i f (z - y)| ≤ B) →
      euclideanNorm (gradient f (z - y)) ≤ d * B := fun f B hB =>
    (euclideanNorm_le_sum_abs_apply _).trans ((Finset.sum_le_sum fun i _ => hB i).trans (by simp))
  have h0 := hgrad _ _ fun i => hPg (z - y) i
  have h2 : ∀ k : Fin d, euclideanNorm (gradient (coordinateDerivative k
      (homogenizedHeatKernel ā t)) (z - y)) ≤ d * (C2 * t ^ (-(1 : ℝ)) * G) := fun k =>
    hgrad _ _ fun i => hP2 (z - y) i k
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  unfold greenTwoScaleExpansionGrad
  refine (euclideanNorm_add_le _ _).trans ?_
  refine (add_le_add h0 ((euclideanNorm_sum_le _ _).trans (Finset.sum_le_sum fun k _ =>
    (euclideanNorm_add_le _ _).trans (add_le_add (le_of_eq (euclideanNorm_smul _ _))
      (le_of_eq (euclideanNorm_smul _ _)))))).trans ?_
  have hk : ∀ k : Fin d,
      |coordinateDerivative k (homogenizedHeatKernel ā t) (z - y)| * euclideanNorm (Dφ
          (unitVector k) z) +
        |φ (unitVector k) z - heatKernelConvolution t (φ (unitVector k)) y| *
          euclideanNorm (gradient (coordinateDerivative k (homogenizedHeatKernel ā t)) (z - y)) ≤
      d * (Cg + C2) * t ^ (-(1 / 2 : ℝ)) * G * (euclideanNorm (Dφ (unitVector k) z) +
        t ^ (-(1 / 2 : ℝ)) * |φ (unitVector k) z - heatKernelConvolution t (φ
            (unitVector k)) y|) := by
    intro k
    have hd1 : (1 : ℝ) ≤ d := by
      have : 0 < d := Fin.pos k
      exact_mod_cast this
    have e1 := mul_le_mul_of_nonneg_right (hPg (z - y) k) (euclideanNorm_nonneg
        (Dφ (unitVector k) z))
    have e2 := mul_le_mul_of_nonneg_left (h2 k)
      (abs_nonneg (φ (unitVector k) z - heatKernelConvolution t (φ (unitVector k)) y))
    rw [htt] at e2
    have hN := euclideanNorm_nonneg (Dφ (unitVector k) z)
    have hA := abs_nonneg (φ (unitVector k) z - heatKernelConvolution t (φ (unitVector k)) y)
    have hX1 : Cg * t ^ (-(1 / 2 : ℝ)) * G * euclideanNorm (Dφ (unitVector k) z) ≤
        d * (Cg + C2) * t ^ (-(1 / 2 : ℝ)) * G * euclideanNorm (Dφ (unitVector k) z) := by
      have : Cg ≤ d * (Cg + C2) := by nlinarith
      have := mul_le_mul_of_nonneg_right this
        (mul_nonneg (mul_nonneg hth hG0) hN)
      linarith [this]
    have hX2 : |φ (unitVector k) z - heatKernelConvolution t (φ (unitVector k)) y| *
        (d * (C2 * (t ^ (-(1 / 2 : ℝ)) * t ^ (-(1 / 2 : ℝ))) * G)) ≤
        d * (Cg + C2) * t ^ (-(1 / 2 : ℝ)) * G * (t ^ (-(1 / 2 : ℝ)) *
          |φ (unitVector k) z - heatKernelConvolution t (φ (unitVector k)) y|) := by
      have : d * C2 ≤ d * (Cg + C2) := by nlinarith
      have := mul_le_mul_of_nonneg_right this
        (mul_nonneg (mul_nonneg (mul_nonneg hth hth) hG0) hA)
      linarith [this]
    nlinarith
  calc d * (Cg * t ^ (-(1 / 2 : ℝ)) * G) + ∑ k : Fin d,
        (|coordinateDerivative k (homogenizedHeatKernel ā t) (z - y)| *
            euclideanNorm (Dφ (unitVector k) z) +
          |φ (unitVector k) z - heatKernelConvolution t (φ (unitVector k)) y| *
            euclideanNorm (gradient (coordinateDerivative k (homogenizedHeatKernel ā t)) (z - y)))
      ≤ d * (Cg + C2) * t ^ (-(1 / 2 : ℝ)) * G * 1 + ∑ k : Fin d,
          d * (Cg + C2) * t ^ (-(1 / 2 : ℝ)) * G * (euclideanNorm (Dφ (unitVector k) z) +
            t ^ (-(1 / 2 : ℝ)) * |φ (unitVector k) z - heatKernelConvolution t (φ
                (unitVector k)) y|) := by
        refine add_le_add ?_ (Finset.sum_le_sum fun k _ => hk k)
        nlinarith [mul_nonneg hth hG0, mul_nonneg hd0 (mul_nonneg hC2 (mul_nonneg hth hG0))]
    _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
        ring

/-- `|B_R| = (R/ρ)^d |B_ρ|`. -/
theorem volume_ball_scale {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R) :
    volume.real (ball (0 : Vec d) R) = (R / ρ) ^ d * volume.real (ball (0 : Vec d) ρ) := by
  rw [measureReal_def, measureReal_def, E8.volume_ball_eq_pow 0 hR, E8.volume_ball_eq_pow 0 hρ,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity), div_pow]
  field_simp

/-- **`∇ₓH` on the far balls** ((F2) far region, ruling L99-F2far): for `B_{√t/8}(z′) ⊆ B_R(y)` with
`R ⩾ √t ⩾ X`, `∇φ_k` by (3.86) at the centre `y` (Caccioppoli,
`corrector_grad_bound_of_correctorL2`) and the increment `φ_k − (φ_k ∗ Φ(t))(y)` by Lemma 3.17 at
`y` (`exists_ballAverage_sq_sub_le_l99`), with the pointwise bound of `∇ₓH` and the ball shift. -/
theorem exists_far_gradH_le (hd : 1 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (ā : Mat d) (cd : CorrectorData a ā)
      {β Cg C2 t η X θ K R : ℝ} (y z' : Vec d), 0 < t → 0 ≤ β → 0 < η → 0 ≤ Cg → 0 ≤ C2 →
      (∀ w i, |coordinateDerivative i (homogenizedHeatKernel ā t) w| ≤
        Cg * t ^ (-(1 / 2 : ℝ)) * gaussianDecay β t w) →
      (∀ w i j, |coordinateDerivative i (coordinateDerivative j (homogenizedHeatKernel ā t)) w| ≤
        C2 * t ^ (-(1 : ℝ)) * gaussianDecay β t w) →
      1 ≤ X → X ^ 2 ≤ t → 0 < θ → θ ≤ 1 → 0 ≤ K → CorrectorL2Above cd.φ y X θ K →
      Real.sqrt t ≤ R → ball z' (Real.sqrt t / 8) ⊆ ball y R →
      ∫⁻ z in ball z' (Real.sqrt t / 8),
          ENNReal.ofReal (euclideanSq (greenTwoScaleExpansionGrad ā cd.φ cd.Dφ t z y)) ≤
        ENNReal.ofReal (volume.real (ball (0 : Vec d) (Real.sqrt t / 8)) *
          (d * (Cg + C2) * Real.exp (β / (256 * η)) * t ^ (-(1 / 2 : ℝ)) *
            gaussianDecay (β / (1 + η)) t (z' - y)) ^ 2 *
          (3 * (1 + d ^ 2 * (8 * R / Real.sqrt t) ^ d *
            ((1 + Lemma415Energy.caccioppoliRmsConstant d Λ * (2 + max K 0 * 2)) ^ 2 +
              C * (R / Real.sqrt t) ^ (d + 2) * K ^ 2)))) := by
  obtain ⟨C, hC, hosc⟩ := Lemma99Step1.exists_ballAverage_sq_sub_le_l99 (d := d) hd
  refine ⟨C, hC, fun a ā cd β Cg C2 t η X θ K R y z' ht hβ hη hCg hC2 hPg hP2 hX hXt hθ0 hθ1 hK hL2
    hR hsub => ?_⟩
  set ρ := Real.sqrt t / 8 with hρdef
  have hρ : 0 < ρ := by positivity
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hR0 : 0 < R := hst.trans_le hR
  have hX0 : 0 < X := by linarith
  have hXR : X ≤ R := by
    have : X ≤ Real.sqrt t := Real.le_sqrt_of_sq_le hXt
    linarith
  have ht1 : 1 ≤ t := by nlinarith
  set Mc := 1 + Lemma415Energy.caccioppoliRmsConstant d Λ * (2 + max K 0 * 2) with hMc
  set Ae := d * (Cg + C2) * Real.exp (β / (256 * η)) * t ^ (-(1 / 2 : ℝ)) *
    gaussianDecay (β / (1 + η)) t (z' - y) with hAe
  have hAe0 : 0 ≤ Ae := by
    have := gaussianDecay_nonneg (α := β / (1 + η)) ht (z' - y)
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    positivity
  have hth : 0 ≤ t ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg ht.le _
  have hthsq : (t ^ (-(1 / 2 : ℝ))) ^ 2 = t⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le, ← Real.rpow_neg_one]; norm_num
  have hMc0 : 0 ≤ Mc := by
    have : 0 ≤ Lemma415Energy.caccioppoliRmsConstant d Λ := by
      unfold Lemma415Energy.caccioppoliRmsConstant; positivity
    rw [hMc]; positivity
  set c : Fin d → ℝ := fun k => heatKernelConvolution t (cd.φ (unitVector k)) y with hc
  -- the corrector bounds on `B_R(y)`
  have hD : ∀ k : Fin d, (∀ i, MemLp (fun z => cd.Dφ (unitVector k) z i) 2
      (volume.restrict (ball y R))) ∧ vectorRms volume (ball y R) (cd.Dφ (unitVector k)) ≤ Mc :=
    fun k => by
    have he := euclideanNorm_unitVector (d := d) k
    have hh := cd.corrector_h1 (unitVector k) he
    obtain ⟨hm, hb⟩ := corrector_grad_bound_of_correctorL2 hΛ a (unitVector k) hh.2
      (fun R hR => (hh.1 R hR).2) (cd.corrector_divergence (unitVector k) he) hX hθ0.le
      (fun r hr => hL2 r hr k) hXR
    refine ⟨hm, hb.trans (le_of_eq ?_)⟩
    rw [he, sum_abs_unitVector, hMc]
    ring
  have hDint : ∀ k : Fin d, ∫⁻ z in ball y R, ENNReal.ofReal (euclideanSq
      (cd.Dφ (unitVector k) z)) ≤
      ENNReal.ofReal (Mc ^ 2 * volume.real (ball (0 : Vec d) R)) := fun k => by
    have h := E8.lintegral_euclideanSq_le_of_vectorRms_le (volume_ball_lt_top y R).ne (hD k).1
      hMc0 (hD k).2
    rwa [measureReal_def, E8.volume_ball_center y hR0, ← measureReal_def] at h
  have hφint : ∀ k : Fin d, ∫⁻ z in ball y R, ENNReal.ofReal ((cd.φ (unitVector k) z - c k) ^ 2) ≤
      ENNReal.ofReal (volume.real (ball (0 : Vec d) R) *
        (C * (R / Real.sqrt t) ^ (d + 2) * (K * Real.sqrt t ^ (1 - θ)) ^ 2)) := fun k => by
    have hr1 : 1 ≤ R / Real.sqrt t := by rw [le_div_iff₀ hst]; linarith
    have h := hosc (cd.φ (unitVector k)) y X θ K t hθ0 hθ1 hK hX0 hXt (hL2.l2OscillationAbove k)
      (c k) (Or.inr rfl) (R / Real.sqrt t) hr1
    rw [div_mul_cancel₀ R hst.ne'] at h
    have hV0 : volume (ball y R) ≠ 0 := by
      rw [E8.volume_ball_center y hR0]; exact volume_ball_ne_zero' 0 hR0
    have hVt : volume (ball y R) ≠ ⊤ := (volume_ball_lt_top y R).ne
    rw [ENNReal.inv_mul_le_iff hV0 hVt] at h
    refine h.trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul measureReal_nonneg, measureReal_def, ← E8.volume_ball_center y hR0,
      ENNReal.ofReal_toReal hVt]
  -- the pointwise bound on `B_ρ(z′)`
  set S : Vec d → ℝ := fun z => 1 + ∑ k : Fin d, euclideanNorm (cd.Dφ (unitVector k) z) +
    t ^ (-(1 / 2 : ℝ)) * ∑ k : Fin d, |cd.φ (unitVector k) z - c k| with hS
  have hpt : ∀ z ∈ ball z' ρ,
      euclideanNorm (greenTwoScaleExpansionGrad ā cd.φ cd.Dφ t z y) ≤ Ae * S z := fun z hz => by
    have h1 := euclideanNorm_greenTwoScaleExpansionGrad_le ā cd.φ cd.Dφ ht hCg hC2 hPg hP2 z y
    have hshift := gaussianDecay_add_le (γ := β) (τ := t) hβ ht hη (z' - y) (z - z')
    rw [show z' - y + (z - z') = z - y by abel] at hshift
    have hzz : euclideanSq (z - z') ≤ t / 64 := by
      have h1 : euclideanNorm (z - z') < ρ := hz
      rw [← sq_euclideanNorm]
      calc euclideanNorm (z - z') ^ 2 ≤ ρ ^ 2 := by gcongr; exact euclideanNorm_nonneg _
        _ = t / 64 := by rw [hρdef, div_pow, Real.sq_sqrt ht.le]; norm_num
    have hE : Real.exp (β * euclideanSq (z - z') / (4 * η * t)) ≤ Real.exp (β / (256 * η)) := by
      refine Real.exp_le_exp.2 ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hzz hβ]
    have hG := hshift.trans (mul_le_mul_of_nonneg_right hE (gaussianDecay_nonneg ht _))
    have hS0 : 0 ≤ S z := by
      have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => euclideanNorm_nonneg (cd.Dφ
          (unitVector k) z)
      have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => abs_nonneg (cd.φ (unitVector k) z - c
          k)
      rw [hS]; positivity
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    refine h1.trans ?_
    rw [hAe]
    have := mul_le_mul_of_nonneg_left hG (mul_nonneg
        (mul_nonneg (mul_nonneg hd0 (add_nonneg hCg hC2)) hth) hS0)
    calc _ = d * (Cg + C2) * t ^ (-(1 / 2 : ℝ)) * S z * gaussianDecay β t (z -
        y) := by rw [hS]; ring
      _ ≤ d * (Cg + C2) * t ^ (-(1 / 2 : ℝ)) * S z *
          (Real.exp (β / (256 * η)) * gaussianDecay (β / (1 + η)) t (z' - y)) := by
        exact this
      _ = _ := by ring
  -- squared, in `ENNReal`
  set sqD : Fin d → Vec d → ℝ := fun k z => euclideanSq (cd.Dφ (unitVector k) z) with hsqD
  set sqφ : Fin d → Vec d → ℝ := fun k z => (cd.φ (unitVector k) z - c k) ^ 2 with hsqφ
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hpt2 : ∀ z ∈ ball z' ρ, ENNReal.ofReal (euclideanSq
      (greenTwoScaleExpansionGrad ā cd.φ cd.Dφ t z y)) ≤
      ENNReal.ofReal (3 * Ae ^ 2) + ENNReal.ofReal (3 * Ae ^ 2 * d) *
        (∑ k : Fin d, ENNReal.ofReal (sqD k z)) +
      ENNReal.ofReal (3 * Ae ^ 2 * d * t⁻¹) * ∑ k : Fin d, ENNReal.ofReal (sqφ k
          z) := fun z hz => by
    have hsD : ∀ k, 0 ≤ sqD k z := fun k => euclideanSq_nonneg _
    have hsφ : ∀ k, 0 ≤ sqφ k z := fun k => sq_nonneg _
    have hc0 : 0 ≤ 3 * Ae ^ 2 := by positivity
    have hc1 : 0 ≤ 3 * Ae ^ 2 * d := mul_nonneg hc0 hd0
    have hc2 : 0 ≤ 3 * Ae ^ 2 * d * t⁻¹ := mul_nonneg hc1 (inv_nonneg.2 ht.le)
    have hsumD : 0 ≤ ∑ k : Fin d, sqD k z := Finset.sum_nonneg fun k _ => hsD k
    have hsumφ : 0 ≤ ∑ k : Fin d, sqφ k z := Finset.sum_nonneg fun k _ => hsφ k
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => hsD k, ← ENNReal.ofReal_sum_of_nonneg fun k _ =>
        hsφ k,
      ← ENNReal.ofReal_mul hc1, ← ENNReal.ofReal_mul hc2,
      ← ENNReal.ofReal_add hc0 (mul_nonneg hc1 hsumD),
      ← ENNReal.ofReal_add (add_nonneg hc0 (mul_nonneg hc1 hsumD)) (mul_nonneg hc2 hsumφ)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hN := hpt z hz
    have hN0 := euclideanNorm_nonneg (greenTwoScaleExpansionGrad ā cd.φ cd.Dφ t z y)
    rw [← sq_euclideanNorm]
    set A1 := ∑ k : Fin d, euclideanNorm (cd.Dφ (unitVector k) z)
    set B1 := ∑ k : Fin d, |cd.φ (unitVector k) z - c k|
    have hA1 : A1 ^ 2 ≤ d * ∑ k : Fin d, sqD k z := by
      refine (sq_sum_le_card_mul_sum_sq (s := Finset.univ)).trans (le_of_eq ?_)
      simp only [Finset.card_univ, Fintype.card_fin, hsqD, sq_euclideanNorm]
    have hB1 : B1 ^ 2 ≤ d * ∑ k : Fin d, sqφ k z := by
      refine (sq_sum_le_card_mul_sum_sq (s := Finset.univ)).trans (le_of_eq ?_)
      simp only [Finset.card_univ, Fintype.card_fin, hsqφ, sq_abs]
    have hA10 : 0 ≤ A1 := Finset.sum_nonneg fun k _ => euclideanNorm_nonneg _
    have hB10 : 0 ≤ B1 := Finset.sum_nonneg fun k _ => abs_nonneg _
    have hS2 : S z ^ 2 ≤ 3 * (1 + A1 ^ 2 + t⁻¹ * B1 ^ 2) := by
      have : S z = 1 + A1 + t ^ (-(1 / 2 : ℝ)) * B1 := rfl
      rw [this]
      have h3 : (1 + A1 + t ^ (-(1 / 2 : ℝ)) * B1) ^ 2 ≤
          3 * (1 + A1 ^ 2 + (t ^ (-(1 / 2 : ℝ)) * B1) ^ 2) := by
        nlinarith [sq_nonneg (A1 - 1), sq_nonneg (A1 - t ^ (-(1 / 2 : ℝ)) * B1),
          sq_nonneg (1 - t ^ (-(1 / 2 : ℝ)) * B1)]
      rw [mul_pow, hthsq] at h3
      exact h3
    have hSq : euclideanNorm (greenTwoScaleExpansionGrad ā cd.φ cd.Dφ t z
        y) ^ 2 ≤ Ae ^ 2 * S z ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hN0 hN 2
    have htinv : 0 ≤ t⁻¹ := inv_nonneg.2 ht.le
    have hAe2 : 0 ≤ Ae ^ 2 := sq_nonneg _
    calc _ ≤ Ae ^ 2 * S z ^ 2 := hSq
      _ ≤ Ae ^ 2 * (3 * (1 + A1 ^ 2 + t⁻¹ * B1 ^ 2)) := mul_le_mul_of_nonneg_left hS2 hAe2
      _ ≤ Ae ^ 2 * (3 * (1 + d * ∑ k : Fin d, sqD k z + t⁻¹ * (d * ∑ k : Fin d, sqφ k z))) := by
        gcongr
      _ = _ := by ring
  -- integrate over `B_ρ(z′) ⊆ B_R(y)`
  have hsubm : volume.restrict (ball z' ρ) ≤ volume.restrict (ball y R) :=
    Measure.restrict_mono hsub le_rfl
  have hDm : ∀ k : Fin d, AEMeasurable (fun z => ENNReal.ofReal (sqD k z)) (volume.restrict
      (ball z' ρ)) :=
    fun k => by
    have hc : ∀ i, AEStronglyMeasurable (fun z => cd.Dφ (unitVector k) z i)
        (volume.restrict (ball y R)) := fun i => ((hD k).1 i).aestronglyMeasurable
    have h : AEStronglyMeasurable (fun z => ∑ i, cd.Dφ (unitVector k) z i * cd.Dφ (unitVector k) z
        i)
        (volume.restrict (ball y R)) :=
      Finset.aestronglyMeasurable_fun_sum _ fun i _ => (hc i).mul (hc i)
    exact ENNReal.measurable_ofReal.comp_aemeasurable (h.aemeasurable.mono_measure hsubm)
  have hφm : ∀ k : Fin d, AEMeasurable (fun z => ENNReal.ofReal (sqφ k z)) (volume.restrict
      (ball z' ρ)) :=
    fun k => by
    have h := ((hL2 R hXR k).1.aestronglyMeasurable.sub
        (aestronglyMeasurable_const (b := c k))).pow 2
    exact ENNReal.measurable_ofReal.comp_aemeasurable (h.aemeasurable.mono_measure hsubm)
  set V := volume.real (ball (0 : Vec d) ρ) with hVdef
  set VR := volume.real (ball (0 : Vec d) R) with hVRdef
  have hVR : VR = (8 * R / Real.sqrt t) ^ d * V := by
    rw [hVRdef, hVdef, volume_ball_scale hρ hR0, hρdef]
    congr 2
    field_simp
  have hV0 : 0 ≤ V := measureReal_nonneg
  have hVol : volume (ball z' ρ) = ENNReal.ofReal V := by
    rw [hVdef, measureReal_def, ENNReal.ofReal_toReal (volume_ball_lt_top 0 ρ).ne,
      E8.volume_ball_center z' hρ]
  set Cφ := C * (R / Real.sqrt t) ^ (d + 2) * (K * Real.sqrt t ^ (1 - θ)) ^ 2 with hCφ
  have hc0 : 0 ≤ 3 * Ae ^ 2 := by positivity
  have hc1 : 0 ≤ 3 * Ae ^ 2 * d := mul_nonneg hc0 hd0
  have hc2 : 0 ≤ 3 * Ae ^ 2 * d * t⁻¹ := mul_nonneg hc1 (inv_nonneg.2 ht.le)
  have hCφ0 : 0 ≤ Cφ := by rw [hCφ]; positivity
  have hVR0 : 0 ≤ VR := measureReal_nonneg
  have hsumc : ∀ c : ℝ, ∑ _k : Fin d, ENNReal.ofReal c = ENNReal.ofReal (d * c) := fun c => by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ENNReal.ofReal_mul hd0, ENNReal.ofReal_natCast]
  calc ∫⁻ z in ball z' ρ, ENNReal.ofReal (euclideanSq
      (greenTwoScaleExpansionGrad ā cd.φ cd.Dφ t z y))
      ≤ ∫⁻ z in ball z' ρ, (ENNReal.ofReal (3 * Ae ^ 2) + ENNReal.ofReal (3 * Ae ^ 2 * d) *
          (∑ k : Fin d, ENNReal.ofReal (sqD k z)) +
        ENNReal.ofReal (3 * Ae ^ 2 * d * t⁻¹) * ∑ k : Fin d, ENNReal.ofReal (sqφ k z)) :=
        setLIntegral_mono' (measurableSet_ball' z' ρ) hpt2
    _ = ENNReal.ofReal (3 * Ae ^ 2) * ENNReal.ofReal V + ENNReal.ofReal (3 * Ae ^ 2 * d) *
          (∑ k : Fin d, ∫⁻ z in ball z' ρ, ENNReal.ofReal (sqD k z)) +
        ENNReal.ofReal (3 * Ae ^ 2 * d * t⁻¹) * ∑ k : Fin d, ∫⁻ z in ball z' ρ, ENNReal.ofReal (sqφ
            k z) := by
        rw [lintegral_add_right' _ ((Finset.aemeasurable_fun_sum _ fun k _ => hφm k).const_mul _),
          lintegral_add_right' _ ((Finset.aemeasurable_fun_sum _ fun k _ => hDm k).const_mul _),
          lintegral_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum' _ fun k _ => hDm k,
          lintegral_finsetSum' _ fun k _ => hφm k, Measure.restrict_apply MeasurableSet.univ,
          Set.univ_inter, hVol]
    _ ≤ ENNReal.ofReal (3 * Ae ^ 2) * ENNReal.ofReal V + ENNReal.ofReal (3 * Ae ^ 2 * d) *
          (∑ _k : Fin d, ENNReal.ofReal (Mc ^ 2 * VR)) +
        ENNReal.ofReal (3 * Ae ^ 2 * d * t⁻¹) * ∑ _k : Fin d, ENNReal.ofReal (VR * Cφ) := by
        refine add_le_add (add_le_add le_rfl (mul_le_mul_right (Finset.sum_le_sum fun k _ =>
          (lintegral_mono_set hsub).trans (hDint
              k)) _)) (mul_le_mul_right (Finset.sum_le_sum fun k _ =>
          (lintegral_mono_set hsub).trans (hφint k)) _)
    _ = ENNReal.ofReal (3 * Ae ^ 2 * V + 3 * Ae ^ 2 * d * (d * (Mc ^ 2 * VR)) +
          3 * Ae ^ 2 * d * t⁻¹ * (d * (VR * Cφ))) := by
        rw [hsumc, hsumc, ← ENNReal.ofReal_mul hc0, ← ENNReal.ofReal_mul hc1, ← ENNReal.ofReal_mul
            hc2,
          ← ENNReal.ofReal_add (mul_nonneg hc0 hV0) (mul_nonneg hc1
              (mul_nonneg hd0 (mul_nonneg (sq_nonneg Mc) hVR0))),
          ← ENNReal.ofReal_add (add_nonneg (mul_nonneg hc0 hV0) (mul_nonneg hc1 (mul_nonneg hd0
            (mul_nonneg (sq_nonneg Mc)
                hVR0)))) (mul_nonneg hc2 (mul_nonneg hd0 (mul_nonneg hVR0 hCφ0)))]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hkt : t⁻¹ * (K * Real.sqrt t ^ (1 - θ)) ^ 2 ≤ K ^ 2 := by
          have hsq : (Real.sqrt t ^ (1 - θ)) ^ 2 = t ^ (1 - θ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (Real.sqrt_nonneg t), Real.sqrt_eq_rpow,
              ← Real.rpow_mul ht.le]
            congr 1; push_cast; ring
          have h1 : t ^ (1 - θ) ≤ t := by
            calc t ^ (1 - θ) ≤ t ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
              _ = t := Real.rpow_one t
          rw [mul_pow, hsq]
          have : t⁻¹ * t ^ (1 - θ) ≤ 1 := by
            rw [inv_mul_le_iff₀ ht]; linarith
          calc t⁻¹ * (K ^ 2 * t ^ (1 - θ)) = K ^ 2 * (t⁻¹ * t ^ (1 - θ)) := by ring
            _ ≤ K ^ 2 * 1 := mul_le_mul_of_nonneg_left this (sq_nonneg K)
            _ = K ^ 2 := mul_one _
        have hnn : 0 ≤ 3 * Ae ^ 2 * d * d * VR * (C * (R / Real.sqrt t) ^ (d + 2)) := by positivity
        calc 3 * Ae ^ 2 * V + 3 * Ae ^ 2 * d * (d * (Mc ^ 2 * VR)) +
              3 * Ae ^ 2 * d * t⁻¹ * (d * (VR * Cφ))
            = 3 * Ae ^ 2 * V + 3 * Ae ^ 2 * d * (d * (Mc ^ 2 * VR)) +
              3 * Ae ^ 2 * d * d * VR * (C * (R / Real.sqrt t) ^ (d + 2)) *
                (t⁻¹ * (K * Real.sqrt t ^ (1 - θ)) ^ 2) := by rw [hCφ]; ring
          _ ≤ 3 * Ae ^ 2 * V + 3 * Ae ^ 2 * d * (d * (Mc ^ 2 * VR)) +
              3 * Ae ^ 2 * d * d * VR * (C * (R / Real.sqrt t) ^ (d + 2)) * K ^ 2 :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hkt hnn)
          _ = _ := by rw [hVR, hAe, hMc]; ring

/-- **Absorption of polynomial factors by the Gaussian**: `(1 + u)^m e^{−cu²} ⩽ C(c, m)`. -/
theorem exists_one_add_pow_mul_exp_le {c : ℝ} (hc : 0 < c) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, 0 ≤ u → (1 + u) ^ m * Real.exp (-(c * u ^ 2)) ≤ C := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨1, one_pos, fun u _ => by
      simp only [pow_zero, one_mul]
      exact Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg u])⟩
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  set c' := c / m with hc'
  have hc'0 : 0 < c' := div_pos hc hm0
  set L := max 1 (1 / c') with hL
  refine ⟨2 ^ m * L ^ m, by positivity, fun u hu => ?_⟩
  set x := u ^ 2 with hx
  have hx0 : 0 ≤ x := sq_nonneg u
  have h1 : 1 + u ≤ 2 * (1 + x) := by nlinarith [sq_nonneg (u - 1)]
  have h2 : 1 + x ≤ L * (1 + c' * x) := by
    have hL1 : 1 ≤ L := le_max_left _ _
    have hL2 : 1 / c' ≤ L := le_max_right _ _
    have : x ≤ L * (c' * x) := by
      have := mul_le_mul_of_nonneg_right hL2 (mul_nonneg hc'0.le hx0)
      rwa [one_div, inv_mul_cancel_left₀ hc'0.ne'] at this
    nlinarith
  have h3 : (1 + c' * x) ^ m ≤ Real.exp (c * x) := by
    calc (1 + c' * x) ^ m ≤ (Real.exp (c' * x)) ^ m := by
          gcongr
          linarith [Real.add_one_le_exp (c' * x)]
      _ = Real.exp (c * x) := by
          rw [← Real.exp_nat_mul, hc']; congr 1; field_simp
  calc (1 + u) ^ m * Real.exp (-(c * u ^ 2))
      ≤ (2 * (L * (1 + c' * x))) ^ m * Real.exp (-(c * x)) := by
        gcongr
        exact h1.trans (by linarith)
    _ = 2 ^ m * L ^ m * ((1 + c' * x) ^ m * Real.exp (-(c * x))) := by rw [mul_pow, mul_pow]; ring
    _ ≤ 2 ^ m * L ^ m * (Real.exp (c * x) * Real.exp (-(c * x))) := by
        gcongr
    _ = 2 ^ m * L ^ m := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- **The far gain**: `e^{−ct} ⩽ C(c, p) t^{−p}` for `t ⩾ 1`. -/
theorem exists_exp_neg_le_rpow_l99s {c : ℝ} (hc : 0 < c) (p : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t → Real.exp (-(c * t)) ≤ C * t ^ (-p) := by
  set n := ⌈p⌉₊ with hn
  refine ⟨n.factorial / c ^ n, by positivity, fun t ht => ?_⟩
  have ht0 : 0 < t := by linarith
  have hfac := Real.pow_div_factorial_le_exp (c * t) (mul_pos hc ht0).le n
  have htp : t ^ p ≤ t ^ n := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le ht (Nat.le_ceil p)
  have htn : 0 < t ^ n := by positivity
  rw [Real.rpow_neg ht0.le, Real.exp_neg, ← div_eq_mul_inv]
  rw [inv_le_iff_one_le_mul₀ (Real.exp_pos _), div_mul_eq_mul_div, le_div_iff₀
      (Real.rpow_pos_of_pos ht0 p), one_mul]
  rw [mul_pow, div_le_iff₀ (by positivity)] at hfac
  calc t ^ p ≤ t ^ n := htp
    _ ≤ _ := by
      have : c ^ n * t ^ n ≤ Real.exp (c * t) * n.factorial := hfac
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith [Real.exp_pos (c * t)]

theorem euclideanNorm_sub_mulVec_le_l99s {Λ : ℝ} (hΛ : 0 ≤ Λ) (a : CoefficientField d Λ) {ā : Mat d}
    (hsymm : ā.transpose = ā) (hā : HomogenizedMatrixBounds ā Λ) (z v : Vec d) :
    euclideanNorm ((a z - ā).mulVec v) ≤ 2 * Λ * euclideanNorm v := by
  have h1 := euclideanNorm_coeff_mulVec_le a hΛ z v
  have h2 := euclideanNorm_mulVec_le_of_bounds hsymm hā hΛ v
  have he : (a z - ā).mulVec v = (a z).mulVec v + (-1 : ℝ) • ā.mulVec v := by
    rw [Matrix.sub_mulVec, neg_one_smul, sub_eq_add_neg]
  rw [he]
  refine (euclideanNorm_add_le _ _).trans ?_
  rw [euclideanNorm_smul, abs_neg, abs_one, one_mul]
  linarith

/-- **The pairing of Step 2** ((F2), ruling L99-F2far): an `L̲²` bound `A G_{α₁}(t, z′ − y)` of `f`
on every ball `B_{√t/8}(z′)` of the cover and `|∇P̄(s, x − ·)| ⩽ B G_{(1+η)α₁}(s, x − ·)` give
`|∫ (a − ā) f · ∇P̄(s, x − ·)| ⩽ 2Λ A B e^{(1+η)α₁/(256η)} (4π/α₁)^{d/2} G_{α₁}(t + s, y − x)`. -/
theorem abs_integral_le_of_ball {Λ : ℝ} (hΛ : 0 ≤ Λ) (a : CoefficientField d Λ) {ā : Mat d}
    (hsymm : ā.transpose = ā) (hā : HomogenizedMatrixBounds ā Λ)
    {t s α₁ η A B : ℝ} (ht : 0 < t) (hts : t ≤ s) (hα₁ : 0 < α₁) (hη : 0 < η)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (x y : Vec d) {f : Vec d → Vec d}
    (hf : AEStronglyMeasurable f volume)
    (hfb : ∀ z', ∫⁻ z in ball z' (Real.sqrt t / 8), ENNReal.ofReal (euclideanSq (f z)) ≤
      ENNReal.ofReal (volume.real (ball (0 : Vec d) (Real.sqrt t / 8)) *
        (A * gaussianDecay α₁ t (z' - y)) ^ 2))
    (hgb : ∀ z, euclideanNorm (gradient (homogenizedHeatKernel ā s) (x - z)) ≤
      B * gaussianDecay ((1 + η) * α₁) s (x - z)) :
    |∫ z, dot ((a z - ā).mulVec (f z)) (gradient (homogenizedHeatKernel ā s) (x - z))| ≤
      2 * Λ * A * B * Real.exp ((1 + η) * α₁ / (256 * η)) * (4 * Real.pi / α₁) ^ ((d : ℝ) / 2) *
        gaussianDecay α₁ (t + s) (y - x) := by
  have hs : 0 < s := ht.trans_le hts
  have hΛ2 : 0 ≤ 2 * Λ := by positivity
  have hnm : AEMeasurable (fun z => 2 * Λ * euclideanNorm (f z)) volume :=
    ((continuous_euclideanNorm.comp_aestronglyMeasurable hf).aemeasurable).const_mul _
  set F : Vec d → ℝ := fun z => max (hnm.mk _ z) 0 with hFdef
  have hFm : Measurable F := hnm.measurable_mk.max measurable_const
  have hF0 : ∀ z, 0 ≤ F z := fun z => le_max_right _ _
  have hFeq : ∀ᵐ z, F z = 2 * Λ * euclideanNorm (f z) := by
    filter_upwards [hnm.ae_eq_mk] with z hz
    rw [hFdef]
    simp only
    rw [← hz]
    exact max_eq_left (mul_nonneg hΛ2 (euclideanNorm_nonneg _))
  set g : Vec d → ℝ := fun z => B * gaussianDecay ((1 + η) * α₁) s (x - z) with hgdef
  have hgm : Measurable g :=
    (((Lemma99Step1.continuous_gaussianDecay_l99 _ _).comp
      (continuous_const.sub continuous_id)).measurable).const_mul _
  have hFb : ∀ z', ∫⁻ z in ball z' (Real.sqrt t / 8), ENNReal.ofReal (F z ^ 2) ≤
      ENNReal.ofReal (volume.real (ball (0 : Vec d) (Real.sqrt t / 8)) *
        (2 * Λ * A * gaussianDecay α₁ t (z' - y)) ^ 2) := fun z' => by
    have h1 : ∫⁻ z in ball z' (Real.sqrt t / 8), ENNReal.ofReal (F z ^ 2) =
        ENNReal.ofReal ((2 * Λ) ^ 2) *
          ∫⁻ z in ball z' (Real.sqrt t / 8), ENNReal.ofReal (euclideanSq (f z)) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr_ae (ae_restrict_of_ae (hFeq.mono fun z hz => ?_))
      simp only
      rw [hz, ← ENNReal.ofReal_mul (by positivity), ← sq_euclideanNorm]
      ring_nf
    rw [h1]
    refine (mul_le_mul_of_nonneg_left (hfb z') (zero_le)).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hP := lintegral_pairing_le ht hts hα₁ hη (mul_nonneg hΛ2 hA) hB x y hFm hF0 hgm hFb
    (fun z => le_rfl)
  have hR0 : 0 ≤ 2 * Λ * A * B * Real.exp ((1 + η) * α₁ / (256 * η)) *
      (4 * Real.pi / α₁) ^ ((d : ℝ) / 2) * gaussianDecay α₁ (t + s) (y - x) := by
    have := gaussianDecay_nonneg (α := α₁) (by linarith : 0 < t + s) (y - x)
    positivity
  have hle : ∫⁻ z, ENNReal.ofReal ‖dot ((a z - ā).mulVec (f z))
      (gradient (homogenizedHeatKernel ā s) (x - z))‖ ≤
      ∫⁻ z, ENNReal.ofReal (F z) * ENNReal.ofReal (g z) := by
    refine lintegral_mono_ae (hFeq.mono fun z hz => ?_)
    rw [← ENNReal.ofReal_mul (hF0 z), hz, Real.norm_eq_abs]
    refine ENNReal.ofReal_le_ofReal ((abs_dot_le_euclideanNorm_mul_euclideanNorm _ _).trans ?_)
    exact mul_le_mul (euclideanNorm_sub_mulVec_le_l99s hΛ a hsymm hā z (f z)) (hgb z)
      (euclideanNorm_nonneg _) (mul_nonneg hΛ2 (euclideanNorm_nonneg _))
  have h := norm_integral_le_lintegral_norm (μ := volume)
    (fun z => dot ((a z - ā).mulVec (f z)) (gradient (homogenizedHeatKernel ā s) (x - z)))
  rw [Real.norm_eq_abs] at h
  refine h.trans ?_
  rw [← ENNReal.toReal_ofReal hR0]
  refine ENNReal.toReal_mono ENNReal.ofReal_ne_top (hle.trans (hP.trans (le_of_eq ?_)))
  congr 1

/-- **`∇ₓH(t, ·, y)` is a.e. strongly measurable**: the derivatives of `P̄` are continuous, the
correctors and their gradients are in `H¹_loc`. -/
theorem aestronglyMeasurable_greenTwoScaleExpansionGrad {Λ : ℝ} {a : CoefficientField d Λ} {ā : Mat
    d}
    (cd : CorrectorData a ā) (t : ℝ) (y : Vec d) :
    AEStronglyMeasurable (fun z => greenTwoScaleExpansionGrad ā cd.φ cd.Dφ t z y) volume := by
  have hPt : ContDiff ℝ (⊤ : ℕ∞) (homogenizedHeatKernel ā t) :=
    (contDiff_homogenizedHeatKernel ā t).of_le le_top
  have hsub : Continuous fun z : Vec d => z - y := continuous_id.sub continuous_const
  have hg : Continuous fun z => gradient (homogenizedHeatKernel ā t) (z - y) :=
    continuous_pi fun i => (contDiff_coordinateDerivative_top hPt i).continuous.comp hsub
  have hc : ∀ k, Continuous fun z => coordinateDerivative k (homogenizedHeatKernel ā t) (z - y) :=
    fun k => (contDiff_coordinateDerivative_top hPt k).continuous.comp hsub
  have hgk : ∀ k, Continuous fun z =>
      gradient (coordinateDerivative k (homogenizedHeatKernel ā t)) (z - y) := fun k =>
    continuous_pi fun i =>
      (contDiff_coordinateDerivative_top (contDiff_coordinateDerivative_top hPt k)
          i).continuous.comp hsub
  have hφ : ∀ k : Fin d, AEStronglyMeasurable (cd.φ (unitVector k)) volume := fun k =>
    aestronglyMeasurable_of_forall_ball fun R hR =>
      ((cd.corrector_h1 (unitVector k) (euclideanNorm_unitVector k)).1 R hR).1.aestronglyMeasurable
  have hDφ : ∀ k : Fin d, AEStronglyMeasurable (cd.Dφ (unitVector k)) volume := fun k =>
    aestronglyMeasurable_of_forall_ball fun R hR =>
      ((cd.corrector_h1 (unitVector k) (euclideanNorm_unitVector k)).1 R hR).2.aestronglyMeasurable
  unfold greenTwoScaleExpansionGrad
  exact hg.aestronglyMeasurable.add (Finset.aestronglyMeasurable_fun_sum _ fun k _ =>
    ((hc k).aestronglyMeasurable.smul (hDφ k)).add
      (((hφ k).sub aestronglyMeasurable_const).smul (hgk k).aestronglyMeasurable))

/-- `α₁ = α + (Λ⁻¹ − α)/4`: the Gaussian exponent of the `L̲²` bounds on the cover. -/
def alphaOne (α Λ : ℝ) : ℝ := α + (Λ⁻¹ - α) / 4

/-- `η` with `(1 + η)α₁ = α + (Λ⁻¹ − α)/2`, the exponent of the bound of `∇P̄(s, x − ·)`. -/
def etaOne (α Λ : ℝ) : ℝ := (α + (Λ⁻¹ - α) / 2) / alphaOne α Λ - 1

theorem gaussianDecay_eq_mul_exp_l99s (γ α₁ t : ℝ) (w : Vec d) :
    gaussianDecay γ t w =
      gaussianDecay α₁ t w * Real.exp (-((γ - α₁) * euclideanSq w) / (4 * t)) := by
  unfold gaussianDecay
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- The polynomial factor of `exists_far_gradH_le` for `v = R/√t ⩾ 1`. -/
theorem far_poly_le {Mc CH K v : ℝ} (hCH : 0 ≤ CH) (hv : 1 ≤ v) :
    3 * (1 + (d : ℝ) ^ 2 * (8 * v) ^ d * (Mc ^ 2 + CH * v ^ (d + 2) * K ^ 2)) ≤
      3 * (1 + (d : ℝ) ^ 2 * 8 ^ d * (Mc ^ 2 + CH * K ^ 2)) * v ^ (2 * d + 2) := by
  have hv0 : 0 ≤ v := by linarith
  have h1 : 1 ≤ v ^ (2 * d + 2) := one_le_pow₀ hv
  have h2 : v ^ d ≤ v ^ (2 * d + 2) := pow_le_pow_right₀ hv (by omega)
  have h3 : v ^ d * v ^ (d + 2) = v ^ (2 * d + 2) := by rw [← pow_add]; ring_nf
  have hd8 : 0 ≤ (d : ℝ) ^ 2 * 8 ^ d := by positivity
  have hM : 0 ≤ Mc ^ 2 := sq_nonneg _
  have hCK : 0 ≤ CH * K ^ 2 := mul_nonneg hCH (sq_nonneg _)
  rw [mul_pow]
  have e1 : (d : ℝ) ^ 2 * (8 ^ d * v ^ d) * (Mc ^ 2 + CH * v ^ (d + 2) * K ^ 2) =
      (d : ℝ) ^ 2 * 8 ^ d * Mc ^ 2 * v ^ d + (d : ℝ) ^ 2 * 8 ^ d * (CH * K ^ 2) * (v ^ d * v ^
          (d + 2)) := by
    ring
  rw [e1, h3]
  have e2 : 3 * (1 + (d : ℝ) ^ 2 * 8 ^ d * (Mc ^ 2 + CH * K ^ 2)) * v ^ (2 * d + 2) =
      3 * (v ^ (2 * d + 2) + (d : ℝ) ^ 2 * 8 ^ d * Mc ^ 2 * v ^ (2 * d + 2) +
        (d : ℝ) ^ 2 * 8 ^ d * (CH * K ^ 2) * v ^ (2 * d + 2)) := by ring
  rw [e2]
  have := mul_le_mul_of_nonneg_left h2 (mul_nonneg hd8 hM)
  linarith

/-- The real inequality of the far region: absorption of the polynomial factor and the far gain. -/
theorem far_real_le {cP cH Q₀ Cabs P V E S : ℝ} (hQ₀ : 0 ≤ Q₀) (hP : P ≤ Q₀ * V) (hV : 1 ≤ V)
    (hE : 0 ≤ E) (hVE : V * E ≤ Cabs * S) :
    2 * (cP ^ 2 + cH ^ 2 * P) * E ≤ 2 * (cP ^ 2 + cH ^ 2 * Q₀) * Cabs * S := by
  have h1 : cP ^ 2 + cH ^ 2 * P ≤ (cP ^ 2 + cH ^ 2 * Q₀) * V := by
    have a1 : cP ^ 2 ≤ cP ^ 2 * V := le_mul_of_one_le_right (sq_nonneg _) hV
    have a2 : cH ^ 2 * P ≤ cH ^ 2 * (Q₀ * V) := mul_le_mul_of_nonneg_left hP (sq_nonneg _)
    nlinarith
  have hA : 0 ≤ cP ^ 2 + cH ^ 2 * Q₀ := by positivity
  calc 2 * (cP ^ 2 + cH ^ 2 * P) * E ≤ 2 * ((cP ^ 2 + cH ^ 2 * Q₀) * V) * E := by
        gcongr
    _ = 2 * (cP ^ 2 + cH ^ 2 * Q₀) * (V * E) := by ring
    _ ≤ 2 * (cP ^ 2 + cH ^ 2 * Q₀) * (Cabs * S) := by gcongr
    _ = _ := by ring

/-- `∫_s |D − H|² ⩽ 2∫_s |D|² + 2∫_s |H|²`, with `D` measurable. -/
theorem lintegral_sq_sub_le {s : Set (Vec d)} {D H : Vec d → Vec d} (hD : Measurable D) {b X1 X2 :
    ℝ}
    (hb : 0 ≤ b) (h1 : 0 ≤ X1) (h2 : 0 ≤ X2)
    (hP : ∫⁻ z in s, ENNReal.ofReal (euclideanSq (D z)) ≤ ENNReal.ofReal (b * X1))
    (hH : ∫⁻ z in s, ENNReal.ofReal (euclideanSq (H z)) ≤ ENNReal.ofReal (b * X2)) :
    ∫⁻ z in s, ENNReal.ofReal (euclideanSq (D z - H z)) ≤ ENNReal.ofReal (b *
        (2 * X1 + 2 * X2)) := by
  have hsqc : Continuous (fun v : Vec d => euclideanSq v) := by unfold euclideanSq dot; fun_prop
  have hpt : ∀ z, ENNReal.ofReal (euclideanSq (D z - H z)) ≤
      ENNReal.ofReal 2 * ENNReal.ofReal (euclideanSq (D z)) +
        ENNReal.ofReal 2 * ENNReal.ofReal (euclideanSq (H z)) := fun z => by
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (mul_nonneg (by norm_num) (euclideanSq_nonneg _))
        (mul_nonneg (by norm_num) (euclideanSq_nonneg _))]
    exact ENNReal.ofReal_le_ofReal (euclideanSq_sub_le_two_mul_add _ _)
  have hm1 : AEMeasurable (fun z => ENNReal.ofReal 2 * ENNReal.ofReal (euclideanSq (D z)))
      (volume.restrict s) :=
    ((ENNReal.measurable_ofReal.comp (hsqc.measurable.comp hD)).const_mul _).aemeasurable
  calc ∫⁻ z in s, ENNReal.ofReal (euclideanSq (D z - H z))
      ≤ ∫⁻ z in s, (ENNReal.ofReal 2 * ENNReal.ofReal (euclideanSq (D z)) +
          ENNReal.ofReal 2 * ENNReal.ofReal (euclideanSq (H z))) := lintegral_mono hpt
    _ = ENNReal.ofReal 2 * (∫⁻ z in s, ENNReal.ofReal (euclideanSq (D z))) +
          ENNReal.ofReal 2 * (∫⁻ z in s, ENNReal.ofReal (euclideanSq (H z))) := by
        rw [lintegral_add_left' hm1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal (b * X1) + ENNReal.ofReal 2 * ENNReal.ofReal (b * X2) :=
        add_le_add (mul_le_mul_of_nonneg_left hP zero_le) (mul_le_mul_of_nonneg_left hH zero_le)
    _ = ENNReal.ofReal (b * (2 * X1 + 2 * X2)) := by
        rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

/-- **The far balls** ((F2) far region, ruling L99-F2far; far threshold `K ⩾ 1/2`): for
`|z′ − y| > R₀ ⩾ √t/2` (so `B_{√t/8}(z′) ⊆ B_{2|z′−y|}(y)` and `2|z′ − y| ⩾ √t ⩾ X_σ(y)`), the
bounds of `∇_yP(t, y, ·)` (`exists_far_gradP_le`, Lemma 8.2 + (E.7)) and of `∇ₓH(t, ·, y)`
(`exists_far_gradH_le`, (3.86) and Lemma 3.17 at the centre `y`), the polynomial factors absorbed by
the Gaussian and the far gain `e^{−c|z′−y|²/t} ⩽ C t^{−2q}` (from `κt² ⩽ 4R₀²`) give the `L̲²` bound
`A_f t^{−q} t^{−1/2} G_{α₁}(t, z′ − y)`. -/
theorem exists_far_ball_le (hd : 1 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) (hE1 : propositionE1_statement d Λ)
    {α Kφ q κ : ℝ} (hα : α ∈ Ioo (0 : ℝ) Λ⁻¹) (hKφ : 0 ≤ Kφ) (hκ : 0 < κ) :
    ∃ Af : ℝ, 0 ≤ Af ∧ ∀ (a : CoefficientField d Λ) (ā : Mat d), ā.transpose = ā →
      HomogenizedMatrixBounds ā Λ → ∀ (G : ℝ → Vec d → Vec d → ℝ)
      (DxG DyG : ℝ → Vec d → Vec d → Vec d), IsParabolicGreenFunction a G DxG DyG →
      Measurable (fun p : ℝ × Vec d × Vec d => DyG p.1 p.2.1 p.2.2) →
      (∀ t : ℝ, 0 < t → ∀ x : Vec d, HasWeakGradient univ (G t x) (DyG t x)) →
      ∀ (cd : CorrectorData a ā) (y z' : Vec d) {X θ t R₀ : ℝ}, 1 ≤ X → X ^ 2 ≤ t → 0 < θ →
      θ ≤ 1 → 1 ≤ t → CorrectorL2Above cd.φ y X θ Kφ → Real.sqrt t / 2 ≤ R₀ →
      κ * t ^ 2 ≤ 4 * R₀ ^ 2 → R₀ < euclideanNorm (z' - y) →
      ∫⁻ z in ball z' (Real.sqrt t / 8),
          ENNReal.ofReal (euclideanSq (DyG t y z - greenTwoScaleExpansionGrad ā cd.φ cd.Dφ t z y)) ≤
        ENNReal.ofReal (volume.real (ball (0 : Vec d) (Real.sqrt t / 8)) *
          (Af * t ^ (-q) * t ^ (-(1 / 2 : ℝ)) * gaussianDecay (alphaOne α Λ) t (z' - y)) ^ 2) := by
  obtain ⟨hα0, hαΛ⟩ := hα
  obtain ⟨CA, KP, hKP, hfarP⟩ := exists_far_gradP_le (by omega) hΛ hE1
  obtain ⟨CH, hCH, hfarH⟩ := exists_far_gradH_le hd hΛ
  set g := Λ⁻¹ - α with hg
  have hg0 : 0 < g := by rw [hg]; linarith
  have hα₁e : alphaOne α Λ = α + g / 4 := rfl
  have hα₁0 : 0 < alphaOne α Λ := by rw [hα₁e]; positivity
  have hηe : (1 + etaOne α Λ) * alphaOne α Λ = α + g / 2 := by
    rw [etaOne, add_sub_cancel, div_mul_cancel₀ _ hα₁0.ne']
  have hη0 : 0 < etaOne α Λ := by
    rw [etaOne, sub_pos, one_lt_div hα₁0, hα₁e]
    linarith
  set α₁ := alphaOne α Λ with hα₁
  set η := etaOne α Λ with hη
  set αE := α + 3 * g / 4 with hαE
  have hαE0 : 0 < αE := by rw [hαE]; positivity
  have hαEΛ : αE < Λ⁻¹ := by rw [hαE, hg]; linarith
  have hαEI : αE ∈ Ioo (0 : ℝ) Λ⁻¹ := ⟨hαE0, hαEΛ⟩
  set γ := αE / (1 + η) with hγ
  have h1η : 0 < 1 + η := by linarith
  have hγα : α₁ < γ := by
    have : α₁ = (α + g / 2) / (1 + η) := by rw [← hηe]; field_simp
    rw [this, hγ]
    exact div_lt_div_of_pos_right (by rw [hαE]; linarith) h1η
  obtain ⟨Cg, hCg, hPg⟩ :=
    exists_coordinateDerivative_homogenizedHeatKernel_le_gaussianDecay (d := d) hαEI
  obtain ⟨C2, hC2, hP2⟩ :=
    exists_coordinateDerivative_two_homogenizedHeatKernel_le_gaussianDecay (d := d) hαEI
  set c' := (γ - α₁) / 16 with hc'
  have hc'0 : 0 < c' := by rw [hc']; linarith
  obtain ⟨Cabs, hCabs, habs⟩ := exists_one_add_pow_mul_exp_le hc'0 (2 * d + 2)
  obtain ⟨Cgain, hCgain, hgain⟩ :=
    exists_exp_neg_le_rpow_l99s (c := c' * κ) (by positivity) (2 * q)
  set cP := 8 * KP * max (CA αE) 0 * (4 / 3 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (αE / (16 * η)) with hcP
  set cH := (d : ℝ) * (Cg + C2) * Real.exp (αE / (256 * η)) with hcH
  set Mc := 1 + Lemma415Energy.caccioppoliRmsConstant d Λ * (2 + max Kφ 0 * 2) with hMc
  set Q₀ := 3 * (1 + (d : ℝ) ^ 2 * 8 ^ d * (Mc ^ 2 + CH * Kφ ^ 2)) with hQ₀
  have hQ₀0 : 0 ≤ Q₀ := by
    have h1 : 0 ≤ Mc ^ 2 + CH * Kφ ^ 2 := add_nonneg (sq_nonneg _) (mul_nonneg hCH.le (sq_nonneg _))
    have h2 : 0 ≤ (d : ℝ) ^ 2 * 8 ^ d := by positivity
    rw [hQ₀]
    nlinarith [mul_nonneg h2 h1]
  have hAf0 : 0 ≤ 2 * (cP ^ 2 + cH ^ 2 * Q₀) * Cabs * Cgain :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (add_nonneg (sq_nonneg _)
      (mul_nonneg (sq_nonneg _) hQ₀0))) hCabs.le) hCgain.le
  refine ⟨Real.sqrt (2 * (cP ^ 2 + cH ^ 2 * Q₀) * Cabs * Cgain), Real.sqrt_nonneg _,
    fun a ā hsymm hā G DxG DyG hG hm hsl cd y z' X θ t R₀ hX hXt hθ hθ1 ht1 hφL hR₀ hκR hfar => ?_⟩
  have ht : 0 < t := by linarith
  have hsq : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  set n := euclideanNorm (z' - y) with hn
  have hR₀0 : 0 ≤ R₀ := le_trans (by positivity) hR₀
  have hR : Real.sqrt t ≤ 2 * n := by linarith
  have hsub : ball z' (Real.sqrt t / 8) ⊆ ball y (2 * n) := fun z (hz : euclideanNorm _ < _) => by
    show euclideanNorm (z - y) < 2 * n
    have h := euclideanNorm_add_le (z - z') (z' - y)
    rw [show z - z' + (z' - y) = z - y by abel] at h
    linarith
  have hPg' : ∀ w i, |coordinateDerivative i (homogenizedHeatKernel ā t) w| ≤
      Cg * t ^ (-(1 / 2 : ℝ)) * gaussianDecay αE t w := fun w i => by
    have h := hPg ā hsymm hā t ht w i
    rw [show t ^ (-(1 / 2 : ℝ)) = (Real.sqrt t)⁻¹ by
      rw [Real.sqrt_eq_rpow, Real.rpow_neg ht.le]]
    rw [mul_comm Cg, mul_assoc, ← div_eq_inv_mul, le_div_iff₀ hsq]
    linarith
  have hP2' : ∀ w i j,
      |coordinateDerivative i (coordinateDerivative j (homogenizedHeatKernel ā t)) w| ≤
        C2 * t ^ (-(1 : ℝ)) * gaussianDecay αE t w := fun w i j => by
    have h := hP2 ā hsymm hā t ht w i j
    rw [Real.rpow_neg_one, mul_comm C2, mul_assoc, ← div_eq_inv_mul, le_div_iff₀ ht]
    linarith
  have hP := hfarP a G DxG DyG hG hm hsl αE η hαE0 hαEΛ hη0 t ht y z'
  have hH := hfarH a ā cd (β := αE) (R := 2 * n) y z' ht hαE0.le hη0 hCg hC2 hPg' hP2' hX hXt hθ
    hθ1 hKφ hφL hR hsub
  have hH' := hH.trans (le_of_eq (congrArg ENNReal.ofReal (mul_assoc _ _ _)))
  have hDm : Measurable fun z => DyG t y z :=
    hm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  set τ := t ^ (-(1 / 2 : ℝ)) with hτ
  set T := t ^ (-q) with hT
  set Gγ := gaussianDecay γ t (z' - y) with hGγ
  set Gα := gaussianDecay α₁ t (z' - y) with hGα
  set v := 2 * n / Real.sqrt t with hv
  set P := 3 * (1 + (d : ℝ) ^ 2 * (8 * (2 * n) / Real.sqrt t) ^ d *
    ((1 + Lemma415Energy.caccioppoliRmsConstant d Λ * (2 + max Kφ 0 * 2)) ^ 2 +
      CH * (2 * n / Real.sqrt t) ^ (d + 2) * Kφ ^ 2)) with hPdef
  have hGα0 : 0 ≤ Gα := gaussianDecay_nonneg ht _
  have hτ0 : 0 ≤ τ := Real.rpow_nonneg ht.le _
  have hn0 : 0 ≤ n := euclideanNorm_nonneg _
  have hP0 : 0 ≤ P := by
    have h1 : 0 ≤ CH * (2 * n / Real.sqrt t) ^ (d + 2) * Kφ ^ 2 :=
      mul_nonneg (mul_nonneg hCH.le (pow_nonneg (div_nonneg (by linarith) hsq.le) _)) (sq_nonneg _)
    have h2 : 0 ≤ (d : ℝ) ^ 2 * (8 * (2 * n) / Real.sqrt t) ^ d :=
      mul_nonneg (sq_nonneg _) (pow_nonneg (div_nonneg (by linarith) hsq.le) _)
    rw [hPdef]
    have h3 := mul_nonneg h2 (add_nonneg (sq_nonneg (1 + Lemma415Energy.caccioppoliRmsConstant d Λ *
      (2 + max Kφ 0 * 2))) h1)
    linarith
  have hmain := lintegral_sq_sub_le (s := ball z' (Real.sqrt t / 8)) hDm
    (measureReal_nonneg) (sq_nonneg _) (mul_nonneg (sq_nonneg _) hP0) hP hH'
  refine hmain.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ measureReal_nonneg))
  -- the real inequality
  have hv1 : 1 ≤ v := by rw [hv, le_div_iff₀ hsq]; linarith
  have hv0 : 0 ≤ v := by linarith
  set e := Real.exp (-((γ - α₁) * euclideanSq (z' - y)) / (4 * t)) with he
  have hGγe : Gγ = Gα * e := gaussianDecay_eq_mul_exp_l99s γ α₁ t (z' - y)
  have hPpoly : P ≤ Q₀ * v ^ (2 * d + 2) := by
    have h := far_poly_le (d := d) (Mc := Mc) (K := Kφ) hCH.le hv1
    rw [hPdef, show 8 * (2 * n) / Real.sqrt t = 8 * v by rw [hv]; ring]
    linarith
  have hn2 : euclideanSq (z' - y) = n ^ 2 := (sq_euclideanNorm _).symm
  have hv2 : v ^ 2 = 4 * n ^ 2 / t := by rw [hv, div_pow, Real.sq_sqrt ht.le]; ring
  have he2 : e ^ 2 = Real.exp (-(c' * v ^ 2)) * Real.exp (-(c' * v ^ 2)) := by
    rw [he, sq, ← Real.exp_add, ← Real.exp_add, hv2, hn2, hc']
    congr 1
    field_simp
    ring
  have hκv : κ * t ≤ v ^ 2 := by
    rw [hv2, le_div_iff₀ ht]
    have : R₀ ^ 2 ≤ n ^ 2 := pow_le_pow_left₀ hR₀0 hfar.le 2
    calc κ * t * t = κ * t ^ 2 := by ring
      _ ≤ 4 * R₀ ^ 2 := hκR
      _ ≤ 4 * n ^ 2 := by linarith
  have hgain' : Real.exp (-(c' * v ^ 2)) ≤ Cgain * T ^ 2 := by
    have h1 : Real.exp (-(c' * v ^ 2)) ≤ Real.exp (-(c' * κ * t)) := by
      rw [Real.exp_le_exp, neg_le_neg_iff, mul_assoc]
      exact mul_le_mul_of_nonneg_left hκv hc'0.le
    refine h1.trans ((hgain t ht1).trans (le_of_eq ?_))
    rw [hT, ← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    congr 2
    push_cast
    ring
  have habs' : v ^ (2 * d + 2) * Real.exp (-(c' * v ^ 2)) ≤ Cabs := by
    refine le_trans ?_ (habs v hv0)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv0 (by linarith) _) (Real.exp_pos _).le
  have hVE : v ^ (2 * d + 2) * e ^ 2 ≤ Cabs * (Cgain * T ^ 2) := by
    rw [he2, ← mul_assoc]
    exact mul_le_mul habs' hgain' (Real.exp_pos _).le hCabs.le
  have hfr := far_real_le (cP := cP) (cH := cH) hQ₀0 hPpoly (one_le_pow₀ hv1) (sq_nonneg e) hVE
  have hAf2 : Real.sqrt (2 * (cP ^ 2 + cH ^ 2 * Q₀) * Cabs * Cgain) ^ 2 =
      2 * (cP ^ 2 + cH ^ 2 * Q₀) * Cabs * Cgain := Real.sq_sqrt hAf0
  rw [hGγe]
  calc 2 * (cP * τ * (Gα * e)) ^ 2 + 2 * ((cH * τ * (Gα * e)) ^ 2 * P)
      = (τ * Gα) ^ 2 * (2 * (cP ^ 2 + cH ^ 2 * P) * e ^ 2) := by ring
    _ ≤ (τ * Gα) ^ 2 * (2 * (cP ^ 2 + cH ^ 2 * Q₀) * Cabs * (Cgain * T ^ 2)) :=
        mul_le_mul_of_nonneg_left hfr (sq_nonneg _)
    _ = _ := by
        rw [show (Real.sqrt (2 * (cP ^ 2 + cH ^ 2 * Q₀) * Cabs * Cgain) * T * τ * Gα) ^ 2 =
          Real.sqrt (2 * (cP ^ 2 + cH ^ 2 * Q₀) * Cabs * Cgain) ^ 2 * (T ^ 2 * τ ^ 2 * Gα ^
              2) by ring,
          hAf2]
        ring

/-- **Step 2 of Lemma 9.9** ((9.43) read as the right side of (9.40), erratum L99-step2;
deterministic, for one field `a`).

ROUTE DEVIATION (erratum L99-step2): printed justification of (9.43) incomplete: (8.71) needs
Y(z′) ⩽ r ⩽ √t/2 at all centres; fill by the reach envelope (F1) in 9.9's own Y and the cover (F2).
(F2) far region corrected (lc-chk2 ruling L99-F2far): (F1) does not control X_σ(z′), so ∇φ_k and the
corrector increment are bounded on B_{√t/8}(z′) ⊆ B_{2|z′−y|}(y) by (3.86) and Lemma 3.17 at the
centre y, above X_σ(y) ⩽ √t; fixed radius √t/8 on the whole cover; ∇P by Lemma 8.2 + (E.7).
Far threshold `K ⩾ 1/2` (condition of lc-coord2, ruling L99-F2far): the far balls are
`|z′ − y| > R₀ ⩾ √t/2`.

 The cover by the balls `B_{√t/8}(z′)` (fill (F2)): near balls `|z′ − y| ⩽ R₀` by (8.71) at
`r = √t/2` restricted to `B_{√t/8}(z′)` (hypothesis `hnear`, from Theorem 8.20 with the reach
envelope (F1)); far balls `|z′ − y| > R₀` by `exists_far_ball_le`, with the far threshold `K ⩾ 1/2`,
i.e. `R₀ ⩾ √t/2` (ruling L99-F2far, condition of lc-coord2), and `κt² ⩽ 4R₀²` for the far gain; then
the pairing `abs_integral_le_of_ball` against `|∇P̄(s, x − ·)| ⩽ C s^{−1/2} G_{(1+η)α₁}(s, x − ·)`
and `t ⩽ s`. -/
theorem exists_step2_bound (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) (hE1 : propositionE1_statement d Λ)
    {α Kφ C₈ q κ : ℝ} (hα : α ∈ Ioo (0 : ℝ) Λ⁻¹) (hKφ : 0 ≤ Kφ) (hC₈ : 0 ≤ C₈) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : CoefficientField d Λ) (ā : Mat d), ā.transpose = ā →
      HomogenizedMatrixBounds ā Λ → ∀ (G : ℝ → Vec d → Vec d → ℝ)
      (DxG DyG : ℝ → Vec d → Vec d → Vec d), IsParabolicGreenFunction a G DxG DyG →
      Measurable (fun p : ℝ × Vec d × Vec d => DyG p.1 p.2.1 p.2.2) →
      (∀ t : ℝ, 0 < t → ∀ x : Vec d, HasWeakGradient univ (G t x) (DyG t x)) →
      ∀ (cd : CorrectorData a ā) (x y : Vec d) {X θ t s R₀ : ℝ}, 1 ≤ X → X ^ 2 ≤ t → 0 < θ →
      θ ≤ 1 → 1 ≤ t → t ≤ s → CorrectorL2Above cd.φ y X θ Kφ → Real.sqrt t / 2 ≤ R₀ →
      κ * t ^ 2 ≤ 4 * R₀ ^ 2 → (∀ᵐ z ∂(volume : Measure (Vec d)), DxG t z y = DyG t y z) →
      (∀ z' : Vec d, euclideanNorm (z' - y) ≤ R₀ →
        MemLp (fun z => DxG t z y - greenTwoScaleExpansionGrad ā cd.φ cd.Dφ t z y) 2
          (volume.restrict (ball z' (Real.sqrt t / 2))) ∧
        vectorRms volume (ball z' (Real.sqrt t / 2))
          (fun z => DxG t z y - greenTwoScaleExpansionGrad ā cd.φ cd.Dφ t z y) ≤
          C₈ * t ^ (-q) * t ^ (-(1 : ℝ) / 2) * gaussianDecay (alphaOne α Λ) t (z' - y)) →
      |∫ z, dot ((a z - ā).mulVec (DxG t z y - greenTwoScaleExpansionGrad ā cd.φ cd.Dφ t z y))
          (gradient (homogenizedHeatKernel ā s) (x - z))| ≤
        C * t ^ (-q - 1 / 2) * s ^ (-(1 / 2 : ℝ)) * (t + s) ^ (-(d : ℝ) / 2) *
          Real.exp (-α * euclideanSq (x - y) / (4 * (t + s))) := by
  obtain ⟨Af, hAf0, hfar⟩ := exists_far_ball_le (q := q) (by omega) hΛ hE1 hα hKφ hκ
  obtain ⟨hα0, hαΛ⟩ := hα
  have hα₁e : alphaOne α Λ = α + (Λ⁻¹ - α) / 4 := rfl
  have hα₁0 : 0 < alphaOne α Λ := by rw [hα₁e]; linarith
  have hαα₁ : α ≤ alphaOne α Λ := by rw [hα₁e]; linarith
  have hηe : (1 + etaOne α Λ) * alphaOne α Λ = α + (Λ⁻¹ - α) / 2 := by
    rw [etaOne, add_sub_cancel, div_mul_cancel₀ _ hα₁0.ne']
  have hη0 : 0 < etaOne α Λ := by
    rw [etaOne, sub_pos, one_lt_div hα₁0, hα₁e]
    linarith
  have hβg : (1 + etaOne α Λ) * alphaOne α Λ ∈ Ioo (0 : ℝ) Λ⁻¹ := by
    rw [hηe]; constructor <;> linarith
  obtain ⟨Cg, hCg, hPg⟩ :=
    exists_coordinateDerivative_homogenizedHeatKernel_le_gaussianDecay (d := d) hβg
  set α₁ := alphaOne α Λ with hα₁
  set η := etaOne α Λ with hη
  set Ab := max (2 ^ d * C₈) Af with hAb
  have hAb0 : 0 ≤ Ab := le_trans hAf0 (le_max_right _ _)
  set E := Real.exp ((1 + η) * α₁ / (256 * η)) with hE
  set Kc := (4 * Real.pi / α₁) ^ ((d : ℝ) / 2) with hKc
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hKc0 : 0 ≤ Kc := by rw [hKc]; positivity
  have hΛ0 : (0 : ℝ) ≤ Λ := by linarith
  refine ⟨2 * Λ * Ab * ((d : ℝ) * Cg) * E * Kc, by positivity,
    fun a ā hsymm hā G DxG DyG hG hm hsl cd x y X θ t s R₀ hX hXt hθ hθ1 ht1 hts hφL hR₀ hκR hae
      hnear => ?_⟩
  have ht : 0 < t := by linarith
  have hs : 0 < s := ht.trans_le hts
  have hsq : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  set τ := t ^ (-(1 / 2 : ℝ)) with hτ
  set T := t ^ (-q) with hT
  have hτ0 : 0 ≤ τ := Real.rpow_nonneg ht.le _
  have hT0 : 0 ≤ T := Real.rpow_nonneg ht.le _
  have hτe : t ^ (-(1 : ℝ) / 2) = τ := by rw [hτ]; norm_num
  -- measurability of the integrand
  have hDm : Measurable fun z => DyG t y z :=
    hm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hDx : AEStronglyMeasurable (fun z => DxG t z y) volume :=
    hDm.aestronglyMeasurable.congr (hae.mono fun z hz => hz.symm)
  have hf : AEStronglyMeasurable
      (fun z => DxG t z y - greenTwoScaleExpansionGrad ā cd.φ cd.Dφ t z y) volume :=
    hDx.sub (aestronglyMeasurable_greenTwoScaleExpansionGrad cd t y)
  -- the cover: near and far balls
  have hfb : ∀ z', ∫⁻ z in ball z' (Real.sqrt t / 8),
      ENNReal.ofReal (euclideanSq (DxG t z y - greenTwoScaleExpansionGrad ā cd.φ cd.Dφ t z y)) ≤
      ENNReal.ofReal (volume.real (ball (0 : Vec d) (Real.sqrt t / 8)) *
        (Ab * T * τ * gaussianDecay α₁ t (z' - y)) ^ 2) := fun z' => by
    have hG0 : 0 ≤ gaussianDecay α₁ t (z' - y) := gaussianDecay_nonneg ht _
    by_cases hz : euclideanNorm (z' - y) ≤ R₀
    · obtain ⟨hmem, hrms⟩ := hnear z' hz
      rw [hτe] at hrms
      have hm0 : 0 ≤ C₈ * T * τ * gaussianDecay α₁ t (z' - y) := by positivity
      refine (lintegral_near_le ht hm0 z' (fun i => memLp_pi_iff.mp hmem i) hrms).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ measureReal_nonneg))
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      have h1 : 2 ^ d * C₈ ≤ Ab := le_max_left _ _
      have h2 : 0 ≤ T * τ * gaussianDecay α₁ t (z' - y) := by positivity
      calc (2 : ℝ) ^ d * (C₈ * T * τ * gaussianDecay α₁ t (z' - y))
          = 2 ^ d * C₈ * (T * τ * gaussianDecay α₁ t (z' - y)) := by ring
        _ ≤ Ab * (T * τ * gaussianDecay α₁ t (z' - y)) := mul_le_mul_of_nonneg_right h1 h2
        _ = _ := by ring
    · have hlt : R₀ < euclideanNorm (z' - y) := lt_of_not_ge hz
      have h := hfar a ā hsymm hā G DxG DyG hG hm hsl cd y z' hX hXt hθ hθ1 ht1 hφL hR₀ hκR hlt
      have hcongr : ∫⁻ z in ball z' (Real.sqrt t / 8),
          ENNReal.ofReal (euclideanSq (DxG t z y - greenTwoScaleExpansionGrad ā cd.φ cd.Dφ t z y)) =
          ∫⁻ z in ball z' (Real.sqrt t / 8),
          ENNReal.ofReal (euclideanSq
              (DyG t y z - greenTwoScaleExpansionGrad ā cd.φ cd.Dφ t z y)) :=
        lintegral_congr_ae (ae_restrict_of_ae (hae.mono fun z hz => by simp only; rw [hz]))
      rw [hcongr]
      refine h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ measureReal_nonneg))
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      have h2 : 0 ≤ T * τ * gaussianDecay α₁ t (z' - y) := by positivity
      calc Af * T * τ * gaussianDecay α₁ t (z' - y) = Af * (T * τ * gaussianDecay α₁ t
          (z' - y)) := by
            ring
        _ ≤ Ab * (T * τ * gaussianDecay α₁ t (z' - y)) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) h2
        _ = _ := by ring
  -- the bound of `∇P̄(s, x − ·)`
  have hsqs : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
  have hgb : ∀ z, euclideanNorm (gradient (homogenizedHeatKernel ā s) (x - z)) ≤
      ((d : ℝ) * Cg * s ^ (-(1 / 2 : ℝ))) * gaussianDecay ((1 + η) * α₁) s (x - z) := fun z => by
    have hi : ∀ i, |coordinateDerivative i (homogenizedHeatKernel ā s) (x - z)| ≤
        Cg * s ^ (-(1 / 2 : ℝ)) * gaussianDecay ((1 + η) * α₁) s (x - z) := fun i => by
      have h := hPg ā hsymm hā s hs (x - z) i
      rw [show s ^ (-(1 / 2 : ℝ)) = (Real.sqrt s)⁻¹ by
        rw [Real.sqrt_eq_rpow, Real.rpow_neg hs.le]]
      rw [mul_comm Cg, mul_assoc, ← div_eq_inv_mul, le_div_iff₀ hsqs]
      linarith
    refine (euclideanNorm_le_sum_abs_apply _).trans ?_
    calc ∑ i, |gradient (homogenizedHeatKernel ā s) (x - z) i|
        ≤ ∑ _i : Fin d, Cg * s ^ (-(1 / 2 : ℝ)) * gaussianDecay ((1 + η) * α₁) s (x - z) :=
          Finset.sum_le_sum fun i _ => hi i
      _ = _ := by simp; ring
  have hB0 : 0 ≤ (d : ℝ) * Cg * s ^ (-(1 / 2 : ℝ)) := by positivity
  have hmain := abs_integral_le_of_ball hΛ0 a hsymm hā ht hts hα₁0 hη0 (by
      positivity) hB0 x y hf hfb
    hgb
  refine hmain.trans ?_
  -- the Gaussian of (9.40)
  have hGf : gaussianDecay α₁ (t + s) (y - x) ≤
      (t + s) ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq (x - y) / (4 * (t + s))) := by
    unfold gaussianDecay
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by linarith) _)
    rw [Real.exp_le_exp, Lemma99Step1.euclideanSq_sub_comm_l99 y x, neg_mul]
    refine div_le_div_of_nonneg_right ?_ (by linarith)
    exact neg_le_neg (mul_le_mul_of_nonneg_right hαα₁ (euclideanSq_nonneg _))
  have hTτ : T * τ = t ^ (-q - 1 / 2) := by
    rw [hT, hτ, ← Real.rpow_add ht]
    congr 1
  calc 2 * Λ * (Ab * T * τ) * ((d : ℝ) * Cg * s ^ (-(1 / 2 : ℝ))) * E * Kc *
        gaussianDecay α₁ (t + s) (y - x)
      ≤ 2 * Λ * (Ab * T * τ) * ((d : ℝ) * Cg * s ^ (-(1 / 2 : ℝ))) * E * Kc *
        ((t + s) ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq (x - y) / (4 * (t + s)))) :=
        mul_le_mul_of_nonneg_left hGf (by positivity)
    _ = _ := by rw [← hTτ]; ring

end Lemma99Step2

end QSH
