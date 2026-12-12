import QuantitativeStochasticHomogenization.Ch09.Sec01.Lemma99Step1Bound
import QuantitativeStochasticHomogenization.AppE.LemmaE8Bounds
import QuantitativeStochasticHomogenization.AppE.PropositionE1Gradient
import QuantitativeStochasticHomogenization.Ch09.Sec01.Lemma93Step1Local
import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma918Bridges
import QuantitativeStochasticHomogenization.AppE.LemmaE8Step2
import QuantitativeStochasticHomogenization.AppE.LemmaE8Every

/-!
# Lemma 9.9, Step 2: the cover and the pairing against `∇P̄(s, x − ·)`

Armstrong–Kuusi–Mourrat, proof of Lemma 9.9, Step 2 ((9.43), AKM.txt 22563-22566), with the fill
(F2) of erratum L99-step2 and its refinement (ruling L99-F2far, lc-chk2, confirmed by lc-coord2).

ROUTE DEVIATION (erratum L99-step2): printed justification of (9.43) incomplete: (8.71) needs
Y(z′) ⩽ r ⩽ √t/2 at all centres; fill by the reach envelope (F1) in 9.9's own Y and the cover (F2).
(F2) far region corrected (lc-chk2 ruling L99-F2far): (F1) does not control X_σ(z′), so ∇φ_k and the
corrector increment are bounded on B_{√t/8}(z′) ⊆ B_{2|z′−y|}(y) by (3.86) and Lemma 3.17 at the centre y,
above X_σ(y) ⩽ √t; fixed radius √t/8 on the whole cover; ∇P by Lemma 8.2 + (E.7).

* `lintegral_lintegral_ball_eq`: the cover by all balls `B_ρ(z′)` (Fubini; overlap exactly one), the form
  of (F2)'s "cover with bounded overlap" confirmed in ruling L99-F2far;
* `lintegral_mul_le_of_ball`: the `L¹`–sup pairing on each ball of the cover;
* `gaussianDecay_add_le`: the ball shift of the Gaussian, `|w|² ⩽ (1+η)|w+u|² + (1+η⁻¹)|u|²`;
* `lintegral_pairing_le`: with `ρ = √t/8` and `t ⩽ s` (L99-ts), an `L̲²` bound `A G_{α₁}(t, z′ − y)` on every
  ball of the cover gives `∫ F |∇P̄(s, x − ·)| ⩽ C A B G_{α₁}(t + s, y − x)` (the Gaussian convolution
  `lintegral_heatKernel_mul_gaussianDecay`);
* `lintegral_near_le`: the near balls, (8.71) at `r = √t/2` restricted to `B_{√t/8}(z′)` (not (8.71) at
  `r = √t/8`), as ruling L99-F2far requires;
* `exists_far_gradP_le`: `∇P` on the far balls by Lemma 8.2 at the time slice and (E.7) (ruling L99-F2far).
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
  rw [lintegral_lintegral_swap (f := fun z' z => {p : Vec d × Vec d | euclideanNorm (p.2 - p.1) < ρ}.indicator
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
theorem lintegral_mul_le_of_ball {ρ : ℝ} (hρ : 0 < ρ) {F g M N : Vec d → ℝ} (hF : Measurable F) (hF0 : ∀ z, 0 ≤ F z)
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

/-- **The pairing against `∇P̄(s, x − ·)` on the cover** (Step 2, (F2) with ruling L99-F2far, fixed radius
`ρ = √t/8`): if on every ball `B_ρ(z')` the `L̲²` norm of `F` is at most `A G_{α₁}(t, z' − y)` and
`g ⩽ B G_{(1+η)α₁}(s, x − ·)`, then for `t ⩽ s`,
`∫ F g ⩽ A B e^{(1+η)α₁/(256η)} (4π/α₁)^{d/2} G_{α₁}(t + s, y − x)`. -/
theorem lintegral_pairing_le {t s α₁ η A B : ℝ} (ht : 0 < t) (hts : t ≤ s) (hα₁ : 0 < α₁) (hη : 0 < η)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (x y : Vec d) {F g : Vec d → ℝ} (hF : Measurable F) (hF0 : ∀ z, 0 ≤ F z)
    (hg : Measurable g)
    (hFb : ∀ z', ∫⁻ z in ball z' (Real.sqrt t / 8), ENNReal.ofReal (F z ^ 2) ≤
      ENNReal.ofReal (volume.real (ball (0 : Vec d) (Real.sqrt t / 8)) *
        (A * gaussianDecay α₁ t (z' - y)) ^ 2))
    (hgb : ∀ z, g z ≤ B * gaussianDecay ((1 + η) * α₁) s (x - z)) :
    ∫⁻ z, ENNReal.ofReal (F z) * ENNReal.ofReal (g z) ≤
      ENNReal.ofReal (A * B * Real.exp ((1 + η) * α₁ / (256 * η)) * (4 * Real.pi / α₁) ^ ((d : ℝ) / 2) *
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
    have h := gaussianDecay_add_le (γ := (1 + η) * α₁) (τ := s) (by positivity) hs hη (x - z') (z' - z)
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
  have hmain := lintegral_mul_le_of_ball hρ hF hF0 hg (M := fun z' => A * gaussianDecay α₁ t (z' - y))
    (N := fun z' => B * E * gaussianDecay α₁ s (x - z')) (fun z' => mul_nonneg hA (hG0 _ ht _)) hFb hshift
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
Lemma 8.2 at the time slice (`exists_lintegral_ball_slice_le_of_osc`) on `B_{√t/8}(z′)`, with the sup of
`|P|` on `B_{√t/2}(z′) × [3t/4, t]` from the Aronson bound (E.7) (`Lemma918Bridges.green_gaussian_bound`)
and the ball shift; written for `∇_yP(t, y, ·)`, which is `∇ₓP(t, ·, y)` almost everywhere (E.3). -/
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
  have hsub : ball z' (Real.sqrt t / 8) ⊆ ball z' (Real.sqrt t / 2) := fun z (hz : euclideanNorm _ < _) =>
    show euclideanNorm _ < _ by linarith [Real.sqrt_nonneg t]
  have h := E8.lintegral_euclideanSq_le_of_vectorRms_le (volume_ball_lt_top z' _).ne hf hm0 hrms
  refine (lintegral_mono_set hsub).trans (h.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_)))
  rw [measureReal_def, E8.volume_ball_center z' (by positivity), ← measureReal_def,
    show Real.sqrt t / 2 = 4 * (Real.sqrt t / 8) by ring, volume_ball_four_mul hρ,
    show (4 : ℝ) ^ d = (2 ^ d) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
  ring

end Lemma99Step2

end QSH
