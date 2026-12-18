import QuantitativeStochasticHomogenization.Ch04.Sec06.Proposition427AdaptedHeat
import QuantitativeStochasticHomogenization.Ch04.Sec06.Proposition427StepsRandomH

/-!
# Proposition 4.27, Step 7: the semigroup of `Φ^ā` and `E ∫ ā∇H^ā · ∇φ_e`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Proposition 4.27, Step 7, the chain for `Σ E Y_k` (p. 188), under the erratum
E-4.27-S6 (the heat kernel `Φ^ā` of `∂_t = ∇·ā∇` in place of the printed `Φ`).

* (a) **The semigroup in gradient form** (`p427_integral_adaptedHeatField_semigroup`): for `g`
  Gaussian integrable and `t > 0`,
  `∫ ā∇Φ^ā(t, x) · g(x) dx = ∫ ā∇Φ^ā(t/2, y) · (∫ Φ^ā(t/2, y − z) g(z) dz) dy`.
  In the frame `U ā v = λ ⊙ U v` the field is `ā∇Φ^ā(t) = −Uᵀ(λ ⊙ G(t))`, `G_m(t)` the frame
  derivatives of the Gaussian (`p427_dot_adaptedHeatField_frame`), and
  `G_m(t) = G_m(t/2) ∗ Φ^ā(t/2)` (`p427_integral_rotKernel_single_mul_adaptedHeat`, from the
  semigroup of the products `integral_anisoKernel_single_sub_mul_anisoKernel_zero`), with Fubini
  (`p427_integral_conv_swap`).
* (b) **`|E ∫ ā∇H^ā · ∇φ_e| ≤ C`** (`p427_expectation_heatGrad_bound`), uniformly in `1 ≤ r ≤ R`:
  `∇H^ā = ∫_{r²}^{R²} ∇Φ^ā(t) dt` (`p427_heatField_eq`), (a), Fubini in `(w, y, t)`, the
  expectation bound (3.106^ā) at `t/2 ≥ 1/2` (`p427_expectation_adaptedHeat_grad`), the bound
  `‖ā∇Φ^ā(t/2)‖_{L¹} ≤ C` (`integral_abs_anisoKernel_single_le`), and
  `∫_{r²}^{R²} e^{−ct} dt ≤ 1/c`. The integrability majorant is the Tonelli bound
  `p427_lintegral_heat_grad_le`.

The print has "≤ C + C exp(−cr)"; the bound `≤ C` is what the chain uses.
-/

open MeasureTheory Filter Set
open scoped ENNReal Matrix

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

private theorem p427_abs_apply_le_euclideanNorm (x : Vec d) (m : Fin d) :
    |x m| ≤ euclideanNorm x := by
  refine Real.abs_le_sqrt ?_
  show x m ^ 2 ≤ ∑ i, x i * x i
  rw [sq]
  exact Finset.single_le_sum (f := fun i => x i * x i) (fun i _ => mul_self_nonneg (x i))
    (Finset.mem_univ m)

/-- `|(Uv)_m| ≤ (d + 1)‖v‖` for an orthogonal `U`. -/
private theorem p427_abs_mulVec_apply_le {U : Mat d} (hU : U.transpose * U = 1) (v : Vec d)
    (m : Fin d) : |(U *ᵥ v) m| ≤ ((d : ℝ) + 1) * ‖v‖ :=
  ((p427_abs_apply_le_euclideanNorm _ m).trans (euclideanNorm_mulVec_of_orthogonal hU v).le).trans
    (euclideanNorm_le_dimension_mul_norm v)

private theorem p427_euclideanHeatKernel_pos {t : ℝ} (ht : 0 < t) (x : Vec d) :
    0 < euclideanHeatKernel t x := by
  unfold euclideanHeatKernel
  exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)

/-! ## The frame kernels -/

/-- The frame Gaussians and their derivatives at times `λ_k τ`, `τ ∈ [τ₁, τ₂]`, `1 ≤ λ_k ≤ Λ`,
have the Euclidean majorant `B Φ(2Λτ₂)`. -/
theorem p427_abs_rotKernel_frame_le {U : Mat d} (hU : U.transpose * U = 1) (hΛ : 1 ≤ Λ)
    {lam : Fin d → ℝ} (hlam : ∀ k, 1 ≤ lam k ∧ lam k ≤ Λ) (n : Fin d → ℕ) {τ₁ τ₂ : ℝ}
    (hτ₁ : 0 < τ₁) (hτ : τ₁ ≤ τ₂) : ∃ B : ℝ, 0 ≤ B ∧ ∀ τ ∈ Icc τ₁ τ₂, ∀ z y : Vec d,
      |rotKernel U (fun k => lam k * τ) n z y| ≤
        B * euclideanHeatKernel (2 * (Λ * τ₂)) (z - y) := by
  have hτ₂ : τ₁ ≤ Λ * τ₂ := hτ.trans (le_mul_of_one_le_left (by linarith) hΛ)
  obtain ⟨B, hB0, hB⟩ := exists_abs_anisoKernel_le n hτ₁ hτ₂
  refine ⟨B, hB0, fun τ hτm z y => ?_⟩
  have h := hB (fun k => lam k * τ) (fun k => ⟨by nlinarith [(hlam k).1, hτm.1],
    by nlinarith [(hlam k).1, (hlam k).2, hτm.1, hτm.2]⟩) (U *ᵥ (z - y))
  rw [euclideanHeatKernel_mulVec_of_orthogonal hU] at h
  exact h

/-- Departure from the printed proof (erratum E-4.27-S6): **the field `ā∇Φ^ā(t)` in the frame of `ā`**. For
`U ā v = λ ⊙ U v`, `Q = Uᵀ diag(√λ)`:
`ā∇Φ^ā(t, y) · v = −Σ_m λ_m G_m(t, y) (Uv)_m`, `G_m(t) = rotKernel U (λt) e_m 0`
(`p427_rotKernel_single_eq`). -/
theorem p427_dot_adaptedHeatField_frame {U : Mat d} (hU : U.transpose * U = 1)
    {lam : Fin d → ℝ} (hlam : ∀ k, 0 < lam k) {A : Mat d}
    (hA : ∀ v, U *ᵥ (A *ᵥ v) = fun k => lam k * (U *ᵥ v) k) {t : ℝ} (ht : 0 < t) (y v : Vec d) :
    dot (A *ᵥ gradient (p427AdaptedHeatKernel (p427FrameRoot U lam) t) y) v =
      -∑ m, lam m * rotKernel U (fun k => lam k * t) (Pi.single m 1) 0 y * (U *ᵥ v) m := by
  set w := gradient (p427AdaptedHeatKernel (p427FrameRoot U lam) t) y with hw
  have hG : ∀ m, rotKernel U (fun k => lam k * t) (Pi.single m 1) 0 y = -(U *ᵥ w) m := fun m => by
    rw [p427_rotKernel_single_eq hU hlam ht m y]
    simp [hw, Matrix.mulVec, dotProduct, gradient]
  have h1 : A *ᵥ w = U.transpose *ᵥ (U *ᵥ (A *ᵥ w)) := by
    rw [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
  simp only [hG, mul_neg, neg_mul, Finset.sum_neg_distrib, neg_neg]
  rw [h1, hA w]
  simp only [dot, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun _ _ => by ring

/-- Departure from the printed proof (erratum E-4.27-S6): **the semigroup of the frame kernels**,
`∫ G_m(t/2, y) Φ^ā(t/2, y − z) dy = G_m(t, z)` (the products' semigroup
`integral_anisoKernel_single_sub_mul_anisoKernel_zero`, through the bridge
`p427AdaptedHeatKernel_frameRoot` and the rotation `y ↦ Uy`). -/
theorem p427_integral_rotKernel_single_mul_adaptedHeat {U : Mat d} (hU : U.transpose * U = 1)
    {lam : Fin d → ℝ} (hlam : ∀ k, 0 < lam k) {t : ℝ} (ht : 0 < t) (m : Fin d) (z : Vec d) :
    ∫ y, rotKernel U (fun k => lam k * (t / 2)) (Pi.single m 1) 0 y *
        p427AdaptedHeatKernel (p427FrameRoot U lam) (t / 2) (y - z) =
      rotKernel U (fun k => lam k * t) (Pi.single m 1) 0 z := by
  have ht2 : 0 < t / 2 := half_pos ht
  have he : ∀ k, 0 < lam k * (t / 2) := fun k => mul_pos (hlam k) ht2
  obtain ⟨φ, hφ⟩ : ∃ φ : Vec d → ℝ, φ = fun v =>
      anisoKernel (fun k => lam k * (t / 2)) (Pi.single m 1) (-v) *
        anisoKernel (fun k => lam k * (t / 2)) 0 (v - U *ᵥ z) := ⟨_, rfl⟩
  have h1 : ∀ y, rotKernel U (fun k => lam k * (t / 2)) (Pi.single m 1) 0 y *
      p427AdaptedHeatKernel (p427FrameRoot U lam) (t / 2) (y - z) = φ (U *ᵥ y) := fun y => by
    rw [p427AdaptedHeatKernel_frameRoot hU hlam ht2, hφ]
    simp only [rotKernel, zero_sub, Matrix.mulVec_neg, Matrix.mulVec_sub]
  calc _ = ∫ y, φ (U *ᵥ y) := integral_congr_ae (Eventually.of_forall h1)
    _ = ∫ v, φ v := integral_comp_mulVec_of_orthogonal hU φ
    _ = ∫ u, φ (u + U *ᵥ z) := (integral_add_right_eq_self φ (U *ᵥ z)).symm
    _ = ∫ u, anisoKernel (fun k => lam k * (t / 2)) (Pi.single m 1) (-(U *ᵥ z) - u) *
          anisoKernel (fun k => lam k * (t / 2)) 0 u := by
        refine integral_congr_ae (Eventually.of_forall fun u => ?_)
        simp only [hφ]
        rw [add_sub_cancel_right, show -(u + U *ᵥ z) = -(U *ᵥ z) - u by abel]
    _ = anisoKernel (fun k => lam k * (t / 2) + lam k * (t / 2)) (Pi.single m 1) (-(U *ᵥ z)) :=
        integral_anisoKernel_single_sub_mul_anisoKernel_zero he he m _
    _ = _ := by
        simp only [rotKernel, zero_sub, Matrix.mulVec_neg]
        congr 1
        funext k
        ring

/-- `G_m(τ)` is integrable with `∫ |G_m(τ)| ≤ 1 + 1/(2λ_mτ)`
(`integral_abs_anisoKernel_single_le` and the rotation `y ↦ −Uy`). -/
theorem p427_integral_abs_rotKernel_single_le {U : Mat d} (hU : U.transpose * U = 1)
    {lam : Fin d → ℝ} (hlam : ∀ k, 0 < lam k) {τ : ℝ} (hτ : 0 < τ) (m : Fin d) :
    Integrable (fun y => |rotKernel U (fun k => lam k * τ) (Pi.single m 1) 0 y|) ∧
      ∫ y, |rotKernel U (fun k => lam k * τ) (Pi.single m 1) 0 y| ≤
        1 + 1 / (2 * (lam m * τ)) := by
  have he : ∀ k, 0 < lam k * τ := fun k => mul_pos (hlam k) hτ
  obtain ⟨hi, hb⟩ := integral_abs_anisoKernel_single_le he m
  have hU' : (-U).transpose * (-U) = 1 := by
    rw [Matrix.transpose_neg, neg_mul_neg, hU]
  have hfun : (fun y => |rotKernel U (fun k => lam k * τ) (Pi.single m 1) 0 y|) =
      fun y => |anisoKernel (fun k => lam k * τ) (Pi.single m 1) ((-U) *ᵥ y)| := funext fun y => by
    simp only [rotKernel, zero_sub, Matrix.mulVec_neg, Matrix.neg_mulVec]
  rw [hfun]
  exact ⟨(measurePreserving_mulVec_of_orthogonal hU').integrable_comp_of_integrable hi,
    (integral_comp_mulVec_of_orthogonal hU'
      (fun w => |anisoKernel (fun k => lam k * τ) (Pi.single m 1) w|)).trans_le hb⟩

/-! ## Fubini for the convolution -/

/-- `∫ Φ(s, y) Φ(s, y − z) dy = Φ(2s, z)` (the Euclidean semigroup). -/
private theorem p427_integral_heat_mul_heat_sub {s : ℝ} (hs : 0 < s) (z : Vec d) :
    ∫ y, euclideanHeatKernel s y * euclideanHeatKernel s (y - z) =
      euclideanHeatKernel (2 * s) z := by
  have h := integral_anisoKernel_sub_mul_heatKernel (d := d) (e := fun _ => s) (fun _ => hs) hs z
  have h2 : anisoKernel (fun k => (fun _ : Fin d => s) k + s) 0 z =
      euclideanHeatKernel (2 * s) z := by
    rw [← anisoKernel_const_eq (by linarith : (0 : ℝ) < 2 * s)]
    congr 1
    funext k
    ring
  rw [← h.trans h2]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  rw [anisoKernel_const_eq hs, mul_comm, show y - z = -(z - y) by abel, euclideanHeatKernel_neg]

/-- **Fubini for the convolution** against a Gaussian integrable `h`, for kernels with Gaussian
majorants: `∫ (∫ G(y) K(y − z) dy) h(z) dz = ∫ G(y) (∫ K(y − z) h(z) dz) dy`, the right side
integrable. -/
theorem p427_integral_conv_swap {G K h : Vec d → ℝ} (hGc : Continuous G) (hKc : Continuous K)
    {s B1 B0 : ℝ} (hs : 0 < s) (hB1 : 0 ≤ B1) (hB0 : 0 ≤ B0)
    (hGb : ∀ y, |G y| ≤ B1 * euclideanHeatKernel s y)
    (hKb : ∀ v, |K v| ≤ B0 * euclideanHeatKernel s v) (hh : GaussianIntegrable h) :
    Integrable (fun y => G y * ∫ z, K (y - z) * h z) ∧
      ∫ z, (∫ y, G y * K (y - z)) * h z = ∫ y, G y * ∫ z, K (y - z) * h z := by
  have hΦ0 : ∀ y : Vec d, 0 ≤ euclideanHeatKernel s y := fun y =>
    (p427_euclideanHeatKernel_pos hs y).le
  have hm : AEStronglyMeasurable (fun p : Vec d × Vec d => G p.2 * (K (p.2 - p.1) * h p.1))
      (volume.prod volume) :=
    (hGc.comp continuous_snd).aestronglyMeasurable.mul
      ((hKc.comp (continuous_snd.sub continuous_fst)).aestronglyMeasurable.mul hh.1.comp_fst)
  have hFi : ∀ z, Integrable (fun y => euclideanHeatKernel s y * euclideanHeatKernel s (y - z)) :=
    fun z => Integrable.of_integral_ne_zero (μ := volume)
      (f := fun y : Vec d => euclideanHeatKernel s y * euclideanHeatKernel s (y - z)) (by
      rw [p427_integral_heat_mul_heat_sub hs z]
      exact (p427_euclideanHeatKernel_pos (by linarith) z).ne')
  have hz : ∀ z, ∫⁻ y, ‖G y * (K (y - z) * h z)‖ₑ ≤
      ENNReal.ofReal (B1 * B0 * (euclideanHeatKernel (2 * s) (0 - z) * |h z|)) := fun z => by
    calc ∫⁻ y, ‖G y * (K (y - z) * h z)‖ₑ
        ≤ ∫⁻ y, ENNReal.ofReal (B1 * B0 * |h z| *
            (euclideanHeatKernel s y * euclideanHeatKernel s (y - z))) := by
          refine lintegral_mono fun y => ?_
          rw [← ofReal_norm]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          calc |G y| * (|K (y - z)| * |h z|)
              ≤ (B1 * euclideanHeatKernel s y) * ((B0 * euclideanHeatKernel s (y - z)) * |h z|) :=
                mul_le_mul (hGb y) (mul_le_mul_of_nonneg_right (hKb _) (abs_nonneg _))
                  (by positivity) (mul_nonneg hB1 (hΦ0 y))
            _ = _ := by ring
      _ = ENNReal.ofReal (∫ y, B1 * B0 * |h z| *
            (euclideanHeatKernel s y * euclideanHeatKernel s (y - z))) :=
          (ofReal_integral_eq_lintegral_ofReal ((hFi z).const_mul _)
            (Eventually.of_forall fun y => by
              have := hΦ0 y
              have := hΦ0 (y - z)
              positivity)).symm
      _ = _ := by
          rw [integral_const_mul, p427_integral_heat_mul_heat_sub hs z, zero_sub,
            euclideanHeatKernel_neg]
          ring_nf
  have hi : Integrable (fun p : Vec d × Vec d => G p.2 * (K (p.2 - p.1) * h p.1))
      (volume.prod volume) := by
    refine ⟨hm, ?_⟩
    show ∫⁻ p, ‖G p.2 * (K (p.2 - p.1) * h p.1)‖ₑ ∂(volume.prod volume) < ⊤
    rw [lintegral_prod _ hm.enorm]
    exact (lintegral_mono hz).trans_lt
      (((hh.2 (2 * s) (by linarith) 0).const_mul (B1 * B0)).lintegral_lt_top)
  refine ⟨hi.integral_prod_right.congr (Eventually.of_forall fun y => by
    simp only
    exact integral_const_mul _ _), ?_⟩
  calc ∫ z, (∫ y, G y * K (y - z)) * h z = ∫ z, ∫ y, G y * (K (y - z) * h z) := by
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        simp only
        rw [← integral_mul_const]
        exact integral_congr_ae (Eventually.of_forall fun y => mul_assoc _ _ _)
    _ = ∫ y, ∫ z, G y * (K (y - z) * h z) :=
        integral_integral_swap (f := fun z y => G y * (K (y - z) * h z)) hi
    _ = _ := integral_congr_ae (Eventually.of_forall fun y => integral_const_mul _ _)

/-- Departure from the printed proof (erratum E-4.27-S6): **the semigroup in the frame**, against a Gaussian
integrable `h`: `∫ G_m(t) h = ∫ G_m(t/2, y) (∫ Φ^ā(t/2, y − z) h(z) dz) dy`, the right
integrand integrable. -/
theorem p427_integral_rotKernel_single_mul_eq {U : Mat d} (hU : U.transpose * U = 1)
    (hΛ : 1 ≤ Λ) {lam : Fin d → ℝ} (hlam : ∀ k, 1 ≤ lam k ∧ lam k ≤ Λ) {t : ℝ} (ht : 0 < t)
    (m : Fin d) {h : Vec d → ℝ} (hh : GaussianIntegrable h) :
    Integrable (fun y => rotKernel U (fun k => lam k * (t / 2)) (Pi.single m 1) 0 y *
        ∫ z, p427AdaptedHeatKernel (p427FrameRoot U lam) (t / 2) (y - z) * h z) ∧
    ∫ x, rotKernel U (fun k => lam k * t) (Pi.single m 1) 0 x * h x =
      ∫ y, rotKernel U (fun k => lam k * (t / 2)) (Pi.single m 1) 0 y *
        ∫ z, p427AdaptedHeatKernel (p427FrameRoot U lam) (t / 2) (y - z) * h z := by
  have hlam0 : ∀ k, 0 < lam k := fun k => one_pos.trans_le (hlam k).1
  have ht2 : 0 < t / 2 := half_pos ht
  obtain ⟨B1, hB1, hb1⟩ := p427_abs_rotKernel_frame_le hU hΛ hlam (Pi.single m 1) ht2 le_rfl
  obtain ⟨B0, hB0, hb0⟩ := p427_abs_rotKernel_frame_le hU hΛ hlam 0 ht2 le_rfl
  have hKc : Continuous (p427AdaptedHeatKernel (p427FrameRoot U lam) (t / 2)) :=
    continuous_const.mul ((continuous_euclideanHeatKernel _).comp (continuous_mulVec _))
  have hGb : ∀ y, |rotKernel U (fun k => lam k * (t / 2)) (Pi.single m 1) 0 y| ≤
      B1 * euclideanHeatKernel (2 * (Λ * (t / 2))) y := fun y => by
    have h := hb1 (t / 2) ⟨le_rfl, le_rfl⟩ 0 y
    rwa [zero_sub, euclideanHeatKernel_neg] at h
  have hKb : ∀ v, |p427AdaptedHeatKernel (p427FrameRoot U lam) (t / 2) v| ≤
      B0 * euclideanHeatKernel (2 * (Λ * (t / 2))) v := fun v => by
    have h := hb0 (t / 2) ⟨le_rfl, le_rfl⟩ v 0
    rwa [← p427AdaptedHeatKernel_frameRoot hU hlam0 ht2, sub_zero] at h
  obtain ⟨hi, hsw⟩ := p427_integral_conv_swap (contDiff_rotKernel U _ _ 0).continuous hKc
    (by nlinarith : (0 : ℝ) < 2 * (Λ * (t / 2))) hB1 hB0 hGb hKb hh
  refine ⟨hi, Eq.trans ?_ hsw⟩
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  rw [p427_integral_rotKernel_single_mul_adaptedHeat hU hlam0 ht m z]

/-- `(U ∫ K(y − z) g(z) dz)_m = ∫ K(y − z) (Ug(z))_m dz` for a continuous kernel with a Gaussian
majorant and `g` with Gaussian integrable components. -/
private theorem p427_mulVec_integral_eq {K : Vec d → ℝ} (hKc : Continuous K) {s B0 : ℝ}
    (hs : 0 < s) (hKb : ∀ v, |K v| ≤ B0 * euclideanHeatKernel s v) {g : Vec d → Vec d}
    (hg : ∀ j, GaussianIntegrable (fun y => g y j)) (U : Mat d) (y : Vec d) (m : Fin d) :
    (U *ᵥ ∫ z, K (y - z) • g z) m = ∫ z, K (y - z) * ∑ j, U m j * g z j := by
  have hci : ∀ j, Integrable (fun z => K (y - z) * g z j) := fun j => by
    refine (((hg j).2 _ hs y).const_mul B0).mono'
      ((hKc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul (hg j).1)
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hKb _) (abs_nonneg _)
  have he : ∀ j, (∫ z, K (y - z) • g z) j = ∫ z, K (y - z) * g z j := fun j =>
    eval_integral (fun i => by simpa only [Pi.smul_apply, smul_eq_mul] using hci i) j
  simp only [Matrix.mulVec, dotProduct, he]
  have hfun : (fun z => K (y - z) * ∑ j, U m j * g z j) =
      fun z => ∑ j, U m j * (K (y - z) * g z j) := funext fun z => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hfun, integral_finsetSum _ fun j _ => (hci j).const_mul (U m j)]
  exact Finset.sum_congr rfl fun j _ => (integral_const_mul _ _).symm

/-- Departure from the printed proof (erratum E-4.27-S6): **the field `B∇Φ^ā(t)` in the frame of `ā`, any
weight `B`**. For `UᵀU = 1`, `Q = Uᵀ diag(√λ)` and any matrix `B`:
`B∇Φ^ā(t, y) · v = −Σ_m G_m(t, y) (U Bᵀ v)_m`, `G_m(t) = rotKernel U (λt) e_m 0`
(`p427_rotKernel_single_eq`). -/
theorem p427_dot_adaptedHeatField_frame_weight {U : Mat d} (hU : U.transpose * U = 1)
    {lam : Fin d → ℝ} (hlam : ∀ k, 0 < lam k) (B : Mat d) {t : ℝ} (ht : 0 < t) (y v : Vec d) :
    dot (B *ᵥ gradient (p427AdaptedHeatKernel (p427FrameRoot U lam) t) y) v =
      -∑ m, rotKernel U (fun k => lam k * t) (Pi.single m 1) 0 y * ((U * B.transpose) *ᵥ v) m := by
  set w := gradient (p427AdaptedHeatKernel (p427FrameRoot U lam) t) y with hw
  have hG : ∀ m, rotKernel U (fun k => lam k * t) (Pi.single m 1) 0 y = -(U *ᵥ w) m := fun m => by
    rw [p427_rotKernel_single_eq hU hlam ht m y]
    simp [hw, Matrix.mulVec, dotProduct, gradient]
  have h1 : w = U.transpose *ᵥ (U *ᵥ w) := by
    rw [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
  simp only [hG, neg_mul, Finset.sum_neg_distrib, neg_neg]
  change (B *ᵥ w) ⬝ᵥ v = (U *ᵥ w) ⬝ᵥ ((U * B.transpose) *ᵥ v)
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← h1,
    Matrix.mulVec_transpose, dotProduct_comm, Matrix.dotProduct_mulVec]
  exact dotProduct_comm _ _

/-- Departure from the printed proof (erratum E-4.27-S6): **(a) the semigroup of `Φ^ā` in gradient form, any
matrix weight `B`** (Step 7, p. 188; also a helper for Proposition 6.2, at
`B = J ā`). For a frame `UᵀU = 1`, `1 ≤ λ_k ≤ Λ`, `Q = Uᵀ diag(√λ)` (the kernel `Φ^ā` of the
frame `(U, λ)` of `ā`), any `B`, `g` with Gaussian integrable components and `t > 0`:
`∫ B∇Φ^ā(t, x) · g(x) dx = ∫ B∇Φ^ā(t/2, y) · (∫ Φ^ā(t/2, y − z) g(z) dz) dy`. -/
theorem p427_integral_adaptedHeatField_semigroup_weight {U : Mat d}
    (hU : U.transpose * U = 1) (hΛ : 1 ≤ Λ) {lam : Fin d → ℝ}
    (hlam : ∀ k, 1 ≤ lam k ∧ lam k ≤ Λ) (B : Mat d) {t : ℝ} (ht : 0 < t)
    {g : Vec d → Vec d} (hg : ∀ j, GaussianIntegrable (fun y => g y j)) :
    ∫ x, dot (B *ᵥ gradient (p427AdaptedHeatKernel (p427FrameRoot U lam) t) x) (g x) =
      ∫ y, dot (B *ᵥ gradient (p427AdaptedHeatKernel (p427FrameRoot U lam) (t / 2)) y)
        (∫ z, p427AdaptedHeatKernel (p427FrameRoot U lam) (t / 2) (y - z) • g z) := by
  have hlam0 : ∀ k, 0 < lam k := fun k => one_pos.trans_le (hlam k).1
  have ht2 : 0 < t / 2 := half_pos ht
  set M := U * B.transpose with hM
  have hh : ∀ m : Fin d, GaussianIntegrable (fun y => ∑ j, M m j * g y j) := fun m =>
    GaussianIntegrable.sum _ fun j _ => (hg j).const_mul _
  obtain ⟨B0, -, hb0⟩ := p427_abs_rotKernel_frame_le hU hΛ hlam 0 ht2 le_rfl
  have hKb : ∀ v, |p427AdaptedHeatKernel (p427FrameRoot U lam) (t / 2) v| ≤
      B0 * euclideanHeatKernel (2 * (Λ * (t / 2))) v := fun v => by
    have h := hb0 (t / 2) ⟨le_rfl, le_rfl⟩ v 0
    rwa [← p427AdaptedHeatKernel_frameRoot hU hlam0 ht2, sub_zero] at h
  have hs : (0 : ℝ) < 2 * (Λ * (t / 2)) := by nlinarith
  have hKm : Continuous (p427AdaptedHeatKernel (p427FrameRoot U lam) (t / 2)) :=
    continuous_const.mul ((continuous_euclideanHeatKernel _).comp (continuous_mulVec _))
  have hcomp := p427_mulVec_integral_eq hKm hs hKb hg M
  have hint : ∀ m, Integrable (fun x =>
      rotKernel U (fun k => lam k * t) (Pi.single m 1) 0 x * ∑ j, M m j * g x j) := fun m => by
    obtain ⟨C, -, hb⟩ := p427_abs_rotKernel_frame_le hU hΛ hlam (Pi.single m 1) ht le_rfl
    refine (((hh m).2 _ (by nlinarith : (0 : ℝ) < 2 * (Λ * t)) 0).const_mul C).mono'
      ((contDiff_rotKernel U _ _ 0).continuous.aestronglyMeasurable.mul (hh m).1)
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hb t ⟨le_rfl, le_rfl⟩ 0 x) (abs_nonneg _)
  have hL : ∀ x, dot (B *ᵥ gradient (p427AdaptedHeatKernel (p427FrameRoot U lam) t) x) (g x) =
      -∑ m, rotKernel U (fun k => lam k * t) (Pi.single m 1) 0 x * ∑ j, M m j * g x j :=
    fun x => p427_dot_adaptedHeatField_frame_weight hU hlam0 B ht x (g x)
  have hR : ∀ y, dot (B *ᵥ gradient (p427AdaptedHeatKernel (p427FrameRoot U lam) (t / 2)) y)
      (∫ z, p427AdaptedHeatKernel (p427FrameRoot U lam) (t / 2) (y - z) • g z) =
      -∑ m, rotKernel U (fun k => lam k * (t / 2)) (Pi.single m 1) 0 y *
        ∫ z, p427AdaptedHeatKernel (p427FrameRoot U lam) (t / 2) (y - z) *
          ∑ j, M m j * g z j := fun y => by
    rw [p427_dot_adaptedHeatField_frame_weight hU hlam0 B ht2, ← hM]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun m _ => by rw [hcomp y m])
  have hs2 := fun m => p427_integral_rotKernel_single_mul_eq hU hΛ hlam ht m (hh m)
  rw [integral_congr_ae (Eventually.of_forall hL), integral_congr_ae (Eventually.of_forall hR),
    integral_neg, integral_neg, integral_finsetSum _ fun m _ => hint m,
    integral_finsetSum _ fun m _ => (hs2 m).1]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun m _ => (hs2 m).2)

/-- Departure from the printed proof (erratum E-4.27-S6): **(a) the semigroup of `Φ^ā` in gradient form**
(Step 7, p. 188). For a frame `U ā v = λ ⊙ U v` with `1 ≤ λ_k ≤ Λ`,
`Q = Uᵀ diag(√λ)`, `g` with Gaussian integrable components and `t > 0`:
`∫ ā∇Φ^ā(t, x) · g(x) dx = ∫ ā∇Φ^ā(t/2, y) · (∫ Φ^ā(t/2, y − z) g(z) dz) dy`;
the case `B = ā` of `p427_integral_adaptedHeatField_semigroup_weight` (`hA` only names `ā`). -/
theorem p427_integral_adaptedHeatField_semigroup {U : Mat d} (hU : U.transpose * U = 1)
    (hΛ : 1 ≤ Λ) {lam : Fin d → ℝ} (hlam : ∀ k, 1 ≤ lam k ∧ lam k ≤ Λ) {A : Mat d}
    (hA : ∀ v, U *ᵥ (A *ᵥ v) = fun k => lam k * (U *ᵥ v) k) {t : ℝ} (ht : 0 < t)
    {g : Vec d → Vec d} (hg : ∀ j, GaussianIntegrable (fun y => g y j)) :
    ∫ x, dot (A *ᵥ gradient (p427AdaptedHeatKernel (p427FrameRoot U lam) t) x) (g x) =
      ∫ y, dot (A *ᵥ gradient (p427AdaptedHeatKernel (p427FrameRoot U lam) (t / 2)) y)
        (∫ z, p427AdaptedHeatKernel (p427FrameRoot U lam) (t / 2) (y - z) • g z) := by
  have _ := hA
  exact p427_integral_adaptedHeatField_semigroup_weight hU hΛ hlam A ht hg

/-! ## (b) The expectation -/

/-- The frame semigroup transfers decay of the adapted heat average of a
jointly measurable field to the expectation of one differentiated frame kernel.
The first Gaussian moment justifies the exchange of the two integrals. -/
theorem p427_expectation_rotKernel_single_le_of_field
    {P : Measure (CoefficientField d Λ)} [IsProbabilityMeasure P]
    (hΛ1 : 1 ≤ Λ) (g : CoefficientField d Λ → Vec d → Vec d)
    (hg : Measurable (fun p : CoefficientField d Λ × Vec d => g p.1 p.2))
    (hgiAE : ∀ᵐ a ∂P, ∀ j, GaussianIntegrable (fun y => g a y j))
    {M c C : ℝ}
    (hMb : ∀ (y : Vec d) (s : ℝ), 1 / 4 ≤ s →
      ∫⁻ a, (∫⁻ z, ENNReal.ofReal (euclideanHeatKernel s (y - z)) * ‖g a z‖ₑ) ∂P ≤
        ENNReal.ofReal M)
    (U : Mat d) (hU : U.transpose * U = 1) (lam : Fin d → ℝ)
    (hlam : ∀ k, 1 ≤ lam k ∧ lam k ≤ Λ)
    (hC : 0 < C)
    (hE : ∀ (y : Vec d) (t : ℝ), 1 / 2 ≤ t →
      Integrable (fun a => ∫ z, p427AdaptedHeatKernel (p427FrameRoot U lam) t (y - z) •
        g a z) P ∧
      euclideanNorm (∫ a, (∫ z, p427AdaptedHeatKernel (p427FrameRoot U lam) t (y - z) •
        g a z) ∂P) ≤ C * Real.exp (-(c * t)))
    (m : Fin d) (t : ℝ) (ht : 1 ≤ t) :
    |∫ a, (∫ x, rotKernel U (fun k => lam k * t) (Pi.single m 1) 0 x *
      ∑ j, U m j * g a x j) ∂P| ≤ (2 * C) * Real.exp (-(c / 2 * t)) := by
  have hlam0 : ∀ k, 0 < lam k := fun k => one_pos.trans_le (hlam k).1
  have ht0 : 0 < t := by linarith
  have ht2 : 0 < t / 2 := half_pos ht0
  have hτ : 1 / 2 ≤ t / 2 := by linarith
  have hs4 : 1 / 4 ≤ 2 * (Λ * (t / 2)) := by nlinarith
  have hs0 : 0 < 2 * (Λ * (t / 2)) := by linarith
  -- the kernels at time `t/2`
  obtain ⟨B0, hB0, hb0⟩ := p427_abs_rotKernel_frame_le hU hΛ1 hlam 0 ht2 le_rfl
  have hKb : ∀ v, |p427AdaptedHeatKernel (p427FrameRoot U lam) (t / 2) v| ≤
      B0 * euclideanHeatKernel (2 * (Λ * (t / 2))) v := fun v => by
    have h := hb0 (t / 2) ⟨le_rfl, le_rfl⟩ v 0
    rwa [← p427AdaptedHeatKernel_frameRoot hU hlam0 ht2, sub_zero] at h
  have hKc : Continuous (p427AdaptedHeatKernel (p427FrameRoot U lam) (t / 2)) :=
    continuous_const.mul ((continuous_euclideanHeatKernel _).comp (continuous_mulVec _))
  have hK0 : ∀ v, 0 ≤ p427AdaptedHeatKernel (p427FrameRoot U lam) (t / 2) v := fun v =>
    mul_nonneg (inv_nonneg.mpr (abs_nonneg _)) (p427_euclideanHeatKernel_nonneg ht2.le _)
  have hGc : Continuous (fun y => rotKernel U (fun k => lam k * (t / 2)) (Pi.single m 1) 0 y) :=
    (contDiff_rotKernel U _ _ 0).continuous
  obtain ⟨hGi, hGb⟩ := p427_integral_abs_rotKernel_single_le hU hlam0 ht2 m
  have hG2 : ∫ y, |rotKernel U (fun k => lam k * (t / 2)) (Pi.single m 1) 0 y| ≤ 2 := by
    have hx : 1 ≤ 2 * (lam m * (t / 2)) := by nlinarith [(hlam m).1]
    have := (div_le_one (by linarith)).mpr hx
    linarith
  -- the averages `F(w, y) = ∫ Φ^ā(t/2, y − z) ∇φ_e(w, z) dz` and their majorants
  set F : CoefficientField d Λ × Vec d → Vec d := fun p =>
    ∫ z, p427AdaptedHeatKernel (p427FrameRoot U lam) (t / 2) (p.2 - z) • g p.1 z with hFdef
  set L : CoefficientField d Λ × Vec d → ℝ≥0∞ := fun p =>
    ∫⁻ z, ENNReal.ofReal (p427AdaptedHeatKernel (p427FrameRoot U lam) (t / 2) (p.2 - z)) *
      ‖g p.1 z‖ₑ with hLdef
  have hFm : StronglyMeasurable F :=
    StronglyMeasurable.integral_prod_right' (f := fun q : (CoefficientField d Λ × Vec d) × Vec d =>
      p427AdaptedHeatKernel (p427FrameRoot U lam) (t / 2) (q.1.2 - q.2) • g q.1.1 q.2)
      ((hKc.measurable.comp (measurable_fst.snd.sub measurable_snd)).smul
        (hg.comp (measurable_fst.fst.prodMk measurable_snd))).stronglyMeasurable
  have hLm : Measurable L :=
    Measurable.lintegral_prod_right' (f := fun q : (CoefficientField d Λ × Vec d) × Vec d =>
      ENNReal.ofReal (p427AdaptedHeatKernel (p427FrameRoot U lam) (t / 2) (q.1.2 - q.2)) *
        ‖g q.1.1 q.2‖ₑ)
      ((ENNReal.measurable_ofReal.comp
        (hKc.measurable.comp (measurable_fst.snd.sub measurable_snd))).mul
        (hg.comp (measurable_fst.fst.prodMk measurable_snd)).enorm)
  have hFL : ∀ p, ‖F p‖ₑ ≤ L p := fun p => (enorm_integral_le_lintegral_enorm _).trans
    (le_of_eq (lintegral_congr fun z => by rw [enorm_smul, Real.enorm_of_nonneg (hK0 _)]))
  have hEL : ∀ y, ∫⁻ a, L (a, y) ∂P ≤ ENNReal.ofReal (B0 * M) := fun y => by
    calc ∫⁻ a, L (a, y) ∂P
        ≤ ∫⁻ a, ENNReal.ofReal B0 * (∫⁻ z, ENNReal.ofReal
            (euclideanHeatKernel (2 * (Λ * (t / 2))) (y - z)) * ‖g a z‖ₑ) ∂P := by
          refine lintegral_mono fun a => ?_
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_mono fun z => ?_
          rw [← mul_assoc, ← ENNReal.ofReal_mul hB0]
          exact mul_le_mul' (ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hKb _))) le_rfl
      _ = ENNReal.ofReal B0 * ∫⁻ a, (∫⁻ z, ENNReal.ofReal
            (euclideanHeatKernel (2 * (Λ * (t / 2))) (y - z)) * ‖g a z‖ₑ) ∂P :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal B0 * ENNReal.ofReal M := mul_le_mul' le_rfl (hMb y _ hs4)
      _ = _ := (ENNReal.ofReal_mul hB0).symm
  -- pathwise: the semigroup in the frame
  have hpath : ∀ᵐ a ∂P, ∫ x, rotKernel U (fun k => lam k * t) (Pi.single m 1) 0 x *
      ∑ j, U m j * g a x j =
        ∫ y, rotKernel U (fun k => lam k * (t / 2)) (Pi.single m 1) 0 y * (U *ᵥ F (a, y)) m := by
    filter_upwards [hgiAE] with a hgi
    rw [(p427_integral_rotKernel_single_mul_eq hU hΛ1 hlam ht0 m
      (GaussianIntegrable.sum _ fun j _ => (hgi j).const_mul (U m j))).2]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only
    rw [p427_mulVec_integral_eq hKc hs0 hKb hgi U y m]
  -- Fubini in `(w, y)`
  have hfm : StronglyMeasurable (fun p : CoefficientField d Λ × Vec d =>
      rotKernel U (fun k => lam k * (t / 2)) (Pi.single m 1) 0 p.2 * (U *ᵥ F p) m) :=
    ((hGc.measurable.comp measurable_snd).mul ((measurable_pi_apply m).comp
      ((continuous_mulVec U).measurable.comp hFm.measurable))).stronglyMeasurable
  have hJm : Measurable (fun p : CoefficientField d Λ × Vec d => ENNReal.ofReal
      |rotKernel U (fun k => lam k * (t / 2)) (Pi.single m 1) 0 p.2| *
        (ENNReal.ofReal ((d : ℝ) + 1) * L p)) :=
    (ENNReal.measurable_ofReal.comp (hGc.measurable.comp measurable_snd).abs).mul
      (measurable_const.mul hLm)
  have hfi : Integrable (fun p : CoefficientField d Λ × Vec d =>
      rotKernel U (fun k => lam k * (t / 2)) (Pi.single m 1) 0 p.2 * (U *ᵥ F p) m)
      (P.prod volume) := by
    refine ⟨hfm.aestronglyMeasurable, ?_⟩
    show ∫⁻ p, ‖rotKernel U (fun k => lam k * (t / 2)) (Pi.single m 1) 0 p.2 *
      (U *ᵥ F p) m‖ₑ ∂(P.prod volume) < ⊤
    calc ∫⁻ p, ‖rotKernel U (fun k => lam k * (t / 2)) (Pi.single m 1) 0 p.2 *
          (U *ᵥ F p) m‖ₑ ∂(P.prod volume)
        ≤ ∫⁻ p, ENNReal.ofReal |rotKernel U (fun k => lam k * (t / 2)) (Pi.single m 1) 0 p.2| *
            (ENNReal.ofReal ((d : ℝ) + 1) * L p) ∂(P.prod volume) := by
          refine lintegral_mono fun p => ?_
          rw [enorm_mul, Real.enorm_eq_ofReal_abs]
          refine mul_le_mul' le_rfl ?_
          rw [Real.enorm_eq_ofReal_abs]
          calc ENNReal.ofReal |(U *ᵥ F p) m| ≤ ENNReal.ofReal (((d : ℝ) + 1) * ‖F p‖) :=
                ENNReal.ofReal_le_ofReal (p427_abs_mulVec_apply_le hU _ m)
            _ = ENNReal.ofReal ((d : ℝ) + 1) * ‖F p‖ₑ := by
                rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (d : ℝ) + 1), ofReal_norm]
            _ ≤ _ := mul_le_mul' le_rfl (hFL p)
      _ = ∫⁻ y, ∫⁻ a, ENNReal.ofReal
            |rotKernel U (fun k => lam k * (t / 2)) (Pi.single m 1) 0 y| *
              (ENNReal.ofReal ((d : ℝ) + 1) * L (a, y)) ∂P := by
          rw [lintegral_prod _ hJm.aemeasurable, lintegral_lintegral_swap hJm.aemeasurable]
      _ ≤ ∫⁻ y, ENNReal.ofReal
            |rotKernel U (fun k => lam k * (t / 2)) (Pi.single m 1) 0 y| *
              (ENNReal.ofReal ((d : ℝ) + 1) * ENNReal.ofReal (B0 * M)) := by
          refine lintegral_mono fun y => ?_
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (hEL y))
      _ = (∫⁻ y, ENNReal.ofReal
            |rotKernel U (fun k => lam k * (t / 2)) (Pi.single m 1) 0 y|) *
              (ENNReal.ofReal ((d : ℝ) + 1) * ENNReal.ofReal (B0 * M)) :=
          lintegral_mul_const' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      _ < ⊤ := ENNReal.mul_lt_top hGi.lintegral_lt_top
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  -- the expectation of `F`
  have hEF : ∀ y, ∫ a, (U *ᵥ F (a, y)) m ∂P = (U *ᵥ ∫ a, F (a, y) ∂P) m := fun y => by
    obtain ⟨hFi, -⟩ := hE y (t / 2) hτ
    have hc := integrable_pi_iff.mp (show Integrable (fun a => F (a, y)) P from hFi)
    simp only [Matrix.mulVec, dotProduct]
    rw [integral_finsetSum _ fun j _ => (hc j).const_mul _]
    exact Finset.sum_congr rfl fun j _ => by rw [integral_const_mul, eval_integral hc j]
  have hb : ∀ y, ‖rotKernel U (fun k => lam k * (t / 2)) (Pi.single m 1) 0 y *
      (U *ᵥ ∫ a, F (a, y) ∂P) m‖ ≤
        |rotKernel U (fun k => lam k * (t / 2)) (Pi.single m 1) 0 y| *
          (C * Real.exp (-(c * (t / 2)))) := fun y => by
    obtain ⟨-, hB⟩ := hE y (t / 2) hτ
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (((p427_abs_apply_le_euclideanNorm _ m).trans
      (euclideanNorm_mulVec_of_orthogonal hU _).le).trans hB) (abs_nonneg _)
  rw [integral_congr_ae hpath, integral_integral_swap (f := fun a y =>
    rotKernel U (fun k => lam k * (t / 2)) (Pi.single m 1) 0 y * (U *ᵥ F (a, y)) m) hfi,
    ← Real.norm_eq_abs]
  calc ‖∫ y, ∫ a, rotKernel U (fun k => lam k * (t / 2)) (Pi.single m 1) 0 y *
        (U *ᵥ F (a, y)) m ∂P‖
      = ‖∫ y, rotKernel U (fun k => lam k * (t / 2)) (Pi.single m 1) 0 y *
          (U *ᵥ ∫ a, F (a, y) ∂P) m‖ := by
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only
        rw [integral_const_mul, hEF]
    _ ≤ ∫ y, |rotKernel U (fun k => lam k * (t / 2)) (Pi.single m 1) 0 y| *
          (C * Real.exp (-(c * (t / 2)))) :=
        norm_integral_le_of_norm_le (hGi.mul_const _) (Eventually.of_forall hb)
    _ ≤ 2 * (C * Real.exp (-(c * (t / 2)))) := by
        rw [integral_mul_const]
        exact mul_le_mul_of_nonneg_right hG2 (by positivity)
    _ = 2 * C * Real.exp (-(c / 2 * t)) := by
        rw [show c * (t / 2) = c / 2 * t by ring]
        ring

/-- Departure from the printed proof (erratum E-4.27-S6): **the expectation of one frame term at time `t ≥ 1`**,
`|E ∫ G_m(t, x) (U∇φ_e(x))_m dx| ≤ C e^{-ct}`, with `c, C` chosen before the law: the semigroup in
the frame (`p427_integral_rotKernel_single_mul_eq`), Fubini in `(w, y)` (majorant
`p427_lintegral_heat_grad_le`), (3.106^ā) at `t/2 ≥ 1/2` (`p427_expectation_adaptedHeat_grad`)
and `∫ |G_m(t/2)| ≤ 2` (`p427_integral_abs_rotKernel_single_le`). -/
theorem p427_expectation_rotKernel_single_le (hd : 2 ≤ d) (hΛ : 1 < Λ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ (S : HomogenizationData P) (e : Vec d), euclideanNorm e ≤ 1 →
      ∀ (U : Mat d), U.transpose * U = 1 → ∀ lam : Fin d → ℝ, (∀ k, 1 ≤ lam k ∧ lam k ≤ Λ) →
      ∀ (m : Fin d) (t : ℝ), 1 ≤ t →
        |∫ a, (∫ x, rotKernel U (fun k => lam k * t) (Pi.single m 1) 0 x *
          ∑ j, U m j * (S.corrector e).grad a x j) ∂P| ≤ C * Real.exp (-(c * t)) := by
  obtain ⟨c, C, hc, hC, hE⟩ := p427_expectation_adaptedHeat_grad hd hΛ
  obtain ⟨M, -, hMb⟩ := p427_lintegral_heat_grad_le hd hΛ
  refine ⟨c / 2, 2 * C, half_pos hc, by positivity, fun P hP S e he U hU lam hlam m t ht => ?_⟩
  have := hP.1
  have hgi : ∀ᵐ a ∂P, ∀ j, GaussianIntegrable (fun y => (S.corrector e).grad a y j) := by
    filter_upwards [Corrector.ae_heatCalculusData hΛ.le (S.corrector e)] with a ha
    exact fun j => ⟨ha.aestronglyMeasurable_grad j, fun s hs x => ha.integrable_grad s hs x j⟩
  exact p427_expectation_rotKernel_single_le_of_field hΛ.le (S.corrector e).grad
    (S.corrector e).measurable_grad hgi (hMb P hP S e he) U hU lam hlam hC
    (hE P hP S e he U hU lam hlam) m t ht

/-- `∫_{r²}^{R²} e^{−ct} dt ≤ 1/c`. -/
private theorem p427_integral_exp_neg_Ioc_le {c : ℝ} (hc : 0 < c) {a b : ℝ} (ha : 0 ≤ a) :
    ∫ t in Ioc a b, Real.exp (-(c * t)) ≤ 1 / c := by
  have hI := integrableOn_exp_mul_Ioi (a := -c) (by linarith) 0
  calc ∫ t in Ioc a b, Real.exp (-(c * t)) = ∫ t in Ioc a b, Real.exp (-c * t) := by
        simp only [neg_mul]
    _ ≤ ∫ t in Ioi 0, Real.exp (-c * t) :=
        setIntegral_mono_set hI (Eventually.of_forall fun t => (Real.exp_pos _).le)
          (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi ha)).eventuallyLE
    _ = 1 / c := by
        rw [integral_exp_mul_Ioi (by linarith) 0, mul_zero, Real.exp_zero]
        field_simp

/-- Integrating the differentiated heat averages over time gives a uniform
expectation bound for pairing the field with the gradient of the heat potential. -/
theorem p427_expectation_heatGrad_bound_of_field
    {P : Measure (CoefficientField d Λ)} [IsProbabilityMeasure P]
    (hΛ1 : 1 ≤ Λ) (g : CoefficientField d Λ → Vec d → Vec d)
    (hg : Measurable (fun p : CoefficientField d Λ × Vec d => g p.1 p.2))
    (hgiAE : ∀ᵐ a ∂P, ∀ j, GaussianIntegrable (fun y => g a y j))
    {M c C : ℝ}
    (hMb : ∀ (y : Vec d) (s : ℝ), 1 / 4 ≤ s →
      ∫⁻ a, (∫⁻ z, ENNReal.ofReal (euclideanHeatKernel s (y - z)) * ‖g a z‖ₑ) ∂P ≤
        ENNReal.ofReal M)
    (U : Mat d) (hU : U.transpose * U = 1) (lam : Fin d → ℝ)
    (hlam : ∀ k, 1 ≤ lam k ∧ lam k ≤ Λ)
    (hc : 0 < c) (hC : 0 < C)
    (hY : ∀ (m : Fin d) (t : ℝ), 1 ≤ t →
      |∫ a, (∫ x, rotKernel U (fun k => lam k * t) (Pi.single m 1) 0 x *
        ∑ j, U m j * g a x j) ∂P| ≤ C * Real.exp (-(c * t)))
    (A : Mat d) (hA : ∀ v, U *ᵥ (A *ᵥ v) = fun k => lam k * (U *ᵥ v) k)
    (r R : ℝ) (hr : 1 ≤ r) (hrR : r ≤ R) :
    Integrable (fun a => ∫ x, dot (A *ᵥ gradient
      (p427AdaptedHeatPotential (p427FrameRoot U lam) r R) x) (g a x)) P ∧
    |∫ a, (∫ x, dot (A *ᵥ gradient (p427AdaptedHeatPotential (p427FrameRoot U lam) r R) x)
      (g a x)) ∂P| ≤ d * Λ * C / c + 1 := by
  have hlam0 : ∀ k, 0 < lam k := fun k => one_pos.trans_le (hlam k).1
  have hr0 : 0 < r := by linarith
  have hle : r ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hr0.le hrR 2
  have hr1 : 1 ≤ r ^ 2 := by nlinarith
  -- pathwise: `∫ ā∇H^ā · ∇φ_e = −Σ_m β_m ∫₀¹ ∫ ∂^{(m)}G_u (U∇φ_e)_m`
  have hpath : ∀ᵐ a ∂P, ∫ x, dot (A *ᵥ gradient
      (p427AdaptedHeatPotential (p427FrameRoot U lam) r R) x) (g a x) =
        -∑ m, p427HeatBeta lam r R m * ∫ u in Ioc (0 : ℝ) 1, ∫ y,
          rotKernel U (p427HeatTimes lam r R u) (Pi.single m 1) 0 y * ∑ j, U m j * g a y j := by
    filter_upwards [hgiAE] with a hgi
    have hh : ∀ m : Fin d, GaussianIntegrable (fun y => ∑ j, U m j * g a y j) := fun m =>
      GaussianIntegrable.sum _ fun j _ => (hgi j).const_mul _
    have hsw := fun m => p427_integral_heatGrad_swap hU hΛ1 hlam hr0 hrR m (hh m)
    have hdot : ∀ y, dot (A *ᵥ gradient (p427AdaptedHeatPotential (p427FrameRoot U lam) r R) y)
        (g a y) = -∑ m, p427HeatBeta lam r R m * ((∫ u in Ioc (0 : ℝ) 1,
          rotKernel U (p427HeatTimes lam r R u) (Pi.single m 1) 0 y) * ∑ j, U m j * g a y j) := by
      intro y
      have hi : ∀ i, (A *ᵥ gradient (p427AdaptedHeatPotential (p427FrameRoot U lam) r R) y) i =
          -∑ m, p427HeatBeta lam r R m * U m i * ∫ u in Ioc (0 : ℝ) 1,
            rotKernel U (p427HeatTimes lam r R u) (Pi.single m 1) 0 y := fun i => by
        rw [p427_heatField_eq hU hlam0 hA hr0 hrR y i, neg_neg]
      simp only [dot, hi, neg_mul, Finset.sum_neg_distrib, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      congr 1
      exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => by ring
    rw [integral_congr_ae (Eventually.of_forall hdot), integral_neg,
      integral_finsetSum _ fun m _ => ((hsw m).1.const_mul _)]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [integral_const_mul, (hsw m).2.2]
  -- Fubini in `(w, u)`: the Tonelli majorant
  have hprod : ∀ m : Fin d, Integrable (fun p : CoefficientField d Λ × ℝ => ∫ y,
      rotKernel U (p427HeatTimes lam r R p.2) (Pi.single m 1) 0 y * ∑ j, U m j * g p.1 y j)
      (P.prod (volume.restrict (Ioc (0 : ℝ) 1))) := fun m => by
    obtain ⟨B, hB0, hB⟩ := exists_abs_anisoKernel_le (Pi.single m 1 : Fin d → ℕ) (pow_pos hr0 2)
      (hle.trans (le_mul_of_one_le_left (sq_nonneg R) hΛ1))
    have hs4 : 1 / 4 ≤ 2 * (Λ * R ^ 2) := by nlinarith
    have hBu : ∀ u ∈ Icc (0 : ℝ) 1, ∀ y,
        |rotKernel U (p427HeatTimes lam r R u) (Pi.single m 1) 0 y| ≤
          B * euclideanHeatKernel (2 * (Λ * R ^ 2)) (0 - y) := fun u hu y => by
      have h := hB _ (p427HeatTimes_mem hlam hr0.le hrR hu) (U *ᵥ (0 - y))
      rwa [euclideanHeatKernel_mulVec_of_orthogonal hU] at h
    have hw : Measurable fun q : (CoefficientField d Λ × ℝ) × Vec d => U *ᵥ (0 - q.2) :=
      ((continuous_mulVec U).comp (continuous_const.sub continuous_id)).measurable.comp
        measurable_snd
    have htm : Measurable fun q : (CoefficientField d Λ × ℝ) × Vec d =>
        p427HeatTimes lam r R q.1.2 := by
      show Measurable fun q : (CoefficientField d Λ × ℝ) × Vec d =>
        fun k => p427HeatAlpha lam r k + p427HeatBeta lam r R k * q.1.2
      fun_prop
    have hFm : StronglyMeasurable (fun p : CoefficientField d Λ × ℝ => ∫ y,
        rotKernel U (p427HeatTimes lam r R p.2) (Pi.single m 1) 0 y * ∑ j, U m j * g p.1 y j) :=
      StronglyMeasurable.integral_prod_right'
        (f := fun q : (CoefficientField d Λ × ℝ) × Vec d =>
          rotKernel U (p427HeatTimes lam r R q.1.2) (Pi.single m 1) 0 q.2 *
            ∑ j, U m j * g q.1.1 q.2 j)
        (((measurable_anisoKernel_uncurry _).comp (htm.prodMk hw)).mul
          (Finset.measurable_sum _ fun j _ => measurable_const.mul ((measurable_pi_apply j).comp
            (hg.comp (measurable_fst.fst.prodMk measurable_snd))))).stronglyMeasurable
    set X : CoefficientField d Λ → ℝ≥0∞ := fun a => ∫⁻ y,
      ENNReal.ofReal (euclideanHeatKernel (2 * (Λ * R ^ 2)) (0 - y)) * ‖g a y‖ₑ
    have hpt : ∀ a, ∀ u ∈ Icc (0 : ℝ) 1, ‖∫ y, rotKernel U (p427HeatTimes lam r R u)
        (Pi.single m 1) 0 y * ∑ j, U m j * g a y j‖ₑ ≤
          ENNReal.ofReal (B * ((d : ℝ) + 1)) * X a := fun a u hu => by
      refine (enorm_integral_le_lintegral_enorm _).trans ?_
      show _ ≤ ENNReal.ofReal (B * ((d : ℝ) + 1)) * ∫⁻ y,
        ENNReal.ofReal (euclideanHeatKernel (2 * (Λ * R ^ 2)) (0 - y)) * ‖g a y‖ₑ
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun y => ?_
      have hΦ := p427_euclideanHeatKernel_nonneg (by linarith : (0 : ℝ) ≤ 2 * (Λ * R ^ 2)) (0 - y)
      rw [enorm_mul, Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs, ← ofReal_norm,
        ← ENNReal.ofReal_mul hΦ,
        ← ENNReal.ofReal_mul (mul_nonneg hB0 (by positivity) : (0 : ℝ) ≤ B * ((d : ℝ) + 1)),
        ← ENNReal.ofReal_mul (abs_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc |rotKernel U (p427HeatTimes lam r R u) (Pi.single m 1) 0 y| *
            |∑ j, U m j * g a y j|
          ≤ (B * euclideanHeatKernel (2 * (Λ * R ^ 2)) (0 - y)) * (((d : ℝ) + 1) * ‖g a y‖) :=
            mul_le_mul (hBu u hu y) (p427_abs_mulVec_apply_le hU (g a y) m) (abs_nonneg _)
              (mul_nonneg hB0 hΦ)
        _ = _ := by ring
    refine ⟨hFm.aestronglyMeasurable, ?_⟩
    show ∫⁻ p, ‖∫ y, rotKernel U (p427HeatTimes lam r R p.2) (Pi.single m 1) 0 y *
      ∑ j, U m j * g p.1 y j‖ₑ ∂(P.prod (volume.restrict (Ioc (0 : ℝ) 1))) < ⊤
    rw [lintegral_prod _ hFm.aestronglyMeasurable.enorm]
    calc ∫⁻ a, ∫⁻ u, ‖∫ y, rotKernel U (p427HeatTimes lam r R u) (Pi.single m 1) 0 y *
          ∑ j, U m j * g a y j‖ₑ ∂(volume.restrict (Ioc (0 : ℝ) 1)) ∂P
        ≤ ∫⁻ a, ∫⁻ _u, ENNReal.ofReal (B * ((d : ℝ) + 1)) * X a
            ∂(volume.restrict (Ioc (0 : ℝ) 1)) ∂P := by
          refine lintegral_mono fun a => lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
          exact hpt a u (Ioc_subset_Icc_self hu)
      _ = ENNReal.ofReal (B * ((d : ℝ) + 1)) * ∫⁻ a, X a ∂P := by
          simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
            ENNReal.ofReal_one, mul_one]
          exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (B * ((d : ℝ) + 1)) * ENNReal.ofReal M :=
          mul_le_mul' le_rfl (hMb 0 _ hs4)
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hΨ : ∀ m : Fin d, Integrable (fun a => ∫ u in Ioc (0 : ℝ) 1, ∫ y,
      rotKernel U (p427HeatTimes lam r R u) (Pi.single m 1) 0 y * ∑ j, U m j * g a y j) P :=
    fun m => (hprod m).integral_prod_left
  refine ⟨((integrable_finsetSum _ fun m _ => (hΨ m).const_mul (p427HeatBeta lam r R m)).neg).congr
    (hpath.mono fun a ha => ha.symm), ?_⟩
  -- the bound
  have hβ : ∀ m, 0 ≤ p427HeatBeta lam r R m := fun m =>
    mul_nonneg (hlam0 m).le (sub_nonneg.mpr hle)
  have hm : ∀ m, |∫ a, (∫ u in Ioc (0 : ℝ) 1, ∫ y,
      rotKernel U (p427HeatTimes lam r R u) (Pi.single m 1) 0 y * ∑ j, U m j * g a y j) ∂P| ≤
        ∫ u in Ioc (0 : ℝ) 1, C * Real.exp (-(c * (r ^ 2 + (R ^ 2 - r ^ 2) * u))) := fun m => by
    rw [integral_integral_swap (hprod m), ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((Continuous.integrableOn_Ioc (by fun_prop)))
      ((ae_restrict_mem measurableSet_Ioc).mono fun u hu => ?_)
    rw [Real.norm_eq_abs, p427HeatTimes_eq]
    exact hY m _ (by nlinarith [hu.1, hu.2])
  have hcv : (R ^ 2 - r ^ 2) * ∫ u in Ioc (0 : ℝ) 1,
      Real.exp (-(c * (r ^ 2 + (R ^ 2 - r ^ 2) * u))) =
        ∫ t in Ioc (r ^ 2) (R ^ 2), Real.exp (-(c * t)) := by
    have h := intervalIntegral.smul_integral_comp_mul_add (a := 0) (b := 1)
      (fun t => Real.exp (-(c * t))) (R ^ 2 - r ^ 2) (r ^ 2)
    rw [mul_zero, zero_add, mul_one, sub_add_cancel, intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le hle, smul_eq_mul] at h
    rw [← h]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun u _ => ?_
    ring_nf
  have hexp := p427_integral_exp_neg_Ioc_le hc (b := R ^ 2) (sq_nonneg r)
  rw [integral_congr_ae hpath, integral_neg, abs_neg,
    integral_finsetSum _ fun m _ => (hΨ m).const_mul _]
  calc |∑ m, ∫ a, p427HeatBeta lam r R m * (∫ u in Ioc (0 : ℝ) 1, ∫ y,
        rotKernel U (p427HeatTimes lam r R u) (Pi.single m 1) 0 y * ∑ j, U m j * g a y j) ∂P|
      ≤ ∑ m : Fin d, Λ * C / c := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => ?_)
        rw [integral_const_mul, abs_mul, abs_of_nonneg (hβ m)]
        calc p427HeatBeta lam r R m * |∫ a, (∫ u in Ioc (0 : ℝ) 1, ∫ y,
              rotKernel U (p427HeatTimes lam r R u) (Pi.single m 1) 0 y *
                ∑ j, U m j * g a y j) ∂P|
            ≤ p427HeatBeta lam r R m *
                ∫ u in Ioc (0 : ℝ) 1, C * Real.exp (-(c * (r ^ 2 + (R ^ 2 - r ^ 2) * u))) :=
              mul_le_mul_of_nonneg_left (hm m) (hβ m)
          _ = lam m * C * ∫ t in Ioc (r ^ 2) (R ^ 2), Real.exp (-(c * t)) := by
              rw [integral_const_mul, ← hcv, p427HeatBeta]
              ring
          _ ≤ Λ * C * (1 / c) :=
              mul_le_mul (mul_le_mul_of_nonneg_right (hlam m).2 hC.le) hexp
                (setIntegral_nonneg measurableSet_Ioc fun t _ => (Real.exp_pos _).le)
                (by nlinarith)
          _ = Λ * C / c := by ring
    _ = d * Λ * C / c := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
    _ ≤ d * Λ * C / c + 1 := le_add_of_nonneg_right zero_le_one

/-- Departure from the printed proof (erratum E-4.27-S6): **(b) `|E ∫ ā∇H^ā · ∇φ_e| ≤ C`** (Step 7,
p. 188, the part `|Σ E Y_k| ≤ C` of (4.167^ā)). There is `C(d, Λ)`, chosen before the law,
such that for every datum, `|e| ≤ 1`, frame `U ā v = λ ⊙ U v` with `1 ≤ λ_k ≤ Λ`
(`Q = Uᵀ diag(√λ)`) and `1 ≤ r ≤ R`, the field `w ↦ ∫ ā∇H^ā · ∇φ_e(w)` is integrable and its
expectation is at most `C`. Proof: `ā∇H^ā = ∫_{r²}^{R²} ā∇Φ^ā(t) dt` in the frame
(`p427_heatField_eq`, `p427_integral_heatGrad_swap`), the semigroup (a) in the frame and Fubini
in `(w, y, t)` (`p427_expectation_rotKernel_single_le`, from (3.106^ā) at `t/2 ≥ 1/2`), and
`∫_{r²}^{R²} e^{−ct} dt ≤ 1/c`. The print has "≤ C + C exp(−cr)"; `≤ C` is what the chain uses. -/
theorem p427_expectation_heatGrad_bound (hd : 2 ≤ d) (hΛ : 1 < Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ (S : HomogenizationData P) (e : Vec d), euclideanNorm e ≤ 1 →
      ∀ (U : Mat d), U.transpose * U = 1 → ∀ lam : Fin d → ℝ, (∀ k, 1 ≤ lam k ∧ lam k ≤ Λ) →
      ∀ A : Mat d, (∀ v, U *ᵥ (A *ᵥ v) = fun k => lam k * (U *ᵥ v) k) →
      ∀ r R : ℝ, 1 ≤ r → r ≤ R →
        Integrable (fun a => ∫ x, dot (A *ᵥ gradient
          (p427AdaptedHeatPotential (p427FrameRoot U lam) r R) x) ((S.corrector e).grad a x)) P ∧
        |∫ a, (∫ x, dot (A *ᵥ gradient (p427AdaptedHeatPotential (p427FrameRoot U lam) r R) x)
          ((S.corrector e).grad a x)) ∂P| ≤ C := by
  obtain ⟨c, C, hc, hC, hY⟩ := p427_expectation_rotKernel_single_le hd hΛ
  obtain ⟨M, -, hMb⟩ := p427_lintegral_heat_grad_le hd hΛ
  refine ⟨d * Λ * C / c + 1, add_pos_of_nonneg_of_pos (div_nonneg (mul_nonneg
    (mul_nonneg (Nat.cast_nonneg d) (by linarith)) hC.le) hc.le) one_pos,
    fun P hP S e he U hU lam hlam A hA r R hr hrR => ?_⟩
  have := hP.1
  have hgi : ∀ᵐ a ∂P, ∀ j, GaussianIntegrable (fun y => (S.corrector e).grad a y j) := by
    filter_upwards [Corrector.ae_heatCalculusData hΛ.le (S.corrector e)] with a ha
    exact fun j => ⟨ha.aestronglyMeasurable_grad j, fun s hs x => ha.integrable_grad s hs x j⟩
  exact p427_expectation_heatGrad_bound_of_field hΛ.le (S.corrector e).grad
    (S.corrector e).measurable_grad hgi (hMb P hP S e he) U hU lam hlam hc hC
    (hY P hP S e he U hU lam hlam) A hA r R hr hrR

end QSH
