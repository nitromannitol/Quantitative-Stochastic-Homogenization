import QuantitativeStochasticHomogenization.Ch09.Sec01.Lemma99Step1
import QuantitativeStochasticHomogenization.Ch09.Sec01.Lemma99Of
import QuantitativeStochasticHomogenization.Ch09.Sec01.Lemma98Kernel

/-!
# Lemma 9.9, Step 1: the bound (9.42) for the two-scale expansion

Armstrong–Kuusi–Mourrat, proof of Lemma 9.9, Step 1 (AKM.txt 22484-22562), with the statement
repair L99-ts (`t ≤ s`) and the printed order of the Hölder steps (ruling L99-Q, Q1).

* `step1Term`: the `k`-th term of `(a − ā)∇ₓH · ∇P̄(s, x − ·)` in the decomposition of the print
  (`Lemma99Of.step1_decomposition`), and `integrand_eq_sum_step1Term`;
* `step1Term_bound`: the integrations by parts of the print ("after integrating by parts",
  `flux_ibp` with (6.6), `corrector_ibp`), each term bounded by `t^{-1} s^{-1/2}` times
  `f G_β(t, · − y) G_β(s, x − ·)`. Filled gaps (integrability; not printed): the integrability of every
  piece against the Gaussians (`integrable_heatKernel_mul_abs_sub_l99`,
  `integrable_heatKernel_mul_abs_grad_l99`);
* `exists_step1_bound`: Step 1, `|∫ (a − ā)∇ₓH · ∇P̄(s, x − ·)| ≤ C K t^{-θ/2-1/2} s^{-1/2}
  (t + s)^{-d/2} e^{-α|x−y|²/(4(t+s))}` for `X² ≤ t ≤ s`, through `exists_step1_f_bound`
  (the printed order) and `sqrt_gaussian_le_l99`.
-/

open MeasureTheory Filter Set

noncomputable section

namespace QSH

namespace Lemma99Step1

variable {d : ℕ}

theorem euclideanHeatKernel_le_l99 {τ : ℝ} (hτ : 0 < τ) (w : Vec d) :
    euclideanHeatKernel τ w ≤ (4 * Real.pi * τ) ^ (-(d : ℝ) / 2) := by
  unfold euclideanHeatKernel
  have hq : 0 ≤ euclideanSq w := euclideanSq_nonneg' w
  have h1 : Real.exp (-(euclideanSq w) / (4 * τ)) ≤ 1 :=
    Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  calc (4 * Real.pi * τ) ^ (-(d : ℝ) / 2) * Real.exp (-(euclideanSq w) / (4 * τ))
      ≤ (4 * Real.pi * τ) ^ (-(d : ℝ) / 2) * 1 :=
        mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (by positivity) _)
    _ = _ := mul_one _

theorem gaussianDecay_le_l99 {α τ : ℝ} (hα : 0 ≤ α) (hτ : 0 < τ) (w : Vec d) :
    gaussianDecay α τ w ≤ τ ^ (-(d : ℝ) / 2) := by
  unfold gaussianDecay
  have hq : 0 ≤ euclideanSq w := euclideanSq_nonneg' w
  have h1 : Real.exp (-(α * euclideanSq w) / (4 * τ)) ≤ 1 :=
    Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity))
  calc τ ^ (-(d : ℝ) / 2) * Real.exp (-(α * euclideanSq w) / (4 * τ))
      ≤ τ ^ (-(d : ℝ) / 2) * 1 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hτ.le _)
    _ = _ := mul_one _

theorem abs_mulVec_apply_le_l99 {A : Mat d} {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hA : ∀ v, euclideanNorm (A.mulVec v) ≤ Λ * euclideanNorm v) (v : Vec d) (i : Fin d) :
    |A.mulVec v i| ≤ Λ * ∑ j, |v j| :=
  (abs_component_le_euclideanNorm _ i).trans
    ((hA v).trans (mul_le_mul_of_nonneg_left (euclideanNorm_le_sum_abs_apply v) hΛ))

theorem dot_mulVec_comm_l99 {A : Mat d} (hsymm : A.transpose = A) (v w : Vec d) :
    dot (A.mulVec v) w = dot v (A.mulVec w) := by
  rw [← sum_mul_sum_mul_eq_dot hsymm]
  rfl

theorem euclideanNorm_unitVector_l99 (k : Fin d) : euclideanNorm (unitVector k : Vec d) = 1 := by
  have h : euclideanSq (unitVector k : Vec d) = 1 := by
    simp [euclideanSq, dot, unitVector, Pi.single_apply]
  rw [euclideanNorm, h, Real.sqrt_one]

/-- `Φ(τ, · − y) |g − c|` is integrable for `g` with the bound (3.85) / (6.8) at `y` (any `c`). -/
theorem integrable_heatKernel_mul_abs_sub_l99 (hd : 1 ≤ d) {g : Vec d → ℝ} {y : Vec d}
    {X θ K : ℝ} (hg : L2OscillationAbove g y X θ K) (hX : 0 < X) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    {τ : ℝ} (hτ : 0 < τ) (c : ℝ) :
    Integrable fun z => euclideanHeatKernel τ (z - y) * |g z - c| := by
  obtain ⟨C, -, h⟩ := exists_integral_heatKernel_mul_sq_sub_ballAverage_le hd
    (by positivity : 0 < X ^ 2 / τ)
  obtain ⟨hi, -⟩ := h g y X θ K X hθ0 hθ1 (hg.nonneg hX) hX le_rfl hg
  rw [show X ^ 2 / (X ^ 2 / τ) = τ by field_simp] at hi
  set m := ⨍ w in ball y X, g w
  have hw0 : ∀ z, 0 ≤ euclideanHeatKernel τ (z - y) := fun z =>
    (euclideanHeatKernel_pos' hτ _).le
  have hK : Integrable fun z => euclideanHeatKernel τ (z - y) :=
    (integrable_euclideanHeatKernel hτ).comp_sub_right y
  have hgm := hg.aestronglyMeasurable
  have h1 : Integrable fun z => euclideanHeatKernel τ (z - y) * |g z - m| :=
    integrable_mul_of_integrable_mul_sq hw0 hK
      (hi.congr (Eventually.of_forall fun z => by simp only [sq_abs]))
      (hgm.sub aestronglyMeasurable_const).norm
  refine (h1.add (hK.mul_const |m - c|)).mono'
    (hK.aestronglyMeasurable.mul (hgm.sub aestronglyMeasurable_const).norm)
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw0 z) (abs_nonneg _))]
  have h2 := mul_le_mul_of_nonneg_left (abs_sub_le (g z) m c) (hw0 z)
  simp only [Pi.add_apply]
  linarith

/-- `Φ(τ, · − y) |∂_iφ|` is integrable for a corrector with the bound (3.85) at `y` above `X ≥ 1`. -/
theorem integrable_heatKernel_mul_abs_grad_l99 (hd : 1 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (a : CoefficientField d Λ) (e : Vec d) {φ : Vec d → ℝ} {Dφ : Vec d → Vec d}
    (hh : IsH1Loc φ Dφ)
    (hdiv : HasWeakDivergence univ (fun z => (a z).mulVec (e + Dφ z)) (fun _ => 0))
    {y : Vec d} {X θ K : ℝ} (hX : 1 ≤ X) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hL2 : L2OscillationAbove φ y X θ K) {τ : ℝ} (hτ : 0 < τ) (i : Fin d) :
    Integrable fun z => euclideanHeatKernel τ (z - y) * |Dφ z i| := by
  have h2 := integrable_heatKernel_mul_grad_sq hd hΛ a e hh.2 (fun R hR => (hh.1 R hR).2) hdiv hX
    hθ0 hθ1 hL2 hτ i
  have hw0 : ∀ z, 0 ≤ euclideanHeatKernel τ (z - y) := fun z =>
    (euclideanHeatKernel_pos' hτ _).le
  have hK : Integrable fun z => euclideanHeatKernel τ (z - y) :=
    (integrable_euclideanHeatKernel hτ).comp_sub_right y
  have hm : AEStronglyMeasurable (fun z => Dφ z i) volume :=
    (locallyIntegrableOn_univ.mp (hh.2 i).2.1).aestronglyMeasurable
  exact integrable_mul_of_integrable_mul_sq hw0 hK
    (h2.congr (Eventually.of_forall fun z => by simp only [sq_abs])) hm.norm

/-- The `k`-th term of `(a − ā)∇ₓH(t, z, y) · ∇P̄(s, x − z)` in the decomposition of Step 1
(`Lemma99Of.step1_decomposition`, AKM.txt 22486-22510), with the centring constant `c` of `φ_{e_k}`:
`∂_kP̄ (a(e_k + ∇φ_k) − āe_k)·∇P̄(s) − ā(∂_kP̄ ∇φ_k + φ̃_k ∇∂_kP̄)·∇P̄(s) + φ̃_k a∇∂_kP̄·∇P̄(s)`. -/
def step1Term {Λ : ℝ} (a : CoefficientField d Λ) (ā : Mat d) (cd : CorrectorData a ā) (k : Fin d)
    (t s : ℝ) (x y : Vec d) (c : ℝ) (z : Vec d) : ℝ :=
  dot (greenSlope ā t y k z • ((a z).mulVec (unitVector k + cd.Dφ (unitVector k) z) -
      ā.mulVec (unitVector k))) (gradient (homogenizedHeatKernel ā s) (x - z)) -
    dot (ā.mulVec (greenSlope ā t y k z • cd.Dφ (unitVector k) z +
        (cd.φ (unitVector k) z - c) •
          gradient (coordinateDerivative k (homogenizedHeatKernel ā t)) (z - y)))
      (gradient (homogenizedHeatKernel ā s) (x - z)) +
    dot ((cd.φ (unitVector k) z - c) •
        (a z).mulVec (gradient (coordinateDerivative k (homogenizedHeatKernel ā t)) (z - y)))
      (gradient (homogenizedHeatKernel ā s) (x - z))

theorem dot_neg_right_l99 (v w : Vec d) : dot v (-w) = -dot v w := by
  unfold dot
  simp [Finset.sum_neg_distrib]

/-- **The `k`-th term of Step 1, integrated by parts and bounded** (AKM.txt 22494-22520). The flux
term is integrated by parts with (6.6) (`flux_ibp`), the middle term with `corrector_ibp`
(`ā` symmetric), and the last term is bounded directly; every term is then at most
`d² Λ C_g C_2 t^{-1} s^{-1/2} F G_β(t, · − y) G_β(s, x − ·)` for any `F` above `|φ̃_k|` and the
`|S̃_{k,ij}|`, given the Gaussian bounds of `P̄` and its derivatives. The middle term carries
`t^{-1/2} s^{-1}`, which is at most `t^{-1} s^{-1/2}` for `t ≤ s` (`middleTerm_weight_le`, L99-ts). -/
theorem step1Term_bound {Λ : ℝ} (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ) {ā : Mat d}
    (hsymm : ā.transpose = ā) (hā : HomogenizedMatrixBounds ā Λ) (cd : CorrectorData a ā)
    (k : Fin d) {β C0 Cg C2 : ℝ} (hβ : 0 < β) (hCg : 0 ≤ Cg) (hC2 : 0 ≤ C2)
    (hP0 : ∀ τ : ℝ, 0 < τ → ∀ w, |homogenizedHeatKernel ā τ w| ≤ C0 * gaussianDecay β τ w)
    (hPg : ∀ τ : ℝ, 0 < τ → ∀ w i, |coordinateDerivative i (homogenizedHeatKernel ā τ) w| ≤
      Cg * τ ^ (-(1 / 2 : ℝ)) * gaussianDecay β τ w)
    (hP2 : ∀ τ : ℝ, 0 < τ → ∀ w i j,
      |coordinateDerivative i (coordinateDerivative j (homogenizedHeatKernel ā τ)) w| ≤
        C2 * τ ^ (-(1 : ℝ)) * gaussianDecay β τ w)
    {t s : ℝ} (ht : 0 < t) (hts : t ≤ s) (x y : Vec d) (c : ℝ)
    (hDφ : ∀ i, Integrable fun z => euclideanHeatKernel (t / β) (z - y) *
      |cd.Dφ (unitVector k) z i|)
    (hφ : Integrable fun z => euclideanHeatKernel (t / β) (z - y) * |cd.φ (unitVector k) z - c|)
    (hS : ∀ i j, Integrable fun z => euclideanHeatKernel (t / β) (z - y) *
      |greenFluxShift cd.S t y k z i j|)
    {F : Vec d → ℝ} (hFφ : ∀ z, |cd.φ (unitVector k) z - c| ≤ F z)
    (hFS : ∀ z i j, |greenFluxShift cd.S t y k z i j| ≤ F z)
    (hFw : Integrable fun z => F z * gaussianDecay β t (z - y) * gaussianDecay β s (x - z)) :
    Integrable (step1Term a ā cd k t s x y c) ∧
    |∫ z, step1Term a ā cd k t s x y c z| ≤
      3 * ((d : ℝ) ^ 2 * Λ * Cg * C2 * (t ^ (-(1 : ℝ)) * s ^ (-(1 / 2 : ℝ)))) *
        ∫ z, F z * gaussianDecay β t (z - y) * gaussianDecay β s (x - z) := by
  have hΛ0 : (0 : ℝ) ≤ Λ := by linarith
  have hs : 0 < s := ht.trans_le hts
  have he := euclideanNorm_unitVector_l99 (d := d) k
  set g : Vec d → ℝ := greenSlope ā t y k with hgdef
  set ψ : Vec d → ℝ := fun z => homogenizedHeatKernel ā s (x - z) with hψdef
  set E : Vec d → Vec d := fun z => gradient (homogenizedHeatKernel ā s) (x - z) with hEdef
  set Hk : Vec d → Vec d := fun z =>
    gradient (coordinateDerivative k (homogenizedHeatKernel ā t)) (z - y) with hHkdef
  set u : Vec d → ℝ := fun z => cd.φ (unitVector k) z - c with hudef
  set Du : Vec d → Vec d := cd.Dφ (unitVector k) with hDudef
  set fk : Vec d → Vec d := fun z =>
    (a z).mulVec (unitVector k + Du z) - ā.mulVec (unitVector k) with hfkdef
  set M : Vec d → Mat d := greenFluxShift cd.S t y k with hMdef
  set Kβ : ℝ := (4 * Real.pi / β) ^ ((d : ℝ) / 2) with hKβ
  have hKβ0 : 0 ≤ Kβ := by positivity
  set Φt : Vec d → ℝ := fun z => euclideanHeatKernel (t / β) (z - y) with hΦt
  set Gt : Vec d → ℝ := fun z => gaussianDecay β t (z - y) with hGt
  set Gs : Vec d → ℝ := fun z => gaussianDecay β s (x - z) with hGs
  have hGtΦ : ∀ z, Gt z = Kβ * Φt z := fun z => gaussianDecay_eq_mul_euclideanHeatKernel hβ ht _
  have hΦt0 : ∀ z, 0 ≤ Φt z := fun z => (euclideanHeatKernel_pos' (div_pos ht hβ) _).le
  have hGt0 : ∀ z, 0 ≤ Gt z := fun z => (gaussianDecay_pos ht _).le
  have hGs0 : ∀ z, 0 ≤ Gs z := fun z => (gaussianDecay_pos hs _).le
  have hΦti : Integrable Φt := (integrable_euclideanHeatKernel (div_pos ht hβ)).comp_sub_right y
  have hΦtc : Continuous Φt :=
    (continuous_euclideanHeatKernel_space _).comp (continuous_id.sub continuous_const)
  have hF0 : ∀ z, 0 ≤ F z := fun z => (abs_nonneg _).trans (hFφ z)
  -- the weights
  set Ts : ℝ := t ^ (-(1 : ℝ)) * s ^ (-(1 / 2 : ℝ)) with hTs
  have hTs0 : 0 ≤ Ts := by positivity
  set th : ℝ := t ^ (-(1 / 2 : ℝ)) with hth
  set t1 : ℝ := t ^ (-(1 : ℝ)) with ht1
  set sh : ℝ := s ^ (-(1 / 2 : ℝ)) with hsh
  set s1 : ℝ := s ^ (-(1 : ℝ)) with hs1
  set sd : ℝ := s ^ (-(d : ℝ) / 2) with hsd
  have hth0 : 0 ≤ th := by positivity
  have ht10 : 0 ≤ t1 := by positivity
  have hsh0 : 0 ≤ sh := by positivity
  have hs10 : 0 ≤ s1 := by positivity
  have hsd0 : 0 ≤ sd := by positivity
  have hGs_le : ∀ z, Gs z ≤ sd := fun z => gaussianDecay_le_l99 hβ.le hs _
  -- the pointwise bounds
  have hg_b : ∀ z, |g z| ≤ Cg * th * Gt z := fun z => hPg t ht (z - y) k
  have hdg_b : ∀ z j, |coordinateDerivative j g z| ≤ C2 * t1 * Gt z := fun z j => by
    rw [hgdef, coordinateDerivative_greenSlope]
    exact hP2 t ht (z - y) j k
  have hHk_b : ∀ z j, |Hk z j| ≤ C2 * t1 * Gt z := fun z j => hP2 t ht (z - y) j k
  have hE_b : ∀ z i, |E z i| ≤ Cg * sh * Gs z := fun z i => hPg s hs (x - z) i
  have hP : ContDiff ℝ (⊤ : ℕ∞) (homogenizedHeatKernel ā s) :=
    (contDiff_homogenizedHeatKernel ā s).of_le le_top
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := hP.comp (contDiff_const.sub contDiff_id)
  have hψ_b : ∀ z i, |coordinateDerivative i ψ z| ≤ Cg * sh * Gs z := fun z i => by
    rw [hψdef, coordinateDerivative_kernelSlice, abs_neg]
    exact hPg s hs (x - z) i
  have hψ2_b : ∀ z i j, |coordinateDerivative i (coordinateDerivative j ψ) z| ≤ C2 * s1 * Gs z :=
    fun z i j => by
      rw [hψdef, coordinateDerivative_two_kernelSlice]
      exact hP2 s hs (x - z) i j
  have hE_eq : ∀ z, E z = -gradient ψ z := fun z => by
    rw [hψdef, gradient_kernelSlice, neg_neg]
  have hHk_eq : ∀ z, Hk z = gradient g z := fun z => funext fun j =>
    (coordinateDerivative_greenSlope ā t y k j z).symm
  have hgc : ContDiff ℝ (⊤ : ℕ∞) g := contDiff_greenSlope ā t y k
  -- the constant
  set Q : ℝ := (d : ℝ) ^ 2 * Λ * Cg * C2 * Ts with hQ
  have hQ0 : 0 ≤ Q := by positivity
  set Ks : ℝ := (4 * Real.pi * (s / β)) ^ (-(d : ℝ) / 2) with hKs
  have hKs0 : 0 ≤ Ks := by positivity
  have hs' : 0 < s / β := div_pos hs hβ
  have hΦs_le : ∀ z, euclideanHeatKernel (s / β) (x - z) ≤ Ks := fun z =>
    euclideanHeatKernel_le_l99 hs' _
  have hΦs0 : ∀ z, 0 ≤ euclideanHeatKernel (s / β) (x - z) := fun z =>
    (euclideanHeatKernel_pos' hs' _).le
  have hΦsc : Continuous fun z => euclideanHeatKernel (s / β) (x - z) :=
    (continuous_euclideanHeatKernel_space _).comp (continuous_const.sub continuous_id)
  have hsum_le : ∀ (v : Fin d → ℝ) (b : ℝ), (∀ j, |v j| ≤ b) → ∑ j, |v j| ≤ d * b :=
    fun v b h => by
      calc ∑ j, |v j| ≤ ∑ _j : Fin d, b := Finset.sum_le_sum fun j _ => h j
        _ = d * b := by simp
  -- global bounds of the derivatives of `ψ`
  set Bψ : ℝ := Cg * sh * sd with hBψ
  have hBψ0 : 0 ≤ Bψ := by positivity
  have hψ_B : ∀ z i, |coordinateDerivative i ψ z| ≤ Bψ := fun z i =>
    (hψ_b z i).trans (mul_le_mul_of_nonneg_left (hGs_le z) (by positivity))
  have hE_B : ∀ z i, |E z i| ≤ Bψ := fun z i =>
    (hE_b z i).trans (mul_le_mul_of_nonneg_left (hGs_le z) (by positivity))
  set B2 : ℝ := C2 * s1 * sd with hB2
  have hB20 : 0 ≤ B2 := by positivity
  have hψ2_B : ∀ z i j, |coordinateDerivative i (coordinateDerivative j ψ) z| ≤ B2 :=
    fun z i j => (hψ2_b z i j).trans (mul_le_mul_of_nonneg_left (hGs_le z) (by positivity))
  -- the integral bounds against `F G_β(t) G_β(s)`
  have hIb : ∀ (f : Vec d → ℝ), (∀ z, |f z| ≤ Q * (F z * Gt z * Gs z)) →
      |∫ z, f z| ≤ Q * ∫ z, F z * Gt z * Gs z := fun f h => by
    have h' := norm_integral_le_of_norm_le (hFw.const_mul Q)
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact h z)
    rwa [Real.norm_eq_abs, integral_const_mul] at h'
  have hIi : ∀ (f : Vec d → ℝ), AEStronglyMeasurable f volume →
      (∀ z, |f z| ≤ Q * (F z * Gt z * Gs z)) → Integrable f := fun f hm h =>
    (hFw.const_mul Q).mono' hm (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact h z)
  -- continuity
  have hPt : ContDiff ℝ (⊤ : ℕ∞) (homogenizedHeatKernel ā t) :=
    (contDiff_homogenizedHeatKernel ā t).of_le le_top
  have hgcont : Continuous g := hgc.continuous
  have hdgc : ∀ j, Continuous (coordinateDerivative j g) := fun j =>
    (contDiff_coordinateDerivative_top hgc j).continuous
  have hψdc : ∀ j, Continuous (coordinateDerivative j ψ) := fun j =>
    (contDiff_coordinateDerivative_top hψ j).continuous
  have hEc : ∀ i, Continuous fun z => E z i := fun i =>
    (contDiff_coordinateDerivative_top hP i).continuous.comp (continuous_const.sub continuous_id)
  have hHkc : ∀ j, Continuous fun z => Hk z j := fun j =>
    (contDiff_coordinateDerivative_top (contDiff_coordinateDerivative_top hPt k) j).continuous.comp
      (continuous_id.sub continuous_const)
  -- measurability of `u` and `Du`
  have hw : HasWeakGradient univ u Du := (cd.corrector_h1 (unitVector k) he).2.sub_const c
  have hum : AEStronglyMeasurable u volume :=
    (locallyIntegrableOn_univ.mp (hw k).1).aestronglyMeasurable
  have hDum : ∀ i, AEStronglyMeasurable (fun z => Du z i) volume := fun i =>
    (locallyIntegrableOn_univ.mp (hw i).2.1).aestronglyMeasurable
  ------------------------------------------------------------------
  -- Term A: the flux term, integrated by parts with (6.6)
  have hrow : ∀ i, HasWeakDivergence univ (fun z m => M z i m) (fun z => fk z i) := by
    intro i
    have hS' := (cd.flux_divergence (unitVector k) he i).sub (hasWeakDivergence_const_field
      (fun m => ⨍ w in ball y (Real.sqrt t), cd.S (unitVector k) w i m))
    convert hS' using 1
    · funext z m
      simp [hMdef, greenFluxShift]
    · funext z
      simp [hfkdef, hDudef]
  have hfm : ∀ i, AEStronglyMeasurable (fun z => fk z i) volume := fun i =>
    (locallyIntegrableOn_univ.mp (hrow i).2.1).aestronglyMeasurable
  have hMm : ∀ i j, AEStronglyMeasurable (fun z => M z i j) volume := fun i j =>
    (locallyIntegrableOn_univ.mp ((hrow i).1 j)).aestronglyMeasurable
  have hfk_b : ∀ z i, |fk z i| ≤ Λ * (2 + ∑ j, |Du z j|) := fun z i => by
    have h1 := abs_mulVec_apply_le_l99 hΛ0 (euclideanNorm_coeff_mulVec_le a hΛ0 z)
      (unitVector k + Du z) i
    have h2 := abs_mulVec_apply_le_l99 hΛ0 (euclideanNorm_mulVec_le_of_bounds hsymm hā hΛ0)
      (unitVector k) i
    have h3 : ∑ j, |(unitVector k + Du z) j| ≤ 1 + ∑ j, |Du z j| := by
      rw [← sum_abs_unitVector k, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ => abs_add_le _ _
    rw [sum_abs_unitVector k] at h2
    have e : fk z i = (a z).mulVec (unitVector k + Du z) i - ā.mulVec (unitVector k) i := rfl
    rw [e]
    calc |(a z).mulVec (unitVector k + Du z) i - ā.mulVec (unitVector k) i|
        ≤ |(a z).mulVec (unitVector k + Du z) i| + |ā.mulVec (unitVector k) i| := abs_sub _ _
      _ ≤ Λ * (1 + ∑ j, |Du z j|) + Λ * 1 :=
          add_le_add (h1.trans (mul_le_mul_of_nonneg_left h3 hΛ0)) h2
      _ = _ := by ring
  set D1 : Vec d → ℝ := fun z => 2 * Φt z + ∑ j, Φt z * |Du z j| with hD1
  have hD10 : ∀ z, 0 ≤ D1 z := fun z =>
    add_nonneg (mul_nonneg zero_le_two (hΦt0 z))
      (Finset.sum_nonneg fun j _ => mul_nonneg (hΦt0 z) (abs_nonneg _))
  have hD1i : Integrable D1 := (hΦti.const_mul 2).add (integrable_finsetSum _ fun j _ => hDφ j)
  have hΦfk : ∀ z i, Φt z * |fk z i| ≤ Λ * D1 z := fun z i => by
    have := mul_le_mul_of_nonneg_left (hfk_b z i) (hΦt0 z)
    calc Φt z * |fk z i| ≤ Φt z * (Λ * (2 + ∑ j, |Du z j|)) := this
      _ = Λ * (2 * Φt z + Φt z * ∑ j, |Du z j|) := by ring
      _ = Λ * D1 z := by rw [Finset.mul_sum]
  have hgfk : ∀ z i, |g z| * |fk z i| ≤ Cg * th * Kβ * (Λ * D1 z) := fun z i => by
    calc |g z| * |fk z i| ≤ Cg * th * Gt z * |fk z i| :=
          mul_le_mul_of_nonneg_right (hg_b z) (abs_nonneg _)
      _ = Cg * th * Kβ * (Φt z * |fk z i|) := by rw [hGtΦ]; ring
      _ ≤ Cg * th * Kβ * (Λ * D1 z) :=
          mul_le_mul_of_nonneg_left (hΦfk z i) (by positivity)
  have hψb : ∀ z, |ψ z| ≤ C0 * Kβ * euclideanHeatKernel (s / β) (x - z) := fun z => by
    have h := hP0 s hs (x - z)
    rw [gaussianDecay_eq_mul_euclideanHeatKernel hβ hs] at h
    calc |ψ z| = |homogenizedHeatKernel ā s (x - z)| := rfl
      _ ≤ _ := h
      _ = _ := by ring
  have hψg : ∀ z, euclideanNorm (gradient ψ z) ≤
      d * Cg * sh * Kβ * euclideanHeatKernel (s / β) (x - z) := fun z => by
    refine (euclideanNorm_le_sum_abs_apply _).trans ?_
    have h := hsum_le (gradient ψ z) (Cg * sh * Gs z) fun j => hψ_b z j
    calc _ ≤ d * (Cg * sh * Gs z) := h
      _ = _ := by
        show d * (Cg * sh * gaussianDecay β s (x - z)) = _
        rw [gaussianDecay_eq_mul_euclideanHeatKernel hβ hs]
        ring
  have hfi : ∀ i, Integrable fun z => euclideanHeatKernel (s / β) (x - z) * |g z * fk z i| := by
    intro i
    refine (hD1i.const_mul (Ks * (Cg * th * Kβ * Λ))).mono'
      (hΦsc.aestronglyMeasurable.mul (hgcont.aestronglyMeasurable.mul (hfm i)).norm)
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hΦs0 z) (abs_nonneg _)), abs_mul]
    calc euclideanHeatKernel (s / β) (x - z) * (|g z| * |fk z i|)
        ≤ Ks * (Cg * th * Kβ * (Λ * D1 z)) :=
          mul_le_mul (hΦs_le z) (hgfk z i) (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hKs0
      _ = _ := by ring
  have hMi : ∀ i j, Integrable fun z => euclideanHeatKernel (s / β) (x - z) *
      |M z i j * coordinateDerivative j g z| := by
    intro i j
    refine ((hS i j).const_mul (Ks * (C2 * t1 * Kβ))).mono'
      (hΦsc.aestronglyMeasurable.mul ((hMm i j).mul (hdgc j).aestronglyMeasurable).norm)
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hΦs0 z) (abs_nonneg _)), abs_mul]
    have h1 : |M z i j| * |coordinateDerivative j g z| ≤
        C2 * t1 * Kβ * (Φt z * |greenFluxShift cd.S t y k z i j|) := by
      calc |M z i j| * |coordinateDerivative j g z| ≤ |M z i j| * (C2 * t1 * Gt z) :=
            mul_le_mul_of_nonneg_left (hdg_b z j) (abs_nonneg _)
        _ = _ := by rw [hGtΦ]; ring
    calc euclideanHeatKernel (s / β) (x - z) * (|M z i j| * |coordinateDerivative j g z|)
        ≤ Ks * (C2 * t1 * Kβ * (Φt z * |greenFluxShift cd.S t y k z i j|)) :=
          mul_le_mul (hΦs_le z) h1 (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hKs0
      _ = _ := by ring
  have hA_ibp := flux_ibp (greenFluxShift_skew cd t y k) hrow hgc hψ hs' hψb hψg hfi hMi
  set A : Vec d → ℝ := fun z => dot (g z • fk z) (E z) with hAdef
  have hA_pt : ∀ z, A z = -(g z * dot (fk z) (gradient ψ z)) := fun z => by
    simp only [hAdef]
    rw [hE_eq z]
    unfold dot
    simp only [Pi.smul_apply, smul_eq_mul, Pi.neg_apply]
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hAi : Integrable A := by
    refine (hD1i.const_mul (d * (Cg * th * Kβ * Λ * Bψ))).mono' ?_ (Eventually.of_forall fun z => ?_)
    · have : AEStronglyMeasurable (fun z => ∑ i, g z * fk z i * E z i) volume :=
        Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
          (hgcont.aestronglyMeasurable.mul (hfm i)).mul (hEc i).aestronglyMeasurable
      refine this.congr (Eventually.of_forall fun z => ?_)
      simp only [hAdef, dot, Pi.smul_apply, smul_eq_mul]
    · rw [Real.norm_eq_abs]
      have e : A z = ∑ i, g z * fk z i * E z i := by
        simp only [hAdef, dot, Pi.smul_apply, smul_eq_mul]
      rw [e]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have h : ∀ i, |g z * fk z i * E z i| ≤ Cg * th * Kβ * Λ * Bψ * D1 z := fun i => by
        rw [abs_mul, abs_mul]
        calc |g z| * |fk z i| * |E z i| ≤ (Cg * th * Kβ * (Λ * D1 z)) * Bψ :=
              mul_le_mul (hgfk z i) (hE_B z i) (abs_nonneg _)
                (mul_nonneg (by positivity) (mul_nonneg hΛ0 (hD10 z)))
          _ = _ := by ring
      calc ∑ i, |g z * fk z i * E z i| ≤ ∑ _i : Fin d, Cg * th * Kβ * Λ * Bψ * D1 z :=
            Finset.sum_le_sum fun i _ => h i
        _ = _ := by simp; ring
  set PA : Vec d → ℝ := fun z => ∑ i, ∑ j, M z i j * coordinateDerivative j g z *
    coordinateDerivative i ψ z with hPA
  have hA_eq : ∫ z, A z = ∫ z, PA z := by
    rw [integral_congr_ae (Eventually.of_forall hA_pt), integral_neg, hA_ibp, neg_neg]
  have hPA_b : ∀ z, |PA z| ≤ Q * (F z * Gt z * Gs z) := fun z => by
    have h : ∀ i j, |M z i j * coordinateDerivative j g z * coordinateDerivative i ψ z| ≤
        C2 * Cg * Ts * (F z * Gt z * Gs z) := fun i j => by
      rw [abs_mul, abs_mul]
      calc |M z i j| * |coordinateDerivative j g z| * |coordinateDerivative i ψ z|
          ≤ F z * (C2 * t1 * Gt z) * (Cg * sh * Gs z) :=
            mul_le_mul (mul_le_mul (hFS z i j) (hdg_b z j) (abs_nonneg _) (hF0 z)) (hψ_b z i)
              (abs_nonneg _) (mul_nonneg (hF0 z) (mul_nonneg (by positivity) (hGt0 z)))
        _ = C2 * Cg * Ts * (F z * Gt z * Gs z) := by rw [hTs]; ring
    have hw0 : 0 ≤ C2 * Cg * Ts * (F z * Gt z * Gs z) := by
      have := mul_nonneg (mul_nonneg (hF0 z) (hGt0 z)) (hGs0 z)
      positivity
    calc |PA z| ≤ ∑ i, ∑ j, |M z i j * coordinateDerivative j g z * coordinateDerivative i ψ z| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
            Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, C2 * Cg * Ts * (F z * Gt z * Gs z) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j
      _ = (d : ℝ) ^ 2 * (C2 * Cg * Ts * (F z * Gt z * Gs z)) := by simp; ring
      _ ≤ Q * (F z * Gt z * Gs z) := by
          rw [hQ]
          have hFGG : 0 ≤ F z * Gt z * Gs z := mul_nonneg (mul_nonneg (hF0 z) (hGt0 z)) (hGs0 z)
          have : (d : ℝ) ^ 2 * (C2 * Cg * Ts * (F z * Gt z * Gs z)) * 1 ≤
              (d : ℝ) ^ 2 * (C2 * Cg * Ts * (F z * Gt z * Gs z)) * Λ :=
            mul_le_mul_of_nonneg_left hΛ (by positivity)
          nlinarith
  ------------------------------------------------------------------
  -- Term B: the middle term, integrated by parts (`ā` symmetric)
  set W : Vec d → Vec d := fun z => ā.mulVec (gradient ψ z) with hWdef
  have hψd : ∀ j, Differentiable ℝ (coordinateDerivative j ψ) := fun j =>
    (contDiff_coordinateDerivative_top hψ j).differentiable (by simp)
  have hWc : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun z => W z i) := fun i => by
    show ContDiff ℝ (⊤ : ℕ∞) (fun z => ∑ j, ā i j * coordinateDerivative j ψ z)
    exact ContDiff.sum fun j _ => contDiff_const.mul (contDiff_coordinateDerivative_top hψ j)
  have hābound := euclideanNorm_mulVec_le_of_bounds hsymm hā hΛ0
  have hW_b : ∀ z i, |W z i| ≤ Λ * (d * Bψ) := fun z i =>
    (abs_mulVec_apply_le_l99 hΛ0 hābound (gradient ψ z) i).trans
      (mul_le_mul_of_nonneg_left (hsum_le _ _ fun j => hψ_B z j) hΛ0)
  have hdW : ∀ z i, coordinateDerivative i (fun w => W w i) z =
      ā.mulVec (fun j => coordinateDerivative i (coordinateDerivative j ψ) z) i := fun z i => by
    show coordinateDerivative i (fun w => ∑ j, ā i j * coordinateDerivative j ψ w) z =
      ∑ j, ā i j * coordinateDerivative i (coordinateDerivative j ψ) z
    rw [coordinateDerivative_sum_apply (f := fun j w => ā i j * coordinateDerivative j ψ w)
      Finset.univ (fun j _ => (hψd j).const_mul (ā i j)) i z]
    exact Finset.sum_congr rfl fun j _ =>
      coordinateDerivative_const_mul_apply_of_differentiable (hψd j) _ i z
  have hdW_b : ∀ z i, |coordinateDerivative i (fun w => W w i) z| ≤ Λ * (d * (C2 * s1 * Gs z)) :=
    fun z i => by
      rw [hdW]
      exact (abs_mulVec_apply_le_l99 hΛ0 hābound _ i).trans
        (mul_le_mul_of_nonneg_left (hsum_le _ _ fun j => hψ2_b z i j) hΛ0)
  have hdW_B : ∀ z i, |coordinateDerivative i (fun w => W w i) z| ≤ Λ * (d * B2) := fun z i =>
    (hdW_b z i).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hGs_le z) (by positivity)) (by positivity)) hΛ0)
  have hWcont : ∀ i, Continuous fun z => W z i := fun i => (hWc i).continuous
  have hdWc : ∀ i, Continuous (coordinateDerivative i (fun w => W w i)) := fun i =>
    (contDiff_coordinateDerivative_top (hWc i) i).continuous
  have hgΦ : ∀ z, |g z| ≤ Cg * th * Kβ * Φt z := fun z => by
    have := hg_b z
    rw [hGtΦ] at this
    linarith
  have hdgΦ : ∀ z i, |coordinateDerivative i g z| ≤ C2 * t1 * Kβ * Φt z := fun z i => by
    have := hdg_b z i
    rw [hGtΦ] at this
    linarith
  have hcg : 0 ≤ Cg * th * Kβ := by positivity
  have hc2 : 0 ≤ C2 * t1 * Kβ := by positivity
  have hWB0 : 0 ≤ Λ * (d * Bψ) := by positivity
  have hdWB0 : 0 ≤ Λ * (d * B2) := by positivity
  have h1 : ∀ i, Integrable fun z => g z * W z i * Du z i := fun i => by
    refine ((hDφ i).const_mul (Cg * th * Kβ * (Λ * (d * Bψ)))).mono'
      ((hgcont.aestronglyMeasurable.mul (hWcont i).aestronglyMeasurable).mul (hDum i))
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    calc |g z| * |W z i| * |Du z i| ≤ (Cg * th * Kβ * Φt z) * (Λ * (d * Bψ)) * |Du z i| :=
          mul_le_mul_of_nonneg_right (mul_le_mul (hgΦ z) (hW_b z i) (abs_nonneg _)
            (mul_nonneg hcg (hΦt0 z))) (abs_nonneg _)
      _ = _ := by ring
  have h2 : ∀ i, Integrable fun z => u z * (coordinateDerivative i g z * W z i) := fun i => by
    refine (hφ.const_mul (C2 * t1 * Kβ * (Λ * (d * Bψ)))).mono'
      (hum.mul ((hdgc i).aestronglyMeasurable.mul (hWcont i).aestronglyMeasurable))
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    calc |u z| * (|coordinateDerivative i g z| * |W z i|)
        ≤ |u z| * ((C2 * t1 * Kβ * Φt z) * (Λ * (d * Bψ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (hdgΦ z i) (hW_b z i) (abs_nonneg _)
            (mul_nonneg hc2 (hΦt0 z))) (abs_nonneg _)
      _ = _ := by ring
  have h3 : ∀ i, Integrable fun z => u z * (g z * coordinateDerivative i (fun w => W w i) z) :=
    fun i => by
    refine (hφ.const_mul (Cg * th * Kβ * (Λ * (d * B2)))).mono'
      (hum.mul (hgcont.aestronglyMeasurable.mul (hdWc i).aestronglyMeasurable))
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    calc |u z| * (|g z| * |coordinateDerivative i (fun w => W w i) z|)
        ≤ |u z| * ((Cg * th * Kβ * Φt z) * (Λ * (d * B2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (hgΦ z) (hdW_B z i) (abs_nonneg _)
            (mul_nonneg hcg (hΦt0 z))) (abs_nonneg _)
      _ = _ := by ring
  have h4 : ∀ i, Integrable fun z => g z * W z i * u z := fun i => by
    refine (hφ.const_mul (Cg * th * Kβ * (Λ * (d * Bψ)))).mono'
      ((hgcont.aestronglyMeasurable.mul (hWcont i).aestronglyMeasurable).mul hum)
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    calc |g z| * |W z i| * |u z| ≤ (Cg * th * Kβ * Φt z) * (Λ * (d * Bψ)) * |u z| :=
          mul_le_mul_of_nonneg_right (mul_le_mul (hgΦ z) (hW_b z i) (abs_nonneg _)
            (mul_nonneg hcg (hΦt0 z))) (abs_nonneg _)
      _ = _ := by ring
  have hB_ibp := corrector_ibp hw hgc hWc h1 h2 h3 h4
  set B : Vec d → ℝ := fun z => -dot (ā.mulVec (g z • Du z + u z • Hk z)) (E z) with hBdef
  have hB_pt : ∀ z, B z = dot (g z • Du z + u z • gradient g z) (W z) := fun z => by
    simp only [hBdef, hWdef]
    rw [hE_eq z, dot_neg_right_l99, neg_neg, dot_mulVec_comm_l99 hsymm, hHk_eq z]
  have hBi : Integrable B := by
    have hs := integrable_finsetSum Finset.univ fun i _ => (h1 i).add (h2 i)
    refine hs.congr (Eventually.of_forall fun z => ?_)
    rw [hB_pt z]
    simp only [dot, gradient, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  set PB : Vec d → ℝ := fun z => u z * g z * ∑ i, coordinateDerivative i (fun w => W w i) z
    with hPB
  have hB_eq : ∫ z, B z = -∫ z, PB z := by
    rw [integral_congr_ae (Eventually.of_forall hB_pt), hB_ibp]
  have hmid := Lemma99Of.middleTerm_weight_le ht hts
  have hPB_b : ∀ z, |PB z| ≤ Q * (F z * Gt z * Gs z) := fun z => by
    have hsum : |∑ i, coordinateDerivative i (fun w => W w i) z| ≤
        d * (Λ * (d * (C2 * s1 * Gs z))) :=
      (Finset.abs_sum_le_sum_abs _ _).trans (hsum_le _ _ fun i => hdW_b z i)
    have hFGG : 0 ≤ F z * Gt z * Gs z := mul_nonneg (mul_nonneg (hF0 z) (hGt0 z)) (hGs0 z)
    simp only [hPB]
    rw [abs_mul, abs_mul]
    calc |u z| * |g z| * |∑ i, coordinateDerivative i (fun w => W w i) z|
        ≤ F z * (Cg * th * Gt z) * (d * (Λ * (d * (C2 * s1 * Gs z)))) :=
          mul_le_mul (mul_le_mul (hFφ z) (hg_b z) (abs_nonneg _) (hF0 z)) hsum (abs_nonneg _)
            (mul_nonneg (hF0 z) (mul_nonneg (by positivity) (hGt0 z)))
      _ = (d : ℝ) ^ 2 * Λ * Cg * C2 * (th * s1) * (F z * Gt z * Gs z) := by ring
      _ ≤ Q * (F z * Gt z * Gs z) := by
          rw [hQ]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmid (by positivity)) hFGG
  ------------------------------------------------------------------
  -- Term C: the last term, bounded directly
  set Cf : Vec d → ℝ := fun z => dot (u z • (a z).mulVec (Hk z)) (E z) with hCdef
  have haHk : ∀ z i, |(a z).mulVec (Hk z) i| ≤ Λ * (d * (C2 * t1 * Gt z)) := fun z i =>
    (abs_mulVec_apply_le_l99 hΛ0 (euclideanNorm_coeff_mulVec_le a hΛ0 z) (Hk z) i).trans
      (mul_le_mul_of_nonneg_left (hsum_le _ _ fun j => hHk_b z j) hΛ0)
  have hC_b : ∀ z, |Cf z| ≤ Q * (F z * Gt z * Gs z) := fun z => by
    have hFGG : 0 ≤ F z * Gt z * Gs z := mul_nonneg (mul_nonneg (hF0 z) (hGt0 z)) (hGs0 z)
    refine (abs_dot_le_sum_abs_mul_abs _ _).trans ?_
    have h : ∀ i, |(u z • (a z).mulVec (Hk z)) i| * |E z i| ≤
        (d : ℝ) * Λ * Cg * C2 * Ts * (F z * Gt z * Gs z) := fun i => by
      rw [Pi.smul_apply, smul_eq_mul, abs_mul]
      calc |u z| * |(a z).mulVec (Hk z) i| * |E z i|
          ≤ F z * (Λ * (d * (C2 * t1 * Gt z))) * (Cg * sh * Gs z) :=
            mul_le_mul (mul_le_mul (hFφ z) (haHk z i) (abs_nonneg _) (hF0 z)) (hE_b z i)
              (abs_nonneg _) (mul_nonneg (hF0 z)
                (mul_nonneg hΛ0 (mul_nonneg (by positivity) (mul_nonneg (by positivity) (hGt0 z)))))
        _ = _ := by rw [hTs]; ring
    calc ∑ i, |(u z • (a z).mulVec (Hk z)) i| * |E z i|
        ≤ ∑ _i : Fin d, (d : ℝ) * Λ * Cg * C2 * Ts * (F z * Gt z * Gs z) :=
          Finset.sum_le_sum fun i _ => h i
      _ = Q * (F z * Gt z * Gs z) := by simp; rw [hQ]; ring
  have hCm : AEStronglyMeasurable Cf volume := by
    have : AEStronglyMeasurable
        (fun z => ∑ i, (u z * ∑ j, a z i j * Hk z j) * E z i) volume :=
      Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
        (hum.mul (Finset.aestronglyMeasurable_fun_sum _ fun j _ =>
          (a.locally_integrable i j).aestronglyMeasurable.mul
            (hHkc j).aestronglyMeasurable)).mul (hEc i).aestronglyMeasurable
    refine this.congr (Eventually.of_forall fun z => ?_)
    simp only [hCdef, dot, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
  have hCi : Integrable Cf := hIi Cf hCm hC_b
  ------------------------------------------------------------------
  -- assembly
  have hsplit : ∀ z, step1Term a ā cd k t s x y c z = A z + B z + Cf z := fun z => by
    simp only [step1Term, hAdef, hBdef, hCdef]
    ring
  have hTi : Integrable (step1Term a ā cd k t s x y c) :=
    ((hAi.add hBi).add hCi).congr (Eventually.of_forall fun z => (hsplit z).symm)
  refine ⟨hTi, ?_⟩
  have hint : ∫ z, step1Term a ā cd k t s x y c z = (∫ z, PA z) + -(∫ z, PB z) + ∫ z, Cf z := by
    have h := integral_add (hAi.add hBi) hCi
    simp only [Pi.add_apply] at h
    rw [integral_congr_ae (Eventually.of_forall hsplit), h, integral_add hAi hBi, hA_eq, hB_eq]
  rw [hint]
  have e1 := hIb PA hPA_b
  have e2 := hIb PB hPB_b
  have e3 := hIb Cf hC_b
  have hFw' : ∫ z, F z * gaussianDecay β t (z - y) * gaussianDecay β s (x - z) =
      ∫ z, F z * Gt z * Gs z := rfl
  rw [hFw']
  calc |(∫ z, PA z) + -(∫ z, PB z) + ∫ z, Cf z|
      ≤ |∫ z, PA z| + |∫ z, PB z| + |∫ z, Cf z| := by
        have h1 := abs_add_le ((∫ z, PA z) + -(∫ z, PB z)) (∫ z, Cf z)
        have h2 := abs_add_le (∫ z, PA z) (-(∫ z, PB z))
        rw [abs_neg] at h2
        linarith
    _ ≤ Q * (∫ z, F z * Gt z * Gs z) + Q * (∫ z, F z * Gt z * Gs z) +
        Q * (∫ z, F z * Gt z * Gs z) := add_le_add (add_le_add e1 e2) e3
    _ = _ := by rw [hQ]; ring

theorem dot_add_left_l99 (u v w : Vec d) : dot (u + v) w = dot u w + dot v w := by
  unfold dot
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply]; ring

theorem dot_sub_left_l99 (u v w : Vec d) : dot (u - v) w = dot u w - dot v w := by
  unfold dot
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring

theorem dot_sum_left_l99 {ι : Type*} (s : Finset ι) (v : ι → Vec d) (w : Vec d) :
    dot (∑ k ∈ s, v k) w = ∑ k ∈ s, dot (v k) w := by
  unfold dot
  simp only [Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

/-- The integrand of (9.40) with `∇ₓP` replaced by `∇ₓH` is the sum of the `step1Term`s
(`Lemma99Of.step1_decomposition`). -/
theorem integrand_eq_sum_step1Term {Λ : ℝ} (a : CoefficientField d Λ) (ā : Mat d)
    (cd : CorrectorData a ā) (t s : ℝ) (x y z : Vec d) :
    dot ((a z - ā).mulVec (greenTwoScaleExpansionGrad ā cd.φ cd.Dφ t z y))
        (gradient (homogenizedHeatKernel ā s) (x - z)) =
      ∑ k : Fin d, step1Term a ā cd k t s x y
        (heatKernelConvolution t (cd.φ (unitVector k)) y) z := by
  rw [Lemma99Of.step1_decomposition, dot_add_left_l99, dot_sub_left_l99, dot_sum_left_l99,
    Matrix.mulVec_sum, dot_sum_left_l99, dot_sum_left_l99, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  rfl

/-- **Step 1 of the proof of Lemma 9.9** (AKM.txt 22484-22562, (9.42) with `∇ₓH`; L99-ts):
for `α ∈ (0, Λ⁻¹)` there is `C(d, Λ, α)` such that, for a corrector data `cd` with the bounds
(3.85) and (6.8) at `y` above `X ≥ 1` and `X² ≤ t ≤ s`,
`|∫ (a(z) − ā)∇ₓH(t, z, y) · ∇P̄(s, x − z) dz| ≤ C K t^{-θ/2-1/2} s^{-1/2} (t + s)^{-d/2}
e^{-α|x−y|²/(4(t+s))}`, with `∇ₓH = greenTwoScaleExpansionGrad`. The steps, as printed: the
decomposition (`step1_decomposition`), the integrations by parts (`step1Term_bound`), and the
Gaussian integral of `f` in the printed order (`exists_step1_f_bound`, ruling L99-Q Q1), with the
`t ≤ s` factor of (9.42) → (9.40) (`sqrt_gaussian_le_l99`). -/
theorem exists_step1_bound (hd : 1 ≤ d) {Λ α : ℝ} (hΛ : 1 ≤ Λ) (hα : α ∈ Ioo (0 : ℝ) Λ⁻¹) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : CoefficientField d Λ) (ā : Mat d), ā.transpose = ā →
      HomogenizedMatrixBounds ā Λ → ∀ (cd : CorrectorData a ā) (x y : Vec d) (X θ K t s : ℝ),
      0 < θ → θ ≤ 1 → 0 ≤ K → 1 ≤ X → X ^ 2 ≤ t → t ≤ s →
      CorrectorL2Above cd.φ y X θ K → FluxCorrectorL2Above cd.S y X θ K →
      Integrable (fun z => dot ((a z - ā).mulVec (greenTwoScaleExpansionGrad ā cd.φ cd.Dφ t z y))
        (gradient (homogenizedHeatKernel ā s) (x - z))) ∧
      |∫ z, dot ((a z - ā).mulVec (greenTwoScaleExpansionGrad ā cd.φ cd.Dφ t z y))
        (gradient (homogenizedHeatKernel ā s) (x - z))| ≤
        C * K * t ^ (-(θ / 2) - 1 / 2) * s ^ (-(1 / 2 : ℝ)) * (t + s) ^ (-(d : ℝ) / 2) *
          Real.exp (-α * euclideanSq (x - y) / (4 * (t + s))) := by
  obtain ⟨hα0, hαΛ⟩ := hα
  set β : ℝ := (α + Λ⁻¹) / 2 with hβdef
  have hαβ : α < β := by rw [hβdef]; linarith
  have hβ0 : 0 < β := hα0.trans hαβ
  have hβΛ : β ∈ Ioo (0 : ℝ) Λ⁻¹ := ⟨hβ0, by rw [hβdef]; linarith⟩
  obtain ⟨C0, -, hP0⟩ := exists_homogenizedHeatKernel_le_gaussianDecay (d := d) hβΛ
  obtain ⟨Cg, hCg, hPg⟩ := exists_coordinateDerivative_homogenizedHeatKernel_le_gaussianDecay
    (d := d) hβΛ
  obtain ⟨C2, hC2, hP2⟩ := exists_coordinateDerivative_two_homogenizedHeatKernel_le_gaussianDecay
    (d := d) hβΛ
  obtain ⟨Cf, hCf, hfb⟩ := exists_step1_f_bound (d := d) hd hα0 hαβ
  set N : ℝ := (Fintype.card (Fin d ⊕ (Fin d × Fin d × Fin d)) : ℝ) with hN
  set C : ℝ := (d : ℝ) * (3 * ((d : ℝ) ^ 2 * Λ * Cg * C2)) * (Cf * N) * 2 ^ ((d : ℝ) / 4) with hC
  have hΛ0 : (0 : ℝ) ≤ Λ := by linarith
  refine ⟨C, by positivity, fun a ā hsymm hā cd x y X θ K t s hθ0 hθ1 hK hX hXt hts hφL hSL => ?_⟩
  have hX0 : 0 < X := by linarith
  have ht : 0 < t := lt_of_lt_of_le (by positivity) hXt
  have hs : 0 < s := ht.trans_le hts
  have htβ : 0 < t / β := div_pos ht hβ0
  -- the Gaussian bounds of `P̄` in the form of `step1Term_bound`
  have hP0' : ∀ τ : ℝ, 0 < τ → ∀ w, |homogenizedHeatKernel ā τ w| ≤ C0 * gaussianDecay β τ w :=
    fun τ hτ w => by
      obtain ⟨h0, h1⟩ := hP0 ā hsymm hā τ hτ w
      rwa [abs_of_nonneg h0]
  have hPg' : ∀ τ : ℝ, 0 < τ → ∀ w i, |coordinateDerivative i (homogenizedHeatKernel ā τ) w| ≤
      Cg * τ ^ (-(1 / 2 : ℝ)) * gaussianDecay β τ w := fun τ hτ w i => by
    have h := hPg ā hsymm hā τ hτ w i
    have hsq : 0 < Real.sqrt τ := Real.sqrt_pos.2 hτ
    rw [show τ ^ (-(1 / 2 : ℝ)) = (Real.sqrt τ)⁻¹ by
      rw [Real.sqrt_eq_rpow, Real.rpow_neg hτ.le]]
    rw [mul_comm Cg, mul_assoc, ← div_eq_inv_mul, le_div_iff₀ hsq]
    linarith
  have hP2' : ∀ τ : ℝ, 0 < τ → ∀ w i j,
      |coordinateDerivative i (coordinateDerivative j (homogenizedHeatKernel ā τ)) w| ≤
        C2 * τ ^ (-(1 : ℝ)) * gaussianDecay β τ w := fun τ hτ w i j => by
    have h := hP2 ā hsymm hā τ hτ w i j
    rw [Real.rpow_neg_one, mul_comm C2, mul_assoc, ← div_eq_inv_mul, le_div_iff₀ hτ]
    linarith
  -- the family of entries of `f`
  set ι := Fin d ⊕ (Fin d × Fin d × Fin d)
  set gf : ι → Vec d → ℝ := fun q => match q with
    | Sum.inl k => cd.φ (unitVector k)
    | Sum.inr (k, i, j) => fun z => cd.S (unitVector k) z i j with hgf
  set cf : ι → ℝ := fun q => match q with
    | Sum.inl k => heatKernelConvolution t (cd.φ (unitVector k)) y
    | Sum.inr (k, i, j) => ⨍ w in ball y (Real.sqrt t), cd.S (unitVector k) w i j with hcf
  have hosc : ∀ q, L2OscillationAbove (gf q) y X θ K := fun q => by
    rcases q with k | ⟨k, i, j⟩
    · exact hφL.l2OscillationAbove k
    · exact hSL.l2OscillationAbove k i j
  have hcmem : ∀ q, cf q ∈ ({(⨍ z in ball y (Real.sqrt t), gf q z),
      heatKernelConvolution t (gf q) y} : Set ℝ) := fun q => by
    rcases q with k | ⟨k, i, j⟩
    · exact Or.inr rfl
    · exact Or.inl rfl
  obtain ⟨hFwi, hFwle⟩ := hfb ι gf cf x y X θ K t s hθ0 hθ1 hK hX0 hXt hs hosc hcmem
  set F : Vec d → ℝ := fun z => ∑ q, |gf q z - cf q| with hF
  have hFq : ∀ z q, |gf q z - cf q| ≤ F z := fun z q =>
    Finset.single_le_sum (f := fun q => |gf q z - cf q|) (fun q _ => abs_nonneg _)
      (Finset.mem_univ q)
  -- each term
  have hterm : ∀ k : Fin d,
      Integrable (step1Term a ā cd k t s x y (heatKernelConvolution t (cd.φ (unitVector k)) y)) ∧
      |∫ z, step1Term a ā cd k t s x y (heatKernelConvolution t (cd.φ (unitVector k)) y) z| ≤
        3 * ((d : ℝ) ^ 2 * Λ * Cg * C2 * (t ^ (-(1 : ℝ)) * s ^ (-(1 / 2 : ℝ)))) *
          ∫ z, F z * gaussianDecay β t (z - y) * gaussianDecay β s (x - z) := fun k => by
    have he := euclideanNorm_unitVector_l99 (d := d) k
    refine step1Term_bound hΛ a hsymm hā cd k hβ0 hCg hC2 hP0' hPg' hP2' ht hts x y _
      (fun i => integrable_heatKernel_mul_abs_grad_l99 hd hΛ a (unitVector k)
        (cd.corrector_h1 (unitVector k) he) (cd.corrector_divergence (unitVector k) he) hX hθ0 hθ1
        (hφL.l2OscillationAbove k) htβ i)
      (integrable_heatKernel_mul_abs_sub_l99 hd (hφL.l2OscillationAbove k) hX0 hθ0 hθ1 htβ _)
      (fun i j => integrable_heatKernel_mul_abs_sub_l99 hd (hSL.l2OscillationAbove k i j) hX0 hθ0
        hθ1 htβ _)
      (fun z => hFq z (Sum.inl k)) (fun z i j => hFq z (Sum.inr (k, i, j))) hFwi
  -- the sum over `k`
  have hpt := integrand_eq_sum_step1Term a ā cd t s x y
  refine ⟨(integrable_finsetSum _ fun k _ => (hterm k).1).congr
    (Eventually.of_forall fun z => (hpt z).symm), ?_⟩
  rw [integral_congr_ae (Eventually.of_forall hpt), integral_finsetSum _ fun k _ => (hterm k).1]
  set I := ∫ z, F z * gaussianDecay β t (z - y) * gaussianDecay β s (x - z) with hI
  set Q' := 3 * ((d : ℝ) ^ 2 * Λ * Cg * C2 * (t ^ (-(1 : ℝ)) * s ^ (-(1 / 2 : ℝ)))) with hQ'
  have hQ'0 : 0 ≤ Q' := by positivity
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have hsum : |∑ k : Fin d, ∫ z, step1Term a ā cd k t s x y
      (heatKernelConvolution t (cd.φ (unitVector k)) y) z| ≤ d * (Q' * I) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _k : Fin d, Q' * I := Finset.sum_le_sum fun k _ => (hterm k).2
      _ = d * (Q' * I) := by simp
  have hsqrt := sqrt_gaussian_le_l99 (d := d) (α := α) ht hts (y - x)
  have hKt : 0 ≤ K * Real.sqrt t ^ (1 - θ) := mul_nonneg hK (by positivity)
  have hIle : I ≤ Cf * N * (K * Real.sqrt t ^ (1 - θ)) * (2 ^ ((d : ℝ) / 4) *
      ((t + s) ^ (-(d : ℝ) / 2) * Real.exp (-(α * euclideanSq (y - x)) / (4 * (t + s))))) :=
    hFwle.trans (mul_le_mul_of_nonneg_left hsqrt (by positivity))
  have hexp : t ^ (-(1 : ℝ)) * Real.sqrt t ^ (1 - θ) = t ^ (-(θ / 2) - 1 / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht.le, ← Real.rpow_add ht]
    congr 1
    ring
  have hex : Real.exp (-(α * euclideanSq (y - x)) / (4 * (t + s))) =
      Real.exp (-α * euclideanSq (x - y) / (4 * (t + s))) := by
    rw [euclideanSq_sub_comm_l99 y x, neg_mul]
  calc _ ≤ d * (Q' * I) := hsum
    _ ≤ d * (Q' * (Cf * N * (K * Real.sqrt t ^ (1 - θ)) * (2 ^ ((d : ℝ) / 4) *
          ((t + s) ^ (-(d : ℝ) / 2) * Real.exp (-(α * euclideanSq (y - x)) / (4 * (t + s))))))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hIle hQ'0) (Nat.cast_nonneg _)
    _ = _ := by
        rw [← hexp, ← hex, hC, hQ']
        ring

end Lemma99Step1

end QSH
