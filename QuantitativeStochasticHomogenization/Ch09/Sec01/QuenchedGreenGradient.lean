import QuantitativeStochasticHomogenization.Ch09.Sec01.QuenchedGreenGradientStatement
import QuantitativeStochasticHomogenization.Ch09.Sec01.Lemma92Of
import QuantitativeStochasticHomogenization.Ch09.HomogenizedKernel
import QuantitativeStochasticHomogenization.Ch01.Sec04.FluxAverage
import QuantitativeStochasticHomogenization.Ch04.Opening

/-!
# The quenched Green-gradient bound of Lemma 9.10, Step 1, from Proposition E.1

Armstrong–Kuusi–Mourrat, proof of Lemma 9.10, Step 1 (AKM.txt 22659-22668). The book takes the
bound of the integrand of (9.46) from Lemma 8.19, which needs `s ⩾ X_σ(y)²` (AKM.txt 20338-20341).

Filled gap (route deviation L910-input): deterministic, from (E.7)-(E.8) and (9.9). The named
statement `quenchedGreenGradient_9_10_statement` is proved here from Proposition E.1:

* `|(A − a(y))v · w| ⩽ 2Λ|v||w|` (`abs_dot_sub_mulVec_le`);
* `|∇P̄_A(s, w)| ⩽ C s^{-1/2} s^{-d/2} exp(−α₁|w|²/(4s))` with `C` independent of `A`
  (`exists_gradient_homogenizedHeatKernel_le_uniform`);
* (9.9) for `∇ₓG(t, ·, z)` with any exponent `α₁ < Λ⁻¹`, with no measurability hypothesis on the
  Green function: a measurable gradient of the solution `G(·, ·, z)` agreeing with a given slice at
  the time `t` (`exists_measurable_isHalfSpaceParabolicSolution`), (E.8) and Lemma 8.2 at a fixed
  time (`exists_greenGradientFst_ball_bound`);
* `L¹` from local `L²` on the balls `B_{√t/4}` (`lintegral_le_of_ball_L2`), the Gaussian moved to
  the centres of the balls (`exp_le_of_mem_ball_qgg`, which uses `t ⩽ s`) and the semigroup
  property of the Euclidean heat kernel (`integral_exp_mul_exp_qgg`).
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology Matrix

noncomputable section

namespace QSH

variable {d : ℕ}

section Elementary

private theorem euclideanSq_nonneg_qgg (v : Vec d) : 0 ≤ euclideanSq v := by
  unfold euclideanSq dot
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

private theorem euclideanNorm_sq_qgg (v : Vec d) : euclideanNorm v ^ 2 = euclideanSq v :=
  Real.sq_sqrt (euclideanSq_nonneg_qgg v)

private theorem dot_comm_qgg (u v : Vec d) : dot u v = dot v u := by
  unfold dot
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private theorem euclideanSq_sub_comm_qgg (u v : Vec d) : euclideanSq (u - v) = euclideanSq (v - u) := by
  unfold euclideanSq dot
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring

private theorem euclideanNorm_smul_qgg (c : ℝ) (v : Vec d) :
    euclideanNorm (c • v) = |c| * euclideanNorm v := by
  unfold euclideanNorm euclideanSq dot
  have h : ∑ i, (c • v) i * (c • v) i = c ^ 2 * ∑ i, v i * v i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- `|g · Bv| ⩽ Λ|g||v|` for a symmetric `B` with `0 ⩽ ξ·Bξ ⩽ Λ|ξ|²`. -/
private theorem abs_dot_mulVec_le_qgg {B : Mat d} (hB : B.transpose = B) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hb : ∀ ξ : Vec d, 0 ≤ dot ξ (B.mulVec ξ) ∧ dot ξ (B.mulVec ξ) ≤ Λ * euclideanSq ξ)
    (g v : Vec d) : |dot g (B.mulVec v)| ≤ Λ * euclideanNorm g * euclideanNorm v := by
  have hcs := sq_dot_mulVec_le hB (fun ξ => (hb ξ).1) v g
  have hng : 0 ≤ euclideanNorm g := Real.sqrt_nonneg _
  have hnv : 0 ≤ euclideanNorm v := Real.sqrt_nonneg _
  have hsq : dot g (B.mulVec v) ^ 2 ≤ (Λ * euclideanNorm g * euclideanNorm v) ^ 2 := by
    calc dot g (B.mulVec v) ^ 2 ≤ dot g (B.mulVec g) * dot v (B.mulVec v) := hcs
      _ ≤ (Λ * euclideanSq g) * (Λ * euclideanSq v) :=
          mul_le_mul (hb g).2 (hb v).2 (hb v).1 ((hb g).1.trans (hb g).2)
      _ = (Λ * euclideanNorm g * euclideanNorm v) ^ 2 := by
          rw [← euclideanNorm_sq_qgg g, ← euclideanNorm_sq_qgg v]; ring
  exact (Real.abs_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))

/-- **The coefficient**: `|(A − B)v · g| ⩽ 2Λ|v||g|` for symmetric `A`, `B` with
`0 ⩽ ξ·Aξ, ξ·Bξ ⩽ Λ|ξ|²`. -/
theorem abs_dot_sub_mulVec_le {A B : Mat d} (hA : A.transpose = A) (hB : B.transpose = B)
    {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hAb : ∀ ξ : Vec d, 0 ≤ dot ξ (A.mulVec ξ) ∧ dot ξ (A.mulVec ξ) ≤ Λ * euclideanSq ξ)
    (hBb : ∀ ξ : Vec d, 0 ≤ dot ξ (B.mulVec ξ) ∧ dot ξ (B.mulVec ξ) ≤ Λ * euclideanSq ξ)
    (v g : Vec d) :
    |dot ((A - B).mulVec v) g| ≤ 2 * Λ * euclideanNorm v * euclideanNorm g := by
  have e : dot ((A - B).mulVec v) g = dot g (A.mulVec v) - dot g (B.mulVec v) := by
    rw [dot_comm_qgg]
    simp only [dot, Matrix.sub_mulVec, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  rw [e]
  have h1 := abs_dot_mulVec_le_qgg hA hΛ hAb g v
  have h2 := abs_dot_mulVec_le_qgg hB hΛ hBb g v
  calc |dot g (A.mulVec v) - dot g (B.mulVec v)|
      ≤ |dot g (A.mulVec v)| + |dot g (B.mulVec v)| := abs_sub _ _
    _ ≤ _ := by linarith

private theorem mul_exp_neg_sq_le_qgg {ε q : ℝ} (hε : 0 < ε) (_hq : 0 ≤ q) :
    q * Real.exp (-(ε * q ^ 2)) ≤ 1 + 1 / ε := by
  have hE := Real.exp_pos (-(ε * q ^ 2))
  have hE1 : Real.exp (-(ε * q ^ 2)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg q])
  have hx : ε * q ^ 2 * Real.exp (-(ε * q ^ 2)) ≤ 1 := by
    have h1 := Real.add_one_le_exp (ε * q ^ 2)
    have h2 : Real.exp (ε * q ^ 2) * Real.exp (-(ε * q ^ 2)) = 1 := by
      rw [← Real.exp_add]; simp
    nlinarith [mul_le_mul_of_nonneg_right h1 hE.le]
  have hq1 : q ≤ 1 + q ^ 2 := by nlinarith [sq_nonneg (q - 1)]
  have h3 : q ^ 2 * Real.exp (-(ε * q ^ 2)) ≤ 1 / ε := by
    rw [le_div_iff₀ hε]; linarith
  calc q * Real.exp (-(ε * q ^ 2)) ≤ (1 + q ^ 2) * Real.exp (-(ε * q ^ 2)) :=
        mul_le_mul_of_nonneg_right hq1 hE.le
    _ = Real.exp (-(ε * q ^ 2)) + q ^ 2 * Real.exp (-(ε * q ^ 2)) := by ring
    _ ≤ 1 + 1 / ε := add_le_add hE1 h3

end Elementary

section HeatKernel

/-- **`|∇P̄_A(s, w)| ⩽ C s^{-1/2} s^{-d/2} exp(-α|w|²/(4s))`, uniformly in `A`**: for
`α ∈ (0, Λ⁻¹)` the constant depends only on `d, Λ, α` (the bound of
`exists_gradient_homogenizedHeatKernel_le`, with the constant chosen before `A`). -/
theorem exists_gradient_homogenizedHeatKernel_le_uniform {Λ α : ℝ} (hα : α ∈ Ioo (0 : ℝ) Λ⁻¹) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : Mat d, A.transpose = A → HomogenizedMatrixBounds A Λ →
      ∀ s : ℝ, 0 < s → ∀ w : Vec d,
        euclideanNorm (gradient (homogenizedHeatKernel A s) w) ≤
          C * s ^ (-(1 / 2 : ℝ)) * s ^ (-(d : ℝ) / 2) *
            Real.exp (-α * euclideanSq w / (4 * s)) := by
  have hΛ : 0 < Λ := inv_pos.mp (hα.1.trans hα.2)
  set ε := (Λ⁻¹ - α) / 4 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith [hα.2]
  refine ⟨(4 * Real.pi) ^ (-(d : ℝ) / 2) * (1 + 1 / ε), by positivity,
    fun A hsymm hA s hs w => ?_⟩
  obtain ⟨Q, lam, hQ, hlam, hdet, hinv⟩ := exists_inverse_eigenframe hsymm hA
  have hdet1 := one_le_det_of_frame hlam hdet
  have hP : homogenizedHeatKernel A s w ≤ (4 * Real.pi) ^ (-(d : ℝ) / 2) * s ^ (-(d : ℝ) / 2) *
      (Real.exp (-α * euclideanSq w / (4 * s)) *
        Real.exp (-(ε * (euclideanSq w / s)))) := by
    unfold homogenizedHeatKernel
    have hd1 : A.det ^ (-(1 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hdet1 (by norm_num)
    have hq := (homogenizedKernel_frame_bounds hQ hlam hinv w).1
    rw [← Real.exp_add, Real.mul_rpow (by positivity) hs.le]
    have he : -α * euclideanSq w / (4 * s) + -(ε * (euclideanSq w / s)) =
        -(euclideanSq w / Λ) / (4 * s) := by
      rw [hε]
      field_simp
      ring
    rw [he]
    calc (4 * Real.pi) ^ (-(d : ℝ) / 2) * s ^ (-(d : ℝ) / 2) * A.det ^ (-(1 / 2 : ℝ)) *
          Real.exp (-dot w (A⁻¹ *ᵥ w) / (4 * s))
        ≤ (4 * Real.pi) ^ (-(d : ℝ) / 2) * s ^ (-(d : ℝ) / 2) * 1 *
          Real.exp (-dot w (A⁻¹ *ᵥ w) / (4 * s)) := by gcongr
      _ ≤ _ := by
          rw [mul_one]
          gcongr
  have hp := homogenizedHeatKernel_nonneg (by linarith) hs w
  have hv : euclideanNorm (A⁻¹ *ᵥ w) ≤ euclideanNorm w :=
    Real.sqrt_le_sqrt (homogenizedKernel_frame_bounds hQ hlam hinv w).2.2
  have hn : 0 ≤ euclideanNorm w := Real.sqrt_nonneg _
  have hn2 : euclideanNorm w ^ 2 = euclideanSq w := euclideanNorm_sq_qgg w
  obtain ⟨σ, hσ, rfl⟩ : ∃ σ, 0 < σ ∧ σ ^ 2 = s :=
    ⟨Real.sqrt s, Real.sqrt_pos.2 hs, Real.sq_sqrt hs.le⟩
  have hq0 : 0 ≤ euclideanNorm w / σ := div_nonneg hn hσ.le
  have hkey := mul_exp_neg_sq_le_qgg hε0 hq0
  have hF : euclideanSq w / σ ^ 2 = (euclideanNorm w / σ) ^ 2 := by rw [div_pow, hn2]
  rw [hF] at hP
  rw [gradient_homogenizedHeatKernel hsymm, euclideanNorm_smul_qgg, abs_div, abs_neg,
    abs_of_nonneg hp, abs_of_pos (by positivity : (0 : ℝ) < 2 * σ ^ 2),
    Real.rpow_neg (by positivity : (0 : ℝ) ≤ σ ^ 2) (1 / 2), ← Real.sqrt_eq_rpow,
    Real.sqrt_sq hσ.le]
  generalize hMdef : (4 * Real.pi) ^ (-(d : ℝ) / 2) * (σ ^ 2) ^ (-(d : ℝ) / 2) = M at hP
  generalize hEdef : Real.exp (-α * euclideanSq w / (4 * σ ^ 2)) = E at hP ⊢
  generalize hFdef : Real.exp (-(ε * (euclideanNorm w / σ) ^ 2)) = F at hP hkey
  have hM : 0 ≤ M := by rw [← hMdef]; positivity
  have hE : 0 ≤ E := by rw [← hEdef]; positivity
  have hF0 : 0 ≤ F := by rw [← hFdef]; positivity
  have hnq : euclideanNorm w = (euclideanNorm w / σ) * σ := by field_simp
  calc homogenizedHeatKernel A (σ ^ 2) w / (2 * σ ^ 2) * euclideanNorm (A⁻¹ *ᵥ w)
      ≤ M * (E * F) / (2 * σ ^ 2) * euclideanNorm w :=
        mul_le_mul (div_le_div_of_nonneg_right hP (by positivity)) hv (Real.sqrt_nonneg _)
          (div_nonneg (mul_nonneg hM (mul_nonneg hE hF0)) (by positivity))
    _ = M * E * ((euclideanNorm w / σ) * F) / (2 * σ) := by
        rw [hnq]; field_simp
    _ ≤ M * E * (1 + 1 / ε) / (2 * σ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hkey (mul_nonneg hM hE))
          (by positivity)
    _ ≤ M * E * (1 + 1 / ε) / σ :=
        div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg hM hE) (by positivity)) hσ
          (by linarith)
    _ = _ := by rw [← hMdef]; ring

end HeatKernel

section MeasurableGradient

variable {Λ : ℝ}

/-- The cylinders `B_{n+1} × [1/(n+1), n+2]`, which cover `ℝ^d × (0, ∞)`. -/
private def cylQ (n : ℕ) : Set (Vec d × ℝ) :=
  ball (0 : Vec d) ((n : ℝ) + 1) ×ˢ Icc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 2)

private theorem exists_mem_cylQ {w : Vec d × ℝ} (hw : 0 < w.2) : ∃ n : ℕ, w ∈ cylQ n := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max (euclideanNorm w.1) (max w.2 (1 / w.2)))
  have h1 := (le_max_left _ _).trans_lt hn
  have h2 := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hn
  have h3 := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hn
  rw [div_lt_iff₀ hw] at h3
  refine ⟨n, ?_, ?_, ?_⟩
  · show euclideanNorm (w.1 - 0) < (n : ℝ) + 1
    rw [sub_zero]; linarith
  · rw [div_le_iff₀ (by positivity)]
    nlinarith
  · linarith

/-- **A measurable gradient for a solution in `(0, ∞) × ℝ^d`, with a prescribed slice**: if
`(v, Dv)` solves `(∂ₜ − ∇·a∇)v = 0` in `(0, ∞) × ℝ^d` and `m` is measurable, there is a
measurable `Dv'` with `(v, Dv')` again a solution and `Dv'(·, t) = m`. (`Dv` is changed on a null
set of `ℝ^d × (0, ∞)`: on each cylinder it agrees almost everywhere with the `L²` gradient, and the
slice `{t}` is null.) -/
theorem exists_measurable_isHalfSpaceParabolicSolution {a : CoefficientField d Λ}
    {v : Vec d × ℝ → ℝ} {Dv : Vec d × ℝ → Vec d} (hv : IsHalfSpaceParabolicSolution a v Dv)
    (t : ℝ) {m : Vec d → Vec d} (hm : Measurable m) :
    ∃ Dv' : Vec d × ℝ → Vec d, Measurable Dv' ∧ IsHalfSpaceParabolicSolution a v Dv' ∧
      ∀ x, Dv' (x, t) = m x := by
  classical
  have hcylm : ∀ n, MeasurableSet (cylQ n : Set (Vec d × ℝ)) := fun n =>
    (isOpen_ball 0 _).measurableSet.prod measurableSet_Icc
  have hae : AEMeasurable Dv (volume.restrict (⋃ n, cylQ n : Set (Vec d × ℝ))) := by
    refine aemeasurable_iUnion_iff.2 fun n => ?_
    have h1 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have h2 : 1 / ((n : ℝ) + 1) < (n : ℝ) + 2 := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith
    obtain ⟨u, hu, -⟩ := hv ((n : ℝ) + 1) (by positivity) _ _ h1 h2
    have hgm : AEMeasurable u.grad (volume.restrict (cylQ n)) :=
      AEMeasurable.of_eval fun i => (u.gradMemL2 i).aestronglyMeasurable.aemeasurable
    refine hgm.congr ?_
    filter_upwards [ae_restrict_mem (hcylm n)] with w hw
    exact (hu w hw).2
  have hgm : Measurable (hae.mk Dv) := hae.measurable_mk
  have hDg : Dv =ᵐ[volume.restrict (⋃ n, cylQ n : Set (Vec d × ℝ))] hae.mk Dv := hae.ae_eq_mk
  set g := hae.mk Dv with hg
  set Dv' : Vec d × ℝ → Vec d := fun w => if w.2 = t then m w.1 else g w with hDv'
  have hDv'm : Measurable Dv' :=
    Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const) (hm.comp measurable_fst)
      hgm
  refine ⟨Dv', hDv'm, ?_, fun x => by simp [hDv']⟩
  have hnull : ∀ᵐ w : Vec d × ℝ ∂volume, w.2 ≠ t := by
    have h0 : volume ((univ : Set (Vec d)) ×ˢ ({t} : Set ℝ)) = 0 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
    rw [ae_iff]
    refine measure_mono_null (fun w (hw : ¬w.2 ≠ t) =>
      (show w ∈ (univ : Set (Vec d)) ×ˢ ({t} : Set ℝ) from ⟨mem_univ _, by simpa using hw⟩)) h0
  intro R hR t₀ t₁ ht₀ ht₀₁
  obtain ⟨u, hu, hsol⟩ := hv R hR t₀ t₁ ht₀ ht₀₁
  have hCm : MeasurableSet (ball (0 : Vec d) R ×ˢ Icc t₀ t₁) :=
    (isOpen_ball 0 R).measurableSet.prod measurableSet_Icc
  have hCsub : ball (0 : Vec d) R ×ˢ Icc t₀ t₁ ⊆ ⋃ n, cylQ n := fun w hw =>
    mem_iUnion.2 (exists_mem_cylQ (lt_of_lt_of_le ht₀ hw.2.1))
  have hgr : u.grad =ᵐ[volume.restrict (ball (0 : Vec d) R ×ˢ Icc t₀ t₁)] Dv' := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hCsub hDg, ae_restrict_mem hCm,
      ae_restrict_of_ae hnull] with w h1 h2 h3
    rw [(hu w h2).2, h1]
    simp [hDv', h3]
  have hprod : volume.restrict (ball (0 : Vec d) R ×ˢ Icc t₀ t₁) =
      (volume.restrict (ball (0 : Vec d) R)).prod (volume.restrict (Icc t₀ t₁)) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  have hsl : ∀ᵐ s ∂(volume.restrict (Icc t₀ t₁)),
      ∀ᵐ x ∂(volume.restrict (ball (0 : Vec d) R)), u.grad (x, s) = Dv' (x, s) := by
    have h := hgr
    rw [hprod] at h
    exact Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := volume.restrict (Icc t₀ t₁))
        (ν := volume.restrict (ball (0 : Vec d) R))).quasiMeasurePreserving.ae_eq_comp h)
  let u' : PDE.ParH1Function (ball (0 : Vec d) R) (Icc t₀ t₁) :=
    { toFun := u.toFun
      grad := Dv'
      memL2 := u.memL2
      gradMemL2 := fun i => (u.gradMemL2 i).ae_eq (hgr.mono fun w hw => congrFun hw i)
      sliceWeakGradient := by
        filter_upwards [u.sliceWeakGradient, hsl] with s hs hs2
        intro i φ hφ hφc hφs
        rw [hs i φ hφ hφc hφs]
        congr 1
        refine integral_congr_ae ?_
        filter_upwards [hs2] with x hx
        simp only [PDE.parSlice, hx]
      sliceL2loc := u.sliceL2loc
      weakCont := u.weakCont }
  refine ⟨u', fun w hw => ⟨(hu w hw).1, rfl⟩, ?_⟩
  unfold IsParabolicSolution IsParabolicFluxSolution at hsol ⊢
  intro φ
  obtain ⟨h1, h2⟩ := hsol φ
  have he : (fun z => -(u.toFun z * PDE.parTimeDeriv φ.toFun z) +
        dot ((a z.1).mulVec (u.grad z) + 0) (PDE.parSpaceGrad φ.toFun z)) =ᵐ[volume.restrict
          (ball (0 : Vec d) R ×ˢ Icc t₀ t₁)]
      (fun z => -(u.toFun z * PDE.parTimeDeriv φ.toFun z) +
        dot ((a z.1).mulVec (Dv' z) + 0) (PDE.parSpaceGrad φ.toFun z)) :=
    hgr.mono fun z hz => congrArg (fun G => -(u.toFun z * PDE.parTimeDeriv φ.toFun z) +
      dot ((a z.1).mulVec G + 0) (PDE.parSpaceGrad φ.toFun z)) hz
  exact ⟨h1.congr he, (integral_congr_ae he).symm.trans h2⟩

end MeasurableGradient

section GreenBall

variable {Λ : ℝ}

/-- **(9.9) for `∇ₓG(t, ·, z)`, with any exponent `α₁ < Λ⁻¹`** (the generalization of
`exists_greenGradient_ball_bound`, AKM.txt 21667-21675): for a measurable weak gradient `m` of
`G(t, ·, z)`, `∫_{B_{√t/4}(y)} |m|² ⩽ |B_{√t/4}| (K t^{-d/2} exp(-α₁|y - z|²/(4t)) / √t)²`. No
measurability of the Green function is assumed: the gradient of the solution `G(·, ·, z)` is
replaced by a measurable one with slice `m` at the time `t`
(`exists_measurable_isHalfSpaceParabolicSolution`), which has the same (E.8) norms. -/
theorem exists_greenGradientFst_ball_bound (hE1 : propositionE1_statement d Λ) {α₁ : ℝ}
    (hα₁ : α₁ ∈ Ioo (0 : ℝ) Λ⁻¹) :
    ∃ K : ℝ, 0 < K ∧ ∀ (a : CoefficientField d Λ) (G : ℝ → Vec d → Vec d → ℝ)
      (DxG DyG : ℝ → Vec d → Vec d → Vec d), IsParabolicGreenFunction a G DxG DyG →
      ∀ t : ℝ, 0 < t → ∀ z : Vec d, ∀ m : Vec d → Vec d, Measurable m →
      HasWeakGradient univ (fun y => G t y z) m → ∀ y : Vec d,
        ∫⁻ y' in ball y (Real.sqrt t / 4), ENNReal.ofReal (euclideanSq (m y')) ≤
          ENNReal.ofReal (volume.real (ball (0 : Vec d) (Real.sqrt t / 4)) *
            (K * t ^ (-(d : ℝ) / 2) *
              Real.exp (-α₁ * euclideanSq (y - z) / (4 * t)) / Real.sqrt t) ^ 2) := by
  obtain ⟨Cf, hCf⟩ := greenBounds_of_propositionE1 hE1
  obtain ⟨C₂, hC₂, hsl⟩ := exists_lintegral_ball_slice_le d Λ
  set c := |Cf α₁| + 1 with hc
  have hc0 : 0 < c := by positivity
  refine ⟨2 * C₂ * c, by positivity, fun a G DxG DyG hG t ht z m hm hwg y => ?_⟩
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  set R := Real.sqrt t / 4 with hRdef
  have hR : 0 < R := by positivity
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  have hRt : (2 * R) ^ 2 < t := by nlinarith
  obtain ⟨Dv, hDm, hv, hDt⟩ :=
    exists_measurable_isHalfSpaceParabolicSolution (hG.solves_fst z) t hm
  have hfun : (fun x => Dv (x, t)) = m := funext hDt
  have hwg' : HasWeakGradient univ (fun x => G t x z) (fun x => Dv (x, t)) := by
    rw [hfun]; exact hwg
  have h1 := hsl a (fun w => G w.2 w.1 z) Dv hv hDm t y R hR hRt hwg'
  simp only [hDt] at h1
  set E := Real.exp (-α₁ * euclideanSq (y - z) / (4 * t)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  set X := c * t ^ (-(d : ℝ) / 2) * E with hX
  have hX0 : 0 ≤ X := by positivity
  have h2R : 2 * R ∈ Ioc (0 : ℝ) (Real.sqrt t / 2) := ⟨by positivity, by rw [hRdef]; linarith⟩
  have h8 := (hCf a G DxG DyG hG α₁ hα₁ t ht y z).2 (2 * R) h2R
  rw [spaceTimeMeanLpNorm_backwardCylinder_congr (hG.solves_fst z) hv (fun _ _ => rfl) ht h2R]
    at h8
  have hE8 : ENNReal.ofReal (2 * R) * spaceTimeMeanLpNorm (backwardCylinder y t (2 * R)) 2
      (fun w => euclideanNorm (Dv w)) ≤ ENNReal.ofReal X := by
    refine le_trans (mul_le_mul_right le_self_add _) (h8.trans (ENNReal.ofReal_le_ofReal ?_))
    rw [hX]
    have : Cf α₁ ≤ c := (le_abs_self _).trans (by linarith)
    have hp : 0 ≤ t ^ (-(d : ℝ) / 2) * E := by positivity
    nlinarith
  have hrms := vectorRms_parabolicCylinder_le_of_spaceTimeMean hDm y t (by positivity) hX0 hE8
  refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
  refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
  have hr0 : 0 ≤ vectorRms volume (parabolicCylinder d (2 * R))
      (fun w => Dv (y + w.1, w.2 + t)) := Real.sqrt_nonneg _
  refine pow_le_pow_left₀ (mul_nonneg hC₂.le hr0) ?_ 2
  calc C₂ * vectorRms volume (parabolicCylinder d (2 * R)) (fun w => Dv (y + w.1, w.2 + t))
      ≤ C₂ * (X / (2 * R)) := mul_le_mul_of_nonneg_left hrms hC₂.le
    _ = 2 * C₂ * c * t ^ (-(d : ℝ) / 2) * E / Real.sqrt t := by
        rw [hX, hRdef]
        field_simp
        ring

end GreenBall

section Gaussian

/-- The Gaussian `exp(-β|w|²/(4t))` is `(4πt/β)^{d/2}` times the heat kernel at the time `t/β`. -/
private theorem exp_gauss_eq_qgg (w : Vec d) {β t : ℝ} (hβ : 0 < β) (ht : 0 < t) :
    Real.exp (-β * euclideanSq w / (4 * t)) =
      (4 * Real.pi * (t / β)) ^ ((d : ℝ) / 2) * euclideanHeatKernel (t / β) w := by
  have hc : 0 < 4 * Real.pi * (t / β) := by positivity
  unfold euclideanHeatKernel
  rw [← mul_assoc, show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring, Real.rpow_neg hc.le,
    mul_inv_cancel₀ (Real.rpow_pos_of_pos hc _).ne', one_mul]
  congr 1
  field_simp

/-- **The product of two Gaussians** (the semigroup property of the heat kernel):
`∫ e^{-β|x-y|²/(4s)} e^{-β|y-z|²/(4t)} dy = (4πs/β)^{d/2}(4πt/β)^{d/2}(4π(s+t)/β)^{-d/2}
e^{-β|x-z|²/(4(s+t))}`. -/
private theorem integral_exp_mul_exp_qgg {β s t : ℝ} (hβ : 0 < β) (hs : 0 < s) (ht : 0 < t)
    (x z : Vec d) :
    ∫ y, Real.exp (-β * euclideanSq (x - y) / (4 * s)) *
        Real.exp (-β * euclideanSq (y - z) / (4 * t)) =
      (4 * Real.pi * (s / β)) ^ ((d : ℝ) / 2) * (4 * Real.pi * (t / β)) ^ ((d : ℝ) / 2) /
        (4 * Real.pi * ((s + t) / β)) ^ ((d : ℝ) / 2) *
          Real.exp (-β * euclideanSq (x - z) / (4 * (s + t))) := by
  have e : (fun y => Real.exp (-β * euclideanSq (x - y) / (4 * s)) *
      Real.exp (-β * euclideanSq (y - z) / (4 * t))) = fun y =>
        ((4 * Real.pi * (s / β)) ^ ((d : ℝ) / 2) * (4 * Real.pi * (t / β)) ^ ((d : ℝ) / 2)) *
          (euclideanHeatKernel (s / β) (x - y) * euclideanHeatKernel (t / β) (y - z)) := by
    funext y
    rw [exp_gauss_eq_qgg (x - y) hβ hs, exp_gauss_eq_qgg (y - z) hβ ht]
    ring
  have hc3 : 0 < (4 * Real.pi * ((s + t) / β)) ^ ((d : ℝ) / 2) := by positivity
  rw [e, integral_const_mul, integral_euclideanHeatKernel_mul (div_pos hs hβ) (div_pos ht hβ),
    ← add_div, exp_gauss_eq_qgg (x - z) hβ (add_pos hs ht)]
  field_simp

/-- On the ball `B_ρ(y)`, `e^{-α₁|x-y'|²/(4s)} ⩽ e^{cρ²/(4s)} e^{-α|x-y|²/(4s)}` with
`c = α₁α/(α₁ - α)`, for `0 < α < α₁`. -/
private theorem exp_le_of_mem_ball_qgg {α α₁ s ρ : ℝ} (hα : 0 < α) (h : α < α₁) (hs : 0 < s)
    (x : Vec d) {y y' : Vec d} (hy' : y' ∈ ball y ρ) :
    Real.exp (-α₁ * euclideanSq (x - y') / (4 * s)) ≤
      Real.exp (α₁ * α / (α₁ - α) * ρ ^ 2 / (4 * s)) *
        Real.exp (-α * euclideanSq (x - y) / (4 * s)) := by
  have he : 0 < α₁ - α := by linarith
  have hmix : α * euclideanSq (x - y) ≤
      α₁ * euclideanSq (x - y') + α₁ * α / (α₁ - α) * euclideanSq (y' - y) := by
    have hxy : x - y = (x - y') + (y' - y) := by abel
    rw [hxy]
    unfold euclideanSq dot
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [Pi.add_apply]
    have key : α₁ * ((x - y') i * (x - y') i) + α₁ * α / (α₁ - α) * ((y' - y) i * (y' - y) i) -
        α * (((x - y') i + (y' - y) i) * ((x - y') i + (y' - y) i)) =
        ((α₁ - α) * (x - y') i - α * (y' - y) i) ^ 2 / (α₁ - α) := by
      field_simp
      ring
    have : 0 ≤ ((α₁ - α) * (x - y') i - α * (y' - y) i) ^ 2 / (α₁ - α) := by positivity
    linarith
  have hn : euclideanNorm (y' - y) < ρ := hy'
  have h2 : euclideanSq (y' - y) ≤ ρ ^ 2 := by
    have h0 := euclideanSq_nonneg_qgg (y' - y)
    have hsq := Real.sq_sqrt h0
    have hn0 : 0 ≤ euclideanNorm (y' - y) := Real.sqrt_nonneg _
    unfold euclideanNorm at hn hn0
    nlinarith
  have hc : 0 ≤ α₁ * α / (α₁ - α) := div_nonneg (by nlinarith) he.le
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  rw [← add_div, div_le_div_iff_of_pos_right (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h2 hc]

end Gaussian

/-- **The quenched bound of Lemma 9.10, Step 1** (AKM.txt 22659-22668), deterministic form.
Filled gap (route deviation L910-input): deterministic, from (E.7)-(E.8) and (9.9). For
`α < α₁ := (α + Λ⁻¹)/2 < Λ⁻¹`: the coefficient gives `2Λ`, `∇P̄_A(s, ·)` the Gaussian at the time
`s` with exponent `α₁` and a constant independent of `A`, (9.9) the local `L²` bound of
`∇ₓG(t, ·, z)` on the balls `B_{√t/4}` with exponent `α₁`; the Gaussian of `x - y` is moved to the
centres of the balls at the cost of `α₁ ↦ α` and of the factor `e^{cρ²/(4s)} ⩽ e^{c/64}` (this uses
`t ⩽ s`), and the two Gaussians convolve to `(4π/α)^{d/2}(ts/(t+s))^{d/2}e^{-α|x-z|²/(4(t+s))}`. -/
theorem quenchedGreenGradient_9_10 (hE1 : ∀ d Λ, propositionE1_statement d Λ) :
    quenchedGreenGradient_9_10_statement := by
  intro d _hd Λ hΛ α hα
  have hΛ0 : 0 < Λ := by linarith
  have hα0 : 0 < α := hα.1
  set α₁ := (α + Λ⁻¹) / 2 with hα₁def
  have hαα₁ : α < α₁ := by rw [hα₁def]; linarith [hα.2]
  have hα₁ : α₁ ∈ Ioo (0 : ℝ) Λ⁻¹ := ⟨by linarith, by rw [hα₁def]; linarith [hα.2]⟩
  obtain ⟨Cg, hCg, hgrad⟩ := exists_gradient_homogenizedHeatKernel_le_uniform (d := d) hα₁
  obtain ⟨K, hK, hball⟩ := exists_greenGradientFst_ball_bound (hE1 d Λ) hα₁
  set c := α₁ * α / (α₁ - α) with hc
  have hc0 : 0 ≤ c := by
    rw [hc]; exact div_nonneg (by positivity) (by linarith)
  refine ⟨2 * Λ * Cg * (Real.exp (c / 64) * K * (4 * Real.pi / α) ^ ((d : ℝ) / 2)),
    by positivity, ?_⟩
  intro a A hAs hAb G DxG DyG hG hwg t s ht hts x z
  have hs : 0 < s := ht.trans_le hts
  -- a measurable representative of the slice `∇ₓG(t, ·, z)`
  have hDae : AEMeasurable (fun y => DxG t y z) volume := by
    refine AEMeasurable.of_eval fun i => ?_
    have h := ((hwg t ht z i).2.1).aestronglyMeasurable
    rw [Measure.restrict_univ] at h
    exact h.aemeasurable
  have hm : Measurable (hDae.mk _) := hDae.measurable_mk
  have hmeq : (fun y => DxG t y z) =ᵐ[volume] hDae.mk _ := hDae.ae_eq_mk
  set m := hDae.mk _ with hmdef
  have hwgm : HasWeakGradient univ (fun y => G t y z) m := by
    intro i
    obtain ⟨h1, h2, h3⟩ := hwg t ht z i
    have hgi : (fun y => DxG t y z i) =ᵐ[volume.restrict univ] fun y => m y i := by
      rw [Measure.restrict_univ]; exact hmeq.mono fun y hy => congrFun hy i
    refine ⟨h1, LocallyIntegrableOn.congr hgi h2, fun φ hφ => ?_⟩
    rw [h3 φ hφ]
    congr 1
    exact integral_congr_ae (hgi.mono fun y hy => by simp only [hy])
  -- the pointwise bound of the integrand
  set κ := 2 * Λ * Cg * s ^ (-(1 / 2 : ℝ)) * s ^ (-(d : ℝ) / 2) with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hpt : ∀ y, ENNReal.ofReal |dot ((A - a y).mulVec (DxG t y z))
        (gradient (homogenizedHeatKernel A s) (x - y))| ≤
      ENNReal.ofReal κ * (ENNReal.ofReal (euclideanNorm (DxG t y z)) *
        ENNReal.ofReal (Real.exp (-α₁ * euclideanSq (x - y) / (4 * s)))) := by
    intro y
    have hn' : 0 ≤ euclideanNorm (DxG t y z) := Real.sqrt_nonneg _
    rw [← ENNReal.ofReal_mul hn', ← ENNReal.ofReal_mul hκ0]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := abs_dot_sub_mulVec_le hAs (a.symmetric y) hΛ0.le
      (fun ξ => ⟨(euclideanSq_nonneg_qgg ξ).trans (hAb ξ).1, (hAb ξ).2⟩)
      (fun ξ => ⟨(euclideanSq_nonneg_qgg ξ).trans (a.elliptic y ξ).1, (a.elliptic y ξ).2⟩)
      (DxG t y z) (gradient (homogenizedHeatKernel A s) (x - y))
    have h2 := hgrad A hAs hAb s hs (x - y)
    have hn : 0 ≤ euclideanNorm (DxG t y z) := Real.sqrt_nonneg _
    calc _ ≤ 2 * Λ * euclideanNorm (DxG t y z) *
          euclideanNorm (gradient (homogenizedHeatKernel A s) (x - y)) := h1
      _ ≤ 2 * Λ * euclideanNorm (DxG t y z) * (Cg * s ^ (-(1 / 2 : ℝ)) * s ^ (-(d : ℝ) / 2) *
          Real.exp (-α₁ * euclideanSq (x - y) / (4 * s))) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by rw [hκ]; ring
  set W : Vec d → ℝ := fun y => Real.exp (-α₁ * euclideanSq (x - y) / (4 * s)) with hW
  set f : Vec d → ℝ≥0∞ := fun y => ENNReal.ofReal (euclideanNorm (m y)) * ENNReal.ofReal (W y)
    with hfdef
  have hstep1 : ∫⁻ y, ENNReal.ofReal |dot ((A - a y).mulVec (DxG t y z))
        (gradient (homogenizedHeatKernel A s) (x - y))| ≤ ENNReal.ofReal κ * ∫⁻ y, f y := by
    calc _ ≤ ∫⁻ y, ENNReal.ofReal κ * (ENNReal.ofReal (euclideanNorm (DxG t y z)) *
          ENNReal.ofReal (W y)) := lintegral_mono hpt
      _ = ∫⁻ y, ENNReal.ofReal κ * f y :=
          lintegral_congr_ae (hmeq.mono fun y hy => by
            dsimp only at hy
            simp only [hfdef, hy])
      _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  -- `L¹` from local `L²` on the balls `B_{√t/4}`
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  set ρ := Real.sqrt t / 4 with hρ
  have hρ0 : 0 < ρ := by positivity
  set V := volume.real (ball (0 : Vec d) ρ) with hV
  have hV0 : 0 < V := by
    rw [hV, measureReal_def]
    exact ENNReal.toReal_pos (volume_ball_ne_zero' 0 hρ0) (volume_ball_ne_top' 0 ρ)
  set Dc := Real.exp (c * ρ ^ 2 / (4 * s)) with hDc
  set Kt := K * t ^ (-(d : ℝ) / 2) / Real.sqrt t with hKt
  have hKt0 : 0 ≤ Kt := by positivity
  have hWc : Continuous W := by
    rw [hW]; unfold euclideanSq dot; fun_prop
  have hfm : Measurable f :=
    (ENNReal.measurable_ofReal.comp (continuous_euclideanNorm_vec.measurable.comp hm)).mul
      (ENNReal.measurable_ofReal.comp hWc.measurable)
  have hA : ∀ y, (∫⁻ y' in ball y ρ, f y' ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (Real.sqrt V) * ENNReal.ofReal (Kt * Dc *
        (Real.exp (-α * euclideanSq (x - y) / (4 * s)) *
          Real.exp (-α * euclideanSq (y - z) / (4 * t)))) := by
    intro y
    set D := ENNReal.ofReal (Dc * Real.exp (-α * euclideanSq (x - y) / (4 * s))) with hD
    have hle : ∫⁻ y' in ball y ρ, f y' ^ (2 : ℝ) ≤
        ∫⁻ y' in ball y ρ, ENNReal.ofReal (euclideanSq (m y')) * D ^ (2 : ℝ) := by
      refine setLIntegral_mono' (isOpen_ball y ρ).measurableSet fun y' hy' => ?_
      have hn0 : 0 ≤ euclideanNorm (m y') := Real.sqrt_nonneg _
      simp only [hfdef]
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
        ENNReal.ofReal_rpow_of_nonneg hn0 (by norm_num), Real.rpow_two, euclideanNorm_sq_qgg]
      refine mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow ?_ (by norm_num)) bot_le
      exact ENNReal.ofReal_le_ofReal (exp_le_of_mem_ball_qgg hα0 hαα₁ hs x hy')
    rw [lintegral_mul_const' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
      ENNReal.ofReal_ne_top)] at hle
    set Q := K * t ^ (-(d : ℝ) / 2) * Real.exp (-α₁ * euclideanSq (y - z) / (4 * t)) /
      Real.sqrt t with hQ
    have hQ0 : 0 ≤ Q := by positivity
    have hQle : Q ≤ Kt * Real.exp (-α * euclideanSq (y - z) / (4 * t)) := by
      have hexp : Real.exp (-α₁ * euclideanSq (y - z) / (4 * t)) ≤
          Real.exp (-α * euclideanSq (y - z) / (4 * t)) := by
        refine Real.exp_le_exp.2 ?_
        have := euclideanSq_nonneg_qgg (y - z)
        rw [div_le_div_iff_of_pos_right (by positivity)]
        nlinarith
      calc Q = Kt * Real.exp (-α₁ * euclideanSq (y - z) / (4 * t)) := by rw [hQ, hKt]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hexp hKt0
    calc (∫⁻ y' in ball y ρ, f y' ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
        ≤ (ENNReal.ofReal (V * Q ^ 2) * D ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow (hle.trans (mul_le_mul_of_nonneg_right
            (hball a G DxG DyG hG t ht z m hm hwgm y) bot_le)) (by norm_num)
      _ = ENNReal.ofReal (Real.sqrt V * Q) * D := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow,
            Real.sqrt_mul hV0.le, Real.sqrt_sq hQ0]
          norm_num
      _ ≤ _ := by
          rw [hD, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hDe : 0 ≤ Dc * Real.exp (-α * euclideanSq (x - y) / (4 * s)) := by positivity
          calc Real.sqrt V * Q * (Dc * Real.exp (-α * euclideanSq (x - y) / (4 * s)))
              ≤ Real.sqrt V * (Kt * Real.exp (-α * euclideanSq (y - z) / (4 * t))) *
                  (Dc * Real.exp (-α * euclideanSq (x - y) / (4 * s))) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hQle (Real.sqrt_nonneg _)) hDe
            _ = _ := by ring
  have hL := lintegral_le_of_ball_L2 f hfm hρ0 hA
  -- the Gaussian convolution
  have hconv := integral_exp_mul_exp_qgg (d := d) hα0 hs ht x z
  set Iconv := (4 * Real.pi * (s / α)) ^ ((d : ℝ) / 2) * (4 * Real.pi * (t / α)) ^ ((d : ℝ) / 2) /
      (4 * Real.pi * ((s + t) / α)) ^ ((d : ℝ) / 2) *
        Real.exp (-α * euclideanSq (x - z) / (4 * (s + t))) with hIconv
  have hI0 : 0 < Iconv := by positivity
  have hint : Integrable fun y => Real.exp (-α * euclideanSq (x - y) / (4 * s)) *
      Real.exp (-α * euclideanSq (y - z) / (4 * t)) :=
    Integrable.of_integral_ne_zero (by rw [hconv]; exact hI0.ne')
  have hJ : ∫⁻ y, ENNReal.ofReal (Kt * Dc *
      (Real.exp (-α * euclideanSq (x - y) / (4 * s)) *
        Real.exp (-α * euclideanSq (y - z) / (4 * t)))) = ENNReal.ofReal (Kt * Dc * Iconv) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hint.const_mul _)
      (Eventually.of_forall fun y => by positivity), integral_const_mul, hconv]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hJ] at hL
  have hVe : volume (ball (0 : Vec d) ρ) = ENNReal.ofReal V := by
    rw [hV, measureReal_def, ENNReal.ofReal_toReal (volume_ball_ne_top' 0 ρ)]
  have hcomb : volume (ball (0 : Vec d) ρ) ^ (1 / 2 : ℝ) *
      (ENNReal.ofReal (Real.sqrt V) * ENNReal.ofReal (Kt * Dc * Iconv)) =
      volume (ball (0 : Vec d) ρ) * ENNReal.ofReal (Kt * Dc * Iconv) := by
    rw [hVe, ENNReal.ofReal_rpow_of_nonneg hV0.le (by norm_num), ← Real.sqrt_eq_rpow, ← mul_assoc,
      ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), Real.mul_self_sqrt hV0.le]
  rw [hcomb] at hL
  have hfin : ∫⁻ y, f y ≤ ENNReal.ofReal (Kt * Dc * Iconv) :=
    (ENNReal.mul_le_mul_iff_right (volume_ball_ne_zero' 0 hρ0) (volume_ball_ne_top' 0 ρ)).1 hL
  -- the exponents and the powers of `t`, `s`
  have hDc_le : Dc ≤ Real.exp (c / 64) := by
    rw [hDc]
    refine Real.exp_le_exp.2 ?_
    have hρ2 : ρ ^ 2 = t / 16 := by rw [hρ, div_pow, Real.sq_sqrt ht.le]; norm_num
    rw [hρ2, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_left hts hc0]
  have hreal : κ * (Kt * Dc * Iconv) ≤
      2 * Λ * Cg * (Real.exp (c / 64) * K * (4 * Real.pi / α) ^ ((d : ℝ) / 2)) *
        t ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ)) * (t + s) ^ (-(d : ℝ) / 2) *
          Real.exp (-(α * euclideanSq (z - x)) / (4 * (t + s))) := by
    set P := (d : ℝ) / 2 with hP
    have e1 : (4 * Real.pi * (s / α)) ^ P = (4 * Real.pi / α) ^ P * s ^ P := by
      rw [show 4 * Real.pi * (s / α) = 4 * Real.pi / α * s by ring]
      exact Real.mul_rpow (by positivity) hs.le
    have e2 : (4 * Real.pi * (t / α)) ^ P = (4 * Real.pi / α) ^ P * t ^ P := by
      rw [show 4 * Real.pi * (t / α) = 4 * Real.pi / α * t by ring]
      exact Real.mul_rpow (by positivity) ht.le
    have e3 : (4 * Real.pi * ((s + t) / α)) ^ P = (4 * Real.pi / α) ^ P * (t + s) ^ P := by
      rw [show 4 * Real.pi * ((s + t) / α) = 4 * Real.pi / α * (t + s) by ring]
      exact Real.mul_rpow (by positivity) (by positivity)
    have ee : Real.exp (-α * euclideanSq (x - z) / (4 * (s + t))) =
        Real.exp (-(α * euclideanSq (z - x)) / (4 * (t + s))) := by
      rw [euclideanSq_sub_comm_qgg x z, add_comm s t, neg_mul]
    have hneg : -(d : ℝ) / 2 = -P := by rw [hP]; ring
    have hAP : 0 < (4 * Real.pi / α) ^ P := by positivity
    have hsP : 0 < s ^ P := by positivity
    have htP : 0 < t ^ P := by positivity
    have htsP : 0 < (t + s) ^ P := by positivity
    have hss : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
    have heq : κ * (Kt * Dc * Iconv) =
        (2 * Λ * Cg * K * (4 * Real.pi / α) ^ P) * Dc *
          (t ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ)) * (t + s) ^ (-(d : ℝ) / 2) *
            Real.exp (-(α * euclideanSq (z - x)) / (4 * (t + s)))) := by
      rw [hκ, hKt, hIconv, e1, e2, e3, ee, hneg]
      have hts0 : (0 : ℝ) ≤ t + s := by positivity
      simp only [Real.rpow_neg hs.le, Real.rpow_neg ht.le, Real.rpow_neg hts0,
        ← Real.sqrt_eq_rpow]
      field_simp
    have hX0 : 0 ≤ t ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ)) * (t + s) ^ (-(d : ℝ) / 2) *
        Real.exp (-(α * euclideanSq (z - x)) / (4 * (t + s))) := by positivity
    rw [heq]
    calc (2 * Λ * Cg * K * (4 * Real.pi / α) ^ P) * Dc *
          (t ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ)) * (t + s) ^ (-(d : ℝ) / 2) *
            Real.exp (-(α * euclideanSq (z - x)) / (4 * (t + s))))
        ≤ (2 * Λ * Cg * K * (4 * Real.pi / α) ^ P) * Real.exp (c / 64) *
          (t ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ)) * (t + s) ^ (-(d : ℝ) / 2) *
            Real.exp (-(α * euclideanSq (z - x)) / (4 * (t + s)))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDc_le (by positivity)) hX0
      _ = _ := by ring
  calc _ ≤ ENNReal.ofReal κ * ∫⁻ y, f y := hstep1
    _ ≤ ENNReal.ofReal κ * ENNReal.ofReal (Kt * Dc * Iconv) := mul_le_mul_of_nonneg_left hfin bot_le
    _ = ENNReal.ofReal (κ * (Kt * Dc * Iconv)) := (ENNReal.ofReal_mul hκ0).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hreal

end QSH
