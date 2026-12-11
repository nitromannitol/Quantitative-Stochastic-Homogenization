import QuantitativeStochasticHomogenization.Ch03.Sec05.Lemma331
import QuantitativeStochasticHomogenization.Ch03.Sec05.GraphCylinderTheorem218
import QuantitativeStochasticHomogenization.Ch03.Sec05.GraphCylinderGeometry
import QuantitativeStochasticHomogenization.Ch03.Sec05.Lemma335HalfSpace
import QuantitativeStochasticHomogenization.Ch03.Sec01.HalfBallMeyers
import QuantitativeStochasticHomogenization.Ch03.Sec03.Theorem38Translate
import QuantitativeStochasticHomogenization.Ch03.Sec03.Theorem38Dimension
import QuantitativeStochasticHomogenization.Ch03.Sec03.PolynomialDerivatives
import QuantitativeStochasticHomogenization.Ch03.Sec02.HarmonicPolynomialGrowth
import QuantitativeStochasticHomogenization.AppB.ExtensionH2C11
import QuantitativeStochasticHomogenization.Ch11.Sec04.Lemma1112Meyers
import QuantitativeStochasticHomogenization.Ch07.Sec02.DefiningFunction

/-!
# The estimate (3.52) on half balls (plan gap G7)

Armstrong–Kuusi–Mourrat, Section 3.5, Exercise 3.39 (AKM 7962-7966): the proof of Theorem 3.38
"follows closely that of Theorem 3.8". Its Step 1 of the proof of (3.46) (AKM 6054-6067) is the
estimate (3.52): for `q ∈ Ā_k` the solution `u` of the Dirichlet problem with the values of `q`
satisfies `‖u - q‖_{L̲²(B_r)} ≤ C r^{-δ} ‖q‖_{L̲²(B_r)}`, by Theorem 2.18 after the dilation
`x ↦ x/ε`. This file proves the analogue on the half balls `E_r = B_r ∩ H_e` used for the half-space
version of (3.46): the solution has the values of `q` on the flat part `B_r ∩ ∂H_e`.

The route is that of the library's (3.52) (`dirichletApprox_of_bound`, `dirichletApproximation`,
`equation_3_52_exponent` in `Equation352.lean`): the data gradient `∇q` in `L^{2+δ}` by the Meyers
estimate for the constant field `ā` (`meyers_halfBall`), the Dirichlet problem with the values of
`q` for `a`, Theorem 2.18 after the dilation, and the growth of polynomials (3.27). The half-ball
adaptation is the filled gap G7 (see `equation_3_52_halfSpace_exponent`).
-/

open MeasureTheory Filter Set
open scoped Matrix ENNReal NNReal Pointwise

noncomputable section

namespace QSH

namespace HalfSpace352

variable {d : ℕ} {Λ : ℝ}

/-! ### The Dirichlet approximation on a dilated domain -/

/-- **The heterogeneous Dirichlet approximation on a dilated domain** `W = cV`, from the estimate of
Theorem 2.18 on `V` for one coefficient field (the step of `dirichletApprox_of_bound` on a general
domain; the converse direction is `harmonicApprox_dilated`): for `q ∈ W^{1,2+δ}(W)` solving
`-∇·(A∇q) = 0` in `W`, the solution `u ∈ q + H¹₀(W)` of `-∇·(a(·/ε)∇u) = 0` satisfies
`‖u - q‖²_{L̲²(W)} ≤ C₁ (c ‖∇q‖_{L̲^{2+δ}(W)})² ((ε/c)^{β(d-s')} + X (ε/c)^{s'})`. -/
theorem dirichletApprox_dilated (hΛ : 1 ≤ Λ) {δ C₁ β s' X : ℝ} (hδ : 0 < δ)
    (a : CoefficientField d Λ) (A : Mat d)
    {V : Set (Vec d)} (hVm : MeasurableSet V) (hVt : volume V ≠ ⊤)
    (h218 : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ (f : Vec d → ℝ) (F : Vec d → Vec d), IsW1p V (ENNReal.ofReal (2 + δ)) f F →
      ∀ (uε u : Vec d → ℝ) (gε g : Vec d → Vec d),
        H01 V (fun x => uε x - f x) (fun x => gε x - F x) →
        HasWeakDivergence V (fun x => (a (ε⁻¹ • x)).mulVec (gε x)) (fun _ => 0) →
        H01 V (fun x => u x - f x) (fun x => g x - F x) →
        HasWeakDivergence V (fun x => A.mulVec (g x)) (fun _ => 0) →
        ENNReal.ofReal (scalarRms volume V (fun x => uε x - u x)) ^ 2 ≤
          ENNReal.ofReal C₁ * PDE.eLpMeanNormOn V (ENNReal.ofReal (2 + δ))
            (fun x => euclideanNorm (F x)) ^ 2 *
            ENNReal.ofReal (ε ^ (β * ((d : ℝ) - s')) + X * ε ^ s'))
    {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) (hεc : ε ≤ c) (hWo : IsOpen (c • V))
    (hWb : Bornology.IsBounded (c • V))
    {q : Vec d → ℝ} {Gq : Vec d → Vec d} (hW : IsW1p (c • V) (ENNReal.ofReal (2 + δ)) q Gq)
    (hdiv : HasWeakDivergence (c • V) (fun x => A.mulVec (Gq x)) (fun _ => 0)) :
    ∃ (u : Vec d → ℝ) (G : Vec d → Vec d), H1 (c • V) u G ∧
      HasWeakDivergence (c • V) (fun x => (a (ε⁻¹ • x)).mulVec (G x)) (fun _ => 0) ∧
      H01 (c • V) (fun x => u x - q x) (fun x => G x - Gq x) ∧
      ENNReal.ofReal (scalarRms volume (c • V) (fun x => u x - q x)) ^ 2 ≤
        ENNReal.ofReal C₁ * (ENNReal.ofReal c * PDE.eLpMeanNormOn (c • V)
            (ENNReal.ofReal (2 + δ)) (fun x => euclideanNorm (Gq x))) ^ 2 *
          ENNReal.ofReal ((ε / c) ^ (β * ((d : ℝ) - s')) + X * (ε / c) ^ s') := by
  set W : Set (Vec d) := c • V with hWdef
  have hWm : MeasurableSet W := hWo.measurableSet
  have hWt : volume W ≠ ⊤ := hWb.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict W) := isFiniteMeasure_restrict.mpr hWt
  have : IsFiniteMeasure (volume.restrict V) := isFiniteMeasure_restrict.mpr hVt
  have hp2 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (2 + δ) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hH1 : H1 W q Gq := ⟨hW.1.mono_exponent hp2, hW.2.1.mono_exponent hp2, hW.2.2⟩
  -- the Dirichlet problem on `W` for `a(·/ε)` with the values of `q`
  obtain ⟨v, gv, h0, hH1v, hdivv⟩ := exists_boundaryLayerSolution hΛ a hε hWo hWb hH1
  -- rescaling to `V`
  have hmapV : ∀ y ∈ V, c • y ∈ W := fun y hy => Set.smul_mem_smul_set hy
  have hmap0 : ∀ y ∈ V, c • y + 0 ∈ W := fun y hy => by rw [add_zero]; exact hmapV y hy
  have hgvc : ∀ i, MemLp (fun x => gv (c • x) i) 2 (volume.restrict V) := fun i => by
    have h := MemLp.comp_smul_add_restrict (f := fun x => gv x i) hWm hVm hc.ne' 0 hmap0
      (MemLp.eval hH1v.2.1 i)
    simpa only [add_zero] using h
  set a' : CoefficientField d Λ := rescaledCoefficientField a hε.ne' with ha'
  have hloc1 : ∀ i, LocallyIntegrableOn
      (fun x => ((fun y => a (ε⁻¹ • y)) (c • x)).mulVec (gv (c • x)) i) V volume := fun i => by
    have h := memLp_coefficient_mulVec_apply (rescaledCoefficientField a' (inv_ne_zero hc.ne'))
      (memLp_pi_iff.2 hgvc) i
    simp only [rescaledCoefficientField_apply, inv_inv, ha'] at h
    exact IntegrableOn.locallyIntegrableOn (h.integrable one_le_two)
  obtain ⟨-, -, -, hdivv'⟩ := rescale_h1_div hWm hVm hVt hc hmapV (fun y => a (ε⁻¹ • y))
    hH1v.1 (fun i => MemLp.eval hH1v.2.1 i) hH1v.2.2 hdivv hloc1
  have e : ∀ x : Vec d, ε⁻¹ • c • x = (ε / c)⁻¹ • x := fun x => by
    rw [smul_smul, inv_div, div_eq_mul_inv, mul_comm]
  have hdivv'' : HasWeakDivergence V (fun x => (a ((ε / c)⁻¹ • x)).mulVec (c • gv (c • x)))
      (fun _ => 0) := by
    simp only [e] at hdivv'
    exact hdivv'
  have hGc : ∀ i, MemLp (fun x => Gq (c • x) i) 2 (volume.restrict V) := fun i => by
    have h := MemLp.comp_smul_add_restrict (f := fun x => Gq x i) hWm hVm hc.ne' 0 hmap0
      (MemLp.eval hH1.2.1 i)
    simpa only [add_zero] using h
  have hloc2 : ∀ i, LocallyIntegrableOn
      (fun x => ((fun _ => A) (c • x)).mulVec (Gq (c • x)) i) V volume := fun i =>
    IntegrableOn.locallyIntegrableOn ((TwoScale.memLp_const_mulVec A hGc i).integrable one_le_two)
  obtain ⟨-, -, hfF, hdivF⟩ := rescale_h1_div hWm hVm hVt hc hmapV (fun _ => A)
    hH1.1 (fun i => MemLp.eval hH1.2.1 i) hH1.2.2 hdiv hloc2
  -- the data on `V` in `W^{1,2+δ}`
  have hfp : MemLp (fun x => q (c • x)) (ENNReal.ofReal (2 + δ)) (volume.restrict V) := by
    have h := MemLp.comp_smul_add_restrict hWm hVm hc.ne' 0 hmap0 hW.1
    simpa only [add_zero] using h
  have hFp : ∀ i, MemLp (fun x => (c • Gq (c • x)) i) (ENNReal.ofReal (2 + δ))
      (volume.restrict V) := fun i => by
    have h := MemLp.comp_smul_add_restrict (f := fun x => Gq x i) hWm hVm hc.ne' 0 hmap0
      (MemLp.eval hW.2.1 i)
    simp only [add_zero] at h
    exact h.const_mul c
  have hWV : IsW1p V (ENNReal.ofReal (2 + δ)) (fun x => q (c • x)) (fun x => c • Gq (c • x)) :=
    ⟨hfp, memLp_pi_iff.2 hFp, hfF⟩
  -- the boundary conditions on `V`
  have hHf : H01 V (fun x => q (c • x) - q (c • x)) (fun x => c • Gq (c • x) - c • Gq (c • x)) :=
    (H01_zero V).congr (fun x => (sub_self _).symm) (fun x => (sub_self _).symm)
  have hb0 := H01.comp_smul_inv hVm hVt hc h0
  have hH0 : H01 V (fun x => v (c • x) - q (c • x)) (fun x => c • gv (c • x) - c • Gq (c • x)) :=
    ((H01_zero V).add_smul hb0 c).congr (fun x => by field_simp; try simp only [zero_add])
      (fun x => by
      simp only [zero_add, smul_sub])
  have hb := h218 (ε / c) (div_pos hε hc) ((div_le_one hc).2 hεc) _ _ hWV
    (fun x => v (c • x)) (fun x => q (c • x)) (fun x => c • gv (c • x))
    (fun x => c • Gq (c • x)) hH0 hdivv'' hHf hdivF
  have hrms : scalarRms volume V (fun x => v (c • x) - q (c • x)) =
      scalarRms volume W (fun x => v x - q x) :=
    TwoScale.scalarRms_comp_smul hc V (fun x => v x - q x)
  have hFn : PDE.eLpMeanNormOn V (ENNReal.ofReal (2 + δ))
      (fun x => euclideanNorm (c • Gq (c • x))) =
        ENNReal.ofReal c * PDE.eLpMeanNormOn W (ENNReal.ofReal (2 + δ))
          (fun x => euclideanNorm (Gq x)) := by
    have e1 : (fun x => euclideanNorm (c • Gq (c • x))) =
        c • fun x => euclideanNorm (Gq (c • x)) := by
      funext x; rw [euclideanNorm_smul, abs_of_pos hc]; rfl
    have hmeas : AEStronglyMeasurable (fun x => euclideanNorm (Gq x))
        (PDE.normalizedVolumeOn (c • V)) :=
      aestronglyMeasurable_euclideanNorm_normalizedVolumeOn le_rfl
        (fun i => MemLp.eval hH1.2.1 i)
    rw [e1, PDE.eLpMeanNormOn, eLpNorm_const_smul, Real.enorm_of_nonneg hc.le]
    change ENNReal.ofReal c * PDE.eLpMeanNormOn V (ENNReal.ofReal (2 + δ))
      (fun x => euclideanNorm (Gq (c • x))) = _
    rw [eLpMeanNormOn_comp_smul hc V _ hmeas]
  beta_reduce at hb
  rw [hrms, hFn] at hb
  exact ⟨v, gv, hH1v, hdivv, h0, hb⟩

/-! ### The flat cylinder of `H_e` -/

/-- `e · e = 1` for a Euclidean unit vector. -/
theorem dot_self_eq_one {e : Vec d} (he : euclideanNorm e = 1) : dot e e = 1 := by
  have h := he
  unfold euclideanNorm at h
  rw [Real.sqrt_eq_one] at h
  exact h

/-- `x · e ≤ |x|` for a Euclidean unit vector `e`. -/
theorem dot_le_euclideanNorm {e : Vec d} (he : euclideanNorm e = 1) (x : Vec d) :
    dot x e ≤ euclideanNorm x := by
  have h := DefiningFunction.abs_dot_le x e
  rw [he, mul_one] at h
  exact (le_abs_self _).trans h

/-- **The flat cylinder of `H_e`**: a member `V` of the class `G_0` of side `1/4` (the rotated
cylinder `{x : |(Qx)'| < 1/4, 0 < x · e < 1/4}`, `Q` the reflection of
`exists_householder_of_unit`) with `B_{1/4} ∩ H_e ⊆ V ⊆ B_{1/2} ∩ H_e` and `V ⊆ □_0`. -/
theorem exists_flatCylinder (hd : 2 ≤ d) {e : Vec d} (he : euclideanNorm e = 1) :
    ∃ V : Set (Vec d), InGraphClass 0 (1 / 4) V ∧ V ⊆ triadicCube d 0 ∧
      ball 0 (1 / 4) ∩ halfSpace e ⊆ V ∧ V ⊆ ball 0 (1 / 2) ∩ halfSpace e := by
  set i : Fin d := ⟨0, by omega⟩ with hi
  obtain ⟨Q, hQt, hQQ, hQe⟩ := exists_householder_of_unit he i
  have hQo : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff, hQt]
    exact hQQ
  have hQi : ∀ x : Vec d, (Q *ᵥ x) i = dot x e := fun x => by
    rw [← hQe (Q *ᵥ x), Matrix.mulVec_mulVec, hQQ, Matrix.one_mulVec]
  have hcl : InGraphClass 0 (1 / 4) (graphCylinder Q i (fun _ => 0) (1 / 4)) :=
    ⟨Q, i, fun _ => 0, hQo, rfl, by rw [Real.toNNReal_zero]; exact LipschitzWith.const 0, rfl⟩
  have hsq : Real.sqrt (1 + (1 + 0) ^ 2) < 7 / 4 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hlt : ∀ x ∈ graphCylinder Q i (fun _ => 0) (1 / 4), euclideanNorm x < 7 / 16 :=
    fun x hx => by
      have h := GraphCylinderGeometry.euclideanNorm_lt_of_inGraphClass le_rfl
        (by norm_num : (0 : ℝ) < 1 / 4) hcl hx
      linarith
  refine ⟨_, hcl, fun x hx => ball_seven_sixteenths_subset_triadicCube
    (mem_ball_zero_iff''.2 (hlt x hx)), fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨hx1, hx2⟩ := hx
    have hxn : euclideanNorm x < 1 / 4 := mem_ball_zero_iff''.1 hx1
    have hxe : 0 < dot x e := hx2
    have hsplit := euclideanSq_eq_sq_add_sum_ne i (Q *ᵥ x)
    have hn : euclideanSq (Q *ᵥ x) = euclideanNorm x ^ 2 := by
      rw [← GraphCylinderGeometry.euclideanNorm_mulVec hQo x, euclideanNorm,
        Real.sq_sqrt (GraphCylinderGeometry.euclideanSq_nonneg'' _)]
    have hn0 := GraphCylinderGeometry.euclideanSq_nonneg'' x
    have hxn0 : 0 ≤ euclideanNorm x := Real.sqrt_nonneg _
    refine ⟨?_, ?_, ?_⟩
    · nlinarith [sq_nonneg ((Q *ᵥ x) i)]
    · simpa only [hQi] using hxe
    · rw [hQi, zero_add]
      exact (dot_le_euclideanNorm he x).trans_lt hxn
  · refine ⟨mem_ball_zero_iff''.2 ((hlt x hx).trans (by norm_num)), ?_⟩
    have h := hx.2.1
    simp only [hQi] at h
    exact h

/-! ### Volumes and polynomials on half balls -/

/-- `(c x) · e = c (x · e)`. -/
theorem dot_smul_left_e (c : ℝ) (x e : Vec d) : dot (c • x) e = c * dot x e := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- The ball `B_{r/2}((r/2) e)` lies in the half ball `E_r = B_r ∩ H_e`. -/
theorem ball_center_subset_halfBall {e : Vec d} (he : euclideanNorm e = 1) {r : ℝ} (hr : 0 < r) :
    ball ((r / 2) • e) (r / 2) ⊆ ball 0 r ∩ halfSpace e := fun x hx => by
  have hx' : euclideanNorm (x - (r / 2) • e) < r / 2 := hx
  have hzn : euclideanNorm ((r / 2) • e) = r / 2 := by
    rw [euclideanNorm_smul, he, mul_one, abs_of_pos (by positivity)]
  have ha := euclideanNorm_add_le (x - (r / 2) • e) ((r / 2) • e)
  rw [sub_add_cancel] at ha
  refine ⟨mem_ball_zero_iff''.2 (by linarith), ?_⟩
  show 0 < dot x e
  have hd1 := dot_le_euclideanNorm he ((r / 2) • e - x)
  have hn : euclideanNorm ((r / 2) • e - x) = euclideanNorm (x - (r / 2) • e) := by
    rw [← neg_sub, GraphCylinderGeometry.euclideanNorm_neg'']
  have e1 : dot ((r / 2) • e - x) e = r / 2 - dot x e := by
    have : dot ((r / 2) • e - x) e = dot ((r / 2) • e) e - dot x e := by
      simp only [dot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    rw [this, dot_smul_left_e, dot_self_eq_one he, mul_one]
  linarith

/-- `|B_{2r}| ≤ 4^d |E_r|`: `|B_{2r}| = 4^d |B_{r/2}|` and `B_{r/2}((r/2) e) ⊆ E_r`. -/
theorem volume_ball_two_le_halfBall {e : Vec d} (he : euclideanNorm e = 1) {r : ℝ} (hr : 0 < r) :
    volume (ball (0 : Vec d) (2 * r)) ≤
      ENNReal.ofReal (4 ^ d) * volume (ball 0 r ∩ halfSpace e) := by
  have h := volume_ball_mul (0 : Vec d) (by norm_num : (0 : ℝ) < 4) (by positivity : 0 < r / 2)
  rw [show 4 * (r / 2) = 2 * r by ring] at h
  rw [h, ← volume_ball_center_eq ((r / 2) • e) (r / 2)]
  gcongr
  exact ball_center_subset_halfBall he hr

/-- `|E_r| ≤ 16^d |B_{r/2}((r/2) e)|`. -/
theorem volume_halfBall_le_ball_center (e : Vec d) {r : ℝ} (hr : 0 < r) :
    volume (ball 0 r ∩ halfSpace e) ≤
      ENNReal.ofReal (16 ^ d) * volume (ball ((r / 2) • e) (r / 2)) := by
  have h := volume_ball_mul (0 : Vec d) (by norm_num : (0 : ℝ) < 2) (by positivity : 0 < r / 2)
  rw [show 2 * (r / 2) = r by ring] at h
  rw [volume_ball_center_eq]
  refine (measure_mono inter_subset_left).trans (h.le.trans ?_)
  gcongr ?_ * _
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by norm_num) (by norm_num) d)

/-- **The ball norm of a polynomial by its half-ball norm**: for `q ∈ Ā_k` (a polynomial of degree
at most `k`), `‖q‖_{L̲²(B_{4r})} ≤ C(k, d) ‖q‖_{L̲²(E_r)}`, uniformly in `e` and `A`, from the
growth (3.27) (`scalarRms_poly_growth`) about the centre `z = (r/2) e` of `B_{r/2}(z) ⊆ E_r`. -/
theorem scalarRms_ball_le_halfBall (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : Mat d) (e : Vec d), euclideanNorm e = 1 →
      ∀ q ∈ harmonicPolys A k, ∀ r : ℝ, 0 < r →
        scalarRms volume (ball 0 (4 * r)) q ≤
          C * scalarRms volume (ball 0 r ∩ halfSpace e) q := by
  obtain ⟨Cg, hCg, hgrow⟩ := scalarRms_poly_growth (d := d) k
  refine ⟨Real.sqrt ((5 / 4) ^ d) * (Cg * 10 ^ k) * 4 ^ d, by positivity,
    fun A e he q hq r hr => ?_⟩
  set z : Vec d := (r / 2) • e with hz
  have hzn : euclideanNorm z = r / 2 := by
    rw [hz, euclideanNorm_smul, he, mul_one, abs_of_pos (by positivity)]
  have hq6 := (hq.2 (6 * r) (by positivity)).1
  have h1 : ball (0 : Vec d) (4 * r) ⊆ ball z (5 * r) := fun x hx => by
    have hx' : euclideanNorm x < 4 * r := mem_ball_zero_iff''.1 hx
    show euclideanNorm (x - z) < 5 * r
    have := GraphCylinderGeometry.euclideanNorm_sub_le'' x z
    linarith
  have h2 : ball z (5 * r) ⊆ ball (0 : Vec d) (6 * r) := fun x hx => by
    have hx' : euclideanNorm (x - z) < 5 * r := hx
    have ha := euclideanNorm_add_le (x - z) z
    rw [sub_add_cancel] at ha
    exact mem_ball_zero_iff''.2 (by linarith)
  have h3 := ball_center_subset_halfBall he hr
  have hE6 : ball 0 r ∩ halfSpace e ⊆ ball (0 : Vec d) (6 * r) := fun x hx =>
    mem_ball_zero_iff''.2 ((mem_ball_zero_iff''.1 hx.1).trans (by linarith))
  obtain ⟨⟨Pz, hPz, hPze⟩, -⟩ := comp_add_mem_harmonicPolys hq z
  have ePz : (fun y => q (z + y)) = fun y => MvPolynomial.eval y Pz := funext hPze
  have hg := hgrow Pz hPz (r / 2) (5 * r) (by positivity) (by linarith)
  rw [← ePz, show 5 * r / (r / 2) = 10 by field_simp; ring, scalarRms_translate_ball,
    scalarRms_translate_ball] at hg
  have hrat : (5 * r) ^ d / (4 * r) ^ d = (5 / 4) ^ d := by
    rw [← div_pow]; congr 1; field_simp
  have hS0 : volume (ball z (r / 2)) ≠ 0 := volume_ball_ne_zero' z (by positivity)
  have hEt : volume (ball 0 r ∩ halfSpace e) ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_ball_ne_top' 0 r) (measure_mono inter_subset_left)
  have hint : IntegrableOn (fun x => q x ^ 2) (ball 0 r ∩ halfSpace e) :=
    (hq6.mono_measure (Measure.restrict_mono hE6 le_rfl)).integrable_sq
  have hE := (scalarRms_le_sqrt_volume_ratio_mul h3 hS0 hEt hint).trans
    (mul_le_mul_of_nonneg_right (sqrt_volume_ratio_le_four_pow hS0 (volume_ball_ne_top' z _)
      (volume_halfBall_le_ball_center e hr)) (scalarRms_nonneg _ _))
  calc scalarRms volume (ball 0 (4 * r)) q
      ≤ Real.sqrt ((5 * r) ^ d / (4 * r) ^ d) * scalarRms volume (ball z (5 * r)) q :=
        scalarRms_ball_le_of_subset (by positivity) h1
          (hq6.mono_measure (Measure.restrict_mono h2 le_rfl))
    _ ≤ Real.sqrt ((5 / 4) ^ d) * (Cg * 10 ^ k * scalarRms volume (ball z (r / 2)) q) := by
        rw [hrat]
        exact mul_le_mul_of_nonneg_left hg (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt ((5 / 4) ^ d) * (Cg * 10 ^ k * (4 ^ d *
          scalarRms volume (ball 0 r ∩ halfSpace e) q)) := by gcongr
    _ = _ := by ring

/-! ### The estimate at one scale -/

/-- **The data of (3.52) on `E_r`**: an `A`-harmonic polynomial `q` is smooth, its gradient is its
weak gradient, and by the Meyers estimate (3.14) for the constant field `A` (hypothesis `hMey`, the
form of `meyers_halfBall`) `q ∈ W^{1,2+δ}(B_{2r})` with
`‖∇q‖_{L̲^{2+δ}(B_{2r})} ≤ C_M (4r)⁻¹ ‖q‖_{L̲²(B_{4r})}`, as in `dirichletApprox_of_bound`. -/
theorem polyData (hd : 2 ≤ d) {δ CM : ℝ} (hδd : δ ≤ 1 / d) (hCM : 0 ≤ CM) (A : Mat d)
    (hMey : ∀ R : ℝ, 0 < R → ∀ (u : Vec d → ℝ) (g : Vec d → Vec d),
      MemLp u 2 (volume.restrict (ball 0 R)) →
      (∀ i, MemLp (fun x => g x i) 2 (volume.restrict (ball 0 R))) →
      HasWeakGradient (ball 0 R) u g →
      HasWeakDivergence (ball 0 R) (fun x => A.mulVec (g x)) (fun _ => 0) →
      PDE.eLpMeanNormOn (ball 0 (R / 2)) (ENNReal.ofReal (2 + δ))
          (fun x => euclideanNorm (g x)) ≤
        ENNReal.ofReal (CM * (R⁻¹ * scalarRms volume (ball 0 R)
          (fun x => u x - ⨍ y in ball 0 R, u y))))
    {k : ℕ} {q : Vec d → ℝ} (hq : q ∈ harmonicPolys A k) {r : ℝ} (hr : 0 < r) :
    ContDiff ℝ (⊤ : ℕ∞) q ∧
      IsW1p (ball 0 (2 * r)) (ENNReal.ofReal (2 + δ)) q (gradient q) ∧
      HasWeakDivergence (ball 0 (4 * r)) (fun x => A.mulVec (gradient q x)) (fun _ => 0) ∧
      PDE.eLpMeanNormOn (ball 0 (2 * r)) (ENNReal.ofReal (2 + δ))
          (fun x => euclideanNorm (gradient q x)) ≤
        ENNReal.ofReal (CM * ((4 * r)⁻¹ * scalarRms volume (ball 0 (4 * r)) q)) := by
  obtain ⟨⟨P, -, hPe⟩, hqh⟩ := hq
  have hsm : ContDiff ℝ (⊤ : ℕ∞) q := by
    rw [show q = fun x => MvPolynomial.eval x P from funext hPe]
    exact contDiff_eval_mvPolynomial P
  have h4 : (0 : ℝ) < 4 * r := by positivity
  set B : Set (Vec d) := ball 0 (4 * r) with hB
  obtain ⟨hqL2, gq, hgq, hqgrad, hqdiv⟩ := hqh (4 * r) h4
  have hgr : HasWeakGradient B q (gradient q) := hasWeakGradient_of_contDiff hsm
  have hae : ∀ᵐ x ∂(volume.restrict B), gq x = gradient q x :=
    (ae_restrict_iff' (measurableSet_ball' 0 _)).2
      (HasWeakGradient.ae_eq (isOpen_ball_vitali 0 _) hqgrad hgr)
  have hgL : ∀ i, MemLp (fun x => gradient q x i) 2 (volume.restrict B) := fun i =>
    (hgq i).ae_eq (hae.mono fun x hx => by rw [hx])
  have hdivg : HasWeakDivergence B (fun x => A.mulVec (gradient q x)) (fun _ => 0) :=
    hqdiv.congr_ae_restrict (isOpen_ball_vitali 0 _) (hae.mono fun x hx => by rw [hx])
  have hM := hMey (4 * r) h4 q (gradient q) hqL2 hgL hgr hdivg
  rw [show 4 * r / 2 = 2 * r by ring] at hM
  set S : Set (Vec d) := ball 0 (2 * r) with hS
  have hSB : S ⊆ B := fun x hx =>
    mem_ball_zero_iff''.2 ((mem_ball_zero_iff''.1 hx).trans (by linarith))
  have hμS : volume.restrict S ≤ volume.restrict B := Measure.restrict_mono hSB le_rfl
  have hS0 : volume S ≠ 0 := volume_ball_ne_zero' 0 (by positivity)
  have hgn : MemLp (fun x => euclideanNorm (gradient q x)) (ENNReal.ofReal (2 + δ))
      (volume.restrict S) :=
    memLp_of_eLpMeanNormOn_ne_top hS0 (volume_ball_ne_top' 0 _)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hM)
  have hgp : ∀ i, MemLp (fun x => gradient q x i) (ENNReal.ofReal (2 + δ))
      (volume.restrict S) := fun i =>
    hgn.of_le (((hgL i).mono_measure hμS).aestronglyMeasurable)
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (show 0 ≤ euclideanNorm (gradient q x) from Real.sqrt_nonneg _)]
        exact abs_coord_le_euclideanNorm _ i)
  have hup : MemLp q (ENNReal.ofReal (2 + δ)) (volume.restrict S) :=
    (memLp_two_add_inv_of_h1_ball hd (by positivity : (0 : ℝ) < 2 * r) (hqL2.mono_measure hμS)
      (fun i => (hgL i).mono_measure hμS) (HasWeakGradient.mono hSB hgr)).mono_exponent
      (ENNReal.ofReal_le_ofReal (by linarith))
  refine ⟨hsm, ⟨hup, memLp_pi_iff.2 hgp, hasWeakGradient_of_contDiff hsm⟩, hdivg,
    hM.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hosc : scalarRms volume B (fun x => q x - ⨍ y in B, q y) ≤ scalarRms volume B q := by
    refine (scalarRms_sub_setAverage_le_sub_const (volume_ball_ne_top' 0 _) hqL2 0).trans ?_
    simp only [sub_zero]
    exact le_rfl
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hosc (by positivity)) hCM

/-- The dilated flat cylinder `W = 4r V` lies between `E_r` and `B_{2r} ∩ H_e`. -/
theorem dilated_cylinder_props {e : Vec d} {V : Set (Vec d)}
    (hV1 : ball 0 (1 / 4) ∩ halfSpace e ⊆ V) (hV2 : V ⊆ ball 0 (1 / 2) ∩ halfSpace e)
    {r : ℝ} (hr : 0 < r) :
    ball 0 r ∩ halfSpace e ⊆ (4 * r) • V ∧ (4 * r) • V ⊆ ball 0 (2 * r) ∩ halfSpace e := by
  have hc : (0 : ℝ) < 4 * r := by positivity
  refine ⟨fun x hx => Set.mem_smul_set.2 ⟨(4 * r)⁻¹ • x, hV1 ⟨?_, ?_⟩,
    smul_inv_smul₀ hc.ne' x⟩, fun x hx => ?_⟩
  · rw [mem_ball_zero_iff'', euclideanNorm_smul, abs_of_pos (inv_pos.2 hc)]
    have h := mem_ball_zero_iff''.1 hx.1
    rw [inv_mul_lt_iff₀ hc]
    linarith
  · show 0 < dot ((4 * r)⁻¹ • x) e
    rw [dot_smul_left_e]
    exact mul_pos (inv_pos.2 hc) hx.2
  · obtain ⟨y, hy, rfl⟩ := Set.mem_smul_set.1 hx
    obtain ⟨hy1, hy2⟩ := hV2 hy
    refine ⟨mem_ball_zero_iff''.2 ?_, ?_⟩
    · rw [euclideanNorm_smul, abs_of_pos hc]
      have h := mem_ball_zero_iff''.1 hy1
      nlinarith
    · show 0 < dot ((4 * r) • y) e
      rw [dot_smul_left_e]
      exact mul_pos hc hy2

/-- **(3.52) on `E_r` at one scale**, for one coefficient field (the step of
`dirichletApprox_of_bound` on half balls): from the estimate of Theorem 2.18 on the flat cylinder
`V` (`exists_flatCylinder`) and the Meyers estimate for `A`, for `r ≥ 1` and `q ∈ Ā_k` with
`‖q‖_{L̲²(B_{4r})} ≤ C_p ‖q‖_{L̲²(E_r)}` there is a weak solution `u ∈ H¹(E_r)` of `-∇·(a∇u) = 0` in
`E_r` with `u = q` on `B_r ∩ ∂H_e` (the restriction of the solution of the Dirichlet problem on
`4rV ⊇ E_r` with the values of `q`) and
`‖u - q‖²_{L̲²(E_r)} ≤ C₁ (4^d 16^d C_M C_p ‖q‖_{L̲²(E_r)})² ((4r)^{-β(d-s')} + X (4r)^{-s'})`. -/
theorem dirichletApprox_halfBall (hd : 2 ≤ d) (hΛ : 1 ≤ Λ) {δ CM C₁ β s' X Cp : ℝ} (hδ : 0 < δ)
    (hδd : δ ≤ 1 / d) (hCM : 0 ≤ CM) (hC₁ : 0 ≤ C₁) (hCp : 0 ≤ Cp)
    (a : CoefficientField d Λ) (A : Mat d)
    (hMey : ∀ R : ℝ, 0 < R → ∀ (u : Vec d → ℝ) (g : Vec d → Vec d),
      MemLp u 2 (volume.restrict (ball 0 R)) →
      (∀ i, MemLp (fun x => g x i) 2 (volume.restrict (ball 0 R))) →
      HasWeakGradient (ball 0 R) u g →
      HasWeakDivergence (ball 0 R) (fun x => A.mulVec (g x)) (fun _ => 0) →
      PDE.eLpMeanNormOn (ball 0 (R / 2)) (ENNReal.ofReal (2 + δ))
          (fun x => euclideanNorm (g x)) ≤
        ENNReal.ofReal (CM * (R⁻¹ * scalarRms volume (ball 0 R)
          (fun x => u x - ⨍ y in ball 0 R, u y))))
    {e : Vec d} (he : euclideanNorm e = 1) {V : Set (Vec d)} (hVcl : InGraphClass 0 (1 / 4) V)
    (hV1 : ball 0 (1 / 4) ∩ halfSpace e ⊆ V) (hV2 : V ⊆ ball 0 (1 / 2) ∩ halfSpace e)
    (h218 : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ (f : Vec d → ℝ) (F : Vec d → Vec d), IsW1p V (ENNReal.ofReal (2 + δ)) f F →
      ∀ (uε u : Vec d → ℝ) (gε g : Vec d → Vec d),
        H01 V (fun x => uε x - f x) (fun x => gε x - F x) →
        HasWeakDivergence V (fun x => (a (ε⁻¹ • x)).mulVec (gε x)) (fun _ => 0) →
        H01 V (fun x => u x - f x) (fun x => g x - F x) →
        HasWeakDivergence V (fun x => A.mulVec (g x)) (fun _ => 0) →
        ENNReal.ofReal (scalarRms volume V (fun x => uε x - u x)) ^ 2 ≤
          ENNReal.ofReal C₁ * PDE.eLpMeanNormOn V (ENNReal.ofReal (2 + δ))
            (fun x => euclideanNorm (F x)) ^ 2 *
            ENNReal.ofReal (ε ^ (β * ((d : ℝ) - s')) + X * ε ^ s'))
    (hX0 : 0 ≤ X) {k : ℕ} {q : Vec d → ℝ} (hq : q ∈ harmonicPolys A k) {r : ℝ} (hr1 : 1 ≤ r)
    (hCpq : scalarRms volume (ball 0 (4 * r)) q ≤
      Cp * scalarRms volume (ball 0 r ∩ halfSpace e) q) :
    ∃ (u : Vec d → ℝ) (G : Vec d → Vec d), H1 (ball 0 r ∩ halfSpace e) u G ∧
      HasWeakDivergence (ball 0 r ∩ halfSpace e) (fun x => (a x).mulVec (G x)) (fun _ => 0) ∧
      VanishesOnFrontierWithin (ball 0 r) (halfSpace e) (fun x => u x - q x)
        (fun x => G x - gradient q x) ∧
      scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => u x - q x) ^ 2 ≤
        C₁ * (4 ^ d * (16 ^ d * CM * Cp) * scalarRms volume (ball 0 r ∩ halfSpace e) q) ^ 2 *
          ((1 / (4 * r)) ^ (β * ((d : ℝ) - s')) + X * (1 / (4 * r)) ^ s') := by
  have hr : 0 < r := by linarith
  set c : ℝ := 4 * r with hcdef
  have hc : 0 < c := by positivity
  set E : Set (Vec d) := ball 0 r ∩ halfSpace e with hEdef
  set W : Set (Vec d) := c • V with hWdef
  have hVo : IsOpen V := GraphCylinderGeometry.isOpen_of_inGraphClass hVcl
  have hVt : volume V ≠ ⊤ :=
    (GraphCylinderGeometry.isBounded_of_inGraphClass le_rfl (by norm_num) hVcl).measure_lt_top.ne
  have hWo : IsOpen W := hVo.smul₀ hc.ne'
  obtain ⟨hEW, hWsub⟩ := dilated_cylinder_props hV1 hV2 hr
  have hWB2 : W ⊆ ball 0 (2 * r) := fun x hx => (hWsub hx).1
  have hWB4 : W ⊆ ball 0 (4 * r) := fun x hx =>
    mem_ball_zero_iff''.2 ((mem_ball_zero_iff''.1 (hWB2 hx)).trans (by linarith))
  have hWb : Bornology.IsBounded W := (isBounded_ball 0 (2 * r)).subset hWB2
  obtain ⟨hsm, hW1p, hdiv4, hM⟩ := polyData hd hδd hCM A hMey hq hr
  have hWq : IsW1p W (ENNReal.ofReal (2 + δ)) q (gradient q) :=
    ⟨hW1p.1.mono_measure (Measure.restrict_mono hWB2 le_rfl),
      hW1p.2.1.mono_measure (Measure.restrict_mono hWB2 le_rfl), hasWeakGradient_of_contDiff hsm⟩
  obtain ⟨v, gv, hH1v, hdivv, h0, hb⟩ := dirichletApprox_dilated hΛ hδ a A hVo.measurableSet hVt
    h218 hc one_pos (by linarith) hWo hWb hWq (hdiv4.mono' hWB4)
  simp only [inv_one, one_smul] at hdivv
  refine ⟨v, gv, hH1v.mono hEW, hdivv.mono' hEW,
    vanishesOnFrontierWithin_of_sandwich hWo hWb hEW (fun x hx => (hWsub hx).2) h0, ?_⟩
  -- volumes
  have hE0 : volume E ≠ 0 := fun h => volume_ball_ne_zero' ((r / 2) • e) (by positivity : 0 < r / 2)
    (measure_mono_null (ball_center_subset_halfBall he hr) h)
  have hEt : volume E ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_ball_ne_top' 0 r) (measure_mono inter_subset_left)
  have hW0 : volume W ≠ 0 := fun h => hE0 (measure_mono_null hEW h)
  have hWt : volume W ≠ ⊤ := hWb.measure_lt_top.ne
  have h416 : ENNReal.ofReal (4 ^ d) ≤ ENNReal.ofReal (16 ^ d) :=
    ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by norm_num) (by norm_num) d)
  have hB2 := volume_ball_two_le_halfBall he hr
  have hvB : volume (ball (0 : Vec d) (2 * r)) ≤ ENNReal.ofReal (16 ^ d) * volume W :=
    hB2.trans (mul_le_mul' h416 (measure_mono hEW))
  have hvW : volume W ≤ ENNReal.ofReal (16 ^ d) * volume E :=
    (measure_mono hWB2).trans (hB2.trans (mul_le_mul' h416 le_rfl))
  -- the gradient term
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 + δ) := by
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hMW := eLpMeanNormOn_le_of_volume_le hWB2 hW0 (volume_ball_ne_top' 0 _)
    (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 16)) hvB hp1 (fun x => euclideanNorm (gradient q x))
  set ρE : ℝ := scalarRms volume E q with hρE
  set K0 : ℝ := 16 ^ d * CM * Cp with hK0
  have h4r : (0 : ℝ) ≤ (4 * r)⁻¹ := inv_nonneg.2 (by positivity)
  have hm0 : 0 ≤ CM * ((4 * r)⁻¹ * scalarRms volume (ball 0 (4 * r)) q) :=
    mul_nonneg hCM (mul_nonneg h4r (scalarRms_nonneg _ _))
  have hK0ρ : 0 ≤ K0 * ρE :=
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hCM) hCp) (scalarRms_nonneg _ _)
  have hcM : ENNReal.ofReal c * PDE.eLpMeanNormOn W (ENNReal.ofReal (2 + δ))
      (fun x => euclideanNorm (gradient q x)) ≤ ENNReal.ofReal (K0 * ρE) := by
    calc ENNReal.ofReal c * PDE.eLpMeanNormOn W (ENNReal.ofReal (2 + δ))
          (fun x => euclideanNorm (gradient q x))
        ≤ ENNReal.ofReal c * (ENNReal.ofReal (16 ^ d) *
            ENNReal.ofReal (CM * ((4 * r)⁻¹ * scalarRms volume (ball 0 (4 * r)) q))) := by
          gcongr
          exact hMW.trans (by gcongr)
      _ = ENNReal.ofReal (c * (16 ^ d *
            (CM * ((4 * r)⁻¹ * scalarRms volume (ball 0 (4 * r)) q)))) := by
          rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 16 ^ d), ← ENNReal.ofReal_mul hc.le]
      _ ≤ ENNReal.ofReal (K0 * ρE) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have e1 : c * (16 ^ d * (CM * ((4 * r)⁻¹ * scalarRms volume (ball 0 (4 * r)) q))) =
              16 ^ d * CM * scalarRms volume (ball 0 (4 * r)) q := by
            rw [hcdef]; field_simp
          rw [e1, hK0, mul_assoc (16 ^ d * CM) Cp]
          exact mul_le_mul_of_nonneg_left hCpq (mul_nonneg (by positivity) hCM)
  set ρ : ℝ := (1 / c) ^ (β * ((d : ℝ) - s')) + X * (1 / c) ^ s' with hρ
  have hρ0 : 0 ≤ ρ := add_nonneg (Real.rpow_nonneg (by positivity) _)
    (mul_nonneg hX0 (Real.rpow_nonneg (by positivity) _))
  have hb' : ENNReal.ofReal (scalarRms volume W (fun x => v x - q x)) ^ 2 ≤
      ENNReal.ofReal (C₁ * (K0 * ρE) ^ 2 * ρ) := by
    refine hb.trans ?_
    rw [ENNReal.ofReal_mul (mul_nonneg hC₁ (sq_nonneg _)), ENNReal.ofReal_mul hC₁,
      ENNReal.ofReal_pow hK0ρ]
    gcongr
  rw [← ENNReal.ofReal_pow (scalarRms_nonneg _ _)] at hb'
  have hbW := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hC₁ (sq_nonneg _)) hρ0)).1 hb'
  -- from `W` to `E_r`
  have hp2 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (2 + δ) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have : IsFiniteMeasure (volume.restrict W) := isFiniteMeasure_restrict.mpr hWt
  have hint : IntegrableOn (fun x => (v x - q x) ^ 2) W :=
    (hH1v.1.sub (hWq.1.mono_exponent hp2)).integrable_sq
  have hS : scalarRms volume E (fun x => v x - q x) ≤
      4 ^ d * scalarRms volume W (fun x => v x - q x) :=
    (scalarRms_le_sqrt_volume_ratio_mul hEW hE0 hWt hint).trans
      (mul_le_mul_of_nonneg_right (sqrt_volume_ratio_le_four_pow hE0 hEt hvW)
        (scalarRms_nonneg _ _))
  calc scalarRms volume E (fun x => v x - q x) ^ 2
      ≤ (4 ^ d * scalarRms volume W (fun x => v x - q x)) ^ 2 :=
        pow_le_pow_left₀ (scalarRms_nonneg _ _) hS 2
    _ = (4 ^ d) ^ 2 * scalarRms volume W (fun x => v x - q x) ^ 2 := by ring
    _ ≤ (4 ^ d) ^ 2 * (C₁ * (K0 * ρE) ^ 2 * ρ) := by gcongr
    _ = C₁ * (4 ^ d * K0 * ρE) ^ 2 * ρ := by ring

/-! ### (3.52) on half balls above a random scale -/

/-- The rate of (3.52) on `E_r`: from `‖u - q‖² ≤ C₁ (K ρ)² ρ'` and `ρ' ≤ 2 F²`,
`‖u - q‖ ≤ √(2C₁) K F ρ`. -/
theorem rate_of_sq {x C₁ K ρ ρ' F : ℝ} (hx : 0 ≤ x) (hC₁ : 0 ≤ C₁) (hK : 0 ≤ K) (hρ : 0 ≤ ρ)
    (hF : 0 ≤ F) (h : x ^ 2 ≤ C₁ * (K * ρ) ^ 2 * ρ') (h' : ρ' ≤ 2 * F ^ 2) :
    x ≤ Real.sqrt (2 * C₁) * K * F * ρ := by
  have hsq : x ^ 2 ≤ (Real.sqrt (2 * C₁) * K * F * ρ) ^ 2 := by
    refine h.trans ?_
    have e : (Real.sqrt (2 * C₁) * K * F * ρ) ^ 2 = C₁ * (K * ρ) ^ 2 * (2 * F ^ 2) := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left h' (mul_nonneg hC₁ (sq_nonneg _))
  exact (pow_le_pow_iff_left₀ hx (by positivity) two_ne_zero).1 hsq

/-- **(3.52) on half balls, with the exponent of (3.44)**, for `d ≥ 2` and `Λ > 1`: there is
`α(d, Λ) > 0` such that, for every `s ∈ (0, d)`, there are constants `C_k(s, d, Λ)` and
`C_X(s, d, Λ)` and, for every law satisfying (0.10)–(0.11), a random scale `X ≥ 1` with
`X ≤ O_s(C_X)` such that, for almost every coefficient field, every unit vector `e`, every `k`,
every `r ≥ X` and every `q ∈ Ā_k`, there is a weak solution `u ∈ H¹(E_r)` of `-∇·(a∇u) = 0` in
`E_r = B_r ∩ H_e` with `u = q` on `B_r ∩ ∂H_e` and
`‖u - q‖_{L̲²(E_r)} ≤ C_k r^{-α(d-s)} ‖q‖_{L̲²(E_r)}`. The exponent, the constants and the scale do
not depend on `e`.

Filled gap (G7, AKM 6054-6067 and 7962-7966): the print uses (3.52) (Step 1 of the proof of (3.46),
"Theorem 2.18 applied to `u_m(r_m ·)`") on balls; the half-space version needed by Exercise 3.39 is
not printed. It is proved by the same steps as `dirichletApproximation`/`equation_3_52_exponent`
(Meyers for `ā`, the Dirichlet problem with the values of `q`, Theorem 2.18 after the dilation, the
growth of polynomials), with two changes forced by the half ball:
* Theorem 2.18 is applied on the flat cylinder `V ∈ G_0` of `exists_flatCylinder` (the rotated
  cylinder `{|(Qx)'| < 1/4, 0 < x·e < 1/4}`, `B_{1/4} ∩ H_e ⊆ V ⊆ B_{1/2} ∩ H_e`), through
  `Theorem218ClassStatement` (filled gap L331-unif), so that `β(δ, d, Λ)` and the random variable
  are chosen before `e`; `theorem_2_18` on `E_{1/2}` itself would give `β(δ, E_{1/2}, d, Λ)` after
  the domain (erratum E-1.62-delta0), hence depending on `e`. The Dirichlet solution on
  `4rV ⊇ E_r` is restricted to `E_r`; it has the values of `q` on `B_r ∩ ∂H_e`
  (`vanishesOnFrontierWithin_of_sandwich`).
* `‖q‖_{L̲²(B_{4r})} ≤ C(k, d) ‖q‖_{L̲²(E_r)}` (`scalarRms_ball_le_halfBall`), from (3.27) on the
  ball `B_{r/2}((r/2)e) ⊆ E_r`. -/
theorem equation_3_52_halfSpace_exponent (hd : 2 ≤ d) (hΛ : 1 < Λ) :
    ∃ α : ℝ, 0 < α ∧ ∀ s : ℝ, 0 < s → s < d →
      ∃ (C : ℕ → ℝ) (CX : ℝ), 0 < CX ∧ (∀ k, 0 ≤ C k) ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∃ X : CoefficientField d Λ → ℝ, OsBound P X s CX ∧ (∀ a, 1 ≤ X a) ∧ ∀ᵐ a ∂P,
        ∀ e : Vec d, euclideanNorm e = 1 → ∀ (k : ℕ) (r : ℝ), X a ≤ r →
        ∀ q ∈ harmonicPolys (homogenizedMatrix P) k,
          ∃ (u : Vec d → ℝ) (G : Vec d → Vec d), H1 (ball 0 r ∩ halfSpace e) u G ∧
            HasWeakDivergence (ball 0 r ∩ halfSpace e) (fun x => (a x).mulVec (G x))
              (fun _ => 0) ∧
            VanishesOnFrontierWithin (ball 0 r) (halfSpace e) (fun x => u x - q x)
              (fun x => G x - gradient q x) ∧
            scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => u x - q x) ≤
              C k * r ^ (-(α * ((d : ℝ) - s))) *
                scalarRms volume (ball 0 r ∩ halfSpace e) q := by
  have hΛ0 : 0 ≤ Λ := by linarith
  obtain ⟨δM, CM, hδM, hCM, hMey⟩ := meyers_halfBall hd hΛ.le
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = min δM (1 / d) := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδdef]; exact lt_min hδM (by positivity)
  have hδd : δ ≤ 1 / d := by rw [hδdef]; exact min_le_right _ _
  have hδδ : δ ≤ δM := by rw [hδdef]; exact min_le_left _ _
  have hMey' : ∀ (a : CoefficientField d Λ) (R : ℝ), 0 < R → ∀ (u : Vec d → ℝ)
      (g : Vec d → Vec d), MemLp u 2 (volume.restrict (ball 0 R)) →
      (∀ i, MemLp (fun x => g x i) 2 (volume.restrict (ball 0 R))) →
      HasWeakGradient (ball 0 R) u g →
      HasWeakDivergence (ball 0 R) (fun x => (a x).mulVec (g x)) (fun _ => 0) →
      PDE.eLpMeanNormOn (ball 0 (R / 2)) (ENNReal.ofReal (2 + δ))
          (fun x => euclideanNorm (g x)) ≤
        ENNReal.ofReal (CM * (R⁻¹ * scalarRms volume (ball 0 R)
          (fun x => u x - ⨍ y in ball 0 R, u y))) := fun a R hR u g hu hg hug hdiv => by
    refine le_trans ?_ (hMey R hR a u g hu hg hug hdiv)
    have : IsProbabilityMeasure (PDE.normalizedVolumeOn (ball (0 : Vec d) (R / 2))) :=
      PDE.isProbabilityMeasure_normalizedVolumeOn_of_pos_of_lt_top
        (pos_iff_ne_zero.2 (volume_ball_ne_zero' 0 (by positivity)))
        (lt_top_iff_ne_top.2 (volume_ball_ne_top' 0 _))
    exact eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal (by linarith))
  obtain ⟨β, hβ, h218⟩ := theorem218ClassStatement_holds d Λ 0 (1 / 4) δ hd hΛ le_rfl
    (by norm_num) (by norm_num) hδ
  refine ⟨min β 1 / 4, by positivity, fun s hs hsd => ?_⟩
  obtain ⟨C₁, hC₁, h1⟩ := h218 ((s + d) / 2) (by linarith) (by linarith)
  choose Cp hCp hpoly using fun k : ℕ => scalarRms_ball_le_halfBall (d := d) k
  obtain ⟨CX, hCX⟩ : ∃ CX : ℝ,
      CX = (2 : ℝ) ^ s⁻¹ * max (C₁ ^ (1 / s)) (1 / Real.log 2 ^ s⁻¹) := ⟨_, rfl⟩
  have hCX0 : 0 ≤ CX := by rw [hCX]; positivity
  refine ⟨fun k => Real.sqrt (2 * C₁) * (4 ^ d * (16 ^ d * CM * Cp k)), CX + 1, by linarith,
    fun k => mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by positivity)
      (mul_nonneg (mul_nonneg (by positivity) hCM) (hCp k))), fun P hP => ?_⟩
  have : IsProbabilityMeasure P := hP.1
  obtain ⟨X₁, hX₁, hX₁0, hae⟩ := h1 P hP
  refine ⟨fun a => max (X₁ a ^ (1 / s)) 1, ?_, fun a => le_max_right _ _, ?_⟩
  · have h1' := hX₁.rpow hX₁0 (one_div_pos.2 hs)
    rw [one_div_one_div] at h1'
    have h2 := osBound_of_le_const (P := P) (X := fun _ => (1 : ℝ)) measurable_const hs one_pos
      (Eventually.of_forall fun _ => le_rfl)
    refine (osBound_max h1' h2).mono_scale ?_
    rw [← hCX]
    linarith
  filter_upwards [hae] with a ha
  intro e he k r hr q hq
  have hr1 : 1 ≤ r := (le_max_right _ _).trans hr
  have hr0 : 0 < r := by linarith
  have hXR : X₁ a ≤ r ^ s := by
    have h := (le_max_left _ _).trans hr
    have e : X₁ a = (X₁ a ^ (1 / s)) ^ s := by
      rw [← Real.rpow_mul (hX₁0 a), one_div_mul_cancel hs.ne', Real.rpow_one]
    rw [e]
    exact Real.rpow_le_rpow (Real.rpow_nonneg (hX₁0 a) _) h hs.le
  obtain ⟨V, hVcl, hV0, hV1, hV2⟩ := exists_flatCylinder hd he
  have hb := fun ε hε hε1 f F hW uε u' gε g' h₁ h₂ h₃ h₄ =>
    (le_self_add.trans (le_self_add.trans le_self_add)).trans
      (ha V hVcl hV0 ε hε hε1 f F hW uε u' gε g' h₁ h₂ h₃ h₄)
  obtain ⟨u, G, h1u, h2u, h3u, h4u⟩ := dirichletApprox_halfBall hd hΛ.le hδ hδd hCM hC₁.le
    (hCp k) a (homogenizedMatrix P) (hMey' (constantCoefficientField (homogenizedMatrix P)
      (homogenizedMatrix_transpose hP hΛ0) (euclideanSq_le_dot_homogenizedMatrix hP hΛ0)
      (fun ξ => (homogenizedMatrix_dot_bounds hP hΛ0 ξ).2))) he hVcl hV1 hV2 hb (hX₁0 a) hq hr1
    (hpoly k _ e he q hq r hr0)
  refine ⟨u, G, h1u, h2u, h3u, ?_⟩
  have hrate := lemma331_rate hβ hs hsd hr1 hXR (by positivity : (0 : ℝ) ≤ 1 / (4 * r))
    (by rw [one_div]; exact inv_anti₀ hr0 (by linarith))
  have h := rate_of_sq (scalarRms_nonneg _ _) hC₁.le
    (mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (by positivity) hCM) (hCp k)))
    (scalarRms_nonneg _ _) (Real.rpow_nonneg hr0.le _) h4u hrate
  calc _ ≤ _ := h
    _ = _ := by ring

/-- **(3.52) on half balls**, for `d ≥ 2`, `Λ > 1` and `s ∈ (0, d)` (the form of `equation_3_52`):
above a random scale `X ≤ O_s(C)`, for almost every coefficient field, every unit vector `e`, every
`k`, every `r ≥ X` and every `q ∈ Ā_k`, there is a weak solution `u ∈ H¹(E_r)` of `-∇·(a∇u) = 0` in
`E_r` with `u = q` on `B_r ∩ ∂H_e` and `‖u - q‖_{L̲²(E_r)} ≤ C_k r^{-γ} ‖q‖_{L̲²(E_r)}`,
`γ = α(d - s)`. Filled gap (G7): see `equation_3_52_halfSpace_exponent`. -/
theorem equation_3_52_halfSpace (hd : 2 ≤ d) (hΛ : 1 < Λ) {s : ℝ} (hs : 0 < s) (hsd : s < d) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ (C : ℕ → ℝ) (CX : ℝ), 0 < CX ∧ (∀ k, 0 ≤ C k) ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∃ X : CoefficientField d Λ → ℝ, OsBound P X s CX ∧ (∀ a, 1 ≤ X a) ∧ ∀ᵐ a ∂P,
        ∀ e : Vec d, euclideanNorm e = 1 → ∀ (k : ℕ) (r : ℝ), X a ≤ r →
        ∀ q ∈ harmonicPolys (homogenizedMatrix P) k,
          ∃ (u : Vec d → ℝ) (G : Vec d → Vec d), H1 (ball 0 r ∩ halfSpace e) u G ∧
            HasWeakDivergence (ball 0 r ∩ halfSpace e) (fun x => (a x).mulVec (G x))
              (fun _ => 0) ∧
            VanishesOnFrontierWithin (ball 0 r) (halfSpace e) (fun x => u x - q x)
              (fun x => G x - gradient q x) ∧
            scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => u x - q x) ≤
              C k * r ^ (-γ) * scalarRms volume (ball 0 r ∩ halfSpace e) q := by
  obtain ⟨α, hα, h⟩ := equation_3_52_halfSpace_exponent hd hΛ
  exact ⟨α * ((d : ℝ) - s), mul_pos hα (by linarith), h s hs hsd⟩

end HalfSpace352

end QSH
