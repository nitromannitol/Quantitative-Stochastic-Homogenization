import QuantitativeStochasticHomogenization.Ch03.Sec05.Lemma331HalfSpaceSmall

/-!
# Lemma 3.31 at the half space

Armstrong–Kuusi–Mourrat Section 3.5, Lemma 3.31 (3.134)-(3.136) (AKM 7650-7688) at `U = H_e`:
`lemma_3_31_half_space : lemma_3_31_half_space_statement` (statement approved in the qa-358
batch, Theorem338Statements.lean; needed by Exercise 3.39).

`lemma331HalfSpaceSmall` gives the conclusion for `εR ≤ T(e)`. Filled gap (the half space is
invariant under `x ↦ λx`, `λ > 0`): for `εR > T`, put `λ = εR/T` and rescale
`u_λ(y) = λ⁻¹ u(λy)`, `G_λ(y) = G(λy)`, `g_λ(y) = λ⁻¹ g(λy)`; they solve the equation with the
coefficients `a((ε/λ)⁻¹ y)` in `B_{εR/λ} ∩ H_e`, with `u_λ = g_λ` on `B_{εR/λ} ∩ ∂H_e`, and
`(ε/λ) R = T`. The random scale `X` and `R` are unchanged. The `ā`-harmonic `ū_λ` given by the
small-scale result gives `ū(x) = λ ū_λ(x/λ)`; every term of (3.136) is multiplied by `λ⁻¹` under
the rescaling (`‖u_λ − ū_λ‖_{L̲²(B_{εR/2λ} ∩ H_e)} = λ⁻¹‖u − ū‖_{L̲²(B_{εR/2} ∩ H_e)}`,
`‖u_λ − g_λ(0)‖ = λ⁻¹‖u − g(0)‖`, `(εR/λ) sup|∇g_λ| = λ⁻¹ εR sup|∇g|`).
-/

open MeasureTheory Filter Set
open scoped Matrix
open scoped ENNReal NNReal Pointwise

noncomputable section

namespace QSH

namespace HalfSpaceL331

open Lemma331MeyersDomain

variable {d : ℕ}

/-- `{y | c y ∈ B_r ∩ H_e} = B_{r'} ∩ H_e` for `c r' = r`, `c > 0`. -/
theorem preimage_smul_ball_inter {e : Vec d} {c r r' : ℝ} (hc : 0 < c) (hr : c * r' = r) :
    {y : Vec d | c • y ∈ ball 0 r ∩ halfSpace e} = ball 0 r' ∩ halfSpace e := by
  ext y
  change c • y ∈ ball 0 r ∩ halfSpace e ↔ y ∈ ball 0 r' ∩ halfSpace e
  have h := smul_mem_ball_iff hc (y := y) (z := 0) (r := r')
  rw [smul_zero, hr] at h
  rw [mem_inter_iff, mem_inter_iff, smul_mem_halfSpace_iff hc, h]

theorem smul_ball_inter {e : Vec d} {c r r' : ℝ} (hc : 0 < c) (hr : c * r' = r) :
    c • (ball (0 : Vec d) r' ∩ halfSpace e) = ball 0 r ∩ halfSpace e := by
  rw [← preimage_smul_ball_inter (e := e) hc hr, smul_preimage_smul hc]

theorem H1_smul {e : Vec d} {c r r' : ℝ} (hc : 0 < c) (hr : c * r' = r) {u : Vec d → ℝ}
    {G : Vec d → Vec d} (h : H1 (ball 0 r ∩ halfSpace e) u G) :
    H1 (ball 0 r' ∩ halfSpace e) (fun y => c⁻¹ * u (c • y)) (fun y => G (c • y)) := by
  have h' := H1.comp_smul_left hc h
  rwa [preimage_smul_ball_inter hc hr] at h'

theorem divergence_smul {e : Vec d} {c r r' : ℝ} (hc : 0 < c) (hr : c * r' = r)
    {X : Vec d → Vec d} (h : HasWeakDivergence (ball 0 r ∩ halfSpace e) X (fun _ => 0)) :
    HasWeakDivergence (ball 0 r' ∩ halfSpace e) (fun y => X (c • y)) (fun _ => 0) := by
  have h' := hasWeakDivergence_preimage_smul hc h
  rw [preimage_smul_ball_inter hc hr] at h'
  simpa only [mul_zero] using h'

theorem vanishes_smul (hd : 0 < d) {e : Vec d} {c r r' : ℝ} (hc : 0 < c) (hr : c * r' = r)
    {f : Vec d → ℝ} {F : Vec d → Vec d}
    (h : VanishesOnFrontierWithin (ball 0 r) (halfSpace e) f F) :
    VanishesOnFrontierWithin (ball 0 r') (halfSpace e) (fun y => c⁻¹ * f (c • y))
      (fun y => F (c • y)) := by
  unfold VanishesOnFrontierWithin at h ⊢
  have hmap : ∀ y ∈ ball (0 : Vec d) r', c • y + 0 ∈ ball 0 r := fun y hy => by
    have h1 := (smul_mem_ball_iff hc (y := y) (z := 0) (r := r')).2 hy
    rwa [smul_zero, hr, ← add_zero (c • y)] at h1
  have hsub : ball (0 : Vec d) r' ⊆ {y | c • y ∈ ball 0 r} := fun y hy => by
    have h1 := hmap y hy
    rwa [add_zero] at h1
  have hw := hasWeakGradientOn_comp_smul_add hc 0 hmap h
  simp only [add_zero] at hw
  have hw' := hasWeakGradient_of_hasWeakGradientOn' hw
    (((LocallyIntegrableOn.comp_smul_preimage hc (h ⟨0, hd⟩).1).mono_set hsub).smul c⁻¹)
    fun i => (LocallyIntegrableOn.comp_smul_preimage hc (h i).2.1).mono_set hsub
  have e1 : (fun x => c⁻¹ * (halfSpace e).indicator f (c • x)) =
      (halfSpace e).indicator (fun y => c⁻¹ * f (c • y)) := funext fun x => by
    by_cases hx : x ∈ halfSpace e
    · rw [indicator_of_mem hx, indicator_of_mem ((smul_mem_halfSpace_iff hc).2 hx)]
    · rw [indicator_of_notMem hx,
        indicator_of_notMem fun h => hx ((smul_mem_halfSpace_iff hc).1 h), mul_zero]
  have e2 : (fun x => (halfSpace e).indicator F (c • x)) =
      (halfSpace e).indicator (fun y => F (c • y)) := funext fun x => by
    by_cases hx : x ∈ halfSpace e
    · rw [indicator_of_mem hx, indicator_of_mem ((smul_mem_halfSpace_iff hc).2 hx)]
    · rw [indicator_of_notMem hx,
        indicator_of_notMem fun h => hx ((smul_mem_halfSpace_iff hc).1 h)]
  rwa [e1, e2] at hw'

theorem scalarRms_smul {e : Vec d} {c r r' : ℝ} (hc : 0 < c) (hr : c * r' = r)
    (h : Vec d → ℝ) :
    scalarRms volume (ball 0 r' ∩ halfSpace e) (fun y => c⁻¹ * h (c • y)) =
      c⁻¹ * scalarRms volume (ball 0 r ∩ halfSpace e) h := by
  rw [TwoScale.scalarRms_const_mul, TwoScale.scalarRms_comp_smul hc, smul_ball_inter hc hr,
    abs_of_pos (inv_pos.2 hc)]

theorem gradient_smul_comp {c : ℝ} (hc : c ≠ 0) {g : Vec d → ℝ} (hg : Differentiable ℝ g)
    (y : Vec d) : gradient (fun y => c⁻¹ * g (c • y)) y = gradient g (c • y) := by
  have h1 : HasFDerivAt (fun y => c⁻¹ * g (c • y))
      (c⁻¹ • ((fderiv ℝ g (c • y)).comp (c • ContinuousLinearMap.id ℝ (Vec d)))) y :=
    ((hg (c • y)).hasFDerivAt.comp y ((hasFDerivAt_id y).const_smul c)).const_mul c⁻¹
  funext i
  simp only [gradient, coordinateDerivative, h1.fderiv, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
  field_simp

theorem iSup_gradient_smul {e : Vec d} (he : euclideanNorm e = 1) {c r r' : ℝ} (hc : 0 < c)
    (hr : c * r' = r) {g : Vec d → ℝ} (hg : Differentiable ℝ g) :
    (⨆ y ∈ ball (0 : Vec d) r' ∩ frontier (halfSpace e),
        ENNReal.ofReal (euclideanNorm (gradient (fun y => c⁻¹ * g (c • y)) y))) =
      ⨆ x ∈ ball (0 : Vec d) r ∩ frontier (halfSpace e),
        ENNReal.ofReal (euclideanNorm (gradient g x)) := by
  simp_rw [gradient_smul_comp hc.ne' hg]
  have hb : ∀ y : Vec d, c • y ∈ ball 0 r ↔ y ∈ ball 0 r' := fun y => by
    have h := smul_mem_ball_iff hc (y := y) (z := 0) (r := r')
    rwa [smul_zero, hr] at h
  refine le_antisymm (iSup₂_le fun y hy => le_iSup₂_of_le (c • y)
    ⟨(hb y).2 hy.1, (smul_mem_frontier_halfSpace_iff he hc).2 hy.2⟩ le_rfl)
    (iSup₂_le fun x hx => le_iSup₂_of_le (c⁻¹ • x) ⟨(hb _).1 ?_, ?_⟩ ?_)
  · rw [smul_inv_smul₀ hc.ne']; exact hx.1
  · rw [← smul_mem_frontier_halfSpace_iff he hc, smul_inv_smul₀ hc.ne']; exact hx.2
  · rw [smul_inv_smul₀ hc.ne']

end HalfSpaceL331

open HalfSpaceL331 in
/-- **Lemma 3.31 at the half space** (3.134)-(3.136) at `U = H_e`
(`lemma_3_31_half_space_statement`, AKM 7650-7688): the printed proof (as in the library's
`lemma_3_31_of_class`) at the scales `εR ≤ T(e)` (`lemma331HalfSpaceSmall`), and every scale by
the dilation `x ↦ λx`, `λ = max 1 (εR/T)`, which preserves `H_e` and `R` and maps `a(·/ε)` to
`a(·/(ε/λ))`.

Filled gap (AKM 7650-7688 at `U = H_e`): the boundary Meyers estimate of the printed proof with
constants independent of `e` (`halfSpaceMeyers`) and the scaling step (module docstring). -/
theorem lemma_3_31_half_space : lemma_3_31_half_space_statement := by
  intro d Λ hd hΛ
  have hd0 : 0 < d := by omega
  obtain ⟨α, hα, hS⟩ := lemma331HalfSpaceSmall d Λ hd hΛ
  refine ⟨α, hα, fun s hs hsd => ?_⟩
  obtain ⟨C, hC, hSe⟩ := hS s hs hsd
  refine ⟨C, hC, fun e he P hP => ?_⟩
  obtain ⟨T, hT, hSP⟩ := hSe e he
  obtain ⟨X, hX, hX1, hae⟩ := hSP P hP
  refine ⟨X, hX, hX1, ?_⟩
  filter_upwards [hae] with a ha
  intro ε hε hε1 R hR g hg u G hH1 hdiv hvan
  have hR0 : 0 < R := lt_of_lt_of_le one_pos ((hX1 a).trans hR)
  -- the dilation `λ = max 1 (εR/T)` and `ε' = ε/λ`, so that `ε' R ≤ T`
  set c : ℝ := max 1 (ε * R / T) with hcdef
  have hc0 : 0 < c := lt_of_lt_of_le one_pos (le_max_left _ _)
  set ε' : ℝ := ε / c with hε'def
  have hε' : 0 < ε' := div_pos hε hc0
  have hε'1 : ε' < 1 := (div_le_self hε.le (le_max_left _ _)).trans_lt hε1
  have hε'T : ε' * R ≤ T := by
    rw [hε'def, div_mul_eq_mul_div, div_le_iff₀ hc0]
    calc ε * R = T * (ε * R / T) := by field_simp
      _ ≤ T * c := mul_le_mul_of_nonneg_left (le_max_right _ _) hT.le
  have hr1 : c * (ε' * R) = ε * R := by rw [hε'def]; field_simp
  have hr2 : c * (ε' * R / 2) = ε * R / 2 := by rw [hε'def]; field_simp
  have hr1' : c⁻¹ * (ε * R) = ε' * R := by rw [hε'def]; field_simp
  have hr2' : c⁻¹ * (ε * R / 2) = ε' * R / 2 := by rw [hε'def]; field_simp
  -- the rescaled problem
  set g' : Vec d → ℝ := fun y => c⁻¹ * g (c • y) with hg'def
  have hg' : ContDiff ℝ 1 g' := contDiff_const.mul (hg.comp (contDiff_const_smul c))
  have hgrad : ∀ y, gradient g' y = gradient g (c • y) :=
    gradient_smul_comp hc0.ne' (hg.differentiable one_ne_zero)
  have hH1' := H1_smul hc0 hr1 hH1
  have hdiv' : HasWeakDivergence (ball 0 (ε' * R) ∩ halfSpace e)
      (fun y => (a.field (ε'⁻¹ • y)).mulVec (G (c • y))) (fun _ => 0) := by
    have h := divergence_smul hc0 hr1 hdiv
    have e1 : ∀ y : Vec d, ε⁻¹ • c • y = ε'⁻¹ • y := fun y => by
      rw [smul_smul, hε'def, inv_div, div_eq_inv_mul]
    simp only [e1] at h
    exact h
  have hvan' : VanishesOnFrontierWithin (ball 0 (ε' * R)) (halfSpace e)
      (fun y => c⁻¹ * u (c • y) - g' y) (fun y => G (c • y) - gradient g' y) := by
    have h := vanishes_smul hd0 hc0 hr1 hvan
    have e1 : (fun y => c⁻¹ * (u (c • y) - g (c • y))) = fun y => c⁻¹ * u (c • y) - g' y :=
      funext fun y => by rw [hg'def]; ring
    have e2 : (fun y => G (c • y) - gradient g (c • y)) = fun y => G (c • y) - gradient g' y :=
      funext fun y => by rw [hgrad]
    rw [← e1, ← e2]
    exact h
  obtain ⟨ub, Gb, h1, h2, h3, h4⟩ := ha ε' hε' hε'1 R hR hε'T g' hg' _ _ hH1' hdiv' hvan'
  -- back to the original scale: `ū(x) = λ ū_λ(x/λ)`
  refine ⟨fun x => c * ub (c⁻¹ • x), fun x => Gb (c⁻¹ • x), ?_, ?_, ?_, ?_⟩
  · have h := H1_smul (inv_pos.2 hc0) hr2' h1
    simpa only [inv_inv] using h
  · exact divergence_smul (inv_pos.2 hc0) hr2' h2
  · have h := vanishes_smul hd0 (inv_pos.2 hc0) hr2' h3
    have e1 : (fun x => c⁻¹⁻¹ * (ub (c⁻¹ • x) - c⁻¹ * u (c • c⁻¹ • x))) =
        fun x => c * ub (c⁻¹ • x) - u x := funext fun x => by
      rw [smul_inv_smul₀ hc0.ne', inv_inv]; field_simp
    have e2 : (fun x => Gb (c⁻¹ • x) - G (c • c⁻¹ • x)) = fun x => Gb (c⁻¹ • x) - G x :=
      funext fun x => by rw [smul_inv_smul₀ hc0.ne']
    rw [← e1, ← e2]
    exact h
  -- the estimate: every term is multiplied by `λ⁻¹`
  have hL : scalarRms volume (ball 0 (ε' * R / 2) ∩ halfSpace e)
      (fun x => c⁻¹ * u (c • x) - ub x) = c⁻¹ * scalarRms volume
        (ball 0 (ε * R / 2) ∩ halfSpace e) (fun x => u x - c * ub (c⁻¹ • x)) := by
    rw [← scalarRms_smul hc0 hr2 (fun x => u x - c * ub (c⁻¹ • x))]
    congr 1
    funext y
    rw [inv_smul_smul₀ hc0.ne']
    field_simp
  have hRr : scalarRms volume (ball 0 (ε' * R) ∩ halfSpace e)
      (fun x => c⁻¹ * u (c • x) - g' 0) = c⁻¹ * scalarRms volume
        (ball 0 (ε * R) ∩ halfSpace e) (fun x => u x - g 0) := by
    rw [← scalarRms_smul hc0 hr1 (fun x => u x - g 0)]
    congr 1
    funext y
    show c⁻¹ * u (c • y) - c⁻¹ * g (c • 0) = c⁻¹ * (u (c • y) - g 0)
    rw [smul_zero]
    ring
  rw [hL, hRr, iSup_gradient_smul he hc0 hr1 (hg.differentiable one_ne_zero), ← hr1',
    ENNReal.ofReal_mul (inv_nonneg.2 hc0.le), ENNReal.ofReal_mul (inv_nonneg.2 hc0.le),
    ENNReal.ofReal_mul (inv_nonneg.2 hc0.le)] at h4
  have hc' : ENNReal.ofReal c⁻¹ ≠ 0 := (ENNReal.ofReal_pos.2 (inv_pos.2 hc0)).ne'
  refine (ENNReal.mul_le_mul_iff_right hc' ENNReal.ofReal_ne_top).1 (h4.trans (le_of_eq ?_))
  ring

end QSH
