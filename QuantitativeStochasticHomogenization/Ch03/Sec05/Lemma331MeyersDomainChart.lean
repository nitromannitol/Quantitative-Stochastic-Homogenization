import QuantitativeStochasticHomogenization.Ch03.Sec05.BoundaryStarShaped

/-!
# Lemma 3.31: small boundary balls minus a `C¹` domain are star-shaped with respect to a ball

Filled gap (L331-unif), Armstrong–Kuusi–Mourrat Section 3.5, Lemma 3.31 (AKM 7650-7688), piece
`g4` of the boundary Meyers estimate (`BoundaryMeyersStatement`): the exterior half of the
boundary density of `B_t ∩ U`.

`exists_starShaped_ball_inter` (`BoundaryStarShaped.lean`) shows that `B_ρ ∩ U` is star-shaped
with respect to a ball of radius `ρ/8`. The same chart function `F(y) = (Qy)_i - ψ((Qy)')`, with
`U ∩ N = {F > 0}`, `F(0) = 0` and `|∇F - m| ≤ |m|/16` on `B_ρ`, gives the same for `-F` and `-m`:
with `p = -(ρ / 2|m|) m`, `B_{ρ/8}(p) ⊆ B_ρ \ U` and `[w, y] ⊆ B_ρ \ U` for `w ∈ B_{ρ/8}(p)`,
`y ∈ B_ρ \ U` (`exists_starShaped_ball_diff`).
-/

open Set Filter Topology
open scoped RealInnerProductSpace Matrix

noncomputable section

namespace QSH

open BoundaryStarShaped

variable {d : ℕ}

/-- Filled gap (L331-unif): **`-F` is approximated by `-m`** when `F` is approximated by `m`. -/
theorem BoundaryStarShaped.IsLinearApprox.neg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {F : E → ℝ} {m : E} {η ρ : ℝ} (h : IsLinearApprox F m η ρ) :
    IsLinearApprox (fun v => -F v) (-m) η ρ := by
  refine ⟨by simp [h.1], fun x hx y hy => ?_⟩
  have := h.2 x hx y hy
  rw [inner_neg_left, inner_neg_left]
  rwa [show -F x - -⟪m, x⟫ - (-F y - -⟪m, y⟫) = -((F x - ⟪m, x⟫) - (F y - ⟪m, y⟫)) by ring,
    abs_neg]

/-- Filled gap (L331-unif): **small boundary balls minus a `C^{1,γ}` domain are star-shaped with
respect to a ball.** Let `U` be a `C^{1,γ}` domain with `0 ∈ ∂U`. There is `ρ₀ > 0` such that
for every `ρ ∈ (0, ρ₀]` there is a point `p` with `B_{ρ/8}(p) ⊆ B_ρ \ U` and
`[w, y] ⊆ B_ρ \ U` for all `w ∈ B_{ρ/8}(p)` and `y ∈ B_ρ \ U`. The chart part of the proof is
that of `exists_starShaped_ball_inter`. -/
theorem exists_starShaped_ball_diff {U : Set (Vec d)} {γ : NNReal}
    (hU : IsCkAlphaDomain 1 γ U) (h0 : (0 : Vec d) ∈ frontier U) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₀ → ∃ p : Vec d,
      ball p (ρ / 8) ⊆ ball 0 ρ \ U ∧
      ∀ y ∈ ball 0 ρ \ U, ∀ w ∈ ball p (ρ / 8), segment ℝ w y ⊆ ball 0 ρ \ U := by
  obtain ⟨N, hNo, h0N, Q, hQ, i, ψ, W, hWo, hNW, hψ, hUN⟩ := hU.2.2 0 h0
  -- the chart function `F(y) = (Qy)_i - ψ((Qy)')` and its transport `F̃ = F ∘ toE⁻¹`
  set A : Vec d →L[ℝ] Vec d := (Matrix.toLin' Q).toContinuousLinearMap with hAdef
  have hA : ∀ y, A y = Q *ᵥ y := fun y => rfl
  set Fv : Vec d → ℝ := fun y => (Q *ᵥ y) i - ψ (coordsExcept i (Q *ᵥ y)) with hFv
  have hUNF : ∀ y ∈ N, (y ∈ U ↔ 0 < Fv y) := by
    intro y hy
    constructor
    · intro hyU
      have := (hUN.subset ⟨hyU, hy⟩).2
      simp only [hFv]
      linarith
    · intro hpos
      refine (hUN.superset ⟨hy, ?_⟩).1
      simp only [hFv] at hpos
      linarith
  -- `Fv` is `C¹` on `N`
  have hψC : ContDiffOn ℝ 1 ψ W := hψ.1
  have hcx : ContDiff ℝ 1 fun y : Vec d => coordsExcept i (Q *ᵥ y) :=
    ((coordsExceptCLM i).comp A).contDiff
  have hci : ContDiff ℝ 1 fun y : Vec d => (Q *ᵥ y) i :=
    ((ContinuousLinearMap.proj i).comp A).contDiff
  have hFvC : ContDiffOn ℝ 1 Fv N :=
    hci.contDiffOn.sub (hψC.comp hcx.contDiffOn hNW)
  set F : EuclideanSpace ℝ (Fin d) → ℝ := fun v => Fv ((toE d).symm v) with hFdef
  set O : Set (EuclideanSpace ℝ (Fin d)) := (toE d).symm ⁻¹' N with hOdef
  have hOo : IsOpen O := hNo.preimage (toE d).symm.continuous
  have h0O : (0 : EuclideanSpace ℝ (Fin d)) ∈ O := by simpa [hOdef] using h0N
  have hFC : ContDiffOn ℝ 1 F O :=
    hFvC.comp (toE d).symm.contDiff.contDiffOn (fun v hv => hv)
  have hFd : DifferentiableOn ℝ F O := hFC.differentiableOn one_ne_zero
  -- `F(0) = 0`
  have hF0 : F 0 = 0 := by
    have hFv0 : Fv 0 = 0 := by
      have hnot : (0 : Vec d) ∉ U := by
        intro h
        have := h0.2
        rw [hU.1.interior_eq] at this
        exact this h
      have hle : Fv 0 ≤ 0 := not_lt.1 fun h => hnot ((hUNF 0 h0N).2 h)
      refine le_antisymm hle (not_lt.1 fun hneg => ?_)
      have hcont : ContinuousAt Fv 0 := hFvC.continuousOn.continuousAt (hNo.mem_nhds h0N)
      have hev : ∀ᶠ y in 𝓝 (0 : Vec d), y ∈ N ∧ Fv y < 0 :=
        (hNo.eventually_mem h0N).and (hcont.eventually (gt_mem_nhds hneg))
      obtain ⟨y, ⟨hyN, hyneg⟩, hyU⟩ :=
        (mem_closure_iff_nhds.1 (frontier_subset_closure h0) _ hev)
      exact absurd ((hUNF y hyN).1 hyU) (not_lt.2 hyneg.le)
    simpa [hFdef] using hFv0
  -- the derivative at `0` is nonzero: it is `1` in the direction `toE (Qᵀ e_i)`
  set L := fderiv ℝ F 0 with hLdef
  have hL1 : L (toE d (Qᵀ *ᵥ Pi.single i 1)) = 1 := by
    have hQQ : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).1 hQ
    have hv : Q *ᵥ (Qᵀ *ᵥ Pi.single i 1) = Pi.single i 1 := by
      rw [Matrix.mulVec_mulVec, hQQ, Matrix.one_mulVec]
    set c0 := coordsExcept i (Q *ᵥ (0 : Vec d)) with hc0
    have hc0W : c0 ∈ W := hNW h0N
    have hψd : HasFDerivAt ψ (fderiv ℝ ψ c0) c0 :=
      (((hψC.differentiableOn one_ne_zero) c0 hc0W).differentiableAt
        (hWo.mem_nhds hc0W)).hasFDerivAt
    set ℓ2 : Vec d →L[ℝ] ({j : Fin d // j ≠ i} → ℝ) := (coordsExceptCLM i).comp A with hℓ2
    set ℓ1 : Vec d →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp A with hℓ1
    have hFv' : HasFDerivAt Fv (ℓ1 - (fderiv ℝ ψ c0).comp ℓ2) ((toE d).symm 0) := by
      rw [map_zero]
      exact ℓ1.hasFDerivAt.sub (hψd.comp (0 : Vec d) ℓ2.hasFDerivAt)
    have hF' : HasFDerivAt F
        ((ℓ1 - (fderiv ℝ ψ c0).comp ℓ2).comp
          ((toE d).symm : EuclideanSpace ℝ (Fin d) →L[ℝ] Vec d)) 0 :=
      hFv'.comp (0 : EuclideanSpace ℝ (Fin d)) (toE d).symm.hasFDerivAt
    have e1 : (ContinuousLinearMap.proj i : Vec d →L[ℝ] ℝ) (A (Qᵀ *ᵥ Pi.single i 1)) = 1 := by
      rw [hA, hv]
      simp
    have e2 : ℓ2 (Qᵀ *ᵥ Pi.single i 1) = 0 := by
      rw [hℓ2, ContinuousLinearMap.comp_apply, hA, hv, coordsExceptCLM_apply,
        coordsExcept_single_self]
    rw [hLdef, hF'.fderiv, ContinuousLinearMap.comp_apply]
    change (ℓ1 - (fderiv ℝ ψ c0).comp ℓ2) ((toE d).symm (toE d (Qᵀ *ᵥ Pi.single i 1))) = 1
    rw [(toE d).symm_apply_apply, sub_apply, ContinuousLinearMap.comp_apply,
      e1, ContinuousLinearMap.comp_apply, e2, map_zero, sub_zero]
  set m : EuclideanSpace ℝ (Fin d) := (InnerProductSpace.toDual ℝ _).symm L with hmdef
  have hmL : ∀ v, ⟪m, v⟫ = L v := fun v => by
    rw [hmdef, InnerProductSpace.toDual_symm_apply]
  have hm : m ≠ 0 := by
    intro hm0
    have := hmL (toE d (Qᵀ *ᵥ Pi.single i 1))
    rw [hm0, inner_zero_left, hL1] at this
    exact zero_ne_one this
  have hm0 : 0 < ‖m‖ := norm_pos_iff.2 hm
  -- a ball where `|∇F - L| ≤ |m|/16`
  have hcontL : ContinuousAt (fderiv ℝ F) 0 :=
    (hFC.continuousOn_fderiv_of_isOpen hOo (by exact_mod_cast le_rfl)).continuousAt
      (hOo.mem_nhds h0O)
  have hev : ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin d)),
      v ∈ O ∧ ‖fderiv ℝ F v - L‖ < ‖m‖ / 16 := by
    refine (hOo.eventually_mem h0O).and ?_
    have := hcontL.sub (continuousAt_const (y := L))
    simp only [hLdef] at this
    exact this.norm.eventually (by simpa using gt_mem_nhds (by positivity : (0 : ℝ) < ‖m‖ / 16))
  obtain ⟨ρ₀, hρ₀, hball⟩ := Metric.mem_nhds_iff.1 hev
  refine ⟨ρ₀, hρ₀, fun ρ hρ hρρ₀ => ?_⟩
  have hBsub : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ρ ⊆ Metric.ball 0 ρ₀ :=
    Metric.ball_subset_ball hρρ₀
  -- the linear approximation on `B_ρ`
  have happrox : IsLinearApprox F m (‖m‖ / 16) ρ := by
    refine ⟨hF0, fun x hx y hy => ?_⟩
    set G : EuclideanSpace ℝ (Fin d) → ℝ := fun v => F v - L v with hGdef
    have hGd : ∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ρ,
        HasFDerivWithinAt G (fderiv ℝ F v - L) (Metric.ball 0 ρ) v := by
      intro v hv
      have hvO := (hball (hBsub hv)).1
      exact (((hFd v hvO).differentiableAt (hOo.mem_nhds hvO)).hasFDerivAt.sub
        L.hasFDerivAt).hasFDerivWithinAt
    have hGb : ∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ρ,
        ‖fderiv ℝ F v - L‖ ≤ ‖m‖ / 16 := fun v hv => (hball (hBsub hv)).2.le
    have hmv := (convex_ball (0 : EuclideanSpace ℝ (Fin d)) ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le
      hGd hGb hy hx
    rw [Real.norm_eq_abs] at hmv
    simpa only [hGdef, hmL] using hmv
  have hη0 : (0 : ℝ) ≤ ‖m‖ / 16 := by positivity
  have hη : 16 * (‖m‖ / 16) ≤ ‖m‖ := by linarith
  -- `B_ρ ⊆ N`, so on `B_ρ`, `U = {F > 0}`
  have hBN : ∀ y : Vec d, y ∈ ball 0 ρ → y ∈ N := fun y hy => by
    have h1 : toE d y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ρ := by
      simpa using (mem_ball_iff_toE (z := 0)).1 hy
    have h2 : (toE d).symm (toE d y) ∈ N := (hball (hBsub h1)).1
    rwa [(toE d).symm_apply_apply] at h2
  have hFeq : ∀ y : Vec d, F (toE d y) = Fv y := fun y => by
    simp only [hFdef, (toE d).symm_apply_apply]
  -- the complement: `B_ρ \ U = B_ρ ∩ {F ≤ 0}`, and `-F` is approximated by `-m`
  have happrox' := happrox.neg
  have hm' : -m ≠ 0 := neg_ne_zero.2 hm
  have hη' : 16 * (‖m‖ / 16) ≤ ‖-m‖ := by rw [norm_neg]; linarith
  refine ⟨(toE d).symm (center (-m) ρ), ?_, ?_⟩
  · intro w hw
    have hw' : toE d w ∈ Metric.ball (center (-m) ρ) (ρ / 8) := by
      simpa using (mem_ball_iff_toE).1 hw
    have hw0 : w ∈ ball 0 ρ := by
      rw [mem_ball_iff_toE]
      simpa using mem_ball_zero_of_mem_ball_center hm' hρ hw'
    refine ⟨hw0, fun hwU => ?_⟩
    have h1 := pos_of_mem_ball_center happrox' hm' hρ hη0 hη' hw'
    have h2 := (hUNF w (hBN w hw0)).1 hwU
    rw [← hFeq] at h2
    linarith
  · rintro y ⟨hy, hyU⟩ w hw z ⟨a, b, ha, hb, hab, rfl⟩
    have hw' : toE d w ∈ Metric.ball (center (-m) ρ) (ρ / 8) := by
      simpa using (mem_ball_iff_toE).1 hw
    have hy' : toE d y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ρ := by
      simpa using (mem_ball_iff_toE (z := 0)).1 hy
    have hFy : 0 ≤ -F (toE d y) := by
      rw [hFeq]
      have : ¬ 0 < Fv y := fun h => hyU ((hUNF y (hBN y hy)).2 h)
      linarith [not_lt.1 this]
    rcases eq_or_lt_of_le (show b ≤ 1 by linarith) with hb2 | hb2
    · subst hb2
      have : a = 0 := by linarith
      subst this
      simpa using (⟨hy, hyU⟩ : y ∈ ball 0 ρ \ U)
    have ha' : a = 1 - b := by linarith
    subst ha'
    obtain ⟨hzB, hzF⟩ := pos_of_mem_segment happrox' hm' hρ hη0 hη' hw' hy' hFy hb hb2
    have hmap : toE d ((1 - b) • w + b • y) = (1 - b) • toE d w + b • toE d y := by
      simp only [map_add, map_smul]
    have hz0 : (1 - b) • w + b • y ∈ ball 0 ρ := by
      rw [mem_ball_iff_toE, hmap]
      simpa using hzB
    refine ⟨hz0, fun hzU => ?_⟩
    have h2 := (hUNF _ (hBN _ hz0)).1 hzU
    rw [← hFeq, hmap] at h2
    linarith

end QSH
