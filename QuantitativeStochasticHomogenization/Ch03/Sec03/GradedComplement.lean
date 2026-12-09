import QuantitativeStochasticHomogenization.Ch03.Sec03.GrowthIterationHigher
import QuantitativeStochasticHomogenization.Ch03.Sec03.FiniteSpanApproximation

/-!
# Homogeneous polynomials and bounded linear maps in `L̲²(U)`

Armstrong–Kuusi–Mourrat, proof of Corollary 3.10 ("we may use the lemma and linearity to reduce the
statement of the corollary to Theorem 3.8"): the finite-dimensional linear algebra behind the
reduction.

* `homogeneousPolyFns k`: the homogeneous polynomial functions of degree `k` on `ℝ^d`, a
  finite-dimensional space (`finiteDimensional_homogeneousPolyFns`) on which the normalized
  `L²(B₁)` norm is definite (`eq_zero_of_mem_homogeneousPolyFns`);
* `exists_scalarRms_map_le`: on a finite-dimensional space of functions in `L²(U)` on which the
  `L²(U)` norm is definite, every linear map is bounded for `‖·‖_{L̲²(U)}`.
-/

open MeasureTheory Filter Set Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The homogeneous polynomial functions of degree `k` on `ℝ^d`. -/
def homogeneousPolyFns (d k : ℕ) : Submodule ℝ (Vec d → ℝ) :=
  (MvPolynomial.homogeneousSubmodule (Fin d) ℝ k).map (evalLinearMap (d := d))

theorem finiteDimensional_homogeneousPolyFns (k : ℕ) :
    FiniteDimensional ℝ (homogeneousPolyFns d k) := by
  have hfg : (homogeneousPolyFns d k).FG := by
    unfold homogeneousPolyFns
    rw [← MvPolynomial.homogeneousSubmodule_one_pow,
      MvPolynomial.homogeneousSubmodule_one_eq_span_X]
    exact ((Submodule.fg_span (Set.finite_range _)).pow k).map _
  exact (Submodule.fg_iff_finiteDimensional _).1 hfg

theorem homogeneousHarmonic_le_homogeneousPolyFns (A : Mat d) (k : ℕ) :
    homogeneousHarmonic A k ≤ homogeneousPolyFns d k := by
  rintro f ⟨-, P, hP, hfP⟩
  exact ⟨P, hP, funext fun x => (hfP x).symm⟩

theorem exists_eval_of_mem_homogeneousPolyFns {k : ℕ} {f : Vec d → ℝ}
    (hf : f ∈ homogeneousPolyFns d k) :
    ∃ P ∈ MvPolynomial.homogeneousSubmodule (Fin d) ℝ k, ∀ x, f x = MvPolynomial.eval x P := by
  obtain ⟨P, hP, rfl⟩ := hf
  exact ⟨P, hP, fun x => rfl⟩

theorem homogeneousPolyFns_smul {k : ℕ} {f : Vec d → ℝ} (hf : f ∈ homogeneousPolyFns d k)
    (t : ℝ) (x : Vec d) : f (t • x) = t ^ k * f x := by
  obtain ⟨P, hP, hfP⟩ := exists_eval_of_mem_homogeneousPolyFns hf
  rw [hfP, hfP]
  exact PDE.eval_smul_of_isHomogeneous hP t x

theorem memLp_of_mem_homogeneousPolyFns {k : ℕ} {f : Vec d → ℝ}
    (hf : f ∈ homogeneousPolyFns d k) (r : ℝ) :
    MemLp f 2 (volume.restrict (ball (0 : Vec d) r)) := by
  obtain ⟨P, -, hfP⟩ := exists_eval_of_mem_homogeneousPolyFns hf
  rw [funext hfP]
  exact memLp_eval_ball P r

/-- A homogeneous polynomial function vanishing almost everywhere on `B_1` vanishes. -/
theorem eq_zero_of_mem_homogeneousPolyFns {k : ℕ} {f : Vec d → ℝ}
    (hf : f ∈ homogeneousPolyFns d k)
    (h0 : ∀ᵐ x ∂(volume.restrict (ball (0 : Vec d) 1)), f x = 0) : f = 0 := by
  have hcont : Continuous f := by
    obtain ⟨P, -, hfP⟩ := exists_eval_of_mem_homogeneousPolyFns hf
    rw [funext hfP]
    exact MvPolynomial.continuous_eval P
  have hb : ball (0 : Vec d) 1 = PDE.euclideanBall 0 1 := ball_zero_eq_pdeEuclideanBall one_pos
  have heq : EqOn f (fun _ => (0 : ℝ)) (PDE.euclideanBall 0 1) := by
    refine Measure.eqOn_open_of_ae_eq (μ := (volume : Measure (Vec d))) ?_
      (PDE.isOpen_euclideanBall 0 1) hcont.continuousOn continuousOn_const
    rw [← hb]
    exact h0
  funext x
  obtain ⟨R, hR⟩ : ∃ R, R = euclideanNorm x + 1 := ⟨_, rfl⟩
  have hR0 : 0 < R := by
    rw [hR]; have := Real.sqrt_nonneg (euclideanSq x); unfold euclideanNorm; linarith
  have hxR : x ∈ ball (0 : Vec d) R := mem_ball_zero_iff'.2 (by rw [hR]; linarith)
  have ht : 0 < 1 / (2 * R) := by positivity
  have htx : (1 / (2 * R)) • x ∈ ball (0 : Vec d) 1 := by
    have h := Set.smul_mem_smul_set (a := 1 / (2 * R)) hxR
    rw [smul_ball_zero ht] at h
    refine ball_zero_subset_ball_zero ?_ h
    rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
    linarith
  have h1 := heq (hb ▸ htx)
  rw [homogeneousPolyFns_smul hf] at h1
  have hpow : (1 / (2 * R)) ^ k ≠ 0 := pow_ne_zero _ ht.ne'
  simp only [Pi.zero_apply]
  exact (mul_eq_zero.1 h1).resolve_left hpow

/-- **Linear maps of a finite-dimensional space of functions are bounded in `L̲²(U)`**, when the
`L²(U)` norm is definite on the space. -/
theorem exists_scalarRms_map_le {U : Set (Vec d)} (V : Submodule ℝ (Vec d → ℝ))
    [FiniteDimensional ℝ V] (hmem : ∀ f ∈ V, MemLp f 2 (volume.restrict U))
    (hdef : ∀ f ∈ V, (∀ᵐ x ∂(volume.restrict U), f x = 0) → f = 0) (T : V →ₗ[ℝ] V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : V,
      scalarRms volume U (T f : Vec d → ℝ) ≤ C * scalarRms volume U (f : Vec d → ℝ) := by
  classical
  set μ := volume.restrict U with hμ
  -- the embedding of `V` into `L²(U)`
  let E : V →ₗ[ℝ] Lp ℝ 2 μ :=
    { toFun := fun f => (hmem f f.2).toLp f
      map_add' := fun f g => by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (Eventually.of_forall fun x => rfl)
      map_smul' := fun c f => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (Eventually.of_forall fun x => rfl) }
  have hE : ∀ f : V, E f = (hmem f f.2).toLp f := fun f => rfl
  have hEinj : ∀ f : V, E f = 0 → f = 0 := by
    intro f hf
    have hae : ∀ᵐ x ∂μ, (f : Vec d → ℝ) x = 0 := by
      have h1 := MemLp.coeFn_toLp (hmem f f.2)
      rw [← hE, hf] at h1
      filter_upwards [h1.symm.trans (Lp.coeFn_zero _ _ _)] with x hx
      exact hx
    exact Subtype.ext (hdef f f.2 hae)
  -- coordinates
  set b := Module.finBasis ℝ V
  set Φ := b.equivFun
  let E' : (Fin (Module.finrank ℝ V) → ℝ) →ₗ[ℝ] Lp ℝ 2 μ := E.comp Φ.symm.toLinearMap
  have hker : LinearMap.ker E' = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    have h0 : Φ.symm c = 0 := hEinj _ hc
    have h1 := congrArg Φ h0
    rwa [LinearEquiv.apply_symm_apply, map_zero] at h1
  obtain ⟨K, -, hK⟩ := E'.exists_antilipschitzWith hker
  let A : (Fin (Module.finrank ℝ V) → ℝ) →ₗ[ℝ] (Fin (Module.finrank ℝ V) → ℝ) :=
    Φ.toLinearMap.comp (T.comp Φ.symm.toLinearMap)
  let A' := LinearMap.toContinuousLinearMap A
  let E'' := LinearMap.toContinuousLinearMap E'
  set sv := Real.sqrt (volume.real U)⁻¹ with hsv
  have hsv0 : 0 ≤ sv := Real.sqrt_nonneg _
  refine ⟨‖E''‖ * ‖A'‖ * K, by positivity, fun f => ?_⟩
  set c := Φ f with hc
  have hf : Φ.symm c = f := by rw [hc, LinearEquiv.symm_apply_apply]
  have hTf : T f = Φ.symm (A c) := by
    show T f = Φ.symm (Φ (T (Φ.symm c)))
    rw [LinearEquiv.symm_apply_apply, hf]
  have hlow : ‖c‖ ≤ K * ‖E' c‖ := by
    have h := hK.le_mul_dist c 0
    rwa [map_zero, dist_zero_right, dist_zero_right] at h
  have hupp : ‖E' (A c)‖ ≤ ‖E''‖ * (‖A'‖ * ‖c‖) := by
    calc ‖E' (A c)‖ = ‖E'' (A' c)‖ := rfl
      _ ≤ ‖E''‖ * ‖A' c‖ := E''.le_opNorm _
      _ ≤ ‖E''‖ * (‖A'‖ * ‖c‖) := mul_le_mul_of_nonneg_left (A'.le_opNorm c) (norm_nonneg _)
  have hEc : E' c = E f := by show E (Φ.symm c) = E f; rw [hf]
  have hETf : E' (A c) = E (T f) := by show E (Φ.symm (A c)) = E (T f); rw [hTf]
  rw [scalarRms_eq_mul_norm_toLp (hmem _ (T f).2), scalarRms_eq_mul_norm_toLp (hmem _ f.2),
    ← hE, ← hE, ← hEc, ← hETf]
  calc sv * ‖E' (A c)‖ ≤ sv * (‖E''‖ * (‖A'‖ * (K * ‖E' c‖))) := by
        refine mul_le_mul_of_nonneg_left (hupp.trans ?_) hsv0
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hlow (norm_nonneg _)) (norm_nonneg _)
    _ = ‖E''‖ * ‖A'‖ * K * (sv * ‖E' c‖) := by ring

end QSH
