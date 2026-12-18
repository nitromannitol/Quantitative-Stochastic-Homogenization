import QuantitativeStochasticHomogenization.AppB.TraceLiftAssembly
import PDEFoundation.Sobolev.W1p.ZeroBoundary
import PDEFoundation.Measure.LpDominatedConvergence

/-!
# Sobolev pair norms and the quotient-level graph

These comparison lemmas connect the representative trace construction to
the canonical complete graph and its closed zero-boundary submodule.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace QSH
open PDE.TraceLane
variable {n : ℕ}

/-- Globally C¹ functions have their classical Sobolev gradient on a
bounded open set. -/
theorem isW1p_of_contDiff_bounded {U : Set (Vec (n+1))} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) {p : ℝ} (hp : 1 < p) {f : Vec (n+1) → ℝ}
    (hf : ContDiff ℝ 1 f) : IsW1p U (ENNReal.ofReal p) f (gradient f) := by
  have : IsFiniteMeasure (volume.restrict U) := ⟨by rw [Measure.restrict_apply_univ]; exact hUb.measure_lt_top⟩
  have hG : Continuous (gradient f) := continuous_pi fun j =>
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hmem {E : Type} [NormedAddCommGroup E] {v : Vec (n+1) → E} (hv : Continuous v) :
      MemLp v (ENNReal.ofReal p) (volume.restrict U) := by
    obtain ⟨M,hM⟩ := hUb.isCompact_closure.exists_bound_of_continuousOn hv.continuousOn
    exact MemLp.of_bound hv.aestronglyMeasurable M
      ((ae_restrict_mem hU.measurableSet).mono fun x hx => hM x (subset_closure hx))
  have h1 := hmem hf.continuous
  have h2 := hmem hG
  refine ⟨h1,h2,fun j => ?_⟩
  have hp1 : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.2 hp.le
  have hw := PDE.HasWeakGradientOn.of_contDiffOn hU hf.contDiffOn
  exact ⟨locallyIntegrableOn_of_locallyIntegrable_restrict (h1.locallyIntegrable hp1),
    locallyIntegrableOn_of_locallyIntegrable_restrict ((h2.eval j).locallyIntegrable hp1),
    fun φ hφ => hw j φ hφ.1 hφ.2.1 hφ.2.2⟩

/-- Sobolev convergence in the pair norm agrees with convergence in the
complete quotient graph. -/
theorem tendsto_w1pGraph_iff_pairNorm {U : Set (Vec (n+1))} {p : ℝ} (_hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] (u : PDE.W1pFunction U (ENNReal.ofReal p))
    (v : ℕ → PDE.W1pFunction U (ENNReal.ofReal p)) :
    Tendsto (fun k => (v k).toW1pGraph) atTop (𝓝 u.toW1pGraph) ↔
    Tendsto (fun k => PDE.w1pPairNorm U p ((v k).toFun-u.toFun) ((v k).grad-u.grad)) atTop (𝓝 0) := by
  let q := ENNReal.ofReal p
  have hV := Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fi := atTop) (fun k => (v k).toFun)
    (fun k => (v k).memLp) u.toFun u.memLp
  have hG := Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fi := atTop) (fun k => PDE.toHilbertVecField (v k).grad)
    (fun k => PDE.gradMemLpOn_iff_memLp_toHilbertVecField.mp (v k).gradMemLp)
    (PDE.toHilbertVecField u.grad) (PDE.gradMemLpOn_iff_memLp_toHilbertVecField.mp u.gradMemLp)
  have he (k : ℕ) : eLpNorm (PDE.toHilbertVecField (v k).grad-PDE.toHilbertVecField u.grad)
      (ENNReal.ofReal p) (PDE.volumeOn U) =
        eLpNorm (fun x => PDE.vecEuclideanNorm (((v k).grad-u.grad) x)) (ENNReal.ofReal p)
          (PDE.volumeOn U) := by
    rw [PDE.toHilbertVecField_sub]
    exact PDE.eLpNorm_toHilbertVecField_eq _ _ _
      ((aestronglyMeasurable_w1p_grad (v k)).sub (aestronglyMeasurable_w1p_grad u))
  simp_rw [he] at hG
  constructor
  · intro h
    have hpair : Tendsto
        (fun k => PDE.weakGradientLpPairOfRepresentatives (v k).memLp (v k).gradMemLp)
        atTop (𝓝 (PDE.weakGradientLpPairOfRepresentatives u.memLp u.gradMemLp)) :=
      tendsto_subtype_rng.mp h
    have hpair' : Tendsto
        (fun k => ((v k).memLp.toScalarLp, (v k).gradMemLp.toHilbertVectorLp))
        atTop (𝓝 (u.memLp.toScalarLp, u.gradMemLp.toHilbertVectorLp)) := hpair
    have hval : Tendsto (fun k => (v k).memLp.toScalarLp) atTop (𝓝 u.memLp.toScalarLp) :=
      hpair'.fst_nhds
    have hgrad : Tendsto (fun k => (v k).gradMemLp.toHilbertVectorLp) atTop
        (𝓝 u.gradMemLp.toHilbertVectorLp) := hpair'.snd_nhds
    have h1 := hV.mp hval
    have h2 := hG.mp hgrad
    simpa [PDE.w1pPairNorm] using h1.add h2
  · intro h
    have hval : Tendsto (fun k => eLpNorm ((v k).toFun-u.toFun) q (volume.restrict U)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le) (fun _ => le_self_add)
    have hgrad : Tendsto (fun k => eLpNorm (fun x => PDE.vecEuclideanNorm (((v k).grad-u.grad) x)) q
        (volume.restrict U)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le) (fun _ => le_add_self)
    have hValueLp : Tendsto (fun k => (v k).memLp.toScalarLp) atTop (𝓝 u.memLp.toScalarLp) :=
      hV.mpr hval
    have hGradientLp : Tendsto (fun k => (v k).gradMemLp.toHilbertVectorLp) atTop
        (𝓝 u.gradMemLp.toHilbertVectorLp) := hG.mpr hgrad
    rw [tendsto_subtype_rng]
    have hPair : Tendsto
        (fun k => PDE.weakGradientLpPairOfRepresentatives (v k).memLp (v k).gradMemLp)
        atTop (𝓝 (PDE.weakGradientLpPairOfRepresentatives u.memLp u.gradMemLp)) := by
      simpa only [PDE.weakGradientLpPairOfRepresentatives] using hValueLp.prodMk_nhds hGradientLp
    exact hPair

/-- A Sobolev function supported in a compact subset of the open domain
gives an element of the canonical zero-boundary graph. -/
theorem mem_w10pGraph_of_compact_support {U : Set (Vec (n+1))}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] (u : PDE.W1pFunction U (ENNReal.ofReal p))
    {K : Set (Vec (n+1))} (hK : IsCompact K) (hKU : K ⊆ U)
    (hu0 : ∀ x ∈ U, x ∉ K → u.toFun x = 0) (hg0 : ∀ x ∈ U, x ∉ K → u.grad x = 0) :
    u.toW1pGraph ∈ (PDE.w10pGraphClosedSubmodule (p := ENNReal.ofReal p) hU).toSubmodule := by
  obtain ⟨θ,hθ,hθc,hθU,_,hθ1⟩ := exists_cutoff_of_isCompact hU hK hKU
  have hu := isW1p_of_nativeW1pFunction hU (ENNReal.one_le_ofReal.2 hp.le) u
  have hApprox : ∀ ε : ℝ≥0∞, 0 < ε → ∃ φ : Vec (n+1) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ ∧ PDE.w1pPairNorm U p (φ-u.toFun) (gradient φ-u.grad) < ε := by
    intro ε hε
    exact exists_smooth_approx_of_vanishing hU hUb hp.le u hK.isClosed hu0 hg0
      0 one_pos (fun τ _ _ x hx => by
        simp only [smul_zero,add_zero]
        by_cases hxU : x ∈ U
        · exact Or.inl hxU
        · exact Or.inr (fun h => hxU (hKU h))) hε
  choose φ hφ hlim using fun k : ℕ => hApprox ((k : ℝ≥0∞)⁻¹)
    (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top k))
  obtain ⟨C,hC⟩ := w1pPairNorm_cutoff_chart_le hU hU hU rfl hθ hθc hθU hp
  let ψ := fun k x => θ x*φ k x
  have hψs (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (ψ k) := hθ.mul (hφ k)
  have hψc (k : ℕ) : HasCompactSupport (ψ k) := hθc.mul_right
  have hψU (k : ℕ) : tsupport (ψ k) ⊆ U := tsupport_mul_subset_left.trans hθU
  have hWφ (k : ℕ) := isW1p_of_contDiff_bounded hU hUb hp ((hφ k).of_le (by exact_mod_cast le_top))
  have hWψ (k : ℕ) := isW1p_of_contDiff_bounded hU hUb hp ((hψs k).of_le (by exact_mod_cast le_top))
  let v := fun k => (hWψ k).toW1pFunction
  have he (k : ℕ) : PDE.w1pPairNorm U p ((v k).toFun-u.toFun) ((v k).grad-u.grad) ≤
      (C : ℝ≥0∞) * PDE.w1pPairNorm U p (φ k-u.toFun) (gradient (φ k)-u.grad) := by
    have hdiff : IsW1p U (ENNReal.ofReal p) (φ k-u.toFun) (gradient (φ k)-u.grad) :=
      ((hWφ k).linearCombination hu 1 (-1)).congr_ae
        (Eventually.of_forall fun x => by simp [sub_eq_add_neg])
        (Eventually.of_forall fun x => by simp [sub_eq_add_neg])
    have hb := (hC hdiff).2
    refine (w1pPairNorm_congr_ae ?_ ?_).trans_le hb
    · filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
      have huθ : θ x*u.toFun x = u.toFun x := by
        by_cases h : x ∈ K
        · rw [(hθ1 x h).self_of_nhds,one_mul]
        · simp [hu0 x hx h]
      change θ x*φ k x-u.toFun x = θ x*(φ k x-u.toFun x)
      rw [mul_sub,huθ]
    · filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
      have hgθ : θ x • u.grad x+u.toFun x • gradient θ x = u.grad x := by
        by_cases h : x ∈ K
        · have hD : gradient θ x = 0 := by
            funext i
            rw [gradient,coordinateDerivative,(hθ1 x h).fderiv_eq]
            simp
          simp [(hθ1 x h).self_of_nhds,hD]
        · simp [hu0 x hx h,hg0 x hx h]
      have hψD : gradient (ψ k) x = θ x • gradient (φ k) x + φ k x • gradient θ x := by
        funext i
        change fderiv ℝ (θ * φ k) x (unitVector i) =
          θ x * fderiv ℝ (φ k) x (unitVector i) + φ k x * fderiv ℝ θ x (unitVector i)
        rw [fderiv_mul (hθ.differentiable (by simp) x) ((hφ k).differentiable (by simp) x)]
        simp only [add_apply,smul_apply,smul_eq_mul]
      change gradient (ψ k) x-u.grad x = θ x • (gradient (φ k) x-u.grad x) +
        (φ k x-u.toFun x) • gradient θ x
      rw [hψD,smul_sub,sub_smul]
      calc
        _ = θ x • gradient (φ k) x + φ k x • gradient θ x -
            (θ x • u.grad x + u.toFun x • gradient θ x) := by rw [hgθ]
        _ = _ := by abel
  have hT : Tendsto (fun k => PDE.w1pPairNorm U p ((v k).toFun-u.toFun) ((v k).grad-u.grad)) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul (a := (C : ℝ≥0∞)) ENNReal.tendsto_inv_nat_nhds_zero (Or.inr ENNReal.coe_ne_top)
    rw [mul_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le)
      fun k => (he k).trans (mul_le_mul' le_rfl (hlim k).le)
  refine (PDE.w10pGraphClosedSubmodule (p := ENNReal.ofReal p) hU).isClosed.mem_of_tendsto
    ((tendsto_w1pGraph_iff_pairNorm hp u v).2 hT) ?_
  filter_upwards [] with k
  let test : PDE.WeakTestFunction U := ⟨ψ k,hψs k,hψc k,hψU k⟩
  exact PDE.smoothCompactlySupportedW1pGraph_mem_w10pGraph hU test

end QSH
