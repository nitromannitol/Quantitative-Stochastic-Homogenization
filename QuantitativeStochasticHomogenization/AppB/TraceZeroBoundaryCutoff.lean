import QuantitativeStochasticHomogenization.AppB.TraceGraphNorm

/-!
# Lipschitz zero-boundary representatives

Distance cutoffs of a Lipschitz representative which vanishes on the
frontier converge in W¹,p. The term differentiated on the cutoff is
dominated by the Lipschitz constant because the value is bounded by
that constant times the distance to the boundary.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace QSH
open PDE.TraceLane
variable {n : ℕ}

def traceInteriorCutoff (U : Set (Vec (n+1))) (ε : ℝ) (x : Vec (n+1)) : ℝ :=
  min 1 (max 0 ((Metric.infDist x Uᶜ - ε)/ε))

theorem traceInteriorCutoff_mem_Icc (U : Set (Vec (n+1))) (ε : ℝ) (x : Vec (n+1)) :
    traceInteriorCutoff U ε x ∈ Icc (0 : ℝ) 1 := ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

theorem traceInteriorCutoff_eq_zero {U : Set (Vec (n+1))} {ε : ℝ} (hε : 0 < ε)
    {x : Vec (n+1)} (hx : Metric.infDist x Uᶜ ≤ ε) : traceInteriorCutoff U ε x = 0 := by
  simp [traceInteriorCutoff, max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hx) hε.le)]

theorem traceInteriorCutoff_eq_one {U : Set (Vec (n+1))} {ε : ℝ} (hε : 0 < ε)
    {x : Vec (n+1)} (hx : 2*ε ≤ Metric.infDist x Uᶜ) : traceInteriorCutoff U ε x = 1 := by
  have h : 1 ≤ (Metric.infDist x Uᶜ-ε)/ε := (le_div_iff₀ hε).2 (by linarith)
  simp [traceInteriorCutoff,min_eq_left (h.trans (le_max_right _ _))]

theorem lipschitzWith_traceInteriorCutoff (U : Set (Vec (n+1))) {ε : ℝ} (hε : 0 < ε) :
    LipschitzWith (ε⁻¹).toNNReal (traceInteriorCutoff U ε) := by
  have hlin : LipschitzWith (ε⁻¹).toNNReal (fun x : Vec (n+1) => (Metric.infDist x Uᶜ-ε)/ε) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq,← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos hε,
      Real.coe_toNNReal _ (inv_nonneg.2 hε.le)]
    have h := (Metric.lipschitz_infDist_pt Uᶜ).dist_le_mul x y
    rw [Real.dist_eq,NNReal.coe_one,one_mul] at h
    calc _ ≤ dist x y/ε := div_le_div_of_nonneg_right h hε.le
      _ = _ := by ring
  exact (hlin.const_max 0).const_min 1

theorem lineDerivGradient_traceInteriorCutoff_eq_zero {U : Set (Vec (n+1))}
    {ε : ℝ} (hε : 0 < ε) {x : Vec (n+1)}
    (hx : Metric.infDist x Uᶜ < ε ∨ 2*ε < Metric.infDist x Uᶜ) :
    lineDerivGradient (traceInteriorCutoff U ε) x = 0 := by
  rcases hx with hx | hx
  · have he : traceInteriorCutoff U ε =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [(Metric.continuous_infDist_pt (s := Uᶜ)).continuousAt.eventually_lt
        continuousAt_const hx] with y hy
      exact traceInteriorCutoff_eq_zero hε hy.le
    funext j
    rw [lineDerivGradient,he.lineDeriv_eq,(differentiableAt_const (0 : ℝ)).lineDeriv_eq_fderiv, fderiv_const_apply]
    rfl
  · have he : traceInteriorCutoff U ε =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
      filter_upwards [continuousAt_const.eventually_lt
        (Metric.continuous_infDist_pt (s := Uᶜ)).continuousAt hx] with y hy
      exact traceInteriorCutoff_eq_one hε hy.le
    funext j
    rw [lineDerivGradient,he.lineDeriv_eq,(differentiableAt_const (1 : ℝ)).lineDeriv_eq_fderiv, fderiv_const_apply]
    rfl

/-- A Sobolev representative with Lipschitz values vanishing on the
frontier belongs to the zero-boundary graph. -/
theorem mem_w10pGraph_of_lipschitz_zero_frontier {U : Set (Vec (n+1))}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] (u : PDE.W1pFunction U (ENNReal.ofReal p))
    {f : Vec (n+1) → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f)
    (hfU : EqOn f u.toFun U) (hf0 : EqOn f 0 (frontier U)) :
    u.toW1pGraph ∈ (PDE.w10pGraphClosedSubmodule (p := ENNReal.ofReal p) hU).toSubmodule := by
  let q := ENNReal.ofReal p
  let μ := volume.restrict U
  have : IsFiniteMeasure μ := ⟨by rw [show μ = volume.restrict U from rfl,Measure.restrict_apply_univ]; exact hUb.measure_lt_top⟩
  have hq1 : 1 ≤ q := ENNReal.one_le_ofReal.2 hp.le
  have hqtop : q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hne : Uᶜ.Nonempty := by
    by_contra hh
    have he : U = univ := eq_univ_of_forall fun x => by
      by_contra hx
      exact hh ⟨x,hx⟩
    exact NormedSpace.unbounded_univ ℝ (E := Vec (n+1)) (he ▸ hUb)
  have hdist (x : Vec (n+1)) (hx : x ∈ U) : |u.toFun x| ≤ (L : ℝ)*Metric.infDist x Uᶜ := by
    obtain ⟨z,hz⟩ := hne
    have hFne := frontier_nonempty_of_mem_of_notMem hU hx hz
    obtain ⟨y,hy,he⟩ := isClosed_frontier.exists_infDist_eq_dist hFne x
    have hLip := hf.dist_le_mul x y
    rw [Real.dist_eq,hfU hx,hf0 hy,Pi.zero_apply,sub_zero] at hLip
    rw [← infDist_frontier_eq_of_mem hU ⟨z,hz⟩ hx,he]
    exact hLip
  let ε := fun k : ℕ => 1/((k : ℝ)+1)
  have hε (k : ℕ) : 0 < ε k := by positivity
  have hεlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let c := fun k => traceInteriorCutoff U (ε k)
  let v := fun k x => c k x*u.toFun x
  let G := fun k x => c k x • u.grad x + u.toFun x • lineDerivGradient (c k) x
  have hclip (k : ℕ) := lipschitzWith_traceInteriorCutoff U (hε k)
  have hGmeas (k : ℕ) : AEStronglyMeasurable (G k) μ :=
    ((hclip k).continuous.aestronglyMeasurable.smul (aestronglyMeasurable_w1p_grad u)).add
      (u.memLp.aestronglyMeasurable.smul (measurable_lineDerivGradient (hclip k).continuous).aestronglyMeasurable)
  have hVmem (k : ℕ) : MemLp (v k) q μ := by
    refine u.memLp.of_le ((hclip k).continuous.aestronglyMeasurable.mul u.memLp.aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    change ‖c k x*u.toFun x‖ ≤ ‖u.toFun x‖
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (traceInteriorCutoff_mem_Icc U (ε k) x).1,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) (traceInteriorCutoff_mem_Icc U (ε k) x).2
  have hGB (k : ℕ) (j : Fin (n+1)) : ∀ᵐ x ∂μ,
      |G k x j| ≤ |u.grad x j|+2*(L : ℝ) := by
    filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
    have hterm : |u.toFun x*lineDerivGradient (c k) x j| ≤ 2*(L : ℝ) := by
      by_cases hd : 2*ε k < Metric.infDist x Uᶜ
      · have he := lineDerivGradient_traceInteriorCutoff_eq_zero (hε k) (Or.inr hd)
        simp [c,he]
      · have hD := abs_lineDerivGradient_le (hclip k) x j
        rw [Real.coe_toNNReal _ (inv_nonneg.2 (hε k).le)] at hD
        rw [abs_mul]
        calc
          _ ≤ ((L : ℝ)*(2*ε k))*(ε k)⁻¹ :=
            mul_le_mul ((hdist x hx).trans (mul_le_mul_of_nonneg_left (le_of_not_gt hd) L.2))
              hD (abs_nonneg _) (by positivity)
          _ = _ := by field_simp [ne_of_gt (hε k)]
    change |c k x*u.grad x j + u.toFun x*lineDerivGradient (c k) x j| ≤ _
    calc _ ≤ |c k x*u.grad x j|+|u.toFun x*lineDerivGradient (c k) x j| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_mul,abs_of_nonneg (traceInteriorCutoff_mem_Icc U (ε k) x).1]
        exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) (traceInteriorCutoff_mem_Icc U (ε k) x).2) hterm
  have hbound (j : Fin (n+1)) : MemLp (fun x => |u.grad x j|+2*(L : ℝ)) q μ :=
    (u.gradMemLp j).norm.add (memLp_const _)
  have hGmem (k : ℕ) : MemLp (G k) q μ := by
    apply memLp_pi_iff.2
    intro j
    refine (hbound j).of_le ((continuous_apply j).comp_aestronglyMeasurable (hGmeas k)) ?_
    filter_upwards [hGB k j] with x hx
    simpa only [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ |u.grad x j|+2*(L : ℝ) by positivity)] using hx
  have hu := isW1p_of_nativeW1pFunction hU hq1 u
  have hW (k : ℕ) : IsW1p U q (v k) (G k) := ⟨hVmem k,hGmem k,hu.2.2.mul_lipschitzWith hU (hclip k)⟩
  let w := fun k => (hW k).toW1pFunction
  have hzero (k : ℕ) : (w k).toW1pGraph ∈ (PDE.w10pGraphClosedSubmodule (p := q) hU).toSubmodule := by
    let K := closure U ∩ {x | ε k ≤ Metric.infDist x Uᶜ}
    have hK : IsCompact K := hUb.isCompact_closure.inter_right (isClosed_le continuous_const (Metric.continuous_infDist_pt Uᶜ))
    have hKU : K ⊆ U := fun x hx => by
      by_contra hn
      have hD := Metric.infDist_zero_of_mem (show x ∈ Uᶜ from hn)
      have hxe : ε k ≤ Metric.infDist x Uᶜ := hx.2
      rw [hD] at hxe
      exact (not_le_of_gt (hε k)) hxe
    apply mem_w10pGraph_of_compact_support hU hUb hp (w k) hK hKU
    · intro x hx hxK
      have hd : Metric.infDist x Uᶜ < ε k := lt_of_not_ge (fun h => hxK ⟨subset_closure hx,h⟩)
      simp [w,v,c,traceInteriorCutoff_eq_zero (hε k) hd.le]
    · intro x hx hxK
      have hd : Metric.infDist x Uᶜ < ε k := lt_of_not_ge (fun h => hxK ⟨subset_closure hx,h⟩)
      simp [w,G,c,traceInteriorCutoff_eq_zero (hε k) hd.le,lineDerivGradient_traceInteriorCutoff_eq_zero (hε k) (Or.inl hd)]
  have hEventually (x : Vec (n+1)) (hx : x ∈ U) : ∀ᶠ k in atTop,
      2*ε k < Metric.infDist x Uᶜ := by
    have hpos := (hU.isClosed_compl.notMem_iff_infDist_pos hne).1 (show x ∉ Uᶜ from by simpa using hx)
    apply (tendsto_order.1 (by simpa using tendsto_const_nhds.mul hεlim :
      Tendsto (fun k => 2*ε k) atTop (𝓝 0))).2 _ hpos
  have hvT : Tendsto (fun k => eLpNorm (v k-u.toFun) q μ) atTop (𝓝 0) := by
    apply PDE.tendsto_eLpNorm_sub_zero_of_tendsto_ae_of_dominated hq1 hqtop
      (fun k => (hVmem k).aestronglyMeasurable) u.memLp u.memLp
    · intro k
      exact Eventually.of_forall fun x => by
        change ‖c k x*u.toFun x‖ ≤ ‖u.toFun x‖
        rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (traceInteriorCutoff_mem_Icc U (ε k) x).1,Real.norm_eq_abs]
        exact mul_le_of_le_one_left (abs_nonneg _) (traceInteriorCutoff_mem_Icc U (ε k) x).2
    · filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
      exact tendsto_const_nhds.congr' ((hEventually x hx).mono fun k hk => by
        simp [v,c,traceInteriorCutoff_eq_one (hε k) hk.le])
  have hgT (j : Fin (n+1)) : Tendsto (fun k => eLpNorm (fun x => G k x j-u.grad x j) q μ) atTop (𝓝 0) := by
    apply PDE.tendsto_eLpNorm_sub_zero_of_tendsto_ae_of_dominated hq1 hqtop
      (fun k => ((hGmem k).eval j).aestronglyMeasurable) (u.gradMemLp j) (hbound j)
    · intro k
      filter_upwards [hGB k j] with x hx
      simpa only [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ |u.grad x j|+2*(L : ℝ) by positivity)] using hx
    · filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
      exact tendsto_const_nhds.congr' ((hEventually x hx).mono fun k hk => by
        simp [G,c,traceInteriorCutoff_eq_one (hε k) hk.le,
          lineDerivGradient_traceInteriorCutoff_eq_zero (hε k) (Or.inr hk)])
  apply (PDE.w10pGraphClosedSubmodule (p := q) hU).isClosed.mem_of_tendsto
    (PDE.W1pFunction.tendsto_toW1pGraph_of_tendsto_eLpNorm u w hvT hgT)
  exact Eventually.of_forall hzero

end QSH
