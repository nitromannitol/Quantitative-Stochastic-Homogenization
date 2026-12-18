import QuantitativeStochasticHomogenization.AppB.TraceLiftLocalBound

/-!
# Lipschitz representatives of lifts of smooth boundary data

The convolution in fixed kernel coordinates has a Lipschitz representative
on the closed half-space for bounded Lipschitz data. This representative
takes the actual boundary value also at height zero. It supplies the
zero-boundary approximation argument without using normal-slice Hardy
bounds for arbitrary Sobolev data.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Matrix
noncomputable section
namespace QSH
open PDE.TraceLane
variable {n : ℕ}

/-- Product of two bounded Lipschitz real-valued functions. -/
theorem exists_lipschitzWith_mul_of_bounded {X : Type*} [PseudoMetricSpace X]
    {f g : X → ℝ} {K L : ℝ≥0} (hf : LipschitzWith K f) (hg : LipschitzWith L g)
    {M B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B) (hfB : ∀ x, |f x| ≤ M)
    (hgB : ∀ x, |g x| ≤ B) :
    ∃ C : ℝ≥0, LipschitzWith C (fun x => f x*g x) := by
  refine ⟨(M*(L : ℝ)+B*(K : ℝ)).toNNReal, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [Real.coe_toNNReal _ (by positivity),Real.dist_eq]
  calc |f x*g x-f y*g y| = |f x*(g x-g y)+(f x-f y)*g y| := by congr 1; ring
    _ ≤ |f x| *|g x-g y| +|f x-f y| *|g y| := by
      simpa only [abs_mul] using abs_add_le (f x*(g x-g y)) ((f x-f y)*g y)
    _ ≤ M*((L : ℝ)*dist x y)+((K : ℝ)*dist x y)*B := by
      exact add_le_add (mul_le_mul (hfB x) (by simpa only [Real.dist_eq] using hg.dist_le_mul x y)
        (abs_nonneg _) hM) (mul_le_mul (by simpa only [Real.dist_eq] using hf.dist_le_mul x y)
        (hgB y) (abs_nonneg _) (by positivity))
    _ = _ := by ring

/-- The dilation in the convolution can be transferred to the input
rather than the kernel. -/
theorem dilConv_eq_fixedKernel (g : Vec n → ℝ) (x : Vec n) {t : ℝ} (ht : 0 < t) :
    dilConv n (extKernel n) g (x,t) = ∫ z, extKernel n z * g (x-t • z) := by
  let F := fun z : Vec n => extKernel n z * g (x-t • z)
  let H := fun w : Vec n => dil n (extKernel n) w t * g (x-w)
  have hH : (fun z => H (t • z)) = fun z => (t⁻¹)^n * F z := by
    funext z
    simp only [H,F,dil,smul_smul,inv_mul_cancel₀ ht.ne',one_smul]
    ring
  have hScale := Measure.integral_comp_smul_of_nonneg (volume : Measure (Vec n)) H t (hR := ht.le)
  rw [hH, integral_const_mul] at hScale
  simp only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin,smul_eq_mul, ← inv_pow] at hScale
  have hE : ∫ z, F z = ∫ z, H z := mul_left_cancel₀ (pow_ne_zero _ (inv_ne_zero ht.ne')) hScale
  have he : dilConv n (extKernel n) g (x,t) = ∫ z, H z := by
    rw [← integral_sub_left_eq_self H volume x]
    apply integral_congr_ae
    exact Eventually.of_forall fun z => by simp [H]
  exact he.trans hE.symm

/-- A continuous ambient representative for the fixed-kernel lift. -/
def traceModelContinuous (g : Vec n → ℝ) (z : Vec n × ℝ) : ℝ :=
  extCutoff (max 0 z.2) * ∫ w, extKernel n w * g (z.1-max 0 z.2 • w)

theorem traceModelContinuous_eq_modelExt (g : Vec n → ℝ) (z : Vec n × ℝ) (hz : 0 < z.2) :
    traceModelContinuous g z = modelExt n g z := by
  rw [traceModelContinuous, max_eq_right hz.le, modelExt, ite_eq_left hz, dilConv_eq_fixedKernel g z.1 hz]

theorem traceModelContinuous_zero (g : Vec n → ℝ) (v : Vec n) :
    traceModelContinuous g (v,0) = g v := by
  simp only [traceModelContinuous, max_self, zero_smul, sub_zero,
    extCutoff_eq_one (by norm_num : (0 : ℝ) ≤ 1/2), one_mul, integral_mul_const,
    extKernel_integral]

/-- A bounded Lipschitz datum gives a bounded Lipschitz lift on the entire
ambient product, including positive and nonpositive heights. -/
theorem exists_lipschitzWith_traceModelContinuous {g : Vec n → ℝ} {L : ℝ≥0}
    (hg : LipschitzWith L g) {M : ℝ} (hM : 0 ≤ M) (hMb : ∀ v, |g v| ≤ M) :
    ∃ C : ℝ≥0, LipschitzWith C (traceModelContinuous g) ∧ ∀ z, |traceModelContinuous g z| ≤ M := by
  let F := fun z : Vec n × ℝ => ∫ w, extKernel n w * g (z.1-max 0 z.2 • w)
  have hInt (z : Vec n × ℝ) : Integrable (fun w => extKernel n w * g (z.1-max 0 z.2 • w)) := by
    have hc : Continuous (fun w : Vec n => z.1-max 0 z.2 • w) :=
      by fun_prop
    have hm : Continuous (fun w : Vec n => extKernel n w * g (z.1-max 0 z.2 • w)) :=
      (continuous_extKernel n).mul (hg.continuous.comp hc)
    refine ((extKernel_integrable n).mul_const M).mono' hm.aestronglyMeasurable ?_
    exact Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (extKernel_nonneg n w)]
      exact mul_le_mul_of_nonneg_left (hMb _) (extKernel_nonneg n w)
  have hFb (z : Vec n × ℝ) : |F z| ≤ M := by
    calc |F z| ≤ ∫ w, |extKernel n w * g (z.1-max 0 z.2 • w)| := by
          simpa only [F,Real.norm_eq_abs] using
            (norm_integral_le_integral_norm (fun w : Vec n => extKernel n w * g (z.1-max 0 z.2 • w)))
      _ ≤ ∫ w, extKernel n w*M := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
          ((extKernel_integrable n).mul_const _) (Eventually.of_forall fun w => ?_)
        change |extKernel n w * g (z.1-max 0 z.2 • w)| ≤ extKernel n w*M
        rw [abs_mul,abs_of_nonneg (extKernel_nonneg n w)]
        exact mul_le_mul_of_nonneg_left (hMb _) (extKernel_nonneg n w)
      _ = _ := by rw [integral_mul_const,extKernel_integral,one_mul]
  have hmax (s t : ℝ) : |max 0 s-max 0 t| ≤ |s-t| := by
    rw [max_comm 0 s,max_comm 0 t]
    exact abs_max_sub_max_le_abs s t 0
  have hF : LipschitzWith (2*L) F := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq]
    have hI : F x-F y = ∫ w, extKernel n w *
        (g (x.1-max 0 x.2 • w)-g (y.1-max 0 y.2 • w)) := by
      simp_rw [mul_sub,integral_sub (hInt x) (hInt y)]
      rfl
    rw [hI]
    have hP (w : Vec n) : |extKernel n w *
        (g (x.1-max 0 x.2 • w)-g (y.1-max 0 y.2 • w))| ≤
        extKernel n w *((2*(L : ℝ))*dist x y) := by
      by_cases hw : 1 < PDE.vecEuclideanNorm w
      · simp [extKernel_eq_zero_of_one_lt n hw]
      · rw [abs_mul,abs_of_nonneg (extKernel_nonneg n w)]
        apply mul_le_mul_of_nonneg_left _ (extKernel_nonneg n w)
        have hw1 : ‖w‖ ≤ 1 := (PDE.norm_le_vecEuclideanNorm w).trans (not_lt.1 hw)
        have hdist : dist (x.1-max 0 x.2 • w) (y.1-max 0 y.2 • w) ≤ 2*dist x y := by
          rw [dist_eq_norm, show x.1-max 0 x.2 • w-(y.1-max 0 y.2 • w) =
            (x.1-y.1)-(max 0 x.2-max 0 y.2) • w by rw [sub_smul]; abel]
          calc _ ≤ ‖x.1-y.1‖ + ‖(max 0 x.2-max 0 y.2) • w‖ := norm_sub_le _ _
            _ ≤ dist x y + dist x y := by
              rw [norm_smul,Real.norm_eq_abs,← dist_eq_norm]
              refine add_le_add (by rw [Prod.dist_eq]; exact le_max_left _ _) ?_
              calc _ ≤ |max 0 x.2-max 0 y.2| *1 := mul_le_mul_of_nonneg_left hw1 (abs_nonneg _)
                _ ≤ dist x y := by rw [mul_one]; exact (hmax _ _).trans ((Real.dist_eq _ _).symm.le.trans (by rw [Prod.dist_eq]; exact le_max_right _ _))
            _ = _ := by ring
        calc _ = dist (g (x.1-max 0 x.2 • w)) (g (y.1-max 0 y.2 • w)) := (Real.dist_eq _ _).symm
          _ ≤ (L : ℝ)*dist (x.1-max 0 x.2 • w) (y.1-max 0 y.2 • w) := hg.dist_le_mul _ _
          _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hdist L.2]
    calc
      _ ≤ ∫ w, |extKernel n w*(g (x.1-max 0 x.2 • w)-g (y.1-max 0 y.2 • w))| := by
        simpa only [Real.norm_eq_abs] using
          (norm_integral_le_integral_norm (fun w : Vec n => extKernel n w *
            (g (x.1-max 0 x.2 • w)-g (y.1-max 0 y.2 • w))))
      _ ≤ ∫ w, extKernel n w *((2*(L : ℝ))*dist x y) :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
          ((extKernel_integrable n).mul_const _) (Eventually.of_forall hP)
      _ = _ := by rw [integral_mul_const,extKernel_integral,one_mul]; push_cast; ring
  obtain ⟨B,hB,hBb⟩ := exists_deriv_extCutoff_bound
  have hCut : LipschitzWith B.toNNReal extCutoff := by
    apply lipschitzWith_of_nnnorm_deriv_le (extCutoff_contDiff.differentiable one_ne_zero)
    intro t
    change ‖deriv extCutoff t‖₊ ≤ B.toNNReal
    exact_mod_cast (show ‖deriv extCutoff t‖ ≤ (B.toNNReal : ℝ) by
      rw [Real.coe_toNNReal _ hB,Real.norm_eq_abs]
      exact hBb t)
  have hZ : LipschitzWith 1 (fun z : Vec n × ℝ => max 0 z.2) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq,NNReal.coe_one,one_mul]
    exact (hmax _ _).trans ((Real.dist_eq _ _).symm.le.trans (by rw [Prod.dist_eq]; exact le_max_right _ _))
  have hCutZ : LipschitzWith B.toNNReal (fun z : Vec n × ℝ => extCutoff (max 0 z.2)) := by
    simpa only [mul_one,Function.comp_def] using hCut.comp hZ
  have hCut1 (z : Vec n × ℝ) : |extCutoff (max 0 z.2)| ≤ 1 := by
    rw [abs_of_nonneg (extCutoff_nonneg _)]
    exact extCutoff_le_one _
  obtain ⟨C,hC⟩ := exists_lipschitzWith_mul_of_bounded hCutZ hF zero_le_one hM hCut1 hFb
  refine ⟨C,hC,fun z => ?_⟩
  rw [traceModelContinuous,abs_mul]
  exact (mul_le_mul (hCut1 z) (hFb z) (abs_nonneg _) zero_le_one).trans_eq (one_mul M)

/-- A chart lift of globally C¹ boundary data has a Lipschitz representative
on the ambient space, agreeing with its Sobolev values in the domain and
with the prescribed localized data on the boundary. -/
theorem exists_lipschitzRepresentative_traceLocalModel
    {U N : Set (Vec (n+1))} (hU : IsLipschitzDomain U)
    (hN : IsOpen N) {Q : Mat (n+1)} (hQ : Q ∈ Matrix.orthogonalGroup (Fin (n+1)) ℝ)
    {i : Fin (n+1)} {γ : ({j : Fin (n+1) // j ≠ i} → ℝ) → ℝ}
    {L : ℝ≥0} (hγ : LipschitzWith L γ) (hUN : U ∩ N = chartRegion Q i γ ∩ N)
    {ζ θ : Vec (n+1) → ℝ} (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ)
    (hζK : HasCompactSupport ζ) (hζN : tsupport ζ ⊆ N)
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hθK : HasCompactSupport θ) (hθN : tsupport θ ⊆ N)
    (hθ1 : ∀ x ∈ tsupport ζ, θ x = 1)
    {g : Vec (n+1) → ℝ} (hg : ContDiff ℝ 1 g) :
    let Φ := levelGraph Q i γ 0
    let A := Φ ⁻¹' (frontier U ∩ N)
    let w := localizedTracePullback Φ A (ζ ∘ Φ) g
    ∃ (C : ℝ≥0) (u : Vec (n+1) → ℝ), LipschitzWith C u ∧
      EqOn u (traceLocalLift Q i γ θ (traceFlatModel i w)) U ∧
      EqOn u (fun x => ζ x*g x) (frontier U) := by
  let Φ := levelGraph Q i γ 0
  let A := Φ ⁻¹' (frontier U ∩ N)
  let w := localizedTracePullback Φ A (ζ ∘ Φ) g
  let a := fun x => ζ x*g x
  have ha : ContDiff ℝ 1 a := (hζ.of_le (by exact_mod_cast le_top)).mul hg
  have haK : HasCompactSupport a := hζK.mul_right
  obtain ⟨Ma,hMa,hMaB⟩ := exists_abs_le_of_hasCompactSupport ha.continuous haK
  obtain ⟨La,hLa⟩ := ha.lipschitzWith_of_hasCompactSupport haK one_ne_zero
  have hw : w = a ∘ Φ := by
    funext v
    by_cases hv : v ∈ A
    · simp [w,a,localizedTracePullback,hv]
    · have hvN : Φ v ∉ N := fun hm =>
        hv ⟨levelGraph_mem_frontier_of_mem_chart hU.1 hN hQ hγ hUN hm,hm⟩
      have hζ0 := image_eq_zero_of_notMem_tsupport (fun ht => hvN (hζN ht))
      simp [w,a,localizedTracePullback,hv,hζ0]
  have hwLip : LipschitzWith (La*chartLipschitzConst (n+1) L) w := by
    rw [hw]
    exact hLa.comp (lipschitzWith_levelGraph_zero hQ hγ)
  have hwB (v : Vec n) : |w v| ≤ Ma := by rw [hw]; exact hMaB _
  obtain ⟨C,hC,hCB⟩ := exists_lipschitzWith_traceModelContinuous hwLip hMa hwB
  let R := LinearMap.toContinuousLinearMap (Matrix.mulVecLin Q)
  have hR : LipschitzWith ‖R‖₊ (fun x : Vec (n+1) => Q *ᵥ x) := R.lipschitzWith
  have hF : LipschitzWith ((1+L)*‖R‖₊) (chartFlatten Q i γ) :=
    (lipschitzWith_chartShear_neg hγ).comp hR
  have hSplit : LipschitzWith ‖traceSplitCLM i‖₊ (traceSplit i) := (traceSplitCLM i).lipschitzWith
  let v := fun x => traceModelContinuous w (traceSplit i (chartFlatten Q i γ x))
  have hv : LipschitzWith (C*(‖traceSplitCLM i‖₊*((1+L)*‖R‖₊))) v :=
    hC.comp (hSplit.comp hF)
  obtain ⟨Mθ,hMθ,hMθB⟩ := exists_abs_le_of_hasCompactSupport hθ.continuous hθK
  obtain ⟨Lθ,hLθ⟩ := hθ.lipschitzWith_of_hasCompactSupport hθK (by simp)
  obtain ⟨K,hK⟩ := exists_lipschitzWith_mul_of_bounded hLθ hv hMθ hMa hMθB (fun x => hCB _)
  refine ⟨K,fun x => θ x*v x,hK,?_,?_⟩
  · intro x hx
    by_cases hxN : x ∈ N
    · have hpos : chartFlatten Q i γ x ∈ traceFlatHalf i := by
        rw [← mem_preimage,chartFlatten_preimage_traceFlatHalf]
        exact (show x ∈ chartRegion Q i γ ∩ N from hUN ▸ ⟨hx,hxN⟩).1
      have hpos' : 0 < (traceSplit i (chartFlatten Q i γ x)).2 := hpos
      simp only [v,traceLocalLift,traceFlatModel]
      rw [traceModelContinuous_eq_modelExt w _ hpos']
    · have hzero := image_eq_zero_of_notMem_tsupport (fun ht => hxN (hθN ht))
      simp [v,traceLocalLift,hzero]
  · intro x hx
    by_cases hxN : x ∈ N
    · obtain ⟨y,rfl⟩ := frontier_inter_subset_range_levelGraph_zero hU.1 hN hQ hγ hUN ⟨hx,hxN⟩
      dsimp [v]
      rw [traceFlatModel_chartFlatten_levelGraph hQ hγ y, traceModelContinuous_zero,hw]
      by_cases hz : Φ y ∈ tsupport ζ
      · rw [hθ1 _ hz,one_mul]
        rfl
      · have hζ0 : ζ (Φ y) = 0 := image_eq_zero_of_notMem_tsupport hz
        change θ (Φ y) * a (Φ y) = ζ (Φ y) * g (Φ y)
        simp only [a,hζ0,zero_mul,mul_zero]
    · have hθ0 := image_eq_zero_of_notMem_tsupport (fun ht => hxN (hθN ht))
      have hζ0 := image_eq_zero_of_notMem_tsupport (fun ht => hxN (hζN ht))
      simp [hθ0,hζ0]

end QSH
