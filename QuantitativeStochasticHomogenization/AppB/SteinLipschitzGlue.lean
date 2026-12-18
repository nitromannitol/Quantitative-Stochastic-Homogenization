import QuantitativeStochasticHomogenization.AppB.SteinLipschitzBoundaryMatching

/-!
# Weak gluing across the Lipschitz interface

Use a smooth depth cutoff to make the exterior difference vanish in an
open neighborhood of the interior and boundary. The cutoff derivative
is controlled on its shrinking support by the Taylor estimate. Testing
and dominated convergence pass each derivative identity across the
interface.
-/

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology ContDiff
noncomputable section
namespace QSH.SteinLipschitz

variable {d : ℕ}

private def stripCutoff (H : Depth d) (t : ℝ) (y : Vec d) : ℝ :=
  depthCutoff H (sampleA H) (sampleB H) (t,y)

private theorem stripCutoff_smooth (H : Depth d) {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ (⊤ : ℕ∞) (stripCutoff H t) := by
  rw [← contDiffOn_univ]
  exact (depthCutoff_smooth H _ _).comp (contDiff_const.prodMk contDiff_id).contDiffOn
    (fun _ _ => ⟨ht,mem_univ _⟩)

private theorem stripCutoff_range (H : Depth d) (t : ℝ) (y : Vec d) :
    0 ≤ stripCutoff H t y ∧ stripCutoff H t y ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

private theorem stripCutoff_low (H : Depth d) {t : ℝ} (ht : 0 < t) {y : Vec d}
    (hy : H.h y < (sampleA H - H.L)*t) : stripCutoff H t =ᶠ[𝓝 y] fun _ => 0 := by
  have h := (abs_le.mp (smoothDepth_error H ht y)).2
  have hl : depthRatio H (t,y) < sampleA H :=
    (div_lt_iff₀ ht).mpr (by linarith)
  exact (continuousAt_const.prodMk continuousAt_id).tendsto.eventually
    (cutoff_low H (sampleAB H) ⟨ht,mem_univ _⟩ hl)

private theorem stripCutoff_high (H : Depth d) {t : ℝ} (ht : 0 < t) {y : Vec d}
    (hy : (sampleB H + H.L)*t < H.h y) : stripCutoff H t =ᶠ[𝓝 y] fun _ => 1 := by
  have h := (abs_le.mp (smoothDepth_error H ht y)).1
  have hh : sampleB H < depthRatio H (t,y) :=
    (lt_div_iff₀ ht).mpr (by linarith)
  exact (continuousAt_const.prodMk continuousAt_id).tendsto.eventually
    (cutoff_high H (sampleAB H) ⟨ht,mem_univ _⟩ hh)

private theorem stripCutoff_deriv (H : Depth d) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ t : ℝ, 0 < t → ∀ i : Fin d, ∀ y : Vec d,
      |coordinateDerivative i (stripCutoff H t) y| ≤ C * t⁻¹ := by
  obtain ⟨C,hC,hb⟩ := depthCutoff_deriv_bound H (sampleA_pos H).le (sampleAB H) 1 (by omega)
  refine ⟨C,hC,fun t ht i y => ?_⟩
  have h := spatialSection_deriv_bound ht (depthCutoff_smooth H (sampleA H) (sampleB H)) 1 y 0
  simp only [sub_zero,norm_iteratedFDeriv_one] at h
  have hb' := hb (t,y) ht
  simp only [norm_iteratedFDeriv_one,pow_one] at hb'
  rw [← Real.norm_eq_abs,coordinateDerivative]
  refine ((fderiv ℝ (stripCutoff H t) y).le_opNorm _).trans ?_
  have hvec : ‖(unitVector i : Vec d)‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_
    by_cases he : j=i <;> simp [unitVector,he]
  exact (mul_le_of_le_one_right (norm_nonneg _) hvec).trans (h.trans hb')

/-- A cutoff times the exterior error is a smooth whole-space function. -/
private theorem smoothedDifference_smooth (H : Depth d) (k : ℕ) {f : Vec d → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (l : List (Fin d)) {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y => stripCutoff H t y * exteriorDifference H k f l y) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ H.exterior
  · have he : exteriorDifference H k f l =ᶠ[𝓝 y]
        listDerivative l (fun x => exteriorIntegral H k f x-f x) :=
      Filter.eventuallyEq_of_mem (H.exterior_open.mem_nhds hy)
        (fun x hx => indicator_of_mem hx _)
    have hmul : (fun x => stripCutoff H t x * exteriorDifference H k f l x) =ᶠ[𝓝 y]
        fun x => stripCutoff H t x * listDerivative l (fun x => exteriorIntegral H k f x-f x) x :=
      he.mono fun x hx => congrArg (stripCutoff H t x * ·) hx
    exact ((stripCutoff_smooth H ht).contDiffAt.mul
      ((listDerivative_contDiffOn H.exterior_open
        ((exteriorIntegral_smooth_deriv H k hf.continuous.locallyIntegrable).1.sub hf.contDiffOn) l).contDiffAt
        (H.exterior_open.mem_nhds hy))).congr_of_eventuallyEq hmul
  · have hpos : 0 < (sampleA H-H.L)*t := mul_pos (sub_pos.mpr (sampleA_gt_L H)) ht
    have he := stripCutoff_low H ht ((le_of_not_gt hy).trans_lt hpos)
    have hzero : (fun y => stripCutoff H t y * exteriorDifference H k f l y) =ᶠ[𝓝 y] fun _ => 0 :=
      he.mono fun x hx => by
        change stripCutoff H t x * exteriorDifference H k f l x = 0
        rw [hx,zero_mul]
    exact contDiff_const.contDiffAt.congr_of_eventuallyEq hzero

private theorem smoothedDifference_deriv (H : Depth d) (k : ℕ) {f : Vec d → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (l : List (Fin d)) (i : Fin d) {t : ℝ} (ht : 0 < t) (y : Vec d) :
    coordinateDerivative i (fun x => stripCutoff H t x * exteriorDifference H k f l x) y =
      stripCutoff H t y * exteriorDifference H k f (i::l) y +
        coordinateDerivative i (stripCutoff H t) y * exteriorDifference H k f l y := by
  by_cases hy : y ∈ H.exterior
  · have he (l : List (Fin d)) : exteriorDifference H k f l =ᶠ[𝓝 y]
        listDerivative l (fun x => exteriorIntegral H k f x-f x) :=
      Filter.eventuallyEq_of_mem (H.exterior_open.mem_nhds hy)
        (fun x hx => indicator_of_mem hx _)
    have hmul : (fun x => stripCutoff H t x * exteriorDifference H k f l x) =ᶠ[𝓝 y]
        fun x => stripCutoff H t x * listDerivative l (fun x => exteriorIntegral H k f x-f x) x :=
      (he l).mono fun x hx => congrArg (stripCutoff H t x * ·) hx
    have hEq := hmul.fderiv_eq (𝕜 := ℝ)
    have hi := (listDerivative_contDiffOn H.exterior_open
      ((exteriorIntegral_smooth_deriv H k hf.continuous.locallyIntegrable).1.sub hf.contDiffOn) l).contDiffAt
        (H.exterior_open.mem_nhds hy)
    rw [coordinateDerivative,hEq]
    change fderiv ℝ (stripCutoff H t * listDerivative l (fun x => exteriorIntegral H k f x-f x)) y (unitVector i) = _
    rw [fderiv_mul ((stripCutoff_smooth H ht).differentiable (by simp) y)
      (hi.differentiableAt (by simp))]
    simp only [exteriorDifference,indicator_of_mem hy,listDerivative_cons,coordinateDerivative,
      _root_.add_apply,_root_.smul_apply,smul_eq_mul]
    ring
  · have hpos : 0 < (sampleA H-H.L)*t := mul_pos (sub_pos.mpr (sampleA_gt_L H)) ht
    have he := stripCutoff_low H ht ((le_of_not_gt hy).trans_lt hpos)
    have hzero : (fun y => stripCutoff H t y * exteriorDifference H k f l y) =ᶠ[𝓝 y] fun _ => 0 :=
      he.mono fun x hx => by
        change stripCutoff H t x * exteriorDifference H k f l x = 0
        rw [hx,zero_mul]
    rw [coordinateDerivative, hzero.fderiv_eq (𝕜 := ℝ)]
    simp [exteriorDifference,hy]

private theorem exteriorDifference_memLp (H : Depth d) {k : ℕ} {f : Vec d → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f) {p : ℝ} (hp : 1 < p)
    {l : List (Fin d)} (hl : l.length ≤ k) :
    MemLp (exteriorDifference H k f l) (ENNReal.ofReal p) volume := by
  obtain ⟨C,hC,hb⟩ := exteriorDerivative_memLp_bound H k l.length hl hp
  have hF := (hb hf hfc l rfl).1
  have hg0 : MemLp (listDerivative l f) (ENNReal.ofReal p) volume :=
    (contDiff_listDerivative hf l).continuous.memLp_of_hasCompactSupport
      (listDerivative_smooth hf hfc l).2.1
  have hg := hg0.indicator H.exterior_open.measurableSet
  convert hF.sub hg using 1
  funext y
  by_cases hy : y ∈ H.exterior
  · simp only [exteriorDifference,exteriorDerivative,indicator_of_mem hy,Pi.sub_apply]
    have hS := (exteriorIntegral_smooth_deriv H k hf.continuous.locallyIntegrable).1
    have h1 := listDerivative_ofFn_on H.exterior_open (hS.sub hf.contDiffOn) l.length l.get y hy
    have h2 := listDerivative_ofFn_on H.exterior_open hS l.length l.get y hy
    have h3 := listDerivative_ofFn hf l.length l.get y
    rw [List.ofFn_get] at h1 h2 h3
    rw [h1,h2,h3,fun_iteratedFDeriv_sub_apply
      ((hS.contDiffAt (H.exterior_open.mem_nhds hy)).of_le (by simp)) (hf.contDiffAt.of_le (by simp))]
    rfl
  · simp [exteriorDifference,exteriorDerivative,hy]

/-- All weak derivatives of the exterior error through order k glue by
smooth cutoff and dominated convergence. -/
theorem exteriorDifference_weak (H : Depth d) {k : ℕ} {f : Vec d → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f) {l : List (Fin d)} (hl : l.length < k)
    (i : Fin d) : HasWeakPartialDerivative univ i (exteriorDifference H k f l) (exteriorDifference H k f (i::l)) := by
  let F := exteriorDifference H k f l
  let G := exteriorDifference H k f (i::l)
  have hF : MemLp F 2 volume := by
    simpa [F] using exteriorDifference_memLp H hf hfc (p := 2) (by norm_num) hl.le
  have hG : MemLp G 2 volume := by
    simpa [G] using exteriorDifference_memLp H hf hfc (p := 2) (by norm_num) (l := i::l) (by simp; omega)
  refine ⟨(hF.locallyIntegrable (by norm_num)).locallyIntegrableOn univ,
    (hG.locallyIntegrable (by norm_num)).locallyIntegrableOn univ,fun ψ hψ => ?_⟩
  obtain ⟨C,hC,hdec⟩ := exteriorDifference_decay H (by omega) l hl hf hfc
  obtain ⟨D,hD,hder⟩ := stripCutoff_deriv H
  let t : ℕ → ℝ := fun n => 1 / ((n:ℝ)+1)
  have ht (n : ℕ) : 0 < t n := by dsimp [t]; positivity
  have ht1 (n : ℕ) : t n ≤ 1 := by
    dsimp [t]
    exact (div_le_one (by positivity)).mpr (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])
  have ht0 : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let J := sampleB H + H.L
  have hJ : 0 < J := by dsimp [J,sampleB]; have := sampleA_pos H; positivity
  have herr (n : ℕ) (y : Vec d) : |coordinateDerivative i (stripCutoff H (t n)) y * F y| ≤
      D*C*J^(k-l.length) := by
    by_cases hy : y ∈ H.exterior
    · by_cases hh : J*t n < H.h y
      · have he := stripCutoff_high H (ht n) hh
        rw [coordinateDerivative, he.fderiv_eq (𝕜 := ℝ)]
        simpa using (show 0 ≤ D*C*J^(k-l.length) from mul_nonneg (mul_nonneg hD hC) (pow_nonneg hJ.le _))
      · rw [abs_mul]
        refine (mul_le_mul (hder (t n) (ht n) i y) ((hdec y hy).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by exact le_of_lt hy) (le_of_not_gt hh) _) hC)) (abs_nonneg _) (by positivity)).trans ?_
        have hn : 1 ≤ k-l.length := by omega
        rw [mul_pow,show k-l.length = (k-l.length-1)+1 by omega,pow_succ (t n)]
        calc _ = D*C*J^(k-l.length-1+1) * (t n)^(k-l.length-1) := by field_simp [(ht n).ne']
          _ ≤ _ := by
            rw [show k-l.length-1+1 = k-l.length by omega]
            exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (ht n).le (ht1 n))
    · simpa [F,exteriorDifference,hy] using
        (show 0 ≤ D*C*J^(k-l.length) from mul_nonneg (mul_nonneg hD hC) (pow_nonneg hJ.le _))
  have hθ (y : Vec d) : (∀ᶠ n in atTop, stripCutoff H (t n) y * F y = F y) ∧
      (∀ᶠ n in atTop, stripCutoff H (t n) y * G y + coordinateDerivative i (stripCutoff H (t n)) y * F y = G y) := by
    by_cases hy : y ∈ H.exterior
    · have hnear : J*0 < H.h y := by rw [mul_zero]; exact hy
      have hh : ∀ᶠ n in atTop, J*t n < H.h y :=
        (ht0.const_mul J).eventually (gt_mem_nhds hnear)
      constructor
      · filter_upwards [hh] with n hn
        rw [(stripCutoff_high H (ht n) hn).eq_of_nhds,one_mul]
      · filter_upwards [hh] with n hn
        have he := stripCutoff_high H (ht n) hn
        rw [he.eq_of_nhds,one_mul,coordinateDerivative,he.fderiv_eq]
        simp
    · simp [F,G,exteriorDifference,hy]
  have hψ0 : Integrable ψ := hψ.1.continuous.integrable_of_hasCompactSupport hψ.2.1
  have hψi : MemLp ψ 2 volume := hψ.1.continuous.memLp_of_hasCompactSupport hψ.2.1
  have hDψ := isSpatialTest_coordinateDerivative hψ i
  have hDψi : MemLp (coordinateDerivative i ψ) 2 volume := hDψ.1.continuous.memLp_of_hasCompactSupport hDψ.2.1
  let Fn := fun n y => stripCutoff H (t n) y * F y
  let Gn := fun n y => stripCutoff H (t n) y * G y + coordinateDerivative i (stripCutoff H (t n)) y * F y
  have hFn (n : ℕ) := smoothedDifference_smooth H k hf l (ht n)
  have hGn (n : ℕ) : coordinateDerivative i (Fn n) = Gn n :=
    funext fun x => smoothedDifference_deriv H k hf l i (ht n) x
  have hL : Tendsto (fun n => ∫ y, Fn n y * coordinateDerivative i ψ y) atTop
      (𝓝 (∫ y, F y * coordinateDerivative i ψ y)) := by
    refine tendsto_integral_of_dominated_convergence (fun y => |F y * coordinateDerivative i ψ y|)
      (fun n => (hFn n).continuous.aestronglyMeasurable.mul hDψi.aestronglyMeasurable)
      (hF.integrable_mul hDψi).norm (fun n => Eventually.of_forall fun y => ?_) (Eventually.of_forall fun y => ?_)
    · change |stripCutoff H (t n) y * F y * coordinateDerivative i ψ y| ≤ _
      rw [mul_assoc,abs_mul,abs_of_nonneg (stripCutoff_range H (t n) y).1]
      exact mul_le_of_le_one_left (abs_nonneg _) (stripCutoff_range H (t n) y).2
    · have he : (fun n => Fn n y * coordinateDerivative i ψ y) =ᶠ[atTop]
          fun _ => F y * coordinateDerivative i ψ y :=
        (hθ y).1.mono fun n hn => congrArg (· * coordinateDerivative i ψ y) hn
      exact tendsto_const_nhds.congr' he.symm
  have hR : Tendsto (fun n => ∫ y, Gn n y * ψ y) atTop (𝓝 (∫ y, G y * ψ y)) := by
    refine tendsto_integral_of_dominated_convergence (fun y => |G y*ψ y|+(D*C*J^(k-l.length))*|ψ y|)
      (fun n => by
        have hc : Continuous (Gn n) := by
          rw [← hGn n]
          exact continuous_coordinateDerivative ((hFn n).of_le (by simp)) i
        exact hc.aestronglyMeasurable.mul hψi.aestronglyMeasurable) ((hG.integrable_mul hψi).norm.add (hψ0.norm.const_mul _))
      (fun n => Eventually.of_forall fun y => ?_) (Eventually.of_forall fun y => ?_)
    · change |(stripCutoff H (t n) y * G y + coordinateDerivative i (stripCutoff H (t n)) y * F y) * ψ y| ≤ _
      rw [add_mul]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [mul_assoc,abs_mul,abs_of_nonneg (stripCutoff_range H (t n) y).1]
        exact mul_le_of_le_one_left (abs_nonneg _) (stripCutoff_range H (t n) y).2
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (herr n y) (abs_nonneg _)
    · have he : (fun n => Gn n y * ψ y) =ᶠ[atTop] fun _ => G y * ψ y :=
        (hθ y).2.mono fun n hn => congrArg (· * ψ y) hn
      exact tendsto_const_nhds.congr' he.symm
  have he (n : ℕ) : (∫ y, Fn n y * coordinateDerivative i ψ y) = -∫ y, Gn n y * ψ y := by
    have h := (hasWeakGradient_of_contDiff (U := univ) (hFn n) i).2.2 ψ hψ
    simp only [Measure.restrict_univ] at h
    change (∫ x, Fn n x * coordinateDerivative i ψ x) =
      -∫ x, coordinateDerivative i (Fn n) x * ψ x at h
    rw [hGn n] at h
    exact h
  simpa only [Measure.restrict_univ] using tendsto_nhds_unique hL ((hR.neg).congr (fun n => (he n).symm))

end QSH.SteinLipschitz
