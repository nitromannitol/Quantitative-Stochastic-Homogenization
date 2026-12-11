import QuantitativeStochasticHomogenization.AppE.PropositionE3Truncation

/-!
# Proposition E.3: the extension by zero of `(u - k)₊` is in `H¹_par` of the cylinder

Armstrong–Kuusi–Mourrat, Appendix E, Proposition E.3 (AKM.txt 30267–30289). Filled gap: the book
proves E.3 in one sentence by the parabolic De Giorgi–Nash–Moser theory. Near the lateral
boundary that theory applies the weak Harnack inequality to `M - k - w` on
`B_r(c) × (T - r², T]`, where `w = 1_U (u - k)₊` and `ψ ≤ k` there. This file puts `w` and
`M - k - w` in `H¹_par` of that cylinder (`PDE.ParH1Function`):

* `truncPar`: `w` with the gradient `1_U 1_{u > k} ∇u`;
* `constSubPar`: `m - v` for an element `v` of `H¹_par` of a set of finite measure.

CORRESPONDENCE: no line of AKM states these lemmas; they are inputs of the weak Harnack
inequality behind AKM.txt 30288–30289.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

noncomputable section

namespace QSH

namespace E3

variable {d : ℕ} {Λ : ℝ}

/-! ## Pointwise facts -/

theorem truncExt_slice {U : Set (Vec d)} {t₀ t₁ : ℝ} (u : Vec d × ℝ → ℝ) (k : ℝ) {t : ℝ}
    (ht : t ∈ Ioo t₀ t₁) (x : Vec d) :
    truncExt U t₀ t₁ u k (x, t) = U.indicator (fun y => max (u (y, t) - k) 0) x := by
  by_cases hx : x ∈ U
  · rw [truncExt, indicator_of_mem (show (x, t) ∈ U ×ˢ Ioo t₀ t₁ from ⟨hx, ht⟩),
      indicator_of_mem hx]
  · rw [truncExt, indicator_of_notMem (show (x, t) ∉ U ×ˢ Ioo t₀ t₁ from fun h => hx h.1),
      indicator_of_notMem hx]

theorem truncExtGrad_apply (U : Set (Vec d)) (t₀ t₁ : ℝ) (u : Vec d × ℝ → ℝ)
    (Du : Vec d × ℝ → Vec d) (k : ℝ) (z : Vec d × ℝ) (i : Fin d) :
    truncExtGrad U t₀ t₁ u Du k z i =
      (U ×ˢ Ioo t₀ t₁).indicator (fun z => (if 0 < u z - k then (1 : ℝ) else 0) * Du z i) z := by
  by_cases hz : z ∈ U ×ˢ Ioo t₀ t₁
  · rw [truncExtGrad, indicator_of_mem hz, indicator_of_mem hz, Pi.smul_apply, smul_eq_mul]
  · rw [truncExtGrad, indicator_of_notMem hz, indicator_of_notMem hz, Pi.zero_apply]

theorem abs_truncExt_le {U : Set (Vec d)} {t₀ t₁ : ℝ} (ψ u : Vec d × ℝ → ℝ) (k : ℝ)
    {c : Vec d} {r S T : ℝ}
    (hψk : ∀ z ∈ U ×ˢ Ioc S T, z.1 ∈ ball c r → ψ z ≤ k)
    {z : Vec d × ℝ} (hz : z ∈ ball c r ×ˢ Ioc S T) :
    |truncExt U t₀ t₁ u k z| ≤ (U ×ˢ Ioo t₀ t₁).indicator (fun z => |u z - ψ z|) z := by
  by_cases hzU : z ∈ U ×ˢ Ioo t₀ t₁
  · rw [truncExt, indicator_of_mem hzU, indicator_of_mem hzU, abs_of_nonneg (le_max_right _ _)]
    exact posPart_le_of_le (hψk z ⟨hzU.1, hz.2⟩ hz.1)
  · rw [truncExt, indicator_of_notMem hzU, indicator_of_notMem hzU, abs_zero]

theorem abs_ind_mul_le (s g : ℝ) : |(if 0 < s then (1 : ℝ) else 0) * g| ≤ |g| := by
  split_ifs <;> simp

/-! ## The fields of `H¹_par` -/

section Fields

variable {U : Set (Vec d)} {t₀ t₁ : ℝ} (ψ u : PDE.ParH1Function U (Ioo t₀ t₁)) (k : ℝ)
  {c : Vec d} {r S T : ℝ}

theorem memLp_truncExt (hUm : MeasurableSet U)
    (hψk : ∀ z ∈ U ×ˢ Ioc S T, z.1 ∈ ball c r → ψ.toFun z ≤ k) :
    MemLp (truncExt U t₀ t₁ u.toFun k) 2 (volume.restrict (ball c r ×ˢ Ioc S T)) := by
  have hS : MeasurableSet (U ×ˢ Ioo t₀ t₁) := hUm.prod measurableSet_Ioo
  have hn := (u.memL2.sub ψ.memL2).norm
  simp only [Pi.sub_apply, Real.norm_eq_abs] at hn
  have hg : MemLp ((U ×ˢ Ioo t₀ t₁).indicator fun z => |u.toFun z - ψ.toFun z|) 2 volume :=
    (memLp_indicator_iff_restrict hS).2 hn
  have hm : AEStronglyMeasurable (truncExt U t₀ t₁ u.toFun k) volume :=
    (aestronglyMeasurable_indicator_iff hS).2
      (((u.memL2.aestronglyMeasurable.aemeasurable.sub_const k).max
        aemeasurable_const).aestronglyMeasurable)
  refine (hg.restrict _).mono' hm.restrict ?_
  refine (ae_restrict_iff' ((isOpen_eball c r).measurableSet.prod measurableSet_Ioc)).2
    (ae_of_all _ fun z hz => ?_)
  rw [Real.norm_eq_abs]
  exact abs_truncExt_le ψ.toFun u.toFun k hψk hz

theorem memLp_truncExtGrad (hUm : MeasurableSet U) (S : Set (Vec d × ℝ)) (i : Fin d) :
    MemLp (fun z => truncExtGrad U t₀ t₁ u.toFun u.grad k z i) 2 (volume.restrict S) := by
  have hS : MeasurableSet (U ×ˢ Ioo t₀ t₁) := hUm.prod measurableSet_Ioo
  have e : (fun z => truncExtGrad U t₀ t₁ u.toFun u.grad k z i) =
      (U ×ˢ Ioo t₀ t₁).indicator
        (fun z => (if 0 < u.toFun z - k then (1 : ℝ) else 0) * u.grad z i) :=
    funext fun z => truncExtGrad_apply U t₀ t₁ u.toFun u.grad k z i
  rw [e]
  have hn := (u.gradMemL2 i).norm
  simp only [Real.norm_eq_abs] at hn
  have hm : AEStronglyMeasurable
      (fun z => (if 0 < u.toFun z - k then (1 : ℝ) else 0) * u.grad z i)
      (volume.restrict (U ×ˢ Ioo t₀ t₁)) :=
    (measurable_ind_pos.comp_aemeasurable
      (u.memL2.aestronglyMeasurable.aemeasurable.sub_const k)).aestronglyMeasurable.mul
      (u.gradMemL2 i).aestronglyMeasurable
  have h := hn.mono' hm (ae_of_all _ fun z => by
    rw [Real.norm_eq_abs]
    exact abs_ind_mul_le _ _)
  exact ((memLp_indicator_iff_restrict hS).2 h).restrict S

theorem memLp_truncExt_slice (hd : 1 ≤ d) (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ)
    (hUL : IsLipschitzDomain U) (hb : Bornology.IsBounded U)
    (hu : IsParabolicSolution a U (Ioo t₀ t₁) u (fun _ => 0))
    (hD : IsParabolicDirichletZero U t₀ t₁ (fun z => u.toFun z - ψ.toFun z)
      (fun z => u.grad z - ψ.grad z))
    (hr : 0 < r) (hT0 : t₀ ≤ S) (hT1 : T < t₁)
    (hψk : ∀ z ∈ U ×ˢ Ioc S T, z.1 ∈ ball c r → ψ.toFun z ≤ k)
    {t : ℝ} (ht : t ∈ Ioc S T) {K : Set (Vec d)} (hK : IsCompact K)
    (hKB : K ⊆ ball c r) :
    MemLp (fun x => truncExt U t₀ t₁ u.toFun k (x, t)) 2 (volume.restrict K) := by
  have hU := hUL.1
  have hUm : MeasurableSet U := hU.measurableSet
  have hne : (Uᶜ).Nonempty := by
    have : Nontrivial (Vec d) := by
      have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
      infer_instance
    by_contra hc
    rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hc
    rw [hc] at hb
    exact NormedSpace.unbounded_univ ℝ (Vec d) hb
  have htI : t ∈ Ioo t₀ t₁ := ⟨hT0.trans_lt ht.1, ht.2.trans_lt hT1⟩
  obtain ⟨s, hs0, hsr, hKs⟩ := exists_ball_of_isCompact hK hr hKB
  obtain ⟨η, hη, -, hηB, hη01, hη1, hηg⟩ := exists_ball_cutoff' c hs0 hsr
  obtain ⟨σ, hσ, B, hBt, hBd⟩ := exists_slice_bound hd hΛ a hUL hb ψ u hu hD k hT0 hT1 hψk hη
    hηB hη01 hηg ht.1 ht.2
  have hB := hBd t ⟨hσ.2, ht.2⟩
  have hslice : (fun x => truncExt U t₀ t₁ u.toFun k (x, t)) =
      U.indicator (fun y => max (u.toFun (y, t) - k) 0) :=
    funext (truncExt_slice u.toFun k htI)
  rw [hslice]
  have hm : AEStronglyMeasurable (U.indicator fun y => max (u.toFun (y, t) - k) 0) volume :=
    (aestronglyMeasurable_indicator_iff hUm).2
      ((((aestronglyMeasurable_slice hU hb hne u htI).aemeasurable.sub_const k).max
        aemeasurable_const).aestronglyMeasurable)
  refine memLp_two_of_lintegral hm.restrict (ne_top_of_le_ne_top hBt ?_)
  calc ∫⁻ x in K, ENNReal.ofReal (U.indicator (fun y => max (u.toFun (y, t) - k) 0) x ^ 2)
      ≤ ∫⁻ x in K, U.indicator
          (fun x => ENNReal.ofReal (η x ^ 2 * max (u.toFun (x, t) - k) 0 ^ 2)) x := by
        refine setLIntegral_mono' hK.measurableSet fun x hx => ?_
        by_cases hxU : x ∈ U
        · rw [indicator_of_mem hxU, indicator_of_mem hxU, hη1 x (hKs hx), one_pow, one_mul]
        · rw [indicator_of_notMem hxU, indicator_of_notMem hxU]
          simp
    _ ≤ ∫⁻ x, U.indicator
          (fun x => ENNReal.ofReal (η x ^ 2 * max (u.toFun (x, t) - k) 0 ^ 2)) x :=
        setLIntegral_le_lintegral K _
    _ = ∫⁻ x in U, ENNReal.ofReal (η x ^ 2 * max (u.toFun (x, t) - k) 0 ^ 2) :=
        lintegral_indicator hUm _
    _ ≤ B := hB

theorem continuousOn_pairing_truncExt (hd : 1 ≤ d) (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ)
    (hUL : IsLipschitzDomain U) (hb : Bornology.IsBounded U)
    (hu : IsParabolicSolution a U (Ioo t₀ t₁) u (fun _ => 0))
    (hD : IsParabolicDirichletZero U t₀ t₁ (fun z => u.toFun z - ψ.toFun z)
      (fun z => u.grad z - ψ.grad z))
    (hr : 0 < r) (hT0 : t₀ ≤ S) (hT1 : T < t₁)
    (hψk : ∀ z ∈ U ×ˢ Ioc S T, z.1 ∈ ball c r → ψ.toFun z ≤ k)
    {g : Vec d → ℝ} (hg : PDE.IsL2c (ball c r) g) :
    ContinuousOn (fun t => ∫ x in ball c r, truncExt U t₀ t₁ u.toFun k (x, t) * g x)
      (Ioc S T) := by
  have hUm : MeasurableSet U := hUL.1.measurableSet
  refine (continuousOn_pairing_posPart hd hΛ a hUL hb ψ u hu hD k hr hT0 hT1 hψk hg).congr
    fun t ht => ?_
  obtain ⟨-, K, -, hKB, hK0⟩ := hg
  have htI : t ∈ Ioo t₀ t₁ := ⟨hT0.trans_lt ht.1, ht.2.trans_lt hT1⟩
  have hg0 : ∀ x ∉ ball c r, g x = 0 := fun x hx => hK0 x fun h => hx (hKB h)
  calc ∫ x in ball c r, truncExt U t₀ t₁ u.toFun k (x, t) * g x
      = ∫ x, truncExt U t₀ t₁ u.toFun k (x, t) * g x :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [hg0 x hx, mul_zero]
    _ = ∫ x, U.indicator (fun y => max (u.toFun (y, t) - k) 0 * g y) x := by
        congr 1
        funext x
        rw [truncExt_slice u.toFun k htI x]
        by_cases hx : x ∈ U
        · rw [indicator_of_mem hx, indicator_of_mem hx]
        · rw [indicator_of_notMem hx, indicator_of_notMem hx, zero_mul]
    _ = ∫ x in U, max (u.toFun (x, t) - k) 0 * g x := integral_indicator hUm

/-- **`w = 1_U (u - k)₊` is in `H¹_par(B_r(c) × (T - r², T])`** when `ψ ≤ k` on
`(B_r(c) ∩ U) × (T - r², T]`, with the gradient `1_U 1_{u > k} ∇u`. -/
def truncPar (hd : 1 ≤ d) (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ)
    (hUL : IsLipschitzDomain U) (hb : Bornology.IsBounded U)
    (hu : IsParabolicSolution a U (Ioo t₀ t₁) u (fun _ => 0))
    (hD : IsParabolicDirichletZero U t₀ t₁ (fun z => u.toFun z - ψ.toFun z)
      (fun z => u.grad z - ψ.grad z))
    (hr : 0 < r) (hT0 : t₀ ≤ T - r ^ 2) (hT1 : T < t₁)
    (hψk : ∀ z ∈ U ×ˢ Ioc (T - r ^ 2) T, z.1 ∈ ball c r → ψ.toFun z ≤ k) :
    PDE.ParH1Function (PDE.euclideanBall c r) (Ioc (T - r ^ 2) T) where
  toFun := truncExt U t₀ t₁ u.toFun k
  grad := truncExtGrad U t₀ t₁ u.toFun u.grad k
  memL2 := by
    rw [← ball_eq_euclideanBall c hr]
    exact memLp_truncExt ψ u k hUL.1.measurableSet hψk
  gradMemL2 := memLp_truncExtGrad u k hUL.1.measurableSet _
  sliceWeakGradient := by
    have hJ : Ioc (T - r ^ 2) T ⊆ Ioo t₀ t₁ := fun τ hτ =>
      ⟨hT0.trans_lt hτ.1, hτ.2.trans_lt hT1⟩
    filter_upwards [ae_hasWeakGradientOn_truncExt hUL hb ψ u hD k hr hJ
      (fun y hy hyB τ hτ => hψk (y, τ) ⟨hy, hτ⟩ hyB), ae_restrict_mem measurableSet_Ioc]
      with τ hτ hτJ
    rw [← ball_eq_euclideanBall c hr]
    exact hτ hτJ
  sliceL2loc := by
    intro t ht K hK hKB
    rw [← ball_eq_euclideanBall c hr] at hKB
    exact memLp_truncExt_slice ψ u k hd hΛ a hUL hb hu hD hr hT0 hT1 hψk ht hK hKB
  weakCont := by
    intro g hg
    rw [← ball_eq_euclideanBall c hr] at hg ⊢
    exact continuousOn_pairing_truncExt ψ u k hd hΛ a hUL hb hu hD hr hT0 hT1 hψk hg

end Fields

/-! ## `m - v` -/

/-- **`m - v` is in `H¹_par(V × I)`** for `v ∈ H¹_par(V × I)` and `V` of finite measure, with
the gradient `-∇v`. -/
def constSubPar {V : Set (Vec d)} {I : Set ℝ} (hV : IsOpen V) (hIm : MeasurableSet I)
    (hfin : volume (V ×ˢ I) ≠ ⊤) (hVfin : volume V ≠ ⊤) (m : ℝ) (v : PDE.ParH1Function V I) :
    PDE.ParH1Function V I where
  toFun := fun z => m - v.toFun z
  grad := fun z => -v.grad z
  memL2 := by
    have : IsFiniteMeasure (volume.restrict (V ×ˢ I)) := isFiniteMeasure_restrict.2 hfin
    exact (memLp_const m).sub v.memL2
  gradMemL2 := fun i => by
    change MemLp (fun z => -(v.grad z i)) 2 _
    exact (v.gradMemL2 i).neg
  sliceWeakGradient := by
    filter_upwards [v.sliceWeakGradient, ae_restrict_mem hIm] with t ht htI
    intro i φ hφ hφc hφV
    have h := ht i φ hφ hφc hφV
    have h1 := PDE.HasWeakPartialDerivOn.of_contDiff (U := V) (i := i)
      (contDiff_const (c := m) : ContDiff ℝ 1 fun _ : Vec d => m) φ hφ hφc hφV
    simp only [fderiv_const_apply, zero_apply, zero_mul, integral_zero, neg_zero] at h1
    have hθ : Continuous fun x => (fderiv ℝ φ x) (PDE.basisVec i) :=
      (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hθc : HasCompactSupport fun x => (fderiv ℝ φ x) (PDE.basisVec i) :=
      (hφc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Vec d →L[ℝ] ℝ => L (PDE.basisVec i))
        (by simp)
    have hθV : tsupport (fun x => (fderiv ℝ φ x) (PDE.basisVec i)) ⊆ V :=
      (tsupport_comp_subset (g := fun L : Vec d →L[ℝ] ℝ => L (PDE.basisVec i)) (by simp) _).trans
        ((tsupport_fderiv_subset ℝ).trans hφV)
    have hint : IntegrableOn (fun x => v.toFun (x, t) * (fderiv ℝ φ x) (PDE.basisVec i)) V :=
      (integrableOn_test_mul_slice hV v hθ hθc hθV htI).congr_fun
        (fun x _ => mul_comm _ _) hV.measurableSet
    have hint1 : IntegrableOn (fun x => m * (fderiv ℝ φ x) (PDE.basisVec i)) V :=
      ((hθ.integrable_of_hasCompactSupport hθc).const_mul m).integrableOn
    simp only [PDE.parSlice, Pi.neg_apply] at h ⊢
    have e : (fun x => (m - v.toFun (x, t)) * (fderiv ℝ φ x) (PDE.basisVec i)) =
        fun x => m * (fderiv ℝ φ x) (PDE.basisVec i) -
          v.toFun (x, t) * (fderiv ℝ φ x) (PDE.basisVec i) := by
      funext x
      ring
    rw [e, integral_sub hint1 hint, h1, h]
    simp only [neg_mul, integral_neg]
    ring
  sliceL2loc := by
    intro t ht K hK hKV
    change MemLp (fun x => m - v.toFun (x, t)) 2 _
    have : IsFiniteMeasure (volume.restrict K) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
    exact (memLp_const m).sub (v.sliceL2loc t ht K hK hKV)
  weakCont := by
    intro g hg
    obtain ⟨hgL, K, hK, hKV, hK0⟩ := hg
    have hcont := v.weakCont g ⟨hgL, K, hK, hKV, hK0⟩
    have : IsFiniteMeasure (volume.restrict V) := isFiniteMeasure_restrict.2 hVfin
    have hgi : Integrable g (volume.restrict V) := hgL.integrable one_le_two
    refine ((continuousOn_const (c := m * ∫ x in V, g x)).sub hcont).congr fun t ht => ?_
    have hvg : IntegrableOn (fun x => v.toFun (x, t) * g x) V := by
      have h2 : IntegrableOn (fun x => v.toFun (x, t) * g x) K :=
        (v.sliceL2loc t ht K hK hKV).integrable_mul
          (hgL.mono_measure (Measure.restrict_mono hKV le_rfl))
      exact h2.of_forall_sdiff_eq_zero hV.measurableSet fun x hx => by
        rw [hK0 x hx.2, mul_zero]
    show ∫ x in V, (m - v.toFun (x, t)) * g x =
      m * (∫ x in V, g x) - ∫ x in V, v.toFun (x, t) * g x
    rw [← integral_const_mul, ← integral_sub (hgi.const_mul m) hvg]
    exact integral_congr_ae (ae_of_all _ fun x => by ring)

end E3

end QSH
