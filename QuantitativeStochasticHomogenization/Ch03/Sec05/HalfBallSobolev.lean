import QuantitativeStochasticHomogenization.Ch03.Sec05.HalfBallNormal

/-!
# Lemma 3.30, fifth step: the Sobolev inequality on boxes

Armstrong–Kuusi–Mourrat, Section 3.5, the proof of Lemma 3.30 (AKM 7508): "Applying Morrey's
inequality for sufficiently large m then finishes the proof."

Filled gap (AKM 7509): Morrey's inequality for sufficiently large m, in the form of the Sobolev
inequality on boxes (W^{d,1} ⊂ L^∞ with mixed derivatives) and Cauchy–Schwarz, m ⩾ d (lc-chk3,
coord-check-qa-341-form). The inequality on a box `Q = ∏_j [a_j, a_j + ℓ]` for a function `f`
smooth on a neighborhood of `Q`: for `x ∈ Q`,
`|f(x)| ≤ ∑_{S ⊆ \{1, …, d\}} ℓ^{|S| - d} ∫_Q |∂_S f|`, `∂_S = ∏_{j ∈ S} ∂_j`.
It follows from the one-dimensional bound `|h(t₀)| ≤ ℓ⁻¹ ∫_a^{a+ℓ} |h| + ∫_a^{a+ℓ} |h'|`
applied in one coordinate after the other (`MeasureTheory.lmarginal`).

* `ofReal_abs_le_lintegral_Icc`: the one-dimensional bound.
* `mixedDeriv`: `∂_S f`, the derivatives `∂_j`, `j ∈ S`, in increasing order;
  `mixedDeriv_insert`: `∂_{S ∪ \{k\}} f = ∂_k ∂_S f` on an open set where `f` is smooth.
* `ofReal_abs_le_box`: the Sobolev inequality on boxes.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The one-dimensional bound -/

/-- `|h(t₀)| ≤ ℓ⁻¹ ∫_a^{a+ℓ} |h| + ∫_a^{a+ℓ} |h'|` for `t₀ ∈ [a, a + ℓ]`. -/
theorem ofReal_abs_le_lintegral_Icc {h h' : ℝ → ℝ} {a ℓ : ℝ} (hℓ : 0 < ℓ)
    (hd : ∀ t ∈ Icc a (a + ℓ), HasDerivAt h (h' t) t) (hc : ContinuousOn h' (Icc a (a + ℓ)))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a (a + ℓ)) :
    ENNReal.ofReal |h t₀| ≤ ENNReal.ofReal ℓ⁻¹ * (∫⁻ t in Icc a (a + ℓ), ENNReal.ofReal |h t|) +
      ∫⁻ t in Icc a (a + ℓ), ENNReal.ofReal |h' t| := by
  set I := Icc a (a + ℓ) with hIdef
  set M := ∫ t in I, |h' t| with hMdef
  have hint : IntegrableOn h' I := hc.integrableOn_Icc
  have hintabs : IntegrableOn (fun t => |h' t|) I := hint.abs
  -- `|h(t₀)| ≤ |h(t)| + M` for `t ∈ I`
  have hseg : ∀ {t t' : ℝ}, t ∈ I → t' ∈ I → t ≤ t' → |h t' - h t| ≤ M := by
    intro t t' ht ht' htt'
    have hsub : uIcc t t' ⊆ I := uIcc_subset_Icc ht ht'
    have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := h) (f' := h')
      (fun s hs => hd s (hsub hs)) ((hint.mono_set hsub).intervalIntegrable)
    rw [← e, intervalIntegral.integral_of_le htt']
    calc |∫ s in Ioc t t', h' s| ≤ ∫ s in Ioc t t', |h' s| := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun s => h' s)
      _ ≤ M := setIntegral_mono_set hintabs (Eventually.of_forall fun s => abs_nonneg _)
          (Eventually.of_forall fun s hs => ⟨ht.1.trans (le_of_lt hs.1), hs.2.trans ht'.2⟩)
  have hkey : ∀ t ∈ I, |h t₀| ≤ |h t| + M := by
    intro t ht
    rcases le_total t t₀ with htt | htt
    · have := hseg ht ht₀ htt
      calc |h t₀| = |h t + (h t₀ - h t)| := by ring_nf
        _ ≤ |h t| + |h t₀ - h t| := abs_add_le _ _
        _ ≤ |h t| + M := by linarith
    · have := hseg ht₀ ht htt
      calc |h t₀| = |h t - (h t - h t₀)| := by ring_nf
        _ ≤ |h t| + |h t - h t₀| := abs_sub _ _
        _ ≤ |h t| + M := by linarith
  have hM0 : 0 ≤ M := setIntegral_nonneg measurableSet_Icc fun t _ => abs_nonneg _
  have hMeq : ENNReal.ofReal M = ∫⁻ t in I, ENNReal.ofReal |h' t| :=
    ofReal_integral_eq_lintegral_ofReal hintabs (Eventually.of_forall fun t => abs_nonneg _)
  have hvol : volume I = ENNReal.ofReal ℓ := by
    rw [hIdef, Real.volume_Icc]; ring_nf
  -- integrate over `I`
  have hlint : ENNReal.ofReal ℓ * ENNReal.ofReal |h t₀| ≤
      (∫⁻ t in I, ENNReal.ofReal |h t|) + ENNReal.ofReal ℓ * ENNReal.ofReal M := by
    calc ENNReal.ofReal ℓ * ENNReal.ofReal |h t₀| = ∫⁻ _t in I, ENNReal.ofReal |h t₀| := by
          rw [setLIntegral_const, hvol, mul_comm]
      _ ≤ ∫⁻ t in I, (ENNReal.ofReal |h t| + ENNReal.ofReal M) := by
          refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
          rw [← ENNReal.ofReal_add (abs_nonneg _) hM0]
          exact ENNReal.ofReal_le_ofReal (hkey t ht)
      _ = (∫⁻ t in I, ENNReal.ofReal |h t|) + ENNReal.ofReal ℓ * ENNReal.ofReal M := by
          rw [lintegral_add_right _ measurable_const, setLIntegral_const, hvol,
            mul_comm (ENNReal.ofReal M)]
  have hinv : ENNReal.ofReal ℓ⁻¹ * ENNReal.ofReal ℓ = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hℓ.le), inv_mul_cancel₀ hℓ.ne', ENNReal.ofReal_one]
  calc ENNReal.ofReal |h t₀| = ENNReal.ofReal ℓ⁻¹ * (ENNReal.ofReal ℓ * ENNReal.ofReal |h t₀|) := by
        rw [← mul_assoc, hinv, one_mul]
    _ ≤ ENNReal.ofReal ℓ⁻¹ * ((∫⁻ t in I, ENNReal.ofReal |h t|) +
          ENNReal.ofReal ℓ * ENNReal.ofReal M) := by gcongr
    _ = ENNReal.ofReal ℓ⁻¹ * (∫⁻ t in I, ENNReal.ofReal |h t|) + ENNReal.ofReal M := by
        rw [mul_add, ← mul_assoc (ENNReal.ofReal ℓ⁻¹), hinv, one_mul]
    _ = _ := by rw [hMeq]

/-! ## Mixed derivatives -/

/-- `∂_S f`: the derivatives `∂_j`, `j ∈ S`, applied in increasing order of `j`. -/
def mixedDeriv (S : Finset (Fin d)) (f : Vec d → ℝ) : Vec d → ℝ :=
  tangentialDeriv (S.sort (· ≤ ·)) f

theorem contDiffOn_mixedDeriv {U : Set (Vec d)} (hU : IsOpen U) {f : Vec d → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (S : Finset (Fin d)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (mixedDeriv S f) U :=
  contDiffOn_tangentialDeriv hU hf _

theorem mixedDeriv_insert {U : Set (Vec d)} (hU : IsOpen U) {f : Vec d → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) {S : Finset (Fin d)} {k : Fin d} (hk : k ∉ S) :
    EqOn (mixedDeriv (insert k S) f) (coordinateDerivative k (mixedDeriv S f)) U := by
  have hperm : ((insert k S).sort (· ≤ ·)).Perm (k :: S.sort (· ≤ ·)) := by
    refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) ?_).2 fun j => ?_
    · exact List.nodup_cons.2 ⟨by simpa using hk, Finset.sort_nodup _ _⟩
    · simp
  intro x hx
  exact tangentialDeriv_perm hU hf hperm hx

/-! ## The Sobolev inequality on boxes -/

/-- The box `∏_j [a_j, a_j + ℓ]`. -/
def box (a : Vec d) (ℓ : ℝ) : Set (Vec d) := Set.pi univ fun j => Icc (a j) (a j + ℓ)

theorem measurableSet_box (a : Vec d) (ℓ : ℝ) : MeasurableSet (box a ℓ) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Icc

theorem update_mem_box {a y : Vec d} {ℓ : ℝ} (hy : y ∈ box a ℓ) (k : Fin d) (t : ℝ) :
    Function.update y k t ∈ box a ℓ ↔ t ∈ Icc (a k) (a k + ℓ) := by
  constructor
  · intro h
    simpa using h k (mem_univ k)
  · intro ht j _
    by_cases hj : j = k
    · subst hj; simpa using ht
    · rw [Function.update_of_ne hj]; exact hy j (mem_univ j)

/-- The clamp of `y` to the box. -/
private def boxClamp (a : Vec d) (ℓ : ℝ) (y : Vec d) : Vec d :=
  fun j => max (a j) (min (a j + ℓ) (y j))

private theorem continuous_boxClamp (a : Vec d) (ℓ : ℝ) : Continuous (boxClamp a ℓ) :=
  continuous_pi fun j => continuous_const.max (continuous_const.min (continuous_apply j))

private theorem boxClamp_mem {a : Vec d} {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (y : Vec d) :
    boxClamp a ℓ y ∈ box a ℓ := fun j _ =>
  ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem boxClamp_eq {a y : Vec d} {ℓ : ℝ} (hy : y ∈ box a ℓ) : boxClamp a ℓ y = y := by
  funext j
  have := hy j (mem_univ j)
  simp [boxClamp, min_eq_right this.2, max_eq_right this.1]

/-- A function continuous on the box, cut off outside the box, is measurable. -/
theorem measurable_box_indicator {a : Vec d} {ℓ : ℝ} (hℓ : 0 ≤ ℓ) {g : Vec d → ℝ}
    (hg : ContinuousOn g (box a ℓ)) :
    Measurable ((box a ℓ).indicator fun y => ENNReal.ofReal |g y|) := by
  have e : ((box a ℓ).indicator fun y => ENNReal.ofReal |g y|) =
      (box a ℓ).indicator fun y => ENNReal.ofReal |g (boxClamp a ℓ y)| := by
    funext y
    by_cases hy : y ∈ box a ℓ
    · simp [indicator_of_mem hy, boxClamp_eq hy]
    · simp [indicator_of_notMem hy]
  rw [e]
  refine Measurable.indicator ?_ (measurableSet_box a ℓ)
  have hc : Continuous fun y => g (boxClamp a ℓ y) :=
    hg.comp_continuous (continuous_boxClamp a ℓ) (boxClamp_mem hℓ)
  exact ENNReal.measurable_ofReal.comp (continuous_abs.comp hc).measurable

private theorem lmarginal_const_mul_add {s : Finset (Fin d)} {G H : Vec d → ℝ≥0∞}
    (hG : Measurable G) (c : ℝ≥0∞) (x : Vec d) :
    (∫⋯∫⁻_s, (fun y => c * G y + H y) ∂fun _ => (volume : Measure ℝ)) x =
      c * (∫⋯∫⁻_s, G ∂fun _ => (volume : Measure ℝ)) x +
        (∫⋯∫⁻_s, H ∂fun _ => (volume : Measure ℝ)) x := by
  unfold lmarginal
  beta_reduce
  rw [lintegral_add_left (f := fun y => c * G (Function.updateFinset x s y))
    (by exact (hG.comp measurable_updateFinset).const_mul c),
    lintegral_const_mul c (f := fun y => G (Function.updateFinset x s y))
      (by exact hG.comp measurable_updateFinset)]

/-- **The Sobolev inequality on boxes**, in iterated form: for every set `s` of coordinates and
`x ∈ Q`, `|f(x)| ≤ ∑_{S ⊆ s} ℓ^{|S| - |s|} ∫⋯∫_s 1_Q |∂_S f|`, the integrals over the
coordinates in `s`. -/
theorem ofReal_abs_le_box_lmarginal {U : Set (Vec d)} (hU : IsOpen U) {f : Vec d → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) {a : Vec d} {ℓ : ℝ} (hℓ : 0 < ℓ) (hQU : box a ℓ ⊆ U)
    (s : Finset (Fin d)) {x : Vec d} (hx : x ∈ box a ℓ) :
    ENNReal.ofReal |f x| ≤ ∑ S ∈ s.powerset, ENNReal.ofReal ℓ⁻¹ ^ (s.card - S.card) *
      (∫⋯∫⁻_s, (box a ℓ).indicator (fun y => ENNReal.ofReal |mixedDeriv S f y|)
        ∂fun _ => (volume : Measure ℝ)) x := by
  classical
  set F : Finset (Fin d) → Vec d → ℝ≥0∞ :=
    fun S => (box a ℓ).indicator (fun y => ENNReal.ofReal |mixedDeriv S f y|) with hFdef
  have hFm : ∀ S, Measurable (F S) := fun S =>
    measurable_box_indicator hℓ.le ((contDiffOn_mixedDeriv hU hf S).continuousOn.mono hQU)
  set lam : ℝ≥0∞ := ENNReal.ofReal ℓ⁻¹ with hlamdef
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, Nat.sub_self,
      pow_zero, one_mul, lmarginal_empty]
    simp [indicator_of_mem hx, mixedDeriv]
  | insert k s hk ih =>
    -- one coordinate more
    set G : Finset (Fin d) → Vec d → ℝ≥0∞ :=
      fun S y => ∫⁻ t, F S (Function.update y k t) with hGdef
    have hGeq : ∀ S, (∫⋯∫⁻_insert k s, F S ∂fun _ => (volume : Measure ℝ)) =
        ∫⋯∫⁻_s, G S ∂fun _ => (volume : Measure ℝ) := fun S =>
      lmarginal_insert' _ (hFm S) hk
    have hGm : ∀ S, Measurable (G S) := by
      intro S
      have : G S = ∫⋯∫⁻_{k}, F S ∂fun _ => (volume : Measure ℝ) := by
        rw [lmarginal_singleton]
      rw [this]
      exact (hFm S).lmarginal _
    -- the one-dimensional bound in the coordinate `k`
    have hpt : ∀ S ⊆ s, ∀ y, F S y ≤ lam * G S y + G (insert k S) y := by
      intro S hS y
      by_cases hy : y ∈ box a ℓ
      · have hkS : k ∉ S := fun h => hk (hS h)
        set g := mixedDeriv S f with hgdef
        have hgc : ContDiffOn ℝ (⊤ : ℕ∞) g U := contDiffOn_mixedDeriv hU hf S
        have hmem : ∀ t ∈ Icc (a k) (a k + ℓ), Function.update y k t ∈ U := fun t ht =>
          hQU ((update_mem_box hy k t).2 ht)
        have hind : ∀ T, G T y = ∫⁻ t in Icc (a k) (a k + ℓ),
            ENNReal.ofReal |mixedDeriv T f (Function.update y k t)| := by
          intro T
          rw [hGdef, ← lintegral_indicator measurableSet_Icc]
          refine lintegral_congr fun t => ?_
          by_cases ht : t ∈ Icc (a k) (a k + ℓ)
          · rw [indicator_of_mem ht]
            show (box a ℓ).indicator (fun y => ENNReal.ofReal |mixedDeriv T f y|)
              (Function.update y k t) = _
            rw [indicator_of_mem ((update_mem_box hy k t).2 ht)]
          · rw [indicator_of_notMem ht]
            show (box a ℓ).indicator (fun y => ENNReal.ofReal |mixedDeriv T f y|)
              (Function.update y k t) = _
            rw [indicator_of_notMem fun h => ht ((update_mem_box hy k t).1 h)]
        have hder : ∀ t ∈ Icc (a k) (a k + ℓ), HasDerivAt (fun t => g (Function.update y k t))
            (coordinateDerivative k g (Function.update y k t)) t := by
          intro t ht
          have hgd : HasFDerivAt g (fderiv ℝ g (Function.update y k t))
              (Function.update y k t) :=
            ((hgc.contDiffAt (hU.mem_nhds (hmem t ht))).differentiableAt
              (by simp)).hasFDerivAt
          exact hgd.comp_hasDerivAt t (hasDerivAt_update y k t)
        have hcont : ContinuousOn (fun t => coordinateDerivative k g (Function.update y k t))
            (Icc (a k) (a k + ℓ)) :=
          (contDiffOn_coordinateDerivative hU hgc k).continuousOn.comp
            (show Continuous fun t : ℝ => Function.update y k t from
              continuous_const.update k continuous_id).continuousOn fun t ht => hmem t ht
        have h1 := ofReal_abs_le_lintegral_Icc hℓ hder hcont (hy k (mem_univ k))
        simp only [Function.update_eq_self] at h1
        rw [hFdef]; beta_reduce; rw [indicator_of_mem hy, hind S, hind (insert k S)]
        refine h1.trans (le_of_eq ?_)
        congr 1
        refine setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
        rw [mixedDeriv_insert hU hf hkS (hmem t ht)]
      · simp [hFdef, indicator_of_notMem hy]
    have hstep : ∀ S ∈ s.powerset,
        (∫⋯∫⁻_s, F S ∂fun _ => (volume : Measure ℝ)) x ≤
          lam * (∫⋯∫⁻_insert k s, F S ∂fun _ => (volume : Measure ℝ)) x +
            (∫⋯∫⁻_insert k s, F (insert k S) ∂fun _ => (volume : Measure ℝ)) x := by
      intro S hS
      rw [hGeq, hGeq, ← lmarginal_const_mul_add (H := G (insert k S)) (hGm S)]
      exact lmarginal_mono (fun y => hpt S (Finset.mem_powerset.1 hS) y) x
    -- reindex the sum over the subsets of `insert k s`
    have hdisj : Disjoint s.powerset (s.powerset.image (insert k)) := by
      rw [Finset.disjoint_left]
      intro S hS hS'
      obtain ⟨T, -, rfl⟩ := Finset.mem_image.1 hS'
      exact hk (Finset.mem_powerset.1 hS (Finset.mem_insert_self k T))
    have hinj : Set.InjOn (insert k) (s.powerset : Set (Finset (Fin d))) := by
      intro S hS T hT h
      have hkS : k ∉ S := fun h' => hk (Finset.mem_powerset.1 hS h')
      have hkT : k ∉ T := fun h' => hk (Finset.mem_powerset.1 hT h')
      rw [← Finset.erase_insert hkS, ← Finset.erase_insert hkT, h]
    rw [Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image hinj]
    calc ENNReal.ofReal |f x|
        ≤ ∑ S ∈ s.powerset, lam ^ (s.card - S.card) *
            (∫⋯∫⁻_s, F S ∂fun _ => (volume : Measure ℝ)) x := ih
      _ ≤ ∑ S ∈ s.powerset, lam ^ (s.card - S.card) *
            (lam * (∫⋯∫⁻_insert k s, F S ∂fun _ => (volume : Measure ℝ)) x +
              (∫⋯∫⁻_insert k s, F (insert k S) ∂fun _ => (volume : Measure ℝ)) x) :=
          Finset.sum_le_sum fun S hS => by gcongr; exact hstep S hS
      _ = _ := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun S hS => ?_
          have hSs := Finset.card_le_card (Finset.mem_powerset.1 hS)
          have hkS : k ∉ S := fun h' => hk (Finset.mem_powerset.1 hS h')
          rw [Finset.card_insert_of_notMem hk, Finset.card_insert_of_notMem hkS,
            show s.card + 1 - S.card = (s.card - S.card) + 1 by omega,
            show s.card + 1 - (S.card + 1) = s.card - S.card by omega, pow_succ, mul_add,
            mul_assoc]

/-- **The Sobolev inequality on boxes**: for `f` smooth on an open set containing the box
`Q = ∏_j [a_j, a_j + ℓ]` and `x ∈ Q`, `|f(x)| ≤ ∑_S ℓ^{|S| - d} ∫_Q |∂_S f|`. -/
theorem ofReal_abs_le_box {U : Set (Vec d)} (hU : IsOpen U) {f : Vec d → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) {a : Vec d} {ℓ : ℝ} (hℓ : 0 < ℓ) (hQU : box a ℓ ⊆ U)
    {x : Vec d} (hx : x ∈ box a ℓ) :
    ENNReal.ofReal |f x| ≤ ∑ S ∈ (Finset.univ : Finset (Fin d)).powerset,
      ENNReal.ofReal ℓ⁻¹ ^ (d - S.card) *
        ∫⁻ y in box a ℓ, ENNReal.ofReal |mixedDeriv S f y| := by
  have h := ofReal_abs_le_box_lmarginal hU hf hℓ hQU Finset.univ hx
  simp only [Finset.card_univ, Fintype.card_fin, lmarginal_univ] at h
  refine h.trans (le_of_eq (Finset.sum_congr rfl fun S _ => ?_))
  rw [← volume_pi, lintegral_indicator (measurableSet_box a ℓ)]

theorem isCompact_box (a : Vec d) (ℓ : ℝ) : IsCompact (box a ℓ) :=
  isCompact_univ_pi fun _ => isCompact_Icc

/-- **The Sobolev inequality on boxes**, real form:
`|f(x)| ≤ ∑_S ℓ^{|S| - d} ∫_Q |∂_S f|`. -/
theorem abs_le_box {U : Set (Vec d)} (hU : IsOpen U) {f : Vec d → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) {a : Vec d} {ℓ : ℝ} (hℓ : 0 < ℓ) (hQU : box a ℓ ⊆ U)
    {x : Vec d} (hx : x ∈ box a ℓ) :
    |f x| ≤ ∑ S ∈ (Finset.univ : Finset (Fin d)).powerset,
      ℓ⁻¹ ^ (d - S.card) * ∫ y in box a ℓ, |mixedDeriv S f y| := by
  have hint : ∀ S, IntegrableOn (fun y => |mixedDeriv S f y|) (box a ℓ) := fun S =>
    ((contDiffOn_mixedDeriv hU hf S).continuousOn.mono hQU).abs.integrableOn_compact
      (isCompact_box a ℓ)
  have h := ofReal_abs_le_box hU hf hℓ hQU hx
  have e : ∀ S, ∫⁻ y in box a ℓ, ENNReal.ofReal |mixedDeriv S f y| =
      ENNReal.ofReal (∫ y in box a ℓ, |mixedDeriv S f y|) := fun S =>
    (ofReal_integral_eq_lintegral_ofReal (hint S)
      (Eventually.of_forall fun y => abs_nonneg _)).symm
  simp only [e, ← ENNReal.ofReal_pow (inv_nonneg.2 hℓ.le),
    ← ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.2 hℓ.le) _)] at h
  rw [← ENNReal.ofReal_sum_of_nonneg fun S _ => mul_nonneg (pow_nonneg (inv_nonneg.2 hℓ.le) _)
    (setIntegral_nonneg (measurableSet_box a ℓ) fun y _ => abs_nonneg _)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun S _ => mul_nonneg
    (pow_nonneg (inv_nonneg.2 hℓ.le) _)
    (setIntegral_nonneg (measurableSet_box a ℓ) fun y _ => abs_nonneg _))).1 h

/-! ## Iterated derivatives in coordinate directions -/

/-- On an open set where `v` is smooth, `∇^n v(x)` applied to the coordinate vectors
`e_{ι_1}, …, e_{ι_n}` is `∂_{ι_1} ⋯ ∂_{ι_n} v(x)`. -/
theorem iteratedFDeriv_single_eq_tangentialDeriv {U : Set (Vec d)} (hU : IsOpen U)
    {v : Vec d → ℝ} (hv : ContDiffOn ℝ (⊤ : ℕ∞) v U) :
    ∀ (n : ℕ) (ι : Fin n → Fin d), ∀ x ∈ U,
      iteratedFDeriv ℝ n v x (fun l => Pi.single (ι l) 1) = tangentialDeriv (List.ofFn ι) v x
  | 0, ι, x, _ => by simp
  | n + 1, ι, x, hx => by
    rw [iteratedFDeriv_succ_apply_left, List.ofFn_succ, tangentialDeriv_cons]
    have ih : EqOn (fun y => iteratedFDeriv ℝ n v y (fun l => Pi.single (ι l.succ) 1))
        (tangentialDeriv (List.ofFn fun l => ι l.succ) v) U := fun y hy =>
      iteratedFDeriv_single_eq_tangentialDeriv hU hv n (fun l => ι l.succ) y hy
    rw [← coordinateDerivative_congr_of_eqOn hU ih (ι 0) hx]
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ n v) x :=
      (hv.contDiffAt (hU.mem_nhds hx)).differentiableAt_iteratedFDeriv
        (by exact_mod_cast WithTop.coe_lt_top _)
    unfold coordinateDerivative
    rw [fderiv_continuousMultilinear_apply_const_apply hdiff]
    rfl

end QSH
