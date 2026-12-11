import QuantitativeStochasticHomogenization.Ch03.Sec04.Lemma322
import QuantitativeStochasticHomogenization.AppB.SobolevSpacesK
import QuantitativeStochasticHomogenization.AppB.W2pBasic
import QuantitativeStochasticHomogenization.Ch03.Sec03.CorrectedAffine
import PDEFoundation.Sobolev.Inequalities.SobolevWholeSpaceCutoff
import PDEFoundation.Sobolev.Inequalities.SobolevWholeSpaceMollify
import PDEFoundation.Sobolev.Ch4.Compact

/-!
# Lemma 3.22 for `ψ ∈ W^{k,p'}_loc`: lemmas independent of the statement

Armstrong–Kuusi–Mourrat, Lemma 3.22 in the printed class `ψ ∈ W^{k,p'}_loc(ℝ^d)` (main's
`lemma_3_22` has `ψ` smooth). The ingredients of the printed proof that do not depend on the
wording of the statement:

* the Leibniz rule for `u χ`, `u ∈ W^{k,q}_loc(U)` with its list-indexed weak derivatives and `χ`
  smooth with compact support in `U`: `∂_l (u χ) = Σ_{(a, b)} ∂_a u ∂_b χ` over the splittings of
  `l` into complementary subsequences (`Wkp.listSplits`, `Wkp.leibnizFamily`, `IsWkpLoc.isWkp_mul`);
* for `ψ` smooth, the list derivatives of Definition B.2 against the Fréchet derivatives of
  `sobolevTestNormK`: `∂_w ψ(x) = ∇^j ψ(x)(e_{w₁}, …, e_{w_j})` (`listDerivative_ofFn`),
  `|∂_w ψ| ≤ |∇^j ψ| ≤ Σ_w |∂_w ψ|`, and
  `sobolevTestNormK k q U ψ ≤ wkpNormRescaled U q k (∂ ψ) ≤ d^k sobolevTestNormK k q U ψ`
  (`sobolevTestNormK_le_wkpNormRescaled`, `wkpNormRescaled_le_pow_mul_sobolevTestNormK`);
* mollification `ρ_a ⋆ φ` (`PDE.wholeSpaceMollify`) of `φ ∈ W^{k,q}(ℝ^d)`: `|ρ_a ⋆ h| ≤ ‖h‖_{L^∞}`,
  Young's inequality for every `q ∈ [1, ∞]`, `∂_l (ρ_a ⋆ φ) = ρ_a ⋆ ∂_l φ`;
* the density step of the pairing in the printed proof (a fill: the print pairs `f ∈ W^{-k,p}`
  with the non-smooth pieces `ψ (η_m - η_{m-1})`; Remark B.5 notes that `C_c^∞` is not dense in
  `W^{k,∞}`): `|⨍_U f φ| ≤ c ‖f‖_{W̲^{-k,p}(U)}` for `φ ∈ W^{k,p'}` with weak derivatives
  vanishing off a compact subset of `U`, `‖φ‖_{W̲^{k,p'}(U)} ≤ c` and `f ∈ L^p(U)`, every
  `p ∈ [1, ∞]` (`ofReal_abs_average_le_of_wkpNormRescaled_le`).
-/

open MeasureTheory Filter Set
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ### The Leibniz rule -/

namespace Wkp

/-- The splittings `(a, b)` of a list `l` of coordinates into two complementary subsequences, the
terms of the Leibniz rule `∂_l (u χ) = Σ_{(a, b)} ∂_a u ∂_b χ`. -/
def listSplits : List (Fin d) → List (List (Fin d) × List (Fin d))
  | [] => [([], [])]
  | i :: l => (listSplits l).map (fun s => (i :: s.1, s.2)) ++
      (listSplits l).map (fun s => (s.1, i :: s.2))

/-- The first part of a splitting of `l` is no longer than `l`. -/
theorem length_le_of_mem_listSplits :
    ∀ {l : List (Fin d)} {s : List (Fin d) × List (Fin d)}, s ∈ listSplits l →
      s.1.length ≤ l.length
  | [], s, hs => by simp [listSplits] at hs; simp [hs]
  | i :: l, s, hs => by
    simp only [listSplits, List.mem_append, List.mem_map] at hs
    rcases hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · simpa using length_le_of_mem_listSplits ht
    · exact (length_le_of_mem_listSplits ht).trans (by simp)

/-- The weak derivatives `∂_l (u χ) = Σ_{(a, b)} ∂_a u ∂_b χ` of `u χ`, `g` the weak derivatives of
`u` and `∂_b χ` the classical ones (`listDerivative`). -/
def leibnizFamily (g : List (Fin d) → Vec d → ℝ) (χ : Vec d → ℝ) (l : List (Fin d)) (x : Vec d) :
    ℝ :=
  ((listSplits l).map fun s => g s.1 x * listDerivative s.2 χ x).sum

theorem leibnizFamily_nil (g : List (Fin d) → Vec d → ℝ) (χ : Vec d → ℝ) (x : Vec d) :
    leibnizFamily g χ [] x = g [] x * χ x := by
  simp [leibnizFamily, listSplits, listDerivative]

theorem leibnizFamily_cons (g : List (Fin d) → Vec d → ℝ) (χ : Vec d → ℝ) (i : Fin d)
    (l : List (Fin d)) (x : Vec d) :
    leibnizFamily g χ (i :: l) x = ((listSplits l).map fun s =>
      g (i :: s.1) x * listDerivative s.2 χ x +
        g s.1 x * coordinateDerivative i (listDerivative s.2 χ) x).sum := by
  simp only [leibnizFamily, listSplits, List.map_append, List.map_map, List.sum_append,
    List.sum_map_add]
  rfl

end Wkp

open Wkp

/-- The classical derivatives of a smooth function are smooth. -/
theorem contDiff_listDerivative {χ : Vec d → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (l : List (Fin d)) :
    ContDiff ℝ (⊤ : ℕ∞) (listDerivative l χ) := by
  induction l with
  | nil => exact hχ
  | cons i l ih => exact contDiff_top_coordinateDerivative ih i

/-- The classical derivatives of a smooth compactly supported `χ` are smooth, compactly
supported, and supported in `tsupport χ`. -/
theorem listDerivative_smooth {χ : Vec d → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχc : HasCompactSupport χ) (l : List (Fin d)) :
    ContDiff ℝ (⊤ : ℕ∞) (listDerivative l χ) ∧ HasCompactSupport (listDerivative l χ) ∧
      tsupport (listDerivative l χ) ⊆ tsupport χ := by
  refine ⟨contDiff_listDerivative hχ l, ?_⟩
  induction l with
  | nil => exact ⟨hχc, subset_rfl⟩
  | cons i l ih =>
    exact ⟨HasCompactSupport.coordinateDerivative ih.1 i,
      (tsupport_fderiv_apply_subset ℝ (unitVector i)).trans ih.2⟩

private theorem hasWeakPartialDerivative_list_sum {U : Set (Vec d)} {i : Fin d} {α : Type*}
    (L : List α) {F G : α → Vec d → ℝ} (h : ∀ a ∈ L, HasWeakPartialDerivative U i (F a) (G a)) :
    HasWeakPartialDerivative U i (fun x => (L.map fun a => F a x).sum)
      (fun x => (L.map fun a => G a x).sum) := by
  induction L with
  | nil => simpa using hasWeakPartialDerivative_zero U i
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact hasWeakPartialDerivative_add (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

private theorem memLp_list_sum {μ : Measure (Vec d)} {q : ℝ≥0∞} {α : Type*} (L : List α)
    {F : α → Vec d → ℝ} (h : ∀ a ∈ L, MemLp (F a) q μ) :
    MemLp (fun x => (L.map fun a => F a x).sum) q μ := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h a (by simp)).add (ih fun b hb => h b (by simp [hb]))

/-- **Leibniz rule.** If `u ∈ W^{k,q}_loc(U)` with weak derivatives `g` and `χ` is smooth with
compact support in `U`, then `u χ ∈ W^{k,q}(U)` with weak derivatives `leibnizFamily g χ`. -/
theorem IsWkpLoc.isWkp_mul {U : Set (Vec d)} {q : ℝ≥0∞} {k : ℕ} {u χ : Vec d → ℝ}
    {g : List (Fin d) → Vec d → ℝ} (hu : IsWkpLoc U q k u g) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ U) :
    IsWkp U q k (fun x => u x * χ x) (leibnizFamily g χ) where
  nil := by funext x; rw [leibnizFamily_nil, hu.1]
  memLp l hl := by
    refine memLp_list_sum _ fun s hs => ?_
    obtain ⟨hs1, hs2, hs3⟩ := listDerivative_smooth hχ hχc s.2
    obtain ⟨M, hM⟩ := hs1.continuous.bounded_above_of_compact_support hs2
    have hK : MeasurableSet (tsupport χ) := (isClosed_tsupport χ).measurableSet
    have hgK := hu.2.2 _ hχU hχc (s.1) ((length_le_of_mem_listSplits hs).trans hl)
    have heq : (tsupport χ).indicator (fun x => g s.1 x * listDerivative s.2 χ x) =
        fun x => g s.1 x * listDerivative s.2 χ x := by
      refine indicator_eq_self.2 fun x hx => hs3 (subset_tsupport _ ?_)
      exact right_ne_zero_of_mul hx
    rw [← heq]
    exact ((memLp_indicator_iff_restrict hK).2
      (memLp_mul_of_forall_norm_le' hgK hs1.continuous hM)).restrict U
  weak l i hl := by
    have e : leibnizFamily g χ (i :: l) = fun x => ((listSplits l).map fun s =>
        g (i :: s.1) x * listDerivative s.2 χ x +
          g s.1 x * coordinateDerivative i (listDerivative s.2 χ) x).sum :=
      funext (leibnizFamily_cons g χ i l)
    rw [e]
    refine hasWeakPartialDerivative_list_sum _ fun s hs => ?_
    obtain ⟨hs1, hs2, -⟩ := listDerivative_smooth hχ hχc s.2
    have hw := (hu.2.1 s.1 ((length_le_of_mem_listSplits hs).trans_lt hl) i).smooth_mul hs1 hs2
    convert hw using 1
    · funext x; ring
    · funext x; ring

/-! ### List derivatives and Fréchet derivatives -/

/-- `∂_{w₁} ⋯ ∂_{w_j} ψ (x) = ∇^j ψ(x)(e_{w₁}, …, e_{w_j})` for `ψ` smooth. -/
theorem listDerivative_ofFn {ψ : Vec d → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    ∀ (j : ℕ) (w : Fin j → Fin d) (x : Vec d),
      listDerivative (List.ofFn w) ψ x = iteratedFDeriv ℝ j ψ x (fun i => unitVector (w i))
  | 0, w, x => by simp [listDerivative]
  | j + 1, w, x => by
    have ih : listDerivative (List.ofFn fun i => w i.succ) ψ =
        fun y => iteratedFDeriv ℝ j ψ y (fun i => unitVector (w i.succ)) :=
      funext (listDerivative_ofFn hψ j _)
    rw [List.ofFn_succ]
    show fderiv ℝ (listDerivative (List.ofFn fun i => w i.succ) ψ) x (unitVector (w 0)) = _
    rw [ih, fderiv_continuousMultilinear_apply_const_apply
      (hψ.differentiable_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top _) x),
      iteratedFDeriv_succ_apply_left]
    rfl

private theorem norm_unitVector_le (i : Fin d) : ‖(unitVector i : Vec d)‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 fun c => by
    by_cases h : c = i
    · subst h; simp [unitVector]
    · simp [unitVector, h]

/-- `|∂_w ψ(x)| ≤ ‖∇^j ψ(x)‖`. -/
theorem norm_listDerivative_ofFn_le {ψ : Vec d → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (j : ℕ)
    (w : Fin j → Fin d) (x : Vec d) :
    ‖listDerivative (List.ofFn w) ψ x‖ ≤ ‖iteratedFDeriv ℝ j ψ x‖ := by
  rw [listDerivative_ofFn hψ]
  refine ((iteratedFDeriv ℝ j ψ x).le_opNorm _).trans ?_
  calc ‖iteratedFDeriv ℝ j ψ x‖ * ∏ i, ‖(unitVector (w i) : Vec d)‖
      ≤ ‖iteratedFDeriv ℝ j ψ x‖ * 1 := by
        gcongr
        exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => norm_unitVector_le (w i)
    _ = ‖iteratedFDeriv ℝ j ψ x‖ := mul_one _

/-- `‖∇^j ψ(x)‖ ≤ Σ_{w} |∂_w ψ(x)|` (the operator norm for the sup norm of `Vec d`). -/
theorem norm_iteratedFDeriv_le_sum_listDerivative {ψ : Vec d → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (j : ℕ) (x : Vec d) :
    ‖iteratedFDeriv ℝ j ψ x‖ ≤ ∑ w : Fin j → Fin d, ‖listDerivative (List.ofFn w) ψ x‖ := by
  set T := iteratedFDeriv ℝ j ψ x
  refine T.opNorm_le_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun m => ?_
  have hm : m = fun i => ∑ c, m i c • (unitVector c : Vec d) := funext fun i => by
    ext c'
    simp [unitVector, Pi.single_apply]
  have hT : T m = ∑ r : Fin j → Fin d, (∏ i, m i (r i)) • T (fun i => unitVector (r i)) := by
    conv_lhs => rw [hm]
    rw [T.map_sum]
    simp_rw [T.map_smul_univ]
  rw [hT, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
  rw [norm_smul, listDerivative_ofFn hψ, norm_prod, mul_comm]
  gcongr with i
  exact norm_le_pi_norm (m i) (r i)

/-- For `ψ` smooth, the normalized norm of `Lemma322` (Fréchet derivatives) is at most the rescaled
norm of Definition B.2 of its classical list derivatives. -/
theorem sobolevTestNormK_le_wkpNormRescaled {ψ : Vec d → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (k : ℕ) {q : ℝ≥0∞} (hq : 1 ≤ q) (U : Set (Vec d)) :
    sobolevTestNormK k q U ψ ≤ wkpNormRescaled U q k (fun l => listDerivative l ψ) := by
  unfold sobolevTestNormK wkpNormRescaled
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_right ?_ _
  have hm : ∀ w : Fin j → Fin d, AEStronglyMeasurable (listDerivative (List.ofFn w) ψ)
      (PDE.normalizedVolumeOn U) := fun w =>
    (contDiff_listDerivative hψ _).continuous.aestronglyMeasurable
  calc PDE.eLpMeanNormOn U q (fun x => ‖iteratedFDeriv ℝ j ψ x‖)
      ≤ eLpNorm (∑ w : Fin j → Fin d, fun x => ‖listDerivative (List.ofFn w) ψ x‖) q
          (PDE.normalizedVolumeOn U) := by
        refine eLpNorm_mono_real ((hψ.continuous_iteratedFDeriv
          (by exact_mod_cast le_top)).norm.aestronglyMeasurable) fun x => ?_
        rw [Finset.sum_apply, norm_norm]
        exact norm_iteratedFDeriv_le_sum_listDerivative hψ j x
    _ ≤ ∑ w : Fin j → Fin d, eLpNorm (fun x => ‖listDerivative (List.ofFn w) ψ x‖) q
          (PDE.normalizedVolumeOn U) := eLpNorm_sum_le hq
    _ = ∑ w : Fin j → Fin d, PDE.eLpMeanNormOn U q (listDerivative (List.ofFn w) ψ) :=
        Finset.sum_congr rfl fun w _ => eLpNorm_norm _ (hm w)

/-- For `ψ` smooth, the rescaled norm of Definition B.2 of its classical list derivatives is at
most `d^k` times the normalized norm of `Lemma322`. -/
theorem wkpNormRescaled_le_pow_mul_sobolevTestNormK (hd : 1 ≤ d) {ψ : Vec d → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (k : ℕ) (q : ℝ≥0∞) (U : Set (Vec d)) :
    wkpNormRescaled U q k (fun l => listDerivative l ψ) ≤
      (d : ℝ≥0∞) ^ k * sobolevTestNormK k q U ψ := by
  unfold sobolevTestNormK wkpNormRescaled
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have hle : ∀ w : Fin j → Fin d, PDE.eLpMeanNormOn U q (listDerivative (List.ofFn w) ψ) ≤
      PDE.eLpMeanNormOn U q (fun x => ‖iteratedFDeriv ℝ j ψ x‖) := fun w =>
    eLpNorm_mono_real (contDiff_listDerivative hψ _).continuous.aestronglyMeasurable
      fun x => norm_listDerivative_ofFn_le hψ j w x
  calc ∑ w : Fin j → Fin d, volume U ^ (((j : ℝ) - k) / d) *
        PDE.eLpMeanNormOn U q (listDerivative (List.ofFn w) ψ)
      ≤ ∑ _w : Fin j → Fin d, volume U ^ (((j : ℝ) - k) / d) *
        PDE.eLpMeanNormOn U q (fun x => ‖iteratedFDeriv ℝ j ψ x‖) :=
        Finset.sum_le_sum fun w _ => mul_le_mul_right (hle w) _
    _ = (d : ℝ≥0∞) ^ j * (volume U ^ (((j : ℝ) - k) / d) *
        PDE.eLpMeanNormOn U q (fun x => ‖iteratedFDeriv ℝ j ψ x‖)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast
        rfl
    _ ≤ (d : ℝ≥0∞) ^ k * (volume U ^ (((j : ℝ) - k) / d) *
        PDE.eLpMeanNormOn U q (fun x => ‖iteratedFDeriv ℝ j ψ x‖)) :=
        mul_le_mul_left (pow_le_pow_right₀ (by exact_mod_cast hd) hjk) _

/-! ### Mollification of a `W^{k,q}` function -/

private theorem contDiff_wholeSpaceMollify' {a : ℝ} (ha : 0 < a) {h : Vec d → ℝ}
    (hh : LocallyIntegrable h volume) : ContDiff ℝ (⊤ : ℕ∞) (PDE.wholeSpaceMollify a h) :=
  have hρ := PDE.isConvexApproxKernel_unitConvexApproxKernel (d := d)
  (PDE.hasCompactSupport_scaledConvexApproxKernel hρ.compactSupport ha).contDiff_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) (PDE.contDiff_scaledConvexApproxKernel hρ a) hh

/-- `|ρ_a ⋆ h| ≤ ‖h‖_{L^∞}` pointwise. -/
theorem abs_wholeSpaceMollify_le {a : ℝ} (ha : 0 < a) {h : Vec d → ℝ} (hh : MemLp h ∞ volume)
    (x : Vec d) : |PDE.wholeSpaceMollify a h x| ≤ (eLpNorm h ∞ volume).toReal := by
  have hρ := PDE.isConvexApproxKernel_unitConvexApproxKernel (d := d)
  set K := PDE.scaledConvexApproxKernel (PDE.unitConvexApproxKernel (d := d)) a
  set M := (eLpNorm h ∞ volume).toReal
  have hK0 : ∀ y, 0 ≤ K y := PDE.scaledConvexApproxKernel_nonneg hρ ha
  have hae : ∀ᵐ y ∂(volume : Measure (Vec d)), ‖h y‖ ≤ M := by
    filter_upwards [ae_le_eLpNormEssSup (f := h) (μ := volume)] with y hy
    rw [← eLpNorm_exponent_top hh.aestronglyMeasurable] at hy
    rw [← toReal_enorm]
    exact ENNReal.toReal_mono hh.eLpNorm_lt_top.ne hy
  have hae' : ∀ᵐ t ∂(volume : Measure (Vec d)), ‖K t * h (x - t)‖ ≤ K t * M := by
    filter_upwards [(Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae
      hae] with t ht
    rw [norm_mul, Real.norm_of_nonneg (hK0 t)]
    exact mul_le_mul_of_nonneg_left ht (hK0 t)
  have e : PDE.wholeSpaceMollify a h x = ∫ t, K t * h (x - t) := by
    simp [PDE.wholeSpaceMollify, convolution_def, K]
  rw [e, ← Real.norm_eq_abs]
  calc ‖∫ t, K t * h (x - t)‖ ≤ ∫ t, K t * M :=
        norm_integral_le_of_norm_le ((PDE.integrable_scaledConvexApproxKernel hρ ha).mul_const M)
          hae'
    _ = M := by rw [integral_mul_const, PDE.integral_scaledConvexApproxKernel hρ ha, one_mul]

/-- Young's inequality for the mollifier, every `q ∈ [1, ∞]`: `‖ρ_a ⋆ h‖_{L^q} ≤ ‖h‖_{L^q}`. -/
theorem eLpNorm_wholeSpaceMollify_le_of_memLp {a : ℝ} (ha : 0 < a) {q : ℝ≥0∞} (hq : 1 ≤ q)
    {h : Vec d → ℝ} (hh : MemLp h q volume) :
    eLpNorm (PDE.wholeSpaceMollify a h) q volume ≤ eLpNorm h q volume := by
  rcases eq_or_ne q ∞ with rfl | hqt
  · have hc := (contDiff_wholeSpaceMollify' ha (hh.locallyIntegrable le_top)).continuous
    rw [eLpNorm_exponent_top hc.aestronglyMeasurable]
    refine (eLpNormEssSup_le_of_ae_bound (C := (eLpNorm h ∞ volume).toReal)
      (Eventually.of_forall fun x => ?_)).trans_eq (ENNReal.ofReal_toReal hh.eLpNorm_lt_top.ne)
    rw [Real.norm_eq_abs]
    exact abs_wholeSpaceMollify_le ha hh x
  · exact (PDE.contDiff_memLp_convolution_scaledConvexApproxKernel
      PDE.isConvexApproxKernel_unitConvexApproxKernel ha hq hqt hh).2.2

/-- The classical derivatives of the mollification of `φ ∈ W^{k,q}(ℝ^d)` are the mollifications of
its weak derivatives. -/
theorem IsWkp.listDerivative_wholeSpaceMollify {q : ℝ≥0∞} (hq : 1 ≤ q) {k : ℕ}
    {φ : Vec d → ℝ} {G : List (Fin d) → Vec d → ℝ} (hφ : IsWkp univ q k φ G) {a : ℝ}
    (ha : 0 < a) :
    ∀ l : List (Fin d), l.length ≤ k →
      listDerivative l (PDE.wholeSpaceMollify a φ) = PDE.wholeSpaceMollify a (G l)
  | [], _ => by rw [hφ.nil]; rfl
  | i :: l, hl => by
    have hl' : l.length < k := by simpa using hl
    have hρ := PDE.isConvexApproxKernel_unitConvexApproxKernel (d := d)
    show coordinateDerivative i (listDerivative l _) = _
    rw [IsWkp.listDerivative_wholeSpaceMollify hq hφ ha l hl'.le]
    have hw := hφ.weak l i hl'
    have hw' : PDE.HasWeakPartialDerivOn univ i (G l) (G (i :: l)) :=
      fun ψ h1 h2 h3 => hw.2.2 ψ ⟨h1, h2, h3⟩
    have hloc : LocallyIntegrable (G l) volume := by
      have := hφ.memLp l hl'.le
      rw [Measure.restrict_univ] at this
      exact this.locallyIntegrable hq
    exact PDE.euclideanCoordDeriv_convolution_eq_of_hasWeakPartialDerivOn
      (PDE.hasCompactSupport_scaledConvexApproxKernel hρ.compactSupport ha)
      (PDE.contDiff_scaledConvexApproxKernel hρ a) hloc hw'

/-! ### The pairing with a compactly supported `W^{k,p'}` function (the density step) -/

private theorem eq_one_of_conjExponent_eq_top {p : ℝ≥0∞} (hp : 1 ≤ p)
    (h : p.conjExponent = ∞) : p = 1 := by
  have h0 : 1 + (p - 1)⁻¹ = ∞ := h
  have h1 : (p - 1)⁻¹ = ∞ := by
    by_contra hne
    exact ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hne⟩ h0
  rw [ENNReal.inv_eq_top, tsub_eq_zero_iff_le] at h1
  exact le_antisymm h1 hp

/-- Filled gap (AKM 7240-7245, 28341-28348): the print pairs `f ∈ W^{-k,p}` directly with the
compactly supported `W^{k,p'}` pieces of the proof of Lemma 3.22 (Remark B.5); this convergence
of the pairing along mollifications is the unprinted step (for `p = 1`, `C_c^∞` is not dense in
`W^{k,∞}`).

`∫_U f (ρ_{a_n} ⋆ φ) → ∫_U f φ` along a subsequence, for `f ∈ L^p(U)`, `φ ∈ L^{p'} ∩ L^1` and
scales `a_n → 0`: for `p' < ∞` by `ρ_{a_n} ⋆ φ → φ` in `L^{p'}` and Hölder; for `p' = ∞` by
`ρ_{a_n} ⋆ φ → φ` in `L^1`, hence a.e. along a subsequence, `|ρ_{a_n} ⋆ φ| ≤ ‖φ‖_{L^∞}` and
dominated convergence. -/
theorem exists_tendsto_setIntegral_mul_wholeSpaceMollify {p : ℝ≥0∞} (hp : 1 ≤ p)
    {U : Set (Vec d)} {φ f : Vec d → ℝ} (hφ : MemLp φ p.conjExponent volume)
    (hφ1 : MemLp φ 1 volume) (hf : MemLp f p (volume.restrict U)) {a : ℕ → ℝ}
    (ha : ∀ n, 0 < a n) (ha1 : ∀ n, a n ≤ 1) (ha0 : Tendsto a atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      Tendsto (fun n => ∫ x in U, f x * PDE.wholeSpaceMollify (a (ns n)) φ x) atTop
        (𝓝 (∫ x in U, f x * φ x)) := by
  set q := p.conjExponent with hqdef
  have hq : 1 ≤ q := le_self_add
  have hloc : LocallyIntegrable φ volume := hφ1.locallyIntegrable le_rfl
  have hcont : ∀ n, Continuous (PDE.wholeSpaceMollify (a n) φ) := fun n =>
    (contDiff_wholeSpaceMollify' (ha n) hloc).continuous
  rcases eq_or_ne q ∞ with hqt | hqt
  · have hp1 : p = 1 := eq_one_of_conjExponent_eq_top hp hqt
    rw [hp1] at hf
    have hf1 : Integrable f (volume.restrict U) := memLp_one_iff_integrable.1 hf
    rw [hqt] at hφ
    have hL1 := PDE.tendsto_eLpNorm_wholeSpaceMollify_sub le_rfl ENNReal.one_ne_top hφ1 ha ha1 ha0
    obtain ⟨ns, hns, hae⟩ :=
      (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hL1).exists_seq_tendsto_ae
    refine ⟨ns, hns, ?_⟩
    set M := (eLpNorm φ ∞ volume).toReal
    refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖ * M)
      (fun n => hf1.aestronglyMeasurable.mul (hcont (ns n)).aestronglyMeasurable)
      (hf1.norm.mul_const M) (fun n => Eventually.of_forall fun x => ?_)
      (ae_restrict_of_ae (hae.mono fun x hx => tendsto_const_nhds.mul hx))
    rw [norm_mul, Real.norm_eq_abs (PDE.wholeSpaceMollify _ φ x)]
    exact mul_le_mul_of_nonneg_left (abs_wholeSpaceMollify_le (ha (ns n)) hφ x) (norm_nonneg _)
  · have : p.HolderConjugate q := ENNReal.HolderConjugate.conjExponent hp
    have hLq := PDE.tendsto_eLpNorm_wholeSpaceMollify_sub hq hqt hφ ha ha1 ha0
    have hmol : ∀ n, MemLp (PDE.wholeSpaceMollify (a n) φ) q volume := fun n =>
      (eLpNorm_wholeSpaceMollify_le_of_memLp (ha n) hq hφ).trans_lt hφ.eLpNorm_lt_top
    refine ⟨id, strictMono_id, tendsto_integral_of_L1' (fun x => f x * φ x)
      (Eventually.of_forall fun n => hf.integrable_mul ((hmol n).restrict U)) ?_⟩
    have hfin : eLpNorm f p (volume.restrict U) ≠ ∞ := hf.eLpNorm_lt_top.ne
    have hlim : Tendsto (fun n => eLpNorm f p (volume.restrict U) *
        eLpNorm (PDE.wholeSpaceMollify (a n) φ - φ) q volume) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hLq (Or.inr hfin)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
      fun n => ?_
    have e : (fun x => f x * PDE.wholeSpaceMollify (a (id n)) φ x) - (fun x => f x * φ x) =
        fun x => f x * (PDE.wholeSpaceMollify (a n) φ - φ) x := by
      funext x
      simp only [Pi.sub_apply, id]
      ring
    rw [e]
    calc eLpNorm (fun x => f x * (PDE.wholeSpaceMollify (a n) φ - φ) x) 1 (volume.restrict U)
        ≤ 1 * eLpNorm f p (volume.restrict U) *
            eLpNorm (PDE.wholeSpaceMollify (a n) φ - φ) q (volume.restrict U) :=
          eLpNorm_le_eLpNorm_mul_eLpNorm_of_nnnorm (fun a b : ℝ => a * b) 1
            continuous_mul hf.aestronglyMeasurable
            (((hcont n).aestronglyMeasurable.sub hφ.aestronglyMeasurable).restrict)
            (Eventually.of_forall fun x => by simp [nnnorm_mul])
      _ ≤ eLpNorm f p (volume.restrict U) *
            eLpNorm (PDE.wholeSpaceMollify (a n) φ - φ) q volume := by
          rw [one_mul]
          exact mul_le_mul_right (eLpNorm_restrict_le _ _ _ _) _

private theorem eLpMeanNormOn_wholeSpaceMollify_le {U : Set (Vec d)} (hUt : volume U ≠ ∞)
    {a : ℝ} (ha : 0 < a) {q : ℝ≥0∞} (hq : 1 ≤ q) {h : Vec d → ℝ} (hh : MemLp h q volume)
    (hU : Function.support h ⊆ U) :
    PDE.eLpMeanNormOn U q (PDE.wholeSpaceMollify a h) ≤ PDE.eLpMeanNormOn U q h := by
  rw [PDE.eLpMeanNormOn_eq_volume_inv_rpow_mul_eLpNormOn hUt.lt_top,
    PDE.eLpMeanNormOn_eq_volume_inv_rpow_mul_eLpNormOn hUt.lt_top]
  refine mul_le_mul_right ?_ _
  calc eLpNorm (PDE.wholeSpaceMollify a h) q (volume.restrict U)
      ≤ eLpNorm (PDE.wholeSpaceMollify a h) q volume := eLpNorm_restrict_le _ _ _ _
    _ ≤ eLpNorm h q volume := eLpNorm_wholeSpaceMollify_le_of_memLp ha hq hh
    _ = eLpNorm h q (volume.restrict U) :=
        (eLpNorm_restrict_eq_of_support_subset hh.aestronglyMeasurable hU).symm

/-- **The pairing bound for a compactly supported `W^{k,p'}` function** (the density step of the
pairing in the proof of Lemma 3.22): if `φ ∈ W^{k,p'}(ℝ^d)` with weak derivatives `G` vanishing
off a compact `K ⊆ U`, `U` open of finite measure, and `f ∈ L^p(U)`, then
`|⨍_U f φ| ≤ c ‖f‖_{W̲^{-k,p}(U)}` whenever `‖φ‖_{W̲^{k,p'}(U)} ≤ c` (rescaled norm of
Definition B.2). By the mollifications `ρ_{a_n} ⋆ φ ∈ C_c^∞(U)`, whose norms are at most that of
`φ` (no convergence in the `W^{k,p'}` norm is used, so `p' = ∞` is included), and
`∫_U f (ρ_{a_n} ⋆ φ) → ∫_U f φ`. -/
theorem ofReal_abs_average_le_of_wkpNormRescaled_le {k : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {U : Set (Vec d)} (hU : IsOpen U) (hUt : volume U ≠ ∞) {K : Set (Vec d)} (hK : IsCompact K)
    (hKU : K ⊆ U) {φ : Vec d → ℝ} {G : List (Fin d) → Vec d → ℝ}
    (hφ : IsWkp univ p.conjExponent k φ G) (hGK : ∀ l, ∀ x ∉ K, G l x = 0) {f : Vec d → ℝ}
    (hf : MemLp f p (volume.restrict U)) {c : ℝ} (hc : 0 < c)
    (hW : wkpNormRescaled U p.conjExponent k G ≤ ENNReal.ofReal c) :
    ENNReal.ofReal |⨍ x in U, f x * φ x| ≤ ENNReal.ofReal c * negativeSobolevNormK k p U f := by
  set q := p.conjExponent with hqdef
  have hq : 1 ≤ q := le_self_add
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  set δ' := min δ 1
  have hδ' : 0 < δ' := lt_min hδ one_pos
  set a : ℕ → ℝ := fun n => δ' * (1 / ((n : ℝ) + 1))
  have ha : ∀ n, 0 < a n := fun n => by positivity
  have haδ : ∀ n, a n ≤ δ' := fun n => mul_le_of_le_one_right hδ'.le
    (by rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
  have ha1 : ∀ n, a n ≤ 1 := fun n => (haδ n).trans (min_le_right _ _)
  have ha0 : Tendsto a atTop (𝓝 0) := by
    have := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul δ'
    rwa [mul_zero] at this
  have hφ0 : ∀ x ∉ K, φ x = 0 := fun x hx => by rw [← hφ.nil]; exact hGK [] x hx
  have hGU : ∀ l, Function.support (G l) ⊆ U := fun l x hx =>
    hKU (by by_contra h; exact hx (hGK l x h))
  have hGq : ∀ l : List (Fin d), l.length ≤ k → MemLp (G l) q volume := fun l hl => by
    have := hφ.memLp l hl
    rwa [Measure.restrict_univ] at this
  have hφq : MemLp φ q volume := by simpa [hφ.nil] using hGq [] (Nat.zero_le _)
  have hφ1 : MemLp φ 1 volume := by
    have hKm : MeasurableSet K := hK.isClosed.measurableSet
    have : IsFiniteMeasure (volume.restrict K) :=
      isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
    have heq : K.indicator φ = φ := indicator_eq_self.2 fun x hx => by
      by_contra h; exact hx (hφ0 x h)
    rw [← heq]
    exact (memLp_indicator_iff_restrict hKm).2 ((hφq.restrict K).mono_exponent hq)
  have hloc : LocallyIntegrable φ volume := hφ1.locallyIntegrable le_rfl
  have htsφ : tsupport φ ⊆ K :=
    closure_minimal (fun x hx => by by_contra h; exact hx (hφ0 x h)) hK.isClosed
  have htest : ∀ n, IsSpatialTest U (PDE.wholeSpaceMollify (a n) φ) := fun n => by
    have hsupp : Function.support (PDE.wholeSpaceMollify (a n) φ) ⊆ Metric.cthickening δ K :=
      (PDE.Ch4Infra.support_wholeSpaceMollify_subset_cthickening (ha n)).trans
        ((Metric.cthickening_subset_of_subset _ htsφ).trans
          (Metric.cthickening_mono ((haδ n).trans (min_le_left _ _)) _))
    refine ⟨contDiff_wholeSpaceMollify' (ha n) hloc, HasCompactSupport.intro
      (hK.cthickening (r := δ)) fun x hx => Function.notMem_support.1 fun h => hx (hsupp h),
      (closure_minimal hsupp Metric.isClosed_cthickening).trans hδU⟩
  have hnorm : ∀ n, sobolevTestNormK k q U (PDE.wholeSpaceMollify (a n) φ) ≤
      ENNReal.ofReal c := fun n => by
    refine (sobolevTestNormK_le_wkpNormRescaled (contDiff_wholeSpaceMollify' (ha n) hloc) k hq
      U).trans (le_trans ?_ hW)
    unfold wkpNormRescaled
    refine Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun w _ => mul_le_mul_right ?_ _
    have hjk : (List.ofFn w).length ≤ k := by
      rw [List.length_ofFn]; exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    dsimp only
    rw [hφ.listDerivative_wholeSpaceMollify hq (ha n) _ hjk]
    exact eLpMeanNormOn_wholeSpaceMollify_le hUt (ha n) hq (hGq _ hjk) (hGU _)
  have hbd : ∀ n, ENNReal.ofReal |⨍ x in U, f x * PDE.wholeSpaceMollify (a n) φ x| ≤
      ENNReal.ofReal c * negativeSobolevNormK k p U f := fun n =>
    ofReal_abs_average_le_of_sobolevTestNormK_le (htest n) hc (hnorm n)
  obtain ⟨ns, -, hlim⟩ := exists_tendsto_setIntegral_mul_wholeSpaceMollify hp hφq hφ1 hf ha ha1 ha0
  have hlimavg : Tendsto (fun n => ENNReal.ofReal |⨍ x in U, f x * PDE.wholeSpaceMollify
      (a (ns n)) φ x|) atTop (𝓝 (ENNReal.ofReal |⨍ x in U, f x * φ x|)) := by
    simp_rw [setAverage_eq]
    exact (ENNReal.continuous_ofReal.tendsto _).comp
      ((continuous_abs.tendsto _).comp (hlim.const_smul _))
  exact le_of_tendsto' hlimavg fun n => hbd (ns n)

end QSH
