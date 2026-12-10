import QuantitativeStochasticHomogenization.Ch03.Sec05.Lemma331DataExtension
import QuantitativeStochasticHomogenization.Ch03.Sec05.BoundaryCaccioppoliData

/-!
# Lemma 3.31: the cut-off solution in `H¹₀(B_t ∩ U)` (piece 2 of `BoundaryMeyersStatement`)

Filled gap (L331-unif), Armstrong–Kuusi–Mourrat Section 3.5, Lemma 3.31 (AKM 7650-7688). The
boundary Meyers estimate is obtained from the global Meyers estimate (Theorem C.7) on
`D = B_t ∩ U`, applied to `v = φ(u − g̃)`, `φ` a smooth cut-off with support in `B_t` and `g̃` the
chart extension of the boundary data (`exists_chartExtension`). This file proves `v ∈ H¹₀(D)`:
* `H01_inter_cutoff_mul`: if `e ∈ L²(V ∩ U)` with weak gradient `E ∈ L²(V ∩ U)` vanishes on
  `V ∩ ∂U` (`VanishesOnFrontierWithin V U e E`), `φ` is smooth with compact support in `V`, and
  `V ∩ U` is bounded and star-shaped with respect to a ball, then `φe ∈ H¹₀(V ∩ U)` with gradient
  `φE + e∇φ`. The zero extension `φ 1_U e` has a weak gradient in `ℝ^d`
  (`h01_cutoff_mul_of_isOpen`, `hasWeakGradient_univ_of_compact`), and `H¹₀` follows by dilation
  (`StarShapedH01.H01_of_starShaped`), as in `boundaryCaccioppoli_data`;
* `H01_cutoff_sub_of_contDiffOn`: the case `D = B_t ∩ U`, `e = u − h`, `E = G − ∇h` for
  `u ∈ H¹(B_t ∩ U)` and `h` of class `C¹` on a larger ball `B_s` (for instance `h = g̃` with
  `s = 2T`). The star shape of `B_t ∩ U` for `t ≤ ρ₀(U)` is `exists_starShaped_ball_inter`.
-/

open MeasureTheory Set Filter Topology
open scoped Matrix NNReal ENNReal

noncomputable section

namespace QSH

namespace Lemma331DataExtension

open GraphCylinderGeometry BoundaryCaccioppoliData

variable {d : ℕ}

/-- **The cut-off of a function vanishing on `V ∩ ∂U` is in `H¹₀(V ∩ U)`** when `V ∩ U` is
bounded and star-shaped with respect to a ball (see the module docstring). Filled gap
(L331-unif). -/
theorem H01_inter_cutoff_mul {U V : Set (Vec d)} (hUo : IsOpen U) (hVo : IsOpen V)
    (hDb : Bornology.IsBounded (V ∩ U)) {p : Vec d} {ρ' : ℝ} (hρ' : 0 < ρ')
    (hpD : ball p ρ' ⊆ V ∩ U) (hstar : ∀ y ∈ V ∩ U, ∀ w ∈ ball p ρ', segment ℝ w y ⊆ V ∩ U)
    {e : Vec d → ℝ} {E : Vec d → Vec d} (he : MemLp e 2 (volume.restrict (V ∩ U)))
    (hE : ∀ i, MemLp (fun x => E x i) 2 (volume.restrict (V ∩ U)))
    (hv : VanishesOnFrontierWithin V U e E) {z : Vec d → ℝ} (hzs : ContDiff ℝ (⊤ : ℕ∞) z)
    (hzc : HasCompactSupport z) (hzV : tsupport z ⊆ V) :
    H01 (V ∩ U) (fun x => z x * e x) (fun x => z x • E x + e x • gradient z x) := by
  have hUm := hUo.measurableSet
  have hDo : IsOpen (V ∩ U) := hVo.inter hUo
  have hzout : ∀ x ∉ tsupport z, z x = 0 ∧ gradient z x = 0 := fun x hx => by
    refine ⟨image_eq_zero_of_notMem_tsupport hx, ?_⟩
    have hev : z =ᶠ[𝓝 x] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 hx
    funext i
    unfold gradient coordinateDerivative
    rw [hev.fderiv_eq]
    simp
  have hind : MemLp (U.indicator e) 2 (volume.restrict V) := by
    rw [memLp_indicator_iff_restrict hUm, Measure.restrict_restrict hUm, inter_comm]
    exact he
  have hindE : ∀ i, MemLp (fun x => (U.indicator E x) i) 2 (volume.restrict V) := fun i => by
    have : (fun x => (U.indicator E x) i) = U.indicator (fun x => E x i) := by
      funext x
      by_cases hx : x ∈ U
      · simp [indicator_of_mem hx]
      · simp [indicator_of_notMem hx]
    rw [this, memLp_indicator_iff_restrict hUm, Measure.restrict_restrict hUm, inter_comm]
    exact hE i
  have hH0V := h01_cutoff_mul_of_isOpen hVo hind hindE hv hzs hzc hzV
  set W : Vec d → ℝ := fun x => z x * U.indicator e x with hWdef
  set DW : Vec d → Vec d := fun x => z x • U.indicator E x + U.indicator e x • gradient z x
    with hDWdef
  have hW0V : ∀ x ∉ V, W x = 0 ∧ DW x = 0 := fun x hx => by
    have h := hzout x fun h => hx (hzV h)
    simp only [hWdef, hDWdef, h.1, h.2, zero_mul, zero_smul, smul_zero, add_zero, and_self]
  have hext : ∀ h : Vec d → ℝ, MemLp h 2 (volume.restrict V) → (∀ x ∉ V, h x = 0) →
      MemLp h 2 volume := fun h hh h0 => by
    have h1 := (memLp_indicator_iff_restrict hVo.measurableSet).2 hh
    have heq : V.indicator h = h := by
      funext x
      by_cases hx : x ∈ V
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx, h0 x hx]
    rwa [heq] at h1
  have hWL : MemLp W 2 volume := hext W hH0V.1 fun x hx => (hW0V x hx).1
  have hDWL : ∀ i, MemLp (fun x => DW x i) 2 volume := fun i =>
    hext _ (hH0V.2.1.eval i) fun x hx => by rw [(hW0V x hx).2, Pi.zero_apply]
  have hWuniv : HasWeakGradient Set.univ W DW :=
    hasWeakGradient_univ_of_compact hVo hzc hzV
      (hWL.locallyIntegrable one_le_two) (fun i => (hDWL i).locallyIntegrable one_le_two)
      hH0V.2.2.1 fun x hx => by
        have h := hzout x hx
        simp only [hWdef, hDWdef, h.1, h.2, zero_mul, zero_smul, smul_zero, add_zero, and_self]
  have h0D : ∀ x ∉ V ∩ U, W x = 0 ∧ DW x = 0 := fun x hx => by
    by_cases hxU : x ∈ U
    · exact hW0V x fun h => hx ⟨h, hxU⟩
    · simp only [hWdef, hDWdef, indicator_of_notMem hxU, mul_zero, smul_zero, zero_smul,
        add_zero, and_self]
  have hH0D := StarShapedH01.H01_of_starShaped hDo hDb hρ' hpD hstar hWL hDWL hWuniv h0D
  refine hH0D.congr_ae hDo
    ((ae_restrict_iff' hDo.measurableSet).2 (Eventually.of_forall fun x hx => ?_))
    ((ae_restrict_iff' hDo.measurableSet).2 (Eventually.of_forall fun x hx => ?_))
  · simp only [hWdef, indicator_of_mem hx.2]
  · simp only [hDWdef, indicator_of_mem hx.2]

/-- **The cut-off solution `φ(u − h)` is in `H¹₀(B_t ∩ U)`** (piece 2 of
`BoundaryMeyersStatement`): `u ∈ H¹(B_t ∩ U)`, `h` of class `C¹` on `B_s ⊋ B̄_t`, `u = h` on
`B_t ∩ ∂U`, `B_t ∩ U` star-shaped with respect to a ball and `φ` smooth with compact support in
`B_t`. Filled gap (L331-unif). -/
theorem H01_cutoff_sub_of_contDiffOn {U : Set (Vec d)} (hUo : IsOpen U) {t s : ℝ}
    (hts : t < s) {p : Vec d} {ρ' : ℝ} (hρ' : 0 < ρ') (hpD : ball p ρ' ⊆ ball 0 t ∩ U)
    (hstar : ∀ y ∈ ball 0 t ∩ U, ∀ w ∈ ball p ρ', segment ℝ w y ⊆ ball 0 t ∩ U)
    {h : Vec d → ℝ} (hh : ContDiffOn ℝ 1 h (ball 0 s)) {u : Vec d → ℝ} {G : Vec d → Vec d}
    (hu : H1 (ball 0 t ∩ U) u G)
    (hv : VanishesOnFrontierWithin (ball 0 t) U (fun x => u x - h x)
      (fun x => G x - gradient h x))
    {z : Vec d → ℝ} (hzs : ContDiff ℝ (⊤ : ℕ∞) z) (hzc : HasCompactSupport z)
    (hzV : tsupport z ⊆ ball 0 t) :
    H01 (ball 0 t ∩ U) (fun x => z x * (u x - h x))
      (fun x => z x • (G x - gradient h x) + (u x - h x) • gradient z x) := by
  set D := ball (0 : Vec d) t ∩ U with hDdef
  have hDm : MeasurableSet D := ((isOpen_ball 0 t).inter hUo).measurableSet
  have hDt : volume D ≠ ⊤ :=
    ((measure_mono inter_subset_left).trans_lt (volume_ball_ne_top' 0 t).lt_top).ne
  -- the closed Euclidean ball `B̄_t ⊆ B_s`
  set K : Set (Vec d) := {x | euclideanNorm x ≤ t} with hKdef
  have hKc : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded
      (isClosed_le (by unfold euclideanNorm euclideanSq dot; fun_prop) continuous_const) ?_
    refine (Metric.isBounded_closedBall (x := (0 : Vec d)) (r := t)).subset fun x hx => ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_le_euclideanNorm'' x).trans hx
  have hKs : K ⊆ ball 0 s := fun x hx => mem_ball_zero_iff''.2 (lt_of_le_of_lt hx hts)
  have hDK : D ⊆ K := fun x hx => (mem_ball_zero_iff''.1 hx.1).le
  have hDs : D ⊆ ball 0 s := hDK.trans hKs
  obtain ⟨Mh, hMh⟩ := hKc.exists_bound_of_continuousOn (hh.continuousOn.mono hKs)
  have hgc : ∀ i, ContinuousOn (fun x => gradient h x i) (ball 0 s) := fun i =>
    (hh.continuousOn_fderiv_of_isOpen (isOpen_ball 0 s) le_rfl).clm_apply continuousOn_const
  have hhD : MemLp h 2 (volume.restrict D) :=
    memLp_of_bound hDm hDt ((hh.continuousOn.mono hDs).aestronglyMeasurable hDm) fun x hx => by
      have := hMh x (hDK hx)
      rwa [Real.norm_eq_abs] at this
  have hghD : ∀ i, MemLp (fun x => gradient h x i) 2 (volume.restrict D) := fun i => by
    obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn ((hgc i).mono hKs)
    exact memLp_of_bound hDm hDt (((hgc i).mono hDs).aestronglyMeasurable hDm) fun x hx => by
      have := hM x (hDK hx)
      rwa [Real.norm_eq_abs] at this
  exact H01_inter_cutoff_mul hUo (isOpen_ball 0 t) (hKc.isBounded.subset hDK) hρ' hpD hstar
    (hu.1.sub hhD) (fun i => (hu.2.1.eval i).sub (hghD i)) hv hzs hzc hzV

end Lemma331DataExtension

end QSH
