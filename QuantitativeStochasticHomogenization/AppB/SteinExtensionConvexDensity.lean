import QuantitativeStochasticHomogenization.AppB.KadlecApproximationChart
import QuantitativeStochasticHomogenization.AppB.ExtensionH2C11
import QuantitativeStochasticHomogenization.AppB.PropositionB18ConvexMatrix
import QuantitativeStochasticHomogenization.Ch03.Sec05.StarShapedH01
import QuantitativeStochasticHomogenization.Ch02.Sec02.DualEnergyTranslation
import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatVarianceWeakGradient

/-!
# Density of smooth functions in `H²(U)` on bounded convex domains

Armstrong–Kuusi–Mourrat, Appendix B, Proposition B.14 (AKM 28493-28505), the extension theorem,
cited from Stein, Chapter VI. Filled gap: the print gives no proof. Plan row X5, step 1 (the
density step of rows X4/X5): on a bounded convex domain `U`, star-shaped about `a ∈ U`, every
`u ∈ H²(U)` is the limit in `H²(U)` of smooth compactly supported functions, by dilation about `a`
and then mollification. These are in the class of `exists_steinExt_isW2p` (`C²` with `u`, `Du`
and `D²u` bounded), and the closure step of Proposition B.14 passes from that class to `H²(U)`.

* `dilateAbout a s x = a + s (x - a)`; `isW2p_comp_dilateAbout`: `u ∘ dilateAbout a s` is in
  `H²` of the preimage, with derivatives `s Du ∘ ·` and `s² D²u ∘ ·`.
* `tendsto_eLpNorm_comp_dilateAbout_sub`, `tendsto_eLpNorm_mul_comp_dilateAbout_sub`,
  `tendsto_w2pNorm_comp_dilateAbout_sub`: continuity of the dilations `s = t⁻¹`, `t ↓ 1`, in
  `L²(U)` and in `H²(U)` (`tendsto_integral_sq_dilate_sub` after the change of variables).
* `exists_contDiff_w2pNorm_sub_lt_of_isCompact`: a function of `H²(O)` vanishing outside a
  compact subset of `O` is approximated in `H²(O)` by its mollifications.
* `exists_contDiff_w2pNorm_sub_lt_of_convex`: the density. For `t > 1` close to `1`,
  `Ū ⊆ a + t (U - a)`; the dilate is cut off by `χ = 1` on `Ū` with compact support in
  `a + t (U - a)` and mollified.
-/

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology Convolution Matrix

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Mollification -/

/-- **Mollification in `H²`**: a function of `W^{2,2}(O)` (`O` open) vanishing outside a compact
`K ⊆ O` is approximated in `W^{2,2}(O)` by smooth compactly supported functions (its
mollifications), with their classical derivatives. -/
theorem exists_contDiff_w2pNorm_sub_lt_of_isCompact {O K : Set (Vec d)} (hO : IsOpen O)
    (hK : IsCompact K) (hKO : K ⊆ O) {v : Vec d → ℝ} {G : Vec d → Vec d}
    {H : Fin d → Vec d → Vec d} (hv : IsW2p O 2 v G H) (hv0 : ∀ x, x ∉ K → v x = 0)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ φ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧
      w2pNorm O 2 (fun x => φ x - v x) (fun x => gradient φ x - G x)
        (fun k x => smoothHess φ k x - H k x) < ε := by
  obtain ⟨hT, -⟩ := IsW2p.univ_of_forall_notMem_eq_zero hO hK hKO hv hv0
  set G' := O.indicator G with hG'
  set H' : Fin d → Vec d → Vec d := fun k => O.indicator (H k) with hH'
  have hWm : MemLp v 2 volume := by simpa using hT.1.1
  have hGm : ∀ k, MemLp (fun x => G' x k) 2 volume := fun k => by
    simpa using hT.1.2.1.eval k
  have hHm : ∀ k j, MemLp (fun x => H' k x j) 2 volume := fun k j => by
    simpa using (hT.2 k).2.1.eval j
  set a : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) * 1 with ha_def
  have ha : ∀ n, 0 < a n := fun n => by positivity
  have hρ := PDE.isConvexApproxKernel_unitConvexApproxKernel (d := d)
  set Kn : ℕ → Vec d → ℝ := fun n =>
    PDE.scaledConvexApproxKernel (PDE.unitConvexApproxKernel (d := d)) (a n) with hKn
  have hKc : ∀ n, HasCompactSupport (Kn n) := fun n =>
    PDE.hasCompactSupport_scaledConvexApproxKernel hρ.compactSupport (ha n)
  have hKs : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (Kn n) := fun n =>
    PDE.contDiff_scaledConvexApproxKernel hρ _
  have hd1 : ∀ n k, coordinateDerivative k (Kn n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] v) =
      Kn n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun x => G' x k := fun n k =>
    coordinateDerivative_convolution_of_hasWeakPartialDerivative (hKc n) (hKs n)
      (hWm.locallyIntegrable one_le_two) (hT.1.2.2 k)
  have hd2 : ∀ n k j, coordinateDerivative j
      (coordinateDerivative k (Kn n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] v)) =
      Kn n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun x => H' k x j := fun n k j => by
    rw [hd1 n k]
    exact coordinateDerivative_convolution_of_hasWeakPartialDerivative (hKc n) (hKs n)
      ((hGm k).locallyIntegrable one_le_two) ((hT.2 k).2.2 j)
  have hρ' : Homogenization.IsConvexApproxKernel (PDE.unitConvexApproxKernel (d := d)) :=
    ⟨hρ.smooth, hρ.compactSupport, hρ.support_subset_closedBall, hρ.nonneg, hρ.setIntegral_one⟩
  have hconv : ∀ {g : Vec d → ℝ}, MemLp g 2 volume → Tendsto (fun n => eLpNorm (fun x =>
      (Kn n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x - g x) 2 volume) atTop (𝓝 0) :=
    fun {g} hg => Homogenization.tendsto_eLpNorm_sub_zero_convolution_scaledConvexApproxKernel
      hρ' one_le_two (by norm_num) hg one_pos tendsto_one_div_add_atTop_nhds_zero_nat
      (Eventually.of_forall fun n => by positivity)
  have hS := ((hconv hWm).add (tendsto_finsetSum Finset.univ fun k _ => hconv (hGm k))).add
    (tendsto_finsetSum Finset.univ fun k _ =>
      tendsto_finsetSum Finset.univ fun j _ => hconv (hHm k j))
  simp only [Finset.sum_const_zero, add_zero] at hS
  obtain ⟨n, hn⟩ := ((tendsto_order.1 hS).2 ε hε).exists
  have hle : ∀ f g : Vec d → ℝ, (∀ x ∈ O, f x = g x) →
      eLpNorm f 2 (volume.restrict O) ≤ eLpNorm g 2 volume := fun f g h =>
    (eLpNorm_congr_ae ((ae_restrict_iff' hO.measurableSet).2 (Eventually.of_forall h))).trans_le
      (eLpNorm_mono_measure _ Measure.restrict_le_self)
  refine ⟨Kn n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] v,
    (hKc n).contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) (hKs n)
      (hWm.locallyIntegrable one_le_two),
    HasCompactSupport.convolution (ContinuousLinearMap.lsmul ℝ ℝ) (hKc n)
      (HasCompactSupport.intro hK hv0), lt_of_le_of_lt ?_ hn⟩
  simp only [w2pNorm]
  refine add_le_add (add_le_add (hle _ _ fun x _ => rfl) (Finset.sum_le_sum fun k _ =>
    hle _ _ fun x hx => ?_)) (Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun j _ =>
      hle _ _ fun x hx => ?_)
  · simp only [Pi.sub_apply, gradient, hd1 n k, hG', indicator_of_mem hx]
  · simp only [Pi.sub_apply, smoothHess, hd2 n k j, hH', indicator_of_mem hx]

/-! ## Dilations about a point -/

/-- The dilation `x ↦ a + s (x - a)` about `a`. -/
def dilateAbout (a : Vec d) (s : ℝ) (x : Vec d) : Vec d := a + s • (x - a)

theorem continuous_dilateAbout (a : Vec d) (s : ℝ) : Continuous (dilateAbout a s) := by
  unfold dilateAbout
  fun_prop

theorem dilateAbout_inv_dilateAbout (a : Vec d) {s : ℝ} (hs : s ≠ 0) (y : Vec d) :
    dilateAbout a s⁻¹ (dilateAbout a s y) = y := by
  simp [dilateAbout, smul_smul, inv_mul_cancel₀ hs]

theorem dilateAbout_mem {U : Set (Vec d)} (hU : Convex ℝ U) {a x : Vec d} (ha : a ∈ U)
    (hx : x ∈ U) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : dilateAbout a s x ∈ U :=
  hU.add_smul_sub_mem ha hx ⟨hs0, hs1⟩

/-- **The change of variables `x = a + t (y - a)`**: `∫ Φ = t^d ∫ Φ(a + t (· - a))`. -/
theorem integral_comp_dilateAbout (a : Vec d) {t : ℝ} (ht : 0 < t) (Φ : Vec d → ℝ) :
    ∫ x, Φ x = t ^ d * ∫ y, Φ (dilateAbout a t y) := by
  have h1 := Measure.integral_comp_smul (volume : Measure (Vec d)) (fun z => Φ (z + a)) t
  rw [Module.finrank_fin_fun, abs_inv, abs_of_pos (pow_pos ht d), smul_eq_mul] at h1
  have h2 : ∫ y, Φ (dilateAbout a t y) = ∫ z, Φ (t • z + a) := by
    rw [← integral_sub_right_eq_self (fun z => Φ (t • z + a)) a]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [dilateAbout]
    rw [add_comm]
  rw [h2, h1, integral_add_right_eq_self Φ a, ← mul_assoc, mul_inv_cancel₀ (pow_pos ht d).ne',
    one_mul]

/-- **`H²` under a dilation**: `u ∘ dilateAbout a s ∈ H²` of the preimage of `U`, with weak
derivatives `s Du ∘ dilateAbout a s` and `s² D²u ∘ dilateAbout a s`. -/
theorem isW2p_comp_dilateAbout {U : Set (Vec d)} (hUo : IsOpen U) (a : Vec d) {s : ℝ}
    (hs : s ≠ 0) {u : Vec d → ℝ} {Du : Vec d → Vec d} {D2u : Fin d → Vec d → Vec d}
    (hu : IsW2p U 2 u Du D2u) :
    IsW2p {x | dilateAbout a s x ∈ U} 2 (fun x => u (dilateAbout a s x))
      (fun x => s • Du (dilateAbout a s x)) (fun k x => (s * s) • D2u k (dilateAbout a s x)) := by
  set c : Vec d := a - s • a with hc
  have hdil : ∀ y : Vec d, s • y - -c = dilateAbout a s y := fun y => by
    simp only [dilateAbout, hc, sub_neg_eq_add, smul_sub]
    abel
  set M : Mat d := s • (1 : Mat d) with hMdef
  have hM : ∀ y : Vec d, M *ᵥ y = s • y := fun y => by
    rw [hMdef, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hMt : Mᵀ = M := by rw [hMdef, Matrix.transpose_smul, Matrix.transpose_one]
  have hdet : M.det ≠ 0 := by
    rw [hMdef, Matrix.det_smul, Matrix.det_one, mul_one]
    exact pow_ne_zero _ hs
  have hO : IsOpen {x | dilateAbout a s x ∈ U} := hUo.preimage (continuous_dilateAbout a s)
  have himg : Matrix.toLin' M '' {x | dilateAbout a s x ∈ U} = {z | z - -c ∈ U} := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      show Matrix.toLin' M x - -c ∈ U
      rw [Matrix.toLin'_apply, hM, hdil]
      exact hx
    · intro hz
      refine ⟨s⁻¹ • z, ?_, ?_⟩
      · show dilateAbout a s (s⁻¹ • z) ∈ U
        rw [← hdil, smul_inv_smul₀ hs]
        exact hz
      · rw [Matrix.toLin'_apply, hM, smul_inv_smul₀ hs]
  have hA0 : IsW1p (Matrix.toLin' M '' {x | dilateAbout a s x ∈ U}) 2 (fun z => u (z - -c))
      (fun z => Du (z - -c)) := by
    rw [himg]
    exact H1.comp_sub_of_isOpen (-c) hUo hu.1
  have hAk : ∀ k, IsW1p (Matrix.toLin' M '' {x | dilateAbout a s x ∈ U}) 2
      (fun z => Du (z - -c) k) (fun z => D2u k (z - -c)) := fun k => by
    rw [himg]
    exact H1.comp_sub_of_isOpen (-c) hUo (hu.2 k)
  have hB0 := IsW1p.comp_linearImage hdet hO hA0
  have hBk := fun k => (IsW1p.comp_linearImage hdet hO (hAk k)).const_mul s
  refine ⟨hB0.congr_ae (Eventually.of_forall fun y => ?_) (Eventually.of_forall fun y => ?_),
    fun k => (hBk k).congr_ae (Eventually.of_forall fun y => ?_)
      (Eventually.of_forall fun y => ?_)⟩
  · show u (M *ᵥ y - -c) = u (dilateAbout a s y)
    rw [hM, hdil]
  · show Mᵀ *ᵥ Du (M *ᵥ y - -c) = s • Du (dilateAbout a s y)
    rw [hMt, hM, hM, hdil]
  · show s * Du (M *ᵥ y - -c) k = (s • Du (dilateAbout a s y)) k
    rw [hM, hdil]
    rfl
  · show s • (Mᵀ *ᵥ D2u k (M *ᵥ y - -c)) = (s * s) • D2u k (dilateAbout a s y)
    rw [hMt, hM, hM, hdil, smul_smul]

variable {U : Set (Vec d)} {a : Vec d}

/-- **Continuity of the dilations `x ↦ a + t⁻¹ (x - a)`, `t ↓ 1`, in `L²(U)`** for a convex
open `U ∋ a`. After the change of variables, this is `tendsto_integral_sq_dilate_sub` for the
extension of `f` by zero. -/
theorem tendsto_eLpNorm_comp_dilateAbout_sub (hU : Convex ℝ U) (hUo : IsOpen U) (ha : a ∈ U)
    {f : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict U)) {t : ℕ → ℝ}
    (ht : Tendsto t atTop (𝓝 1)) (ht1 : ∀ n, 1 ≤ t n) :
    Tendsto (fun n => eLpNorm (fun x => f (dilateAbout a (t n)⁻¹ x) - f x) 2
      (volume.restrict U)) atTop (𝓝 0) := by
  set g := U.indicator f with hg
  have hgm : MemLp g 2 volume := (memLp_indicator_iff_restrict hUo.measurableSet).2 hf
  have ht0 : ∀ n, 0 < t n := fun n => lt_of_lt_of_le one_pos (ht1 n)
  have hgF : ∀ n, MemLp (fun x => g (dilateAbout a (t n)⁻¹ x)) 2 volume := fun n =>
    StarShapedH01.memLp_comp_dilate hgm a (inv_ne_zero (ht0 n).ne')
  have hD : ∀ n, MemLp (fun x => g (dilateAbout a (t n)⁻¹ x) - g x) 2 volume := fun n =>
    (hgF n).sub hgm
  have hI : Tendsto (fun n => ∫ x, (g (dilateAbout a (t n)⁻¹ x) - g x) ^ 2) atTop (𝓝 0) := by
    have hL := StarShapedH01.tendsto_integral_sq_dilate_sub hgm a (a := fun _ => (1 : ℝ)) ht ht1
      tendsto_const_nhds
    have hpow : Tendsto (fun n => t n ^ d) atTop (𝓝 1) := by simpa using ht.pow d
    have e : ∀ n, ∫ x, (g (dilateAbout a (t n)⁻¹ x) - g x) ^ 2 =
        t n ^ d * ∫ x, (1 * g (a + t n • (x - a)) - g x) ^ 2 := fun n => by
      rw [integral_comp_dilateAbout a (ht0 n)]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [dilateAbout_inv_dilateAbout a (ht0 n).ne']
      simp only [dilateAbout, one_mul]
      ring
    simp_rw [e]
    simpa using hpow.mul hL
  have hR := tendsto_eLpNorm_of_tendsto_integral_sq hD hI
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hR (fun _ => zero_le)
    fun n => ?_
  refine (eLpNorm_congr_ae ((ae_restrict_iff' hUo.measurableSet).2
    (Eventually.of_forall fun x hx => ?_))).trans_le
      (eLpNorm_mono_measure _ Measure.restrict_le_self)
  show f (dilateAbout a (t n)⁻¹ x) - f x = g (dilateAbout a (t n)⁻¹ x) - g x
  rw [hg, indicator_of_mem hx, indicator_of_mem (dilateAbout_mem hU ha hx
    (inv_nonneg.2 (ht0 n).le) (inv_le_one_of_one_le₀ (ht1 n)))]

/-- The same with a factor `σ_n → 1` in front of the dilate. -/
theorem tendsto_eLpNorm_mul_comp_dilateAbout_sub (hU : Convex ℝ U) (hUo : IsOpen U)
    (ha : a ∈ U) {f : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict U)) {t : ℕ → ℝ}
    (ht : Tendsto t atTop (𝓝 1)) (ht1 : ∀ n, 1 ≤ t n) {σ : ℕ → ℝ}
    (hσ : Tendsto σ atTop (𝓝 1)) :
    Tendsto (fun n => eLpNorm (fun x => σ n * f (dilateAbout a (t n)⁻¹ x) - f x) 2
      (volume.restrict U)) atTop (𝓝 0) := by
  have h0 := tendsto_eLpNorm_comp_dilateAbout_sub hU hUo ha hf ht ht1
  have hb : ∀ n, eLpNorm (fun x => σ n * f (dilateAbout a (t n)⁻¹ x) - f x) 2
      (volume.restrict U) ≤ ‖σ n‖ₑ * eLpNorm (fun x => f (dilateAbout a (t n)⁻¹ x) - f x) 2
        (volume.restrict U) + ‖σ n - 1‖ₑ * eLpNorm f 2 (volume.restrict U) := fun n => by
    have e : (fun x => σ n * f (dilateAbout a (t n)⁻¹ x) - f x) =
        fun x => σ n * (f (dilateAbout a (t n)⁻¹ x) - f x) + (σ n - 1) * f x := by
      funext x
      ring
    rw [e]
    refine (eLpNorm_add_le one_le_two).trans (le_of_eq ?_)
    rw [← eLpNorm_const_smul (σ n), ← eLpNorm_const_smul (σ n - 1)]
    rfl
  have h1 : Tendsto (fun n => ‖σ n‖ₑ) atTop (𝓝 ‖(1 : ℝ)‖ₑ) :=
    (continuous_enorm.tendsto 1).comp hσ
  have h2 : Tendsto (fun n => ‖σ n - 1‖ₑ) atTop (𝓝 ‖(1 : ℝ) - 1‖ₑ) :=
    (continuous_enorm.tendsto _).comp (hσ.sub_const 1)
  have h3 := (ENNReal.Tendsto.mul h1 (Or.inr ENNReal.zero_ne_top) h0 (Or.inr enorm_ne_top)).add
    (ENNReal.Tendsto.mul_const h2 (Or.inr hf.eLpNorm_lt_top.ne))
  simp only [mul_zero, sub_self, enorm_zero, zero_mul, add_zero] at h3
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => zero_le) hb

/-- **Continuity of the dilations in `H²(U)`**: `u ∘ dilateAbout a t⁻¹ → u` with the derivatives
of `isW2p_comp_dilateAbout`, as `t ↓ 1`. -/
theorem tendsto_w2pNorm_comp_dilateAbout_sub (hU : Convex ℝ U) (hUo : IsOpen U) (ha : a ∈ U)
    {u : Vec d → ℝ} {Du : Vec d → Vec d} {D2u : Fin d → Vec d → Vec d}
    (hu : IsW2p U 2 u Du D2u) {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 1)) (ht1 : ∀ n, 1 ≤ t n) :
    Tendsto (fun n => w2pNorm U 2 (fun x => u (dilateAbout a (t n)⁻¹ x) - u x)
      (fun x => (t n)⁻¹ • Du (dilateAbout a (t n)⁻¹ x) - Du x)
      (fun k x => ((t n)⁻¹ * (t n)⁻¹) • D2u k (dilateAbout a (t n)⁻¹ x) - D2u k x)) atTop
      (𝓝 0) := by
  have hs : Tendsto (fun n => (t n)⁻¹) atTop (𝓝 1) := by
    simpa using ht.inv₀ one_ne_zero
  have hss : Tendsto (fun n => (t n)⁻¹ * (t n)⁻¹) atTop (𝓝 1) := by
    simpa using hs.mul hs
  have h0 := tendsto_eLpNorm_comp_dilateAbout_sub hU hUo ha hu.1.1 ht ht1
  have h1 := fun k => tendsto_eLpNorm_mul_comp_dilateAbout_sub hU hUo ha (hu.1.2.1.eval k) ht
    ht1 hs
  have h2 := fun k j => tendsto_eLpNorm_mul_comp_dilateAbout_sub hU hUo ha
    ((hu.2 k).2.1.eval j) ht ht1 hss
  have key := (h0.add (tendsto_finsetSum Finset.univ fun k _ => h1 k)).add
    (tendsto_finsetSum Finset.univ fun k _ => tendsto_finsetSum Finset.univ fun j _ => h2 k j)
  simp only [Finset.sum_const_zero, add_zero] at key
  refine key.congr fun n => ?_
  simp only [w2pNorm, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]

/-- Two descriptions in `H²(O)` of functions agreeing on an open `U ⊆ O` give the same distance
to `(u, Du, D²u)` in `H²(U)` (uniqueness of weak derivatives). -/
theorem w2pNorm_sub_eq_of_eqOn {O : Set (Vec d)} (hUo : IsOpen U) (hUO : U ⊆ O)
    {v w u : Vec d → ℝ} {Gv Gw Du : Vec d → Vec d} {Hv Hw D2u : Fin d → Vec d → Vec d}
    (hv : IsW2p O 2 v Gv Hv) (hw : IsW2p O 2 w Gw Hw) (hvw : ∀ x ∈ U, v x = w x) :
    w2pNorm U 2 (fun x => v x - u x) (fun x => Gv x - Du x) (fun k x => Hv k x - D2u k x) =
      w2pNorm U 2 (fun x => w x - u x) (fun x => Gw x - Du x) (fun k x => Hw k x - D2u k x) := by
  have hvU := hv.mono hUO
  have hwU := hw.mono hUO
  have hvw' : v =ᵐ[volume.restrict U] w :=
    (ae_restrict_iff' hUo.measurableSet).2 (Eventually.of_forall hvw)
  have hG := HasWeakGradient.ae_eq hUo (hvU.1.2.2.congr_ae hvw' EventuallyEq.rfl) hwU.1.2.2
  have hH := fun k => IsW2p.ae_eq_hessian hUo hvU hwU hvw' k
  refine w2pNorm_congr_ae ?_ ?_ fun k => ?_
  · filter_upwards [hvw'] with x hx
    rw [hx]
  · filter_upwards [(ae_restrict_iff' hUo.measurableSet).2 hG] with x hx
    rw [hx]
  · filter_upwards [hH k] with x hx
    rw [hx]

/-- The triangle inequality for `H²(U)` distances. -/
theorem w2pNorm_sub_le_add (U : Set (Vec d)) (f g h : Vec d → ℝ) (F G H' : Vec d → Vec d)
    (P Q R : Fin d → Vec d → Vec d) :
    w2pNorm U 2 (fun x => f x - h x) (fun x => F x - H' x) (fun k x => P k x - R k x) ≤
      w2pNorm U 2 (fun x => f x - g x) (fun x => F x - G x) (fun k x => P k x - Q k x) +
        w2pNorm U 2 (fun x => g x - h x) (fun x => G x - H' x) (fun k x => Q k x - R k x) := by
  have h := w2pNorm_add_le (U := U) one_le_two (fun x => f x - g x) (fun x => g x - h x)
    (fun x => F x - G x) (fun x => G x - H' x) (fun k x => P k x - Q k x)
    (fun k x => Q k x - R k x)
  simp only [sub_add_sub_cancel] at h
  exact h

/-! ## The density -/

/-- **Density of smooth functions in `H²(U)`** (plan row X5, step 1), for a bounded convex open
`U ∋ a`: every `u ∈ H²(U)` is approximated in `H²(U)` by smooth compactly supported functions,
with their classical derivatives. By dilation about `a` (`t > 1`, `Ū ⊆ a + t (U - a)`), a cutoff
equal to `1` on `Ū` and mollification. -/
theorem exists_contDiff_w2pNorm_sub_lt_of_convex (hU : Convex ℝ U) (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (ha : a ∈ U) {u : Vec d → ℝ} {Du : Vec d → Vec d}
    {D2u : Fin d → Vec d → Vec d} (hu : IsW2p U 2 u Du D2u) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ φ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧
      w2pNorm U 2 (fun x => φ x - u x) (fun x => gradient φ x - Du x)
        (fun k x => smoothHess φ k x - D2u k x) < ε := by
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  set t : ℕ → ℝ := fun n => 1 + 1 / ((n : ℝ) + 1) with htdef
  have ht : Tendsto t atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [add_zero] at h
    exact h
  have ht1' : ∀ n, 1 < t n := fun n => lt_add_of_pos_right 1 (by positivity)
  have ht1 : ∀ n, 1 ≤ t n := fun n => (ht1' n).le
  obtain ⟨n, hn⟩ :=
    ((tendsto_order.1 (tendsto_w2pNorm_comp_dilateAbout_sub hU hUo ha hu ht ht1)).2 _ hε2).exists
  have hs0 : 0 < (t n)⁻¹ := inv_pos.2 (lt_trans one_pos (ht1' n))
  have hs1 : (t n)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (ht1' n)
  have hw := isW2p_comp_dilateAbout hUo a hs0.ne' hu
  set O : Set (Vec d) := {x | dilateAbout a (t n)⁻¹ x ∈ U} with hOdef
  have hO : IsOpen O := hUo.preimage (continuous_dilateAbout a _)
  have hKO : closure U ⊆ O := fun x hx => by
    have h := hU.combo_interior_closure_mem_interior (by rwa [hUo.interior_eq]) hx
      (sub_pos.2 hs1) hs0.le (by ring)
    rw [hUo.interior_eq] at h
    show dilateAbout a (t n)⁻¹ x ∈ U
    convert h using 1
    simp only [dilateAbout, smul_sub, sub_smul, one_smul]
    abel
  have hK : IsCompact (closure U) := hUb.isCompact_closure
  obtain ⟨χ, hχs, hχc, hχO, -, hχ1⟩ := exists_cutoff_of_isCompact hO hK hKO
  have hχU : ∀ x ∈ U, χ x = 1 := fun x hx => (hχ1 x (subset_closure hx)).eq_of_nhds
  have hv := hw.smooth_mul hχs hχc
  have hv0 : ∀ x, x ∉ tsupport χ → χ x * u (dilateAbout a (t n)⁻¹ x) = 0 := fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  obtain ⟨φ, hφs, hφc, hφ⟩ :=
    exists_contDiff_w2pNorm_sub_lt_of_isCompact hO hχc.isCompact hχO hv hv0 hε2
  have hUO : U ⊆ O := subset_closure.trans hKO
  refine ⟨φ, hφs, hφc, ?_⟩
  have h1 := (w2pNorm_mono hUO _ _ _).trans_lt hφ
  have h2 := (w2pNorm_sub_eq_of_eqOn (u := u) (Du := Du) (D2u := D2u) hUo hUO hv hw
    fun x hx => by rw [hχU x hx, one_mul]).trans_lt hn
  calc _ ≤ _ := w2pNorm_sub_le_add U _ _ _ _ _ _ _ _ _
    _ < ε / 2 + ε / 2 := ENNReal.add_lt_add h1 h2
    _ = ε := ENNReal.add_halves ε

end QSH
