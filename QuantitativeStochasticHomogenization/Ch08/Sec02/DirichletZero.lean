import QuantitativeStochasticHomogenization.Ch08.Sec02.Statements
import QuantitativeStochasticHomogenization.Ch03.Sec04.CutoffOpenSet
import QuantitativeStochasticHomogenization.Ch03.Sec04.WeakGradientSub
import QuantitativeStochasticHomogenization.Ch01.Sec02.TestPoincare
import QuantitativeStochasticHomogenization.Ch08.Sec01.CaccioppoliEnergy
import QuantitativeStochasticHomogenization.Ch06.Sec04.Proposition619

/-!
# Section 8.2: closure properties of `H¹_par,⊔(I × U)`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 8.2. The space `H¹_par,⊔(I × U)` of functions of `H¹_par(I × U)` vanishing on the
parabolic boundary is `IsParabolicDirichletZero` (`Ch08/Sec02/Statements.lean`): slices in
`H¹₀(U)` at almost every time and a zero weak initial trace. The proofs of Section 8.2 use it
through the following facts.

* `IsParabolicDirichletZero.linearCombination` (and `.add`, `.sub`): linear combinations stay in
  `H¹_par,⊔`, provided the pairings `∫_U v(·, t) ψ` are integrable for `t` near `t₀`;
  `isParabolicDirichletZero_zero`.
* `isParabolicDirichletZero_sub_of_sub`: two members `u₁, u₂` of `f + H¹_par,⊔` differ by an
  element of `H¹_par,⊔` (the solutions `u^ε`, `u` of Theorem 8.3 and Lemma 8.5);
  `isParabolicDirichletZero_sub_trans`: `u₁ - u₂, u₂ - u₃ ∈ H¹_par,⊔` give `u₁ - u₃ ∈ H¹_par,⊔`.
* `isParabolicDirichletZero_of_ae_eq_zero_off_compact` and
  `isParabolicDirichletZero_sub_of_ae_eq_zero_off_compact`: a function of `H¹_par` whose slices
  vanish outside a compact `K ⊆ U` and which vanishes for times in `(t₀, s)` is in `H¹_par,⊔`
  (the term `w^ε - u` of the two-scale expansion (8.14), which carries the cutoff `η` of (8.15)).
  The elliptic step is `H01_of_ae_eq_zero_off_compact`: an `H¹(U)` function vanishing outside a
  compact subset of `U` is in `H¹₀(U)`.
* `exists_integral_sq_le_of_isParabolicDirichletZero` and
  `exists_scalarRms_le_of_isParabolicDirichletZero`: the Poincaré inequality in the space
  variable, `‖v‖_{L̲²(I × U)} ≤ C(U, d) ‖∇v‖_{L̲²(I × U)}` for `v ∈ H¹_par,⊔(I × U)` and a bounded
  `U` (the `L²` term of the norm (8.3) in Lemma 8.5).
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Pairings of slices with `L²_c(U)` -/

/-- At every time of `I`, the slice of `u ∈ H¹_par(I × U)` times `ψ ∈ L²_c(U)` is integrable on
`U` (the slices are in `L²_loc(U)` at every time). -/
theorem integrable_parSlice_mul_of_isL2c {U : Set (Vec d)} {I : Set ℝ}
    (u : PDE.ParH1Function U I) {t : ℝ} (ht : t ∈ I) {ψ : Vec d → ℝ} (hψ : PDE.IsL2c U ψ) :
    Integrable (fun x => u.toFun (x, t) * ψ x) (volume.restrict U) := by
  obtain ⟨hψ2, K, hK, hKU, hψ0⟩ := hψ
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hu : MemLp (fun x => u.toFun (x, t)) 2 (volume.restrict K) := u.sliceL2loc t ht K hK hKU
  have hψK : MemLp ψ 2 (volume.restrict K) :=
    MemLp.mono_measure (Measure.restrict_mono hKU le_rfl) hψ2
  have hint : Integrable (fun x => u.toFun (x, t) * ψ x) (volume.restrict K) :=
    hu.integrable_mul hψK
  have e : (fun x => u.toFun (x, t) * ψ x) = K.indicator (fun x => u.toFun (x, t) * ψ x) := by
    funext x
    by_cases hx : x ∈ K
    · simp [hx]
    · simp [hx, hψ0 x hx]
  rw [e]
  exact ((integrable_indicator_iff hKm).2 hint).restrict

/-- For a difference of two functions of `H¹_par((t₀, t₁) × U)`, the pairings with `ψ ∈ L²_c(U)`
are integrable for every time close to `t₀`. -/
theorem eventually_integrable_parSlice_sub_mul {U : Set (Vec d)} {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    (u₁ u₂ : PDE.ParH1Function U (Ioo t₀ t₁)) {ψ : Vec d → ℝ} (hψ : PDE.IsL2c U ψ) :
    ∀ᶠ t in 𝓝[>] t₀,
      Integrable (fun x => (u₁.toFun (x, t) - u₂.toFun (x, t)) * ψ x) (volume.restrict U) := by
  filter_upwards [Ioo_mem_nhdsGT ht] with t htI
  refine ((integrable_parSlice_mul_of_isL2c u₁ htI hψ).sub
    (integrable_parSlice_mul_of_isL2c u₂ htI hψ)).congr (Eventually.of_forall fun x => ?_)
  simp only [Pi.sub_apply]
  ring

/-! ## Linear combinations -/

/-- `0 ∈ H¹_par,⊔(I × U)`. -/
theorem isParabolicDirichletZero_zero (U : Set (Vec d)) (t₀ t₁ : ℝ) :
    IsParabolicDirichletZero U t₀ t₁ (fun _ => 0) (fun _ => 0) :=
  ⟨Eventually.of_forall fun _ => H01_zero U, fun ψ _ => by simp⟩

/-- **`H¹_par,⊔(I × U)` is a vector space**: `c₁ v + c₂ w ∈ H¹_par,⊔` with spatial gradient
`c₁ Dv + c₂ Dw`, provided the pairings of the slices of `v` and `w` with `ψ ∈ L²_c(U)` are
integrable at the times close to `t₀` (which holds for differences of functions of `H¹_par`,
`eventually_integrable_parSlice_sub_mul`). -/
theorem IsParabolicDirichletZero.linearCombination {U : Set (Vec d)} {t₀ t₁ : ℝ}
    {v w : Vec d × ℝ → ℝ} {Dv Dw : Vec d × ℝ → Vec d}
    (hv : IsParabolicDirichletZero U t₀ t₁ v Dv) (hw : IsParabolicDirichletZero U t₀ t₁ w Dw)
    (hvi : ∀ ψ : Vec d → ℝ, PDE.IsL2c U ψ →
      ∀ᶠ t in 𝓝[>] t₀, Integrable (fun x => v (x, t) * ψ x) (volume.restrict U))
    (hwi : ∀ ψ : Vec d → ℝ, PDE.IsL2c U ψ →
      ∀ᶠ t in 𝓝[>] t₀, Integrable (fun x => w (x, t) * ψ x) (volume.restrict U))
    (c₁ c₂ : ℝ) :
    IsParabolicDirichletZero U t₀ t₁ (fun z => c₁ * v z + c₂ * w z)
      (fun z => c₁ • Dv z + c₂ • Dw z) := by
  refine ⟨?_, fun ψ hψ => ?_⟩
  · filter_upwards [hv.1, hw.1] with t hvt hwt
    exact hvt.linearCombination hwt c₁ c₂
  · have hlim := ((hv.2 ψ hψ).const_mul c₁).add ((hw.2 ψ hψ).const_mul c₂)
    simp only [mul_zero, add_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [hvi ψ hψ, hwi ψ hψ] with t hvt hwt
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hvt.const_mul c₁) (hwt.const_mul c₂)]
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)

/-- `v + w ∈ H¹_par,⊔(I × U)` for `v, w ∈ H¹_par,⊔(I × U)` (with the integrability of the
pairings near `t₀` of `IsParabolicDirichletZero.linearCombination`). -/
theorem IsParabolicDirichletZero.add {U : Set (Vec d)} {t₀ t₁ : ℝ}
    {v w : Vec d × ℝ → ℝ} {Dv Dw : Vec d × ℝ → Vec d}
    (hv : IsParabolicDirichletZero U t₀ t₁ v Dv) (hw : IsParabolicDirichletZero U t₀ t₁ w Dw)
    (hvi : ∀ ψ : Vec d → ℝ, PDE.IsL2c U ψ →
      ∀ᶠ t in 𝓝[>] t₀, Integrable (fun x => v (x, t) * ψ x) (volume.restrict U))
    (hwi : ∀ ψ : Vec d → ℝ, PDE.IsL2c U ψ →
      ∀ᶠ t in 𝓝[>] t₀, Integrable (fun x => w (x, t) * ψ x) (volume.restrict U)) :
    IsParabolicDirichletZero U t₀ t₁ (fun z => v z + w z) (fun z => Dv z + Dw z) := by
  have h := hv.linearCombination hw hvi hwi 1 1
  have e1 : (fun z => (1 : ℝ) * v z + 1 * w z) = fun z => v z + w z := by
    funext z
    ring
  have e2 : (fun z => (1 : ℝ) • Dv z + (1 : ℝ) • Dw z) = fun z => Dv z + Dw z := by
    funext z
    rw [one_smul, one_smul]
  rw [e1, e2] at h
  exact h

/-- `v - w ∈ H¹_par,⊔(I × U)` for `v, w ∈ H¹_par,⊔(I × U)` (with the integrability of the
pairings near `t₀` of `IsParabolicDirichletZero.linearCombination`). -/
theorem IsParabolicDirichletZero.sub {U : Set (Vec d)} {t₀ t₁ : ℝ}
    {v w : Vec d × ℝ → ℝ} {Dv Dw : Vec d × ℝ → Vec d}
    (hv : IsParabolicDirichletZero U t₀ t₁ v Dv) (hw : IsParabolicDirichletZero U t₀ t₁ w Dw)
    (hvi : ∀ ψ : Vec d → ℝ, PDE.IsL2c U ψ →
      ∀ᶠ t in 𝓝[>] t₀, Integrable (fun x => v (x, t) * ψ x) (volume.restrict U))
    (hwi : ∀ ψ : Vec d → ℝ, PDE.IsL2c U ψ →
      ∀ᶠ t in 𝓝[>] t₀, Integrable (fun x => w (x, t) * ψ x) (volume.restrict U)) :
    IsParabolicDirichletZero U t₀ t₁ (fun z => v z - w z) (fun z => Dv z - Dw z) := by
  have h := hv.linearCombination hw hvi hwi 1 (-1)
  have e1 : (fun z => (1 : ℝ) * v z + -1 * w z) = fun z => v z - w z := by
    funext z
    ring
  have e2 : (fun z => (1 : ℝ) • Dv z + (-1 : ℝ) • Dw z) = fun z => Dv z - Dw z := by
    funext z
    rw [one_smul, neg_one_smul, sub_eq_add_neg]
  rw [e1, e2] at h
  exact h

/-- **Two members of `f + H¹_par,⊔(I × U)` differ by an element of `H¹_par,⊔(I × U)`**: if
`u₁ - f` and `u₂ - f` are in `H¹_par,⊔`, so is `u₁ - u₂`. -/
theorem isParabolicDirichletZero_sub_of_sub {U : Set (Vec d)} {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    {f u₁ u₂ : PDE.ParH1Function U (Ioo t₀ t₁)}
    (h₁ : IsParabolicDirichletZero U t₀ t₁ (fun z => u₁.toFun z - f.toFun z)
      (fun z => u₁.grad z - f.grad z))
    (h₂ : IsParabolicDirichletZero U t₀ t₁ (fun z => u₂.toFun z - f.toFun z)
      (fun z => u₂.grad z - f.grad z)) :
    IsParabolicDirichletZero U t₀ t₁ (fun z => u₁.toFun z - u₂.toFun z)
      (fun z => u₁.grad z - u₂.grad z) := by
  have h := h₁.sub h₂ (fun ψ hψ => eventually_integrable_parSlice_sub_mul ht u₁ f hψ)
    (fun ψ hψ => eventually_integrable_parSlice_sub_mul ht u₂ f hψ)
  have e1 : (fun z => (u₁.toFun z - f.toFun z) - (u₂.toFun z - f.toFun z)) =
      fun z => u₁.toFun z - u₂.toFun z := by
    funext z
    ring
  have e2 : (fun z => (u₁.grad z - f.grad z) - (u₂.grad z - f.grad z)) =
      fun z => u₁.grad z - u₂.grad z := by
    funext z
    abel
  rw [e1, e2] at h
  exact h

/-- If `u₁ - u₂` and `u₂ - u₃` are in `H¹_par,⊔(I × U)`, so is `u₁ - u₃`. -/
theorem isParabolicDirichletZero_sub_trans {U : Set (Vec d)} {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    {u₁ u₂ u₃ : PDE.ParH1Function U (Ioo t₀ t₁)}
    (h₁₂ : IsParabolicDirichletZero U t₀ t₁ (fun z => u₁.toFun z - u₂.toFun z)
      (fun z => u₁.grad z - u₂.grad z))
    (h₂₃ : IsParabolicDirichletZero U t₀ t₁ (fun z => u₂.toFun z - u₃.toFun z)
      (fun z => u₂.grad z - u₃.grad z)) :
    IsParabolicDirichletZero U t₀ t₁ (fun z => u₁.toFun z - u₃.toFun z)
      (fun z => u₁.grad z - u₃.grad z) := by
  have h := h₁₂.add h₂₃ (fun ψ hψ => eventually_integrable_parSlice_sub_mul ht u₁ u₂ hψ)
    (fun ψ hψ => eventually_integrable_parSlice_sub_mul ht u₂ u₃ hψ)
  have e1 : (fun z => (u₁.toFun z - u₂.toFun z) + (u₂.toFun z - u₃.toFun z)) =
      fun z => u₁.toFun z - u₃.toFun z := by
    funext z
    ring
  have e2 : (fun z => (u₁.grad z - u₂.grad z) + (u₂.grad z - u₃.grad z)) =
      fun z => u₁.grad z - u₃.grad z := by
    funext z
    abel
  rw [e1, e2] at h
  exact h

/-! ## Functions vanishing near the parabolic boundary -/

/-- **An `H¹(U)` function vanishing outside a compact subset of `U` is in `H¹₀(U)`**: if
`u ∈ L²(U)` has weak gradient `g ∈ L²(U)` in the open set `U`, and `u` and `g` vanish almost
everywhere on `U \ K` for a compact `K ⊆ U`, then `u ∈ H¹₀(U)` with gradient `g`. -/
theorem H01_of_ae_eq_zero_off_compact {U K : Set (Vec d)} (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) {u : Vec d → ℝ} {g : Vec d → Vec d} (hu : MemLp u 2 (volume.restrict U))
    (hg : ∀ i, MemLp (fun x => g x i) 2 (volume.restrict U)) (hw : HasWeakGradient U u g)
    (h0 : ∀ᵐ x ∂(volume.restrict (U \ K)), u x = 0 ∧ g x = 0) : H01 U u g := by
  obtain ⟨χ, hχ, hχc, hχU, -, hχ1⟩ := exists_cutoff_of_isCompact hU hK hKU
  have h := h01_cutoff_mul_of_isOpen hU hu hg hw hχ hχc hχU
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have h0' : ∀ᵐ x ∂(volume.restrict U), x ∉ K → u x = 0 ∧ g x = 0 := by
    rw [ae_restrict_iff' (hU.measurableSet.diff hKm)] at h0
    rw [ae_restrict_iff' hU.measurableSet]
    filter_upwards [h0] with x hx hxU hxK using hx ⟨hxU, hxK⟩
  have hdχK : ∀ x ∈ K, gradient χ x = 0 := fun x hx => by
    funext i
    simp only [gradient, coordinateDerivative]
    rw [(hχ1 x hx).fderiv_eq]
    simp
  refine h.congr_ae hU ?_ ?_
  · filter_upwards [h0'] with x hx
    by_cases hxK : x ∈ K
    · rw [(hχ1 x hxK).self_of_nhds, one_mul]
    · rw [(hx hxK).1, mul_zero]
  · filter_upwards [h0'] with x hx
    by_cases hxK : x ∈ K
    · rw [(hχ1 x hxK).self_of_nhds, one_smul, hdχK x hxK, smul_zero, add_zero]
    · rw [(hx hxK).1, (hx hxK).2, smul_zero, zero_smul, add_zero]

/-- Almost everywhere on `B × I` gives, at almost every time of `I`, almost everywhere on `B`. -/
private theorem ae_ae_parSlice_of_ae_restrict_prod {B : Set (Vec d)} {I : Set ℝ}
    {P : Vec d × ℝ → Prop}
    (h : ∀ᵐ z ∂(volume : Measure (Vec d × ℝ)).restrict (B ×ˢ I), P z) :
    ∀ᵐ t ∂(volume.restrict I), ∀ᵐ x ∂(volume.restrict B), P (x, t) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at h
  have h' := (Measure.measurePreserving_swap (μ := volume.restrict I)
    (ν := volume.restrict B)).quasiMeasurePreserving.ae h
  exact Measure.ae_ae_of_ae_prod h'

/-- **Functions vanishing near the parabolic boundary are in `H¹_par,⊔(I × U)`**. Let `U` be open,
`K ⊆ U` compact and `t₀ < s`. If at almost every time the slice of `v` is in `H¹(U)` with weak
gradient the slice of `Dv`, `v` and `Dv` vanish almost everywhere on `(U \ K) × I`, and the
pairings `∫_U v(·, t) ψ` with `ψ ∈ L²_c(U)` vanish for `t ∈ (t₀, s)`, then
`v ∈ H¹_par,⊔(I × U)`. -/
theorem isParabolicDirichletZero_of_ae_eq_zero_off_compact {U K : Set (Vec d)} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) {t₀ t₁ s : ℝ} (hs : t₀ < s)
    {v : Vec d × ℝ → ℝ} {Dv : Vec d × ℝ → Vec d}
    (hslice : ∀ᵐ t ∂(volume.restrict (Ioo t₀ t₁)),
      MemLp (PDE.parSlice v t) 2 (volume.restrict U) ∧
        (∀ i, MemLp (fun x => Dv (x, t) i) 2 (volume.restrict U)) ∧
        HasWeakGradient U (PDE.parSlice v t) (PDE.parSlice Dv t))
    (hzero : ∀ᵐ z ∂(volume.restrict ((U \ K) ×ˢ Ioo t₀ t₁)), v z = 0 ∧ Dv z = 0)
    (hinit : ∀ t ∈ Ioo t₀ s, ∀ ψ : Vec d → ℝ, PDE.IsL2c U ψ → ∫ x in U, v (x, t) * ψ x = 0) :
    IsParabolicDirichletZero U t₀ t₁ v Dv := by
  refine ⟨?_, fun ψ hψ => ?_⟩
  · filter_upwards [hslice, ae_ae_parSlice_of_ae_restrict_prod hzero] with t ht hz
    exact H01_of_ae_eq_zero_off_compact hU hK hKU ht.1 ht.2.1 ht.2.2 hz
  · refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [Ioo_mem_nhdsGT hs] with t ht
    exact (hinit t ht ψ hψ).symm

/-- **The difference of two functions of `H¹_par(I × U)` that agree near the parabolic boundary
is in `H¹_par,⊔(I × U)`**: `U` open, `K ⊆ U` compact, `t₀ < s ≤ t₁`, `u₁ = u₂` and
`∇u₁ = ∇u₂` almost everywhere on `(U \ K) × I`, and `u₁ = u₂` almost everywhere on
`U × (t₀, s)`. -/
theorem isParabolicDirichletZero_sub_of_ae_eq_zero_off_compact {U K : Set (Vec d)}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) {t₀ t₁ s : ℝ} (hs : t₀ < s) (hst : s ≤ t₁)
    (u₁ u₂ : PDE.ParH1Function U (Ioo t₀ t₁))
    (hzero : ∀ᵐ z ∂(volume.restrict ((U \ K) ×ˢ Ioo t₀ t₁)),
      u₁.toFun z = u₂.toFun z ∧ u₁.grad z = u₂.grad z)
    (hinit : ∀ᵐ z ∂(volume.restrict (U ×ˢ Ioo t₀ s)), u₁.toFun z = u₂.toFun z) :
    IsParabolicDirichletZero U t₀ t₁ (fun z => u₁.toFun z - u₂.toFun z)
      (fun z => u₁.grad z - u₂.grad z) := by
  have hsub : Ioo t₀ s ⊆ Ioo t₀ t₁ := Ioo_subset_Ioo_right hst
  have hslice : ∀ u : PDE.ParH1Function U (Ioo t₀ t₁), ∀ᵐ t ∂(volume.restrict (Ioo t₀ t₁)),
      MemLp (PDE.parSlice u.toFun t) 2 (volume.restrict U) ∧
        (∀ i, MemLp (fun x => u.grad (x, t) i) 2 (volume.restrict U)) ∧
        HasWeakGradient U (PDE.parSlice u.toFun t) (PDE.parSlice u.grad t) := fun u => by
    filter_upwards [ae_slice_memLp_restrict hU.measurableSet u.memL2,
      ae_all_iff.2 fun i => ae_slice_memLp_restrict hU.measurableSet (u.gradMemL2 i),
      u.sliceWeakGradient] with t ht hg hw
    refine ⟨ht, hg, fun i => ⟨?_, ?_, fun φ hφ => ?_⟩⟩
    · exact locallyIntegrableOn_of_locallyIntegrable_restrict
        (ht.locallyIntegrable (by norm_num))
    · exact locallyIntegrableOn_of_locallyIntegrable_restrict
        ((hg i).locallyIntegrable (by norm_num))
    · simpa only [coordinateDerivative, unitVector, PDE.basisVec] using
        hw i φ hφ.1 hφ.2.1 hφ.2.2
  -- the pairings vanish on `(t₀, s)`: almost every time, then every time by weak continuity
  have hpair : ∀ t ∈ Ioo t₀ s, ∀ ψ : Vec d → ℝ, PDE.IsL2c U ψ →
      ∫ x in U, (u₁.toFun (x, t) - u₂.toFun (x, t)) * ψ x = 0 := by
    intro t ht ψ hψ
    let P : ℝ → ℝ := fun τ => (∫ x in U, u₁.toFun (x, τ) * ψ x) - ∫ x in U, u₂.toFun (x, τ) * ψ x
    have hPeq : ∀ τ ∈ Ioo t₀ t₁,
        ∫ x in U, (u₁.toFun (x, τ) - u₂.toFun (x, τ)) * ψ x = P τ := fun τ hτ => by
      show _ = (∫ x in U, u₁.toFun (x, τ) * ψ x) - ∫ x in U, u₂.toFun (x, τ) * ψ x
      rw [← integral_sub (integrable_parSlice_mul_of_isL2c u₁ hτ hψ)
        (integrable_parSlice_mul_of_isL2c u₂ hτ hψ)]
      exact integral_congr_ae (Eventually.of_forall fun x => by ring)
    have hPc : ContinuousOn P (Ioo t₀ s) :=
      ((u₁.weakCont ψ hψ).sub (u₂.weakCont ψ hψ)).mono hsub
    have hPae : P =ᵐ[volume.restrict (Ioo t₀ s)] fun _ => 0 := by
      have h2 := ae_ae_parSlice_of_ae_restrict_prod hinit
      filter_upwards [h2, ae_restrict_mem measurableSet_Ioo] with τ hτ hτm
      rw [← hPeq τ (hsub hτm)]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hτ] with x hx
      simp [hx]
    rw [hPeq t (hsub ht)]
    exact Measure.eqOn_open_of_ae_eq hPae isOpen_Ioo hPc continuousOn_const ht
  refine isParabolicDirichletZero_of_ae_eq_zero_off_compact hU hK hKU hs ?_ ?_ hpair
  · filter_upwards [hslice u₁, hslice u₂] with t h₁ h₂
    exact ⟨h₁.1.sub h₂.1, fun i => (h₁.2.1 i).sub (h₂.2.1 i), hasWeakGradient_sub h₁.2.2 h₂.2.2⟩
  · filter_upwards [hzero] with z hz
    exact ⟨sub_eq_zero.2 hz.1, sub_eq_zero.2 hz.2⟩

/-! ## The Poincaré inequality in the space variable -/

/-- **Poincaré inequality on the slices** of `v ∈ H¹_par,⊔(I × U)` for a bounded `U`:
`∫_{U × I} v² ≤ C(U, d) ∫_{U × I} |∇v|²`, for spatial gradients in `L²(U × I)`.

Difference of form (lc-chk3, 8 Dec, ra04 F6): "By the Poincaré inequality" (19342), with `C(δ, d, Λ)` in
Lemma 8.5; the `H¹₀` Poincaré inequality on each time slice plus Fubini, with `C = C_P(d)R²` for `U` in a cube
of size `R` (norms without `|U|^{-1/d}`; `R = 1/2` for `U ⊆ □₀` gives `C(d)`). -/
theorem exists_integral_sq_le_of_isParabolicDirichletZero [NeZero d] {U : Set (Vec d)}
    (hU : Bornology.IsBounded U) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (t₀ t₁ : ℝ) (v : Vec d × ℝ → ℝ) (Dv : Vec d × ℝ → Vec d),
      IsParabolicDirichletZero U t₀ t₁ v Dv →
      (∀ i, MemLp (fun z => Dv z i) 2 (volume.restrict (U ×ˢ Ioo t₀ t₁))) →
      ∫ z in U ×ˢ Ioo t₀ t₁, v z ^ 2 ≤ K * ∫ z in U ×ˢ Ioo t₀ t₁, euclideanSq (Dv z) := by
  obtain ⟨R, hR, hUR⟩ := exists_subset_cube_of_isBounded hU
  have hK : 0 ≤ testPoincareConstant d * R ^ 2 :=
    mul_nonneg (testPoincareConstant_nonneg d) (sq_nonneg _)
  refine ⟨testPoincareConstant d * R ^ 2, hK, fun t₀ t₁ v Dv hv hDv => ?_⟩
  have hDi : Integrable (fun z => euclideanSq (Dv z)) (volume.restrict (U ×ˢ Ioo t₀ t₁)) := by
    have h : (fun z => euclideanSq (Dv z)) = fun z => ∑ i, (Dv z i) ^ 2 := by
      funext z
      simp [euclideanSq, dot, sq]
    rw [h]
    exact integrable_finsetSum _ fun i _ => (hDv i).integrable_sq
  by_cases hvi : Integrable (fun z => v z ^ 2) (volume.restrict (U ×ˢ Ioo t₀ t₁))
  swap
  · rw [integral_undef hvi]
    exact mul_nonneg hK (integral_nonneg fun z => euclideanSq_nonneg _)
  have hmeas : (volume.restrict U).prod (volume.restrict (Ioo t₀ t₁)) =
      (volume : Measure (Vec d × ℝ)).restrict (U ×ˢ Ioo t₀ t₁) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  rw [← hmeas] at hvi hDi ⊢
  rw [integral_prod_symm _ hvi, integral_prod_symm _ hDi, ← integral_const_mul]
  refine integral_mono_ae hvi.integral_prod_right (hDi.integral_prod_right.const_mul _) ?_
  filter_upwards [hv.1] with t ht
  exact setIntegral_sq_le_of_H01 0 hR hUR ht

/-- **Poincaré inequality in `H¹_par,⊔(I × U)`**, normalized form: for a bounded `U` there is
`C(U, d)` with `‖v‖_{L̲²(I × U)} ≤ C ‖∇v‖_{L̲²(I × U)}` for every `v ∈ H¹_par,⊔(I × U)` with spatial
gradient in `L²(U × I)`. -/
theorem exists_scalarRms_le_of_isParabolicDirichletZero [NeZero d] {U : Set (Vec d)}
    (hU : Bornology.IsBounded U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t₀ t₁ : ℝ) (v : Vec d × ℝ → ℝ) (Dv : Vec d × ℝ → Vec d),
      IsParabolicDirichletZero U t₀ t₁ v Dv →
      (∀ i, MemLp (fun z => Dv z i) 2 (volume.restrict (U ×ˢ Ioo t₀ t₁))) →
      scalarRms volume (U ×ˢ Ioo t₀ t₁) v ≤ C * vectorRms volume (U ×ˢ Ioo t₀ t₁) Dv := by
  obtain ⟨K, hK, hKle⟩ := exists_integral_sq_le_of_isParabolicDirichletZero hU
  refine ⟨Real.sqrt K, Real.sqrt_nonneg _, fun t₀ t₁ v Dv hv hDv => ?_⟩
  have h := hKle t₀ t₁ v Dv hv hDv
  unfold scalarRms vectorRms
  rw [← Real.sqrt_mul hK]
  refine Real.sqrt_le_sqrt ?_
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  have hc : 0 ≤ (volume.real (U ×ˢ Ioo t₀ t₁))⁻¹ := inv_nonneg.mpr measureReal_nonneg
  calc (volume.real (U ×ˢ Ioo t₀ t₁))⁻¹ * ∫ z in U ×ˢ Ioo t₀ t₁, v z ^ 2
      ≤ (volume.real (U ×ˢ Ioo t₀ t₁))⁻¹ *
          (K * ∫ z in U ×ˢ Ioo t₀ t₁, euclideanSq (Dv z)) :=
        mul_le_mul_of_nonneg_left h hc
    _ = K * ((volume.real (U ×ˢ Ioo t₀ t₁))⁻¹ *
          ∫ z in U ×ˢ Ioo t₀ t₁, euclideanSq (Dv z)) := by ring

end QSH
