import QuantitativeStochasticHomogenization.AppB.HalfSpaceReflectionH2
import QuantitativeStochasticHomogenization.AppB.NegativeSobolevTwo
import QuantitativeStochasticHomogenization.Ch01.Sec04.Lemma113
import QuantitativeStochasticHomogenization.Ch01.Sec04.CubePoincare
import QuantitativeStochasticHomogenization.Ch02.Sec02.CubeCaccioppoli
import QuantitativeStochasticHomogenization.Ch03.Sec04.GaussianTestExtension

/-!
# The Nečas extension from `□₀` to `□₁`

Library helpers for the Nečas inequality on `□₀` (no statement of the book). In each coordinate
in turn, a function on a box is reflected across both faces by the higher-order reflection
`u ↦ 3 u(2c - x_j) - 2 u((3c - x_j)/2)`, which keeps `H¹`. The adjoint of the reflection maps a
test of the larger box to a smooth function vanishing on the reflection planes, a limit of tests
of the smaller box, so the `H⁻¹` norm of each gradient component is controlled as well.
The public results: `necasCubeExtension`, `necasCubeExtensionGrad`, `necasCubeExtension_sub`,
`necasCubeExtension_eq_of_mem`, `H1_necasCubeExtension`, `eLpNorm_necasCubeExtension_le`,
`negativeSobolevOneNorm_necasCubeExtensionGrad_le`.
-/

open MeasureTheory Filter Set
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The affine scalings about a coordinate plane -/

/-- `x ↦ x` with the coordinate `j` replaced by `c + t (x_j - c)`. -/
private def planeScaling (j : Fin d) (c t : ℝ) (x : Vec d) : Vec d :=
  Function.update x j (c + t * (x j - c))

private theorem planeScaling_self (j : Fin d) (c t : ℝ) (x : Vec d) :
    planeScaling j c t x j = c + t * (x j - c) := by
  simp [planeScaling]

private theorem planeScaling_ne {j k : Fin d} (h : k ≠ j) (c t : ℝ) (x : Vec d) :
    planeScaling j c t x k = x k := by
  simp [planeScaling, Function.update_of_ne h]

private theorem planeScaling_cancel {s t : ℝ} (h : s * t = 1) (j : Fin d) (c : ℝ) (x : Vec d) :
    planeScaling j c s (planeScaling j c t x) = x := by
  funext k
  by_cases hk : k = j
  · subst hk
    rw [planeScaling_self, planeScaling_self]
    have : c + s * (c + t * (x k - c) - c) = c + (s * t) * (x k - c) := by ring
    rw [this, h]
    ring
  · rw [planeScaling_ne hk, planeScaling_ne hk]

private theorem continuous_planeScaling (j : Fin d) (c t : ℝ) :
    Continuous (planeScaling j c t) :=
  continuous_id.update j (continuous_const.add (continuous_const.mul
    ((continuous_apply j).sub continuous_const)))

private def planeScalingHomeomorph (j : Fin d) (c : ℝ) {t : ℝ} (ht : t ≠ 0) :
    Vec d ≃ₜ Vec d where
  toFun := planeScaling j c t
  invFun := planeScaling j c t⁻¹
  left_inv x := planeScaling_cancel (inv_mul_cancel₀ ht) j c x
  right_inv x := planeScaling_cancel (mul_inv_cancel₀ ht) j c x
  continuous_toFun := continuous_planeScaling j c t
  continuous_invFun := continuous_planeScaling j c t⁻¹

private theorem measurableEmbedding_planeScaling (j : Fin d) (c : ℝ) {t : ℝ} (ht : t ≠ 0) :
    MeasurableEmbedding (planeScaling j c t) :=
  (planeScalingHomeomorph j c ht).measurableEmbedding

private theorem planeScaling_eq (j : Fin d) (c t : ℝ) (x : Vec d) :
    planeScaling j c t x =
      halfSpaceScaling j t (x + -Pi.single j c) + Pi.single j c := by
  funext k
  rw [Pi.add_apply, halfSpaceScaling_apply]
  by_cases hk : k = j
  · subst hk
    simp [planeScaling, reflectionWeight]
    ring
  · simp [planeScaling, reflectionWeight, hk]

private theorem map_planeScaling_volume (j : Fin d) (c : ℝ) {t : ℝ} (ht : t ≠ 0) :
    Measure.map (planeScaling j c t) (volume : Measure (Vec d)) =
      ENNReal.ofReal |t⁻¹| • volume := by
  have he : planeScaling j c t = (fun y => y + Pi.single j c) ∘ halfSpaceScaling j t ∘
      (fun x => x + -Pi.single j c) := funext fun x => planeScaling_eq j c t x
  have hm1 : Measurable (fun x : Vec d => x + -Pi.single j c) := measurable_add_const _
  have hm2 : Measurable (halfSpaceScaling j t) := (halfSpaceScaling j t).continuous.measurable
  have hm3 : Measurable (fun y : Vec d => y + Pi.single j c) := measurable_add_const _
  rw [he, ← Measure.map_map hm3 (hm2.comp hm1), ← Measure.map_map hm2 hm1,
    map_add_right_eq_self (volume : Measure (Vec d)) (-Pi.single j c),
    map_halfSpaceScaling_volume ht, Measure.map_smul,
    map_add_right_eq_self (volume : Measure (Vec d)) (Pi.single j c)]
  exact hm3.aemeasurable

private theorem integral_comp_planeScaling (j : Fin d) (c : ℝ) {t : ℝ} (ht : t ≠ 0)
    (F : Vec d → ℝ) :
    ∫ x, F (planeScaling j c t x) = |t⁻¹| * ∫ y, F y := by
  rw [← (measurableEmbedding_planeScaling j c ht).integral_map, map_planeScaling_volume j c ht,
    integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul]

private theorem map_planeScaling_restrict (j : Fin d) (c : ℝ) {t : ℝ} (ht : t ≠ 0)
    {M : Set (Vec d)} (hM : MeasurableSet M) :
    Measure.map (planeScaling j c t) (volume.restrict (planeScaling j c t ⁻¹' M)) =
      ENNReal.ofReal |t⁻¹| • volume.restrict M := by
  rw [← Measure.restrict_map (continuous_planeScaling j c t).measurable hM,
    map_planeScaling_volume j c ht, Measure.restrict_smul]

/-- **Change of variables** `y = σ x` on a collar `L` whose image lies in `M`. -/
private theorem setIntegral_comp_planeScaling (j : Fin d) (c : ℝ) {t : ℝ} (ht : t ≠ 0)
    {L M : Set (Vec d)} (hL : MeasurableSet L) (hM : MeasurableSet M)
    (h1 : ∀ x ∈ L, planeScaling j c t x ∈ M) (F ψ : Vec d → ℝ)
    (h2 : ∀ y ∈ M, planeScaling j c t⁻¹ y ∉ L → ψ (planeScaling j c t⁻¹ y) = 0) :
    ∫ x in L, F (planeScaling j c t x) * ψ x =
      |t⁻¹| * ∫ y in M, F y * ψ (planeScaling j c t⁻¹ y) := by
  have hst : t⁻¹ * t = 1 := inv_mul_cancel₀ ht
  have hts : t * t⁻¹ = 1 := mul_inv_cancel₀ ht
  rw [← integral_indicator hL, ← integral_indicator hM]
  have key : L.indicator (fun x => F (planeScaling j c t x) * ψ x) = fun x =>
      (fun y => L.indicator (fun _ => (1 : ℝ)) (planeScaling j c t⁻¹ y) *
        (F y * ψ (planeScaling j c t⁻¹ y))) (planeScaling j c t x) := by
    funext x
    simp only [planeScaling_cancel hst]
    by_cases hx : x ∈ L <;> simp [hx]
  rw [key, integral_comp_planeScaling j c ht]
  congr 1
  congr 1
  funext y
  by_cases hy : y ∈ M
  · rw [indicator_of_mem hy]
    by_cases hl : planeScaling j c t⁻¹ y ∈ L
    · rw [indicator_of_mem hl]
      ring
    · rw [indicator_of_notMem hl, h2 y hy hl]
      ring
  · rw [indicator_of_notMem hy]
    have hl : planeScaling j c t⁻¹ y ∉ L := fun hl => hy (by
      simpa [planeScaling_cancel hts] using h1 _ hl)
    rw [indicator_of_notMem hl]
    ring

/-- Integrability of `f ∘ σ` on a collar `L` whose image lies in `M`. -/
private theorem integrableOn_comp_planeScaling (j : Fin d) (c : ℝ) {t : ℝ} (ht : t ≠ 0)
    {L M : Set (Vec d)} (hM : MeasurableSet M) (h1 : ∀ x ∈ L, planeScaling j c t x ∈ M)
    {f : Vec d → ℝ} (hf : IntegrableOn f M) :
    IntegrableOn (fun x => f (planeScaling j c t x)) L := by
  have h : Integrable f (Measure.map (planeScaling j c t)
      (volume.restrict (planeScaling j c t ⁻¹' M))) := by
    rw [map_planeScaling_restrict j c ht hM]
    exact hf.smul_measure ENNReal.ofReal_ne_top
  rw [(measurableEmbedding_planeScaling j c ht).integrable_map_iff] at h
  exact h.mono_measure (Measure.restrict_mono h1 le_rfl)

/-- `L²` of `f ∘ σ` on a collar `L` whose image lies in `M`, with the bound. -/
private theorem memLp_comp_planeScaling (j : Fin d) (c : ℝ) {t : ℝ} (ht : t ≠ 0)
    {L M : Set (Vec d)} (hM : MeasurableSet M) (h1 : ∀ x ∈ L, planeScaling j c t x ∈ M)
    {f : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict M)) :
    MemLp (fun x => f (planeScaling j c t x)) 2 (volume.restrict L) := by
  have h : MemLp f 2 (Measure.map (planeScaling j c t)
      (volume.restrict (planeScaling j c t ⁻¹' M))) := by
    rw [map_planeScaling_restrict j c ht hM]
    exact hf.smul_measure ENNReal.ofReal_ne_top
  rw [(measurableEmbedding_planeScaling j c ht).memLp_map_measure_iff] at h
  exact h.mono_measure (Measure.restrict_mono h1 le_rfl)

/-! ## Boxes, collars and the face reflection -/

/-- The open box `∏_i (lo_i, hi_i)`. -/
private def necasBox (lo hi : Vec d) : Set (Vec d) := Set.pi univ fun i => Ioo (lo i) (hi i)

private theorem isOpen_necasBox (lo hi : Vec d) : IsOpen (necasBox lo hi) :=
  isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo

private theorem mem_necasBox_split (j : Fin d) {lo hi x : Vec d} :
    x ∈ necasBox lo hi ↔ (lo j < x j ∧ x j < hi j) ∧ ∀ k, k ≠ j → lo k < x k ∧ x k < hi k := by
  simp only [necasBox, Set.mem_univ_pi, mem_Ioo]
  exact ⟨fun h => ⟨h j, fun k _ => h k⟩, fun h k => by
    by_cases hk : k = j
    · subst hk; exact h.1
    · exact h.2 k hk⟩

/-- The lower end of the box extended in the coordinate `j` by its width on both sides. -/
private def extLo (j : Fin d) (lo hi : Vec d) : Vec d := Function.update lo j (2 * lo j - hi j)

/-- The upper end of the box extended in the coordinate `j` by its width on both sides. -/
private def extHi (j : Fin d) (lo hi : Vec d) : Vec d := Function.update hi j (2 * hi j - lo j)

private theorem mem_extBox {j : Fin d} {lo hi x : Vec d} :
    x ∈ necasBox (extLo j lo hi) (extHi j lo hi) ↔
      (2 * lo j - hi j < x j ∧ x j < 2 * hi j - lo j) ∧
        ∀ k, k ≠ j → lo k < x k ∧ x k < hi k := by
  rw [mem_necasBox_split j]
  simp only [extLo, extHi, Function.update_self]
  refine and_congr_right fun _ => forall_congr' fun k => imp_congr_right fun hk => ?_
  rw [Function.update_of_ne hk, Function.update_of_ne hk]

private theorem volume_plane (j : Fin d) (c : ℝ) : volume {x : Vec d | x j = c} = 0 := by
  have h : {x : Vec d | x j = c} = (fun x => x + -Pi.single j c) ⁻¹' {x : Vec d | x j = 0} := by
    ext x
    simp [add_neg_eq_zero]
  rw [h, measure_preimage_add_right]
  exact volume_coordinatePlane j

/-- The value in a collar: `l₁ f(σ_{-1} x) + l₂ f(σ_{-1/2} x)` about the plane `x_j = c`. -/
private def collarValue (j : Fin d) (c l₁ l₂ : ℝ) (f : Vec d → ℝ) (x : Vec d) : ℝ :=
  l₁ * f (planeScaling j c (-1) x) + l₂ * f (planeScaling j c (-1 / 2) x)

/-- **The reflection across the two faces `x_j = a`, `x_j = b`** with coefficients `(l₁, l₂)`. -/
private def faceExt (j : Fin d) (a b l₁ l₂ : ℝ) (f : Vec d → ℝ) (x : Vec d) : ℝ :=
  if x j < a then collarValue j a l₁ l₂ f x
  else if b < x j then collarValue j b l₁ l₂ f x else f x

/-- The adjoint test of `faceExt`. -/
private def faceAdj (j : Fin d) (a b m₁ m₂ : ℝ) (ψ : Vec d → ℝ) (y : Vec d) : ℝ :=
  ψ y + m₁ * (ψ (planeScaling j a (-1) y) + ψ (planeScaling j b (-1) y)) +
    2 * m₂ * (ψ (planeScaling j a (-2) y) + ψ (planeScaling j b (-2) y))

private theorem integrable_mul_bdd {μ : Measure (Vec d)} {f g : Vec d → ℝ} (hf : Integrable f μ)
    (hg : Continuous g) {K : ℝ} (hK : ∀ x, |g x| ≤ K) : Integrable (fun x => f x * g x) μ :=
  hf.mul_bdd hg.aestronglyMeasurable (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs]; exact hK x)

private theorem neg_one_inv : (-1 : ℝ)⁻¹ = -1 := by norm_num

private theorem neg_half_inv : (-1 / 2 : ℝ)⁻¹ = -2 := by norm_num

/-- One collar: the change of variables of both terms of `collarValue`. -/
private theorem setIntegral_collarValue_mul (j : Fin d) (c l₁ l₂ : ℝ) {L M : Set (Vec d)}
    (hL : MeasurableSet L) (hM : MeasurableSet M)
    (h1 : ∀ x ∈ L, planeScaling j c (-1) x ∈ M ∧ planeScaling j c (-1 / 2) x ∈ M)
    (h2 : ∀ y ∈ M, planeScaling j c (-1) y ∈ L) {ψ : Vec d → ℝ}
    (h3 : ∀ y ∈ M, planeScaling j c (-2) y ∉ L → ψ (planeScaling j c (-2) y) = 0)
    {f : Vec d → ℝ} (hf : IntegrableOn f M) (hψ : Continuous ψ) {K : ℝ} (hK : ∀ x, |ψ x| ≤ K) :
    ∫ x in L, collarValue j c l₁ l₂ f x * ψ x =
      ∫ y in M, f y * (l₁ * ψ (planeScaling j c (-1) y) +
        2 * l₂ * ψ (planeScaling j c (-2) y)) := by
  have hm1 : (-1 : ℝ) ≠ 0 := by norm_num
  have hm2 : (-1 / 2 : ℝ) ≠ 0 := by norm_num
  have i1 := integrable_mul_bdd (integrableOn_comp_planeScaling j c hm1 hM
    (fun x hx => (h1 x hx).1) hf) hψ hK
  have i2 := integrable_mul_bdd (integrableOn_comp_planeScaling j c hm2 hM
    (fun x hx => (h1 x hx).2) hf) hψ hK
  have e1 := setIntegral_comp_planeScaling j c hm1 hL hM (fun x hx => (h1 x hx).1) f ψ
    (fun y hy hn => absurd (by rw [neg_one_inv]; exact h2 y hy) hn)
  have e2 := setIntegral_comp_planeScaling j c hm2 hL hM (fun x hx => (h1 x hx).2) f ψ
    (fun y hy hn => by rw [neg_half_inv] at hn ⊢; exact h3 y hy hn)
  rw [neg_one_inv] at e1
  rw [neg_half_inv] at e2
  have hc1 : Continuous fun y => ψ (planeScaling j c (-1) y) :=
    hψ.comp (continuous_planeScaling j c _)
  have hc2 : Continuous fun y => ψ (planeScaling j c (-2) y) :=
    hψ.comp (continuous_planeScaling j c _)
  have j1 := integrable_mul_bdd hf hc1 (fun y => hK _)
  have j2 := integrable_mul_bdd hf hc2 (fun y => hK _)
  calc ∫ x in L, collarValue j c l₁ l₂ f x * ψ x
      = ∫ x in L, (l₁ * (f (planeScaling j c (-1) x) * ψ x) +
          l₂ * (f (planeScaling j c (-1 / 2) x) * ψ x)) := by
        congr 1; funext x; unfold collarValue; ring
    _ = l₁ * (∫ x in L, f (planeScaling j c (-1) x) * ψ x) +
          l₂ * (∫ x in L, f (planeScaling j c (-1 / 2) x) * ψ x) := by
        rw [integral_add (i1.const_mul l₁) (i2.const_mul l₂), integral_const_mul,
          integral_const_mul]
    _ = l₁ * (∫ y in M, f y * ψ (planeScaling j c (-1) y)) +
          2 * l₂ * (∫ y in M, f y * ψ (planeScaling j c (-2) y)) := by
        rw [e1, e2]; norm_num; ring
    _ = _ := by
        rw [← integral_const_mul, ← integral_const_mul,
          ← integral_add (j1.const_mul _) (j2.const_mul _)]
        congr 1; funext y; ring

/-- **The adjoint identity of one reflection**:
`∫_{Ω} (E f) ψ = ∫_{B} f T ψ`, `Ω` the box `B` extended in the coordinate `j`. -/
private theorem integral_faceExt_mul (j : Fin d) {lo hi : Vec d} (hlh : lo j < hi j)
    (l₁ l₂ : ℝ) {f : Vec d → ℝ} (hf : IntegrableOn f (necasBox lo hi)) {ψ : Vec d → ℝ}
    (hψ : Continuous ψ) {K : ℝ} (hK : ∀ x, |ψ x| ≤ K)
    (hψ0 : ∀ x, x ∉ necasBox (extLo j lo hi) (extHi j lo hi) → ψ x = 0) :
    ∫ x in necasBox (extLo j lo hi) (extHi j lo hi), faceExt j (lo j) (hi j) l₁ l₂ f x * ψ x =
      ∫ y in necasBox lo hi, f y * faceAdj j (lo j) (hi j) l₁ l₂ ψ y := by
  set Ω := necasBox (extLo j lo hi) (extHi j lo hi) with hΩ
  set M := necasBox lo hi with hMdef
  set La := Ω ∩ {x | x j < lo j} with hLa
  set Lb := Ω ∩ {x | hi j < x j} with hLb
  have hM : MeasurableSet M := (isOpen_necasBox lo hi).measurableSet
  have hLam : MeasurableSet La := ((isOpen_necasBox _ _).inter
    (isOpen_lt (continuous_apply j) continuous_const)).measurableSet
  have hLbm : MeasurableSet Lb := ((isOpen_necasBox _ _).inter
    (isOpen_lt continuous_const (continuous_apply j))).measurableSet
  -- membership facts
  have hMΩ : M ⊆ Ω := fun x hx => by
    rw [mem_necasBox_split j] at hx
    rw [hΩ, mem_extBox]
    exact ⟨⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩, hx.2⟩
  have hsplit : Ω =ᵐ[volume] ((M ∪ La) ∪ Lb : Set (Vec d)) := by
    refine ae_eq_set.2 ⟨measure_mono_null (fun x hx => ?_)
      (measure_union_null (volume_plane j (lo j)) (volume_plane j (hi j))), ?_⟩
    · obtain ⟨hxΩ, hx⟩ := hx
      have hxΩ' := hxΩ
      rw [hΩ, mem_extBox] at hxΩ'
      simp only [mem_union, not_or] at hx
      have h1 : ¬ x j < lo j := fun h => hx.1.2 ⟨hxΩ, h⟩
      have h2 : ¬ hi j < x j := fun h => hx.2 ⟨hxΩ, h⟩
      by_cases hl : x j = lo j
      · exact Or.inl hl
      by_cases hh : x j = hi j
      · exact Or.inr hh
      exfalso
      refine hx.1.1 ((mem_necasBox_split j).2 ⟨⟨lt_of_le_of_ne (not_lt.1 h1) (Ne.symm hl),
        lt_of_le_of_ne (not_lt.1 h2) hh⟩, hxΩ'.2⟩)
    · rw [sdiff_eq_empty.2 (union_subset (union_subset hMΩ inter_subset_left) inter_subset_left)]
      exact measure_empty
  have hdisj1 : Disjoint M La := by
    rw [Set.disjoint_left]
    intro x hx hx'
    rw [mem_necasBox_split j] at hx
    exact absurd hx'.2 (not_lt.2 hx.1.1.le)
  have hdisj2 : Disjoint (M ∪ La) Lb := by
    rw [Set.disjoint_left]
    intro x hx hx'
    have hb : hi j < x j := hx'.2
    rcases hx with hx | hx
    · rw [mem_necasBox_split j] at hx
      linarith [hx.1.2]
    · have : x j < lo j := hx.2
      linarith
  -- the integrand on the three pieces
  have eM : EqOn (fun x => faceExt j (lo j) (hi j) l₁ l₂ f x * ψ x) (fun x => f x * ψ x) M := by
    intro x hx
    rw [mem_necasBox_split j] at hx
    simp [faceExt, not_lt.2 hx.1.1.le, not_lt.2 hx.1.2.le]
  have eA : EqOn (fun x => faceExt j (lo j) (hi j) l₁ l₂ f x * ψ x)
      (fun x => collarValue j (lo j) l₁ l₂ f x * ψ x) La := by
    intro x hx
    simp [faceExt, show x j < lo j from hx.2]
  have eB : EqOn (fun x => faceExt j (lo j) (hi j) l₁ l₂ f x * ψ x)
      (fun x => collarValue j (hi j) l₁ l₂ f x * ψ x) Lb := by
    intro x hx
    have hb : hi j < x j := hx.2
    simp [faceExt, not_lt.2 (by linarith : lo j ≤ x j), hb]
  -- collar hypotheses
  have hA1 : ∀ x ∈ La, planeScaling j (lo j) (-1) x ∈ M ∧ planeScaling j (lo j) (-1 / 2) x ∈ M := by
    intro x hx
    have hxΩ := hx.1
    rw [hΩ, mem_extBox] at hxΩ
    have hxl : x j < lo j := hx.2
    refine ⟨(mem_necasBox_split j).2 ⟨?_, fun k hk => ?_⟩,
      (mem_necasBox_split j).2 ⟨?_, fun k hk => ?_⟩⟩
    · rw [planeScaling_self]; constructor <;> linarith [hxΩ.1.1]
    · rw [planeScaling_ne hk]; exact hxΩ.2 k hk
    · rw [planeScaling_self]; constructor <;> linarith [hxΩ.1.1]
    · rw [planeScaling_ne hk]; exact hxΩ.2 k hk
  have hA2 : ∀ y ∈ M, planeScaling j (lo j) (-1) y ∈ La := by
    intro y hy
    rw [mem_necasBox_split j] at hy
    refine ⟨?_, ?_⟩
    · rw [hΩ, mem_extBox]
      refine ⟨?_, fun k hk => ?_⟩
      · rw [planeScaling_self]; constructor <;> linarith [hy.1.1, hy.1.2]
      · rw [planeScaling_ne hk]; exact hy.2 k hk
    · show planeScaling j (lo j) (-1) y j < lo j
      rw [planeScaling_self]; linarith [hy.1.1]
  have hA3 : ∀ y ∈ M, planeScaling j (lo j) (-2) y ∉ La →
      ψ (planeScaling j (lo j) (-2) y) = 0 := by
    intro y hy hn
    rw [mem_necasBox_split j] at hy
    refine hψ0 _ fun hΩy => hn ⟨hΩy, ?_⟩
    show planeScaling j (lo j) (-2) y j < lo j
    rw [planeScaling_self]; linarith [hy.1.1]
  have hB1 : ∀ x ∈ Lb, planeScaling j (hi j) (-1) x ∈ M ∧ planeScaling j (hi j) (-1 / 2) x ∈ M := by
    intro x hx
    have hxΩ := hx.1
    rw [hΩ, mem_extBox] at hxΩ
    have hxl : hi j < x j := hx.2
    refine ⟨(mem_necasBox_split j).2 ⟨?_, fun k hk => ?_⟩,
      (mem_necasBox_split j).2 ⟨?_, fun k hk => ?_⟩⟩
    · rw [planeScaling_self]; constructor <;> linarith [hxΩ.1.2]
    · rw [planeScaling_ne hk]; exact hxΩ.2 k hk
    · rw [planeScaling_self]; constructor <;> linarith [hxΩ.1.2]
    · rw [planeScaling_ne hk]; exact hxΩ.2 k hk
  have hB2 : ∀ y ∈ M, planeScaling j (hi j) (-1) y ∈ Lb := by
    intro y hy
    rw [mem_necasBox_split j] at hy
    refine ⟨?_, ?_⟩
    · rw [hΩ, mem_extBox]
      refine ⟨?_, fun k hk => ?_⟩
      · rw [planeScaling_self]; constructor <;> linarith [hy.1.1, hy.1.2]
      · rw [planeScaling_ne hk]; exact hy.2 k hk
    · show hi j < planeScaling j (hi j) (-1) y j
      rw [planeScaling_self]; linarith [hy.1.2]
  have hB3 : ∀ y ∈ M, planeScaling j (hi j) (-2) y ∉ Lb →
      ψ (planeScaling j (hi j) (-2) y) = 0 := by
    intro y hy hn
    rw [mem_necasBox_split j] at hy
    refine hψ0 _ fun hΩy => hn ⟨hΩy, ?_⟩
    show hi j < planeScaling j (hi j) (-2) y j
    rw [planeScaling_self]; linarith [hy.1.2]
  -- integrability on the pieces
  have iM : IntegrableOn (fun x => f x * ψ x) M := integrable_mul_bdd hf hψ hK
  have hc : ∀ (c : ℝ) (L : Set (Vec d)),
      (∀ x ∈ L, planeScaling j c (-1) x ∈ M ∧ planeScaling j c (-1 / 2) x ∈ M) →
      IntegrableOn (fun x => collarValue j c l₁ l₂ f x * ψ x) L := by
    intro c L h1
    refine integrable_mul_bdd ?_ hψ hK
    exact ((integrableOn_comp_planeScaling j c (by norm_num) hM (fun x hx => (h1 x hx).1)
      hf).const_mul l₁).add ((integrableOn_comp_planeScaling j c (by norm_num) hM
      (fun x hx => (h1 x hx).2) hf).const_mul l₂)
  have iA := (hc (lo j) La hA1).congr_fun eA.symm hLam
  have iB := (hc (hi j) Lb hB1).congr_fun eB.symm hLbm
  have iMf := iM.congr_fun eM.symm hM
  rw [setIntegral_congr_set hsplit, setIntegral_union hdisj2 hLbm (iMf.union iA) iB,
    setIntegral_union hdisj1 hLam iMf iA, setIntegral_congr_fun hM eM,
    setIntegral_congr_fun hLam eA, setIntegral_congr_fun hLbm eB,
    setIntegral_collarValue_mul j (lo j) l₁ l₂ hLam hM hA1 hA2 hA3 hf hψ hK,
    setIntegral_collarValue_mul j (hi j) l₁ l₂ hLbm hM hB1 hB2 hB3 hf hψ hK]
  have hc1 : ∀ c t, Continuous fun y => ψ (planeScaling j c t y) := fun c t =>
    hψ.comp (continuous_planeScaling j c t)
  have hbd : ∀ c : ℝ, ∀ y, |l₁ * ψ (planeScaling j c (-1) y) + 2 * l₂ * ψ (planeScaling j c (-2) y)|
      ≤ |l₁| * K + |2 * l₂| * K := fun c y => by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul] <;>
      exact mul_le_mul_of_nonneg_left (hK _) (abs_nonneg _)
  have hg : ∀ c : ℝ, Continuous fun y => l₁ * ψ (planeScaling j c (-1) y) +
      2 * l₂ * ψ (planeScaling j c (-2) y) := fun c =>
    (continuous_const.mul (hc1 c _)).add (continuous_const.mul (hc1 c _))
  have k1 := integrable_mul_bdd hf (hg (lo j)) (hbd (lo j))
  have k2 := integrable_mul_bdd hf (hg (hi j)) (hbd (hi j))
  have k3 : IntegrableOn (fun x => f x * ψ x + f x * (l₁ * ψ (planeScaling j (lo j) (-1) x) +
      2 * l₂ * ψ (planeScaling j (lo j) (-2) x))) M := iM.add k1
  rw [← integral_add iM k1, ← integral_add k3 k2]
  congr 1
  funext y
  unfold faceAdj
  ring

/-! ## Truncation of tests vanishing on the two faces -/

private theorem volume_necasBox_ne_top (lo hi : Vec d) : volume (necasBox lo hi) ≠ ⊤ := by
  rw [necasBox, Real.volume_pi_Ioo]
  exact ENNReal.prod_ne_top fun i _ => ENNReal.ofReal_ne_top

private instance (lo hi : Vec d) : IsFiniteMeasure (volume.restrict (necasBox lo hi)) :=
  isFiniteMeasure_restrict.2 (volume_necasBox_ne_top lo hi)

/-- Dominated convergence in `L²` for bounded continuous functions. -/
private theorem tendsto_eLpNorm_two_of_bdd {μ : Measure (Vec d)} [IsFiniteMeasure μ]
    {F : ℕ → Vec d → ℝ} (hF : ∀ n, Continuous (F n)) {K : ℝ} (hK : ∀ n x, |F n x| ≤ K)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (F n) 2 μ) atTop (𝓝 0) := by
  have h2 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2' : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hr : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  simp_rw [eLpNorm_eq_lintegral_rpow_enorm_toReal h2 h2' (hF _).aestronglyMeasurable]
  have hl : Tendsto (fun n => ∫⁻ x, ‖F n x‖ₑ ^ (2 : ℝ≥0∞).toReal ∂μ) atTop
      (𝓝 (∫⁻ _x, (0 : ℝ≥0∞) ∂μ)) := by
    refine tendsto_lintegral_of_dominated_convergence'
      (fun _ => ENNReal.ofReal K ^ (2 : ℝ≥0∞).toReal)
      (fun n => ((hF n).measurable.enorm.pow_const _).aemeasurable)
      (fun n => Eventually.of_forall fun x => ?_) ?_ ?_
    · show ‖F n x‖ₑ ^ _ ≤ ENNReal.ofReal K ^ _
      rw [Real.enorm_eq_ofReal_abs]
      exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hK n x)) hr.le
    · rw [lintegral_const]
      exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hr.le ENNReal.ofReal_ne_top)
        (measure_ne_top μ univ)
    · filter_upwards [hlim] with x hx
      have h := ((ENNReal.continuous_rpow_const (y := (2 : ℝ≥0∞).toReal)).tendsto _).comp
        ((continuous_enorm.tendsto 0).comp hx)
      simpa [Function.comp_def, ENNReal.zero_rpow_of_pos hr] using h
  have h := ((ENNReal.continuous_rpow_const (y := 1 / (2 : ℝ≥0∞).toReal)).tendsto _).comp hl
  rw [lintegral_zero, ENNReal.zero_rpow_of_pos (by positivity)] at h
  exact h

/-- A smooth function with bounded derivative vanishing on the plane `x_j = c` is
`O(|x_j - c|)`. -/
private theorem abs_le_of_vanish_plane {Φ : Vec d → ℝ} (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) {L : ℝ}
    (hL : ∀ x, ‖fderiv ℝ Φ x‖ ≤ L) (j : Fin d) (c : ℝ) (h0 : ∀ x : Vec d, x j = c → Φ x = 0)
    (x : Vec d) : |Φ x| ≤ L * |x j - c| := by
  have h := convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => (hΦ.differentiable (by simp)) y) (fun y _ => hL y)
    (mem_univ (Function.update x j c)) (mem_univ x)
  rw [h0 (Function.update x j c) (by simp), sub_zero, Real.norm_eq_abs] at h
  have hn : x - Function.update x j c = Pi.single j (x j - c) := by
    funext k
    by_cases hk : k = j
    · subst hk; simp
    · simp [hk]
  rwa [hn, Pi.norm_single, Real.norm_eq_abs] at h

/-- The smooth step: `0` on `(-∞, 1]`, `1` on `[2, ∞)`. -/
private def necasStep (s : ℝ) : ℝ := Real.smoothTransition (s - 1)

private theorem contDiff_necasStep : ContDiff ℝ (⊤ : ℕ∞) necasStep :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

private theorem necasStep_eq_zero {s : ℝ} (hs : s ≤ 1) : necasStep s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private theorem necasStep_eq_one {s : ℝ} (hs : 2 ≤ s) : necasStep s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private theorem abs_necasStep_le (s : ℝ) : |necasStep s| ≤ 1 := by
  unfold necasStep
  rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

private theorem deriv_necasStep_eq_zero {s : ℝ} (hs : s < 1 ∨ 2 < s) :
    deriv necasStep s = 0 := by
  rcases hs with hs | hs
  · have h : necasStep =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hs] with r hr
      exact necasStep_eq_zero (le_of_lt hr)
    rw [h.deriv_eq, deriv_const]
  · have h : necasStep =ᶠ[𝓝 s] fun _ => (1 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hs] with r hr
      exact necasStep_eq_one (le_of_lt hr)
    rw [h.deriv_eq, deriv_const]

private theorem exists_bound_deriv_necasStep :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s, |deriv necasStep s| ≤ C := by
  have hc : HasCompactSupport (deriv necasStep) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (1 : ℝ)) (b := 2))
      fun s hs => ?_
    by_contra h
    rw [mem_Icc, not_and_or, not_le, not_le] at h
    exact hs (deriv_necasStep_eq_zero h)
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous
    (contDiff_necasStep.continuous_deriv (by simp))
  exact ⟨C, (norm_nonneg _).trans (hC 0), fun s => by simpa only [Real.norm_eq_abs] using hC s⟩

/-- The two-sided profile `s ↦ η((s - a)/δ) η((b - s)/δ)`. -/
private def necasProfile (a b δ s : ℝ) : ℝ := necasStep ((s - a) / δ) * necasStep ((b - s) / δ)

private def necasProfileDeriv (a b δ s : ℝ) : ℝ :=
  deriv necasStep ((s - a) / δ) * (1 / δ) * necasStep ((b - s) / δ) +
    necasStep ((s - a) / δ) * (deriv necasStep ((b - s) / δ) * (-1 / δ))

private theorem hasDerivAt_necasProfile (a b δ s : ℝ) :
    HasDerivAt (necasProfile a b δ) (necasProfileDeriv a b δ s) s := by
  have hd : ∀ u, HasDerivAt necasStep (deriv necasStep u) u := fun u =>
    ((contDiff_necasStep.differentiable (by simp)) u).hasDerivAt
  have h1 : HasDerivAt (fun s => necasStep ((s - a) / δ))
      (deriv necasStep ((s - a) / δ) * (1 / δ)) s :=
    (hd _).comp s (((hasDerivAt_id s).sub_const a).div_const δ)
  have h2 : HasDerivAt (fun s => necasStep ((b - s) / δ))
      (deriv necasStep ((b - s) / δ) * (-1 / δ)) s :=
    (hd _).comp s (((hasDerivAt_id s).const_sub b).div_const δ)
  exact h1.mul h2

private theorem contDiff_necasProfile (a b δ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (necasProfile a b δ) :=
  (contDiff_necasStep.comp ((contDiff_id.sub contDiff_const).div_const δ)).mul
    (contDiff_necasStep.comp ((contDiff_const.sub contDiff_id).div_const δ))

private theorem coordinateDerivative_comp_apply {h : ℝ → ℝ} {h' : ℝ → ℝ}
    (hh : ∀ s, HasDerivAt h (h' s) s) (j i : Fin d) (x : Vec d) :
    coordinateDerivative i (fun y => h (y j)) x = if i = j then h' (x j) else 0 := by
  have h0 := (hh (x j)).comp_hasFDerivAt x (hasFDerivAt_apply (𝕜 := ℝ) j x)
  have h1 : HasFDerivAt (fun y : Vec d => h (y j))
      (h' (x j) • (ContinuousLinearMap.proj j : Vec d →L[ℝ] ℝ)) x := h0
  unfold coordinateDerivative
  rw [h1.fderiv, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij; simp [unitVector]
  · simp [unitVector, hij, Ne.symm hij]

private theorem abs_mul_term_le {v e w δ L C : ℝ} (hδ : 0 < δ) (hL : 0 ≤ L) (hC : |e| ≤ C)
    (hw : |w| ≤ 1) (hv : e ≠ 0 → |v| ≤ L * (2 * δ)) : |v| * (|e| * (1 / δ) * |w|) ≤ 2 * L * C := by
  by_cases he : e = 0
  · rw [he, abs_zero, zero_mul, zero_mul, mul_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) hL) ((abs_nonneg _).trans hC)
  have hδ' := (one_div_pos.2 hδ).le
  calc |v| * (|e| * (1 / δ) * |w|) ≤ (L * (2 * δ)) * (C * (1 / δ) * 1) :=
        mul_le_mul (hv he) (mul_le_mul (mul_le_mul_of_nonneg_right hC hδ') hw (abs_nonneg _)
          (mul_nonneg ((abs_nonneg _).trans hC) hδ')) (by positivity) (by positivity)
    _ = 2 * L * C * (δ * (1 / δ)) := by ring
    _ = 2 * L * C := by rw [mul_one_div_cancel hδ.ne', mul_one]

/-- **Truncation**: a smooth compactly supported `Φ`, supported inside the box in the
coordinates `k ≠ j` and vanishing on the planes `x_j = lo_j`, `x_j = hi_j`, is the limit in
`H¹` of the box of tests of the box. -/
private theorem exists_tests_tendsto (j : Fin d) {lo hi : Vec d} {Φ : Vec d → ℝ}
    (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (hΦc : HasCompactSupport Φ)
    (hΦs : ∀ x ∈ tsupport Φ, ∀ k, k ≠ j → lo k < x k ∧ x k < hi k)
    (hΦ0 : ∀ x : Vec d, x j = lo j ∨ x j = hi j → Φ x = 0) :
    ∃ Φn : ℕ → Vec d → ℝ, (∀ n, IsSpatialTest (necasBox lo hi) (Φn n)) ∧
      Tendsto (fun n => eLpNorm (fun x => Φn n x - Φ x) 2
        (volume.restrict (necasBox lo hi))) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun n => eLpNorm (fun x => coordinateDerivative i (Φn n) x -
        coordinateDerivative i Φ x) 2 (volume.restrict (necasBox lo hi))) atTop (𝓝 0) := by
  set a := lo j
  set b := hi j
  set δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hδdef
  have hδ : ∀ n, 0 < δ n := fun n => one_div_pos.2 (by positivity)
  have hδt : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨C, hC0, hC⟩ := exists_bound_deriv_necasStep
  obtain ⟨L, hL⟩ := (hΦc.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (hΦ.continuous_fderiv (by simp))
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  obtain ⟨M0, hM0⟩ := hΦ.continuous.bounded_above_of_compact_support hΦc
  have hva : ∀ x, |Φ x| ≤ L * |x j - a| :=
    abs_le_of_vanish_plane hΦ hL j a fun x hx => hΦ0 x (Or.inl hx)
  have hvb : ∀ x, |Φ x| ≤ L * |x j - b| :=
    abs_le_of_vanish_plane hΦ hL j b fun x hx => hΦ0 x (Or.inr hx)
  have hP1 : ∀ n s, |necasProfile a b (δ n) s| ≤ 1 := fun n s => by
    unfold necasProfile
    rw [abs_mul]
    exact (mul_le_mul (abs_necasStep_le _) (abs_necasStep_le _) (abs_nonneg _) zero_le_one).trans
      (by norm_num)
  -- `|Φ η'| ≤ 4 L C`
  have hPD : ∀ n x, |Φ x * necasProfileDeriv a b (δ n) (x j)| ≤ 4 * L * C := by
    intro n x
    have hδn := hδ n
    unfold necasProfileDeriv
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)).trans ?_
    rw [mul_add]
    have e1 : |deriv necasStep ((x j - a) / δ n) * (1 / δ n) * necasStep ((b - x j) / δ n)| =
        |deriv necasStep ((x j - a) / δ n)| * (1 / δ n) * |necasStep ((b - x j) / δ n)| := by
      rw [abs_mul, abs_mul, abs_of_pos (one_div_pos.2 hδn)]
    have e2 : |necasStep ((x j - a) / δ n) * (deriv necasStep ((b - x j) / δ n) * (-1 / δ n))| =
        |deriv necasStep ((b - x j) / δ n)| * (1 / δ n) * |necasStep ((x j - a) / δ n)| := by
      rw [abs_mul, abs_mul, show (-1 / δ n) = -(1 / δ n) by ring, abs_neg,
        abs_of_pos (one_div_pos.2 hδn)]
      ring
    rw [e1, e2]
    have t1 := abs_mul_term_le (v := Φ x) (e := deriv necasStep ((x j - a) / δ n))
      (w := necasStep ((b - x j) / δ n)) hδn hL0 (hC _) (abs_necasStep_le _) fun he => by
      have hu : 1 ≤ (x j - a) / δ n ∧ (x j - a) / δ n ≤ 2 := by
        by_contra h
        rw [not_and_or, not_le, not_le] at h
        exact he (deriv_necasStep_eq_zero h)
      rw [le_div_iff₀ hδn, div_le_iff₀ hδn] at hu
      refine (hva x).trans (mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) hL0)
    have t2 := abs_mul_term_le (v := Φ x) (e := deriv necasStep ((b - x j) / δ n))
      (w := necasStep ((x j - a) / δ n)) hδn hL0 (hC _) (abs_necasStep_le _) fun he => by
      have hu : 1 ≤ (b - x j) / δ n ∧ (b - x j) / δ n ≤ 2 := by
        by_contra h
        rw [not_and_or, not_le, not_le] at h
        exact he (deriv_necasStep_eq_zero h)
      rw [le_div_iff₀ hδn, div_le_iff₀ hδn] at hu
      refine (hvb x).trans (mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) hL0)
    linarith
  -- eventually the profile is `1` with zero derivative
  have hev : ∀ x : Vec d, a < x j → x j < b → ∀ᶠ n in atTop,
      necasProfile a b (δ n) (x j) = 1 ∧ necasProfileDeriv a b (δ n) (x j) = 0 := by
    intro x hxa hxb
    filter_upwards [(tendsto_order.1 hδt).2 (min (x j - a) (b - x j) / 2)
      (by have := lt_min (sub_pos.2 hxa) (sub_pos.2 hxb); linarith)] with n hn
    have hm1 := min_le_left (x j - a) (b - x j)
    have hm2 := min_le_right (x j - a) (b - x j)
    have hu : 2 < (x j - a) / δ n := by rw [lt_div_iff₀ (hδ n)]; linarith
    have hv : 2 < (b - x j) / δ n := by rw [lt_div_iff₀ (hδ n)]; linarith
    unfold necasProfile necasProfileDeriv
    rw [necasStep_eq_one hu.le, necasStep_eq_one hv.le, deriv_necasStep_eq_zero (Or.inr hu),
      deriv_necasStep_eq_zero (Or.inr hv)]
    norm_num
  set Φn : ℕ → Vec d → ℝ := fun n x => necasProfile a b (δ n) (x j) * Φ x with hΦn
  have hPc : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec d => necasProfile a b (δ n) (x j)) := fun n =>
    (contDiff_necasProfile a b (δ n)).comp (contDiff_apply ℝ ℝ j)
  have hdΦn : ∀ n i x, coordinateDerivative i (Φn n) x = necasProfile a b (δ n) (x j) *
      coordinateDerivative i Φ x +
        Φ x * (if i = j then necasProfileDeriv a b (δ n) (x j) else 0) := by
    intro n i x
    rw [hΦn, coordinateDerivative_mul' ((hPc n).differentiable (by simp))
      (hΦ.differentiable (by simp)), coordinateDerivative_comp_apply
      (hasDerivAt_necasProfile a b (δ n)) j i x]
  refine ⟨Φn, fun n => ⟨(hPc n).mul hΦ, hΦc.mul_left, fun x hx => ?_⟩, ?_, fun i => ?_⟩
  · have h1 := tsupport_mul_subset_left hx
    have h2 := tsupport_mul_subset_right hx
    have hcl : tsupport (fun x : Vec d => necasProfile a b (δ n) (x j)) ⊆
        {y : Vec d | a + δ n ≤ y j ∧ y j ≤ b - δ n} := by
      refine closure_minimal (fun y hy => ?_)
        ((isClosed_le continuous_const (continuous_apply j)).inter
        (isClosed_le (continuous_apply j) continuous_const))
      have hy' : necasProfile a b (δ n) (y j) ≠ 0 := hy
      unfold necasProfile at hy'
      constructor
      · by_contra hlt
        rw [not_le] at hlt
        exact hy' (by rw [necasStep_eq_zero (s := (y j - a) / δ n)
          (by rw [div_le_iff₀ (hδ n)]; linarith), zero_mul])
      · by_contra hlt
        rw [not_le] at hlt
        exact hy' (by rw [necasStep_eq_zero (s := (b - y j) / δ n)
          (by rw [div_le_iff₀ (hδ n)]; linarith), mul_zero])
    have hx1 := hcl h1
    rw [mem_necasBox_split j]
    exact ⟨⟨by linarith [hx1.1, hδ n], by linarith [hx1.2, hδ n]⟩, hΦs x h2⟩
  · refine tendsto_eLpNorm_two_of_bdd (K := 2 * M0)
      (fun n => ((hPc n).continuous.mul hΦ.continuous).sub hΦ.continuous) (fun n x => ?_) ?_
    · have h1 := hP1 n (x j)
      have h2 := hM0 x
      rw [Real.norm_eq_abs] at h2
      calc |Φn n x - Φ x| ≤ |Φn n x| + |Φ x| := abs_sub _ _
        _ ≤ 1 * M0 + M0 := by
            rw [hΦn, abs_mul]
            gcongr
        _ = 2 * M0 := by ring
    · filter_upwards [ae_restrict_mem (isOpen_necasBox lo hi).measurableSet] with x hx
      rw [mem_necasBox_split j] at hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev x hx.1.1 hx.1.2] with n hn
      simp only [hΦn, hn.1, one_mul, sub_self]
  · have hdc := contDiff_top_coordinateDerivative hΦ i
    obtain ⟨M1, hM1⟩ := hdc.continuous.bounded_above_of_compact_support
      (HasCompactSupport.coordinateDerivative hΦc i)
    have hcont : ∀ n, Continuous fun x => coordinateDerivative i (Φn n) x -
        coordinateDerivative i Φ x := fun n =>
      (contDiff_top_coordinateDerivative ((hPc n).mul hΦ) i).continuous.sub hdc.continuous
    refine tendsto_eLpNorm_two_of_bdd (K := 2 * M1 + 4 * L * C) hcont (fun n x => ?_) ?_
    · rw [hdΦn]
      have h1 := hP1 n (x j)
      have h2 := hM1 x
      rw [Real.norm_eq_abs] at h2
      have h3 : |Φ x * (if i = j then necasProfileDeriv a b (δ n) (x j) else 0)| ≤ 4 * L * C := by
        split_ifs
        · exact hPD n x
        · rw [mul_zero, abs_zero]; positivity
      calc _ ≤ |necasProfile a b (δ n) (x j) * coordinateDerivative i Φ x| +
            |Φ x * (if i = j then necasProfileDeriv a b (δ n) (x j) else 0)| +
            |coordinateDerivative i Φ x| := by
            refine (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ ≤ 1 * M1 + 4 * L * C + M1 := by
            rw [abs_mul]
            gcongr
        _ = 2 * M1 + 4 * L * C := by ring
    · filter_upwards [ae_restrict_mem (isOpen_necasBox lo hi).measurableSet] with x hx
      rw [mem_necasBox_split j] at hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev x hx.1.1 hx.1.2] with n hn
      rw [hdΦn, hn.1, hn.2]
      simp

/-! ## One reflection step: `L²`, weak gradient, `H⁻¹` -/

private theorem hasFDerivAt_planeScaling (j : Fin d) (c t : ℝ) (x : Vec d) :
    HasFDerivAt (planeScaling j c t) (halfSpaceScaling j t : Vec d →L[ℝ] Vec d) x := by
  have he : planeScaling j c t = fun y =>
      halfSpaceScaling j t y + (halfSpaceScaling j t (-Pi.single j c) + Pi.single j c) := by
    funext y
    rw [planeScaling_eq, map_add]
    abel
  rw [he]
  exact (halfSpaceScaling j t).hasFDerivAt.add_const _

private theorem contDiff_planeScaling (j : Fin d) (c t : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (planeScaling j c t) := by
  have he : planeScaling j c t = fun y =>
      halfSpaceScaling j t y + (halfSpaceScaling j t (-Pi.single j c) + Pi.single j c) := by
    funext y
    rw [planeScaling_eq, map_add]
    abel
  rw [he]
  exact (halfSpaceScaling j t).contDiff.add contDiff_const

private theorem planeScaling_of_eq {j : Fin d} {c : ℝ} (t : ℝ) {x : Vec d} (hx : x j = c) :
    planeScaling j c t x = x := by
  have h : c + t * (x j - c) = x j := by rw [hx]; ring
  simp [planeScaling, h]

/-- The lower and upper collars are mapped into the box. -/
private theorem mapsTo_collars (j : Fin d) {lo hi : Vec d} (t : ℝ) (ht : -1 ≤ t) (ht0 : t < 0) :
    (∀ x ∈ necasBox (extLo j lo hi) (extHi j lo hi) ∩ {x | x j < lo j},
      planeScaling j (lo j) t x ∈ necasBox lo hi) ∧
    (∀ x ∈ necasBox (extLo j lo hi) (extHi j lo hi) ∩ {x | hi j < x j},
      planeScaling j (hi j) t x ∈ necasBox lo hi) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩ <;>
  · have hxΩ := hx.1
    have hx2 := hx.2
    simp only [mem_ofPred_eq] at hx2
    rw [mem_extBox] at hxΩ
    refine (mem_necasBox_split j).2 ⟨?_, fun k hk => ?_⟩
    · rw [planeScaling_self]
      constructor <;> nlinarith [hxΩ.1.1, hxΩ.1.2]
    · rw [planeScaling_ne hk]; exact hxΩ.2 k hk

/-- Off the two planes, the extended box is the box and the two collars. -/
private theorem ae_eq_extBox_pieces (j : Fin d) {lo hi : Vec d} (F : Vec d → ℝ) :
    F =ᵐ[volume.restrict (necasBox (extLo j lo hi) (extHi j lo hi))]
      (necasBox lo hi).indicator F +
        (necasBox (extLo j lo hi) (extHi j lo hi) ∩ {x | x j < lo j}).indicator F +
        (necasBox (extLo j lo hi) (extHi j lo hi) ∩ {x | hi j < x j}).indicator F := by
  have h1 := measure_eq_zero_iff_ae_notMem.1 (volume_plane j (lo j))
  have h2 := measure_eq_zero_iff_ae_notMem.1 (volume_plane j (hi j))
  filter_upwards [ae_restrict_mem (isOpen_necasBox _ _).measurableSet, ae_restrict_of_ae h1,
    ae_restrict_of_ae h2] with x hx hx1 hx2
  rw [Pi.add_apply, Pi.add_apply]
  have hx' := hx
  rw [mem_extBox] at hx'
  have n1 : x j ≠ lo j := hx1
  have n2 : x j ≠ hi j := hx2
  rcases lt_or_gt_of_ne n1 with h | h
  · rw [indicator_of_notMem (fun hB => by
      rw [mem_necasBox_split j] at hB; linarith [hB.1.1]),
      indicator_of_mem (s := necasBox (extLo j lo hi) (extHi j lo hi) ∩ {x | x j < lo j}) ⟨hx, h⟩,
      indicator_of_notMem (fun hB => by have : hi j < x j := hB.2; linarith)]
    ring
  rcases lt_or_gt_of_ne n2 with h' | h'
  · rw [indicator_of_mem ((mem_necasBox_split j).2 ⟨⟨h, h'⟩, hx'.2⟩),
      indicator_of_notMem (fun hB => by have : x j < lo j := hB.2; linarith),
      indicator_of_notMem (fun hB => by have : hi j < x j := hB.2; linarith)]
    ring
  · rw [indicator_of_notMem (fun hB => by
      rw [mem_necasBox_split j] at hB; linarith [hB.1.2]),
      indicator_of_notMem (fun hB => by have : x j < lo j := hB.2; linarith),
      indicator_of_mem (s := necasBox (extLo j lo hi) (extHi j lo hi) ∩ {x | hi j < x j}) ⟨hx, h'⟩]
    ring

/-- `‖f ∘ σ_t‖_{L²(L)} ≤ 2 ‖f‖_{L²(M)}` when `σ_t` maps `L` into `M` and `|t⁻¹| ≤ 2`. -/
private theorem eLpNorm_comp_planeScaling_le (j : Fin d) (c : ℝ) {t : ℝ} (ht : t ≠ 0)
    (hts : |t⁻¹| ≤ 2) {L M : Set (Vec d)} (hM : MeasurableSet M)
    (h1 : ∀ x ∈ L, planeScaling j c t x ∈ M) {f : Vec d → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict M)) :
    eLpNorm (fun x => f (planeScaling j c t x)) 2 (volume.restrict L) ≤
      2 * eLpNorm f 2 (volume.restrict M) := by
  refine (eLpNorm_mono_measure _ (Measure.restrict_mono
    (show L ⊆ planeScaling j c t ⁻¹' M from h1) le_rfl)).trans ?_
  rw [show (fun x => f (planeScaling j c t x)) = f ∘ planeScaling j c t from rfl,
    ← (measurableEmbedding_planeScaling j c ht).eLpNorm_map_measure,
    map_planeScaling_restrict j c ht hM, eLpNorm_smul_measure_of_ne_top (by norm_num) f _ hf,
    smul_eq_mul]
  gcongr
  have hx : (1 / (2 : ℝ≥0∞)).toReal = 1 / 2 := by
    rw [one_div, ENNReal.toReal_inv]; norm_num
  rw [hx]
  calc ENNReal.ofReal |t⁻¹| ^ (1 / 2 : ℝ) ≤ (2 : ℝ≥0∞) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow ((ENNReal.ofReal_le_ofReal hts).trans_eq (by norm_num)) (by norm_num)
    _ ≤ (2 : ℝ≥0∞) ^ (1 : ℝ) := ENNReal.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
    _ = 2 := ENNReal.rpow_one 2

/-- `L²` of a collar value, with the bound `(2|l₁| + 2|l₂|) ‖f‖_{L²(B)}`. -/
private theorem memLp_collarValue (j : Fin d) (c l₁ l₂ : ℝ) {L B : Set (Vec d)}
    (hB : MeasurableSet B) (h1 : ∀ x ∈ L, planeScaling j c (-1) x ∈ B)
    (h2 : ∀ x ∈ L, planeScaling j c (-1 / 2) x ∈ B) {f : Vec d → ℝ}
    (hf : MemLp f 2 (volume.restrict B)) :
    MemLp (collarValue j c l₁ l₂ f) 2 (volume.restrict L) ∧
      eLpNorm (collarValue j c l₁ l₂ f) 2 (volume.restrict L) ≤
        ENNReal.ofReal (2 * |l₁| + 2 * |l₂|) * eLpNorm f 2 (volume.restrict B) := by
  have m1 := memLp_comp_planeScaling j c (by norm_num) hB h1 hf
  have m2 := memLp_comp_planeScaling j c (by norm_num) hB h2 hf
  have n1 := eLpNorm_comp_planeScaling_le j c (by norm_num) (by norm_num) hB h1
    hf.aestronglyMeasurable
  have n2 := eLpNorm_comp_planeScaling_le j c (by norm_num) (by norm_num) hB h2
    hf.aestronglyMeasurable
  refine ⟨(m1.const_mul l₁).add (m2.const_mul l₂), ?_⟩
  have e : collarValue j c l₁ l₂ f = (l₁ • fun x => f (planeScaling j c (-1) x)) +
      (l₂ • fun x => f (planeScaling j c (-1 / 2) x)) := rfl
  rw [e]
  refine (eLpNorm_add_le one_le_two).trans ?_
  rw [eLpNorm_const_smul, eLpNorm_const_smul, Real.enorm_eq_ofReal_abs,
    Real.enorm_eq_ofReal_abs]
  calc ENNReal.ofReal |l₁| * eLpNorm (fun x => f (planeScaling j c (-1) x)) 2 (volume.restrict L) +
        ENNReal.ofReal |l₂| * eLpNorm (fun x => f (planeScaling j c (-1 / 2) x)) 2
          (volume.restrict L)
      ≤ ENNReal.ofReal |l₁| * (2 * eLpNorm f 2 (volume.restrict B)) +
          ENNReal.ofReal |l₂| * (2 * eLpNorm f 2 (volume.restrict B)) := by gcongr
    _ = ENNReal.ofReal (2 * |l₁| + 2 * |l₂|) * eLpNorm f 2 (volume.restrict B) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
        ring

/-- **The reflection is in `L²`**, with `‖E f‖_{L²(Ω)} ≤ (1 + 4|l₁| + 4|l₂|) ‖f‖_{L²(B)}`. -/
private theorem memLp_faceExt (j : Fin d) {lo hi : Vec d} (hlh : lo j < hi j) (l₁ l₂ : ℝ)
    {f : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict (necasBox lo hi))) :
    MemLp (faceExt j (lo j) (hi j) l₁ l₂ f) 2
        (volume.restrict (necasBox (extLo j lo hi) (extHi j lo hi))) ∧
      eLpNorm (faceExt j (lo j) (hi j) l₁ l₂ f) 2
          (volume.restrict (necasBox (extLo j lo hi) (extHi j lo hi))) ≤
        ENNReal.ofReal (1 + 4 * |l₁| + 4 * |l₂|) *
          eLpNorm f 2 (volume.restrict (necasBox lo hi)) := by
  set Ω := necasBox (extLo j lo hi) (extHi j lo hi)
  set B := necasBox lo hi
  set La := Ω ∩ {x | x j < lo j}
  set Lb := Ω ∩ {x | hi j < x j}
  set F := faceExt j (lo j) (hi j) l₁ l₂ f
  have hB : MeasurableSet B := (isOpen_necasBox lo hi).measurableSet
  have hLa : MeasurableSet La := ((isOpen_necasBox _ _).inter
    (isOpen_lt (continuous_apply j) continuous_const)).measurableSet
  have hLb : MeasurableSet Lb := ((isOpen_necasBox _ _).inter
    (isOpen_lt continuous_const (continuous_apply j))).measurableSet
  have hBΩ : B ⊆ Ω := fun x hx => by
    rw [mem_necasBox_split j] at hx
    rw [mem_extBox]
    exact ⟨⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩, hx.2⟩
  have rB : (volume.restrict Ω).restrict B = volume.restrict B := by
    rw [Measure.restrict_restrict hB, inter_eq_left.2 hBΩ]
  have rA : (volume.restrict Ω).restrict La = volume.restrict La := by
    rw [Measure.restrict_restrict hLa, inter_eq_left.2 inter_subset_left]
  have rC : (volume.restrict Ω).restrict Lb = volume.restrict Lb := by
    rw [Measure.restrict_restrict hLb, inter_eq_left.2 inter_subset_left]
  have eB : ∀ x ∈ B, F x = f x := fun x hx => by
    rw [mem_necasBox_split j] at hx
    simp [F, faceExt, not_lt.2 hx.1.1.le, not_lt.2 hx.1.2.le]
  have eA : ∀ x ∈ La, F x = collarValue j (lo j) l₁ l₂ f x := fun x hx => by
    simp [F, faceExt, show x j < lo j from hx.2]
  have eC : ∀ x ∈ Lb, F x = collarValue j (hi j) l₁ l₂ f x := fun x hx => by
    have hb : hi j < x j := hx.2
    simp [F, faceExt, not_lt.2 (by linarith : lo j ≤ x j), hb]
  obtain ⟨mA1, mC1⟩ := mapsTo_collars (lo := lo) (hi := hi) j (-1) le_rfl (by norm_num)
  obtain ⟨mA2, mC2⟩ := mapsTo_collars (lo := lo) (hi := hi) j (-1 / 2) (by norm_num) (by norm_num)
  obtain ⟨mA, nA⟩ := memLp_collarValue j (lo j) l₁ l₂ hB mA1 mA2 hf
  obtain ⟨mC, nC⟩ := memLp_collarValue j (hi j) l₁ l₂ hB mC1 mC2 hf
  have mB' : MemLp F 2 (volume.restrict B) := hf.ae_eq ((ae_restrict_iff' hB).2
    (Eventually.of_forall fun x hx => (eB x hx).symm))
  have mA' : MemLp F 2 (volume.restrict La) := mA.ae_eq ((ae_restrict_iff' hLa).2
    (Eventually.of_forall fun x hx => (eA x hx).symm))
  have mC' : MemLp F 2 (volume.restrict Lb) := mC.ae_eq ((ae_restrict_iff' hLb).2
    (Eventually.of_forall fun x hx => (eC x hx).symm))
  have hae := ae_eq_extBox_pieces (lo := lo) (hi := hi) j F
  have iB : MemLp (B.indicator F) 2 (volume.restrict Ω) := by
    rw [memLp_indicator_iff_restrict hB, rB]; exact mB'
  have iA : MemLp (La.indicator F) 2 (volume.restrict Ω) := by
    rw [memLp_indicator_iff_restrict hLa, rA]; exact mA'
  have iC : MemLp (Lb.indicator F) 2 (volume.restrict Ω) := by
    rw [memLp_indicator_iff_restrict hLb, rC]; exact mC'
  refine ⟨((iB.add iA).add iC).ae_eq hae.symm, ?_⟩
  rw [eLpNorm_congr_ae hae]
  refine (eLpNorm_add_le one_le_two).trans ?_
  refine (add_le_add (eLpNorm_add_le (f := B.indicator F) (g := La.indicator F)
    (μ := volume.restrict Ω) one_le_two) le_rfl).trans ?_
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hB, eLpNorm_indicator_eq_eLpNorm_restrict hLa,
    eLpNorm_indicator_eq_eLpNorm_restrict hLb, rB, rA, rC,
    eLpNorm_congr_ae ((ae_restrict_iff' hB).2 (Eventually.of_forall eB)),
    eLpNorm_congr_ae ((ae_restrict_iff' hLa).2 (Eventually.of_forall eA)),
    eLpNorm_congr_ae ((ae_restrict_iff' hLb).2 (Eventually.of_forall eC))]
  calc eLpNorm f 2 (volume.restrict B) + eLpNorm (collarValue j (lo j) l₁ l₂ f) 2
        (volume.restrict La) + eLpNorm (collarValue j (hi j) l₁ l₂ f) 2 (volume.restrict Lb)
      ≤ eLpNorm f 2 (volume.restrict B) +
          ENNReal.ofReal (2 * |l₁| + 2 * |l₂|) * eLpNorm f 2 (volume.restrict B) +
          ENNReal.ofReal (2 * |l₁| + 2 * |l₂|) * eLpNorm f 2 (volume.restrict B) := by
        gcongr
    _ = ENNReal.ofReal (1 + 4 * |l₁| + 4 * |l₂|) * eLpNorm f 2 (volume.restrict B) := by
        have h : ENNReal.ofReal (1 + 4 * |l₁| + 4 * |l₂|) = 1 +
            ENNReal.ofReal (2 * |l₁| + 2 * |l₂|) + ENNReal.ofReal (2 * |l₁| + 2 * |l₂|) := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring
        rw [h]
        ring

/-- The adjoint test of a test of the extended box: smooth, compactly supported, inside the box
in the coordinates `k ≠ j`, and zero on the two planes when `1 + m₁ + 2 m₂ = 0`. -/
private theorem faceAdj_props (j : Fin d) {lo hi : Vec d} (hlh : lo j < hi j) (m₁ m₂ : ℝ)
    {ψ : Vec d → ℝ} (hψ : IsSpatialTest (necasBox (extLo j lo hi) (extHi j lo hi)) ψ) :
    ContDiff ℝ (⊤ : ℕ∞) (faceAdj j (lo j) (hi j) m₁ m₂ ψ) ∧
      HasCompactSupport (faceAdj j (lo j) (hi j) m₁ m₂ ψ) ∧
      (∀ x ∈ tsupport (faceAdj j (lo j) (hi j) m₁ m₂ ψ), ∀ k, k ≠ j →
        lo k < x k ∧ x k < hi k) ∧
      (1 + m₁ + 2 * m₂ = 0 → ∀ x : Vec d, x j = lo j ∨ x j = hi j →
        faceAdj j (lo j) (hi j) m₁ m₂ ψ x = 0) := by
  have hψ0 : ∀ x, x ∉ necasBox (extLo j lo hi) (extHi j lo hi) → ψ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hψ.2.2 h)
  have hcd : ∀ c t, ContDiff ℝ (⊤ : ℕ∞) fun y => ψ (planeScaling j c t y) := fun c t =>
    hψ.1.comp (contDiff_planeScaling j c t)
  have hcs : ∀ c {t : ℝ}, t ≠ 0 → HasCompactSupport fun y => ψ (planeScaling j c t y) :=
    fun c t ht => hψ.2.1.comp_homeomorph (planeScalingHomeomorph j c ht)
  refine ⟨(hψ.1.add (contDiff_const.mul ((hcd _ _).add (hcd _ _)))).add
    (contDiff_const.mul ((hcd _ _).add (hcd _ _))), ?_, ?_, ?_⟩
  · exact (hψ.2.1.add (((hcs _ (by norm_num)).add (hcs _ (by norm_num))).mul_left)).add
      (((hcs _ (by norm_num)).add (hcs _ (by norm_num))).mul_left)
  · set K : Set (Vec d) := tsupport ψ ∪ (planeScaling j (lo j) (-1) ⁻¹' tsupport ψ ∪
      planeScaling j (hi j) (-1) ⁻¹' tsupport ψ ∪ planeScaling j (lo j) (-2) ⁻¹' tsupport ψ ∪
      planeScaling j (hi j) (-2) ⁻¹' tsupport ψ)
    have hK : IsClosed K := by
      have hp : ∀ c t, IsClosed (planeScaling j c t ⁻¹' tsupport ψ) := fun c t =>
        (isClosed_tsupport ψ).preimage (continuous_planeScaling j c t)
      exact (isClosed_tsupport ψ).union ((((hp _ _).union (hp _ _)).union (hp _ _)).union (hp _ _))
    have hsupp : tsupport (faceAdj j (lo j) (hi j) m₁ m₂ ψ) ⊆ K := by
      refine closure_minimal (fun y hy => ?_) hK
      by_contra hyK
      have z : ∀ z, z ∉ tsupport ψ → ψ z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport hz
      simp only [K, mem_union, mem_preimage, not_or] at hyK
      apply hy
      simp only [faceAdj, z _ hyK.1, z _ hyK.2.1.1.1, z _ hyK.2.1.1.2, z _ hyK.2.1.2,
        z _ hyK.2.2]
      ring
    intro x hx k hk
    have hcross : ∀ y ∈ tsupport ψ, lo k < y k ∧ y k < hi k := fun y hy =>
      (mem_extBox.1 (hψ.2.2 hy)).2 k hk
    have hxK : x ∈ K := hsupp hx
    simp only [K, mem_union, mem_preimage] at hxK
    rcases hxK with h | (((h | h) | h) | h)
    · exact hcross x h
    all_goals
      have := hcross _ h
      rwa [planeScaling_ne hk] at this
  · intro hm x hx
    have hout : ∀ y : Vec d, (y j ≤ 2 * lo j - hi j ∨ 2 * hi j - lo j ≤ y j) → ψ y = 0 :=
      fun y hy => hψ0 y fun hyΩ => by
        have := (mem_extBox.1 hyΩ).1
        rcases hy with hy | hy <;> linarith [this.1, this.2]
    rcases hx with hx | hx
    · rw [faceAdj, planeScaling_of_eq _ hx, planeScaling_of_eq _ hx,
        hout (planeScaling j (hi j) (-1) x) (Or.inr (by rw [planeScaling_self]; linarith)),
        hout (planeScaling j (hi j) (-2) x) (Or.inr (by rw [planeScaling_self]; linarith))]
      linear_combination ψ x * hm
    · rw [faceAdj, planeScaling_of_eq _ hx, planeScaling_of_eq _ hx,
        hout (planeScaling j (lo j) (-1) x) (Or.inl (by rw [planeScaling_self]; linarith)),
        hout (planeScaling j (lo j) (-2) x) (Or.inl (by rw [planeScaling_self]; linarith))]
      linear_combination ψ x * hm

private theorem coordinateDerivative_faceAdj {ψ : Vec d → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (j : Fin d) (a b m₁ m₂ : ℝ) (i : Fin d) (y : Vec d) :
    coordinateDerivative i (faceAdj j a b m₁ m₂ ψ) y =
      faceAdj j a b (m₁ * reflectionWeight j (-1) i) (m₂ * reflectionWeight j (-2) i)
        (coordinateDerivative i ψ) y := by
  have hd : ∀ c t, HasFDerivAt (fun y => ψ (planeScaling j c t y))
      ((fderiv ℝ ψ (planeScaling j c t y)).comp (halfSpaceScaling j t : Vec d →L[ℝ] Vec d)) y :=
    fun c t => ((hψ.differentiable (by simp)) _).hasFDerivAt.comp y
      (hasFDerivAt_planeScaling j c t y)
  have h0 : HasFDerivAt ψ (fderiv ℝ ψ y) y := ((hψ.differentiable (by simp)) y).hasFDerivAt
  have hT := (h0.add (((hd a (-1)).add (hd b (-1))).const_mul m₁)).add
    (((hd a (-2)).add (hd b (-2))).const_mul (2 * m₂))
  have hf : fderiv ℝ (faceAdj j a b m₁ m₂ ψ) y = _ := hT.fderiv
  unfold coordinateDerivative
  rw [hf]
  simp only [faceAdj, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    halfSpaceScaling_unitVector, map_smul, smul_eq_mul]
  ring

/-- The weak identity of `H¹(B)` for the smooth tests that vanish on the two faces. -/
private theorem integral_mul_coordinateDerivative_of_vanish (j : Fin d) {lo hi : Vec d}
    {f : Vec d → ℝ} {g : Vec d → Vec d} (hf : H1 (necasBox lo hi) f g) {Φ : Vec d → ℝ}
    (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (hΦc : HasCompactSupport Φ)
    (hΦs : ∀ x ∈ tsupport Φ, ∀ k, k ≠ j → lo k < x k ∧ x k < hi k)
    (hΦ0 : ∀ x : Vec d, x j = lo j ∨ x j = hi j → Φ x = 0) (i : Fin d) :
    ∫ x in necasBox lo hi, f x * coordinateDerivative i Φ x =
      -∫ x in necasBox lo hi, g x i * Φ x := by
  obtain ⟨Φn, htest, hv, hd⟩ := exists_tests_tendsto j hΦ hΦc hΦs hΦ0
  have hm : ∀ {F : Vec d → ℝ}, ContDiff ℝ (⊤ : ℕ∞) F → HasCompactSupport F →
      MemLp F 2 (volume.restrict (necasBox lo hi)) := fun h1 h2 =>
    (h1.continuous.memLp_of_hasCompactSupport h2).restrict _
  have h1 := PDE.tendsto_setIntegral_mul_of_tendsto_eLpNorm hf.1
    (fun n => hm (contDiff_top_coordinateDerivative (htest n).1 i)
      (HasCompactSupport.coordinateDerivative (htest n).2.1 i))
    (hm (contDiff_top_coordinateDerivative hΦ i) (HasCompactSupport.coordinateDerivative hΦc i))
    (hd i)
  have h2 := PDE.tendsto_setIntegral_mul_of_tendsto_eLpNorm (hf.2.1.eval i)
    (fun n => hm (htest n).1 (htest n).2.1) (hm hΦ hΦc) hv
  exact tendsto_nhds_unique h1 (h2.neg.congr fun n => ((hf.2.2 i).2.2 _ (htest n)).symm)

/-- The weak gradient of the reflection `faceExt … 3 (-2)`. -/
private def faceExtGrad (j : Fin d) (a b : ℝ) (g : Vec d → Vec d) (x : Vec d) : Vec d := fun i =>
  faceExt j a b (3 * reflectionWeight j (-1) i) (-2 * reflectionWeight j (-1 / 2) i)
    (fun y => g y i) x

private theorem bdd_of_test {U : Set (Vec d)} {ψ : Vec d → ℝ} (hψ : IsSpatialTest U ψ) :
    ∃ K, ∀ x, |ψ x| ≤ K := by
  obtain ⟨K, hK⟩ := hψ.1.continuous.bounded_above_of_compact_support hψ.2.1
  exact ⟨K, fun x => by simpa only [Real.norm_eq_abs] using hK x⟩

private theorem reflection_coeffs (j i : Fin d) :
    1 + 3 * reflectionWeight j (-1) i + 2 * (-2 * reflectionWeight j (-1 / 2) i) = 0 ∧
      3 * reflectionWeight j (-1) i * reflectionWeight j (-1) i = 3 ∧
      -2 * reflectionWeight j (-1 / 2) i * reflectionWeight j (-2) i = -2 := by
  unfold reflectionWeight
  split_ifs <;> norm_num

/-- **One reflection step preserves `H¹`**, with the explicit gradient `faceExtGrad`. -/
private theorem H1_faceExt (j : Fin d) {lo hi : Vec d} (hlh : lo j < hi j) {f : Vec d → ℝ}
    {g : Vec d → Vec d} (hf : H1 (necasBox lo hi) f g) :
    H1 (necasBox (extLo j lo hi) (extHi j lo hi)) (faceExt j (lo j) (hi j) 3 (-2) f)
      (faceExtGrad j (lo j) (hi j) g) := by
  have hB : ∀ {F : Vec d → ℝ}, MemLp F 2 (volume.restrict (necasBox lo hi)) →
      IntegrableOn F (necasBox lo hi) := fun h => h.integrable one_le_two
  have hE := memLp_faceExt j hlh 3 (-2) hf.1
  have hG : ∀ i, MemLp (fun x => faceExtGrad j (lo j) (hi j) g x i) 2
      (volume.restrict (necasBox (extLo j lo hi) (extHi j lo hi))) := fun i =>
    (memLp_faceExt j hlh _ _ (hf.2.1.eval i)).1
  refine ⟨hE.1, memLp_pi_iff.2 hG, fun i =>
    ⟨IntegrableOn.locallyIntegrableOn (hE.1.integrable one_le_two),
    IntegrableOn.locallyIntegrableOn ((hG i).integrable one_le_two), fun ψ hψ => ?_⟩⟩
  have hψ0 : ∀ x, x ∉ necasBox (extLo j lo hi) (extHi j lo hi) → ψ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hψ.2.2 h)
  have hdψ := isSpatialTest_coordinateDerivative hψ i
  have hdψ0 : ∀ x, x ∉ necasBox (extLo j lo hi) (extHi j lo hi) →
      coordinateDerivative i ψ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hdψ.2.2 h)
  obtain ⟨K, hK⟩ := bdd_of_test hψ
  obtain ⟨K', hK'⟩ := bdd_of_test hdψ
  obtain ⟨c0, c1, c2⟩ := reflection_coeffs j i
  obtain ⟨p1, p2, p3, p4⟩ := faceAdj_props j hlh (3 * reflectionWeight j (-1) i)
    (-2 * reflectionWeight j (-1 / 2) i) hψ
  rw [integral_faceExt_mul j hlh 3 (-2) (hB hf.1) hdψ.1.continuous hK' hdψ0]
  have e : ∀ y, faceAdj j (lo j) (hi j) 3 (-2) (coordinateDerivative i ψ) y =
      coordinateDerivative i (faceAdj j (lo j) (hi j) (3 * reflectionWeight j (-1) i)
        (-2 * reflectionWeight j (-1 / 2) i) ψ) y := fun y => by
    rw [coordinateDerivative_faceAdj hψ.1, c1, c2]
  simp_rw [e]
  rw [integral_mul_coordinateDerivative_of_vanish j hf p1 p2 p3 (p4 c0) i]
  exact congrArg Neg.neg (integral_faceExt_mul j hlh (3 * reflectionWeight j (-1) i)
    (-2 * reflectionWeight j (-1 / 2) i) (hB (hf.2.1.eval i)) hψ.1.continuous hK hψ0).symm

/-! ## The `H⁻¹` bound through one reflection -/

/-- The unnormalized `H¹(U)` norm of a test. -/
private def rawNorm (U : Set (Vec d)) (ψ : Vec d → ℝ) : ℝ :=
  (eLpNorm ψ 2 (volume.restrict U)).toReal +
    ∑ i, (eLpNorm (coordinateDerivative i ψ) 2 (volume.restrict U)).toReal

/-- The unnormalized `H⁻¹(U)` bound `|∫_U h ψ| ≤ H ‖ψ‖_{H¹(U)}` on the tests of `U`. -/
private def RawDual (U : Set (Vec d)) (h : Vec d → ℝ) (H : ℝ) : Prop :=
  ∀ ψ, IsSpatialTest U ψ → |∫ x in U, h x * ψ x| ≤ H * rawNorm U ψ

private theorem toReal_eLpNorm_add_le {μ : Measure (Vec d)} {a b : Vec d → ℝ} (ha : MemLp a 2 μ)
    (hb : MemLp b 2 μ) :
    (eLpNorm (a + b) 2 μ).toReal ≤ (eLpNorm a 2 μ).toReal + (eLpNorm b 2 μ).toReal := by
  rw [← ENNReal.toReal_add ha.eLpNorm_ne_top hb.eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ha.eLpNorm_ne_top, hb.eLpNorm_ne_top⟩)
    (eLpNorm_add_le one_le_two)

private theorem toReal_eLpNorm_smul (μ : Measure (Vec d)) (c : ℝ) (a : Vec d → ℝ) :
    (eLpNorm (c • a) 2 μ).toReal = |c| * (eLpNorm a 2 μ).toReal := by
  rw [eLpNorm_const_smul, ENNReal.toReal_mul, toReal_enorm, Real.norm_eq_abs]

/-- A dual bound passes to `H¹(U)` limits of tests. -/
private theorem abs_integral_le_of_tendsto {U : Set (Vec d)} [IsFiniteMeasure (volume.restrict U)]
    {h : Vec d → ℝ} (hh : MemLp h 2 (volume.restrict U)) {H : ℝ} (hH : RawDual U h H)
    (hH0 : 0 ≤ H) {Φ : Vec d → ℝ} (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (hΦc : HasCompactSupport Φ)
    {Φn : ℕ → Vec d → ℝ} (htest : ∀ n, IsSpatialTest U (Φn n))
    (hv : Tendsto (fun n => eLpNorm (fun x => Φn n x - Φ x) 2 (volume.restrict U)) atTop (𝓝 0))
    (hd : ∀ i, Tendsto (fun n => eLpNorm (fun x => coordinateDerivative i (Φn n) x -
      coordinateDerivative i Φ x) 2 (volume.restrict U)) atTop (𝓝 0)) :
    |∫ x in U, h x * Φ x| ≤ H * rawNorm U Φ := by
  have hm : ∀ {F : Vec d → ℝ}, ContDiff ℝ (⊤ : ℕ∞) F → HasCompactSupport F →
      MemLp F 2 (volume.restrict U) := fun h1 h2 =>
    (h1.continuous.memLp_of_hasCompactSupport h2).restrict _
  have mΦ := hm hΦ hΦc
  have mdΦ : ∀ i, MemLp (coordinateDerivative i Φ) 2 (volume.restrict U) := fun i =>
    hm (contDiff_top_coordinateDerivative hΦ i) (HasCompactSupport.coordinateDerivative hΦc i)
  have mn : ∀ n, MemLp (Φn n) 2 (volume.restrict U) := fun n => hm (htest n).1 (htest n).2.1
  have mdn : ∀ n i, MemLp (coordinateDerivative i (Φn n)) 2 (volume.restrict U) := fun n i =>
    hm (contDiff_top_coordinateDerivative (htest n).1 i)
      (HasCompactSupport.coordinateDerivative (htest n).2.1 i)
  set e : ℕ → ℝ := fun n => (eLpNorm (fun x => Φn n x - Φ x) 2 (volume.restrict U)).toReal +
    ∑ i, (eLpNorm (fun x => coordinateDerivative i (Φn n) x - coordinateDerivative i Φ x) 2
      (volume.restrict U)).toReal
  have he : Tendsto e atTop (𝓝 0) := by
    have t := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hv).add
      (tendsto_finsetSum Finset.univ fun i _ =>
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hd i))
    simpa using t
  have hb : ∀ n, |∫ x in U, h x * Φn n x| ≤ H * (rawNorm U Φ + e n) := by
    intro n
    refine (hH _ (htest n)).trans (mul_le_mul_of_nonneg_left ?_ hH0)
    have s1 := toReal_eLpNorm_add_le (b := fun x => Φn n x - Φ x) mΦ ((mn n).sub mΦ)
    have s2 := fun i => toReal_eLpNorm_add_le
      (b := fun x => coordinateDerivative i (Φn n) x - coordinateDerivative i Φ x) (mdΦ i)
      ((mdn n i).sub (mdΦ i))
    rw [show (Φ + fun x => Φn n x - Φ x) = Φn n by funext x; simp] at s1
    simp only [show ∀ i, (coordinateDerivative i Φ + fun x => coordinateDerivative i (Φn n) x -
      coordinateDerivative i Φ x) = coordinateDerivative i (Φn n) from fun i => by
        funext x; simp] at s2
    unfold rawNorm
    calc _ ≤ _ := add_le_add s1 (Finset.sum_le_sum fun i _ => s2 i)
      _ = _ := by simp only [e, Finset.sum_add_distrib]; ring
  have hI := PDE.tendsto_setIntegral_mul_of_tendsto_eLpNorm hh mn mΦ hv
  have hlim : Tendsto (fun n => H * (rawNorm U Φ + e n)) atTop (𝓝 (H * rawNorm U Φ)) := by
    simpa using (tendsto_const_nhds.add he).const_mul H
  exact le_of_tendsto_of_tendsto' hI.abs hlim hb

private theorem toReal_eLpNorm_comp_planeScaling_le (j : Fin d) (c : ℝ) {t : ℝ} (ht : t ≠ 0)
    (ht1 : |t⁻¹| ≤ 1) {F : Vec d → ℝ} (hF : MemLp F 2 volume) :
    (eLpNorm (fun y => F (planeScaling j c t y)) 2 volume).toReal ≤
      (eLpNorm F 2 volume).toReal := by
  refine ENNReal.toReal_mono hF.eLpNorm_ne_top ?_
  rw [show (fun y => F (planeScaling j c t y)) = F ∘ planeScaling j c t from rfl,
    ← (measurableEmbedding_planeScaling j c ht).eLpNorm_map_measure,
    map_planeScaling_volume j c ht,
    eLpNorm_smul_measure_of_ne_top (by norm_num) F _ hF.aestronglyMeasurable, smul_eq_mul]
  exact mul_le_of_le_one_left (by positivity)
    (ENNReal.rpow_le_one (ENNReal.ofReal_le_one.2 ht1) (by norm_num))

/-- `‖T ψ‖_{L²} ≤ (1 + 2|m₁| + 4|m₂|) ‖ψ‖_{L²}` on the whole space. -/
private theorem toReal_eLpNorm_faceAdj_le (j : Fin d) (a b m₁ m₂ : ℝ) {ψ : Vec d → ℝ}
    (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    (eLpNorm (faceAdj j a b m₁ m₂ ψ) 2 volume).toReal ≤
      (1 + 2 * |m₁| + 4 * |m₂|) * (eLpNorm ψ 2 volume).toReal := by
  have hm : ∀ c {t : ℝ}, t ≠ 0 → MemLp (fun y => ψ (planeScaling j c t y)) 2 volume :=
    fun c t ht => (hψ.comp (continuous_planeScaling j c t)).memLp_of_hasCompactSupport
      (hψc.comp_homeomorph (planeScalingHomeomorph j c ht))
  have hψm : MemLp ψ 2 volume := hψ.memLp_of_hasCompactSupport hψc
  have n1 : ∀ c, (eLpNorm (fun y => ψ (planeScaling j c (-1) y)) 2 volume).toReal ≤
      (eLpNorm ψ 2 volume).toReal := fun c =>
    toReal_eLpNorm_comp_planeScaling_le j c (by norm_num) (by norm_num) hψm
  have n2 : ∀ c, (eLpNorm (fun y => ψ (planeScaling j c (-2) y)) 2 volume).toReal ≤
      (eLpNorm ψ 2 volume).toReal := fun c =>
    toReal_eLpNorm_comp_planeScaling_le j c (by norm_num) (by norm_num) hψm
  have e : faceAdj j a b m₁ m₂ ψ = ψ + (m₁ • ((fun y => ψ (planeScaling j a (-1) y)) +
      fun y => ψ (planeScaling j b (-1) y)) + (2 * m₂) • ((fun y => ψ (planeScaling j a (-2) y)) +
      fun y => ψ (planeScaling j b (-2) y))) := by
    funext y; simp only [faceAdj, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have m1 := (hm a (t := -1) (by norm_num)).add (hm b (t := -1) (by norm_num))
  have m2 := (hm a (t := -2) (by norm_num)).add (hm b (t := -2) (by norm_num))
  rw [e]
  refine (toReal_eLpNorm_add_le hψm ((m1.const_smul m₁).add (m2.const_smul (2 * m₂)))).trans ?_
  refine (add_le_add le_rfl (toReal_eLpNorm_add_le (m1.const_smul m₁)
    (m2.const_smul (2 * m₂)))).trans ?_
  rw [toReal_eLpNorm_smul, toReal_eLpNorm_smul]
  have a1 := (toReal_eLpNorm_add_le (hm a (t := -1) (by norm_num))
    (hm b (t := -1) (by norm_num))).trans (add_le_add (n1 a) (n1 b))
  have a2 := (toReal_eLpNorm_add_le (hm a (t := -2) (by norm_num))
    (hm b (t := -2) (by norm_num))).trans (add_le_add (n2 a) (n2 b))
  have h0 := ENNReal.toReal_nonneg (a := eLpNorm ψ 2 volume)
  rw [abs_mul, abs_two]
  nlinarith [mul_le_mul_of_nonneg_left a1 (abs_nonneg m₁),
    mul_le_mul_of_nonneg_left a2 (mul_nonneg zero_le_two (abs_nonneg m₂))]

private theorem hasCompactSupport_faceAdj (j : Fin d) (a b m₁ m₂ : ℝ) {ψ : Vec d → ℝ}
    (hψc : HasCompactSupport ψ) : HasCompactSupport (faceAdj j a b m₁ m₂ ψ) := by
  have hcs : ∀ c {t : ℝ}, t ≠ 0 → HasCompactSupport fun y => ψ (planeScaling j c t y) :=
    fun c t ht => hψc.comp_homeomorph (planeScalingHomeomorph j c ht)
  exact (hψc.add (((hcs _ (by norm_num)).add (hcs _ (by norm_num))).mul_left)).add
    (((hcs _ (by norm_num)).add (hcs _ (by norm_num))).mul_left)

private theorem continuous_faceAdj (j : Fin d) (a b m₁ m₂ : ℝ) {ψ : Vec d → ℝ}
    (hψ : Continuous ψ) : Continuous (faceAdj j a b m₁ m₂ ψ) := by
  have h : ∀ c t, Continuous fun y => ψ (planeScaling j c t y) := fun c t =>
    hψ.comp (continuous_planeScaling j c t)
  exact (hψ.add (continuous_const.mul ((h _ _).add (h _ _)))).add
    (continuous_const.mul ((h _ _).add (h _ _)))

/-- `‖T ψ‖_{H¹(B)} ≤ (1 + 2|m₁| + 8|m₂|) ‖ψ‖_{H¹(Ω)}` for a test `ψ` of `Ω`. -/
private theorem rawNorm_faceAdj_le (j : Fin d) {lo hi : Vec d} (m₁ m₂ : ℝ) {ψ : Vec d → ℝ}
    (hψ : IsSpatialTest (necasBox (extLo j lo hi) (extHi j lo hi)) ψ) :
    rawNorm (necasBox lo hi) (faceAdj j (lo j) (hi j) m₁ m₂ ψ) ≤
      (1 + 2 * |m₁| + 8 * |m₂|) * rawNorm (necasBox (extLo j lo hi) (extHi j lo hi)) ψ := by
  set Ω := necasBox (extLo j lo hi) (extHi j lo hi)
  have hres : ∀ {F : Vec d → ℝ}, Continuous F → HasCompactSupport F → (eLpNorm F 2
      (volume.restrict (necasBox lo hi))).toReal ≤ (eLpNorm F 2 volume).toReal := fun hF hFc =>
    ENNReal.toReal_mono (hF.memLp_of_hasCompactSupport hFc).eLpNorm_ne_top
      (eLpNorm_mono_measure _ Measure.restrict_le_self)
  have hΩ : ∀ {F : Vec d → ℝ}, IsSpatialTest Ω F →
      eLpNorm F 2 (volume.restrict Ω) = eLpNorm F 2 volume := fun hF =>
    eLpNorm_restrict_eq_of_support_subset hF.1.continuous.aestronglyMeasurable
      ((subset_tsupport _).trans hF.2.2)
  have hK : ∀ (n₁ n₂ : ℝ) {F : Vec d → ℝ}, IsSpatialTest Ω F →
      (eLpNorm (faceAdj j (lo j) (hi j) n₁ n₂ F) 2 (volume.restrict (necasBox lo hi))).toReal ≤
        (1 + 2 * |n₁| + 4 * |n₂|) * (eLpNorm F 2 (volume.restrict Ω)).toReal := by
    intro n₁ n₂ F hF
    rw [hΩ hF]
    exact (hres (continuous_faceAdj j _ _ _ _ hF.1.continuous)
      (hasCompactSupport_faceAdj j _ _ _ _ hF.2.1)).trans
      (toReal_eLpNorm_faceAdj_le j _ _ _ _ hF.1.continuous hF.2.1)
  have h0 := hK m₁ m₂ hψ
  have hi : ∀ i, (eLpNorm (coordinateDerivative i (faceAdj j (lo j) (hi j) m₁ m₂ ψ)) 2
      (volume.restrict (necasBox lo hi))).toReal ≤ (1 + 2 * |m₁| + 8 * |m₂|) *
        (eLpNorm (coordinateDerivative i ψ) 2 (volume.restrict Ω)).toReal := by
    intro i
    have e : coordinateDerivative i (faceAdj j (lo j) (hi j) m₁ m₂ ψ) =
        faceAdj j (lo j) (hi j) (m₁ * reflectionWeight j (-1) i)
          (m₂ * reflectionWeight j (-2) i) (coordinateDerivative i ψ) := by
      funext y; exact coordinateDerivative_faceAdj hψ.1 j _ _ m₁ m₂ i y
    rw [e]
    refine (hK _ _ (isSpatialTest_coordinateDerivative hψ i)).trans
      (mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg)
    have w1 : |reflectionWeight j (-1) i| ≤ 1 := by
      unfold reflectionWeight; split_ifs <;> norm_num
    have w2 : |reflectionWeight j (-2) i| ≤ 2 := by
      unfold reflectionWeight; split_ifs <;> norm_num
    rw [abs_mul, abs_mul]
    nlinarith [mul_le_mul_of_nonneg_left w1 (abs_nonneg m₁),
      mul_le_mul_of_nonneg_left w2 (abs_nonneg m₂), abs_nonneg m₂]
  unfold rawNorm
  rw [mul_add, Finset.mul_sum]
  have hm : 1 + 2 * |m₁| + 4 * |m₂| ≤ 1 + 2 * |m₁| + 8 * |m₂| := by
    nlinarith [abs_nonneg m₂]
  exact add_le_add (h0.trans (mul_le_mul_of_nonneg_right hm ENNReal.toReal_nonneg))
    (Finset.sum_le_sum fun i _ => hi i)

/-- **The `H⁻¹` bound through one reflection.** If `1 + l₁ + 2 l₂ = 0`, the reflection of a
function with the dual bound `H` on the box has the dual bound `(1 + 2|l₁| + 8|l₂|) H`. -/
private theorem rawDual_faceExt (j : Fin d) {lo hi : Vec d} (hlh : lo j < hi j) {l₁ l₂ : ℝ}
    (hl : 1 + l₁ + 2 * l₂ = 0) {h : Vec d → ℝ} (hh : MemLp h 2 (volume.restrict (necasBox lo hi)))
    {H : ℝ} (hH : RawDual (necasBox lo hi) h H) (hH0 : 0 ≤ H) :
    RawDual (necasBox (extLo j lo hi) (extHi j lo hi)) (faceExt j (lo j) (hi j) l₁ l₂ h)
      ((1 + 2 * |l₁| + 8 * |l₂|) * H) := by
  intro ψ hψ
  have hψ0 : ∀ x, x ∉ necasBox (extLo j lo hi) (extHi j lo hi) → ψ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hψ.2.2 h)
  obtain ⟨K, hK⟩ := bdd_of_test hψ
  rw [integral_faceExt_mul j hlh l₁ l₂ (hh.integrable one_le_two) hψ.1.continuous hK hψ0]
  obtain ⟨p1, p2, p3, p4⟩ := faceAdj_props j hlh l₁ l₂ hψ
  obtain ⟨Φn, htest, hv, hd⟩ := exists_tests_tendsto j p1 p2 p3 (p4 hl)
  refine (abs_integral_le_of_tendsto hh hH hH0 p1 p2 htest hv hd).trans ?_
  rw [mul_comm _ H, mul_assoc]
  exact mul_le_mul_of_nonneg_left (rawNorm_faceAdj_le j l₁ l₂ hψ) hH0

private theorem rawNorm_nonneg (U : Set (Vec d)) (ψ : Vec d → ℝ) : 0 ≤ rawNorm U ψ := by
  unfold rawNorm; positivity

private theorem rawDual_mono {U : Set (Vec d)} {h : Vec d → ℝ} {H H' : ℝ} (hh : RawDual U h H)
    (hle : H ≤ H') : RawDual U h H' := fun ψ hψ =>
  (hh ψ hψ).trans (mul_le_mul_of_nonneg_right hle (rawNorm_nonneg U ψ))

/-! ## Normalized and unnormalized norms -/

private theorem toReal_eLpMeanNormOn_two' {U : Set (Vec d)} (hfin : volume U ≠ ⊤)
    (φ : Vec d → ℝ) : (PDE.eLpMeanNormOn U 2 φ).toReal =
      (volume U).toReal ^ (-(1 / 2 : ℝ)) * (eLpNorm φ 2 (volume.restrict U)).toReal := by
  have h2 : (1 / (2 : ℝ≥0∞)).toReal = 1 / 2 := by rw [one_div, ENNReal.toReal_inv]; norm_num
  rw [PDE.eLpMeanNormOn_eq_volume_inv_rpow_mul_eLpNormOn (lt_top_iff_ne_top.2 hfin),
    ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_inv, h2,
    Real.inv_rpow ENNReal.toReal_nonneg, Real.rpow_neg ENNReal.toReal_nonneg]
  rfl

private theorem distributionPairing_zero (U : Set (Vec d)) (f ψ : Vec d → ℝ) :
    distributionPairing U f 0 ψ = ((volume U).toReal)⁻¹ * ∫ x in U, f x * ψ x := by
  simp [distributionPairing, setAverage_eq, measureReal_def, dot]

private theorem toReal_volume_triadicCube (n : ℕ) :
    (volume (triadicCube d n)).toReal = ((3 : ℝ) ^ n) ^ d := by
  rw [← measureReal_def, volumeReal_triadicCube]

/-- On `□₀` (volume one) the normalized `H⁻¹` bound is the unnormalized one. -/
private theorem rawDual_of_negativeSobolev {h : Vec d → ℝ} {H : ℝ} (hH0 : 0 ≤ H)
    (hH : negativeSobolevOneNorm 2 (triadicCube d 0) h 0 ≤ ENNReal.ofReal H) :
    RawDual (triadicCube d 0) h H := by
  intro ψ hψ
  have k := abs_distributionPairing_le hH0 hH hψ
  have v1 : (volume (triadicCube d 0)).toReal = 1 := by
    rw [toReal_volume_triadicCube]; simp
  rw [distributionPairing_zero, v1, inv_one, one_mul] at k
  refine k.trans_eq ?_
  congr 1
  unfold sobolevOneTestNorm rawNorm
  rw [show ENNReal.ofReal ((2 : ℝ) / (2 - 1)) = 2 by norm_num]
  simp only [toReal_eLpMeanNormOn_two' (volume_triadicCube_ne_top d 0), v1, Real.one_rpow,
    one_mul]

/-- On `□₁` (volume `3^d`) the unnormalized bound `H` gives the normalized bound `3 H`. -/
private theorem negativeSobolev_le_of_rawDual [NeZero d] {h : Vec d → ℝ} {H : ℝ} (hH0 : 0 ≤ H)
    (hH : RawDual (triadicCube d 1) h H) :
    negativeSobolevOneNorm 2 (triadicCube d 1) h 0 ≤ ENNReal.ofReal (3 * H) := by
  refine iSup_le fun ψ => ENNReal.ofReal_le_ofReal ?_
  obtain ⟨ψ, hψ, hn⟩ := ψ
  have vol : (volume (triadicCube d 1)).toReal = 3 ^ d := by
    rw [toReal_volume_triadicCube, pow_one]
  rw [show ENNReal.ofReal ((2 : ℝ) / (2 - 1)) = 2 by norm_num] at hn
  unfold sobolevOneTestNorm at hn
  simp only [toReal_eLpMeanNormOn_two' (volume_triadicCube_ne_top d 1), vol] at hn
  rw [distributionPairing_zero, vol]
  set s : ℝ := ((3 : ℝ) ^ d) ^ (-(1 / 2 : ℝ))
  set A := (eLpNorm ψ 2 (volume.restrict (triadicCube d 1))).toReal
  set B := ∑ i, (eLpNorm (coordinateDerivative i ψ) 2 (volume.restrict (triadicCube d 1))).toReal
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  have e1 : ((3 : ℝ) ^ d) ^ (-(1 : ℝ) / d) = 1 / 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show (d : ℝ) * (-(1 : ℝ) / d) = -1 by field_simp, Real.rpow_neg_one, one_div]
  rw [e1, ← Finset.mul_sum] at hn
  have hA : 0 ≤ A := ENNReal.toReal_nonneg
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => ENNReal.toReal_nonneg
  have hs : 0 ≤ s := by positivity
  have h3 : (1 : ℝ) ≤ 3 ^ d := one_le_pow₀ (by norm_num)
  have hsi : ((3 : ℝ) ^ d)⁻¹ ≤ s := by
    show ((3 : ℝ) ^ d)⁻¹ ≤ ((3 : ℝ) ^ d) ^ (-(1 / 2 : ℝ))
    rw [Real.rpow_neg (by positivity)]
    refine inv_anti₀ (by positivity) ?_
    calc ((3 : ℝ) ^ d) ^ (1 / 2 : ℝ) ≤ ((3 : ℝ) ^ d) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h3 (by norm_num)
      _ = 3 ^ d := Real.rpow_one _
  have hsR : s * (A + B) ≤ 3 := by nlinarith
  have hraw := hH ψ hψ
  have hR : rawNorm (triadicCube d 1) ψ = A + B := rfl
  rw [hR] at hraw
  rw [abs_mul, abs_inv, abs_of_pos (by positivity : (0 : ℝ) < 3 ^ d)]
  calc ((3 : ℝ) ^ d)⁻¹ * |∫ x in triadicCube d 1, h x * ψ x|
      ≤ s * (H * (A + B)) := mul_le_mul hsi hraw (abs_nonneg _) hs
    _ = H * (s * (A + B)) := by ring
    _ ≤ H * 3 := mul_le_mul_of_nonneg_left hsR hH0
    _ = 3 * H := by ring

/-! ## Iteration over the coordinates: from `□₀` to `□₁` -/

/-- The corners of the box after the coordinates `< k` have been extended. -/
private def nlo (k : ℕ) : Vec d := fun i => if (i : ℕ) < k then -3 / 2 else -1 / 2

private def nhi (k : ℕ) : Vec d := fun i => if (i : ℕ) < k then 3 / 2 else 1 / 2

private theorem nlo_ext (k : ℕ) (h : k < d) :
    nlo (d := d) k ⟨k, h⟩ = -1 / 2 ∧ nhi (d := d) k ⟨k, h⟩ = 1 / 2 ∧
      extLo ⟨k, h⟩ (nlo k) (nhi k) = nlo (k + 1) ∧
        extHi ⟨k, h⟩ (nlo k) (nhi k) = nhi (k + 1) := by
  refine ⟨by simp [nlo], by simp [nhi], funext fun i => ?_, funext fun i => ?_⟩ <;>
  · by_cases hi : i = ⟨k, h⟩
    · subst hi; simp [extLo, extHi, nlo, nhi]; norm_num
    · have hne : (i : ℕ) ≠ k := fun e => hi (Fin.ext e)
      simp only [extLo, extHi, Function.update_of_ne hi, nlo, nhi]
      split_ifs <;> first | rfl | omega

private theorem triadicCube_zero_eq : triadicCube d 0 = necasBox (nlo 0) (nhi 0) := by
  ext x
  simp only [triadicCube, necasBox, nlo, nhi, Set.mem_univ_pi, mem_Ioo]
  norm_num

private theorem triadicCube_one_eq : triadicCube d 1 = necasBox (nlo d) (nhi d) := by
  ext x
  simp only [triadicCube, necasBox, nlo, nhi, Set.mem_univ_pi, mem_Ioo, Fin.is_lt, ↓reduceIte]
  norm_num

/-- The extension after the coordinates `< k`. -/
private def cubeExt : ℕ → (Vec d → ℝ) → Vec d → ℝ
  | 0, f => f
  | k + 1, f => if h : k < d then faceExt ⟨k, h⟩ (-1 / 2) (1 / 2) 3 (-2) (cubeExt k f)
      else cubeExt k f

private def cubeExtGrad : ℕ → (Vec d → Vec d) → Vec d → Vec d
  | 0, g => g
  | k + 1, g => if h : k < d then faceExtGrad ⟨k, h⟩ (-1 / 2) (1 / 2) (cubeExtGrad k g)
      else cubeExtGrad k g

private theorem cubeExt_sub (u v : Vec d → ℝ) :
    ∀ k, cubeExt k (fun x => u x - v x) = fun x => cubeExt k u x - cubeExt k v x
  | 0 => rfl
  | k + 1 => by
    by_cases h : k < d
    · simp only [cubeExt, h, ↓reduceDIte, cubeExt_sub u v k]
      funext x
      simp only [faceExt, collarValue]
      split_ifs <;> ring
    · simp only [cubeExt, h, ↓reduceDIte, cubeExt_sub u v k]

private theorem cubeExt_eq_of_mem (f : Vec d → ℝ) {x : Vec d}
    (hx : x ∈ necasBox (nlo 0) (nhi 0)) : ∀ k, cubeExt k f x = f x
  | 0 => rfl
  | k + 1 => by
    by_cases h : k < d
    · have hj := (Set.mem_univ_pi.1 hx) ⟨k, h⟩
      simp only [nlo, nhi, Nat.not_lt_zero, ↓reduceIte, mem_Ioo] at hj
      simp only [cubeExt, h, ↓reduceDIte, faceExt, not_lt.2 hj.1.le, not_lt.2 hj.2.le, ↓reduceIte]
      exact cubeExt_eq_of_mem f hx k
    · simp only [cubeExt, h, ↓reduceDIte]
      exact cubeExt_eq_of_mem f hx k

private theorem cubeExt_L2 {f : Vec d → ℝ}
    (hf : MemLp f 2 (volume.restrict (necasBox (nlo 0) (nhi 0)))) :
    ∀ k, k ≤ d → MemLp (cubeExt k f) 2 (volume.restrict (necasBox (nlo k) (nhi k))) ∧
      eLpNorm (cubeExt k f) 2 (volume.restrict (necasBox (nlo k) (nhi k))) ≤
        21 ^ k * eLpNorm f 2 (volume.restrict (necasBox (nlo 0) (nhi 0)))
  | 0, _ => ⟨hf, by simp only [pow_zero, one_mul]; exact le_rfl⟩
  | k + 1, hk => by
    have h : k < d := hk
    obtain ⟨ih1, ih2⟩ := cubeExt_L2 hf k h.le
    obtain ⟨e1, e2, e3, e4⟩ := nlo_ext (d := d) k h
    have hlh : nlo (d := d) k ⟨k, h⟩ < nhi k ⟨k, h⟩ := by rw [e1, e2]; norm_num
    have A := memLp_faceExt ⟨k, h⟩ hlh 3 (-2) ih1
    rw [e3, e4, e1, e2] at A
    have c : ENNReal.ofReal (1 + 4 * |(3 : ℝ)| + 4 * |(-2 : ℝ)|) = 21 := by
      rw [show 1 + 4 * |(3 : ℝ)| + 4 * |(-2 : ℝ)| = 21 by norm_num]; exact ENNReal.ofReal_ofNat 21
    rw [c] at A
    simp only [cubeExt, h, ↓reduceDIte]
    refine ⟨A.1, A.2.trans ?_⟩
    calc 21 * eLpNorm (cubeExt k f) 2 (volume.restrict (necasBox (nlo k) (nhi k)))
        ≤ 21 * (21 ^ k * eLpNorm f 2 (volume.restrict (necasBox (nlo 0) (nhi 0)))) := by gcongr
      _ = _ := by ring

private theorem cubeExt_props {f : Vec d → ℝ} {g : Vec d → Vec d}
    (hf : H1 (necasBox (nlo 0) (nhi 0)) f g) :
    ∀ k, k ≤ d → H1 (necasBox (nlo k) (nhi k)) (cubeExt k f) (cubeExtGrad k g) ∧
      ∀ i H, 0 ≤ H → RawDual (necasBox (nlo 0) (nhi 0)) (fun x => g x i) H →
        RawDual (necasBox (nlo k) (nhi k)) (fun x => cubeExtGrad k g x i) (23 ^ k * H)
  | 0, _ => ⟨hf, fun i H _ hH => by rw [pow_zero, one_mul]; exact hH⟩
  | k + 1, hk => by
    have h : k < d := hk
    obtain ⟨ih1, ih3⟩ := cubeExt_props hf k h.le
    obtain ⟨e1, e2, e3, e4⟩ := nlo_ext (d := d) k h
    have hlh : nlo (d := d) k ⟨k, h⟩ < nhi k ⟨k, h⟩ := by rw [e1, e2]; norm_num
    have A := H1_faceExt ⟨k, h⟩ hlh ih1
    rw [e3, e4, e1, e2] at A
    simp only [cubeExt, cubeExtGrad, h, ↓reduceDIte]
    refine ⟨A, fun i H hH0 hH => ?_⟩
    have r := rawDual_faceExt ⟨k, h⟩ hlh (reflection_coeffs ⟨k, h⟩ i).1 (ih1.2.1.eval i)
      (ih3 i H hH0 hH) (by positivity)
    rw [e3, e4, e1, e2] at r
    refine rawDual_mono r ?_
    have hw : 1 + 2 * |3 * reflectionWeight (⟨k, h⟩ : Fin d) (-1) i| +
        8 * |-2 * reflectionWeight (⟨k, h⟩ : Fin d) (-1 / 2) i| ≤ 23 := by
      unfold reflectionWeight; split_ifs <;> norm_num
    calc _ ≤ 23 * (23 ^ k * H) := mul_le_mul_of_nonneg_right hw (by positivity)
      _ = 23 ^ (k + 1) * H := by ring

/-! ## The extension operator -/

/-- **The Nečas extension from `□₀` to `□₁`** (a library helper for the Nečas inequality, no
statement of the book): in each coordinate `j = 0, …, d - 1` in turn, the function is reflected
across both faces `x_j = ∓1/2` by the higher-order reflection
`u ↦ 3 u(2c - x_j) - 2 u((3c - x_j)/2)` (`c` the face), which fixes the box and triples it in the
coordinate `j`. -/
def necasCubeExtension (u : Vec d → ℝ) : Vec d → ℝ := cubeExt d u

/-- The gradient of `necasCubeExtension u` in terms of the gradient `g` of `u`: the component `i`
is reflected with the coefficients `(3, -2)` for `i ≠ j` and `(-3, 1)` for `i = j`. -/
def necasCubeExtensionGrad (g : Vec d → Vec d) : Vec d → Vec d := cubeExtGrad d g

/-- The Nečas extension is additive (a library helper for the Nečas inequality). -/
theorem necasCubeExtension_sub (u v : Vec d → ℝ) :
    necasCubeExtension (fun x => u x - v x) =
      fun x => necasCubeExtension u x - necasCubeExtension v x :=
  cubeExt_sub u v d

/-- The Nečas extension does not change the function on `□₀` (a library helper for the Nečas
inequality). -/
theorem necasCubeExtension_eq_of_mem (u : Vec d → ℝ) {x : Vec d} (hx : x ∈ triadicCube d 0) :
    necasCubeExtension u x = u x := by
  rw [triadicCube_zero_eq] at hx
  exact cubeExt_eq_of_mem u hx d

/-- The Nečas extension of an `H¹(□₀)` function is in `H¹(□₁)`, with weak gradient
`necasCubeExtensionGrad g` (a library helper for the Nečas inequality). -/
theorem H1_necasCubeExtension {u : Vec d → ℝ} {g : Vec d → Vec d}
    (hu : H1 (triadicCube d 0) u g) :
    H1 (triadicCube d 1) (necasCubeExtension u) (necasCubeExtensionGrad g) := by
  rw [triadicCube_zero_eq] at hu
  rw [triadicCube_one_eq]
  exact (cubeExt_props hu d le_rfl).1

/-- The `L²` bound of the Nečas extension (a library helper for the Nečas inequality); each of
the `d` reflections costs at most `1 + 4·3 + 4·2 = 21`. -/
theorem eLpNorm_necasCubeExtension_le {u : Vec d → ℝ}
    (hu : MemLp u 2 (volume.restrict (triadicCube d 0))) :
    eLpNorm (necasCubeExtension u) 2 (volume.restrict (triadicCube d 1)) ≤
      21 ^ d * eLpNorm u 2 (volume.restrict (triadicCube d 0)) := by
  rw [triadicCube_zero_eq] at hu ⊢
  rw [triadicCube_one_eq]
  exact (cubeExt_L2 hu d le_rfl).2

/-- The `H⁻¹` bound of each component of the gradient of the Nečas extension (a library helper
for the Nečas inequality). The test of `□₁` is pulled back to the test `ψ + m₁ (ψ∘ρ) + …` of the
smaller box, which vanishes on the reflection planes; each of the `d` reflections costs at most
`1 + 2·3 + 8·2 = 23` in the unnormalized `H¹` norm, and the passage from the normalized norm of
`□₁` to the unnormalized one costs `3`. -/
theorem negativeSobolevOneNorm_necasCubeExtensionGrad_le [NeZero d] {u : Vec d → ℝ}
    {g : Vec d → Vec d} (hu : H1 (triadicCube d 0) u g) (i : Fin d) :
    negativeSobolevOneNorm 2 (triadicCube d 1) (fun x => necasCubeExtensionGrad g x i) 0 ≤
      ENNReal.ofReal (3 * 23 ^ d) *
        negativeSobolevOneNorm 2 (triadicCube d 0) (fun x => g x i) 0 := by
  set N := negativeSobolevOneNorm 2 (triadicCube d 0) (fun x => g x i) 0
  by_cases hN : N = ⊤
  · rw [hN, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
    exact le_top
  have hR := rawDual_of_negativeSobolev ENNReal.toReal_nonneg (ENNReal.ofReal_toReal hN).ge
  rw [triadicCube_zero_eq] at hu hR
  have hE := (cubeExt_props hu d le_rfl).2 i _ ENNReal.toReal_nonneg hR
  rw [← triadicCube_one_eq] at hE
  refine (negativeSobolev_le_of_rawDual (by positivity) hE).trans_eq ?_
  rw [← mul_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hN]

end QSH
