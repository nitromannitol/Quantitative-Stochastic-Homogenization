import QuantitativeStochasticHomogenization.Ch08.Sec02.Lemma84
import QuantitativeStochasticHomogenization.Ch08.Sec02.FluxPairingSign
import QuantitativeStochasticHomogenization.Ch08.Sec02.ResidualRepresentative

/-!
# Section 8.2: Lemma 8.5

Armstrong–Kuusi–Mourrat, Section 8.2, Lemma 8.5 (AKM 19319-19360): the estimate of
`‖u^ε - w^ε‖_{H̲¹_par(I × U)}` by the residual
`‖(∂ₜ - ∇·a^ε∇)w^ε‖_{L̲²(I; H̲⁻¹(U))}`, and then by Lemma 8.4.

The proof in the book's order, with `z = u^ε - w^ε` (`parH1Sub`):

1. `z ∈ H¹_par,⊔(I × U)` (AKM 19327): `u^ε - u` by
   `isParabolicDirichletZero_sub_of_sub`, and `u - w^ε` by the statement
   `expansion_parabolicDirichletZero_statement`, proved in `Lemma85Boundary.lean`
   (`expansion_parabolicDirichletZero`: the expansion (8.14) carries the cutoff `η` of (8.15),
   which vanishes near the parabolic boundary);
2. the residual of `w^ε` through an `L²` representative `F`,
   `∂ₜw^ε = ∇·(a^ε∇w^ε + F)` with `‖F‖_{L̲²} ≤ C ‖(∂ₜ - ∇·a^ε∇)w^ε‖`
   (`parabolicResidualNorm_l2Representative`), so that `∂ₜz = ∇·(a^ε∇z - F)`
   (`isParabolicFluxSolution_parH1Sub_sub`);
3. the energy chain (AKM 19330-19340), `lemma85_energy_le`:
   `‖∇z‖² ≤ ⨍ ∇z · a^ε∇z ≤ ⨍ F · ∇z ≤ ‖F‖ ‖∇z‖ ≤ ‖F‖ ‖z‖_{L²(I; H¹(U))}`;
4. the Poincaré inequality (AKM 19342-19344), `lemma85_poincare_step`;
5. the time derivative (AKM 19346-19351), `lemma85_time_derivative_le`:
   `‖∂ₜz‖ ≤ ‖a^ε∇z - F‖_{L̲²} ≤ ‖a^ε∇z‖_{L̲²} + ‖F‖_{L̲²}`;
6. the combination (AKM 19353-19356), `exists_parH1Norm_sub_le_residual`, and the
   appeal to Lemma 8.4 (AKM 19360), `lemma_8_5_of_inputs`.

Form of item 3, the printed step 4 (ruling q25h, coord-check ra61 item 2): the pairing
`⨍ z (∂ₜ - ∇·a^ε∇)w^ε` of AKM 19337 is the pairing `⨍ F · ∇z` with the `L²`
representative of the residual; the printed Poincaré step (AKM 19342) is kept as its own
step.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The membership `u - w^ε ∈ H¹_par,⊔(I × U)` -/

/-- **The expansion agrees with `u` near the parabolic boundary** (AKM 19327, the
membership `u^ε - w^ε ∈ H¹_par,⊔(I × U)`, for the part `u - w^ε`). With the data of
`lemma_8_5_statement`, `w ∈ H¹_par(I × U)` equal almost everywhere to the two-scale
expansion (8.14) of `u` with the cutoff `η` of (8.15): then `u - w ∈ H¹_par,⊔(I × U)`. The
print asserts it; `η` vanishes on the points of `U × I` within `r` of `∂U` or with
`t ≤ t₀ + r²` (`isParabolicDirichletZero_sub_of_ae_eq_zero_off_compact`). Proved in
`Lemma85Boundary.lean` (`expansion_parabolicDirichletZero`). -/
def expansion_parabolicDirichletZero_statement : Prop :=
  ∀ d : ℕ, 2 ≤ d →
  ∀ U : Set (Vec d), IsLipschitzDomain U → U ⊆ triadicCube d 0 →
  ∀ t₀ t₁ : ℝ, -(1 / 2) ≤ t₀ → t₀ < t₁ → t₁ ≤ 0 → ∀ K : ℝ, 0 < K →
  ∀ φ : Vec d → Vec d → ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ r : ℝ, ε ≤ r → r < 1 →
  ∀ η : Vec d × ℝ → ℝ, IsCauchyDirichletCutoff U t₀ t₁ r K η →
  ∀ u w : PDE.ParH1Function U (Ioo t₀ t₁),
    (∀ᵐ z ∂(volume.restrict (U ×ˢ Ioo t₀ t₁)),
      w.toFun z = parabolicTwoScaleExpansion ε η u.toFun u.grad φ z) →
    IsParabolicDirichletZero U t₀ t₁ (fun z => u.toFun z - w.toFun z)
      (fun z => u.grad z - w.grad z)

/-! ## Measurability of `a(·/ε)` on `U × I` -/

private theorem restrict_prod_l85 (U : Set (Vec d)) (t₀ t₁ : ℝ) :
    volume.restrict (U ×ˢ Ioo t₀ t₁) =
      (volume.restrict U).prod (volume.restrict (Ioo t₀ t₁)) := by
  rw [Measure.volume_eq_prod, Measure.prod_restrict]

/-- `f(x)` is integrable on `U × I` for `f ∈ L¹_loc(ℝ^d)` and `U` bounded. -/
private theorem integrableOn_fst_l85 {U : Set (Vec d)} (hUb : Bornology.IsBounded U)
    (t₀ t₁ : ℝ) {f : Vec d → ℝ} (hf : LocallyIntegrable f volume) :
    IntegrableOn (fun z : Vec d × ℝ => f z.1) (U ×ˢ Ioo t₀ t₁) := by
  have hfU : IntegrableOn f U :=
    (hf.integrableOn_isCompact hUb.isCompact_closure).mono_set subset_closure
  have : IsFiniteMeasure (volume.restrict (Ioo t₀ t₁)) :=
    isFiniteMeasure_restrict.mpr (by simp)
  show Integrable _ _
  rw [restrict_prod_l85]
  exact hfU.comp_fst _

/-- Composition with `x ↦ ε⁻¹ x` preserves local integrability on `ℝ^d`. -/
private theorem locallyIntegrable_comp_inv_smul_l85 {f : Vec d → ℝ}
    (hf : LocallyIntegrable f volume) {ε : ℝ} (hε : 0 < ε) :
    LocallyIntegrable (fun x => f (ε⁻¹ • x)) volume := by
  have h := LocallyIntegrableOn.comp_smul_preimage (inv_pos.2 hε)
    (hf.locallyIntegrableOn Set.univ)
  rw [← locallyIntegrableOn_univ]
  simpa using h

/-- The entries of `a(·/ε)` are measurable on `U × I`. -/
private theorem aestronglyMeasurable_entry_l85 {Λ : ℝ} (a : CoefficientField d Λ) {ε : ℝ}
    (hε : 0 < ε) {U : Set (Vec d)} (hUb : Bornology.IsBounded U) (t₀ t₁ : ℝ) (i j : Fin d) :
    AEStronglyMeasurable (fun z : Vec d × ℝ => a (ε⁻¹ • z.1) i j)
      (volume.restrict (U ×ˢ Ioo t₀ t₁)) :=
  (integrableOn_fst_l85 hUb t₀ t₁
    (locallyIntegrable_comp_inv_smul_l85 (a.locally_integrable i j) hε)).aestronglyMeasurable

/-! ## Elementary bounds -/

private theorem integrable_dot_l85 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → Vec d}
    (hf : ∀ i, MemLp (fun w => f w i) 2 μ) (hg : ∀ i, MemLp (fun w => g w i) 2 μ) :
    Integrable (fun w => dot (f w) (g w)) μ := by
  unfold dot
  exact integrable_finsetSum _ fun i _ => (hf i).integrable_mul (hg i)

private theorem dot_comm_l85 (x y : Vec d) : dot x y = dot y x := by
  unfold dot
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- `0 ≤ |x - t y|² = |x|² - 2 t x · y + t² |y|²`. -/
private theorem quadratic_nonneg_l85 (x y : Vec d) (t : ℝ) :
    0 ≤ euclideanSq x - 2 * t * dot x y + t ^ 2 * euclideanSq y := by
  have e : euclideanSq x - 2 * t * dot x y + t ^ 2 * euclideanSq y =
      ∑ i, (x i - t * y i) ^ 2 := by
    unfold euclideanSq dot
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

/-- A real `X` with `0 ≤ A - 2tX + t²B` for every `t` satisfies `X ≤ √A √B`. -/
private theorem le_sqrt_mul_sqrt_of_quadratic_l85 {A B X : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ t : ℝ, 0 ≤ A - 2 * t * X + t ^ 2 * B) : X ≤ Real.sqrt A * Real.sqrt B := by
  rcases le_or_gt X 0 with hX | hX
  · exact hX.trans (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hsq : X ^ 2 ≤ A * B := by
    rcases hB.eq_or_lt with hB0 | hBp
    · exfalso
      obtain ⟨s, hs⟩ : ∃ s : ℝ, 2 * s * X = A + 1 :=
        ⟨(A + 1) / (2 * X), by
          rw [show 2 * ((A + 1) / (2 * X)) * X = (A + 1) / (2 * X) * (2 * X) by ring]
          exact div_mul_cancel₀ _ (mul_pos two_pos hX).ne'⟩
      have h1 := h s
      rw [← hB0, mul_zero, add_zero, hs] at h1
      linarith
    · obtain ⟨y, hy⟩ : ∃ y : ℝ, y * B = X := ⟨X / B, div_mul_cancel₀ X hBp.ne'⟩
      have h1 := mul_nonneg hBp.le (h y)
      have e : B * (A - 2 * y * X + y ^ 2 * B) = A * B - X ^ 2 := by
        rw [← hy]
        ring
      rw [e] at h1
      linarith
  calc X = Real.sqrt (X ^ 2) := (Real.sqrt_sq hX.le).symm
    _ ≤ Real.sqrt (A * B) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt A * Real.sqrt B := Real.sqrt_mul hA B

/-- The absolute value version of `le_sqrt_mul_sqrt_of_quadratic_l85`. -/
private theorem abs_le_sqrt_mul_sqrt_of_quadratic_l85 {A B X : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ t : ℝ, 0 ≤ A - 2 * t * X + t ^ 2 * B) : |X| ≤ Real.sqrt A * Real.sqrt B := by
  refine abs_le.mpr ⟨?_, le_sqrt_mul_sqrt_of_quadratic_l85 hA hB h⟩
  have h' := le_sqrt_mul_sqrt_of_quadratic_l85 hA hB (X := -X) fun t =>
    (h (-t)).trans_eq (by ring)
  linarith

/-- `‖G‖_{L̲²(V)} = (|V|⁻¹ ∫_V |G|²)^{1/2}`. -/
theorem vectorRms_eq_sqrt_inv_mul_integral (V : Set (Vec d × ℝ)) (G : Vec d × ℝ → Vec d) :
    vectorRms volume V G = Real.sqrt ((volume.real V)⁻¹ * ∫ z in V, euclideanSq (G z)) := by
  unfold vectorRms
  rw [setAverage_eq, smul_eq_mul]

/-- **Cauchy–Schwarz for the normalized pairing**:
`|⨍_V F · g| ≤ ‖F‖_{L̲²(V)} ‖g‖_{L̲²(V)}` for square integrable fields. -/
theorem abs_inv_mul_integral_dot_le_vectorRms {V : Set (Vec d × ℝ)} {F g : Vec d × ℝ → Vec d}
    (hF : ∀ i, MemLp (fun z => F z i) 2 (volume.restrict V))
    (hg : ∀ i, MemLp (fun z => g z i) 2 (volume.restrict V)) :
    |(volume.real V)⁻¹ * ∫ z in V, dot (F z) (g z)| ≤
      vectorRms volume V F * vectorRms volume V g := by
  have hiF : Integrable (fun z => euclideanSq (F z)) (volume.restrict V) :=
    integrable_dot_l85 hF hF
  have hig : Integrable (fun z => euclideanSq (g z)) (volume.restrict V) :=
    integrable_dot_l85 hg hg
  have hiX : Integrable (fun z => dot (F z) (g z)) (volume.restrict V) := integrable_dot_l85 hF hg
  have hc : 0 ≤ (volume.real V)⁻¹ := inv_nonneg.mpr measureReal_nonneg
  have hq : ∀ t : ℝ, 0 ≤ ((volume.real V)⁻¹ * ∫ z in V, euclideanSq (F z)) -
      2 * t * ((volume.real V)⁻¹ * ∫ z in V, dot (F z) (g z)) +
      t ^ 2 * ((volume.real V)⁻¹ * ∫ z in V, euclideanSq (g z)) := by
    intro t
    have h0 : 0 ≤ ∫ z in V,
        (euclideanSq (F z) - 2 * t * dot (F z) (g z) + t ^ 2 * euclideanSq (g z)) :=
      integral_nonneg fun z => quadratic_nonneg_l85 (F z) (g z) t
    have i1 : Integrable (fun z => euclideanSq (F z) - 2 * t * dot (F z) (g z))
        (volume.restrict V) := hiF.sub (hiX.const_mul _)
    have i2 : Integrable (fun z => t ^ 2 * euclideanSq (g z)) (volume.restrict V) :=
      hig.const_mul _
    have i3 : Integrable (fun z => 2 * t * dot (F z) (g z)) (volume.restrict V) :=
      hiX.const_mul _
    rw [integral_add i1 i2, integral_sub hiF i3, integral_const_mul, integral_const_mul] at h0
    exact le_of_le_of_eq (mul_nonneg hc h0) (by ring)
  rw [vectorRms_eq_sqrt_inv_mul_integral, vectorRms_eq_sqrt_inv_mul_integral]
  exact abs_le_sqrt_mul_sqrt_of_quadratic_l85
    (mul_nonneg hc (integral_nonneg fun z => euclideanSq_nonneg _))
    (mul_nonneg hc (integral_nonneg fun z => euclideanSq_nonneg _)) hq

/-- **Minkowski's inequality in `L̲²(V)`**: `‖X - Y‖ ≤ ‖X‖ + ‖Y‖`. -/
theorem vectorRms_sub_le {V : Set (Vec d × ℝ)} {X Y : Vec d × ℝ → Vec d}
    (hX : ∀ i, MemLp (fun z => X z i) 2 (volume.restrict V))
    (hY : ∀ i, MemLp (fun z => Y z i) 2 (volume.restrict V)) :
    vectorRms volume V (fun z => X z - Y z) ≤ vectorRms volume V X + vectorRms volume V Y := by
  have hiX : Integrable (fun z => euclideanSq (X z)) (volume.restrict V) :=
    integrable_dot_l85 hX hX
  have hiY : Integrable (fun z => euclideanSq (Y z)) (volume.restrict V) :=
    integrable_dot_l85 hY hY
  have hiXY : Integrable (fun z => dot (X z) (Y z)) (volume.restrict V) := integrable_dot_l85 hX hY
  have hc : 0 ≤ (volume.real V)⁻¹ := inv_nonneg.mpr measureReal_nonneg
  have hpt : ∀ x y : Vec d,
      euclideanSq (x - y) = euclideanSq x - 2 * dot x y + euclideanSq y := by
    intro x y
    unfold euclideanSq dot
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring
  have i1 : Integrable (fun z => euclideanSq (X z) - 2 * dot (X z) (Y z)) (volume.restrict V) :=
    hiX.sub (hiXY.const_mul 2)
  have i2 : Integrable (fun z => 2 * dot (X z) (Y z)) (volume.restrict V) := hiXY.const_mul 2
  have hsplit : ∫ z in V, euclideanSq (X z - Y z) = (∫ z in V, euclideanSq (X z)) -
      2 * (∫ z in V, dot (X z) (Y z)) + ∫ z in V, euclideanSq (Y z) := by
    rw [integral_congr_ae (Eventually.of_forall fun z => hpt (X z) (Y z)), integral_add i1 hiY,
      integral_sub hiX i2, integral_const_mul]
  have hcs := (neg_le_abs _).trans (abs_inv_mul_integral_dot_le_vectorRms hX hY)
  have ha2 : vectorRms volume V X ^ 2 = (volume.real V)⁻¹ * ∫ z in V, euclideanSq (X z) := by
    rw [vectorRms_eq_sqrt_inv_mul_integral,
      Real.sq_sqrt (mul_nonneg hc (integral_nonneg fun z => euclideanSq_nonneg _))]
  have hb2 : vectorRms volume V Y ^ 2 = (volume.real V)⁻¹ * ∫ z in V, euclideanSq (Y z) := by
    rw [vectorRms_eq_sqrt_inv_mul_integral,
      Real.sq_sqrt (mul_nonneg hc (integral_nonneg fun z => euclideanSq_nonneg _))]
  have ha : 0 ≤ vectorRms volume V X := Real.sqrt_nonneg _
  have hb : 0 ≤ vectorRms volume V Y := Real.sqrt_nonneg _
  rw [vectorRms_eq_sqrt_inv_mul_integral (G := fun z => X z - Y z)]
  calc Real.sqrt ((volume.real V)⁻¹ * ∫ z in V, euclideanSq (X z - Y z))
      ≤ Real.sqrt ((vectorRms volume V X + vectorRms volume V Y) ^ 2) := by
        refine Real.sqrt_le_sqrt ?_
        rw [hsplit]
        nlinarith [hcs, ha2, hb2]
    _ = vectorRms volume V X + vectorRms volume V Y := Real.sqrt_sq (add_nonneg ha hb)

/-- `|Aξ|² ≤ (d Λ)² |ξ|²` when the entries of `A` are bounded by `Λ`. -/
private theorem euclideanSq_mulVec_le_l85 {A : Mat d} {Λ : ℝ} (hA : ∀ i j, |A i j| ≤ Λ)
    (ξ : Vec d) : euclideanSq (A.mulVec ξ) ≤ (d * Λ) ^ 2 * euclideanSq ξ := by
  have hξ : ∑ j, ξ j ^ 2 = euclideanSq ξ := by simp only [euclideanSq, dot, sq]
  have hrow : ∀ i, (A.mulVec ξ i) ^ 2 ≤ (d * Λ ^ 2) * euclideanSq ξ := by
    intro i
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => A i j) ξ
    have hA2 : ∑ j, A i j ^ 2 ≤ d * Λ ^ 2 := by
      calc ∑ j, A i j ^ 2 ≤ ∑ _j : Fin d, Λ ^ 2 := Finset.sum_le_sum fun j _ => by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hA i j) 2
        _ = d * Λ ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc (A.mulVec ξ i) ^ 2 = (∑ j, A i j * ξ j) ^ 2 := by
          simp only [Matrix.mulVec, dotProduct]
      _ ≤ (∑ j, A i j ^ 2) * ∑ j, ξ j ^ 2 := h
      _ ≤ (d * Λ ^ 2) * euclideanSq ξ := by
          rw [hξ]
          exact mul_le_mul_of_nonneg_right hA2 (euclideanSq_nonneg ξ)
  calc euclideanSq (A.mulVec ξ) = ∑ i, (A.mulVec ξ i) ^ 2 := by
        simp only [euclideanSq, dot, sq]
    _ ≤ ∑ _i : Fin d, (d * Λ ^ 2) * euclideanSq ξ := Finset.sum_le_sum fun i _ => hrow i
    _ = (d * Λ) ^ 2 * euclideanSq ξ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- The components of `A∇v` are square integrable for `A` bounded and measurable and
`∇v ∈ L²`. -/
theorem memLp_mulVec_of_abs_le {μ : Measure (Vec d × ℝ)} {A : Vec d × ℝ → Mat d} {Λ : ℝ}
    (hAm : ∀ i j, AEStronglyMeasurable (fun q => A q i j) μ) (hA : ∀ q i j, |A q i j| ≤ Λ)
    {D : Vec d × ℝ → Vec d} (hD : ∀ j, MemLp (fun q => D q j) 2 μ) (i : Fin d) :
    MemLp (fun q => (A q).mulVec (D q) i) 2 μ := by
  have h : MemLp (fun q => ∑ j, A q i j * D q j) 2 μ :=
    memLp_finsetSum (f := fun j q => A q i j * D q j) Finset.univ fun j _ =>
      (hD j).of_le_mul ((hAm i j).mul (hD j).aestronglyMeasurable)
        (Eventually.of_forall fun q => by
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (hA q i j) (abs_nonneg _))
  exact h

/-- `‖A∇v‖_{L̲²(V)} ≤ d Λ ‖∇v‖_{L̲²(V)}` when the entries of `A` are bounded by `Λ ≥ 0`. -/
theorem vectorRms_mulVec_le {V : Set (Vec d × ℝ)} {A : Vec d × ℝ → Mat d} {Λ : ℝ}
    (hΛ : 0 ≤ Λ) (hA : ∀ q i j, |A q i j| ≤ Λ) {D : Vec d × ℝ → Vec d}
    (hD : ∀ j, MemLp (fun q => D q j) 2 (volume.restrict V))
    (hAD : ∀ i, MemLp (fun q => (A q).mulVec (D q) i) 2 (volume.restrict V)) :
    vectorRms volume V (fun q => (A q).mulVec (D q)) ≤ d * Λ * vectorRms volume V D := by
  have hc : 0 ≤ (volume.real V)⁻¹ := inv_nonneg.mpr measureReal_nonneg
  have i1 : Integrable (fun q => euclideanSq ((A q).mulVec (D q))) (volume.restrict V) :=
    integrable_dot_l85 hAD hAD
  have i2 : Integrable (fun q => euclideanSq (D q)) (volume.restrict V) :=
    integrable_dot_l85 hD hD
  have hm : ∫ q in V, euclideanSq ((A q).mulVec (D q)) ≤
      ∫ q in V, (d * Λ) ^ 2 * euclideanSq (D q) :=
    integral_mono i1 (i2.const_mul _) fun q => euclideanSq_mulVec_le_l85 (hA q) (D q)
  rw [integral_const_mul] at hm
  rw [vectorRms_eq_sqrt_inv_mul_integral, vectorRms_eq_sqrt_inv_mul_integral]
  calc Real.sqrt ((volume.real V)⁻¹ * ∫ q in V, euclideanSq ((A q).mulVec (D q)))
      ≤ Real.sqrt ((d * Λ) ^ 2 * ((volume.real V)⁻¹ * ∫ q in V, euclideanSq (D q))) := by
        refine Real.sqrt_le_sqrt ?_
        calc (volume.real V)⁻¹ * ∫ q in V, euclideanSq ((A q).mulVec (D q))
            ≤ (volume.real V)⁻¹ * ((d * Λ) ^ 2 * ∫ q in V, euclideanSq (D q)) :=
              mul_le_mul_of_nonneg_left hm hc
          _ = (d * Λ) ^ 2 * ((volume.real V)⁻¹ * ∫ q in V, euclideanSq (D q)) := by ring
    _ = d * Λ * Real.sqrt ((volume.real V)⁻¹ * ∫ q in V, euclideanSq (D q)) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg d) hΛ)]

/-- The space-time `L²` norm of `|G|` is `‖G‖_{L̲²(V)}`. -/
theorem spaceTimeMeanLpNorm_two_euclideanNorm_eq {V : Set (Vec d × ℝ)} (hV0 : volume V ≠ 0)
    {G : Vec d × ℝ → Vec d} (hG : ∀ i, MemLp (fun z => G z i) 2 (volume.restrict V)) :
    spaceTimeMeanLpNorm V 2 (fun z => euclideanNorm (G z)) =
      ENNReal.ofReal (vectorRms volume V G) := by
  have hint : Integrable (fun z => euclideanSq (G z)) (volume.restrict V) :=
    integrable_dot_l85 hG hG
  have hm : AEStronglyMeasurable (fun z => euclideanNorm (G z)) (volume.restrict V) :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hint.aestronglyMeasurable
  have hsq : ∀ z, euclideanNorm (G z) ^ 2 = euclideanSq (G z) := fun z =>
    Real.sq_sqrt (euclideanSq_nonneg _)
  have hL : MemLp (fun z => euclideanNorm (G z)) 2 (volume.restrict V) :=
    (memLp_two_iff_integrable_sq hm).mpr
      (hint.congr (Eventually.of_forall fun z => (hsq z).symm))
  have hL' : MemLp (fun z => euclideanNorm (G z)) 2 ((volume V)⁻¹ • volume.restrict V) :=
    hL.smul_measure (ENNReal.inv_ne_top.mpr hV0)
  have hI : ∫ z in V, ‖euclideanNorm (G z)‖ ^ (2 : ℝ) = ∫ z in V, euclideanSq (G z) := by
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    have h0 : 0 ≤ euclideanNorm (G z) := Real.sqrt_nonneg _
    show ‖euclideanNorm (G z)‖ ^ (2 : ℝ) = euclideanSq (G z)
    rw [Real.norm_of_nonneg h0, Real.rpow_two, hsq z]
  unfold spaceTimeMeanLpNorm
  rw [hL'.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top, integral_smul_measure,
    ENNReal.toReal_inv, ← measureReal_def, vectorRms_eq_sqrt_inv_mul_integral, smul_eq_mul]
  simp only [ENNReal.toReal_ofNat]
  rw [hI, Real.sqrt_eq_rpow, one_div]

/-! ## Item 2 of the proof: the equation of `z = u^ε - w^ε` -/

/-- **The equation of `z = u - w`.** If `∂ₜu = ∇·(A∇u)` and `∂ₜw = ∇·(A∇w + F)` weakly in
`I × U`, then `∂ₜz = ∇·(A∇z - F)` for `z = u - w` (`parH1Sub`): the difference of the two weak
identities. -/
theorem isParabolicFluxSolution_parH1Sub_sub {U : Set (Vec d)} {I : Set ℝ}
    (u w : PDE.ParH1Function U I) {A : Vec d × ℝ → Mat d} {F : Vec d × ℝ → Vec d}
    (hu : IsParabolicFluxSolution U I u (fun q => (A q).mulVec (u.grad q)))
    (hw : HasTimeDerivativeDivergence U I w.toFun (fun q => (A q).mulVec (w.grad q) + F q)) :
    IsParabolicFluxSolution U I (parH1Sub u w)
      (fun q => (A q).mulVec ((parH1Sub u w).grad q) - F q) := by
  intro φ
  obtain ⟨h1, h2⟩ := hu φ
  obtain ⟨h3, h4⟩ := hw φ
  have hpt : ∀ q, -((parH1Sub u w).toFun q * PDE.parTimeDeriv φ.toFun q) +
        dot ((A q).mulVec ((parH1Sub u w).grad q) - F q) (PDE.parSpaceGrad φ.toFun q) =
      (-(u.toFun q * PDE.parTimeDeriv φ.toFun q) +
          dot ((A q).mulVec (u.grad q)) (PDE.parSpaceGrad φ.toFun q)) -
        (-(w.toFun q * PDE.parTimeDeriv φ.toFun q) +
          dot ((A q).mulVec (w.grad q) + F q) (PDE.parSpaceGrad φ.toFun q)) := by
    intro q
    rw [parH1Sub_toFun, parH1Sub_grad]
    simp only [Matrix.mulVec_sub, dot, Pi.sub_apply, Pi.add_apply, sub_mul, add_mul,
      Finset.sum_sub_distrib, Finset.sum_add_distrib]
    ring
  have h5 := integral_sub h1 h3
  rw [h2, h4, sub_zero] at h5
  exact ⟨Integrable.congr (Integrable.sub h1 h3) (Eventually.of_forall fun q => (hpt q).symm),
    (integral_congr_ae (Eventually.of_forall hpt)).trans h5⟩

/-! ## Items 3-4 of the proof: the energy chain -/

/-- FORM (checked lc-chk3, q25h): step 4 (AKM 19336-19340); the book pairs `z` with the residual
by the canonical pairing of `L²(I; H¹₀(U))` and `L²(I; H⁻¹(U))` (AKM 18802-18806); the library
gives the residual through fields, so the pairing is `⨍ F · ∇z` with the `L²` representative of
`parabolicResidualNorm_l2Representative`, `‖F‖ ≤ C ‖(∂ₜ - ∇·a^ε∇)w^ε‖`.

**The energy chain of the proof of Lemma 8.5** (AKM 19330-19340). For
`z ∈ H¹_par,⊔(I × U)` with `∂ₜz = ∇·(a^ε∇z - F)` weakly (item 2), `F, a^ε∇z ∈ L²`:
`‖∇z‖² ≤ ⨍ ∇z · a^ε∇z ≤ ⨍ F · ∇z ≤ ‖F‖ ‖∇z‖ ≤ ‖F‖ (‖z‖ + ‖∇z‖)` in `L̲²(U × I)`.
The first step is the ellipticity `|ξ|² ≤ ξ · aξ`; the second is
`⨍ z (∂ₜ - ∇·a^ε∇)z ≥ ⨍ ∇z · a^ε∇z`, that is `∫_I ⟨∂ₜz, z⟩ ≥ 0`
(`integral_euclideanSq_grad_le_of_flux_pairing_nonpos`, filled gap there); the pairing
`⨍ z (∂ₜ - ∇·a^ε∇)w^ε` of AKM 19337 is `⨍ F · ∇z` (the representative of item 2), and
the bound by `‖z‖_{L²(I; H¹(U))} ‖(∂ₜ - ∇·a^ε∇)w^ε‖` of AKM 19340 is Cauchy–Schwarz
(`abs_inv_mul_integral_dot_le_vectorRms`). -/
theorem lemma85_energy_le {Λ : ℝ} (a : CoefficientField d Λ) {ε : ℝ} {U : Set (Vec d)}
    (hU : IsOpen U) {t₀ t₁ : ℝ} (ht : t₀ < t₁) (z : PDE.ParH1Function U (Ioo t₀ t₁))
    {F : Vec d × ℝ → Vec d}
    (hF : ∀ i, MemLp (fun q => F q i) 2 (volume.restrict (U ×ˢ Ioo t₀ t₁)))
    (hAz : ∀ i, MemLp (fun q => (a (ε⁻¹ • q.1)).mulVec (z.grad q) i) 2
      (volume.restrict (U ×ˢ Ioo t₀ t₁)))
    (hz : IsParabolicDirichletZero U t₀ t₁ z.toFun z.grad)
    (heq : IsParabolicFluxSolution U (Ioo t₀ t₁) z
      (fun q => (a (ε⁻¹ • q.1)).mulVec (z.grad q) - F q)) :
    vectorRms volume (U ×ˢ Ioo t₀ t₁) z.grad ^ 2 ≤
      vectorRms volume (U ×ˢ Ioo t₀ t₁) F *
        (scalarRms volume (U ×ˢ Ioo t₀ t₁) z.toFun +
          vectorRms volume (U ×ˢ Ioo t₀ t₁) z.grad) := by
  have hG : ∀ i, MemLp (fun q => ((a (ε⁻¹ • q.1)).mulVec (z.grad q) - F q) i) 2
      (volume.restrict (U ×ˢ Ioo t₀ t₁)) := fun i => (hAz i).sub (hF i)
  have hFn : ∀ i, MemLp (fun q => (-F q) i) 2 (volume.restrict (U ×ˢ Ioo t₀ t₁)) :=
    fun i => (hF i).neg
  have hell : ∀ᵐ q ∂(volume.restrict (U ×ˢ Ioo t₀ t₁)), euclideanSq (z.grad q) ≤
      dot (((a (ε⁻¹ • q.1)).mulVec (z.grad q) - F q) - -F q) (z.grad q) := by
    refine Eventually.of_forall fun q => ?_
    rw [sub_neg_eq_add, sub_add_cancel, dot_comm_l85]
    exact (a.elliptic (ε⁻¹ • q.1) (z.grad q)).1
  have h1 := integral_euclideanSq_grad_le_of_flux_pairing_nonpos hU ht z hG hFn hz heq hell
  have hneg : -∫ q in U ×ˢ Ioo t₀ t₁, dot (-F q) (z.grad q) =
      ∫ q in U ×ˢ Ioo t₀ t₁, dot (F q) (z.grad q) := by
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    show -dot (-F q) (z.grad q) = dot (F q) (z.grad q)
    simp only [dot, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, neg_neg]
  have hc : 0 ≤ (volume.real (U ×ˢ Ioo t₀ t₁))⁻¹ := inv_nonneg.mpr measureReal_nonneg
  have hcs := (le_abs_self _).trans (abs_inv_mul_integral_dot_le_vectorRms hF z.gradMemL2)
  have hN2 : vectorRms volume (U ×ˢ Ioo t₀ t₁) z.grad ^ 2 =
      (volume.real (U ×ˢ Ioo t₀ t₁))⁻¹ * ∫ q in U ×ˢ Ioo t₀ t₁, euclideanSq (z.grad q) := by
    rw [vectorRms_eq_sqrt_inv_mul_integral,
      Real.sq_sqrt (mul_nonneg hc (integral_nonneg fun q => euclideanSq_nonneg _))]
  have hS : 0 ≤ scalarRms volume (U ×ˢ Ioo t₀ t₁) z.toFun := Real.sqrt_nonneg _
  have hF0 : 0 ≤ vectorRms volume (U ×ˢ Ioo t₀ t₁) F := Real.sqrt_nonneg _
  calc vectorRms volume (U ×ˢ Ioo t₀ t₁) z.grad ^ 2
      = (volume.real (U ×ˢ Ioo t₀ t₁))⁻¹ *
          ∫ q in U ×ˢ Ioo t₀ t₁, euclideanSq (z.grad q) := hN2
    _ ≤ (volume.real (U ×ˢ Ioo t₀ t₁))⁻¹ * ∫ q in U ×ˢ Ioo t₀ t₁, dot (F q) (z.grad q) :=
        mul_le_mul_of_nonneg_left (h1.trans (le_of_eq hneg)) hc
    _ ≤ vectorRms volume (U ×ˢ Ioo t₀ t₁) F * vectorRms volume (U ×ˢ Ioo t₀ t₁) z.grad := hcs
    _ ≤ vectorRms volume (U ×ˢ Ioo t₀ t₁) F *
          (scalarRms volume (U ×ˢ Ioo t₀ t₁) z.toFun +
            vectorRms volume (U ×ˢ Ioo t₀ t₁) z.grad) :=
        mul_le_mul_of_nonneg_left (by linarith) hF0

/-- **The Poincaré step** (AKM 19342-19344). From the energy chain
`‖∇z‖² ≤ ‖F‖ (‖z‖ + ‖∇z‖)` and the Poincaré inequality `‖z‖ ≤ C_P ‖∇z‖`
(`exists_scalarRms_le_of_isParabolicDirichletZero`):
`‖∇z‖ ≤ (C_P + 1) ‖F‖` and `‖z‖ + ‖∇z‖ ≤ (C_P + 1)² ‖F‖`. -/
theorem lemma85_poincare_step {S N Fn CP : ℝ} (hN : 0 ≤ N) (hFn : 0 ≤ Fn) (hCP : 0 ≤ CP)
    (hE : N ^ 2 ≤ Fn * (S + N)) (hP : S ≤ CP * N) :
    N ≤ (CP + 1) * Fn ∧ S + N ≤ (CP + 1) ^ 2 * Fn := by
  have h1 : N ^ 2 ≤ (CP + 1) * Fn * N := by
    have := mul_le_mul_of_nonneg_left hP hFn
    nlinarith
  have h2 : N ≤ (CP + 1) * Fn := by
    rcases hN.eq_or_lt with h | h
    · rw [← h]
      exact mul_nonneg (by linarith) hFn
    · nlinarith
  refine ⟨h2, ?_⟩
  calc S + N ≤ (CP + 1) * N := by linarith
    _ ≤ (CP + 1) * ((CP + 1) * Fn) := mul_le_mul_of_nonneg_left h2 (by linarith)
    _ = (CP + 1) ^ 2 * Fn := by ring

/-! ## Item 5 of the proof: the time derivative -/

/-- ROUTE DEVIATION (rework pending, lc-chk3 coord-check-ra63 item 2): step 6 (AKM 19346-19351)
splits `‖(∂ₜ - ∇·a^ε∇)z‖ + ‖∇·a^ε∇z‖` in `L²(I; H⁻¹(U))` (the triangle inequality of the residual
norm and `res(z) = -res(w^ε)`) replaced by `H̲⁻¹ ≤ L̲²` on the admissible field `a^ε∇z - F` with
the `L²` representative `F`, then Minkowski in `L̲²` (a factor `C_rep` on the first term); the
printed step is correct (to do: `parabolicResidualNorm_add_le`).

**The time derivative** (AKM 19346-19351). If `∂ₜz = ∇·(X - F)` weakly in `I × U`
with `X, F ∈ L²`, then `‖∂ₜz‖_{L̲²(I; H̲⁻¹(U))} ≤ ‖X‖_{L̲²} + ‖F‖_{L̲²}`: the field
`X - F` is admissible (`parabolicResidualNorm_le`), at almost every time its `H̲⁻¹(U)`
norm is at most its `L̲²(U)` norm (`negativeSobolevOneNorm_two_zero_le`), and Minkowski's
inequality splits the two terms of the print, `‖(∂ₜ - ∇·a^ε∇)z‖ + ‖∇·a^ε∇z‖` (with
`X = a^ε∇z` and `F` the representative). -/
theorem lemma85_time_derivative_le {U : Set (Vec d)} (hU0 : volume U ≠ 0) (hUt : volume U ≠ ⊤)
    {t₀ t₁ : ℝ} (ht : t₀ < t₁) (z : PDE.ParH1Function U (Ioo t₀ t₁)) {X F : Vec d × ℝ → Vec d}
    (hX : ∀ i, MemLp (fun q => X q i) 2 (volume.restrict (U ×ˢ Ioo t₀ t₁)))
    (hF : ∀ i, MemLp (fun q => F q i) 2 (volume.restrict (U ×ˢ Ioo t₀ t₁)))
    (heq : IsParabolicFluxSolution U (Ioo t₀ t₁) z (fun q => X q - F q)) :
    parabolicResidualNorm U (Ioo t₀ t₁) z.toFun 0 ≤
      ENNReal.ofReal (vectorRms volume (U ×ˢ Ioo t₀ t₁) X +
        vectorRms volume (U ×ˢ Ioo t₀ t₁) F) := by
  have hVeq : volume (U ×ˢ Ioo t₀ t₁) = volume U * volume (Ioo t₀ t₁) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
  have hI0 : volume (Ioo t₀ t₁) ≠ 0 := by
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.2 (sub_pos.2 ht)).ne'
  have hV0 : volume (U ×ˢ Ioo t₀ t₁) ≠ 0 := by
    rw [hVeq]
    exact mul_ne_zero hU0 hI0
  have hG : ∀ i, MemLp (fun q => (X q - F q) i) 2 (volume.restrict (U ×ˢ Ioo t₀ t₁)) :=
    fun i => (hX i).sub (hF i)
  have hdiv : HasTimeDerivativeDivergence U (Ioo t₀ t₁) z.toFun
      (fun q => (0 : Vec d × ℝ → Vec d) q + (X q - F q)) := by
    have e : (fun q => (0 : Vec d × ℝ → Vec d) q + (X q - F q)) = fun q => X q - F q := by
      funext q
      simp
    rw [e]
    exact heq
  have hslice : ∀ᵐ t ∂(volume.restrict (Ioo t₀ t₁)),
      ∀ i, MemLp (fun x => (X (x, t) - F (x, t)) i) 2 (volume.restrict U) := by
    rw [ae_all_iff]
    intro i
    exact ae_memLp_parSlice_of_memLp (hG i)
  have hint : Integrable (fun q => euclideanSq (X q - F q))
      (volume.restrict (U ×ˢ Ioo t₀ t₁)) := integrable_dot_l85 hG hG
  have hm : AEStronglyMeasurable (fun q => euclideanNorm (X q - F q))
      (volume.restrict (U ×ˢ Ioo t₀ t₁)) :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hint.aestronglyMeasurable
  calc parabolicResidualNorm U (Ioo t₀ t₁) z.toFun 0
      ≤ timeNegativeSobolevNorm (Ioo t₀ t₁) U (fun q => X q - F q) :=
        parabolicResidualNorm_le hdiv
    _ ≤ timeMeanL2 (Ioo t₀ t₁)
          (fun t => PDE.eLpMeanNormOn U 2 (fun x => euclideanNorm (X (x, t) - F (x, t)))) := by
        rw [timeNegativeSobolevNorm_eq_timeMeanL2]
        refine timeMeanL2_mono_ae ?_
        filter_upwards [hslice] with t ht
        exact negativeSobolevOneNorm_two_zero_le hU0 ht
    _ = spaceTimeMeanLpNorm (U ×ˢ Ioo t₀ t₁) 2 (fun q => euclideanNorm (X q - F q)) :=
        (timeMeanL2_eLpMeanNormOn_eq hU0 hUt hm).2
    _ = ENNReal.ofReal (vectorRms volume (U ×ˢ Ioo t₀ t₁) (fun q => X q - F q)) :=
        spaceTimeMeanLpNorm_two_euclideanNorm_eq hV0 hG
    _ ≤ ENNReal.ofReal (vectorRms volume (U ×ˢ Ioo t₀ t₁) X +
          vectorRms volume (U ×ˢ Ioo t₀ t₁) F) :=
        ENNReal.ofReal_le_ofReal (vectorRms_sub_le hX hF)

/-! ## Item 6 of the proof: the combination -/

/-- **The estimate of `u^ε - w^ε` by the residual** (AKM 19327-19356). For an open
bounded `U` of positive measure there is `C(U, d, Λ)` such that for `u^ε` solving
`∂ₜu^ε - ∇·a(·/ε)∇u^ε = 0` weakly and `w ∈ H¹_par(I × U)` with
`u^ε - w ∈ H¹_par,⊔(I × U)`,
`‖u^ε - w‖_{H̲¹_par(I × U)} ≤ C ‖(∂ₜ - ∇·a(·/ε)∇)w‖_{L̲²(I; H̲⁻¹(U))}`.

The steps: the representative `F` of the residual
(`parabolicResidualNorm_l2Representative`, `‖F‖ ≤ C_rep ‖(∂ₜ - ∇·a^ε∇)w‖`), the
equation of `z = u^ε - w`, the energy chain, the Poincaré step, the time derivative with
`‖a^ε∇z‖ ≤ d Λ ‖∇z‖` (`vectorRms_mulVec_le`), and the sum
`‖z‖ + ‖∇z‖ + ‖∂ₜz‖ ≤ ((C_P + 1)² + d Λ (C_P + 1) + 1) ‖F‖`. The constant is
`C = ((C_P + 1)² + d Λ₊ (C_P + 1) + 1) C_rep`. -/
theorem exists_parH1Norm_sub_le_residual {Λ : ℝ} (hd : 0 < d) {U : Set (Vec d)} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (hU0 : volume U ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (ε : ℝ), 0 < ε → ∀ t₀ t₁ : ℝ, t₀ < t₁ →
    ∀ uε w : PDE.ParH1Function U (Ioo t₀ t₁),
    IsParabolicDirichletZero U t₀ t₁ (fun z => uε.toFun z - w.toFun z)
      (fun z => uε.grad z - w.grad z) →
    IsParabolicFluxSolution U (Ioo t₀ t₁) uε (fun z => (a (ε⁻¹ • z.1)).mulVec (uε.grad z)) →
      parH1Norm U (Ioo t₀ t₁) (fun z => uε.toFun z - w.toFun z)
          (fun z => uε.grad z - w.grad z) ≤
        ENNReal.ofReal C *
          parabolicResidualNorm U (Ioo t₀ t₁) w.toFun
            (fun z => (a (ε⁻¹ • z.1)).mulVec (w.grad z)) := by
  have : NeZero d := ⟨hd.ne'⟩
  have hUt : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  obtain ⟨Crep, hCrep, hrep⟩ := parabolicResidualNorm_l2Representative d U hU hUb
  obtain ⟨CP, hCP, hP⟩ := exists_scalarRms_le_of_isParabolicDirichletZero hUb
  obtain ⟨Λ', hΛ'0, hΛΛ'⟩ : ∃ Λ' : ℝ, 0 ≤ Λ' ∧ Λ ≤ Λ' :=
    ⟨max Λ 0, le_max_right _ _, le_max_left _ _⟩
  have hd0' : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hdΛ : 0 ≤ (d : ℝ) * Λ' := mul_nonneg hd0' hΛ'0
  have hK : 0 < (CP + 1) ^ 2 + d * Λ' * (CP + 1) + 1 := by
    have := mul_nonneg hdΛ (by linarith : (0 : ℝ) ≤ CP + 1)
    nlinarith [sq_nonneg (CP + 1)]
  have hC : 0 < ((CP + 1) ^ 2 + d * Λ' * (CP + 1) + 1) * Crep := mul_pos hK hCrep
  refine ⟨((CP + 1) ^ 2 + d * Λ' * (CP + 1) + 1) * Crep, hC, ?_⟩
  intro a ε hε t₀ t₁ ht uε w hz huε
  by_cases hRt : parabolicResidualNorm U (Ioo t₀ t₁) w.toFun
      (fun z => (a (ε⁻¹ • z.1)).mulVec (w.grad z)) = ⊤
  · rw [hRt, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC).ne']
    exact le_top
  have hΛa : ∀ q : Vec d × ℝ, ∀ i j, |a (ε⁻¹ • q.1) i j| ≤ Λ' := fun q i j =>
    (abs_coefficient_entry_le a _ i j).trans hΛΛ'
  have hAm : ∀ i j, AEStronglyMeasurable (fun q : Vec d × ℝ => a (ε⁻¹ • q.1) i j)
      (volume.restrict (U ×ˢ Ioo t₀ t₁)) := fun i j =>
    aestronglyMeasurable_entry_l85 a hε hUb t₀ t₁ i j
  -- the representative of the residual of `w`
  obtain ⟨F, hF, hwF, hFR⟩ := hrep t₀ t₁ ht w.toFun
    (fun z => (a (ε⁻¹ • z.1)).mulVec (w.grad z)) w.memL2
    (fun i => memLp_mulVec_of_abs_le hAm hΛa w.gradMemL2 i) hRt
  -- item 2: the equation of `z = u^ε - w`
  set v := parH1Sub uε w with hv
  have hveq : IsParabolicFluxSolution U (Ioo t₀ t₁) v
      (fun q => (a (ε⁻¹ • q.1)).mulVec (v.grad q) - F q) :=
    isParabolicFluxSolution_parH1Sub_sub uε w huε hwF
  have hvD : IsParabolicDirichletZero U t₀ t₁ v.toFun v.grad := hz
  have hAv : ∀ i, MemLp (fun q => (a (ε⁻¹ • q.1)).mulVec (v.grad q) i) 2
      (volume.restrict (U ×ˢ Ioo t₀ t₁)) := fun i =>
    memLp_mulVec_of_abs_le hAm hΛa v.gradMemL2 i
  -- items 3-4: the energy chain and the Poincaré step
  have hE := lemma85_energy_le a hU ht v hF hAv hvD hveq
  have hPv := hP t₀ t₁ v.toFun v.grad hvD v.gradMemL2
  have hS0 : 0 ≤ scalarRms volume (U ×ˢ Ioo t₀ t₁) v.toFun := Real.sqrt_nonneg _
  have hN0 : 0 ≤ vectorRms volume (U ×ˢ Ioo t₀ t₁) v.grad := Real.sqrt_nonneg _
  have hF0 : 0 ≤ vectorRms volume (U ×ˢ Ioo t₀ t₁) F := Real.sqrt_nonneg _
  obtain ⟨hN, hSN⟩ := lemma85_poincare_step hN0 hF0 hCP hE hPv
  -- item 5: the time derivative
  have hT := lemma85_time_derivative_le hU0 hUt ht v hAv hF hveq
  have hAN := vectorRms_mulVec_le (V := U ×ˢ Ioo t₀ t₁) hΛ'0 hΛa v.gradMemL2 hAv
  -- item 6: the combination
  have hX0 : 0 ≤ vectorRms volume (U ×ˢ Ioo t₀ t₁)
      (fun q => (a (ε⁻¹ • q.1)).mulVec (v.grad q)) := Real.sqrt_nonneg _
  have hreal : scalarRms volume (U ×ˢ Ioo t₀ t₁) v.toFun +
      vectorRms volume (U ×ˢ Ioo t₀ t₁) v.grad +
      (vectorRms volume (U ×ˢ Ioo t₀ t₁) (fun q => (a (ε⁻¹ • q.1)).mulVec (v.grad q)) +
        vectorRms volume (U ×ˢ Ioo t₀ t₁) F) ≤
      ((CP + 1) ^ 2 + d * Λ' * (CP + 1) + 1) * vectorRms volume (U ×ˢ Ioo t₀ t₁) F := by
    have h1 := mul_le_mul_of_nonneg_left hN hdΛ
    linarith
  show parH1Norm U (Ioo t₀ t₁) v.toFun v.grad ≤ _
  unfold parH1Norm
  calc ENNReal.ofReal (scalarRms volume (U ×ˢ Ioo t₀ t₁) v.toFun) +
        ENNReal.ofReal (vectorRms volume (U ×ˢ Ioo t₀ t₁) v.grad) +
        parabolicResidualNorm U (Ioo t₀ t₁) v.toFun 0
      ≤ ENNReal.ofReal (scalarRms volume (U ×ˢ Ioo t₀ t₁) v.toFun) +
        ENNReal.ofReal (vectorRms volume (U ×ˢ Ioo t₀ t₁) v.grad) +
        ENNReal.ofReal
          (vectorRms volume (U ×ˢ Ioo t₀ t₁) (fun q => (a (ε⁻¹ • q.1)).mulVec (v.grad q)) +
            vectorRms volume (U ×ˢ Ioo t₀ t₁) F) := add_le_add le_rfl hT
    _ = ENNReal.ofReal (scalarRms volume (U ×ˢ Ioo t₀ t₁) v.toFun +
          vectorRms volume (U ×ˢ Ioo t₀ t₁) v.grad +
          (vectorRms volume (U ×ˢ Ioo t₀ t₁) (fun q => (a (ε⁻¹ • q.1)).mulVec (v.grad q)) +
            vectorRms volume (U ×ˢ Ioo t₀ t₁) F)) := by
        rw [ENNReal.ofReal_add (add_nonneg hS0 hN0) (add_nonneg hX0 hF0),
          ENNReal.ofReal_add hS0 hN0]
    _ ≤ ENNReal.ofReal (((CP + 1) ^ 2 + d * Λ' * (CP + 1) + 1) *
          vectorRms volume (U ×ˢ Ioo t₀ t₁) F) := ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal ((CP + 1) ^ 2 + d * Λ' * (CP + 1) + 1) *
          ENNReal.ofReal (vectorRms volume (U ×ˢ Ioo t₀ t₁) F) := ENNReal.ofReal_mul hK.le
    _ ≤ ENNReal.ofReal ((CP + 1) ^ 2 + d * Λ' * (CP + 1) + 1) *
          (ENNReal.ofReal Crep * parabolicResidualNorm U (Ioo t₀ t₁) w.toFun
            (fun z => (a (ε⁻¹ • z.1)).mulVec (w.grad z))) :=
        mul_le_mul_of_nonneg_left hFR zero_le
    _ = ENNReal.ofReal (((CP + 1) ^ 2 + d * Λ' * (CP + 1) + 1) * Crep) *
          parabolicResidualNorm U (Ioo t₀ t₁) w.toFun
            (fun z => (a (ε⁻¹ • z.1)).mulVec (w.grad z)) := by
        rw [ENNReal.ofReal_mul hK.le]
        exact (mul_assoc _ _ _).symm

/-! ## The proof of Lemma 8.5 -/

/-- **Lemma 8.5** (AKM 19319-19360), from the global Meyers estimate (8.17) (through
`lemma_8_4_of_inputs`, the proof of Lemma 8.4) and the membership
`u - w^ε ∈ H¹_par,⊔(I × U)` (`expansion_parabolicDirichletZero_statement`). Item 1
(AKM 19327): `u^ε - w^ε ∈ H¹_par,⊔(I × U)` (`isParabolicDirichletZero_sub_of_sub`,
`isParabolicDirichletZero_sub_trans`); items 2-6 (AKM 19330-19356):
`exists_parH1Norm_sub_le_residual`; the appeal to Lemma 8.4 (AKM 19360). The constant is
`C₅ C₄`, with `C₅(U, d, Λ)` of `exists_parH1Norm_sub_le_residual` and `C₄` of the
statement of Lemma 8.4. -/
theorem lemma_8_5_of_inputs (h3 : meyers_8_17_statement)
    (h7 : expansion_parabolicDirichletZero_statement) : lemma_8_5_statement := by
  intro d Λ hd U hUL hUsub
  obtain ⟨δ₀, hδ₀, h84⟩ := lemma_8_4_of_inputs h3 d Λ hd U hUL hUsub
  have hd0 : 0 < d := by omega
  have hU : IsOpen U := hUL.1
  have hUb : Bornology.IsBounded U := (isBounded_triadicCube 0).subset hUsub
  have hU0 : volume U ≠ 0 := hU.measure_ne_zero volume hUL.2.1.nonempty
  obtain ⟨C5, hC5, hcore⟩ := exists_parH1Norm_sub_le_residual (Λ := Λ) hd0 hU hUb hU0
  refine ⟨δ₀, hδ₀, fun δ hδ hδδ₀ t₀ t₁ ht₀ ht₀₁ ht₁ K hK => ?_⟩
  obtain ⟨C4, hC4, h4⟩ := h84 δ hδ hδδ₀ t₀ t₁ ht₀ ht₀₁ ht₁ K hK
  refine ⟨C5 * C4, mul_pos hC5 hC4, ?_⟩
  intro a aBar hsym haBar φ Dφ hφ ε hε hε2 r hεr hr1 η hη f G hfG uε u hDirε huε hDir hu w hw
  -- item 1: `u^ε - w ∈ H¹_par,⊔(I × U)`
  have h1 : IsParabolicDirichletZero U t₀ t₁ (fun z => uε.toFun z - u.toFun z)
      (fun z => uε.grad z - u.grad z) := isParabolicDirichletZero_sub_of_sub ht₀₁ hDirε hDir
  have h2 := h7 d hd U hUL hUsub t₀ t₁ ht₀ ht₀₁ ht₁ K hK φ ε hε hε2 r hεr hr1 η hη u w hw
  have hz := isParabolicDirichletZero_sub_trans ht₀₁ h1 h2
  -- the appeal to Lemma 8.4
  have hR := h4 a aBar hsym haBar φ Dφ hφ ε hε hε2 r hεr hr1 η hη f G hfG u hDir hu w hw
  calc parH1Norm U (Ioo t₀ t₁) (fun z => uε.toFun z - w.toFun z)
        (fun z => uε.grad z - w.grad z)
      ≤ ENNReal.ofReal C5 * parabolicResidualNorm U (Ioo t₀ t₁) w.toFun
          (fun z => (a (ε⁻¹ • z.1)).mulVec (w.grad z)) :=
        hcore a ε hε t₀ t₁ ht₀₁ uε w hz huε
    _ ≤ ENNReal.ofReal C5 * (ENNReal.ofReal C4 *
          (ENNReal.ofReal (r ^ (δ / (4 + 2 * δ))) +
            ENNReal.ofReal (r ^ (-(3 + (2 + (d : ℝ)) / 2))) *
              cauchyDirichletCorrectorError a aBar ε φ Dφ) *
          parabolicSobolevNorm (U ×ˢ Ioo t₀ t₁) (ENNReal.ofReal (2 + δ)) f.toFun f.grad G) :=
        mul_le_mul_of_nonneg_left hR zero_le
    _ = _ := by
        rw [ENNReal.ofReal_mul hC5.le]
        ring

end QSH
