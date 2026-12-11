import QuantitativeStochasticHomogenization.AppE.PropositionE1PoleColumn

/-!
# Proposition E.1, (E.9): iterated integrals on `(ℝ^d × ℝ^d) × ℝ`

The space of (E.9) is `(ℝ^d × ℝ^d) × ℝ`, with points `((x, z), s)` (pole, point, time). The proof
integrates over the pole `x` for fixed `(z, s)`, and over `z` for fixed `(x, s)`: Tonelli
(`lintegral_xzs_eq_pole`, `lintegral_xzs_eq_point`, `lintegral_xzs_eq_pole_inner`) and Fubini
(`integral_xzs_eq_pole`, `integral_xzs_eq_point`) in these orders.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

namespace PropositionE1

variable {d : ℕ}

/-- The Lebesgue measure on `(ℝ^d × ℝ^d) × ℝ` is the product measure. -/
theorem volume_xzs :
    (volume : Measure ((Vec d × Vec d) × ℝ)) =
      ((volume : Measure (Vec d)).prod (volume : Measure (Vec d))).prod (volume : Measure ℝ) := by
  rw [Measure.volume_eq_prod, Measure.volume_eq_prod (Vec d) (Vec d)]

/-- The exchange `((x, z), s) ↦ ((z, x), s)` preserves the Lebesgue measure. -/
theorem measurePreserving_swap_xzs :
    MeasurePreserving (fun p : (Vec d × Vec d) × ℝ => ((p.1.2, p.1.1), p.2)) volume volume := by
  rw [volume_xzs]
  exact (Measure.measurePreserving_swap (μ := (volume : Measure (Vec d)))
    (ν := (volume : Measure (Vec d)))).prod (MeasurePreserving.id (volume : Measure ℝ))

/-- The restriction of the Lebesgue measure to `(A × B) × J`. -/
theorem volume_restrict_xzs (A B : Set (Vec d)) (J : Set ℝ) :
    volume.restrict ((A ×ˢ B) ×ˢ J) =
      ((volume.restrict A).prod (volume.restrict B)).prod (volume.restrict J) := by
  rw [volume_xzs, ← Measure.prod_restrict, ← Measure.prod_restrict]

/-- The restriction of the Lebesgue measure to `B × J`. -/
theorem volume_restrict_zs (B : Set (Vec d)) (J : Set ℝ) :
    volume.restrict (B ×ˢ J) = (volume.restrict B).prod (volume.restrict J) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]

/-- **Tonelli, the pole outside**: `∫_{(A × B) × J} f = ∫_A ∫_{B × J} f`. -/
theorem lintegral_xzs_eq_pole {f : (Vec d × Vec d) × ℝ → ℝ≥0∞} (hf : Measurable f)
    (A B : Set (Vec d)) (J : Set ℝ) :
    ∫⁻ p in (A ×ˢ B) ×ˢ J, f p = ∫⁻ x in A, ∫⁻ q in B ×ˢ J, f ((x, q.1), q.2) := by
  rw [volume_restrict_xzs]
  have hmp := measurePreserving_prodAssoc (volume.restrict A) (volume.restrict B)
    (volume.restrict J)
  have hg : Measurable (fun q : Vec d × (Vec d × ℝ) => f ((q.1, q.2.1), q.2.2)) :=
    hf.comp (by fun_prop)
  have e : ∫⁻ p, f p ∂(((volume.restrict A).prod (volume.restrict B)).prod (volume.restrict J)) =
      ∫⁻ p, (fun b : Vec d × (Vec d × ℝ) => f ((b.1, b.2.1), b.2.2))
        (MeasurableEquiv.prodAssoc p)
        ∂(((volume.restrict A).prod (volume.restrict B)).prod (volume.restrict J)) := rfl
  rw [e, hmp.lintegral_comp hg, lintegral_prod _ hg.aemeasurable]
  simp only [volume_restrict_zs]

/-- **Tonelli, the pole inside**: `∫_{(A × B) × J} f = ∫_{B × J} ∫_A f`. -/
theorem lintegral_xzs_eq_pole_inner {f : (Vec d × Vec d) × ℝ → ℝ≥0∞} (hf : Measurable f)
    (A B : Set (Vec d)) (J : Set ℝ) :
    ∫⁻ p in (A ×ˢ B) ×ˢ J, f p = ∫⁻ q in B ×ˢ J, ∫⁻ x in A, f ((x, q.1), q.2) := by
  rw [lintegral_xzs_eq_pole hf]
  refine lintegral_lintegral_swap ?_
  exact (hf.comp (by fun_prop :
    Measurable (fun r : Vec d × (Vec d × ℝ) => ((r.1, r.2.1), r.2.2)))).aemeasurable

/-- The exchange `((x, z), s) ↦ ((z, x), s)` between `(A × B) × J` and `(B × A) × J`. -/
theorem measurePreserving_swap_restrict (A B : Set (Vec d)) (J : Set ℝ) :
    MeasurePreserving (fun p : (Vec d × Vec d) × ℝ => ((p.1.2, p.1.1), p.2))
      (volume.restrict ((A ×ˢ B) ×ˢ J)) (volume.restrict ((B ×ˢ A) ×ˢ J)) := by
  rw [volume_restrict_xzs, volume_restrict_xzs]
  exact (Measure.measurePreserving_swap (μ := volume.restrict A)
    (ν := volume.restrict B)).prod (MeasurePreserving.id (volume.restrict J))

/-- **Tonelli, the point outside**: `∫_{(A × B) × J} f = ∫_B ∫_{A × J} f`. -/
theorem lintegral_xzs_eq_point {f : (Vec d × Vec d) × ℝ → ℝ≥0∞} (hf : Measurable f)
    (A B : Set (Vec d)) (J : Set ℝ) :
    ∫⁻ p in (A ×ˢ B) ×ˢ J, f p = ∫⁻ z in B, ∫⁻ q in A ×ˢ J, f ((q.1, z), q.2) := by
  have hg : Measurable (fun p : (Vec d × Vec d) × ℝ => f ((p.1.2, p.1.1), p.2)) :=
    hf.comp (by fun_prop)
  rw [← lintegral_xzs_eq_pole hg B A J, ← (measurePreserving_swap_restrict A B J).lintegral_comp hg]

/-- **Fubini, the pole outside**: `∫ f = ∫_x ∫_s ∫_z f((x, z), s)` for `f` integrable. -/
theorem integral_xzs_eq_pole {f : (Vec d × Vec d) × ℝ → ℝ} (hf : Integrable f) :
    ∫ p, f p = ∫ x, ∫ s, ∫ z, f ((x, z), s) := by
  have hmp := measurePreserving_prodAssoc (volume : Measure (Vec d)) (volume : Measure (Vec d))
    (volume : Measure ℝ)
  rw [volume_xzs] at hf ⊢
  have hf' : Integrable (fun q : Vec d × (Vec d × ℝ) => f ((q.1, q.2.1), q.2.2))
      ((volume : Measure (Vec d)).prod ((volume : Measure (Vec d)).prod (volume : Measure ℝ))) :=
    ((hmp.symm _).integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hf
  have e : ∫ p, f p ∂(((volume : Measure (Vec d)).prod (volume : Measure (Vec d))).prod
        (volume : Measure ℝ)) =
      ∫ p, (fun b : Vec d × (Vec d × ℝ) => f ((b.1, b.2.1), b.2.2))
        (MeasurableEquiv.prodAssoc p) ∂(((volume : Measure (Vec d)).prod
          (volume : Measure (Vec d))).prod (volume : Measure ℝ)) := rfl
  rw [e, hmp.integral_comp' (fun b : Vec d × (Vec d × ℝ) => f ((b.1, b.2.1), b.2.2)),
    integral_prod _ hf']
  refine integral_congr_ae ?_
  filter_upwards [hf'.prod_right_ae] with x hx
  rw [integral_prod _ hx]
  exact integral_integral_swap (f := fun z s => f ((x, z), s)) hx

/-- **Fubini, the point outside**: `∫ f = ∫_z ∫_s ∫_x f((x, z), s)` for `f` integrable. -/
theorem integral_xzs_eq_point {f : (Vec d × Vec d) × ℝ → ℝ} (hf : Integrable f) :
    ∫ p, f p = ∫ z, ∫ s, ∫ x, f ((x, z), s) := by
  have hmp := measurePreserving_swap_xzs (d := d)
  have hemb : MeasurableEmbedding (fun p : (Vec d × Vec d) × ℝ => ((p.1.2, p.1.1), p.2)) :=
    (MeasurableEquiv.prodCongr MeasurableEquiv.prodComm
      (MeasurableEquiv.refl ℝ)).measurableEmbedding
  have hg : Integrable (fun p : (Vec d × Vec d) × ℝ => f ((p.1.2, p.1.1), p.2)) :=
    (hmp.integrable_comp_emb hemb).2 hf
  rw [← hmp.integral_comp hemb f]
  exact integral_xzs_eq_pole hg

end PropositionE1

end QSH
