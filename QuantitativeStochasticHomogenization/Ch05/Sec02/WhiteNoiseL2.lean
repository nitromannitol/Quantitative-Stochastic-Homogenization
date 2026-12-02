import QuantitativeStochasticHomogenization.Ch05.Sec02.GaussianSeries

/-!
# Scalar white noise on a Hilbert space

A Hilbert basis and independent standard Gaussian coordinates define a linear Gaussian family.
-/

open MeasureTheory ProbabilityTheory Complex
open scoped InnerProductSpace RealInnerProductSpace ENNReal NNReal

noncomputable section

namespace QSH.WhiteNoise

/-- A scalar white noise on `ℝᵈ` with variance `v`.

Linearity holds almost surely for each fixed choice of scalar and functions; the exceptional set
may depend on that choice. -/
def IsScalarWhiteNoise {Ω : Type*} [MeasurableSpace Ω] (d : ℕ) (P : Measure Ω)
    [IsProbabilityMeasure P] (v : ℝ≥0)
    (W : Lp ℝ 2 (volume : Measure (Fin d → ℝ)) → Ω → ℝ) : Prop :=
  (∀ f, Measurable (W f)) ∧
  (∀ (a : ℝ) f g, W (a • f + g) =ᵐ[P] a • W f + W g) ∧
  (∀ f, P.map (W f) = gaussianReal 0 (v * ‖f‖₊ ^ 2))

/-- A linear map into `L²(P)` whose values have the prescribed laws defines white noise. -/
theorem isScalarWhiteNoise_of_linearMap {Ω : Type*} [MeasurableSpace Ω] (d : ℕ)
    (P : Measure Ω) [IsProbabilityMeasure P] (v : ℝ≥0)
    (W : Lp ℝ 2 (volume : Measure (Fin d → ℝ)) →ₗ[ℝ] Lp ℝ 2 P)
    (hW : ∀ f, P.map (W f) = gaussianReal 0 (v * ‖f‖₊ ^ 2)) :
    IsScalarWhiteNoise d P v (fun f => W f) := by
  refine ⟨fun f => (Lp.stronglyMeasurable (W f)).measurable, ?_, hW⟩
  intro a f g
  change ⇑(W (a • f + g)) =ᵐ[P] a • ⇑(W f) + ⇑(W g)
  rw [map_add, map_smul]
  filter_upwards [Lp.coeFn_add (a • W f) (W g), Lp.coeFn_smul a (W f)] with ω h₁ h₂
  simp only [Pi.add_apply, Pi.smul_apply] at h₁ h₂ ⊢
  rw [h₁, h₂]

universe u

variable {ι : Type*} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The Gaussian embedding associated with a Hilbert basis. -/
def gaussianEmbedding (b : HilbertBasis ι ℝ E) : E →ₗᵢ[ℝ] Lp ℝ 2 (gaussSeq ι) :=
  (orthogonalFamily_coordSMul (V := ℝ)).linearIsometry.comp b.repr.toLinearIsometry

lemma coordSMul_real (k : ι) (a : ℝ) : coordSMul k a = a • coordLp k := by
  apply Lp.ext
  filter_upwards [(memLp_coord_smul k a).coeFn_toLp, Lp.coeFn_smul a (coordLp k),
    (memLp_coord k).coeFn_toLp] with ω h1 h2 h3
  rw [coordSMul_apply, h1, h2, Pi.smul_apply, coordLp, h3]
  simp only [smul_eq_mul, mul_comm]

omit [CompleteSpace E] in
lemma gaussianEmbedding_hasSum (b : HilbertBasis ι ℝ E) (x : E) :
    HasSum (fun k => b.repr x k • coordLp k) (gaussianEmbedding b x) := by
  have h := (orthogonalFamily_coordSMul (ι := ι) (V := ℝ)).hasSum_linearIsometry (b.repr x)
  change HasSum _ ((orthogonalFamily_coordSMul (ι := ι) (V := ℝ)).linearIsometry (b.repr x))
  simpa only [coordSMul_real] using h

omit [CompleteSpace E] in
lemma hilbertBasis_hasSum_sq (b : HilbertBasis ι ℝ E) (x : E) :
    HasSum (fun k => (b.repr x k) ^ 2) (‖x‖ ^ 2) := by
  have h := b.hasSum_inner_mul_inner x x
  simpa only [b.repr_apply_apply, real_inner_comm x, real_inner_self_eq_norm_sq, pow_two] using h

omit [CompleteSpace E] in
/-- The characteristic function of the Gaussian embedding. -/
theorem integral_cexp_gaussianEmbedding (b : HilbertBasis ι ℝ E) (x : E) (r : ℝ) :
    ∫ ω, cexp (I * r * ((gaussianEmbedding b x ω : ℝ) : ℂ)) ∂(gaussSeq ι) =
      cexp (((-(1 / 2 : ℝ)) * r ^ 2 * ‖x‖ ^ 2 : ℝ) : ℂ) :=
  integral_cexp_of_hasSum _ _ (gaussianEmbedding_hasSum b x) _ (hilbertBasis_hasSum_sq b x) r

/-- A Gaussian linear family with prescribed variance on any real Hilbert space. -/
theorem exists_whiteNoise (v : ℝ≥0) :
    ∃ (ι : Type u) (W : E →ₗ[ℝ] Lp ℝ 2 (gaussSeq ι)),
      ∀ (x : E), (gaussSeq ι).map (W x) = gaussianReal 0 (v * ‖x‖₊ ^ 2) := by
  obtain ⟨s, b, _⟩ := exists_hilbertBasis ℝ E
  let W : E →ₗ[ℝ] Lp ℝ 2 (gaussSeq s) :=
    (gaussianEmbedding b).toLinearMap.comp ((Real.sqrt v) • LinearMap.id)
  refine ⟨s, W, fun x => ?_⟩
  have hm : AEMeasurable (W x) (gaussSeq s) := (Lp.aestronglyMeasurable _).aemeasurable
  apply Measure.ext_of_charFun
  funext r
  rw [charFun_apply_real, integral_map hm (by fun_prop), charFun_gaussianReal]
  calc
    _ = ∫ ω, cexp (I * r * ((gaussianEmbedding b (Real.sqrt v • x) ω : ℝ) : ℂ))
        ∂(gaussSeq s) := by
      apply integral_congr_ae
      filter_upwards with ω
      change cexp ((r : ℂ) * (gaussianEmbedding b (Real.sqrt v • x) ω : ℂ) * I) = _
      congr 1
      ring
    _ = _ := by
      rw [integral_cexp_gaussianEmbedding]
      congr 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (NNReal.coe_nonneg v)]
      push_cast
      ring

/-- Scalar white noise indexed by square-integrable functions on `ℝᵈ`. -/
theorem exists_scalarWhiteNoise (d : ℕ) (v : ℝ≥0) :
    ∃ (ι : Type) (W : Lp ℝ 2 (volume : Measure (Fin d → ℝ)) →ₗ[ℝ] Lp ℝ 2 (gaussSeq ι)),
      ∀ f, (gaussSeq ι).map (W f) = gaussianReal 0 (v * ‖f‖₊ ^ 2) :=
  exists_whiteNoise v

/-- A scalar white noise exists on a Gaussian product probability space. -/
theorem exists_isScalarWhiteNoise (d : ℕ) (v : ℝ≥0) :
    ∃ (ι : Type) (W : Lp ℝ 2 (volume : Measure (Fin d → ℝ)) → (ι → ℝ) → ℝ),
      IsScalarWhiteNoise d (gaussSeq ι) v W := by
  obtain ⟨ι, W, hW⟩ := exists_scalarWhiteNoise d v
  exact ⟨ι, fun f => W f, isScalarWhiteNoise_of_linearMap d (gaussSeq ι) v W hW⟩

end QSH.WhiteNoise
