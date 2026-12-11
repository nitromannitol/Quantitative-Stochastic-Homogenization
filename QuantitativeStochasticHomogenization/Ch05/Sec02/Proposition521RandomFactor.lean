import QuantitativeStochasticHomogenization.AppA.OsNotation

/-!
# Proposition 5.21: the random factor of (5.52) and (5.56) is `O₂`

Armstrong–Kuusi–Mourrat, Section 5.2, proof of Proposition 5.21, Steps 1 and 3: the bound
`∫_0^1 t^{α/2-1} sup_x |G(χ Φ(t, · - x))| dt ≤ O₂(C)` (5.52), resp. `O₂(C r^{-d/2} log^{1/2} r)`
(5.56), from a pathwise majorant of the integrand by the maximum over a mesh plus a majorant `Z`
(the first display after (5.54), resp. after the Green bounds), with the maximum over the mesh
`O₂(θ(t))` for every `t`. The integral is bounded by Lemma A.4 (`osBound_integral`), which needs
the integrand jointly measurable in `(t, ω)` (`Proposition521HeatMeasurability`).

The mesh maximum is finite almost surely for every fixed `t`; by Fubini (`Measure.ae_ae_comm`) it
is finite for almost every `t`, almost surely, which is what the time integral sees.
-/

open MeasureTheory Filter Set
open scoped ENNReal NNReal

noncomputable section

namespace QSH.WhiteNoise

/-- `∫_0^1 t^{β-1} dt = β⁻¹` for `β > 0`. -/
theorem integral_Ioc_rpow_sub_one {β : ℝ} (hβ : 0 < β) :
    ∫ t in Ioc (0 : ℝ) 1, t ^ (β - 1) = β⁻¹ := by
  rw [← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (Or.inl (by linarith : (-1 : ℝ) < β - 1))]
  simp [Real.zero_rpow hβ.ne']

theorem integrableOn_Ioc_rpow_sub_one {β : ℝ} (hβ : 0 < β) :
    IntegrableOn (fun t : ℝ => t ^ (β - 1)) (Ioc 0 1) :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
    (intervalIntegral.intervalIntegrable_rpow' (by linarith))

/-- **Lemma A.4 for the time integral of (5.52) and (5.56)** (AKM 13375-13410, 13457-13497).
Let `I(t, ω) ∈ [0, ∞]` be the integrand, `S(t, ω) ≥ 0` a jointly measurable majorant with
`S(t) ≤ O₂(θ(t))` for every `t ∈ (0, 1]`, and `Z ≤ O₂(θ_Z)`, such that, almost surely,
`I(t) ≤ S(t) + Z` for every `t ∈ (0, 1]` at which `(t, ω)` lies in a measurable set `B` which, for
every fixed `t`, contains almost every `ω` (the event that the maximum over the mesh is finite).
Then `∫_0^1 t^{β-1} I(t) dt ≤ R` almost surely for some
`R ≤ O₂(∫_0^1 t^{β-1} θ(t) dt + β⁻¹ θ_Z)`. -/
theorem exists_osBound_timeIntegral_of_majorant {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {β : ℝ} (hβ : 0 < β) (I : ℝ → Ω → ℝ≥0∞) (S : ℝ → Ω → ℝ)
    (Z : Ω → ℝ) (θ : ℝ → ℝ) (θZ : ℝ) (hSm : Measurable (Function.uncurry S))
    (hS0 : ∀ t ω, 0 ≤ S t ω) (hZ0 : ∀ ω, 0 ≤ Z ω) (B : Set (ℝ × Ω)) (hB : MeasurableSet B)
    (hBae : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ᵐ ω ∂P, (t, ω) ∈ B)
    (hI : ∀ᵐ ω ∂P, ∀ t ∈ Ioc (0 : ℝ) 1, (t, ω) ∈ B → I t ω ≤ ENNReal.ofReal (S t ω + Z ω))
    (hθm : Measurable θ) (hθi : IntegrableOn (fun t => t ^ (β - 1) * θ t) (Ioc 0 1))
    (hS : ∀ t ∈ Ioc (0 : ℝ) 1, OsBound P (S t) 2 (θ t)) (hZ : OsBound P Z 2 θZ) :
    ∃ R : Ω → ℝ, OsBound P R 2 ((∫ t in Ioc (0 : ℝ) 1, t ^ (β - 1) * θ t) + β⁻¹ * θZ) ∧
      ∀ᵐ ω ∂P, ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ (β - 1)) * I t ω ≤
        ENNReal.ofReal (R ω) := by
  classical
  set μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1) with hμ
  set X : ℝ → Ω → ℝ := fun t ω => (Ioc (0 : ℝ) 1).indicator (fun t => t ^ (β - 1) * S t ω) t
    with hXdef
  set θ' : ℝ → ℝ := fun t => if t ∈ Ioc (0 : ℝ) 1 then t ^ (β - 1) * θ t else 1 with hθ'def
  have hXm : Measurable (Function.uncurry X) := by
    have e : Function.uncurry X = (Ioc (0 : ℝ) 1 ×ˢ (univ : Set Ω)).indicator
        fun p => p.1 ^ (β - 1) * S p.1 p.2 := by
      funext p
      obtain ⟨t, ω⟩ := p
      by_cases hp : t ∈ Ioc (0 : ℝ) 1
      · simp only [Function.uncurry_apply_pair, X, Set.indicator_of_mem hp,
          Set.indicator_of_mem (Set.mk_mem_prod hp (Set.mem_univ ω))]
      · have hp' : (t, ω) ∉ Ioc (0 : ℝ) 1 ×ˢ (univ : Set Ω) := fun h => hp h.1
        simp only [Function.uncurry_apply_pair, X, Set.indicator_of_notMem hp,
          Set.indicator_of_notMem hp']
    rw [e]
    exact ((measurable_fst.pow_const _).mul hSm).indicator
      (measurableSet_Ioc.prod MeasurableSet.univ)
  have hX0 : ∀ t ω, 0 ≤ X t ω := fun t ω => Set.indicator_nonneg (fun t ht =>
    mul_nonneg (Real.rpow_nonneg ht.1.le _) (hS0 t ω)) t
  have hθ'm : Measurable θ' :=
    Measurable.ite measurableSet_Ioc ((measurable_id.pow_const _).mul hθm) measurable_const
  have hθ'i : Integrable θ' μ :=
    hθi.congr_fun (fun t ht => (ite_eq_left ht).symm) measurableSet_Ioc
  have hθ'pos : ∀ t, 0 < θ' t := fun t => by
    by_cases ht : t ∈ Ioc (0 : ℝ) 1
    · simp only [θ', ite_eq_left ht]
      exact mul_pos (Real.rpow_pos_of_pos ht.1 _) (hS t ht).2.2.1
    · simp only [θ', ite_eq_right ht]
      exact one_pos
  have hθ'int : 0 < ∫ t, θ' t ∂μ := by
    rw [integral_pos_iff_support_of_nonneg (fun t => (hθ'pos t).le) hθ'i]
    have : Function.support θ' = univ := Set.eq_univ_of_forall fun t => (hθ'pos t).ne'
    rw [this, hμ, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioc]
    norm_num
  have hXos : ∀ t, OsBound P (X t) 2 (θ' t) := by
    intro t
    by_cases ht : t ∈ Ioc (0 : ℝ) 1
    · have e : X t = fun ω => t ^ (β - 1) * S t ω := funext fun ω => by
        simp [X, Set.indicator_of_mem ht]
      rw [e]
      simp only [θ', ite_eq_left ht]
      exact (hS t ht).const_mul (Real.rpow_pos_of_pos ht.1 _)
    · have e : X t = fun _ => 0 := funext fun ω => by simp [X, Set.indicator_of_notMem ht]
      rw [e]
      simp only [θ', ite_eq_right ht]
      have hl : 0 < Real.log 2 ^ (2 : ℝ)⁻¹ := Real.rpow_pos_of_pos (Real.log_pos one_lt_two) _
      have h := osBound_of_le_const (P := P) (X := fun _ : Ω => (0 : ℝ)) measurable_const
        two_pos hl (Eventually.of_forall fun _ => hl.le)
      rwa [div_self hl.ne'] at h
  obtain ⟨hint, hos⟩ := osBound_integral (P := P) (μ := μ) (by norm_num : (1 : ℝ) ≤ 2) hXm hX0
    hθ'm hθ'i hθ'int hXos
  have hθ'eq : ∫ t, θ' t ∂μ = ∫ t in Ioc (0 : ℝ) 1, t ^ (β - 1) * θ t :=
    setIntegral_congr_fun measurableSet_Ioc fun t ht => ite_eq_left ht
  refine ⟨fun ω => (∫ t, X t ω ∂μ) + β⁻¹ * Z ω, ?_, ?_⟩
  · rw [← hθ'eq]
    exact osBound_add hos (hZ.const_mul (inv_pos.2 hβ)) (by norm_num)
  have hgood : ∀ᵐ ω ∂P, ∀ᵐ t ∂μ, (t, ω) ∈ B := by
    refine (Measure.ae_ae_comm (p := fun t ω => (t, ω) ∈ B) hB).1 ?_
    exact (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall hBae)
  filter_upwards [hint, hI, hgood] with ω hiω hIω hgω
  have hpow := integrableOn_Ioc_rpow_sub_one hβ
  have hfi : Integrable (fun t => X t ω + t ^ (β - 1) * Z ω) μ := hiω.add (hpow.mul_const _)
  have hf0 : 0 ≤ᵐ[μ] fun t => X t ω + t ^ (β - 1) * Z ω := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact add_nonneg (hX0 t ω) (mul_nonneg (Real.rpow_nonneg ht.1.le _) (hZ0 ω))
  calc ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ (β - 1)) * I t ω
      ≤ ∫⁻ t, ENNReal.ofReal (X t ω + t ^ (β - 1) * Z ω) ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc, hgω] with t ht htB
        have e : X t ω + t ^ (β - 1) * Z ω = t ^ (β - 1) * (S t ω + Z ω) := by
          simp only [X, Set.indicator_of_mem ht]
          ring
        rw [e, ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _)]
        exact mul_le_mul' le_rfl (hIω t ht htB)
    _ = ENNReal.ofReal (∫ t, X t ω + t ^ (β - 1) * Z ω ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal hfi hf0).symm
    _ = ENNReal.ofReal ((∫ t, X t ω ∂μ) + β⁻¹ * Z ω) := by
        rw [integral_add hiω (hpow.mul_const _), integral_mul_const, hμ,
          integral_Ioc_rpow_sub_one hβ]

end QSH.WhiteNoise
