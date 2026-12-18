import QuantitativeStochasticHomogenization.AppB.HigherFractionalInterpolation

/-!
# Norm estimates for the shifted-mollifier approximation

The number of list derivatives through each integer order is finite. Scalar
energy estimates can therefore be added into the exact integer norms of
Definition B.2. The same pair density contains all the derivatives of order
at most m; later the lower-order terms are bounded using their W¹,p norm.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal
noncomputable section
namespace QSH
open SteinLipschitz

variable {d : ℕ}

/-- Number of derivative components in the integer norm, with multiplicity. -/
def derivativeComponentCount (d k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (k+1), d^j

theorem mul_wkpNorm_rpow_le_of_component_bound {p : ℝ} (hp : 0 < p)
    (U : Set (Vec d)) (k : ℕ) (g : List (Fin d) → Vec d → ℝ) (a B : ℝ≥0∞)
    (hg : ∀ l : List (Fin d), l.length ≤ k →
      (a * eLpNorm (g l) (ENNReal.ofReal p) (volume.restrict U))^p ≤ B) :
    (a * wkpNorm U (ENNReal.ofReal p) k g)^p ≤
      (derivativeComponentCount d k : ℝ≥0∞)^p * B := by
  have hroot : a * wkpNorm U (ENNReal.ofReal p) k g ≤
      (derivativeComponentCount d k : ℝ≥0∞) * B^p⁻¹ := by
    unfold wkpNorm derivativeComponentCount
    simp only [Nat.cast_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    calc
      (∑ w : Fin j → Fin d, a * eLpNorm (g (List.ofFn w)) (ENNReal.ofReal p)
          (volume.restrict U)) ≤ ∑ _w : Fin j → Fin d, B^p⁻¹ := by
        exact Finset.sum_le_sum fun w _ => (ENNReal.le_rpow_inv_iff hp).2
          (hg _ (by simpa using Nat.le_of_lt_succ (Finset.mem_range.1 hj)))
      _ = _ := by simp
  refine (ENNReal.rpow_le_rpow hroot hp.le).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.rpow_mul,
    inv_mul_cancel₀ hp.ne', ENNReal.rpow_one]

/-- Assemble uniform scalar difference and derivative bounds into the entire
one-scale approximation estimate used in the common-order interpolation. -/
theorem exists_wkpNorm_oneScale_energy_bound (d m : ℕ) {p : ℝ} (hp : 0 < p)
    (D : ℝ≥0) : ∃ C : ℝ≥0, ∀ (U : Set (Vec d)) (t : ℝ), 0 < t → t < 1 →
      ∀ (g h : List (Fin d) → Vec d → ℝ) (J B : ℝ≥0∞),
      (∀ l : List (Fin d), l.length ≤ m →
        eLpNorm (g l-h l) (ENNReal.ofReal p) (volume.restrict U)^p ≤ D*J) →
      (∀ l : List (Fin d), l.length ≤ m →
        eLpNorm (h l) (ENNReal.ofReal p) (volume.restrict U)^p ≤ B) →
      (∀ l : List (Fin d), l.length = m+1 →
        ENNReal.ofReal (t^p)*eLpNorm (h l) (ENNReal.ofReal p) (volume.restrict U)^p ≤ D*J) →
      wkpNorm U (ENNReal.ofReal p) m (fun l => g l-h l)^p +
        ENNReal.ofReal (t^p)*wkpNorm U (ENNReal.ofReal p) (m+1) h^p ≤
          C*(ENNReal.ofReal (t^p)*B+J) := by
  let K₀ : ℝ≥0∞ := (derivativeComponentCount d m : ℝ≥0∞)^p
  let K₁ : ℝ≥0∞ := (derivativeComponentCount d (m+1) : ℝ≥0∞)^p
  let M : ℝ≥0∞ := max 1 (D : ℝ≥0∞)
  let C' := (K₀+K₁)*M
  have hC' : C' ≠ ⊤ := by
    dsimp [C',K₀,K₁,M]
    finiteness
  refine ⟨C'.toNNReal, fun U t ht _ g h J B he hh htop => ?_⟩
  let q := ENNReal.ofReal p
  let A := ENNReal.ofReal (t^p)*B+J
  have hD : (D : ℝ≥0∞)*J ≤ M*A :=
    mul_le_mul' (le_max_right _ _) le_add_self
  have hB : ENNReal.ofReal (t^p)*B ≤ M*A := by
    exact le_trans le_self_add (le_mul_of_one_le_left' (le_max_left _ _))
  have h₀ := mul_wkpNorm_rpow_le_of_component_bound hp U m (fun l => g l-h l) 1
    (M*A) (fun l hl => by simpa only [one_mul] using (he l hl).trans hD)
  rw [one_mul] at h₀
  have h₁ := mul_wkpNorm_rpow_le_of_component_bound hp U (m+1) h (ENNReal.ofReal t)
    (M*A) (fun l hl => by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ENNReal.ofReal_rpow_of_nonneg ht.le hp.le]
      by_cases hlt : l.length ≤ m
      · exact (mul_le_mul_right (hh l hlt) _).trans hB
      · exact (htop l (by omega)).trans hD)
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ENNReal.ofReal_rpow_of_nonneg ht.le hp.le] at h₁
  rw [ENNReal.coe_toNNReal hC']
  exact (add_le_add h₀ h₁).trans_eq (by change K₀*(M*A)+K₁*(M*A)=_; dsimp [C']; ring)

/-- Pair density including every derivative through order m, on the original
domain. This has no singular kernel; multiplying by the radial kernel occurs
only in the later Tonelli argument. -/
def derivativePairDensity (U : Set (Vec d)) (p : ℝ) (m : ℕ)
    (g : List (Fin d) → Vec d → ℝ) (z : Vec d × Vec d) : ℝ≥0∞ :=
  (U ×ˢ U).indicator (fun z =>
    ∑ j ∈ Finset.range (m+1), ∑ w : Fin j → Fin d,
      ENNReal.ofReal (|g (List.ofFn w) z.1-g (List.ofFn w) z.2|^p)) z

theorem measurable_derivativePairDensity {U : Set (Vec d)} (hU : MeasurableSet U)
    (p : ℝ) (m : ℕ) {g : List (Fin d) → Vec d → ℝ} (hg : ∀ l, Measurable (g l)) :
    Measurable (derivativePairDensity U p m g) := by
  unfold derivativePairDensity
  refine Measurable.indicator (Finset.measurable_sum _ fun j _ => ?_) (hU.prod hU)
  exact Finset.measurable_sum _ fun w _ => ENNReal.measurable_ofReal.comp
    ((((hg (List.ofFn w)).comp measurable_fst).sub
      ((hg (List.ofFn w)).comp measurable_snd)).abs.pow_const p)

theorem derivativePairDensity_diag {U : Set (Vec d)} {p : ℝ} (hp : 0 < p)
    (m : ℕ) (g : List (Fin d) → Vec d → ℝ) (x : Vec d) :
    derivativePairDensity U p m g (x,x) = 0 := by
  by_cases hx : x ∈ U <;>
    simp [derivativePairDensity,hx,Real.zero_rpow hp.ne']

theorem derivativePairDensity_component_le {U : Set (Vec d)} {p : ℝ}
    {m : ℕ} (g : List (Fin d) → Vec d → ℝ)
    {l : List (Fin d)} (hl : l.length ≤ m) {x y : Vec d} (hx : x ∈ U) (hy : y ∈ U) :
    ENNReal.ofReal (|g l x-g l y|^p) ≤ derivativePairDensity U p m g (x,y) := by
  unfold derivativePairDensity
  rw [indicator_of_mem (show (x,y) ∈ U ×ˢ U from ⟨hx,hy⟩)]
  have h₁ : ENNReal.ofReal (|g l x-g l y|^p) ≤
      ∑ w : Fin l.length → Fin d, ENNReal.ofReal (|g (List.ofFn w) x-g (List.ofFn w) y|^p) := by
    simpa only [List.ofFn_get] using (Finset.single_le_sum
      (f := fun w : Fin l.length → Fin d => ENNReal.ofReal
        (|g (List.ofFn w) x-g (List.ofFn w) y|^p))
      (fun _ _ => bot_le) (Finset.mem_univ l.get))
  exact h₁.trans (Finset.single_le_sum
    (f := fun j : ℕ => ∑ w : Fin j → Fin d, ENNReal.ofReal (|g (List.ofFn w) x-g (List.ofFn w) y|^p))
    (fun _ _ => bot_le) (Finset.mem_range.2 (Nat.lt_succ_of_le hl)))

/-- Integrating componentwise sampling over x and joining the two indicators
gives the same pair integral used in the continuous-scale Tonelli step. -/
theorem eLpNorm_rpow_le_localDerivativePairs {U : Set (Vec d)} (hU : MeasurableSet U)
    {p R : ℝ} (hp : 0 < p) {m : ℕ} {g : List (Fin d) → Vec d → ℝ}
    (hg : ∀ l, Measurable (g l)) {l : List (Fin d)} (hl : l.length ≤ m)
    {f : Vec d → ℝ} (hf : AEStronglyMeasurable f (volume.restrict U))
    (K : ℝ≥0∞) (hK : K ≠ ⊤)
    (h : ∀ x ∈ U, ENNReal.ofReal (|f x|^p) ≤
      K * ∫⁻ y in U, if euclideanNorm (x-y) ≤ R then
        ENNReal.ofReal (|g l x-g l y|^p) else 0) :
    eLpNorm f (ENNReal.ofReal p) (volume.restrict U)^p ≤
      K * ∫⁻ z : Vec d × Vec d, if euclideanNorm (z.1-z.2) ≤ R then
        derivativePairDensity U p m g z else 0 ∂(volume.prod volume) := by
  have hP := measurable_derivativePairDensity hU p m hg
  have hM : Measurable fun z : Vec d × Vec d =>
      if euclideanNorm (z.1-z.2) ≤ R then derivativePairDensity U p m g z else 0 :=
    Measurable.ite (measurableSet_le
      (euclideanNorm_continuous.measurable.comp (measurable_fst.sub measurable_snd))
      measurable_const) hP measurable_const
  rw [← lintegral_enorm_rpow_eq_eLpNorm_rpow hf hp,
    lintegral_prod _ hM.aemeasurable, ← lintegral_const_mul' _ _ hK]
  let H (x y : Vec d) := if euclideanNorm (x-y) ≤ R then derivativePairDensity U p m g (x,y) else 0
  calc
    _ ≤ ∫⁻ x in U, K * (∫⁻ y in U, H x y) := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem hU] with x hx
      rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
      refine (h x hx).trans (mul_le_mul_right ?_ K)
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem hU] with y hy
      by_cases hr : euclideanNorm (x-y) ≤ R
      · simp only [H,hr,↓reduceIte]
        exact derivativePairDensity_component_le g hl hx hy
      · simp [H,hr]
    _ ≤ ∫⁻ x in U, K * (∫⁻ y, H x y) :=
      lintegral_mono fun x => mul_le_mul_right (lintegral_mono' Measure.restrict_le_self le_rfl) K
    _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl

end QSH
