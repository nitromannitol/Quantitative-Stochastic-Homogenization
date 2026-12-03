import QuantitativeStochasticHomogenization.Ch11.Sec02.Minimizer
import QuantitativeStochasticHomogenization.Ch02.Sec01.DualEnergy
import QuantitativeStochasticHomogenization.Ch01.Sec02.DirichletEnergyTests

/-!
# The minimizer `v(·, U, p)` solves the Euler–Lagrange equation

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 11.2, Lemma 11.2, (11.23).

* `Lagrangian.IsMinimizer.h1`: the minimizer `v = ℓ_p + (v - ℓ_p)` lies in `H¹(U)`, being the sum
  of an element of `H¹₀(U)` and the linear function `ℓ_p`.
* `Lagrangian.IsMinimizer.isSolution`: the minimizer lies in `L(U)`; the weak equation
  `∇ · D_pL(∇v, ·) = 0` is the first variation (11.23) tested against smooth compactly supported
  functions, which belong to `H¹₀(U)`.
* `Lagrangian.IsMinimizer.exists_ae_eq_add_const`: uniqueness of the minimizer. The quadratic
  response (11.25) at a second minimizer gives equal gradients, and the Poincaré inequality in
  `H¹₀(U)` then shows that the two minimizers differ by a constant.
-/

open MeasureTheory

noncomputable section

namespace QSH

namespace Lagrangian

variable {d : ℕ} {Λ K : ℝ}

/-- The minimizer `v(·, U, p)` belongs to `H¹(U)`. -/
theorem IsMinimizer.h1 {L : Lagrangian d Λ K} {U : Set (Vec d)} (hUb : Bornology.IsBounded U)
    {p : Vec d} {v : Vec d → ℝ} {g : Vec d → Vec d} (hv : L.IsMinimizer U p v g) :
    H1 U v g := by
  have h := hv.1.h1.add (H1.linear hUb p)
  simpa only [sub_add_cancel] using h

/-- The minimizer `v(·, U, p)` belongs to `L(U)`. -/
theorem IsMinimizer.isSolution {L : Lagrangian d Λ K} {U : Set (Vec d)}
    (hUb : Bornology.IsBounded U) (hU0 : volume U ≠ 0) {p : Vec d} {v : Vec d → ℝ}
    {g : Vec d → Vec d} (hv : L.IsMinimizer U p v g) : L.IsSolution U v g := by
  have hUt : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have hH := hv.h1 hUb
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUt
  have hfl : MemLp (fun x => L.flux (g x) x) 2 (volume.restrict U) :=
    L.memLp_flux_comp hUt hH.2.1
  refine ⟨⟨hH.2.2, fun V _ hVU => ⟨hH.1.mono_measure (Measure.restrict_mono hVU le_rfl),
    hH.2.1.mono_measure (Measure.restrict_mono hVU le_rfl)⟩⟩, fun i => ?_,
    locallyIntegrableOn_const (0 : ℝ), fun φ hφ => ?_⟩
  · exact (show IntegrableOn (fun x => L.flux (g x) x i) U volume from
      (MemLp.eval hfl i).integrable one_le_two).locallyIntegrableOn
  · have := hv.integral_dot_flux_eq_zero hUb hU0 hφ.h01
    simp only [zero_mul, integral_zero, neg_zero]
    rw [← this]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => dot_comm' _ _)

/-- Two minimizers have a.e. equal gradients. -/
private theorem IsMinimizer.ae_eq_gradient {L : Lagrangian d Λ K} {U : Set (Vec d)}
    (hUb : Bornology.IsBounded U) (hU0 : volume U ≠ 0) {p : Vec d} {v₁ v₂ : Vec d → ℝ}
    {g₁ g₂ : Vec d → Vec d} (h₁ : L.IsMinimizer U p v₁ g₁) (h₂ : L.IsMinimizer U p v₂ g₂) :
    g₁ =ᵐ[volume.restrict U] g₂ := by
  have hUt : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have hV : 0 < volume.real U := ENNReal.toReal_pos hU0 hUt
  have hq := (h₁.quadraticResponse hUb hU0 h₂.1).1
  rw [h₂.2, sub_self, setAverage_eq, smul_eq_mul] at hq
  have hD := h₂.1.sub h₁.1
  have hint : ∫ x in U, euclideanSq (g₂ x - g₁ x) = 0 := by
    have hnn : 0 ≤ ∫ x in U, euclideanSq (g₂ x - g₁ x) :=
      integral_nonneg fun x => euclideanSq_nonneg _
    have hpos : 0 < (volume.real U)⁻¹ := inv_pos.mpr hV
    nlinarith
  have hae := (integral_eq_zero_iff_of_nonneg (fun x => euclideanSq_nonneg _)
    (integrable_euclideanSq_of_memLp (by simpa using hD.2.1))).mp hint
  filter_upwards [hae] with x hx
  have hx' : euclideanSq (g₂ x - g₁ x) = 0 := hx
  funext i
  have h1 := sq_apply_le_euclideanSq (g₂ x - g₁ x) i
  have h2 : (g₂ x - g₁ x) i = 0 := by nlinarith [sq_nonneg ((g₂ x - g₁ x) i)]
  simp only [Pi.sub_apply] at h2
  linarith

/-- Uniqueness of the minimizer: two minimizers have a.e. equal gradients and differ by a
constant. -/
theorem IsMinimizer.exists_ae_eq_add_const {L : Lagrangian d Λ K} {U : Set (Vec d)}
    (hUb : Bornology.IsBounded U) (hU0 : volume U ≠ 0) {p : Vec d} {v₁ v₂ : Vec d → ℝ}
    {g₁ g₂ : Vec d → Vec d} (h₁ : L.IsMinimizer U p v₁ g₁) (h₂ : L.IsMinimizer U p v₂ g₂) :
    (∃ c : ℝ, ∀ᵐ x ∂(volume.restrict U), v₁ x = v₂ x + c) ∧ g₁ =ᵐ[volume.restrict U] g₂ := by
  have hg := h₁.ae_eq_gradient hUb hU0 h₂
  refine ⟨?_, hg⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨v₁ 0 - v₂ 0, Filter.Eventually.of_forall fun x => ?_⟩
    rw [Subsingleton.elim x 0]
    ring
  have : NeZero d := ⟨hd.ne'⟩
  refine ⟨0, ?_⟩
  have hD := h₁.1.sub h₂.1
  obtain ⟨R, hR, hUR⟩ := exists_subset_cube_of_isBounded hUb
  have hP := setIntegral_sq_le_of_H01 0 hR hUR hD
  have hint : ∫ x in U, euclideanSq ((g₁ x - p) - (g₂ x - p)) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hg] with x hx
    simp [hx, euclideanSq, dot]
  rw [hint, mul_zero] at hP
  have hu0 : ∫ x in U, ((v₁ x - dot p x) - (v₂ x - dot p x)) ^ 2 = 0 :=
    le_antisymm hP (integral_nonneg fun x => sq_nonneg _)
  have hae := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _)
    hD.1.integrable_sq).mp hu0
  filter_upwards [hae] with x hx
  have hx' : ((v₁ x - dot p x) - (v₂ x - dot p x)) ^ 2 = 0 := hx
  have := pow_eq_zero_iff (n := 2) two_ne_zero |>.mp hx'
  linarith

end Lagrangian

end QSH
