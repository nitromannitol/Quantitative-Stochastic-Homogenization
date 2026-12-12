import QuantitativeStochasticHomogenization.Ch09.Sec01.CorrectorRepresentationFlux

/-!
# The representation (9.3) of the corrector: its semigroup (library, piece E2 of P4)

Filled gap: the derivation of (9.3), which the book gives only formally, behind
`correctorRepresentation_9_3_statement` (named input b23, AKM.txt 21580–21595), in its restated
form (b23r): the limit `T → ∞` in probability. The route sketched in batches/b23r-chk2.md (c)
(lc-team-c) moves the semigroup from the kernel to the corrector: `∫ φ_e P_TK = ∫ v_T K` with
`v_T(y) = (P(T)φ_e)(y) = ∫ P(T, z, y) φ_e(z) dz` (`correctorSemigroup`).

* `pairing_eq_integral_correctorSemigroup_mul`: for `K` continuous with a Gaussian bound,
  `∫ φ P_TK = ∫ v_T K` (Fubini, `integral_kernel_mul_green_pairing`, and the symmetry (E.3)).
* `integrable_correctorSemigroup_mul_gauss`: `v_T` times every Gaussian is integrable.
* `aestronglyMeasurable_correctorSemigroup`: `v_T` is a.e. strongly measurable.
The function `φ` is any function with `∫ e^{-|z|} φ² < ∞` (`corrector_ae_expWeight` for `φ_e`).
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

namespace CorrectorRepresentation

variable {d : ℕ} {Λ : ℝ}

/-- **The semigroup applied to `φ`**: `v_T(y) = ∫ P(T, z, y) φ(z) dz`. -/
def correctorSemigroup (G : ℝ → Vec d → Vec d → ℝ) (φ : Vec d → ℝ) (T : ℝ) (y : Vec d) : ℝ :=
  ∫ z, G T z y * φ z

section Green

variable {a : CoefficientField d Λ} {G : ℝ → Vec d → Vec d → ℝ}
  {DxG DyG : ℝ → Vec d → Vec d → Vec d}

/-- **`∫ φ P_TK = ∫ v_T K`**, with `v_T K` integrable: Fubini (`integral_kernel_mul_green_pairing`)
and the symmetry `P(T, y, z) = P(T, z, y)` (E.3). -/
theorem pairing_eq_integral_correctorSemigroup_mul (hG : IsParabolicGreenFunction a G DxG DyG)
    {CG α : ℝ} (hGa : SemigroupRegularity.HasGaussianBound G CG α) (hCG : 0 ≤ CG) (hα : 0 < α)
    {φ : Vec d → ℝ} (hφm : AEStronglyMeasurable φ volume)
    (hφw : ∫⁻ z, ENNReal.ofReal (Real.exp (-euclideanNorm z) * φ z ^ 2) < ⊤)
    {K : Vec d → ℝ} (hKc : Continuous K) {CK : ℝ} (hCK : 0 < CK)
    (hKb : ∀ y, |K y| ≤ CK * Real.exp (-euclideanSq y / CK)) {T : ℝ} (hT : 0 < T) :
    Integrable (fun y => correctorSemigroup G φ T y * K y) ∧
      ∫ x, φ x * ∫ y, G T x y * K y = ∫ y, correctorSemigroup G φ T y * K y := by
  obtain ⟨M, c, hM, hc, hb⟩ := exists_green_mul_gaussBound hG hGa hCG hα hKc hCK hKb hT
  obtain ⟨hi, he⟩ := integral_kernel_mul_green_pairing hG hKc hφm hφw hM hc hT
    (fun x => hb T hT le_rfl x)
  have hs : ∀ y, K y * ∫ x, G T y x * φ x = correctorSemigroup G φ T y * K y := fun y => by
    unfold correctorSemigroup
    rw [mul_comm]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun x =>
      show G T y x * φ x = G T x y * φ x by rw [hG.symm T hT y x])
  refine ⟨hi.congr (Eventually.of_forall hs), ?_⟩
  rw [← he]
  exact integral_congr_ae (Eventually.of_forall fun y => hs y)

/-- **`v_T` times a Gaussian centred at `x` is integrable.** -/
theorem integrable_correctorSemigroup_mul_gauss (hG : IsParabolicGreenFunction a G DxG DyG)
    {CG α : ℝ} (hGa : SemigroupRegularity.HasGaussianBound G CG α) (hCG : 0 ≤ CG) (hα : 0 < α)
    {φ : Vec d → ℝ} (hφm : AEStronglyMeasurable φ volume)
    (hφw : ∫⁻ z, ENNReal.ofReal (Real.exp (-euclideanNorm z) * φ z ^ 2) < ⊤)
    {T : ℝ} (hT : 0 < T) (x : Vec d) {c : ℝ} (hc : 0 < c) :
    Integrable (fun y => correctorSemigroup G φ T y * Real.exp (-c * euclideanSq (y - x))) := by
  have hKc : Continuous (fun y : Vec d => Real.exp (-c * euclideanSq (y - x))) :=
    Real.continuous_exp.comp (continuous_const.mul
      (continuous_euclideanSq.comp (continuous_id.sub continuous_const)))
  obtain ⟨CK, hCK, hKb⟩ := exists_gaussBound_of_le (k := fun y : Vec d =>
    Real.exp (-c * euclideanSq (y - x))) zero_le_one hc x fun y => by
      rw [abs_of_pos (Real.exp_pos _), one_mul, euclideanSq_sub_comm]
  exact (pairing_eq_integral_correctorSemigroup_mul hG hGa hCG hα hφm hφw hKc hCK hKb hT).1

/-- **`v_T` is a.e. strongly measurable** (it is the integral of a jointly measurable function,
with `φ` replaced by a measurable version). -/
theorem aestronglyMeasurable_correctorSemigroup (hG : IsParabolicGreenFunction a G DxG DyG)
    {φ : Vec d → ℝ} (hφm : AEStronglyMeasurable φ volume) {T : ℝ} (hT : 0 < T) :
    AEStronglyMeasurable (correctorSemigroup G φ T) volume := by
  have hmk : Measurable (hφm.mk φ) := hφm.stronglyMeasurable_mk.measurable
  have hF : Measurable (fun p : Vec d × Vec d => G T p.2 p.1 * hφm.mk φ p.2) :=
    ((continuous_green_uncurry hG hT).measurable.comp measurable_swap).mul
      (hmk.comp measurable_snd)
  have h : AEStronglyMeasurable (fun y => ∫ z, G T z y * hφm.mk φ z) volume :=
    (hF.stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure (Vec d)))).aestronglyMeasurable
  refine h.congr (Eventually.of_forall fun y => ?_)
  unfold correctorSemigroup
  exact integral_congr_ae (hφm.ae_eq_mk.mono fun z hz => by simp only [hz])

end Green

end CorrectorRepresentation

end QSH
