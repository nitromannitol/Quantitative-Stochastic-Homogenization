import QuantitativeStochasticHomogenization.Ch09.Sec01.Lemma93Localization
import QuantitativeStochasticHomogenization.Ch09.Sec01.Lemma93Partition
import QuantitativeStochasticHomogenization.Ch01.Sec02.TestPoincare

/-!
# Lemma 9.3, Step 3: the construction of `P̃_r`

Armstrong–Kuusi–Mourrat, proof of Lemma 9.3, Step 3 (AKM.txt 21848-21858): "We now define
`P̃_r(t, x, y) := ∑_{z ∈ rℤ^d} ψ(x − z) ζ(y − z) P_{z,6r}(t, x, y)`. [...] It is easy to check from
the construction that `P_r(t, x, y)` is `F(x + 15r□₀)`-measurable".

`P_{z,6r}` is the Green function of the modified field `a_{z,6r}`, equal to `a` on `z + 12r□₀`
(`localizationBox`) and to `Id` outside; with the Green function family `G` of all coefficient
fields it is `G(a_{z,6r})`. For each `x` only the lattice points of the window of `x / r` contribute
(`preLocalizedGreen_eq_sum`), and their boxes lie in the ball `B_{9(d+1)r}(x)`; so
`(a, y) ↦ P̃_r(t, x, y)` is `F(B_{9(d+1)r}(x)) ⊗ Borel`-measurable
(`measurable_preLocalizedGreen`), by `measurable_modifiedField_comp`.
-/

open MeasureTheory Set

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-- The cube `z + 12r□₀` (`z = rk`) on which the field `a_{z,6r}` equals `a`. -/
def localizationBox (r : ℝ) (k : LatticeIndex d) : Set (Vec d) :=
  cube (r • latticeShift k) (12 * r)

theorem measurableSet_localizationBox (r : ℝ) (k : LatticeIndex d) :
    MeasurableSet (localizationBox r k) :=
  (isOpen_cube _ _).measurableSet

/-- **`P̃_r(t, x, y) = ∑_{z ∈ rℤ^d} ψ(x − z) ζ(y − z) P_{z,6r}(t, x, y)`**, with
`P_{z,6r} = G(a_{z,6r})`. -/
def preLocalizedGreen (hΛ : 1 ≤ Λ) (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ) (r : ℝ)
    (a : CoefficientField d Λ) (t : ℝ) (x y : Vec d) : ℝ :=
  ∑' k : LatticeIndex d, latticePartition r (x - r • latticeShift k) *
    latticeCutoff r (y - r • latticeShift k) *
      G (modifiedField hΛ (measurableSet_localizationBox r k) a) t x y

/-- Only the lattice points of the window of `x / r` contribute to `P̃_r(t, x, y)`. -/
theorem preLocalizedGreen_eq_sum (hΛ : 1 ≤ Λ) (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
    {r : ℝ} (hr : r ≠ 0) (a : CoefficientField d Λ) (t : ℝ) (x y : Vec d) :
    preLocalizedGreen hΛ G r a t x y =
      ∑ k ∈ latticeWindowVec r x, latticePartition r (x - r • latticeShift k) *
        latticeCutoff r (y - r • latticeShift k) *
          G (modifiedField hΛ (measurableSet_localizationBox r k) a) t x y := by
  unfold preLocalizedGreen
  refine tsum_eq_sum fun k hk => ?_
  rw [latticePartition_sub_eq_zero hr hk, zero_mul, zero_mul]

/-- The box of a lattice point of the window of `x / r` lies in `B_{9(d+1)r}(x)`. -/
theorem localizationBox_subset_ball {r : ℝ} (hr : 0 < r) {x : Vec d} {k : LatticeIndex d}
    (hk : k ∈ latticeWindowVec r x) : localizationBox r k ⊆ ball x (9 * (d + 1) * r) := by
  intro w hw
  have hcoord : ∀ i, |(w - x) i| ≤ 9 * r := by
    intro i
    have h1 := hw i
    have h2 := abs_sub_lt_of_mem_latticeWindowVec hr hk i
    simp only [Pi.smul_apply, latticeShift, smul_eq_mul] at h1
    simp only [Pi.sub_apply]
    calc |w i - x i| = |(w i - r * k i) - (x i - r * k i)| := by ring_nf
      _ ≤ |w i - r * k i| + |x i - r * k i| := abs_sub _ _
      _ ≤ 9 * r := by linarith
  have hnorm : ‖w - x‖ ≤ 9 * r :=
    (pi_norm_le_iff_of_nonneg (by linarith)).2 fun i => by
      rw [Real.norm_eq_abs]; exact hcoord i
  show euclideanNorm (w - x) < 9 * (d + 1) * r
  calc euclideanNorm (w - x) ≤ d * ‖w - x‖ := euclideanNorm_le_mul_norm _
    _ ≤ d * (9 * r) := mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg d)
    _ < 9 * (d + 1) * r := by nlinarith

/-- **`P̃_r(t, x, y)` is `F(B_{9(d+1)r}(x))`-measurable**, jointly in `(a, y)` (the book's
"`P_r(t, x, y)` is `F(x + 15r□₀)`-measurable" for `P̃_r`, AKM.txt 21857-21858). -/
theorem measurable_preLocalizedGreen (hΛ : 1 ≤ Λ)
    {G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
    (hG : Measurable (fun p : CoefficientField d Λ × ℝ × Vec d × Vec d =>
      G p.1 p.2.1 p.2.2.1 p.2.2.2)) {r : ℝ} (hr : 0 < r) (t : ℝ) (x : Vec d) :
    Measurable[(localSigma (ball x (9 * (d + 1) * r))).prod inferInstance]
      (fun p : CoefficientField d Λ × Vec d => preLocalizedGreen hΛ G r p.1 t x p.2) := by
  simp_rw [preLocalizedGreen_eq_sum hΛ G hr.ne']
  refine Finset.measurable_sum _ fun k hk => ?_
  have hζ : Measurable[(localSigma (ball x (9 * (d + 1) * r))).prod inferInstance]
      (fun p : CoefficientField d Λ × Vec d => latticeCutoff r (p.2 - r • latticeShift k)) :=
    ((contDiff_latticeCutoff r (n := 0)).continuous.measurable.comp
      (measurable_id.sub_const _)).comp
      (@measurable_snd _ _ (localSigma (ball x (9 * (d + 1) * r))) _)
  exact (measurable_const.mul hζ).mul
    (measurable_modifiedField_comp hΛ (measurableSet_localizationBox r k)
      (localizationBox_subset_ball hr hk) hG t x)

/-- **`P̃_r(t, x, ·)` is supported in `x + 12r□₀`** (inside the book's `x + 15r□₀`,
AKM.txt 21857-21858):
`ψ(x − z) ≠ 0` forces `|x_i − z_i| < 3r/4` and `ζ(y − z) ≠ 0` forces `|y_i − z_i| < 5r`. -/
theorem preLocalizedGreen_eq_zero (hΛ : 1 ≤ Λ) (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
    {r : ℝ} (hr : 0 < r) (a : CoefficientField d Λ) (t : ℝ) {x y : Vec d}
    (hy : y ∉ cube x (12 * r)) : preLocalizedGreen hΛ G r a t x y = 0 := by
  unfold preLocalizedGreen
  refine (tsum_congr fun k => ?_).trans tsum_zero
  by_cases hψ : ∃ i, 3 * r / 4 ≤ |(x - r • latticeShift k) i|
  · obtain ⟨i, hi⟩ := hψ
    rw [latticePartition_eq_zero hr hi, zero_mul, zero_mul]
  · push Not at hψ
    simp only [cube, mem_ofPred_eq, not_forall, not_lt] at hy
    obtain ⟨i, hi⟩ := hy
    have h1 := hψ i
    simp only [Pi.sub_apply] at h1
    have h2 : 5 * r ≤ |(y - r • latticeShift k) i| := by
      simp only [Pi.sub_apply]
      have := abs_sub_abs_le_abs_sub (y i - x i) ((r • latticeShift k) i - x i)
      have h3 : |(r • latticeShift k) i - x i| < 3 * r / 4 := by rw [abs_sub_comm]; exact h1
      have h4 : y i - x i - ((r • latticeShift k) i - x i) = y i - (r • latticeShift k) i := by ring
      rw [h4] at this
      linarith
    rw [latticeCutoff_eq_zero hr h2, mul_zero, zero_mul]

/-- **The localized Green function `P_r`**, AKM.txt 21852-21855: `P̃_r` normalized in `x` to unit
mass,
`P_r(t, x, y) = (∫ P̃_r(t, x', y) dx')⁻¹ P̃_r(t, x, y)`. -/
def localizedGreen (hΛ : 1 ≤ Λ) (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ) (r : ℝ)
    (a : CoefficientField d Λ) (t : ℝ) (x y : Vec d) : ℝ :=
  (∫ x', preLocalizedGreen hΛ G r a t x' y)⁻¹ * preLocalizedGreen hΛ G r a t x y

/-- The support of `P_r(t, x, ·)` is that of `P̃_r(t, x, ·)`: in `x + 12r□₀`. -/
theorem localizedGreen_eq_zero (hΛ : 1 ≤ Λ) (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
    {r : ℝ} (hr : 0 < r) (a : CoefficientField d Λ) (t : ℝ) {x y : Vec d}
    (hy : y ∉ cube x (12 * r)) : localizedGreen hΛ G r a t x y = 0 := by
  rw [localizedGreen, preLocalizedGreen_eq_zero hΛ G hr a t hy, mul_zero]

/-- **(9.12)**: `∫ P_r(t, x', y) dx' = 1` whenever the normalizer `∫ P̃_r(t, x', y) dx'` is
nonzero. -/
theorem integral_localizedGreen (hΛ : 1 ≤ Λ) (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
    (r : ℝ) (a : CoefficientField d Λ) (t : ℝ) (y : Vec d)
    (hN : ∫ x', preLocalizedGreen hΛ G r a t x' y ≠ 0) :
    ∫ x', localizedGreen hΛ G r a t x' y = 1 := by
  simp only [localizedGreen]
  rw [integral_const_mul, inv_mul_cancel₀ hN]

end QSH
