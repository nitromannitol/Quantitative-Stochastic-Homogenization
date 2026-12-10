import QuantitativeStochasticHomogenization.Ch09.Sec01.Lemma93Localization
import QuantitativeStochasticHomogenization.Ch09.Sec01.Lemma93Partition
import QuantitativeStochasticHomogenization.Ch01.Sec02.TestPoincare
import QuantitativeStochasticHomogenization.Ch04.Sec04.HeatKernelMass
import QuantitativeStochasticHomogenization.AppE.Statements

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

/-- **`P̃_r(t, x, y)` is `F(B_{9(d+1)r}(x))`-measurable**, jointly in `(a, y)` (in place of the
book's `F(x + 15r□₀)`, AKM.txt 21857-21858: the library's σ-algebras are indexed by balls, so a
ball `B_{9(d+1)r}(x) ⊇ x + 12r□₀` windows; the reindexing of `r`, 21712-21716, absorbs the factor
`9(d+1)`). -/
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
`P_r(t, x, y) = (∫ P̃_r(t, x', y) dx')⁻¹ P̃_r(t, x, y)`.

ROUTE DEVIATION (erratum L93-norm): the division by `N` is used only for `t ⩽ c(d, Λ) r²`, where
`|N − 1| ⩽ 1/2` by `abs_integral_preLocalizedGreen_sub_one_le`; for larger `t` (up to the
reindexed range) `P_r` is replaced by the deterministic kernel `φ_R(x − y)` (`bumpKernel`). -/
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

/-- `∑_{k ∈ window} ψ(x − rk) = 1`. -/
theorem sum_latticeWindowVec_latticePartition {r : ℝ} (hr : 0 < r) (x : Vec d) :
    ∑ k ∈ latticeWindowVec r x, latticePartition r (x - r • latticeShift k) = 1 :=
  (hasSum_sum_of_ne_finset_zero fun _ hk => latticePartition_sub_eq_zero hr.ne' hk).unique
    (hasSum_latticePartition hr x)

/-- `ψ(x − rk) ≠ 0` forces `|x_i − r k_i| < 3r/4`. -/
theorem abs_sub_lt_of_latticePartition_ne_zero {r : ℝ} (hr : 0 < r) {x : Vec d}
    {k : LatticeIndex d} (hk : latticePartition r (x - r • latticeShift k) ≠ 0) (i : Fin d) :
    |(x - r • latticeShift k) i| < 3 * r / 4 := by
  by_contra h
  exact hk (latticePartition_eq_zero hr (not_lt.1 h))

/-- **(9.18), pointwise part** (AKM.txt 21860-21866): from (E.7) for `P` and (9.15) for each
`P_{z,6r}` with `ψ(x − z) ≠ 0`,
`|P(t, x, y) − P̃_r(t, x, y)| ⩽ C t^{-d/2} exp(−(r² + |x − y|²)/(Ct))`.
Since `∑_z ψ(x − z) = 1`, `P − P̃_r = ∑_z ψ(x − z)((1 − ζ(y − z)) P + ζ(y − z)(P − P_{z,6r}))`; the
first term vanishes unless `|x − y| ⩾ 13r/4`, where (E.7) gives the factor `exp(−r²/(Ct))`. -/
theorem abs_green_sub_preLocalizedGreen_le (hΛ : 1 ≤ Λ)
    (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ) {r : ℝ} (hr : 0 < r)
    (a : CoefficientField d Λ) {t : ℝ} (ht : 0 < t) {x y : Vec d} {C₀ C₁ : ℝ} (hC₀ : 0 < C₀)
    (hC₁ : 0 < C₁)
    (hE7 : |G a t x y| ≤ C₀ * t ^ (-(d : ℝ) / 2) * Real.exp (-euclideanSq (x - y) / (C₀ * t)))
    (h915 : ∀ k ∈ latticeWindowVec r x, latticePartition r (x - r • latticeShift k) ≠ 0 →
      |G a t x y - G (modifiedField hΛ (measurableSet_localizationBox r k) a) t x y| ≤
        C₁ * t ^ (-(d : ℝ) / 2) * Real.exp (-(r ^ 2 + euclideanSq (x - y)) / (C₁ * t))) :
    |G a t x y - preLocalizedGreen hΛ G r a t x y| ≤
      (C₀ + C₁) * t ^ (-(d : ℝ) / 2) *
        Real.exp (-(r ^ 2 + euclideanSq (x - y)) / (max (2 * C₀) C₁ * t)) := by
  set M := max (2 * C₀) C₁ with hM
  set T := t ^ (-(d : ℝ) / 2)
  set A := r ^ 2 + euclideanSq (x - y)
  set E := Real.exp (-A / (M * t))
  have hT : 0 ≤ T := Real.rpow_nonneg ht.le _
  have hsq : 0 ≤ euclideanSq (x - y) :=
    Finset.sum_nonneg (s := Finset.univ) fun i _ => mul_self_nonneg ((x - y) i)
  have hA : 0 ≤ A := by positivity
  have hMpos : 0 < M := lt_of_lt_of_le hC₁ (le_max_right _ _)
  -- exponents
  have hE1 : Real.exp (-A / (C₁ * t)) ≤ E := by
    refine Real.exp_le_exp.2 ?_
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left hA (by positivity)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) ht.le)
  set W := latticeWindowVec r x
  set ψ : LatticeIndex d → ℝ := fun k => latticePartition r (x - r • latticeShift k)
  set ζ : LatticeIndex d → ℝ := fun k => latticeCutoff r (y - r • latticeShift k)
  set Gk : LatticeIndex d → ℝ := fun k =>
    G (modifiedField hΛ (measurableSet_localizationBox r k) a) t x y
  have hP : preLocalizedGreen hΛ G r a t x y = ∑ k ∈ W, ψ k * ζ k * Gk k :=
    preLocalizedGreen_eq_sum hΛ G hr.ne' a t x y
  have hdiff : G a t x y - preLocalizedGreen hΛ G r a t x y =
      ∑ k ∈ W, ψ k * (G a t x y - ζ k * Gk k) := by
    rw [hP]
    have h1 : G a t x y = ∑ k ∈ W, ψ k * G a t x y := by
      rw [← Finset.sum_mul, sum_latticeWindowVec_latticePartition hr x, one_mul]
    conv_lhs => rw [h1]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hterm : ∀ k ∈ W, |ψ k * (G a t x y - ζ k * Gk k)| ≤ ψ k * ((C₀ + C₁) * T * E) := by
    intro k hk
    have hψ0 : 0 ≤ ψ k := latticePartition_nonneg _ _
    rw [abs_mul, abs_of_nonneg hψ0]
    by_cases hψ : ψ k = 0
    · rw [hψ, zero_mul, zero_mul]
    refine mul_le_mul_of_nonneg_left ?_ hψ0
    have hζ0 : 0 ≤ ζ k := latticeCutoff_nonneg _ _
    have hζ1 : ζ k ≤ 1 := latticeCutoff_le_one _ _
    have hsplit : G a t x y - ζ k * Gk k = (1 - ζ k) * G a t x y + ζ k * (G a t x y - Gk k) := by
      ring
    have hB : |G a t x y - Gk k| ≤ C₁ * T * E :=
      (h915 k hk hψ).trans (mul_le_mul_of_nonneg_left hE1 (by positivity))
    have hfar : (1 - ζ k) * |G a t x y| ≤ C₀ * T * E := by
      by_cases hζ : ζ k = 1
      · rw [hζ, sub_self, zero_mul]; positivity
      have hnot : y - r • latticeShift k ∉ cube 0 (8 * r) := fun hin =>
        hζ (latticeCutoff_eq_one hr hin)
      simp only [cube, mem_ofPred_eq, not_forall, not_lt, Pi.zero_apply, sub_zero] at hnot
      obtain ⟨i, hi⟩ := hnot
      have hxi := abs_sub_lt_of_latticePartition_ne_zero hr hψ i
      have hfi : 13 * r / 4 ≤ |(x - y) i| := by
        simp only [Pi.sub_apply] at hi hxi ⊢
        have := abs_sub_abs_le_abs_sub (y i - (r • latticeShift k) i)
          (x i - (r • latticeShift k) i)
        have h4 : y i - (r • latticeShift k) i - (x i - (r • latticeShift k) i) = -(x i - y i) := by
          ring
        rw [h4, abs_neg] at this
        linarith
      have hr2 : r ^ 2 ≤ euclideanSq (x - y) := by
        have h1 : (x - y) i * (x - y) i ≤ euclideanSq (x - y) :=
          show _ ≤ ∑ j, (x - y) j * (x - y) j from
            Finset.single_le_sum (f := fun j => (x - y) j * (x - y) j)
              (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
        have h2 : r ^ 2 ≤ (x - y) i * (x - y) i := by
          rw [← abs_mul_abs_self]; nlinarith [abs_nonneg ((x - y) i)]
        linarith
      have hexp : Real.exp (-euclideanSq (x - y) / (C₀ * t)) ≤ E := by
        refine Real.exp_le_exp.2 ?_
        rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by positivity)]
        have hM2 : 2 * C₀ ≤ M := le_max_left _ _
        have : A ≤ 2 * euclideanSq (x - y) := by simp only [A]; linarith
        calc A * (C₀ * t) ≤ 2 * euclideanSq (x - y) * (C₀ * t) :=
              mul_le_mul_of_nonneg_right this (by positivity)
          _ = euclideanSq (x - y) * (2 * C₀ * t) := by ring
          _ ≤ euclideanSq (x - y) * (M * t) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hM2 ht.le) hsq
      calc (1 - ζ k) * |G a t x y| ≤ 1 * |G a t x y| :=
            mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ ≤ C₀ * T * E := by
            rw [one_mul]
            exact hE7.trans (mul_le_mul_of_nonneg_left hexp (by positivity))
    calc |G a t x y - ζ k * Gk k|
        ≤ |(1 - ζ k) * G a t x y| + |ζ k * (G a t x y - Gk k)| := by
          rw [hsplit]; exact abs_add_le _ _
      _ = (1 - ζ k) * |G a t x y| + ζ k * |G a t x y - Gk k| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - ζ k),
            abs_of_nonneg hζ0]
      _ ≤ C₀ * T * E + 1 * (C₁ * T * E) := by
          gcongr
      _ = (C₀ + C₁) * T * E := by ring
  rw [hdiff]
  calc |∑ k ∈ W, ψ k * (G a t x y - ζ k * Gk k)|
      ≤ ∑ k ∈ W, |ψ k * (G a t x y - ζ k * Gk k)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ W, ψ k * ((C₀ + C₁) * T * E) := Finset.sum_le_sum hterm
    _ = (C₀ + C₁) * T * E := by
        rw [← Finset.sum_mul, sum_latticeWindowVec_latticePartition hr x, one_mul]

/-- `∫ P(t, x', y) dx' = 1` for a parabolic Green function (from (E.4), `P ⩾ 0`). -/
theorem integral_green_fst {a : CoefficientField d Λ} {P : ℝ → Vec d → Vec d → ℝ}
    {DxP DyP : ℝ → Vec d → Vec d → Vec d} (hP : IsParabolicGreenFunction a P DxP DyP) {t : ℝ}
    (ht : 0 < t) (y : Vec d) : ∫ x', P t x' y = 1 := by
  have hcont : Continuous fun x' => P t x' y := by
    refine continuous_iff_continuousAt.2 fun x' => ?_
    have h := hP.continuousOn (t, x', y) ⟨ht, mem_univ _⟩
    have hmem : ∀ z : Vec d, ((t, z, y) : ℝ × Vec d × Vec d) ∈ Ioi (0 : ℝ) ×ˢ (univ : Set _) :=
      fun _ => ⟨ht, mem_univ _⟩
    exact (h.continuousAt (prod_mem_nhds (Ioi_mem_nhds ht) Filter.univ_mem)).comp
      (f := fun z : Vec d => ((t, z, y) : ℝ × Vec d × Vec d))
      (by fun_prop)
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun x' => hP.nonneg t ht x' y) hcont.aestronglyMeasurable]
  have h := hP.mass_fst t ht y
  have : (fun x' => ENNReal.ofReal (P t x' y)) = fun x' => ENNReal.ofReal |P t x' y| := by
    funext x'; rw [abs_of_nonneg (hP.nonneg t ht x' y)]
  rw [this, h, ENNReal.toReal_one]

/-- **The normalizer is close to one** (AKM.txt 21945-21958): if `|P − P̃_r| ⩽ B t^{-d/2}
exp(−(r² + |x' − y|²)/(Mt))` for every `x'`, then
`|∫ P̃_r(t, x', y) dx' − 1| ⩽ B (πM)^{d/2} exp(−r²/(Mt))`.

ROUTE DEVIATION (erratum L93-norm): this keeps `N` in `[1/2, 3/2]` only for `t ⩽ c(d, Λ) r²`; the
proof uses the division by `N` there and the deterministic kernel `φ_R(x − y)` for larger `t`. -/
theorem abs_integral_preLocalizedGreen_sub_one_le (hΛ : 1 ≤ Λ)
    (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ) (r : ℝ) (a : CoefficientField d Λ)
    {DxP DyP : ℝ → Vec d → Vec d → Vec d} (hP : IsParabolicGreenFunction a (G a) DxP DyP) {t : ℝ}
    (ht : 0 < t) (y : Vec d) {B M : ℝ} (hM : 0 < M)
    (hint : Integrable fun x' => preLocalizedGreen hΛ G r a t x' y)
    (hbound : ∀ x', |G a t x' y - preLocalizedGreen hΛ G r a t x' y| ≤
      B * t ^ (-(d : ℝ) / 2) * Real.exp (-(r ^ 2 + euclideanSq (x' - y)) / (M * t))) :
    |(∫ x', preLocalizedGreen hΛ G r a t x' y) - 1| ≤
      B * (Real.pi * M) ^ ((d : ℝ) / 2) * Real.exp (-r ^ 2 / (M * t)) := by
  have hb : 0 < 1 / (M * t) := by positivity
  have hgauss : Integrable fun x' : Vec d =>
      B * t ^ (-(d : ℝ) / 2) * Real.exp (-(r ^ 2 + euclideanSq (x' - y)) / (M * t)) := by
    have h1 := (integrable_exp_neg_mul_euclideanSq (d := d) hb).comp_sub_right y
    refine (h1.const_mul (B * t ^ (-(d : ℝ) / 2) * Real.exp (-r ^ 2 / (M * t)))).congr
      (Filter.Eventually.of_forall fun x' => ?_)
    dsimp only
    rw [show Real.exp (-(r ^ 2 + euclideanSq (x' - y)) / (M * t)) =
        Real.exp (-r ^ 2 / (M * t)) * Real.exp (-(1 / (M * t)) * euclideanSq (x' - y)) by
          rw [← Real.exp_add]; congr 1; ring]
    ring
  have hG1 := integral_green_fst hP ht y
  have hGint : Integrable fun x' => G a t x' y := by
    refine Integrable.of_integral_ne_zero ?_
    rw [hG1]; exact one_ne_zero
  calc |(∫ x', preLocalizedGreen hΛ G r a t x' y) - 1|
      = |∫ x', (G a t x' y - preLocalizedGreen hΛ G r a t x' y)| := by
        rw [integral_sub hGint hint, hG1, abs_sub_comm]
    _ ≤ ∫ x', |G a t x' y - preLocalizedGreen hΛ G r a t x' y| := abs_integral_le_integral_abs
    _ ≤ ∫ x', B * t ^ (-(d : ℝ) / 2) * Real.exp (-(r ^ 2 + euclideanSq (x' - y)) / (M * t)) :=
        integral_mono (hGint.sub hint).abs hgauss hbound
    _ = B * t ^ (-(d : ℝ) / 2) * Real.exp (-r ^ 2 / (M * t)) *
          ∫ x' : Vec d, Real.exp (-(1 / (M * t)) * euclideanSq (x' - y)) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x' => ?_)
        dsimp only
        rw [show Real.exp (-(r ^ 2 + euclideanSq (x' - y)) / (M * t)) =
            Real.exp (-r ^ 2 / (M * t)) * Real.exp (-(1 / (M * t)) * euclideanSq (x' - y)) by
          rw [← Real.exp_add]; congr 1; ring]
        ring
    _ = B * (Real.pi * M) ^ ((d : ℝ) / 2) * Real.exp (-r ^ 2 / (M * t)) := by
        rw [integral_sub_right_eq_self (fun x' : Vec d =>
          Real.exp (-(1 / (M * t)) * euclideanSq x')) y, integral_exp_neg_mul_euclideanSq hb]
        have hpt : (Real.pi / (1 / (M * t))) ^ ((d : ℝ) / 2) =
            (Real.pi * M) ^ ((d : ℝ) / 2) * t ^ ((d : ℝ) / 2) := by
          rw [one_div, div_inv_eq_mul, ← mul_assoc, Real.mul_rpow (by positivity) ht.le]
        rw [hpt]
        have htt : t ^ (-(d : ℝ) / 2) * t ^ ((d : ℝ) / 2) = 1 := by
          rw [← Real.rpow_add ht, show -(d : ℝ) / 2 + d / 2 = 0 by ring, Real.rpow_zero]
        calc B * t ^ (-(d : ℝ) / 2) * Real.exp (-r ^ 2 / (M * t)) *
              ((Real.pi * M) ^ ((d : ℝ) / 2) * t ^ ((d : ℝ) / 2))
            = B * (Real.pi * M) ^ ((d : ℝ) / 2) * Real.exp (-r ^ 2 / (M * t)) *
                (t ^ (-(d : ℝ) / 2) * t ^ ((d : ℝ) / 2)) := by ring
          _ = _ := by rw [htt, mul_one]

/-- **(9.20), the normalization step** (AKM.txt 21900-21906): when the normalizer
`N = ∫ P̃_r(t, x', y) dx'` satisfies `|N − 1| ⩽ 1/2`,
`|P̃_r(t, x, y) − P_r(t, x, y)| ⩽ 2 |N − 1| |P̃_r(t, x, y)|`. -/
theorem abs_preLocalizedGreen_sub_localizedGreen_le (hΛ : 1 ≤ Λ)
    (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ) (r : ℝ) (a : CoefficientField d Λ)
    (t : ℝ) (x y : Vec d)
    (hN : |(∫ x', preLocalizedGreen hΛ G r a t x' y) - 1| ≤ 1 / 2) :
    |preLocalizedGreen hΛ G r a t x y - localizedGreen hΛ G r a t x y| ≤
      2 * |(∫ x', preLocalizedGreen hΛ G r a t x' y) - 1| *
        |preLocalizedGreen hΛ G r a t x y| := by
  set N := ∫ x', preLocalizedGreen hΛ G r a t x' y
  set p := preLocalizedGreen hΛ G r a t x y
  have hN0 : 1 / 2 ≤ N := by linarith [(abs_le.1 hN).1]
  have hNpos : 0 < N := by linarith
  have h1 : p - localizedGreen hΛ G r a t x y = (N - 1) / N * p := by
    show p - N⁻¹ * p = (N - 1) / N * p
    field_simp
  rw [h1, abs_mul, abs_div, abs_of_pos hNpos]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [div_le_iff₀ hNpos]
  nlinarith [abs_nonneg (N - 1)]

end QSH
