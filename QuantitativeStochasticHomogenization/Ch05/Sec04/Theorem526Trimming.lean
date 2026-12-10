import QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem526CellSums

/-!
# Theorem 5.26, step 8: the trimming (5.125)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Theorem 5.26, (5.125): "By a very similar reasoning, using part (ii) of Lemma 5.29
instead of part (i), we also have" that replacing each cube `□_{r^κ}(z)` by the trimmed cube
`□̃_{r^κ}(z)` in `Σ_z g(z, r) ∫_{□_{r^κ}(z)} J₁^{(δ)}(y, r^{η₁}) dy` costs `O_s(C r^{d/2 - ε})`
before the normalization `r^{-d/2}`.

The trimming is that of the ruling (`TrimmedBlocks.lean`): each side is moved in by
`w = trimWidth δ t₁ = 2 t₁^{1+δ} + 2`, so that the trimmed blocks are independent. The removed
frame `□_L(Lk) \ □̃` has width at most `L^β` when `2w ≤ L^β`, and Lemma 5.29 (ii)
(`blockBoundary_holds`) bounds its block by `O_s(C L^{-d/2 - (1-β)/2})`. As in step 7
(`exists_centeredOsBound_tsum_cellDiff526`), the summand is `|g(Lk)| ≤ ∫ |f(x/r)| Φ(t, x - Lk)`
times `L^d` times this block, Lemma A.9 centers it and Lemma A.12 sums the cells; the squares of
the factors sum to at most `(e⁵/L)^d r^d ∫ f²` (`summable_and_tsum_sq_integral_heat_lattice_le`).
The result is `O_s(C L^{-(1-β)/2} (r^d ∫ f²)^{1/2})`; with `L = r^κ` this is the book's
`O_s(C r^{d/2 - ε})`, `ε = κ(1 - β)/2`.
-/

open MeasureTheory Filter Topology

noncomputable section

namespace QSH

variable {d : ℕ} {Λ δ γ α σ θ C₀ : ℝ}

/-- `|g(y, r)| ≤ ∫ |f(x/r)| Φ(t, x - y) dx`. -/
theorem abs_weight526_le_526 (f : Vec d → ℝ) (r : ℝ) {t : ℝ} (ht : 0 < t) (y : Vec d) :
    |weight526 f r t y| ≤ ∫ x, |f (r⁻¹ • x)| * euclideanHeatKernel t (x - y) := by
  unfold weight526
  refine abs_integral_le_integral_abs.trans (le_of_eq ?_)
  congr 1
  funext x
  rw [abs_mul, abs_of_nonneg (euclideanHeatKernel_nonneg ht.le _)]

/-- **The summand of (5.125)**: `g(Lk, r) ∫_{□_L(Lk) \ □̃} J̄₁^{(δ)}(y, t₁, p, q) dy`, over the
frame removed by the trimming of width `w` (`trimmedCube`). -/
def frameTerm526 (P : Measure (CoefficientField d Λ)) (W : LocalizedFamily d Λ δ γ α σ θ C₀)
    (f : Vec d → ℝ) (r t t₁ L w : ℝ) (p q : Vec d) (k : LatticeIndex d)
    (a : CoefficientField d Λ) : ℝ :=
  weight526 f r t (L • latticeShift k) *
    ∫ y in cube (L • latticeShift k) L \ trimmedCube (L • latticeShift k) L w,
      centeredJ1 P W t₁ p q a y

/-- The integral of `J̄₁^{(δ)}` over a frame `□_R(z) \ S` is `R^d` times the block of (5.90)
with the weight `1_{□_R(z) \ S}`. -/
private theorem setIntegral_diff_eq_centeredBlock_526 (P : Measure (CoefficientField d Λ))
    (W : LocalizedFamily d Λ δ γ α σ θ C₀) (t : ℝ) (p q : Vec d) (a : CoefficientField d Λ)
    (z : Vec d) {R : ℝ} (hR : 0 < R) {S : Set (Vec d)} (hS : MeasurableSet S) :
    ∫ x in cube z R \ S, centeredJ1 P W t p q a x = R ^ (d : ℝ) *
      centeredBlock P (familyJ1 W) a z R t ((cube z R \ S).indicator fun _ => 1) p q := by
  unfold centeredBlock
  rw [← mul_assoc, ← Real.rpow_add hR, add_neg_cancel, Real.rpow_zero, one_mul]
  have e : ∀ x, (cube z R \ S).indicator (fun _ => (1 : ℝ)) x *
      (familyJ1 W a x t p q - ∫ a', familyJ1 W a' x t p q ∂P) =
      (cube z R \ S).indicator (centeredJ1 P W t p q a) x := by
    intro x
    by_cases hx : x ∈ cube z R \ S <;> simp [hx, centeredJ1]
  simp_rw [e]
  rw [setIntegral_indicator ((measurableSet_cube z R).diff hS),
    Set.inter_eq_right.mpr Set.sdiff_subset]

private theorem rpow_mul_rpow_frame_sq_526 {L : ℝ} (hL : 0 < L) (e : ℝ) :
    (L ^ (d : ℝ) * L ^ (-(d : ℝ) / 2 - e)) ^ 2 = L ^ d * (L ^ (-e)) ^ 2 := by
  rw [← Real.rpow_add hL, ← Real.rpow_natCast (L ^ _) 2, ← Real.rpow_mul hL.le,
    ← Real.rpow_natCast (L ^ (-e)) 2, ← Real.rpow_mul hL.le, ← Real.rpow_natCast L d,
    ← Real.rpow_add hL]
  congr 1
  push_cast
  ring

/-- **(5.125)**, step 8 of the proof of Theorem 5.26, with the trimming of the ruling: for
`β ∈ [0, 1]`, `L^{βη₁} ≤ t₁ ≤ L^{β/(1+δ)}` (Lemma 5.29 (ii)) and a trimming width `w` with
`2w ≤ L^β`, the sum over the cells of `g(Lk, r) ∫_{□_L(Lk) \ □̃} J̄₁^{(δ)}(·, t₁, p, q)` converges
for every field and is `O_s(C L^{-(1-β)/2} (r^d ∫ f²)^{1/2})`. The hypotheses
`2 t₁^{1+δ} ≤ L` (the dependence sets within the neighbouring cells) and `L² ≤ 4t` (the lattice
sum of the heat kernel) hold for `r` large by (5.121). -/
theorem exists_centeredOsBound_tsum_frameTerm526 {s η β : ℝ} (hd : 2 ≤ d) (hΛ : 1 < Λ)
    (hw : BlockWindow d s δ γ η) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) {C' : ℝ}
    (hc : LocalizationConstants d δ γ α σ θ C₀ C') :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ W : LocalizedFamily d Λ δ γ α σ θ C₀, IsLocalization P s δ γ α σ θ C₀ C' W →
      ∀ p q : Vec d, euclideanNorm p < 1 → euclideanNorm q < 1 →
      ∀ f : Vec d → ℝ, Measurable f → (∀ x, |f x| ≤ 1) → Integrable f → 0 < ∫ x, |f x| →
      ∀ r t t₁ L w : ℝ, 0 < r → 1 ≤ L → 2 ≤ t₁ → L ^ (β * η) ≤ t₁ → t₁ ≤ L ^ (β / (1 + δ)) →
        2 * w ≤ L ^ β → 2 * localizationOuterRadius δ t₁ ≤ L → L ^ 2 ≤ 4 * t →
      (∀ a, Summable fun k => frameTerm526 P W f r t t₁ L w p q k a) ∧
      CenteredOsBound P (fun a => ∑' k, frameTerm526 P W f r t t₁ L w p q k a) s
        (C * L ^ (-((1 - β) / 2)) * Real.sqrt (r ^ d * ∫ x, f x ^ 2)) := by
  obtain ⟨Cb, hCb, hB⟩ := blockBoundary_holds d hd Λ s δ γ η hΛ hw β hβ0 hβ1 α σ θ C₀ C' hc
  obtain ⟨C9, hC9, hA9⟩ := exists_centeredOsBound_of_osBound_abs hw.1 hw.2.1.le
  have hse : 0 < Real.sqrt (Real.exp 5 ^ d) := Real.sqrt_pos.2 (by positivity)
  have hs4 : 0 < Real.sqrt (2 * 4 ^ d) := Real.sqrt_pos.2 (by positivity)
  refine ⟨Real.sqrt (2 * 4 ^ d) * C9 * Cb * Real.sqrt (Real.exp 5 ^ d), by positivity, ?_⟩
  intro P hP W hW p q hp hq f hfm hf1 hf hf0 r t t₁ L w hr hL ht₁ hLt₁ ht₁L hwL hρL hLt
  have := hP.1
  obtain ⟨-, -, -, hσc, -, hθc, -, hC₀c, -⟩ := hc
  have hΛ0 : 0 ≤ Λ := by linarith
  have hL0 : 0 < L := by linarith
  have ht : 0 < t := by nlinarith [sq_nonneg L]
  set z : LatticeIndex d → Vec d := fun k => L • latticeShift k with hzdef
  set S : LatticeIndex d → Set (Vec d) := fun k => cube (z k) L \ trimmedCube (z k) L w
    with hSdef
  have hSm : ∀ k, MeasurableSet (S k) := fun k =>
    (measurableSet_cube _ _).diff (measurableSet_trimmedCube _ _ _)
  have hSfin : ∀ k, volume (S k) < ⊤ := fun k =>
    (measure_mono Set.sdiff_subset).trans_lt (volume_cube_lt_top _ _)
  set ψ : LatticeIndex d → Vec d → ℝ := fun k => (S k).indicator fun _ => 1 with hψdef
  have hψm : ∀ k, Measurable (ψ k) := fun k => measurable_const.indicator (hSm k)
  have hψ1 : ∀ k y, |ψ k y| ≤ 1 := fun k y => by
    by_cases hy : y ∈ S k <;> simp [hψdef, hy]
  have hψs : ∀ k, Function.support (ψ k) ⊆ cube (z k) L \ cube (z k) (L - L ^ β) := by
    intro k y hy
    have hy' : y ∈ S k := by
      by_contra h
      exact hy (by simp [hψdef, h])
    refine ⟨hy'.1, fun h => hy'.2 ?_⟩
    exact cube_subset_cube_of_le (z k) (by linarith) h
  -- the factors `|g(Lk)| ≤ I'_k`
  set I' : LatticeIndex d → ℝ := fun k =>
    ∫ x, |f (r⁻¹ • x)| * euclideanHeatKernel t (x - L • latticeShift k) with hI'def
  have hI' : ∀ k, 0 < I' k := fun k => integral_abs_comp_mul_heat_pos_526 hf hf0 hr ht _
  have hg : ∀ k, |weight526 f r t (z k)| ≤ I' k := fun k => abs_weight526_le_526 f r ht (z k)
  -- locality and centering of the summands
  have hloc : ∀ k, Measurable[localSigma (euclideanThickening (localizationOuterRadius δ t₁)
      (S k))] (fun a => frameTerm526 P W f r t t₁ L w p q k a) := fun k =>
    (measurable_setIntegral_centeredJ1_localSigma hΛ0 hσc hθc hC₀c W P t₁ p q
      (hSm k)).const_mul _
  have hXm : ∀ k, Measurable fun a => frameTerm526 P W f r t t₁ L w p q k a := fun k =>
    (hloc k).mono (localSigma_le_measurableSpace _) le_rfl
  have hmean : ∀ k, ∫ a, frameTerm526 P W f r t t₁ L w p q k a ∂P = 0 := fun k => by
    have h := integral_setIntegral_mul_centeredJ1_526 hΛ0 hσc hθc hC₀c W P t₁ p q (hSfin k)
      (φ := fun _ => 1) measurable_const (fun _ => by norm_num)
    simp only [one_mul] at h
    unfold frameTerm526
    rw [integral_const_mul]
    exact (congrArg _ h).trans (mul_zero _)
  -- Lemma 5.29 (ii) and Lemma A.9 on each cell
  set Θ : LatticeIndex d → ℝ := fun k =>
    C9 * (I' k * L ^ (d : ℝ) * (Cb * L ^ (-(d : ℝ) / 2 - (1 - β) / 2))) with hΘdef
  have hcob : ∀ k, CenteredOsBound P (fun a => frameTerm526 P W f r t t₁ L w p q k a) s
      (Θ k) := by
    intro k
    have hLd : 0 < L ^ (d : ℝ) := Real.rpow_pos_of_pos hL0 _
    have hpos : 0 < I' k * L ^ (d : ℝ) := mul_pos (hI' k) hLd
    have h := (hB P hP W hW L t₁ hL ht₁ hLt₁ ht₁L (z k) p q hp hq (ψ k) (hψm k) (hψ1 k)
      (hψs k)).const_mul hpos
    refine hA9 P _ _ (hXm k) ?_ (hmean k)
    refine h.of_le (continuous_abs.measurable.comp (hXm k)) fun a => ?_
    rw [frameTerm526, setIntegral_diff_eq_centeredBlock_526 P W t₁ p q a (z k) hL0
      (measurableSet_trimmedCube _ _ _), abs_mul, abs_mul, abs_of_pos hLd, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hg k) hLd.le) (abs_nonneg _)
  -- the pathwise series converges
  have hfr : Integrable fun x : Vec d => f (r⁻¹ • x) := hf.comp_smul (inv_ne_zero hr.ne')
  obtain ⟨hIsum, -⟩ := summable_and_tsum_integral_heat_lattice_le_526 hL0 ht hLt hfr
  have hpath : ∀ a, Summable fun k => frameTerm526 P W f r t t₁ L w p q k a := by
    intro a
    refine Summable.of_norm_bounded (hIsum.mul_right (linearCoefficient d Λ p q ^ 2 * L ^ d))
      fun k => ?_
    rw [frameTerm526, norm_mul, Real.norm_eq_abs]
    refine mul_le_mul (hg k) ?_ (norm_nonneg _) (hI' k).le
    have h := norm_setIntegral_le_of_norm_le_const (hSfin k)
      (f := fun y => centeredJ1 P W t₁ p q a y) (C := linearCoefficient d Λ p q ^ 2)
      fun y _ => by
        rw [Real.norm_eq_abs]
        exact abs_centeredJ1_le_526 hΛ0 W P t₁ p q a y
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    calc volume.real (S k) ≤ volume.real (cube (z k) L) :=
          measureReal_mono Set.sdiff_subset (volume_cube_lt_top _ _).ne
      _ = L ^ d := by rw [measureReal_def, toReal_volume_cube _ hL0.le]
  -- Lemma A.12 over the cells
  have hUc : ∀ k, ∀ x ∈ euclideanThickening (localizationOuterRadius δ t₁) (S k),
      ∀ i, |x i - L * k i| < L := by
    intro k x hx i
    obtain ⟨y, hy, hxy⟩ := hx
    have h1 := abs_lt.1 ((abs_apply_le_euclideanNorm (x - y) i).trans_lt hxy)
    have h2 := abs_lt.1 (hy.1 i)
    simp only [Pi.sub_apply, hzdef, Pi.smul_apply, latticeShift, smul_eq_mul] at h1 h2
    rw [abs_lt]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hLpow := rpow_mul_rpow_frame_sq_526 (d := d) hL0 ((1 - β) / 2)
  have hΘsq : ∀ k, Θ k ^ 2 =
      (C9 * Cb) ^ 2 * L ^ d * (L ^ (-((1 - β) / 2))) ^ 2 * I' k ^ 2 := fun k => by
    calc Θ k ^ 2 = (C9 * Cb) ^ 2 *
          (L ^ (d : ℝ) * L ^ (-(d : ℝ) / 2 - (1 - β) / 2)) ^ 2 * I' k ^ 2 := by
          simp only [hΘdef]; ring
      _ = _ := by rw [hLpow]; ring
  have hf2 : Integrable fun x => f x ^ 2 :=
    hf.abs.mono' (hfm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_pow, sq]
      exact mul_le_of_le_one_left (abs_nonneg _) (hf1 x))
  have hfr2 : Integrable fun x : Vec d => f (r⁻¹ • x) ^ 2 := hf2.comp_smul (inv_ne_zero hr.ne')
  obtain ⟨hsum2, htsum2⟩ := summable_and_tsum_sq_integral_heat_lattice_le hL0 ht hLt
    hfr.aestronglyMeasurable hfr2
  have hsc : ∫ x : Vec d, f (r⁻¹ • x) ^ 2 = r ^ d * ∫ x, f x ^ 2 := by
    rw [Measure.integral_comp_inv_smul_of_nonneg volume (fun x => f x ^ 2) hr.le,
      Module.finrank_fin_fun, smul_eq_mul]
  rw [hsc] at htsum2
  have hΘsum : Summable fun k => Θ k ^ 2 := by
    simp_rw [hΘsq]
    exact hsum2.mul_left _
  have hA12 := centeredOsBound_tsum_cells_526 hP.hasUnitRange monotone_localSigma hL
    (U := fun k => euclideanThickening (localizationOuterRadius δ t₁) (S k))
    (fun k => measurableSet_euclideanThickening _ _) hUc hloc hcob hΘsum hpath
  refine ⟨hpath, hA12.mono_scale ?_⟩
  -- the scale
  have hX0 : 0 ≤ r ^ d * ∫ x, f x ^ 2 :=
    mul_nonneg (pow_nonneg hr.le _) (integral_nonneg fun _ => sq_nonneg _)
  set A : ℝ := C9 * Cb * Real.sqrt (Real.exp 5 ^ d) * L ^ (-((1 - β) / 2)) *
    Real.sqrt (r ^ d * ∫ x, f x ^ 2) with hA
  have hA0 : 0 ≤ A := by positivity
  have hB2 : ∑' k, Θ k ^ 2 ≤ A ^ 2 := by
    have e2 := Real.sq_sqrt (pow_nonneg (Real.exp_pos 5).le d)
    have e4 := Real.sq_sqrt hX0
    have hA2 : A ^ 2 = (C9 * Cb) ^ 2 * Real.sqrt (Real.exp 5 ^ d) ^ 2 *
        (L ^ (-((1 - β) / 2))) ^ 2 * Real.sqrt (r ^ d * ∫ x, f x ^ 2) ^ 2 := by
      rw [hA]; ring
    calc ∑' k, Θ k ^ 2 = (C9 * Cb) ^ 2 * L ^ d * (L ^ (-((1 - β) / 2))) ^ 2 *
          ∑' k, I' k ^ 2 := by
          simp_rw [hΘsq]
          exact tsum_mul_left
      _ ≤ (C9 * Cb) ^ 2 * L ^ d * (L ^ (-((1 - β) / 2))) ^ 2 *
          ((Real.exp 5 / L) ^ d * (r ^ d * ∫ x, f x ^ 2)) :=
          mul_le_mul_of_nonneg_left htsum2 (by positivity)
      _ = A ^ 2 := by
          have hLd : L ^ d ≠ 0 := pow_ne_zero _ hL0.ne'
          rw [hA2, e2, e4, div_pow]
          field_simp
  have hsq := Real.sqrt_le_sqrt hB2
  rw [Real.sqrt_sq hA0] at hsq
  calc Real.sqrt (2 * 4 ^ d) * Real.sqrt (∑' k, Θ k ^ 2) ≤ Real.sqrt (2 * 4 ^ d) * A :=
        mul_le_mul_of_nonneg_left hsq hs4.le
    _ = _ := by rw [hA]; ring

end QSH
