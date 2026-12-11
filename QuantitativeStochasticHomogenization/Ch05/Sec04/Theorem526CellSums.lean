import QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem526Reduction
import QuantitativeStochasticHomogenization.AppA.OsNotationCountable
import QuantitativeStochasticHomogenization.Ch05.Sec04.Proposition525InductionBlocks

/-!
# Theorem 5.26, step 7: Lemma A.12 for the series of the cell integrals

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Theorem 5.26, (5.124): "each summand on the right-hand side of (5.122) is
`F(2r^κ)`-measurable. By Lemmas 5.29(i), A.9 and A.12, we get" a bound
`𝒪_s(C (Σ_z θ_z²)^{1/2})` for a sum over the infinite lattice `r^κ ℤ^d`.

Lemma A.12 for a countable lattice (`exists_l2Sum_centeredOsBound_lattice`) bounds the `L²(P)`
limit `S` of the finite partial sums. The quantity of (5.124) is the pathwise series
`Σ_k X_k(ω)`; when it converges for every `ω`, it agrees with `S` almost surely (a subsequence of
the partial sums converges almost surely to `S`), and the bound passes to it
(`centeredOsBound_tsum_cells_526`). This identification is a fill: the print sums the bounds.
-/

open MeasureTheory Filter Topology

noncomputable section

namespace QSH

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Lemma A.12 for the pathwise series** of centered variables `X_k`, `k ∈ ℤ^d`, each
measurable for the field on a set `U_k` within distance `L` (in every coordinate) of `L k`, and
`X_k = 𝒪_s(θ_k)` with `Σ θ_k² < ∞`: if `Σ_k X_k(ω)` converges for every `ω`, then
`Σ_k X_k = 𝒪_s((2 · 4^d)^{1/2} (Σ_k θ_k²)^{1/2})`. -/
theorem centeredOsBound_tsum_cells_526 [IsProbabilityMeasure P] {d : ℕ}
    {F : Set (Vec d) → MeasurableSpace Ω} (hF : HasUnitRange P F) (hmono : Monotone F)
    {L : ℝ} (hL : 1 ≤ L) {U : (Fin d → ℤ) → Set (Vec d)} (hU : ∀ k, MeasurableSet (U k))
    (hUc : ∀ k, ∀ x ∈ U k, ∀ i, |x i - L * k i| < L)
    {X : (Fin d → ℤ) → Ω → ℝ} {s : ℝ} {θ : (Fin d → ℤ) → ℝ}
    (hXloc : ∀ k, Measurable[F (U k)] (X k)) (hX : ∀ k, CenteredOsBound P (X k) s (θ k))
    (hθ : Summable fun k => θ k ^ 2) (hsum : ∀ ω, Summable fun k => X k ω) :
    CenteredOsBound P (fun ω => ∑' k, X k ω) s
      (Real.sqrt (2 * 4 ^ d) * Real.sqrt (∑' k, θ k ^ 2)) := by
  obtain ⟨S, hL2, hS⟩ := exists_l2Sum_centeredOsBound_lattice hF hmono hL Set.univ
    ⟨0, Set.mem_univ _⟩ hU (fun k _ => hUc k) (fun k _ => hXloc k) (fun k _ => hX k)
    (hθ.subtype _)
  rw [tsum_univ (f := fun k => θ k ^ 2)] at hS
  have hmeas : TendstoInMeasure P
      (fun G : Finset (Set.univ : Set (Fin d → ℤ)) => fun ω => ∑ k ∈ G, X k ω) atTop S := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (p := 2) two_ne_zero ?_
    simpa only [Pi.sub_def] using hL2
  obtain ⟨ns, hns, hae⟩ := hmeas.exists_seq_tendsto_ae'
  have hpath : ∀ ω, Tendsto (fun G : Finset (Set.univ : Set (Fin d → ℤ)) =>
      ∑ k ∈ G, X k ω) atTop (𝓝 (∑' k, X k ω)) := by
    intro ω
    exact (Equiv.Set.univ (Fin d → ℤ)).hasSum_iff.2 (hsum ω).hasSum
  have hXm : Measurable fun ω => ∑' k, X k ω :=
    measurable_of_tendsto_metrizable' (atTop : Filter (Finset (Fin d → ℤ)))
      (fun G => Finset.measurable_sum G fun k _ => (hX k).1)
      (tendsto_pi_nhds.2 fun ω => (hsum ω).hasSum)
  refine hS.congr_ae hXm ?_
  filter_upwards [hae] with ω hω
  exact tendsto_nhds_unique hω ((hpath ω).comp hns)

/-! ## The cells of (5.122) and the weight `g` -/

section Cells

variable {d : ℕ}

/-- The cube `□_L(L k)` and the cell `L k + [-L/2, L/2)^d` agree up to a null set. -/
theorem cube_ae_eq_latticeCell_526 {L : ℝ} (hL : 0 < L) (k : LatticeIndex d) :
    cube (L • latticeShift k) L =ᵐ[volume] latticeCell L k := by
  refine ae_eq_of_subset_of_measure_ge (fun x hx i => ?_) (le_of_eq ?_)
    (measurableSet_cube _ _).nullMeasurableSet ?_
  · have h := abs_lt.1 (hx i)
    simp only [Pi.smul_apply, latticeShift, smul_eq_mul] at h
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · rw [volume_latticeCell hL, volume_cube_eq_ofReal_pow, ENNReal.ofReal_pow hL.le]
  · rw [volume_latticeCell hL]
    exact ENNReal.ofReal_ne_top

/-- The weight `g(·, r)` of the proof of Theorem 5.26 is measurable. -/
theorem measurable_weight526 {f : Vec d → ℝ} (hf : Measurable f) (r t : ℝ) :
    Measurable (weight526 f r t) := by
  have h : Measurable (Function.uncurry fun (y x : Vec d) =>
      f (r⁻¹ • x) * euclideanHeatKernel t (x - y)) :=
    (hf.comp ((measurable_const_smul r⁻¹).comp measurable_snd)).mul
      ((continuous_euclideanHeatKernel t).measurable.comp (measurable_snd.sub measurable_fst))
  exact h.stronglyMeasurable.integral_prod_right'.measurable

/-- `|h| Φ(s, · - z)` is integrable for `h ∈ L¹`. -/
theorem integrable_abs_mul_heat_526 {h : Vec d → ℝ} (hh : Integrable h) {s : ℝ}
    (hs : 0 < s) (z : Vec d) : Integrable fun x => |h x| * euclideanHeatKernel s (x - z) :=
  hh.abs.mul_bdd
    ((continuous_euclideanHeatKernel s).measurable.comp
      (measurable_id.sub_const z)).aestronglyMeasurable
    (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (euclideanHeatKernel_nonneg hs.le _)]
      exact euclideanHeatKernel_le_prefactor hs _)

/-- **The lattice sum in `L¹`**: for `a² ≤ 4s` and `h ∈ L¹`, the integrals
`∫ |h(x)| Φ(s, x - a k) dx`, `k ∈ ℤ^d`, are summable, with sum at most `(e⁵ / a)^d ∫ |h|`. -/
theorem summable_and_tsum_integral_heat_lattice_le_526 {a s : ℝ} (ha : 0 < a) (hs : 0 < s)
    (has : a ^ 2 ≤ 4 * s) {h : Vec d → ℝ} (hh : Integrable h) :
    Summable (fun k : LatticeIndex d =>
      ∫ x, |h x| * euclideanHeatKernel s (x - a • latticeShift k)) ∧
    ∑' k : LatticeIndex d, ∫ x, |h x| * euclideanHeatKernel s (x - a • latticeShift k) ≤
      (Real.exp 5 / a) ^ d * ∫ x, |h x| := by
  have h0 : ∀ k : LatticeIndex d,
      0 ≤ ∫ x, |h x| * euclideanHeatKernel s (x - a • latticeShift k) := fun k =>
    integral_nonneg fun x => mul_nonneg (abs_nonneg _) (euclideanHeatKernel_nonneg hs.le _)
  have hfin : ∀ S : Finset (LatticeIndex d),
      ∑ k ∈ S, ∫ x, |h x| * euclideanHeatKernel s (x - a • latticeShift k) ≤
        (Real.exp 5 / a) ^ d * ∫ x, |h x| := fun S => by
    rw [← integral_finsetSum _ fun k _ => integrable_abs_mul_heat_526 hh hs _,
      ← integral_const_mul]
    refine integral_mono (integrable_finsetSum _ fun k _ => integrable_abs_mul_heat_526 hh hs _)
      (hh.abs.const_mul _) fun x => ?_
    dsimp only
    rw [← Finset.mul_sum, mul_comm (|h x|)]
    exact mul_le_mul_of_nonneg_right (sum_euclideanHeatKernel_lattice_le ha hs has x S)
      (abs_nonneg _)
  exact ⟨summable_of_sum_le h0 hfin, Real.tsum_le_of_sum_le h0 hfin⟩

/-- For `f ≠ 0` in `L¹`, `∫ |f(x/r)| Φ(s, x - z) dx > 0` (the heat kernel is positive). -/
theorem integral_abs_comp_mul_heat_pos_526 {f : Vec d → ℝ} (hf : Integrable f)
    (hf0 : 0 < ∫ x, |f x|) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (z : Vec d) :
    0 < ∫ x, |f (r⁻¹ • x)| * euclideanHeatKernel s (x - z) := by
  have hfr : Integrable fun x : Vec d => f (r⁻¹ • x) := hf.comp_smul (inv_ne_zero hr.ne')
  have hnn : 0 ≤ fun x => |f (r⁻¹ • x)| * euclideanHeatKernel s (x - z) := fun x =>
    mul_nonneg (abs_nonneg _) (euclideanHeatKernel_nonneg hs.le _)
  refine lt_of_le_of_ne (integral_nonneg hnn) fun h0 => ?_
  have hae := (integral_eq_zero_iff_of_nonneg hnn (integrable_abs_mul_heat_526 hfr hs z)).1
    h0.symm
  have hzero : ∫ x, |f (r⁻¹ • x)| = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hae] with x hx
    have hpos : 0 < euclideanHeatKernel s (x - z) :=
      mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)
    simp only [Pi.zero_apply, mul_eq_zero] at hx ⊢
    exact hx.resolve_right hpos.ne'
  rw [Measure.integral_comp_inv_smul_of_nonneg volume (fun x => |f x|) hr.le,
    smul_eq_mul] at hzero
  exact (mul_ne_zero (pow_pos hr _).ne' hf0.ne') hzero

end Cells

/-! ## Step 7: replacing `g(y, r)` by `g(z, r)` on each cell, (5.124) -/

section Step7

variable {d : ℕ} {Λ δ γ α σ θ C₀ : ℝ}

/-- **The summand of (5.124)**: `∫_{□(Lk)} (g(y, r) - g(Lk, r)) J̄₁^{(δ)}(y, t₁, p, q) dy`, with
`g = weight526 f r t` and the cell `L k + [-L/2, L/2)^d`. -/
def cellDiff526 (P : Measure (CoefficientField d Λ)) (W : LocalizedFamily d Λ δ γ α σ θ C₀)
    (f : Vec d → ℝ) (r t t₁ L : ℝ) (p q : Vec d) (k : LatticeIndex d)
    (a : CoefficientField d Λ) : ℝ :=
  ∫ y in latticeCell L k, (weight526 f r t y - weight526 f r t (L • latticeShift k)) *
    centeredJ1 P W t₁ p q a y

/-- The centered localized energy is bounded: `|J̄₁^{(δ)}| ≤ ℓ(p, q)²`, twice the bound
`ℓ(p, q)² / 2` of `|J₁^{(δ)}|` (`abs_familyJ1_le`). -/
theorem abs_centeredJ1_le_526 (hΛ : 0 ≤ Λ) (W : LocalizedFamily d Λ δ γ α σ θ C₀)
    (P : Measure (CoefficientField d Λ)) [IsProbabilityMeasure P] (t : ℝ) (p q : Vec d)
    (a : CoefficientField d Λ) (x : Vec d) :
    |centeredJ1 P W t p q a x| ≤ linearCoefficient d Λ p q ^ 2 := by
  have h1 := abs_familyJ1_le hΛ W a x t p q
  have h2 : |∫ a', familyJ1 W a' x t p q ∂P| ≤ linearCoefficient d Λ p q ^ 2 / 2 := by
    have h := norm_integral_le_of_norm_le_const (μ := P)
      (f := fun a' => familyJ1 W a' x t p q) (C := linearCoefficient d Λ p q ^ 2 / 2)
      (Eventually.of_forall fun a' => by
        rw [Real.norm_eq_abs]
        exact abs_familyJ1_le hΛ W a' x t p q)
    simpa using h
  unfold centeredJ1
  calc |familyJ1 W a x t p q - ∫ a', familyJ1 W a' x t p q ∂P|
      ≤ |familyJ1 W a x t p q| + |∫ a', familyJ1 W a' x t p q ∂P| := abs_sub _ _
    _ ≤ linearCoefficient d Λ p q ^ 2 := by linarith

/-- A weighted integral of `J̄₁^{(δ)}` over a set of finite measure, with a bounded measurable
weight, is centered. -/
theorem integral_setIntegral_mul_centeredJ1_526 (hΛ : 0 ≤ Λ) (hσ : 0 < σ) (hθ : 0 < θ)
    (hC₀ : 0 < C₀) (W : LocalizedFamily d Λ δ γ α σ θ C₀) (P : Measure (CoefficientField d Λ))
    [IsProbabilityMeasure P] (t : ℝ) (p q : Vec d) {S : Set (Vec d)} (hS : volume S < ⊤)
    {φ : Vec d → ℝ} (hφ : Measurable φ) (hφ1 : ∀ y, |φ y| ≤ 1) :
    ∫ a, (∫ y in S, φ y * centeredJ1 P W t p q a y) ∂P = 0 := by
  have : IsFiniteMeasure ((volume : Measure (Vec d)).restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hS⟩
  have hJm : Measurable (Function.uncurry fun a y => centeredJ1 P W t p q a y) :=
    (measurable_familyJ1_prod hΛ hσ hθ hC₀ W t p q).sub
      ((measurable_integral_familyJ1 hΛ hσ hθ hC₀ W t p q P).comp measurable_snd)
  have hint : Integrable (Function.uncurry fun a y => φ y * centeredJ1 P W t p q a y)
      (P.prod (volume.restrict S)) :=
    Integrable.of_bound ((hφ.comp measurable_snd).mul hJm).aestronglyMeasurable
      (linearCoefficient d Λ p q ^ 2) (Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs, Function.uncurry_apply_pair, abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hφ1 _)).trans
          (abs_centeredJ1_le_526 hΛ W P t p q w.1 w.2))
  rw [integral_integral_swap hint]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
  have hm : Measurable fun a => familyJ1 W a y t p q :=
    (measurable_familyJ1_uncurry hΛ hσ hθ hC₀ W t p q).of_uncurry_right
  have hi : Integrable (fun a => familyJ1 W a y t p q) P :=
    Integrable.of_bound hm.aestronglyMeasurable (linearCoefficient d Λ p q ^ 2 / 2)
      (Eventually.of_forall fun a => by
        rw [Real.norm_eq_abs]
        exact abs_familyJ1_le hΛ W a y t p q)
  simp only [Pi.zero_apply, integral_const_mul, centeredJ1]
  rw [integral_sub hi (integrable_const _)]
  simp

private theorem euclideanSq_sub_comm_526 (u v : Vec d) :
    euclideanSq (u - v) = euclideanSq (v - u) := by
  unfold euclideanSq dot
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring

private theorem rpow_mul_rpow_neg_half_sq_526 {L : ℝ} (hL : 0 < L) :
    (L ^ (d : ℝ) * L ^ (-(d : ℝ) / 2)) ^ 2 = L ^ d := by
  rw [← Real.rpow_add hL, ← Real.rpow_natCast (L ^ _) 2, ← Real.rpow_mul hL.le,
    ← Real.rpow_natCast L d]
  congr 1
  push_cast
  ring

/-- **(5.124)**, the probabilistic half of step 7 of the proof of Theorem 5.26: "each summand on
the right-hand side of (5.122) is `F(2r^κ)`-measurable. By Lemmas 5.29(i), A.9 and A.12, we get"
the bound of the sum over the cells of side `L = r^κ` of
`∫_{□(Lk)} (g(y, r) - g(Lk, r)) J̄₁^{(δ)}(y, t₁, p, q) dy`, `g = weight526 f r t`.
On each cell, `|g(y) - g(Lk)| ≤ θ'_k` by (5.123) (`abs_weight526_sub_le`), so the summand is
`θ'_k L^d` times the block of (5.90) with the weight `(g - g(Lk))/θ'_k` (of modulus at most one);
Lemma 5.29 (i) (`blockCLT_holds`) bounds it by `O_s(C θ'_k L^{d/2})`, Lemma A.9
(`exists_centeredOsBound_of_osBound_abs`) centers it, and Lemma A.12
(`centeredOsBound_tsum_cells_526`) sums the cells. The Jensen bound after (5.124)
(`summable_and_tsum_sq_weight526_factor_le`) gives the scale
`C (L / √t) (r^d ∫ f²)^{1/2}`. In the proof, `L = r^κ`, `t₁ = r^{η₁}` and
`t = r^{2η} - r^{2η₁}`; the hypotheses `L^{η₁} ≤ t₁ ≤ L` (Lemma 5.29 (i)),
`2 t₁^{1+δ} ≤ L` (the dependence sets within the cells' neighbours, by (5.121)) and `d L² ≤ t`
(the range of (5.123)) hold for `r` large. -/
theorem exists_centeredOsBound_tsum_cellDiff526 {s η : ℝ} (hd : 2 ≤ d) (hΛ : 1 < Λ)
    (hw : BlockWindow d s δ γ η) {C' : ℝ} (hc : LocalizationConstants d δ γ α σ θ C₀ C') :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ W : LocalizedFamily d Λ δ γ α σ θ C₀, IsLocalization P s δ γ α σ θ C₀ C' W →
      ∀ p q : Vec d, euclideanNorm p < 1 → euclideanNorm q < 1 →
      ∀ f : Vec d → ℝ, Measurable f → (∀ x, |f x| ≤ 1) → Integrable f → 0 < ∫ x, |f x| →
      ∀ r t t₁ L : ℝ, 0 < r → 1 ≤ L → 2 ≤ t₁ → L ^ η ≤ t₁ → t₁ ≤ L →
        2 * localizationOuterRadius δ t₁ ≤ L → (d : ℝ) * L ^ 2 ≤ t →
      (∀ a, Summable fun k => cellDiff526 P W f r t t₁ L p q k a) ∧
      CenteredOsBound P (fun a => ∑' k, cellDiff526 P W f r t t₁ L p q k a) s
        (C * (L / Real.sqrt t) * Real.sqrt (r ^ d * ∫ x, f x ^ 2)) := by
  obtain ⟨Cb, hCb, hB⟩ := blockCLT_holds d hd Λ s δ γ η hΛ hw α σ θ C₀ C' hc
  obtain ⟨C9, hC9, hA9⟩ := exists_centeredOsBound_of_osBound_abs hw.1 hw.2.1.le
  set K : ℝ := 3 * Real.exp (1 / 4) * 2 ^ d with hKdef
  have hK : 0 < K := by positivity
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.2 hd0
  have hse : 0 < Real.sqrt (Real.exp 5 ^ d) := Real.sqrt_pos.2 (by positivity)
  have hs4 : 0 < Real.sqrt (2 * 4 ^ d) := Real.sqrt_pos.2 (by positivity)
  refine ⟨Real.sqrt (2 * 4 ^ d) * C9 * Cb * K * Real.sqrt d * Real.sqrt (Real.exp 5 ^ d),
    by positivity, ?_⟩
  intro P hP W hW p q hp hq f hfm hf1 hf hf0 r t t₁ L hr hL ht₁ hLt₁ ht₁L hρL hLt
  have := hP.1
  obtain ⟨-, -, -, hσc, -, hθc, -, hC₀c, -⟩ := hc
  have hΛ0 : 0 ≤ Λ := by linarith
  have hL0 : 0 < L := by linarith
  have ht : 0 < t := lt_of_lt_of_le (by positivity) hLt
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  set z : LatticeIndex d → Vec d := fun k => L • latticeShift k with hzdef
  set g : Vec d → ℝ := weight526 f r t with hgdef
  have hgm : Measurable g := measurable_weight526 hfm r t
  -- the scale of (5.123) on each cell
  set I : LatticeIndex d → ℝ := fun k =>
    ∫ x, |f (r⁻¹ • x)| * euclideanHeatKernel (4 * t) (x - L • latticeShift k) with hIdef
  have hI : ∀ k, 0 < I k := fun k =>
    integral_abs_comp_mul_heat_pos_526 hf hf0 hr (by positivity) _
  set θ' : LatticeIndex d → ℝ := fun k => K * Real.sqrt d * L / Real.sqrt t * I k with hθ'def
  have hθ' : ∀ k, 0 < θ' k := fun k => by have := hI k; positivity
  have hdiff : ∀ k, ∀ y ∈ latticeCell L k, |g y - g (z k)| ≤ θ' k := by
    intro k y hy
    have hy2 : euclideanSq (z k - y) ≤ d * L ^ 2 := by
      rw [euclideanSq_sub_comm_526]
      refine (euclideanSq_sub_le_of_mem_latticeCell hy).trans ?_
      nlinarith [sq_nonneg L]
    have h := abs_weight526_sub_le hfm hf1 r ht (z k) y (hy2.trans hLt)
    refine h.trans ?_
    have hn : euclideanNorm (z k - y) ≤ Real.sqrt d * L := by
      calc euclideanNorm (z k - y) = Real.sqrt (euclideanSq (z k - y)) := rfl
        _ ≤ Real.sqrt (d * L ^ 2) := Real.sqrt_le_sqrt hy2
        _ = Real.sqrt d * L := by rw [Real.sqrt_mul hd0.le, Real.sqrt_sq hL0.le]
    have hIk := hI k
    calc K * (euclideanNorm (z k - y) / Real.sqrt t) * I k
        ≤ K * (Real.sqrt d * L / Real.sqrt t) * I k := by gcongr
      _ = θ' k := by simp only [hθ'def]; ring
  -- the clamped weights of (5.90)
  set φ : LatticeIndex d → Vec d → ℝ := fun k y => clampAt 1 ((g y - g (z k)) / θ' k)
    with hφdef
  have hφm : ∀ k, Measurable (φ k) := fun k =>
    measurable_const.max (measurable_const.min ((hgm.sub measurable_const).div_const _))
  have hφ1 : ∀ k y, |φ k y| ≤ 1 := fun k y => abs_clampAt_le zero_le_one _
  have hφeq : ∀ k, ∀ y ∈ latticeCell L k, θ' k * φ k y = g y - g (z k) := by
    intro k y hy
    simp only [hφdef]
    rw [clampAt_of_abs_le (by
      rw [abs_div, abs_of_pos (hθ' k), div_le_one (hθ' k)]
      exact hdiff k y hy)]
    field_simp [(hθ' k).ne']
  have hid : ∀ k a, cellDiff526 P W f r t t₁ L p q k a =
      θ' k * ∫ y in latticeCell L k, φ k y * centeredJ1 P W t₁ p q a y := by
    intro k a
    rw [cellDiff526, ← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_latticeCell L k) fun y hy => ?_
    rw [← mul_assoc, hφeq k y hy]
  have hblk : ∀ k a, ∫ y in latticeCell L k, φ k y * centeredJ1 P W t₁ p q a y =
      L ^ (d : ℝ) * centeredBlock P (familyJ1 W) a (z k) L t₁ (φ k) p q := by
    intro k a
    rw [← setIntegral_congr_set (cube_ae_eq_latticeCell_526 hL0 k), centeredBlock, ← mul_assoc,
      ← Real.rpow_add hL0, add_neg_cancel, Real.rpow_zero, one_mul]
    rfl
  -- locality and centering of the summands
  have hloc : ∀ k, Measurable[localSigma (euclideanThickening (localizationOuterRadius δ t₁)
      (latticeCell L k))] (fun a => cellDiff526 P W f r t t₁ L p q k a) := fun k =>
    measurable_setIntegral_familyJ1_localSigma hΛ0 hσc hθc hC₀c W t₁ p q
      (measurableSet_latticeCell L k) (hgm.sub measurable_const)
      (measurable_integral_familyJ1 hΛ0 hσc hθc hC₀c W t₁ p q P)
  have hXm : ∀ k, Measurable fun a => cellDiff526 P W f r t t₁ L p q k a := fun k =>
    (hloc k).mono (localSigma_le_measurableSpace _) le_rfl
  have hcell : ∀ k : LatticeIndex d, volume (latticeCell L k) < ⊤ := fun k => by
    rw [volume_latticeCell hL0]
    exact ENNReal.ofReal_lt_top
  have hmean : ∀ k, ∫ a, cellDiff526 P W f r t t₁ L p q k a ∂P = 0 := fun k => by
    simp_rw [hid k]
    rw [integral_const_mul, integral_setIntegral_mul_centeredJ1_526 hΛ0 hσc hθc hC₀c W P t₁ p q
      (hcell k) (hφm k) (hφ1 k), mul_zero]
  -- Lemma 5.29 (i) and Lemma A.9 on each cell
  set Θ : LatticeIndex d → ℝ := fun k =>
    C9 * (θ' k * L ^ (d : ℝ) * (Cb * L ^ (-(d : ℝ) / 2))) with hΘdef
  have hcob : ∀ k, CenteredOsBound P (fun a => cellDiff526 P W f r t t₁ L p q k a) s (Θ k) := by
    intro k
    have hpos : 0 < θ' k * L ^ (d : ℝ) := mul_pos (hθ' k) (Real.rpow_pos_of_pos hL0 _)
    have h := (hB P hP W hW L t₁ hL ht₁ hLt₁ ht₁L (z k) p q hp hq (φ k) (hφm k)
      (hφ1 k)).const_mul hpos
    have e : (fun a => |cellDiff526 P W f r t t₁ L p q k a|) = fun a => θ' k * L ^ (d : ℝ) *
        |centeredBlock P (familyJ1 W) a (z k) L t₁ (φ k) p q| := by
      funext a
      rw [hid k a, hblk k a, ← mul_assoc, abs_mul, abs_of_pos hpos]
    rw [← e] at h
    exact hA9 P _ _ (hXm k) h (hmean k)
  -- the pathwise series converges
  have hdL : L ^ 2 ≤ (d : ℝ) * L ^ 2 :=
    le_mul_of_one_le_left (sq_nonneg _) (by exact_mod_cast (by omega : 1 ≤ d))
  have hf4 : (L : ℝ) ^ 2 ≤ 4 * (4 * t) := by linarith
  obtain ⟨hIsum, -⟩ := summable_and_tsum_integral_heat_lattice_le_526 hL0
    (by positivity : 0 < 4 * t) hf4 (hf.comp_smul (inv_ne_zero hr.ne'))
  have hθ'sum : Summable θ' := hIsum.mul_left (K * Real.sqrt d * L / Real.sqrt t)
  have hpath : ∀ a, Summable fun k => cellDiff526 P W f r t t₁ L p q k a := by
    intro a
    refine Summable.of_norm_bounded (hθ'sum.mul_right (linearCoefficient d Λ p q ^ 2 * L ^ d))
      fun k => ?_
    rw [hid k a, norm_mul, Real.norm_eq_abs, abs_of_pos (hθ' k)]
    refine mul_le_mul_of_nonneg_left ?_ (hθ' k).le
    have h := norm_setIntegral_le_of_norm_le_const (hcell k)
      (f := fun y => φ k y * centeredJ1 P W t₁ p q a y) (C := linearCoefficient d Λ p q ^ 2)
      fun y _ => by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hφ1 k y)).trans
          (abs_centeredJ1_le_526 hΛ0 W P t₁ p q a y)
    rwa [measureReal_latticeCell hL0] at h
  -- Lemma A.12 over the cells
  have hUc : ∀ k : LatticeIndex d,
      ∀ x ∈ euclideanThickening (localizationOuterRadius δ t₁) (latticeCell L k),
      ∀ i, |x i - L * k i| < L := by
    intro k x hx i
    obtain ⟨y, hy, hxy⟩ := hx
    have h1 := abs_lt.1 ((abs_apply_le_euclideanNorm (x - y) i).trans_lt hxy)
    have h2 := hy i
    simp only [Pi.sub_apply] at h1
    rw [abs_lt]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hLpow := rpow_mul_rpow_neg_half_sq_526 (d := d) hL0
  have hΘsq : ∀ k, Θ k ^ 2 = (C9 * Cb) ^ 2 * L ^ d * θ' k ^ 2 := fun k => by
    calc Θ k ^ 2 = (C9 * Cb) ^ 2 * (L ^ (d : ℝ) * L ^ (-(d : ℝ) / 2)) ^ 2 * θ' k ^ 2 := by
          simp only [hΘdef]; ring
      _ = _ := by rw [hLpow]
  have hf2 : Integrable fun x => f x ^ 2 :=
    hf.abs.mono' (hfm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_pow, sq]
      exact mul_le_of_le_one_left (abs_nonneg _) (hf1 x))
  have hf16 : L ^ 2 ≤ 16 * t := by linarith
  obtain ⟨hsum2, htsum2⟩ := summable_and_tsum_sq_weight526_factor_le hfm hf2
    (K * Real.sqrt d * L) hr ht hL0 hf16
  have hΘsum : Summable fun k => Θ k ^ 2 := by
    simp_rw [hΘsq]
    exact hsum2.mul_left _
  have hA12 := centeredOsBound_tsum_cells_526 hP.hasUnitRange monotone_localSigma hL
    (U := fun k => euclideanThickening (localizationOuterRadius δ t₁) (latticeCell L k))
    (fun k => measurableSet_euclideanThickening _ _) hUc hloc hcob hΘsum hpath
  refine ⟨hpath, hA12.mono_scale ?_⟩
  -- the scale
  have hX0 : 0 ≤ r ^ d * ∫ x, f x ^ 2 :=
    mul_nonneg (pow_nonneg hr.le _) (integral_nonneg fun _ => sq_nonneg _)
  set A : ℝ := C9 * Cb * K * Real.sqrt d * Real.sqrt (Real.exp 5 ^ d) * (L / Real.sqrt t) *
    Real.sqrt (r ^ d * ∫ x, f x ^ 2) with hA
  have hA0 : 0 ≤ A := by positivity
  have hB2 : ∑' k, Θ k ^ 2 ≤ A ^ 2 := by
    have e1 := Real.sq_sqrt hd0.le
    have e2 := Real.sq_sqrt (pow_nonneg (Real.exp_pos 5).le d)
    have e3 := Real.sq_sqrt ht.le
    have e4 := Real.sq_sqrt hX0
    have e5 : (K * Real.sqrt d * L) ^ 2 = K ^ 2 * d * L ^ 2 := by rw [mul_pow, mul_pow, e1]
    have hA2 : A ^ 2 = (C9 * Cb * K) ^ 2 * Real.sqrt d ^ 2 * Real.sqrt (Real.exp 5 ^ d) ^ 2 *
        (L ^ 2 / Real.sqrt t ^ 2) * Real.sqrt (r ^ d * ∫ x, f x ^ 2) ^ 2 := by
      rw [hA]; ring
    calc ∑' k, Θ k ^ 2 = (C9 * Cb) ^ 2 * L ^ d * ∑' k, θ' k ^ 2 := by
          simp_rw [hΘsq]
          exact tsum_mul_left
      _ ≤ (C9 * Cb) ^ 2 * L ^ d * ((K * Real.sqrt d * L) ^ 2 / t * (Real.exp 5 / L) ^ d *
          (r ^ d * ∫ x, f x ^ 2)) := mul_le_mul_of_nonneg_left htsum2 (by positivity)
      _ = A ^ 2 := by
          have hLd : L ^ d ≠ 0 := pow_ne_zero _ hL0.ne'
          rw [hA2, e1, e2, e3, e4, e5, div_pow]
          field_simp
  have hsq := Real.sqrt_le_sqrt hB2
  rw [Real.sqrt_sq hA0] at hsq
  calc Real.sqrt (2 * 4 ^ d) * Real.sqrt (∑' k, Θ k ^ 2) ≤ Real.sqrt (2 * 4 ^ d) * A :=
        mul_le_mul_of_nonneg_left hsq hs4.le
    _ = _ := by rw [hA]; ring

end Step7

end QSH
