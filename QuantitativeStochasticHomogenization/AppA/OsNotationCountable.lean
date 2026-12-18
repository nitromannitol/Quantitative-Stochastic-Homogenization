/-
Lemma A.12 of Appendix A for a countable set of lattice points.

The printed statement (AKM, Appendix A, p. 463):

> Lemma A.12 For every s ∈ (1, 2], there exists a constant C(s) < ∞ such that the following
> holds. Let θ > 0, R ⩾ 1, Z ⊆ RZ^d, and for each x ∈ Z, let X(x) be an
> F(□_{2R}(x))-measurable random variable such that X(x) = 𝒪_s(θ(x)). We have
>     ∑_{x∈Z} X(x) = 𝒪_s( C ( ∑_{x∈Z} θ(x)² )^{1/2} ).

The printed proof (p. 463): partition Z into 3^d classes of points at mutual distance
at least 3R; in each class the X(x) are independent; Lemma A.11 in each class; the conclusion by
summing over the classes and Lemma A.10.

The finite form is `QSH.centeredOsBound_lattice_sum` (`OsNotation.lean`). Here Z may be infinite.
-/
import QuantitativeStochasticHomogenization.AppA.OsNotation
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Lemma A.12 for a countable index set

For a countable set `I` of lattice indices with `∑_{k ∈ I} θ_k² < ∞`, the series `∑_{k ∈ I} X_k`
of centered bounds with a unit range of dependence converges in `L²(P)` along the finite subsets of
`I`, and its sum is `𝒪_s((2 · 4^d)^{1/2} (∑_{k ∈ I} θ_k²)^{1/2})`
(`exists_l2Sum_centeredOsBound_lattice`).

The book applies Lemma A.11, a statement on finitely many variables, to colour classes that may be
infinite. The passage to the limit is filled (`exists_summable_toLp_centeredOsBound`): the finite
partial sums of a class are `𝒪_s` with a common scale; they converge in `L²`; along a subsequence
almost surely; the defining bound of `𝒪_s` passes to the limit by Fatou's lemma
(`centeredOsBound_of_ae_tendsto`).
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-! ## Elementary facts on centered bounds -/

/-- The zero variable is `𝒪_s(θ)` for every `θ > 0`. -/
theorem centeredOsBound_zero [IsProbabilityMeasure P] {s θ : ℝ} (hs1 : 1 < s) (hs2 : s ≤ 2)
    (hθ : 0 < θ) : CenteredOsBound P (fun _ => (0 : ℝ)) s θ := by
  refine ⟨measurable_const, hs1, hs2, hθ, fun t => ?_⟩
  simp only [mul_zero, Real.exp_zero]
  have h : (1 : ℝ) ≤ Real.exp (max (t ^ 2) (|t| ^ (s / (s - 1)))) :=
    Real.one_le_exp (le_max_of_le_left (sq_nonneg t))
  exact ⟨integrable_const _, (by simp : ∫ _, (1 : ℝ) ∂P = 1).trans_le h⟩

theorem sq_le_four_mul_exp_add_exp (u : ℝ) : u ^ 2 ≤ 4 * (Real.exp u + Real.exp (-u)) := by
  have h1 := Real.add_one_le_exp (u / 2)
  have h2 := Real.add_one_le_exp (-u / 2)
  have e1 : Real.exp u = Real.exp (u / 2) ^ 2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have e2 : Real.exp (-u) = Real.exp (-u / 2) ^ 2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have p1 := Real.exp_pos u
  have p2 := Real.exp_pos (-u)
  rcases le_total 0 u with hu | hu
  · have h3 : (u / 2 + 1) ^ 2 ≤ Real.exp (u / 2) ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
    nlinarith
  · have h3 : (-u / 2 + 1) ^ 2 ≤ Real.exp (-u / 2) ^ 2 := pow_le_pow_left₀ (by linarith) h2 2
    nlinarith

/-- **Second moment of a centered bound** (filled gap): `X = 𝒪_s(θ)` gives `E[X²] ≤ 25 θ²`, from the
defining bound at `t = ±1` and `u² ≤ 4 (e^u + e^{-u})`. -/
theorem CenteredOsBound.integrable_sq_and_le [IsProbabilityMeasure P] {Y : Ω → ℝ} {s θ : ℝ}
    (h : CenteredOsBound P Y s θ) :
    Integrable (fun ω => Y ω ^ 2) P ∧ ∫ ω, Y ω ^ 2 ∂P ≤ 25 * θ ^ 2 := by
  obtain ⟨hY, -, -, hθ, hb⟩ := h
  obtain ⟨hi1, hle1⟩ := hb 1
  obtain ⟨hi2, hle2⟩ := hb (-1)
  have hpt : ∀ ω, Y ω ^ 2 ≤
      4 * θ ^ 2 * (Real.exp (1 * (θ⁻¹ * Y ω)) + Real.exp (-1 * (θ⁻¹ * Y ω))) := by
    intro ω
    have h := sq_le_four_mul_exp_add_exp (θ⁻¹ * Y ω)
    rw [one_mul, neg_one_mul]
    have e : Y ω ^ 2 = θ ^ 2 * (θ⁻¹ * Y ω) ^ 2 := by
      rw [mul_pow, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hθ.ne', one_pow, one_mul]
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg θ)]
  have hbi : Integrable (fun ω =>
      4 * θ ^ 2 * (Real.exp (1 * (θ⁻¹ * Y ω)) + Real.exp (-1 * (θ⁻¹ * Y ω)))) P :=
    (hi1.add hi2).const_mul _
  have hint : Integrable (fun ω => Y ω ^ 2) P :=
    hbi.mono' (hY.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hpt ω)
  refine ⟨hint, ?_⟩
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hm1 : max ((1 : ℝ) ^ 2) (|(1 : ℝ)| ^ (s / (s - 1))) = 1 := by simp
  have hm2 : max ((-1 : ℝ) ^ 2) (|(-1 : ℝ)| ^ (s / (s - 1))) = 1 := by simp
  rw [hm1] at hle1
  rw [hm2] at hle2
  calc ∫ ω, Y ω ^ 2 ∂P
      ≤ ∫ ω, 4 * θ ^ 2 * (Real.exp (1 * (θ⁻¹ * Y ω)) + Real.exp (-1 * (θ⁻¹ * Y ω))) ∂P :=
        integral_mono hint hbi hpt
    _ = 4 * θ ^ 2 * ((∫ ω, Real.exp (1 * (θ⁻¹ * Y ω)) ∂P) +
          ∫ ω, Real.exp (-1 * (θ⁻¹ * Y ω)) ∂P) := by
        rw [integral_const_mul, integral_add hi1 hi2]
    _ ≤ 4 * θ ^ 2 * (Real.exp 1 + Real.exp 1) := by gcongr
    _ ≤ 25 * θ ^ 2 := by nlinarith [sq_nonneg θ]

theorem CenteredOsBound.memLp_two [IsProbabilityMeasure P] {Y : Ω → ℝ} {s θ : ℝ}
    (h : CenteredOsBound P Y s θ) : MemLp Y 2 P :=
  (memLp_two_iff_integrable_sq h.1.aestronglyMeasurable).2 h.integrable_sq_and_le.1

/-- `X = 𝒪_s(θ)` gives `‖X‖_{L²} ≤ 5 θ` (filled gap). -/
theorem CenteredOsBound.eLpNorm_two_le [IsProbabilityMeasure P] {Y : Ω → ℝ} {s θ : ℝ}
    (h : CenteredOsBound P Y s θ) : eLpNorm Y 2 P ≤ ENNReal.ofReal (5 * θ) := by
  have hθ : 0 < θ := h.2.2.2.1
  obtain ⟨-, hle⟩ := h.integrable_sq_and_le
  rw [h.memLp_two.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  refine ENNReal.ofReal_le_ofReal ?_
  have e1 : ∀ ω, ‖Y ω‖ ^ (2 : ℝ) = Y ω ^ 2 := fun ω => by
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  simp only [ENNReal.toReal_ofNat, e1]
  rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  calc Real.sqrt (∫ ω, Y ω ^ 2 ∂P) ≤ Real.sqrt ((5 * θ) ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith)
    _ = 5 * θ := Real.sqrt_sq (by positivity)

/-! ## Limits of centered bounds -/

/-- **Fatou's lemma for centered bounds** (filled gap): if `Yₙ = 𝒪_s(θ)` for every `n` and `Yₙ → S`
almost surely, with `S` measurable, then `S = 𝒪_s(θ)`. -/
theorem centeredOsBound_of_ae_tendsto [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} {S : Ω → ℝ}
    {s θ : ℝ} (hS : Measurable S) (hY : ∀ n, CenteredOsBound P (Y n) s θ)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => Y n ω) atTop (𝓝 (S ω))) :
    CenteredOsBound P S s θ := by
  obtain ⟨-, hs1, hs2, hθ, -⟩ := hY 0
  refine ⟨hS, hs1, hs2, hθ, fun t => ?_⟩
  set B : ℝ := Real.exp (max (t ^ 2) (|t| ^ (s / (s - 1)))) with hBdef
  have hmeas : ∀ n, Measurable fun ω => ENNReal.ofReal (Real.exp (t * (θ⁻¹ * Y n ω))) :=
    fun n => (measurable_const.mul (measurable_const.mul (hY n).1)).exp.ennreal_ofReal
  have hlin : ∀ n, ∫⁻ ω, ENNReal.ofReal (Real.exp (t * (θ⁻¹ * Y n ω))) ∂P ≤ ENNReal.ofReal B := by
    intro n
    obtain ⟨hi, hle⟩ := (hY n).2.2.2.2 t
    rw [← ofReal_integral_eq_lintegral_ofReal hi
      (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal hle
  have hae : ∀ᵐ ω ∂P, ENNReal.ofReal (Real.exp (t * (θ⁻¹ * S ω))) =
      liminf (fun n => ENNReal.ofReal (Real.exp (t * (θ⁻¹ * Y n ω)))) atTop := by
    filter_upwards [hlim] with ω hω
    refine (Tendsto.liminf_eq ?_).symm
    exact ENNReal.tendsto_ofReal
      ((Real.continuous_exp.tendsto _).comp ((hω.const_mul θ⁻¹).const_mul t))
  have hS' : ∫⁻ ω, ENNReal.ofReal (Real.exp (t * (θ⁻¹ * S ω))) ∂P ≤ ENNReal.ofReal B := by
    calc ∫⁻ ω, ENNReal.ofReal (Real.exp (t * (θ⁻¹ * S ω))) ∂P
        = ∫⁻ ω, liminf (fun n => ENNReal.ofReal (Real.exp (t * (θ⁻¹ * Y n ω)))) atTop ∂P :=
          lintegral_congr_ae hae
      _ ≤ liminf (fun n => ∫⁻ ω, ENNReal.ofReal (Real.exp (t * (θ⁻¹ * Y n ω))) ∂P) atTop :=
          lintegral_liminf_le' fun n => (hmeas n).aemeasurable
      _ ≤ ENNReal.ofReal B :=
          liminf_le_of_frequently_le' (Filter.Frequently.of_forall hlin)
  have hmS : Measurable fun ω => Real.exp (t * (θ⁻¹ * S ω)) :=
    (measurable_const.mul (measurable_const.mul hS)).exp
  have hint : Integrable (fun ω => Real.exp (t * (θ⁻¹ * S ω))) P := by
    refine ⟨hmS.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)]
    exact hS'.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
    hmS.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le hS'

/-- The representative of a finite sum in `L²` is almost surely the sum of the representatives. -/
theorem lp_coeFn_finset_sum {β : Type*} (G : Finset β) (f : β → Lp ℝ 2 P) :
    ⇑(∑ b ∈ G, f b) =ᵐ[P] fun ω => ∑ b ∈ G, f b ω := by
  classical
  induction G using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero (E := ℝ) (p := 2) (μ := P)] with ω h
    simp only [Finset.sum_empty]
    exact h
  | @insert b G hb ih =>
    rw [Finset.sum_insert hb]
    filter_upwards [Lp.coeFn_add (f b) (∑ c ∈ G, f c), ih] with ω h1 h2
    rw [h1, Pi.add_apply, h2, Finset.sum_insert hb]

/-- **Countable sums of centered bounds** (filled gap): let `X i = 𝒪_s(θ i)` for `i` in a countable
nonempty type, with `∑ θ_i² < ∞`, and assume that every finite nonempty partial sum is
`𝒪_s(C (∑_{i ∈ G} θ_i²)^{1/2})`. Then the series `∑ X i` converges in `L²(P)` along the finite
subsets, and its sum is `𝒪_s(C (∑ θ_i²)^{1/2})`. The partial sums have the common scale
`C (∑ θ_i²)^{1/2}`; their `L²` norms are at most `5` times their scales, which gives the Cauchy
property; a subsequence converges almost surely; Fatou's lemma
(`centeredOsBound_of_ae_tendsto`) passes the bound to the limit. -/
theorem exists_summable_toLp_centeredOsBound [IsProbabilityMeasure P] {ι : Type*} [Countable ι]
    [Nonempty ι] {X : ι → Ω → ℝ} {s C : ℝ} {θ : ι → ℝ} (hC : 0 < C)
    (hX : ∀ i, CenteredOsBound P (X i) s (θ i)) (hθ : Summable fun i => θ i ^ 2)
    (hfin : ∀ G : Finset ι, G.Nonempty →
      CenteredOsBound P (fun ω => ∑ i ∈ G, X i ω) s (C * Real.sqrt (∑ i ∈ G, θ i ^ 2))) :
    Summable (fun i => (hX i).memLp_two.toLp (X i)) ∧
      CenteredOsBound P ⇑(∑' i, (hX i).memLp_two.toLp (X i)) s
        (C * Real.sqrt (∑' i, θ i ^ 2)) := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨-, hs1, hs2, -, -⟩ := hX i₀
  set f : ι → Lp ℝ 2 P := fun i => (hX i).memLp_two.toLp (X i) with hfdef
  have hθpos : ∀ i, 0 < θ i := fun i => (hX i).2.2.2.1
  have hsq0 : 0 < ∑' i, θ i ^ 2 := by
    have h := hθ.sum_le_tsum {i₀} (fun i _ => sq_nonneg (θ i))
    rw [Finset.sum_singleton] at h
    exact (pow_pos (hθpos i₀) 2).trans_le h
  set Θ : ℝ := C * Real.sqrt (∑' i, θ i ^ 2) with hΘdef
  have hΘ : 0 < Θ := mul_pos hC (Real.sqrt_pos.mpr hsq0)
  -- every finite partial sum is `𝒪_s(Θ)`
  have hpart : ∀ G : Finset ι, CenteredOsBound P (fun ω => ∑ i ∈ G, X i ω) s Θ := by
    intro G
    rcases G.eq_empty_or_nonempty with rfl | hG
    · simp only [Finset.sum_empty]
      exact centeredOsBound_zero hs1 hs2 hΘ
    · refine (hfin G hG).mono_scale (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hC.le)
      exact hθ.sum_le_tsum G (fun i _ => sq_nonneg _)
  -- the partial sums in `L²`
  have hae : ∀ G : Finset ι, ⇑(∑ i ∈ G, f i) =ᵐ[P] fun ω => ∑ i ∈ G, X i ω := by
    intro G
    filter_upwards [lp_coeFn_finset_sum G f,
      ae_all_iff.2 fun i => (hX i).memLp_two.coeFn_toLp] with ω h1 h2
    rw [h1]
    exact Finset.sum_congr rfl fun i _ => h2 i
  have hnorm : ∀ G : Finset ι, ‖∑ i ∈ G, f i‖ ≤ 5 * (C * Real.sqrt (∑ i ∈ G, θ i ^ 2)) := by
    intro G
    rcases G.eq_empty_or_nonempty with rfl | hG
    · simp
    · rw [Lp.norm_def, eLpNorm_congr_ae (hae G)]
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) (hfin G hG).eLpNorm_two_le
  -- the Cauchy property
  have hsum : Summable f := by
    rw [summable_iff_vanishing_norm]
    intro ε hε
    have hδ : 0 < (ε / (10 * C)) ^ 2 := by positivity
    obtain ⟨t₀, ht₀⟩ := summable_iff_vanishing_norm.1 hθ _ hδ
    refine ⟨t₀, fun t ht => ?_⟩
    have h1 := ht₀ t ht
    rw [Real.norm_eq_abs] at h1
    have h2 : Real.sqrt (∑ i ∈ t, θ i ^ 2) < ε / (10 * C) := by
      rw [Real.sqrt_lt' (by positivity)]
      exact (le_abs_self _).trans_lt h1
    calc ‖∑ i ∈ t, f i‖ ≤ 5 * (C * Real.sqrt (∑ i ∈ t, θ i ^ 2)) := hnorm t
      _ ≤ 5 * (C * (ε / (10 * C))) := by gcongr
      _ = ε / 2 := by field_simp; ring
      _ < ε := by linarith
  -- a sequence of finite sets exhausting `ι`
  set g : Lp ℝ 2 P := ∑' i, f i with hgdef
  have hg : Tendsto (fun G : Finset ι => ∑ i ∈ G, f i) atTop (𝓝 g) := hsum.hasSum
  obtain ⟨e, he⟩ := exists_injective_nat ι
  obtain ⟨G, hGdef⟩ : ∃ G : ℕ → Finset ι, ∀ n i, i ∈ G n ↔ e i < n :=
    ⟨fun n => (Finset.range n).preimage e (fun a _ b _ hab => he hab), fun _ _ =>
      Finset.mem_preimage.trans Finset.mem_range⟩
  have hGmono : Monotone G := by
    intro m n hmn i hi
    rw [hGdef] at hi ⊢
    omega
  have hGtop : Tendsto G atTop atTop :=
    tendsto_atTop_finset_of_monotone hGmono fun i =>
      ⟨e i + 1, (hGdef _ _).2 (Nat.lt_succ_self _)⟩
  have hseq : Tendsto (fun n => ∑ i ∈ G n, f i) atTop (𝓝 g) := hg.comp hGtop
  have hseq' := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hseq
  have hmeas := tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero hseq'
  obtain ⟨ns, -, hns⟩ := hmeas.exists_seq_tendsto_ae
  refine ⟨hsum, centeredOsBound_of_ae_tendsto (Lp.stronglyMeasurable g).measurable
    (fun n => hpart (G (ns n))) ?_⟩
  filter_upwards [hns, ae_all_iff.2 fun n => hae (G (ns n))] with ω h1 h2
  exact h1.congr fun n => h2 n

/-! ## Lemma A.12 for a countable set of lattice points -/

/-- The points of `I` whose lattice index has residue `j` modulo `4`. -/
def latticeClass {d : ℕ} (I : Set (Fin d → ℤ)) (j : Fin d → ZMod 4) : Set I :=
  {k | latticeResidue k.1 = j}

/-- **Lemma A.12** for a set `I` of lattice indices that may be infinite. Let `L ≥ 1`, let `I` be
a nonempty set of lattice indices, and for `k ∈ I` let `X k = 𝒪_s(θ k)` be measurable for the
local σ-algebra of a measurable set contained in the open cube of half-width `L` around `L k`.
Assume `∑_{k ∈ I} θ_k² < ∞` (a reading: otherwise the printed right side is infinite). Then there
is a measurable `S` such that

* the finite partial sums `∑_{k ∈ G} X k` converge to `S` in `L²(P)` as the finite set `G ⊆ I`
  increases to `I` (unconditional convergence in `L²`; `S` is unique up to a null set, and equals
  `∑_{k ∈ I} X k` almost surely when `I` is finite);
* `S = 𝒪_s((2 · 4^d)^{1/2} (∑_{k ∈ I} θ_k²)^{1/2})`.

The sum is taken in `L²` and not as `∑'` of real numbers, since for each `ω` the real series need
not converge absolutely.

Proof as printed: the colour classes are the residues modulo `4` (the finite form
`centeredOsBound_lattice_sum`); in each class the variables are independent
(`iIndepFun_of_separated`), and Lemma A.11 (`centeredOsBound_sum`) applies to the finite subsets
of the class; the passage from finite subsets to the possibly infinite class is filled by
`exists_summable_toLp_centeredOsBound`; the conclusion by summing over the classes and Lemma A.10
(`centeredOsBound_finset_sum_le` and the Cauchy-Schwarz inequality, as in
`centeredOsBound_sum_of_colouring`). -/
theorem exists_l2Sum_centeredOsBound_lattice [IsProbabilityMeasure P] {d : ℕ}
    {F : Set (Vec d) → MeasurableSpace Ω} (hF : HasUnitRange P F) (hmono : Monotone F)
    {L : ℝ} (hL : 1 ≤ L) (I : Set (Fin d → ℤ)) (hI : I.Nonempty)
    {U : (Fin d → ℤ) → Set (Vec d)} (hU : ∀ k, MeasurableSet (U k))
    (hUc : ∀ k ∈ I, ∀ x ∈ U k, ∀ i, |x i - L * k i| < L)
    {X : (Fin d → ℤ) → Ω → ℝ} {s : ℝ} {θ : (Fin d → ℤ) → ℝ}
    (hXloc : ∀ k ∈ I, Measurable[F (U k)] (X k)) (hX : ∀ k ∈ I, CenteredOsBound P (X k) s (θ k))
    (hθ : Summable fun k : I => θ k ^ 2) :
    ∃ S : Ω → ℝ,
      Tendsto (fun G : Finset I => eLpNorm (fun ω => ∑ k ∈ G, X k ω - S ω) 2 P) atTop (𝓝 0) ∧
      CenteredOsBound P S s (Real.sqrt (2 * 4 ^ d) * Real.sqrt (∑' k : I, θ k ^ 2)) := by
  classical
  obtain ⟨k₀, hk₀⟩ := hI
  have hXI : ∀ k : I, CenteredOsBound P (X k) s (θ k) := fun k => hX k.1 k.2
  set f : I → Lp ℝ 2 P := fun k => (hXI k).memLp_two.toLp (X k) with hfdef
  -- each colour class: Lemma A.11 on its finite subsets, then the limit (filled gap)
  have hclass : ∀ j, (latticeClass I j).Nonempty →
      Summable (fun k : latticeClass I j => f k.1) ∧
      CenteredOsBound P ⇑(∑' k : latticeClass I j, f k.1) s
        (Real.sqrt 2 * Real.sqrt (∑' k : latticeClass I j, θ k.1.1 ^ 2)) := by
    intro j hj
    have : Nonempty (latticeClass I j) := hj.coe_sort
    refine exists_summable_toLp_centeredOsBound (X := fun k : latticeClass I j => X k.1.1)
      (θ := fun k : latticeClass I j => θ k.1.1) (Real.sqrt_pos.mpr two_pos)
      (fun k => hXI k.1) (hθ.subtype _) fun G hG => ?_
    have : Nonempty G := hG.coe_sort
    have hind : iIndepFun (fun i : G => X i.1.1.1) P := by
      refine iIndepFun_of_separated hF hmono (U := fun i : G => U i.1.1.1) (fun i => hU _) ?_
        (fun i => hXloc i.1.1.1 i.1.1.2)
      intro a b hab
      have ha : latticeResidue a.1.1.1 = j := a.1.2
      have hb : latticeResidue b.1.1.1 = j := b.1.2
      exact separatedByUnit_of_latticeResidue hL
        (fun h => hab (Subtype.ext (Subtype.ext (Subtype.ext h)))) (ha.trans hb.symm)
        (hUc _ a.1.1.2) (hUc _ b.1.1.2)
    have h := centeredOsBound_sum hind fun i : G => hXI i.1.1
    have e : (fun ω => ∑ i : G, X i.1.1.1 ω) = fun ω => ∑ i ∈ G, X i.1.1 ω :=
      funext fun ω => Finset.sum_coe_sort G (fun i => X i.1.1 ω)
    rw [e, Finset.sum_coe_sort G (fun i => θ i.1.1 ^ 2)] at h
    exact h
  have hempty : ∀ j, ¬ (latticeClass I j).Nonempty → IsEmpty (latticeClass I j) := fun j hj =>
    Set.isEmpty_coe_sort.2 (Set.not_nonempty_iff_eq_empty.1 hj)
  have hcsum : ∀ j, Summable (fun k : latticeClass I j => f k.1) := by
    intro j
    by_cases hj : (latticeClass I j).Nonempty
    · exact (hclass j hj).1
    · have := hempty j hj
      exact summable_empty
  -- the sum over `I` is the sum of the sums over the classes
  set g : (Fin d → ZMod 4) → Lp ℝ 2 P := fun j => ∑' k : latticeClass I j, f k.1 with hgdef
  have hf : HasSum f (∑ j, g j) := by
    have h : HasSum (fun k : I => ∑ j, (latticeClass I j).indicator f k) (∑ j, g j) :=
      hasSum_sum fun j _ => hasSum_subtype_iff_indicator.1 (hcsum j).hasSum
    have e : ∀ k : I, ∑ j, (latticeClass I j).indicator f k = f k := fun k => by
      simp [latticeClass, Set.indicator_apply]
    simpa only [e] using h
  set a : (Fin d → ZMod 4) → ℝ := fun j => ∑' k : latticeClass I j, θ k.1.1 ^ 2 with hadef
  have hθsum : ∑' k : I, θ k ^ 2 = ∑ j, a j := by
    have h : HasSum (fun k : I => ∑ j, (latticeClass I j).indicator (fun k : I => θ k ^ 2) k)
        (∑ j, a j) :=
      hasSum_sum fun j _ => hasSum_subtype_iff_indicator.1 (hθ.subtype (latticeClass I j)).hasSum
    have e : ∀ k : I, ∑ j, (latticeClass I j).indicator (fun k : I => θ k ^ 2) k = θ k ^ 2 :=
      fun k => by simp [latticeClass, Set.indicator_apply]
    simp only [e] at h
    exact h.tsum_eq
  -- the classes that meet `I`
  set T : Finset (Fin d → ZMod 4) := Finset.univ.filter fun j => (latticeClass I j).Nonempty
    with hTdef
  have hTne : T.Nonempty :=
    ⟨latticeResidue k₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨⟨k₀, hk₀⟩, rfl⟩⟩⟩
  have hnotT : ∀ j, j ∉ T → ¬ (latticeClass I j).Nonempty := fun j hj h =>
    hj (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  have hgT : ∑ j, g j = ∑ j ∈ T, g j := by
    refine (Finset.sum_subset (Finset.subset_univ T) fun j _ hj => ?_).symm
    have := hempty j (hnotT j hj)
    exact tsum_empty
  have haT : ∑ j ∈ T, a j = ∑ j, a j := by
    refine Finset.sum_subset (Finset.subset_univ T) fun j _ hj => ?_
    have := hempty j (hnotT j hj)
    exact tsum_empty
  -- Lemma A.10 over the classes
  have hT : ∀ j ∈ T, CenteredOsBound P ⇑(g j) s (Real.sqrt 2 * Real.sqrt (a j)) :=
    fun j hj => (hclass j (Finset.mem_filter.1 hj).2).2
  have hsumT := centeredOsBound_finset_sum_le T hTne hT
  have hbound : CenteredOsBound P ⇑(∑ j, g j) s
      (Real.sqrt (2 * 4 ^ d) * Real.sqrt (∑' k : I, θ k ^ 2)) := by
    refine (hsumT.congr_ae (Lp.stronglyMeasurable _).measurable ?_).mono_scale ?_
    · rw [hgT]
      exact (lp_coeFn_finset_sum T g).symm
    · rw [← Finset.mul_sum, hθsum]
      have hcs := sum_sqrt_le_sqrt_card_mul T a (fun j => tsum_nonneg fun k => sq_nonneg _)
      rw [haT] at hcs
      have hcard : (T.card : ℝ) ≤ 4 ^ d := by
        have hc : (Fintype.card (Fin d → ZMod 4) : ℝ) = 4 ^ d := by
          rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
          push_cast
          ring
        rw [← hc]
        exact_mod_cast Finset.card_le_univ T
      calc Real.sqrt 2 * ∑ j ∈ T, Real.sqrt (a j)
          ≤ Real.sqrt 2 * (Real.sqrt T.card * Real.sqrt (∑ j, a j)) :=
            mul_le_mul_of_nonneg_left hcs (Real.sqrt_nonneg _)
        _ ≤ Real.sqrt 2 * (Real.sqrt (4 ^ d) * Real.sqrt (∑ j, a j)) := by gcongr
        _ = Real.sqrt (2 * 4 ^ d) * Real.sqrt (∑ j, a j) := by
            rw [Real.sqrt_mul two_pos.le, mul_assoc]
  -- the convergence in `L²`
  refine ⟨⇑(∑ j, g j), ?_, hbound⟩
  have h1 : Tendsto (fun G : Finset I => ∑ k ∈ G, f k) atTop (𝓝 (∑ j, g j)) := hf
  have h2 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 h1
  refine h2.congr fun G => eLpNorm_congr_ae ?_
  filter_upwards [lp_coeFn_finset_sum G f,
    ae_all_iff.2 fun k : I => (hXI k).memLp_two.coeFn_toLp] with ω h3 h4
  simp only [Pi.sub_apply, h3]
  exact congrArg (· - _) (Finset.sum_congr rfl fun k _ => h4 k)

end QSH
