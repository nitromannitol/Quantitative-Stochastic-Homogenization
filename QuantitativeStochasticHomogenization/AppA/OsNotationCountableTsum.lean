/-
Lemma A.12 of Appendix A for a countable set of indices, with the sum taken pointwise.

The printed statement (AKM, Appendix A, lines 28201-28207):

> Lemma A.12 For every s ∈ (1, 2], there exists a constant C(s) < ∞ such that the following
> holds. Let θ > 0, R ⩾ 1, Z ⊆ RZ^d, and for each x ∈ Z, let X(x) be an
> F(□_{2R}(x))-measurable random variable such that X(x) = 𝒪_s(θ(x)). We have
>     ∑_{x∈Z} X(x) = 𝒪_s( C ( ∑_{x∈Z} θ(x)² )^{1/2} ).

It is used for the sum over the cubes `z + r□₀`, `z ∈ rℤ^d`, in (9.47) (AKM 22786-22806, Step 2
of the proof of Lemma 9.10). There, every summand is an integral over one cube of a partition of
`ℝ^d`, so the series converges absolutely for almost every realization.

`OsNotationCountable.lean` gives the sum as a limit in `L²(P)` (`exists_l2Sum_centeredOsBound_lattice`,
`exists_summable_toLp_centeredOsBound`). This file identifies that limit with the pointwise sum
`ω ↦ ∑' k, X k ω` wherever the series converges almost surely. The conclusion is the bound of
Lemma A.12, with the same constant, for the series itself. The partial sums over finite sets
converge to it almost surely, in `L²(P)` and in `L¹(P)`.
-/
import QuantitativeStochasticHomogenization.AppA.OsNotationCountable
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Lemma A.12 for the pointwise sum of a countable family

* `ae_eq_tsum_of_tendsto_eLpNorm`: an `L²` limit of the partial sums is almost surely the
  pointwise sum, where the latter converges almost surely.
* `centeredOsBound_tsum_of_finset`: countable sums of centered bounds, for the pointwise sum.
* `centeredOsBound_tsum_lattice`: Lemma A.12 for a countable set of lattice points, for the
  pointwise sum, with the constant `(2 · 4^d)^{1/2}` of the finite form.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- A sequence of finite sets increasing to a countable type. -/
theorem exists_tendsto_finset_atTop (ι : Type*) [Countable ι] :
    ∃ G : ℕ → Finset ι, Tendsto G atTop atTop := by
  classical
  obtain ⟨e, he⟩ := exists_injective_nat ι
  obtain ⟨G, hGdef⟩ : ∃ G : ℕ → Finset ι, ∀ n i, i ∈ G n ↔ e i < n :=
    ⟨fun n => (Finset.range n).preimage e (fun a _ b _ hab => he hab), fun _ _ =>
      Finset.mem_preimage.trans Finset.mem_range⟩
  have hGmono : Monotone G := by
    intro m n hmn i hi
    rw [hGdef] at hi ⊢
    omega
  exact ⟨G, tendsto_atTop_finset_of_monotone hGmono fun i =>
    ⟨e i + 1, (hGdef _ _).2 (Nat.lt_succ_self _)⟩⟩

/-- **The `L²` sum is the pointwise sum** (fill): if the partial sums `∑_{i ∈ G} X i` converge
in `L²(P)` to `S` along the finite sets `G` increasing to `ι`, and the series `∑ X i ω` converges
for almost every `ω`, then `S = ∑' i, X i` almost surely. Along a sequence of finite sets
increasing to `ι`, the convergence in `L²` gives a subsequence converging almost surely. -/
theorem ae_eq_tsum_of_tendsto_eLpNorm {ι : Type*} [Countable ι] {X : ι → Ω → ℝ} {S : Ω → ℝ}
    (htend : Tendsto (fun G : Finset ι => eLpNorm (fun ω => ∑ i ∈ G, X i ω - S ω) 2 P) atTop
      (𝓝 0))
    (hsum : ∀ᵐ ω ∂P, Summable fun i => X i ω) :
    S =ᵐ[P] fun ω => ∑' i, X i ω := by
  obtain ⟨G, hG⟩ := exists_tendsto_finset_atTop ι
  have hfg : Tendsto (fun n => eLpNorm ((fun ω => ∑ i ∈ G n, X i ω) - S) 2 P) atTop (𝓝 0) :=
    htend.comp hG
  obtain ⟨ns, hns_mono, hns⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero hfg).exists_seq_tendsto_ae
  filter_upwards [hns, hsum] with ω h1 h2
  have h3 : Tendsto (fun H : Finset ι => ∑ i ∈ H, X i ω) atTop (𝓝 (∑' i, X i ω)) := h2.hasSum
  exact tendsto_nhds_unique h1 (h3.comp (hG.comp hns_mono.tendsto_atTop))

/-- The partial sums converge in `L¹(P)` when they converge in `L²(P)`, for a probability
measure. -/
theorem tendsto_eLpNorm_one_of_two [IsProbabilityMeasure P] {β : Type*} {l : Filter β}
    {F : β → Ω → ℝ} (h : Tendsto (fun b => eLpNorm (F b) 2 P) l (𝓝 0)) :
    Tendsto (fun b => eLpNorm (F b) 1 P) l (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun _ => eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)

/-- **Countable sums of centered bounds, for the pointwise sum** (fill): let `X i = 𝒪_s(θ i)` for
`i` in a countable nonempty type, with `∑ θ_i² < ∞`, and assume that every finite nonempty partial
sum is `𝒪_s(C (∑_{i ∈ G} θ_i²)^{1/2})`. If the series `∑ X i ω` converges for almost every `ω`,
then its sum is `𝒪_s(C (∑ θ_i²)^{1/2})`, and the partial sums over finite sets converge to it
almost surely, in `L²(P)` and in `L¹(P)`. -/
theorem centeredOsBound_tsum_of_finset [IsProbabilityMeasure P] {ι : Type*} [Countable ι]
    [Nonempty ι] {X : ι → Ω → ℝ} {s C : ℝ} {θ : ι → ℝ} (hC : 0 < C)
    (hX : ∀ i, CenteredOsBound P (X i) s (θ i)) (hθ : Summable fun i => θ i ^ 2)
    (hfin : ∀ G : Finset ι, G.Nonempty →
      CenteredOsBound P (fun ω => ∑ i ∈ G, X i ω) s (C * Real.sqrt (∑ i ∈ G, θ i ^ 2)))
    (hsum : ∀ᵐ ω ∂P, Summable fun i => X i ω) :
    CenteredOsBound P (fun ω => ∑' i, X i ω) s (C * Real.sqrt (∑' i, θ i ^ 2)) ∧
      (∀ᵐ ω ∂P, Tendsto (fun G : Finset ι => ∑ i ∈ G, X i ω) atTop (𝓝 (∑' i, X i ω))) ∧
      Tendsto (fun G : Finset ι => eLpNorm (fun ω => ∑ i ∈ G, X i ω - ∑' i, X i ω) 2 P) atTop
        (𝓝 0) ∧
      Tendsto (fun G : Finset ι => eLpNorm (fun ω => ∑ i ∈ G, X i ω - ∑' i, X i ω) 1 P) atTop
        (𝓝 0) := by
  classical
  obtain ⟨hsumf, hbd⟩ := exists_summable_toLp_centeredOsBound hC hX hθ hfin
  set f : ι → Lp ℝ 2 P := fun i => (hX i).memLp_two.toLp (X i) with hfdef
  set g : Lp ℝ 2 P := ∑' i, f i with hgdef
  have hXm : ∀ i, Measurable (X i) := fun i => (hX i).1
  -- the partial sums converge to `g` in `L²`
  have hg : Tendsto (fun G : Finset ι => ∑ i ∈ G, f i) atTop (𝓝 g) := hsumf.hasSum
  have hL2 : Tendsto (fun G : Finset ι => eLpNorm (fun ω => ∑ i ∈ G, X i ω - g ω) 2 P) atTop
      (𝓝 0) := by
    refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hg).congr fun G => eLpNorm_congr_ae ?_
    filter_upwards [lp_coeFn_finset_sum G f,
      ae_all_iff.2 fun i => (hX i).memLp_two.coeFn_toLp] with ω h3 h4
    simp only [Pi.sub_apply, h3]
    exact congrArg (· - _) (Finset.sum_congr rfl fun i _ => h4 i)
  -- `g` is the pointwise sum
  have hgeq : (g : Ω → ℝ) =ᵐ[P] fun ω => ∑' i, X i ω := ae_eq_tsum_of_tendsto_eLpNorm hL2 hsum
  have hL2' : Tendsto (fun G : Finset ι => eLpNorm (fun ω => ∑ i ∈ G, X i ω - ∑' i, X i ω) 2 P)
      atTop (𝓝 0) := by
    refine hL2.congr fun G => eLpNorm_congr_ae ?_
    filter_upwards [hgeq] with ω h
    rw [h]
  refine ⟨hbd.congr_ae (Measurable.tsum hXm) hgeq, ?_, hL2', tendsto_eLpNorm_one_of_two hL2'⟩
  filter_upwards [hsum] with ω h
  exact h.hasSum

/-- **Lemma A.12 for a countable set of lattice points, for the pointwise sum.** Let `L ≥ 1`, let
`I` be a nonempty set of lattice indices, and for `k ∈ I` let `X k = 𝒪_s(θ k)` be measurable for
the local σ-algebra of a measurable set contained in the open cube of half-width `L` around `L k`.
Assume `∑_{k ∈ I} θ_k² < ∞`, and that the series `∑_{k ∈ I} X k ω` converges for almost every `ω`
(in (9.47), each summand is the integral over one cube of a partition, and the series converges
absolutely). Then

* `∑_{k ∈ I} X k = 𝒪_s((2 · 4^d)^{1/2} (∑_{k ∈ I} θ_k²)^{1/2})`, the constant of the finite form
  `centeredOsBound_sum_of_measurable_cube`;
* the partial sums over finite sets `G ⊆ I` converge to it almost surely, in `L²(P)` and in
  `L¹(P)`.

Proof: the `L²` sum of `exists_l2Sum_centeredOsBound_lattice` (the printed colouring argument,
with the passage to infinitely many indices filled there) is almost surely the pointwise sum
(`ae_eq_tsum_of_tendsto_eLpNorm`). -/
theorem centeredOsBound_tsum_lattice [IsProbabilityMeasure P] {d : ℕ}
    {F : Set (Vec d) → MeasurableSpace Ω} (hF : HasUnitRange P F) (hmono : Monotone F)
    {L : ℝ} (hL : 1 ≤ L) (I : Set (Fin d → ℤ)) (hI : I.Nonempty)
    {U : (Fin d → ℤ) → Set (Vec d)} (hU : ∀ k, MeasurableSet (U k))
    (hUc : ∀ k ∈ I, ∀ x ∈ U k, ∀ i, |x i - L * k i| < L)
    {X : (Fin d → ℤ) → Ω → ℝ} {s : ℝ} {θ : (Fin d → ℤ) → ℝ}
    (hXloc : ∀ k ∈ I, Measurable[F (U k)] (X k)) (hX : ∀ k ∈ I, CenteredOsBound P (X k) s (θ k))
    (hθ : Summable fun k : I => θ k ^ 2) (hsum : ∀ᵐ ω ∂P, Summable fun k : I => X k ω) :
    CenteredOsBound P (fun ω => ∑' k : I, X k ω) s
        (Real.sqrt (2 * 4 ^ d) * Real.sqrt (∑' k : I, θ k ^ 2)) ∧
      (∀ᵐ ω ∂P, Tendsto (fun G : Finset I => ∑ k ∈ G, X k ω) atTop (𝓝 (∑' k : I, X k ω))) ∧
      Tendsto (fun G : Finset I => eLpNorm (fun ω => ∑ k ∈ G, X k ω - ∑' k : I, X k ω) 2 P)
        atTop (𝓝 0) ∧
      Tendsto (fun G : Finset I => eLpNorm (fun ω => ∑ k ∈ G, X k ω - ∑' k : I, X k ω) 1 P)
        atTop (𝓝 0) := by
  obtain ⟨S, hL2, hbd⟩ :=
    exists_l2Sum_centeredOsBound_lattice hF hmono hL I hI hU hUc hXloc hX hθ
  have hXm : ∀ k : I, Measurable (X k) := fun k => (hX k.1 k.2).1
  have hSeq : S =ᵐ[P] fun ω => ∑' k : I, X k ω :=
    ae_eq_tsum_of_tendsto_eLpNorm (X := fun k : I => X k) hL2 hsum
  have hL2' : Tendsto (fun G : Finset I => eLpNorm (fun ω => ∑ k ∈ G, X k ω - ∑' k : I, X k ω) 2 P)
      atTop (𝓝 0) := by
    refine hL2.congr fun G => eLpNorm_congr_ae ?_
    filter_upwards [hSeq] with ω h
    rw [h]
  refine ⟨hbd.congr_ae (Measurable.tsum hXm) hSeq, ?_, hL2', tendsto_eLpNorm_one_of_two hL2'⟩
  filter_upwards [hsum] with ω h
  exact h.hasSum

end QSH
