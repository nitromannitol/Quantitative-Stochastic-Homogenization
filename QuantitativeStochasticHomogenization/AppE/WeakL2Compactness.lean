import Mathlib

/-!
# Weak sequential compactness of bounded sequences in `L²`

Library FILL (no book statement) for the limit `δ → 0` in Lemma E.8 (AKM.txt 30667–30700), where a
bounded family of gradients in `L²(K; ℝ^d)` is passed to the limit in a linear weak formulation.

* `exists_subseq_tendsto_inner`: in a real Hilbert space, a sequence with `‖x n‖ ≤ C` has a
  subsequence converging weakly to some `g` with `‖g‖ ≤ C`, i.e.
  `⟪x (φ n), y⟫ → ⟪g, y⟫` for every `y`.
* `norm_le_liminf_of_tendsto_inner`: weak lower semicontinuity of the norm,
  `‖g‖ ≤ liminf ‖x n‖`.
* `exists_subseq_weakly_tendsto_L2`: the same in `L²(μ; E)` written with functions, for a real
  complete inner product space `E` (for instance `EuclideanSpace ℝ (Fin d)`) and any measure `μ`
  (for instance the Lebesgue measure restricted to a compact `K`): a sequence with
  `∫ ‖f n‖² ≤ M` has a subsequence and a `g ∈ L²` with `∫ ‖g‖² ≤ M`,
  `∫ ⟪f (φ n), ψ⟫ → ∫ ⟪g, ψ⟫` for every `ψ ∈ L²`, and
  `(∫ ‖g‖²)^{1/2} ≤ liminf (∫ ‖f (φ n)‖²)^{1/2}`.

The Hilbert space statement uses the sequential Banach–Alaoglu theorem
(`WeakDual.isSeqCompact_closedBall`) on the closed span of the sequence, which is separable, and
the Riesz representation (`InnerProductSpace.toDual`) on that closed span.
-/

open Set Filter Topology TopologicalSpace MeasureTheory
open scoped RealInnerProductSpace

noncomputable section

namespace QSH

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Weak sequential compactness of balls in a Hilbert space.** Filled gap for AKM.txt
30667–30700 (the weak limit of the bounded gradients in Lemma E.8): a sequence with
`‖x n‖ ≤ C` has a subsequence `x ∘ φ` and a `g` with `‖g‖ ≤ C` such that
`⟪x (φ n), y⟫ → ⟪g, y⟫` for every `y`. Proof: sequential Banach–Alaoglu on the separable closed
span `V` of the sequence, the Riesz representation on `V` for the limit functional, and for
`y ∈ H` the Riesz representative of `u ↦ ⟪y, u⟫` on `V`. -/
theorem exists_subseq_tendsto_inner [CompleteSpace H] (x : ℕ → H) {C : ℝ}
    (hx : ∀ n, ‖x n‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (g : H), StrictMono φ ∧ ‖g‖ ≤ C ∧
      ∀ y : H, Tendsto (fun n => ⟪x (φ n), y⟫) atTop (𝓝 ⟪g, y⟫) := by
  set V : Submodule ℝ H := (Submodule.span ℝ (range x)).topologicalClosure with hVdef
  have hxV : ∀ n, x n ∈ V := fun n =>
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩)
  have hsep : IsSeparable (V : Set H) := by
    rw [hVdef, Submodule.topologicalClosure_coe]
    exact (countable_range x).isSeparable.span.closure
  have : SeparableSpace V := hsep.separableSpace
  have : CompleteSpace V := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let v : ℕ → V := fun n => ⟨x n, hxV n⟩
  let w : ℕ → WeakDual ℝ V := fun n =>
    StrongDual.toWeakDual (InnerProductSpace.toDual ℝ V (v n))
  have hw : ∀ n, w n ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ V) C := by
    intro n
    have hn : ‖InnerProductSpace.toDual ℝ V (v n)‖ ≤ C := by
      rw [LinearIsometryEquiv.norm_map]
      exact hx n
    exact (dist_zero_right _).trans_le hn
  obtain ⟨a, ha, φ, hφ, hlim⟩ := WeakDual.isSeqCompact_closedBall ℝ V 0 C hw
  have ha' : ‖WeakDual.toStrongDual a‖ ≤ C := by simpa using ha
  obtain ⟨g', hg'n, hg'⟩ : ∃ g' : V, ‖g'‖ ≤ C ∧ ∀ u : V, ⟪g', u⟫ = a u :=
    ⟨(InnerProductSpace.toDual ℝ V).symm (WeakDual.toStrongDual a),
      by rw [LinearIsometryEquiv.norm_map]; exact ha',
      fun u => InnerProductSpace.toDual_symm_apply⟩
  refine ⟨φ, (g' : H), hφ, hg'n, fun y => ?_⟩
  obtain ⟨z, hz⟩ : ∃ z : V, ∀ u : V, ⟪z, u⟫ = ⟪y, (u : H)⟫ :=
    ⟨(InnerProductSpace.toDual ℝ V).symm ((innerSL ℝ y).comp V.subtypeL),
      fun u => by rw [InnerProductSpace.toDual_symm_apply]; rfl⟩
  have hev := ((WeakDual.eval_continuous z).tendsto a).comp hlim
  have h1 : ∀ n, ((fun f : WeakDual ℝ V => f z) ∘ (w ∘ φ)) n = ⟪x (φ n), y⟫ := by
    intro n
    calc ((fun f : WeakDual ℝ V => f z) ∘ (w ∘ φ)) n = ⟪v (φ n), z⟫ := rfl
      _ = ⟪z, v (φ n)⟫ := real_inner_comm _ _
      _ = ⟪y, x (φ n)⟫ := hz _
      _ = ⟪x (φ n), y⟫ := real_inner_comm _ _
  have h2 : a z = ⟪(g' : H), y⟫ := by
    calc a z = ⟪g', z⟫ := (hg' z).symm
      _ = ⟪z, g'⟫ := real_inner_comm _ _
      _ = ⟪y, (g' : H)⟫ := hz g'
      _ = ⟪(g' : H), y⟫ := real_inner_comm _ _
  rw [← h2]
  exact hev.congr h1

/-- **Weak lower semicontinuity of the norm.** Filled gap for AKM.txt 30667–30700: if
`‖x n‖ ≤ C` and `⟪x n, g⟫ → ⟪g, g⟫` (in particular if `x n` converges weakly to `g`), then
`‖g‖ ≤ liminf ‖x n‖`. Proof: `⟪x n, g⟫ / ‖g‖ ≤ ‖x n‖` by Cauchy–Schwarz, and the left side tends
to `‖g‖`. -/
theorem norm_le_liminf_of_tendsto_inner {x : ℕ → H} {g : H} {C : ℝ} (hx : ∀ n, ‖x n‖ ≤ C)
    (h : Tendsto (fun n => ⟪x n, g⟫) atTop (𝓝 ⟪g, g⟫)) :
    ‖g‖ ≤ liminf (fun n => ‖x n‖) atTop := by
  have hco : IsCoboundedUnder (· ≥ ·) atTop (fun n => ‖x n‖) :=
    isCoboundedUnder_ge_of_le atTop hx
  rcases eq_or_ne g 0 with rfl | hg
  · rw [norm_zero]
    exact le_liminf_of_le hco (Eventually.of_forall fun n => norm_nonneg _)
  · have hpos : 0 < ‖g‖ := norm_pos_iff.mpr hg
    have h' : Tendsto (fun n => ⟪x n, g⟫ / ‖g‖) atTop (𝓝 ‖g‖) := by
      have := h.div_const ‖g‖
      rwa [real_inner_self_eq_norm_sq, sq, mul_div_assoc, div_self hpos.ne', mul_one] at this
    calc ‖g‖ = liminf (fun n => ⟪x n, g⟫ / ‖g‖) atTop := h'.liminf_eq.symm
      _ ≤ liminf (fun n => ‖x n‖) atTop := by
        refine liminf_le_liminf (Eventually.of_forall fun n => ?_) h'.isBoundedUnder_ge hco
        rw [div_le_iff₀ hpos]
        exact real_inner_le_norm _ _

end Hilbert

section L2

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The `L²` pairing of two square integrable functions is the integral of their pointwise inner
product. -/
theorem integral_inner_eq_inner_toLp {f g : X → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ x, ⟪f x, g x⟫ ∂μ = ⟪hf.toLp f, hg.toLp g⟫ := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
  rw [hfx, hgx]

/-- The squared `L²` norm of an element of `L²` is the integral of the squared pointwise norm. -/
theorem Lp_two_norm_sq_eq_integral (G : Lp E 2 μ) : ‖G‖ ^ 2 = ∫ x, ‖G x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]

/-- The squared `L²` norm of `f` seen in `L²` is `∫ ‖f‖²`. -/
theorem norm_toLp_two_sq {f : X → E} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, ← integral_inner_eq_inner_toLp hf hf]
  simp_rw [real_inner_self_eq_norm_sq]

/-- **Weak sequential compactness in `L²(μ; E)`.** Filled gap for AKM.txt 30667–30700 (the weak
limit of the bounded gradients in Lemma E.8; `E = EuclideanSpace ℝ (Fin d)`, `μ` the Lebesgue
measure on a compact):
a sequence of square integrable `f n` with `∫ ‖f n‖² ≤ M` has a subsequence `f ∘ φ` and a square
integrable `g` with `∫ ‖g‖² ≤ M` such that `∫ ⟪f (φ n), ψ⟫ → ∫ ⟪g, ψ⟫` for every square
integrable `ψ`, and `(∫ ‖g‖²)^{1/2} ≤ liminf (∫ ‖f (φ n)‖²)^{1/2}`. -/
theorem exists_subseq_weakly_tendsto_L2 [CompleteSpace E] (f : ℕ → X → E)
    (hf : ∀ n, MemLp (f n) 2 μ) {M : ℝ} (hM : ∀ n, ∫ x, ‖f n x‖ ^ 2 ∂μ ≤ M) :
    ∃ (φ : ℕ → ℕ) (g : X → E), StrictMono φ ∧ MemLp g 2 μ ∧ ∫ x, ‖g x‖ ^ 2 ∂μ ≤ M ∧
      (∀ ψ : X → E, MemLp ψ 2 μ →
        Tendsto (fun n => ∫ x, ⟪f (φ n) x, ψ x⟫ ∂μ) atTop (𝓝 (∫ x, ⟪g x, ψ x⟫ ∂μ))) ∧
      √(∫ x, ‖g x‖ ^ 2 ∂μ) ≤ liminf (fun n => √(∫ x, ‖f (φ n) x‖ ^ 2 ∂μ)) atTop := by
  let F : ℕ → Lp E 2 μ := fun n => (hf n).toLp (f n)
  have hFn : ∀ n, ‖F n‖ = √(∫ x, ‖f n x‖ ^ 2 ∂μ) := fun n => by
    rw [← norm_toLp_two_sq (hf n), Real.sqrt_sq (norm_nonneg _)]
  have hFb : ∀ n, ‖F n‖ ≤ √M := fun n => by
    rw [hFn]
    exact Real.sqrt_le_sqrt (hM n)
  obtain ⟨φ, G, hφ, hGb, hlim⟩ := exists_subseq_tendsto_inner F hFb
  have hGn : ‖G‖ = √(∫ x, ‖G x‖ ^ 2 ∂μ) := by
    rw [← Lp_two_norm_sq_eq_integral, Real.sqrt_sq (norm_nonneg _)]
  have hM0 : 0 ≤ M := (integral_nonneg fun x => sq_nonneg _).trans (hM 0)
  refine ⟨φ, ⇑G, hφ, Lp.memLp G, ?_, fun ψ hψ => ?_, ?_⟩
  · rw [← Lp_two_norm_sq_eq_integral]
    calc ‖G‖ ^ 2 ≤ (√M) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hGb 2
      _ = M := Real.sq_sqrt hM0
  · have h1 : ∀ n, ⟪F (φ n), hψ.toLp ψ⟫ = ∫ x, ⟪f (φ n) x, ψ x⟫ ∂μ := fun n =>
      (integral_inner_eq_inner_toLp (hf (φ n)) hψ).symm
    have h2 : ∫ x, ⟪G x, ψ x⟫ ∂μ = ⟪G, hψ.toLp ψ⟫ := by
      rw [MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hψ.coeFn_toLp] with x hx
      rw [hx]
    rw [h2]
    exact (hlim (hψ.toLp ψ)).congr h1
  · have hfun : (fun n => √(∫ x, ‖f (φ n) x‖ ^ 2 ∂μ)) = fun n => ‖F (φ n)‖ :=
      funext fun n => (hFn (φ n)).symm
    rw [← hGn, hfun]
    exact norm_le_liminf_of_tendsto_inner (x := fun n => F (φ n)) (fun n => hFb (φ n)) (hlim G)

end L2

end QSH
