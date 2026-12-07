import QuantitativeStochasticHomogenization.AppB.TraceStatements

/-!
# Chart data of a bounded Lipschitz domain

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Appendix B, Definition B.1 and the proof of Lemma 6.14 (Step 1): a bounded Lipschitz domain `U`
has finitely many charts, with one Lipschitz constant, covering `∂U`.

* `exists_lipschitzChartBall`: a boundary point `x` of a Lipschitz domain has a chart on a ball
  `B_ρ(x)`: an orthogonal matrix, a coordinate `i` and a function `γ` of the other `d - 1`
  coordinates, Lipschitz on all of `ℝ^{d-1}` (the McShane extension of the chart function of
  Definition B.1, which is Lipschitz on an open set of coordinates containing the image of the
  chart neighborhood), with `U ∩ B_ρ(x) = {y ∈ B_ρ(x) : γ(y') < (Q y)_i}`;
* `exists_lipschitzChartBalls`: finitely many such balls `B_{ρ_j}(x_j)` with one constant `L` (the
  maximum), whose smaller balls `B_{ρ_j/8}(x_j)` already cover the compact set `∂U`;
* `exists_isLipschitzChartCover`: the statement `exists_isLipschitzChartCover_statement`.
-/

open Set
open scoped NNReal Matrix

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **A chart on a ball.** A boundary point of a Lipschitz domain has a ball `B_ρ(x)` on which the
domain is the region above the graph of a function that is Lipschitz on all of `ℝ^{d-1}`. -/
theorem exists_lipschitzChartBall {U : Set (Vec d)} (hU : IsLipschitzDomain U) {x : Vec d}
    (hx : x ∈ frontier U) :
    ∃ (ρ : ℝ) (Q : Matrix (Fin d) (Fin d) ℝ) (i : Fin d)
      (γ : ({k : Fin d // k ≠ i} → ℝ) → ℝ) (L : ℝ≥0),
      0 < ρ ∧ Q ∈ Matrix.orthogonalGroup (Fin d) ℝ ∧ LipschitzWith L γ ∧
      U ∩ Metric.ball x ρ =
        {y ∈ Metric.ball x ρ | γ (coordsExcept i (Q *ᵥ y)) < (Q *ᵥ y) i} := by
  obtain ⟨N, hNo, hxN, Q, hQ, i, γ, W, -, hNW, hγ, hUN⟩ := hU.2.2 x hx
  obtain ⟨L, hL⟩ := isCkAlphaOn_zero_one_iff.1 hγ
  obtain ⟨g, hg, hEq⟩ := hL.extend_real
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hNo x hxN
  have key : ∀ y ∈ N, y ∈ U ↔ g (coordsExcept i (Q *ᵥ y)) < (Q *ᵥ y) i := fun y hy => by
    have e : γ (coordsExcept i (Q *ᵥ y)) = g (coordsExcept i (Q *ᵥ y)) := hEq (hNW hy)
    constructor
    · intro hyU
      have := ((Set.ext_iff.1 hUN y).1 ⟨hyU, hy⟩).2
      rwa [e] at this
    · intro h
      exact ((Set.ext_iff.1 hUN y).2 ⟨hy, by rw [e]; exact h⟩).1
  refine ⟨ρ, Q, i, g, L, hρ, hQ, hg, ?_⟩
  ext y
  constructor
  · rintro ⟨hyU, hyb⟩
    exact ⟨hyb, (key y (hball hyb)).1 hyU⟩
  · rintro ⟨hyb, h⟩
    exact ⟨(key y (hball hyb)).2 h, hyb⟩

/-- **Finitely many chart balls with one constant.** A bounded Lipschitz domain has finitely many
chart balls `B_{ρ_j}(x_j)` with functions `γ_j` that are `L`-Lipschitz on `ℝ^{d-1}` for one `L`
and `U ∩ B_{ρ_j}(x_j) = {y ∈ B_{ρ_j}(x_j) : γ_j(y') < (Q_j y)_{i_j}}`, such that the balls
`B_{ρ_j/8}(x_j)` cover `∂U`. -/
theorem exists_lipschitzChartBalls {U : Set (Vec d)} (hU : IsLipschitzDomain U)
    (hUb : Bornology.IsBounded U) :
    ∃ (J : ℕ) (L : ℝ≥0) (x : Fin J → Vec d) (ρ : Fin J → ℝ)
      (Q : Fin J → Matrix (Fin d) (Fin d) ℝ) (i : Fin J → Fin d)
      (γ : (j : Fin J) → ({k : Fin d // k ≠ i j} → ℝ) → ℝ),
      (∀ j, 0 < ρ j) ∧ (∀ j, Q j ∈ Matrix.orthogonalGroup (Fin d) ℝ) ∧
      (∀ j, LipschitzWith L (γ j)) ∧
      (∀ j, U ∩ Metric.ball (x j) (ρ j) =
        {y ∈ Metric.ball (x j) (ρ j) | γ j (coordsExcept (i j) (Q j *ᵥ y)) < (Q j *ᵥ y) (i j)}) ∧
      frontier U ⊆ ⋃ j, Metric.ball (x j) (ρ j / 8) := by
  have hK : IsCompact (frontier U) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier
      (hUb.closure.subset frontier_subset_closure)
  choose ρ Q i γ L hρ hQ hγ hch using fun x : frontier U => exists_lipschitzChartBall hU x.2
  obtain ⟨t, hcov⟩ := hK.elim_nhds_subcover'
    (fun x hx => Metric.ball x (ρ ⟨x, hx⟩ / 8)) fun x hx =>
      Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by linarith [hρ ⟨x, hx⟩]))
  refine ⟨t.card, t.sup L, fun j => ((t.equivFin.symm j).1 : Vec d),
    fun j => ρ (t.equivFin.symm j).1, fun j => Q (t.equivFin.symm j).1,
    fun j => i (t.equivFin.symm j).1, fun j => γ (t.equivFin.symm j).1,
    fun j => hρ _, fun j => hQ _, fun j => ?_, fun j => hch _, ?_⟩
  · exact (hγ _).weaken (Finset.le_sup (t.equivFin.symm j).2)
  · intro w hw
    obtain ⟨x, hx, hwx⟩ := mem_iUnion₂.1 (hcov hw)
    refine mem_iUnion.2 ⟨t.equivFin ⟨x, hx⟩, ?_⟩
    simpa using hwx

/-- **A bounded Lipschitz domain has chart data** (the statement
`exists_isLipschitzChartCover_statement`). -/
theorem exists_isLipschitzChartCover : exists_isLipschitzChartCover_statement := by
  intro d U hU hUb
  obtain ⟨J, L, x, ρ, Q, i, γ, hρ, hQ, hγ, hch, hcov⟩ := exists_lipschitzChartBalls hU hUb
  refine ⟨J, L, hU.1, fun j => Metric.ball (x j) (ρ j), Q, i, γ, fun j => Metric.isOpen_ball,
    hQ, hγ, hch, ?_⟩
  exact hcov.trans (iUnion_mono fun j => Metric.ball_subset_ball (by linarith [hρ j]))

end QSH
