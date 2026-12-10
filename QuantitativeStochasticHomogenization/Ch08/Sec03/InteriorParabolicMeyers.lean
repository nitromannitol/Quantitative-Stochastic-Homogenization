import QuantitativeStochasticHomogenization.Ch08.Sec02.GlobalMeyersLocal

/-!
# The interior parabolic Meyers estimate (statement)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 8.3. The book gives no proof of Theorem 8.7 (AKM.txt 19589); its proof is that of
Theorem 3.3 transposed, and where that proof uses the interior Meyers estimate (Theorem C.1,
AKM.txt 28668–28675, in (3.14)) the parabolic proof uses the estimate stated here. It is not in
the book: the book states only the global parabolic estimate (8.17) and refers to Appendix C for
its proof (AKM.txt 19158–19163).

Filled gap: no printed step is replaced. The statement is the parabolic form of Theorem C.1 for a
right-hand side in divergence form (`theorem_C_1_divergence`), on the cylinders
`Q_r = B_r × (-r², 0]` of Section 8.1.

The approved `interior_parabolic_meyers_statement` of `Statements.lean` (the (3.14) form) stays
the interface used by the proof of Theorem 8.7 (plan row T8). The statement here is the
C.1-type input from which that form is derived (Caccioppoli plus translated cylinders).
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **The interior parabolic Meyers estimate**, the parabolic form of Theorem C.1 (AKM.txt
28668–28675) for a right-hand side in divergence form. For `d ≥ 1` and `Λ ≥ 1` there are
`δ(d, Λ) > 0` and `C(d, Λ) < ∞` such that, for `p ∈ (2, ∞)`, `r > 0`, `F ∈ L^p(Q_r; ℝ^d)` and a
weak solution `u ∈ H¹_par(Q_r)` of `∂ₜu - ∇·(a∇u) = ∇·F` in `Q_r`,
`‖∇u‖_{L̲^{(2+δ)∧p}(Q_{r/2})} ≤ C (‖∇u‖_{L̲²(Q_r)} + ‖F‖_{L̲^{(2+δ)∧p}(Q_r)})`.

The norms are extended-real valued and `∇u ∈ L²(Q_r)` is part of `u : PDE.ParH1Function`, so the
right side is finite and the left side is the norm of an almost everywhere measurable function.
The solution is taken on the open time interval `(-r², 0)`. -/
def interior_parabolic_meyers_divergence_statement (d : ℕ) (Λ : ℝ) : Prop :=
  1 ≤ d → 1 ≤ Λ →
  ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 ≤ C ∧ ∀ (p r : ℝ), 2 < p → 0 < r →
    ∀ (a : CoefficientField d Λ)
      (u : PDE.ParH1Function (ball (0 : Vec d) r) (Ioo (-r ^ 2) 0)) (F : Vec d × ℝ → Vec d),
    (∀ i, MemLp (fun z => F z i) (ENNReal.ofReal p)
      (volume.restrict (parabolicCylinder d r))) →
    IsParabolicSolution a (ball 0 r) (Ioo (-r ^ 2) 0) u F →
    spaceTimeMeanLpNorm (parabolicCylinder d (r / 2)) (ENNReal.ofReal (min (2 + δ) p))
        (fun z => euclideanNorm (u.grad z)) ≤
      ENNReal.ofReal C *
        (spaceTimeMeanLpNorm (parabolicCylinder d r) 2 (fun z => euclideanNorm (u.grad z)) +
          spaceTimeMeanLpNorm (parabolicCylinder d r) (ENNReal.ofReal (min (2 + δ) p))
            (fun z => euclideanNorm (F z)))

end QSH
