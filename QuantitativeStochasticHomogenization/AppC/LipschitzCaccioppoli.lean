import QuantitativeStochasticHomogenization.AppC.LipschitzKappa

/-!
# Global Caccioppoli estimate on bounded Lipschitz domains

Lemma C.8 of Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale
Regularity*, Appendix C, gives (C.17) and (C.18) for a bounded Lipschitz domain. The domain here
has the one-sided charts of Definition B.1. The source is represented by `h = f + ∇·F` with
`f` and `F` in `L²(U)`, rather than by an arbitrary element of `H^{-1}(U)`. The same representation
is restricted to `B_r(z) ∩ U` in (C.18). The divergence representation theorem for bounded open sets
in `AppB.DivergenceRepresentation` replaces an already represented source with finite negative
Sobolev norm by a divergence of an `L^p` field; it does not construct a representation for an
arbitrary dual element.

The proof follows the book (lines 29044-29047 of the text): (C.17) by testing the equation with
`u` (`lemma_C_8_energy`); (C.18) as in the proof of Lemma C.2 (`boundaryCaccioppoli`, with the
Poincaré inequality in `H¹₀(B_r(z) ∩ U)`), with the volume factor
`|B_r(z) ∩ U| / |B_{r/2}(z) ∩ U| ≤ κ_U²` controlled by `κ_U < ∞` of (C.13), finite since `U` is
Lipschitz (`kappaConstant_lt_top_of_isLipschitzDomain`).
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

open LipschitzChart

/-- **Lemma C.8 (global Caccioppoli estimate)** on a bounded Lipschitz domain. There is
`C(U, d, Λ)` such that for `h = f + ∇·F ∈ H^{-1}(U)` with `f ∈ L²(U)`, `F ∈ L²(U; ℝ^d)` and
`u ∈ H¹₀(U)` solving `-∇·(a∇u) = h` in `U`, `‖∇u‖_{L̲²(U)} ≤ C ‖h‖_{H̲^{-1}(U)}` (C.17) and, for
every `z ∈ ∂U` and `r > 0`,
`‖∇u‖_{L̲²(B_{r/2}(z) ∩ U)} ≤ C (r^{-1} ‖u‖_{L̲²(B_r(z) ∩ U)} + ‖h‖_{H̲^{-1}(B_r(z) ∩ U)})` (C.18).

Stated for an open set `U` with Lipschitz boundary (`IsCkAlphaOpenSet 0 1 U`, not necessarily
connected); the form for Lipschitz domains is `lemma_C_8`. -/
theorem lemma_C_8_of_isLipschitzOpenSet {Λ : ℝ} (hΛ : 1 ≤ Λ) {U : Set (Vec d)}
    (hU : IsCkAlphaOpenSet 0 1 U) (hne : U.Nonempty)
    (hUb : Bornology.IsBounded U) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (u : Vec d → ℝ) (g : Vec d → Vec d)
      (f : Vec d → ℝ) (F : Vec d → Vec d), H01 U u g →
      MemLp f 2 (volume.restrict U) →
      (∀ i, MemLp (fun x => F x i) 2 (volume.restrict U)) →
      HasWeakDivergence U (fun x => (a x).mulVec (g x) + F x) (fun x => -f x) →
      ENNReal.ofReal (vectorRms volume U g) ≤
          ENNReal.ofReal C * negativeSobolevOneNorm 2 U f F ∧
        ∀ z ∈ frontier U, ∀ r : ℝ, 0 < r →
          ENNReal.ofReal (vectorRms volume (ball z (r / 2) ∩ U) g) ≤
            ENNReal.ofReal C * (ENNReal.ofReal (r⁻¹ * scalarRms volume (ball z r ∩ U) u) +
              negativeSobolevOneNorm 2 (ball z r ∩ U) f F) := by
  obtain ⟨C₀, hC₀, h17⟩ := lemma_C_8_energy hΛ hU.1 hUb (hU.1.measure_pos volume hne).ne'
  rcases Nat.eq_zero_or_pos d with hd0 | hd
  · subst hd0
    refine ⟨C₀, hC₀, fun a u g f F hu hf hF hdiv => ⟨h17 a u g f F hu hf hF hdiv, ?_⟩⟩
    intro z _ r _
    have h0 : vectorRms volume (ball z (r / 2) ∩ U) g = 0 := by
      simp [vectorRms, euclideanSq, dot]
    rw [h0, ENNReal.ofReal_zero]
    exact bot_le
  have hκ : kappaConstant U ≠ ⊤ := (kappaConstant_lt_top_of_isLipschitzOpenSet hd hU hUb).ne
  set C₁ := Real.sqrt ((kappaConstant U).toReal ^ 2 *
    (2 * (256 * caccioppoliTestConstant d + 2 * caccioppoliTestConstant d ^ 2 + 16384 * Λ)))
  refine ⟨max C₀ C₁, lt_max_of_lt_left hC₀, fun a u g f F hu hf hF hdiv => ⟨?_, ?_⟩⟩
  · exact (h17 a u g f F hu hf hF hdiv).trans (by gcongr; exact le_max_left _ _)
  intro z hz r hr
  exact (boundaryCaccioppoli_of_kappa hd hΛ hU.1 hκ a hu hf hF hdiv hz hr).trans
    (by gcongr; exact le_max_right _ _)

/-- `lemma_C_8_of_isLipschitzOpenSet` for a Lipschitz domain (Definition B.1). -/
theorem lemma_C_8 {Λ : ℝ} (hΛ : 1 ≤ Λ) {U : Set (Vec d)} (hU : IsLipschitzDomain U)
    (hUb : Bornology.IsBounded U) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (u : Vec d → ℝ) (g : Vec d → Vec d)
      (f : Vec d → ℝ) (F : Vec d → Vec d), H01 U u g →
      MemLp f 2 (volume.restrict U) →
      (∀ i, MemLp (fun x => F x i) 2 (volume.restrict U)) →
      HasWeakDivergence U (fun x => (a x).mulVec (g x) + F x) (fun x => -f x) →
      ENNReal.ofReal (vectorRms volume U g) ≤
          ENNReal.ofReal C * negativeSobolevOneNorm 2 U f F ∧
        ∀ z ∈ frontier U, ∀ r : ℝ, 0 < r →
          ENNReal.ofReal (vectorRms volume (ball z (r / 2) ∩ U) g) ≤
            ENNReal.ofReal C * (ENNReal.ofReal (r⁻¹ * scalarRms volume (ball z r ∩ U) u) +
              negativeSobolevOneNorm 2 (ball z r ∩ U) f F) :=
  lemma_C_8_of_isLipschitzOpenSet hΛ (IsCkAlphaDomain.isCkAlphaOpenSet hU) hU.2.1.nonempty hUb

end QSH
