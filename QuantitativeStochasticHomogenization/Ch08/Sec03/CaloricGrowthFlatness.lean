import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricGrowthLiouville

/-!
# Lemma 8.11 with the book's `A_k(Q_∞)`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 8.3, Lemma 8.11 (AKM.txt 19740–19762). The printed estimate (8.35) takes the infima over the
growth space `A_k(Q_∞)` (`caloricGrowthSpace`); `lemma_8_11_statement` takes them over the caloric
polynomials `Ā_k = caloricPolys A k` (`caloricFlatness`). By (8.31) the two spaces agree up to
almost everywhere equality on `Q_∞`, so the two infima are equal (`caloricGrowthFlatness_eq`), and
Lemma 8.11 holds with the book's `A_k(Q_∞)` (`lemma_8_11_growth`; for `k = 1`,
`lemma_8_11_growth_one`). This is the parabolic `growthFlatness_eq` / `lemma_3_6_growth`
(`Ch03/Sec02/HarmonicGrowth.lean`).

Inputs, as hypotheses:

* `caloricInteriorDerivative_statement d`: (8.30) at every order on every `Q_R`, for the inclusion
  `A_k(Q_∞) ⊆ Ā_k` a.e. (`exists_caloricPoly_ae_of_caloricGrowthSpace`);
* `caloricPolys_weakSolution_statement d`: a caloric polynomial is a weak solution on every `Q_R`,
  for the inclusion `Ā_k ⊆ A_k(Q_∞)` (`caloricPolys_subset_caloricGrowthSpace`);
* for `k ≥ 2`, `lemma_8_11_statement d Λ α k` (Lemma 8.11 over `Ā_k`); for `k = 1` it is
  `lemma_8_11_statement_one`.
-/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-- `inf_{p ∈ A_k(Q_∞)} ‖u - p‖_{L̲²(Q_r)}`, the infimum of (8.35) over the growth space of the
coefficient field `a`. The infimum exists: the set is bounded below by `0`
(`bddBelow_caloricGrowthFlatness`) and nonempty when `A_k(Q_∞)` is. -/
def caloricGrowthFlatness {Λ : ℝ} (a : CoefficientField d Λ) (k : ℕ) (u : Vec d × ℝ → ℝ)
    (r : ℝ) : ℝ :=
  ⨅ p : caloricGrowthSpace a k,
    scalarRms volume (parabolicCylinder d r) (fun z => u z - (p : Vec d × ℝ → ℝ) z)

theorem bddBelow_caloricGrowthFlatness {Λ : ℝ} (a : CoefficientField d Λ) (k : ℕ)
    (u : Vec d × ℝ → ℝ) (r : ℝ) :
    BddBelow (range fun p : caloricGrowthSpace a k =>
      scalarRms volume (parabolicCylinder d r) (fun z => u z - (p : Vec d × ℝ → ℝ) z)) :=
  ⟨0, by rintro _ ⟨p, rfl⟩; exact Real.sqrt_nonneg _⟩

/-- The normalized `L²` norm only depends on the function almost everywhere on the set. -/
theorem scalarRms_congr_ae_spaceTime {V : Set (Vec d × ℝ)} {f g : Vec d × ℝ → ℝ}
    (h : ∀ᵐ z ∂(volume.restrict V), f z = g z) : scalarRms volume V f = scalarRms volume V g := by
  unfold scalarRms
  congr 1
  exact average_congr (by filter_upwards [h] with z hz; rw [hz])

theorem parabolicCylinder_subset_infiniteParabolicCylinder (r : ℝ) :
    parabolicCylinder d r ⊆ infiniteParabolicCylinder d :=
  fun _ hz => ⟨mem_univ _, hz.2.2⟩

/-- **The distance to `A_k(Q_∞)` is the distance to `Ā_k`** for a constant symmetric matrix `A`
with `1 ≤ A ≤ Λ`, by (8.31): `Ā_k ⊆ A_k(Q_∞)` (`caloricPolys_subset_caloricGrowthSpace`) and every
element of `A_k(Q_∞)` agrees a.e. on `Q_∞ ⊇ Q_r` with an element of `Ā_k`
(`exists_caloricPoly_ae_of_caloricGrowthSpace`). -/
theorem caloricGrowthFlatness_eq (h830 : caloricInteriorDerivative_statement d)
    (hT3 : caloricPolys_weakSolution_statement d) {Λ : ℝ} (A : Mat d) (hA : A.transpose = A)
    (hA0 : ∀ ξ, euclideanSq ξ ≤ dot ξ (A.mulVec ξ))
    (hA1 : ∀ ξ, dot ξ (A.mulVec ξ) ≤ Λ * euclideanSq ξ) (k : ℕ) (u : Vec d × ℝ → ℝ) (r : ℝ) :
    caloricGrowthFlatness (constantCoefficientField (Λ := Λ) A hA hA0 hA1) k u r =
      caloricFlatness A k u r := by
  have hsub := caloricPolys_subset_caloricGrowthSpace (Λ := Λ) hT3 A hA hA0 hA1 k
  have : Nonempty (caloricPolys A k) := ⟨⟨_, zero_mem_caloricPolys A k⟩⟩
  have : Nonempty (caloricGrowthSpace (constantCoefficientField (Λ := Λ) A hA hA0 hA1) k) :=
    ⟨⟨_, hsub (zero_mem_caloricPolys A k)⟩⟩
  unfold caloricGrowthFlatness caloricFlatness
  apply le_antisymm
  · exact le_ciInf fun p =>
      ciInf_le (bddBelow_caloricGrowthFlatness _ k u r) ⟨p.1, hsub p.2⟩
  · refine le_ciInf fun p => ?_
    obtain ⟨q, hq, hpq⟩ := exists_caloricPoly_ae_of_caloricGrowthSpace h830 A hA hA0 hA1 k p.2
    have hr : ∀ᵐ z ∂(volume.restrict (parabolicCylinder d r)), (p : Vec d × ℝ → ℝ) z = q z :=
      ae_restrict_of_ae_restrict_of_subset
        (parabolicCylinder_subset_infiniteParabolicCylinder r) hpq
    rw [scalarRms_congr_ae_spaceTime (g := fun z => u z - q z)
      (by filter_upwards [hr] with z hz; rw [hz])]
    exact ciInf_le (bddBelow_caloricFlatness A k u r) ⟨q, hq⟩

/-- **Lemma 8.11 as printed**, (8.35) with the infima over the book's `A_k(Q_∞)`, from Lemma 8.11
over `Ā_k` (`lemma_8_11_statement`) and `caloricGrowthFlatness_eq`. The constants `θ`, `C` are those
of `lemma_8_11_statement`. -/
theorem lemma_8_11_growth (h830 : caloricInteriorDerivative_statement d)
    (hT3 : caloricPolys_weakSolution_statement d) {Λ α : ℝ} {k : ℕ}
    (h811 : lemma_8_11_statement d Λ α k) (hα : 0 < α) :
    ∃ θ C : ℝ, 0 < θ ∧ θ < 1 / 2 ∧ 0 ≤ C ∧
      ∀ (A : Mat d) (hA : A.transpose = A) (hAb : HomogenizedMatrixBounds A Λ),
      ∀ K X R : ℝ, 1 ≤ X → ∀ u : Vec d × ℝ → ℝ,
      MemLp u 2 (volume.restrict (parabolicCylinder d R)) →
      CaloricApproximationHyp A u α K X R →
      ∀ r : ℝ, X ≤ r → r ≤ R →
        caloricGrowthFlatness (constantCoefficientField (Λ := Λ) A hA (fun ξ => (hAb ξ).1)
            (fun ξ => (hAb ξ).2)) k u (θ * r) ≤
          1 / 4 * θ ^ ((k : ℝ) + 1 - α / 2) *
              caloricGrowthFlatness (constantCoefficientField (Λ := Λ) A hA (fun ξ => (hAb ξ).1)
                (fun ξ => (hAb ξ).2)) k u r +
            C * K * r ^ (-α) * cylinderOscillation u r := by
  obtain ⟨θ, C, hθ0, hθ1, hC, h⟩ := h811 hα
  refine ⟨θ, C, hθ0, hθ1, hC, fun A hA hAb K X R hX u hu hyp r hXr hrR => ?_⟩
  rw [caloricGrowthFlatness_eq h830 hT3, caloricGrowthFlatness_eq h830 hT3]
  exact h A hA hAb K X R hX u hu hyp r hXr hrR

/-- **Lemma 8.11 as printed for `k = 1`**, with the infima over `A_1(Q_∞)`: `lemma_8_11_growth`
with `lemma_8_11_statement_one`. -/
theorem lemma_8_11_growth_one (h830 : caloricInteriorDerivative_statement d)
    (hT3 : caloricPolys_weakSolution_statement d) {Λ α : ℝ} (hΛ : 1 ≤ Λ) (hα : 0 < α) :
    ∃ θ C : ℝ, 0 < θ ∧ θ < 1 / 2 ∧ 0 ≤ C ∧
      ∀ (A : Mat d) (hA : A.transpose = A) (hAb : HomogenizedMatrixBounds A Λ),
      ∀ K X R : ℝ, 1 ≤ X → ∀ u : Vec d × ℝ → ℝ,
      MemLp u 2 (volume.restrict (parabolicCylinder d R)) →
      CaloricApproximationHyp A u α K X R →
      ∀ r : ℝ, X ≤ r → r ≤ R →
        caloricGrowthFlatness (constantCoefficientField (Λ := Λ) A hA (fun ξ => (hAb ξ).1)
            (fun ξ => (hAb ξ).2)) 1 u (θ * r) ≤
          1 / 4 * θ ^ (((1 : ℕ) : ℝ) + 1 - α / 2) *
              caloricGrowthFlatness (constantCoefficientField (Λ := Λ) A hA (fun ξ => (hAb ξ).1)
                (fun ξ => (hAb ξ).2)) 1 u r +
            C * K * r ^ (-α) * cylinderOscillation u r :=
  lemma_8_11_growth h830 hT3 (lemma_8_11_statement_one hΛ α) hα

end QSH
