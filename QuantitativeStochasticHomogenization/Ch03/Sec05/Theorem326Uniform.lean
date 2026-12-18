import QuantitativeStochasticHomogenization.Ch03.Sec05.Theorem326
import QuantitativeStochasticHomogenization.Ch03.Sec05.Lemma331Hypotheses
import QuantitativeStochasticHomogenization.Ch03.Sec05.Lemma329to332Statements

/-!
# Theorem 3.26 with one constant at every boundary point: the statements

Armstrong-Kuusi-Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Theorem 3.26 (pp. 106–107) and its proof, Lemmas 3.29, 3.31 and 3.32 (pp. 108–114); the use
at every boundary point with one constant in the proof of Lemma 7.15, Step 2 (p. 293).

* The conclusions of the frozen statements as predicates of the domain, after their constants:
  `Lemma329ConclusionAt`, `Lemma331ConclusionAt`, `Lemma332ConclusionAt`,
  `BoundaryMeyersConclusionAt`, `Theorem326ConclusionAt`; each frozen statement is its predicate
  after `∃` constants, by `Iff.rfl` (`lemma_3_29_statement_iff`, ..., `theorem_3_26_statement_iff`).
* `Theorem326EstimateAt`, `theorem326UniformAt`, `theorem_3_26_of_uniform` (the point `z = 0`);
  `theorem_3_26_uniform_statement_iff`: the flat form of the statement.
* `theorem_3_26_uniform_statement`: Theorem 3.26 for every translate `U - z`, `z ∈ ∂U`, of a
  bounded `C^{1,γ}` domain, with one constant. Filled gap: the print states Theorem 3.26 at one
  boundary point, with `C(s, γ, U, d, Λ)` taken from the `C^{1,γ}` chart there (Definition B.1 is
  pointwise); the proof of Lemma 7.15 uses it at every boundary point with one constant. For
  bounded `U` a finite chart cover gives chart numbers valid at every `z ∈ ∂U`
  (`exists_boundaryChartDataAt_uniform`, in `Theorem326UniformCharts`), and every constant of
  the printed proof depends on `U` only through these and the numbers of the domain
  (`GlobalDomainData`: `D`, `|U|`, the Sobolev-Poincaré constant); this is what
  `theorem_3_26_of_data` (in `Theorem326UniformFinal`) proves.
-/

open MeasureTheory Set
open scoped ENNReal NNReal Matrix Pointwise

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The conclusions of the frozen statements, as predicates of the domain -/

/-- The conclusion (3.119) of Lemma 3.29 at the boundary point `0` of `W` with the constant `C`:
the body of `lemma_3_29_statement` after `∃ C, 0 ≤ C`. -/
def Lemma329ConclusionAt (d : ℕ) (Λ : ℝ) (γ : ℝ≥0) (U : Set (Vec d)) (C : ℝ) : Prop :=
  ∀ A : Mat d, A.transpose = A → HomogenizedMatrixBounds A Λ →
    ∀ R : ℝ, 0 < R → ∀ g : Vec d → ℝ, ContDiff ℝ 1 g →
    ∀ (u : Vec d → ℝ) (G : Vec d → Vec d),
      H1 (ball 0 R ∩ U) u G →
      HasWeakDivergence (ball 0 R ∩ U) (fun x => A.mulVec (G x)) (fun _ => 0) →
      VanishesOnFrontierWithin (ball 0 R) U (fun x => u x - g x) (fun x => G x - gradient g x) →
      ∀ θ : ℝ, 0 < θ → θ ≤ 1 / 8 →
        ENNReal.ofReal (⨅ q : Vec d,
            scalarRms volume (ball 0 (θ * R) ∩ U) (fun x => u x - (g 0 + dot q x))) ≤
          ENNReal.ofReal (C * θ ^ 2 * ⨅ q : Vec d,
            scalarRms volume (ball 0 R ∩ U) (fun x => u x - (g 0 + dot q x))) +
          ENNReal.ofReal (C * θ ^ (-(d : ℝ) / 2) * R ^ (γ : ℝ)) *
            (ENNReal.ofReal (scalarRms volume (ball 0 R ∩ U) (fun x => u x - g x)) +
              ENNReal.ofReal R * holderSeminorm (γ : ℝ) (ball 0 R ∩ U) (gradient g))

theorem lemma_3_29_statement_iff : lemma_3_29_statement ↔
    ∀ (d : ℕ) (Λ : ℝ) (γ : ℝ≥0) (U : Set (Vec d)), 2 ≤ d → 1 ≤ Λ → 0 < γ → γ ≤ 1 →
      IsCkAlphaDomain 1 γ U → Bornology.IsBounded U → (0 : Vec d) ∈ frontier U →
      ∃ C : ℝ, 0 ≤ C ∧ Lemma329ConclusionAt d Λ γ U C := Iff.rfl

/-- The conclusion (3.134)-(3.136) of Lemma 3.31 at the boundary point `0` of `W`, exponent `α`,
constant `C`, scale `T`: the body of `lemma_3_31_statement` after `∃ C T, 0 < C ∧ 0 < T`. -/
def Lemma331ConclusionAt (d : ℕ) (Λ α s : ℝ) (U : Set (Vec d)) (C T : ℝ) : Prop :=
  ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
    ∃ X : CoefficientField d Λ → ℝ, OsBound P X s C ∧ (∀ a, 1 ≤ X a) ∧ ∀ᵐ a ∂P,
      ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ R : ℝ, X a ≤ R → ε * R ≤ T →
      ∀ g : Vec d → ℝ, ContDiff ℝ 1 g →
      ∀ (u : Vec d → ℝ) (G : Vec d → Vec d),
        H1 (ball 0 (ε * R) ∩ U) u G →
        HasWeakDivergence (ball 0 (ε * R) ∩ U) (fun x => (a.field (ε⁻¹ • x)).mulVec (G x))
          (fun _ => 0) →
        VanishesOnFrontierWithin (ball 0 (ε * R)) U (fun x => u x - g x)
          (fun x => G x - gradient g x) →
        ∃ (ubar : Vec d → ℝ) (Gbar : Vec d → Vec d),
          H1 (ball 0 (ε * R / 2) ∩ U) ubar Gbar ∧
          HasWeakDivergence (ball 0 (ε * R / 2) ∩ U)
            (fun x => (homogenizedMatrix P).mulVec (Gbar x)) (fun _ => 0) ∧
          VanishesOnFrontierWithin (ball 0 (ε * R / 2)) U (fun x => ubar x - u x)
            (fun x => Gbar x - G x) ∧
          ENNReal.ofReal (scalarRms volume (ball 0 (ε * R / 2) ∩ U) (fun x => u x - ubar x)) ≤
            ENNReal.ofReal (C * R ^ (-(α * (d - s)))) *
              (ENNReal.ofReal (scalarRms volume (ball 0 (ε * R) ∩ U) (fun x => u x - g 0)) +
                ENNReal.ofReal (ε * R) *
                  ⨆ x ∈ ball (0 : Vec d) (ε * R) ∩ frontier U,
                    ENNReal.ofReal (euclideanNorm (gradient g x)))

theorem lemma_3_31_statement_iff : lemma_3_31_statement ↔
    ∀ (d : ℕ) (Λ : ℝ), 2 ≤ d → 1 < Λ → ∃ α : ℝ, 0 < α ∧
    ∀ (s : ℝ) (γ : ℝ≥0) (U : Set (Vec d)), 0 < s → s < d → 0 < γ → γ ≤ 1 →
      IsCkAlphaDomain 1 γ U → (0 : Vec d) ∈ frontier U →
      ∃ C T : ℝ, 0 < C ∧ 0 < T ∧ Lemma331ConclusionAt d Λ α s U C T := Iff.rfl

/-- The conclusion (3.139) of Lemma 3.32 at the boundary point `0` of `W` with the constant `C`:
the body of `lemma_3_32_statement` after `∃ C, 0 ≤ C`. -/
def Lemma332ConclusionAt (d : ℕ) (Λ α K : ℝ) (γ : ℝ≥0) (U : Set (Vec d)) (C : ℝ) : Prop :=
  ∀ A : Mat d, A.transpose = A → HomogenizedMatrixBounds A Λ →
    ∀ X ε R : ℝ, 1 ≤ X → 0 < ε → ε < 1 → 2 * ε * X ≤ R →
    ∀ g : Vec d → ℝ, ContDiff ℝ 1 g →
    ∀ u : Vec d → ℝ, MemLp u 2 (volume.restrict (ball 0 R ∩ U)) →
    (∀ r : ℝ, X * ε ≤ r → r ≤ R / 2 → ∃ (w : Vec d → ℝ) (W : Vec d → Vec d),
        H1 (ball 0 (r / 2) ∩ U) w W ∧
        HasWeakDivergence (ball 0 (r / 2) ∩ U) (fun x => A.mulVec (W x)) (fun _ => 0) ∧
        VanishesOnFrontierWithin (ball 0 (r / 2)) U (fun x => w x - g x)
          (fun x => W x - gradient g x) ∧
        ENNReal.ofReal (scalarRms volume (ball 0 (r / 2) ∩ U) (fun x => u x - w x)) ≤
          ENNReal.ofReal (K * (ε / r) ^ α) *
            (ENNReal.ofReal (scalarRms volume (ball 0 r ∩ U) (fun x => u x - g 0)) +
              ENNReal.ofReal r *
                ⨆ x ∈ ball (0 : Vec d) r ∩ frontier U,
                  ENNReal.ofReal (euclideanNorm (gradient g x)))) →
    ∀ r : ℝ, ε * X ≤ r → r ≤ R →
      ENNReal.ofReal (1 / r * scalarRms volume (ball 0 r ∩ U) (fun x => u x - g 0)) ≤
        ENNReal.ofReal (C / R * scalarRms volume (ball 0 R ∩ U) (fun x => u x - g 0)) +
        ENNReal.ofReal (C * R ^ (γ : ℝ)) * holderSeminorm (γ : ℝ) (ball 0 R ∩ U) (gradient g) +
        ENNReal.ofReal C *
          ⨆ x ∈ ball (0 : Vec d) R ∩ U, ENNReal.ofReal (euclideanNorm (gradient g x))

theorem lemma_3_32_statement_iff : lemma_3_32_statement ↔
    ∀ (d : ℕ) (Λ α K : ℝ) (γ : ℝ≥0) (U : Set (Vec d)), 2 ≤ d → 1 ≤ Λ → 0 < α → α ≤ 1 →
      1 ≤ K → 0 < γ → γ ≤ 1 → IsCkAlphaDomain 1 γ U → Bornology.IsBounded U →
      (0 : Vec d) ∈ frontier U → ∃ C : ℝ, 0 ≤ C ∧ Lemma332ConclusionAt d Λ α K γ U C := Iff.rfl

/-- The conclusion of the boundary Meyers estimate (`BoundaryMeyersStatement`) at the boundary
point `0` of `W`, exponent `2 + δ`, constant `C`, scale `T`. -/
def BoundaryMeyersConclusionAt (d : ℕ) (Λ δ : ℝ) (U : Set (Vec d)) (C T : ℝ) : Prop :=
  ∀ (a : CoefficientField d Λ) (ε t : ℝ), 0 < ε → 0 < t → t ≤ T →
    ∀ g : Vec d → ℝ, ContDiff ℝ 1 g →
    ∀ (u : Vec d → ℝ) (G : Vec d → Vec d),
      H1 (ball 0 t ∩ U) u G →
      HasWeakDivergence (ball 0 t ∩ U) (fun x => (a.field (ε⁻¹ • x)).mulVec (G x)) (fun _ => 0) →
      VanishesOnFrontierWithin (ball 0 t) U (fun x => u x - g x) (fun x => G x - gradient g x) →
      IsW1p (ball 0 (7 / 8 * t) ∩ U) (ENNReal.ofReal (2 + δ)) u G ∧
      PDE.eLpMeanNormOn (ball 0 (7 / 8 * t) ∩ U) (ENNReal.ofReal (2 + δ))
          (fun x => euclideanNorm (G x)) ≤
        ENNReal.ofReal C *
          (ENNReal.ofReal (t⁻¹ * scalarRms volume (ball 0 t ∩ U) (fun x => u x - g 0)) +
            ⨆ x ∈ ball (0 : Vec d) t ∩ frontier U, ENNReal.ofReal (euclideanNorm (gradient g x)))

theorem boundaryMeyersStatement_iff : BoundaryMeyersStatement ↔
    ∀ (d : ℕ) (Λ : ℝ), 2 ≤ d → 1 < Λ → ∃ δ : ℝ, 0 < δ ∧
    ∀ (γ : ℝ≥0) (U : Set (Vec d)), 0 < γ → γ ≤ 1 →
      IsCkAlphaDomain 1 γ U → (0 : Vec d) ∈ frontier U →
      ∃ C T : ℝ, 0 < C ∧ 0 < T ∧ BoundaryMeyersConclusionAt d Λ δ U C T := Iff.rfl

/-! ## Theorem 3.26 with one constant at every boundary point -/

/-- **The estimate (3.114) of Theorem 3.26 on `W` at the boundary point `0`, above the value `t`
of the random variable, with the constant `C`**, for the coefficient field `a`: the body of the
almost-sure part of `theorem_3_26_statement` with `X a = t`. -/
def Theorem326EstimateAt {Λ : ℝ} (γ : ℝ≥0) (W : Set (Vec d)) (C : ℝ) (a : CoefficientField d Λ)
    (t : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ R : ℝ, 2 * ε * t ≤ R →
    ∀ g : Vec d → ℝ, ContDiff ℝ 1 g →
    ∀ (u : Vec d → ℝ) (G : Vec d → Vec d),
      H1 (ball 0 R ∩ W) u G →
      HasWeakDivergence (ball 0 R ∩ W) (fun x => (a.field (ε⁻¹ • x)).mulVec (G x))
        (fun _ => 0) →
      VanishesOnFrontierWithin (ball 0 R) W (fun x => u x - g x)
        (fun x => G x - gradient g x) →
      ∀ r : ℝ, ε * t ≤ r → r ≤ R / 2 →
        ENNReal.ofReal (1 / r * scalarRms volume (ball 0 r ∩ W) (fun x => u x - g 0)) ≤
          ENNReal.ofReal (C / R * scalarRms volume (ball 0 R ∩ W) (fun x => u x - g 0)) +
          ENNReal.ofReal (C * R ^ (γ : ℝ)) *
            holderSeminorm (γ : ℝ) (ball 0 R ∩ W) (gradient g) +
          ENNReal.ofReal C *
            ⨆ x ∈ ball (0 : Vec d) R ∩ W, ENNReal.ofReal (euclideanNorm (gradient g x))

/-- **The conclusion of Theorem 3.26 on `W` at the boundary point `0` with the constant `C`**:
for every law satisfying (0.10)-(0.11) a random variable `X ≥ 1`, `X ≤ O_s(C)`, such that almost
surely (3.114) holds above `X`. This is the body of `theorem_3_26_statement` after `∃ C`. -/
def Theorem326ConclusionAt (d : ℕ) (Λ s : ℝ) (γ : ℝ≥0) (W : Set (Vec d)) (C : ℝ) : Prop :=
  ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
    ∃ X : CoefficientField d Λ → ℝ, OsBound P X s C ∧ (∀ a, 1 ≤ X a) ∧
      ∀ᵐ a ∂P, Theorem326EstimateAt γ W C a (X a)

/-- **Theorem 3.26 with one constant at every boundary point, at fixed `d` and `Λ`**: for
`s ∈ (0, d)`, `γ ∈ (0, 1]` and a bounded `C^{1,γ}` domain `U` there is `C(s, γ, U, d, Λ)` such that
for every `z ∈ ∂U` the conclusion of Theorem 3.26 holds for the translate `U - z` (whose boundary
contains `0`) with the constant `C`. The random variable may depend on `z` and on the law; only the
constant is uniform. -/
def theorem326UniformAt (d : ℕ) (Λ : ℝ) : Prop :=
  ∀ (s : ℝ) (γ : ℝ≥0) (U : Set (Vec d)), 0 < s → s < d → 0 < γ → γ ≤ 1 →
    IsCkAlphaDomain 1 γ U → Bornology.IsBounded U →
  ∃ C : ℝ, 0 < C ∧ ∀ z ∈ frontier U, Theorem326ConclusionAt d Λ s γ ((· + z) ⁻¹' U) C

/-- **Theorem 3.26 with one constant at every boundary point.** For `d ≥ 2` and `Λ ≥ 1`,
`theorem326UniformAt d Λ`.

Not a statement of the book: the print states Theorem 3.26 at the boundary point `0` with
`C(s, γ, U, d, Λ)`, and its proof takes the constants from the `C^{1,γ}` charts of `U` near `0`;
the proof of Lemma 7.15 (p. 293) uses it at every boundary point with one constant.
`1 ≤ Λ`, as printed. -/
def theorem_3_26_uniform_statement : Prop :=
  ∀ (d : ℕ) (Λ : ℝ), 2 ≤ d → 1 ≤ Λ → theorem326UniformAt d Λ

/-- The uniform form gives Theorem 3.26 (the point `z = 0`). -/
theorem theorem_3_26_of_uniform (h : theorem_3_26_uniform_statement) :
    theorem_3_26_statement := by
  intro d Λ s γ U hd hΛ hs hsd hγ hγ1 hU hUb h0
  obtain ⟨C, hC, hall⟩ := h d Λ hd hΛ.le s γ U hs hsd hγ hγ1 hU hUb
  have hpre : ((· + (0 : Vec d)) ⁻¹' U) = U := by
    ext x
    simp
  have h := hall 0 h0
  rw [hpre] at h
  exact ⟨C, hC, h⟩

theorem theorem_3_26_statement_iff : theorem_3_26_statement ↔
    ∀ (d : ℕ) (Λ s : ℝ) (γ : ℝ≥0) (U : Set (Vec d)), 2 ≤ d → 1 < Λ → 0 < s → s < d → 0 < γ →
      γ ≤ 1 → IsCkAlphaDomain 1 γ U → Bornology.IsBounded U → (0 : Vec d) ∈ frontier U →
      ∃ C : ℝ, 0 < C ∧ Theorem326ConclusionAt d Λ s γ U C := Iff.rfl

/-- `Theorem326ConclusionAt` with the estimate written out. -/
theorem theorem326ConclusionAt_iff {d : ℕ} {Λ s : ℝ} {γ : ℝ≥0} {W : Set (Vec d)} {C : ℝ} :
    Theorem326ConclusionAt d Λ s γ W C ↔
    ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
    ∃ X : CoefficientField d Λ → ℝ, OsBound P X s C ∧ (∀ a, 1 ≤ X a) ∧ ∀ᵐ a ∂P,
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ R : ℝ, 2 * ε * X a ≤ R →
      ∀ g : Vec d → ℝ, ContDiff ℝ 1 g →
      ∀ (u : Vec d → ℝ) (G : Vec d → Vec d),
        H1 (ball 0 R ∩ W) u G →
        HasWeakDivergence (ball 0 R ∩ W) (fun x => (a.field (ε⁻¹ • x)).mulVec (G x))
          (fun _ => 0) →
        VanishesOnFrontierWithin (ball 0 R) W (fun x => u x - g x)
          (fun x => G x - gradient g x) →
        ∀ r : ℝ, ε * X a ≤ r → r ≤ R / 2 →
          ENNReal.ofReal (1 / r * scalarRms volume (ball 0 r ∩ W) (fun x => u x - g 0)) ≤
            ENNReal.ofReal (C / R * scalarRms volume (ball 0 R ∩ W) (fun x => u x - g 0)) +
            ENNReal.ofReal (C * R ^ (γ : ℝ)) *
              holderSeminorm (γ : ℝ) (ball 0 R ∩ W) (gradient g) +
            ENNReal.ofReal C *
              ⨆ x ∈ ball (0 : Vec d) R ∩ W, ENNReal.ofReal (euclideanNorm (gradient g x)) :=
  Iff.rfl

/-- `theorem_3_26_uniform_statement` with all quantifiers in one line (with
`theorem326ConclusionAt_iff`). -/
theorem theorem_3_26_uniform_statement_iff : theorem_3_26_uniform_statement ↔
    ∀ (d : ℕ) (Λ s : ℝ) (γ : ℝ≥0) (U : Set (Vec d)), 2 ≤ d → 1 ≤ Λ → 0 < s → s < d → 0 < γ →
      γ ≤ 1 → IsCkAlphaDomain 1 γ U → Bornology.IsBounded U →
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ frontier U, Theorem326ConclusionAt d Λ s γ ((· + z) ⁻¹' U) C :=
  ⟨fun h d Λ s γ U hd hΛ => h d Λ hd hΛ s γ U, fun h d Λ hd hΛ s γ U => h d Λ s γ U hd hΛ⟩

/-! ## The numbers of a domain -/

/-- The Sobolev-Poincaré inequality on `W` with exponent `p` and constant `C` (the conclusion of
`exists_sobolevPoincare_H1_of_isLipschitzDomain`). -/
def SobolevPoincareConstantOn (W : Set (Vec d)) (p C : ℝ) : Prop :=
  ∀ (u : Vec d → ℝ) (G : Vec d → Vec d), H1 W u G →
    PDE.eLpMeanNormOn W (ENNReal.ofReal (PDE.sobolevConjugate d p))
        (fun x => u x - PDE.integralAverage W u) ≤
      ENNReal.ofReal C * PDE.eLpMeanNormOn W 2 (fun x => euclideanNorm (G x))

/-- The numbers of the domain: `W̄ ⊆ B_D`, `|W| ≤ V`, the Sobolev-Poincaré constant `Csp` at the
exponent `2d/(d+2)` (used by `Lemma332.exists_scalarRms_sub_zero_le`). -/
def GlobalDomainData (W : Set (Vec d)) (D V Csp : ℝ) : Prop :=
  (∀ x ∈ closure W, euclideanNorm x < D) ∧ volume.real W ≤ V ∧
    SobolevPoincareConstantOn W (2 * d / (d + 2)) Csp

end QSH
