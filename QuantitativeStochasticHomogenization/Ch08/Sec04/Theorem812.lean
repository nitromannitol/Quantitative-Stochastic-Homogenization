import QuantitativeStochasticHomogenization.Ch08.Sec04.Implication349
import QuantitativeStochasticHomogenization.Ch08.Sec04.Implication348
import QuantitativeStochasticHomogenization.Ch08.Sec04.Statements
import QuantitativeStochasticHomogenization.Ch03.Sec03.Theorem38IIIPrimeOne

/-!
# Theorem 8.12 for every `k`: the induction

Armstrong–Kuusi–Mourrat, Section 8.4, Theorem 8.12, whose proof is that of Theorem 3.8 with balls
replaced by parabolic cylinders (AKM.txt 19812-19815). The proof of Theorem 3.8 is an induction on
`k` (AKM.txt 5991-6028): the case `k = 0` (Theorem 3.3, here Theorem 8.7), and for each `k` the
implications (3.46)-(3.49). This file is that induction, above a random scale, for every `k`:
* (3.46) `parabolicStatementII_succ`: `(i)_k`, `(ii)_k`, `(iii')_k` give `(ii)_{k+1}`;
* (3.47) `parabolicStatementI_succ`: `(i)_k`, `(ii)_{k+1}` give `(i)_{k+1}`
  (`caloric_implication_347`);
* (3.48) `parabolicStatementIIIPrime_of`: `(i)_k`, `(ii)_k` give `(iii')_k`
  (`caloric_implication_348`);
* (3.49) `parabolicStatementIII_of`: `(i)_{k+1}`, `(ii)_{k+1}`, `(iii')_{k+1}` give `(iii)_k`
  (`caloric_implication_349`);
* `parabolic_statements_all` (induction on `k`) and `theorem_8_12_per_k`.

The random scale of each statement is the maximum of the scales of its inputs and of a constant
`H` making the smallness conditions of the proof hold (`r₀ := H ∨ X_s`, (3.43)).

Inputs taken as hypotheses, as named below: the case `k = 0` (`ParabolicBase`, from Theorem 8.7),
the parabolic (3.50) above a random scale (`ParabolicEquation350`), the parabolic (3.52) above a
random scale (`ParabolicEquation352`), and the deterministic (3.46) (`CaloricImplication346`).
-/

open MeasureTheory Filter Set Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The statements -/

/-- The body of `parabolicStatementI` (statement `(i)_k` above a random scale). -/
def ParabolicI (d : ℕ) (Λ s : ℝ) (k : ℕ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∃ C CX : ℝ, 0 ≤ C ∧ 0 < CX ∧
    ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
    ∃ X : CoefficientField d Λ → ℝ, OsBound P X s CX ∧ (∀ a, 1 ≤ X a) ∧ ∀ᵐ a ∂P,
      ∀ u ∈ caloricGrowthSpace a k, ∃ p ∈ caloricPolys (homogenizedMatrix P) k,
        ∀ R : ℝ, X a ≤ R → scalarRms volume (parabolicCylinder d R) (fun z => u z - p z) ≤
          C * R ^ (-δ) * scalarRms volume (parabolicCylinder d R) p

/-- The body of `parabolicStatementII` (statement `(ii)_k` above a random scale). -/
def ParabolicII (d : ℕ) (Λ s : ℝ) (k : ℕ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∃ C CX : ℝ, 0 ≤ C ∧ 0 < CX ∧
    ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
    ∃ X : CoefficientField d Λ → ℝ, OsBound P X s CX ∧ (∀ a, 1 ≤ X a) ∧ ∀ᵐ a ∂P,
      ∀ p ∈ caloricPolys (homogenizedMatrix P) k, ∃ u ∈ caloricGrowthSpace a k,
        ∀ R : ℝ, X a ≤ R → scalarRms volume (parabolicCylinder d R) (fun z => u z - p z) ≤
          C * R ^ (-δ) * scalarRms volume (parabolicCylinder d R) p

/-- The body of `parabolicStatementIII` (statement `(iii)_k`, (8.38), above a random scale). -/
def ParabolicIII (d : ℕ) (Λ s : ℝ) (k : ℕ) : Prop :=
  ∃ C CX : ℝ, 0 ≤ C ∧ 0 < CX ∧
    ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
    ∃ X : CoefficientField d Λ → ℝ, OsBound P X s CX ∧ (∀ a, 1 ≤ X a) ∧ ∀ᵐ a ∂P,
      ∀ R : ℝ, X a ≤ R → ∀ u, IsCaloricCylinder a R u → ∃ φ ∈ caloricGrowthSpace a k,
        ∀ r : ℝ, X a ≤ r → r ≤ R →
          scalarRms volume (parabolicCylinder d r) (fun z => u z - φ z) ≤
            C * (r / R) ^ (k + 1) * scalarRms volume (parabolicCylinder d R) u

/-- **`(iii')_k`** of the proof of Theorem 3.8 (AKM.txt 5995-6002, (3.45)), with cylinders, above a
random scale, for every exponent `δ` below some `δ₁`. -/
def ParabolicStatementIIIPrime (d : ℕ) (Λ s : ℝ) (k : ℕ) : Prop :=
  ∃ δ₁ : ℝ, 0 < δ₁ ∧ δ₁ ≤ 1 / 2 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₁ → ∃ C CX : ℝ, 0 ≤ C ∧ 0 < CX ∧
    ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
    ∃ X : CoefficientField d Λ → ℝ, OsBound P X s CX ∧ (∀ a, 1 ≤ X a) ∧ ∀ᵐ a ∂P,
      ∀ R : ℝ, X a ≤ R → ∀ u, IsCaloricCylinder a R u → ∃ φ ∈ caloricGrowthSpace a k,
        ∀ r : ℝ, X a ≤ r → r ≤ R →
          scalarRms volume (parabolicCylinder d r) (fun z => u z - φ z) ≤
            C * (r / R) ^ ((k : ℝ) + 1 - δ / 2) * scalarRms volume (parabolicCylinder d R) u

/-! ## The inputs not proved in this file -/

/-- **The case `k = 0`** (AKM.txt 5991-5993: Theorem 3.3, here Theorem 8.7, is the case `k = 0`):
`(i)_0`, `(ii)_0` and `(iii')_0` above a random scale. -/
def ParabolicBase (d : ℕ) (Λ s : ℝ) : Prop :=
  ParabolicI d Λ s 0 ∧ ParabolicII d Λ s 0 ∧ ParabolicStatementIIIPrime d Λ s 0

/-- **The parabolic (3.50) above a random scale** (AKM.txt 6084-6090 with cylinders), in the form
of the library's `equation_3_50`: for every `δ` below some `δ₀` there are `θ_k ∈ (0, ½)` and `C_k`
with `E_k(θ_k r) ≤ ¼ θ_k^{k+1-δ/2} E_k(r) + C_k r^{-δ} ‖v‖_{L̲²(Q_r)}` for `v ∈ A(Q_r)`, `r ≥ X`,
`E_k(r)` the flatness `caloricFlatness (homogenizedMatrix P) k v r`. -/
def ParabolicEquation350 (d : ℕ) (Λ s : ℝ) : Prop :=
  ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 / 2 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
    ∃ (θ C : ℕ → ℝ) (CX : ℝ), 0 < CX ∧ (∀ k, 0 < θ k ∧ θ k < 1 / 2 ∧ 0 < C k) ∧
    ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
    ∃ X : CoefficientField d Λ → ℝ, OsBound P X s CX ∧ (∀ a, 1 ≤ X a) ∧ ∀ᵐ a ∂P,
      ∀ (k : ℕ) (r : ℝ), X a ≤ r → ∀ v, IsCaloricCylinder a r v →
        caloricFlatness (homogenizedMatrix P) k v (θ k * r) ≤
          1 / 4 * θ k ^ ((k : ℝ) + 1 - δ / 2) * caloricFlatness (homogenizedMatrix P) k v r +
            C k * r ^ (-δ) * scalarRms volume (parabolicCylinder d r) v

/-- **The parabolic (3.52) above a random scale** (AKM.txt 6054-6066 with cylinders), in the form
of the library's `equation_3_52` (the input `H52` of (3.46)): every `q ∈ Ā_k` has, on `Q_r`,
`r ≥ X`, some `u ∈ A(Q_r)` with `‖u - q‖_{L̲²(Q_r)} ≤ C_k r^{-γ} ‖q‖_{L̲²(Q_r)}`. -/
def ParabolicEquation352 (d : ℕ) (Λ s : ℝ) : Prop :=
  ∃ γ : ℝ, 0 < γ ∧ ∃ (C : ℕ → ℝ) (CX : ℝ), 0 < CX ∧ (∀ k, 0 ≤ C k) ∧
    ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
    ∃ X : CoefficientField d Λ → ℝ, OsBound P X s CX ∧ (∀ a, 1 ≤ X a) ∧ ∀ᵐ a ∂P,
      ∀ (k : ℕ) (r : ℝ), X a ≤ r → ∀ q ∈ caloricPolys (homogenizedMatrix P) k,
        ∃ u, IsCaloricCylinder a r u ∧
          scalarRms volume (parabolicCylinder d r) (fun z => u z - q z) ≤
            C k * r ^ (-γ) * scalarRms volume (parabolicCylinder d r) q

/-- **The implication (3.46), deterministic** (AKM.txt 6051-6156 with cylinders), for one
coefficient field: `(i)_{k-1}`, `(ii)_{k-1}`, `(iii')_{k-1}` (the printed exponent `k - δ/2`) and
the parabolic (3.52) above a scale `r₀ ≥ H` give `(ii)_k` above `r₀`, with one exponent `δ ∈ (0,1)`.
`H` holds the smallness conditions of the proof (as `C r₀^{-δ} ≤ ½`, AKM 6082). -/
def CaloricImplication346 (d : ℕ) (Λ' : ℝ) (k : ℕ) : Prop :=
  ∀ δ C₅₂ C₁ C₂ C₃ : ℝ, 0 < δ → δ < 1 → 0 ≤ C₅₂ → 0 ≤ C₁ → 0 ≤ C₂ → 0 ≤ C₃ →
  ∃ C H : ℝ, 0 ≤ C ∧ 1 ≤ H ∧ ∀ {Λ : ℝ} (a : CoefficientField d Λ) (A : Mat d), A.transpose = A →
    HomogenizedMatrixBounds A Λ' → ∀ r₀ : ℝ, H ≤ r₀ →
    (∀ r : ℝ, r₀ ≤ r → ∀ q ∈ caloricPolys A k, ∃ u, IsCaloricCylinder a r u ∧
      scalarRms volume (parabolicCylinder d r) (fun z => u z - q z) ≤
        C₅₂ * r ^ (-δ) * scalarRms volume (parabolicCylinder d r) q) →
    (∀ φ ∈ caloricGrowthSpace a (k - 1), ∃ p ∈ caloricPolys A (k - 1), ∀ s : ℝ, r₀ ≤ s →
      scalarRms volume (parabolicCylinder d s) (fun z => φ z - p z) ≤
        C₁ * s ^ (-δ) * scalarRms volume (parabolicCylinder d s) p) →
    (∀ p ∈ caloricPolys A (k - 1), ∃ φ ∈ caloricGrowthSpace a (k - 1), ∀ s : ℝ, r₀ ≤ s →
      scalarRms volume (parabolicCylinder d s) (fun z => φ z - p z) ≤
        C₂ * s ^ (-δ) * scalarRms volume (parabolicCylinder d s) p) →
    (∀ R : ℝ, r₀ ≤ R → ∀ w, IsCaloricCylinder a R w → ∃ φ ∈ caloricGrowthSpace a (k - 1),
      ∀ r : ℝ, r₀ ≤ r → r ≤ R →
        scalarRms volume (parabolicCylinder d r) (fun z => w z - φ z) ≤
          C₃ * (r / R) ^ (((k - 1 : ℕ) : ℝ) + 1 - δ / 2) *
            scalarRms volume (parabolicCylinder d R) w) →
    ∀ q ∈ caloricPolys A k, ∃ u ∈ caloricGrowthSpace a k, ∀ s : ℝ, r₀ ≤ s →
      scalarRms volume (parabolicCylinder d s) (fun z => u z - q z) ≤
        C * s ^ (-δ) * scalarRms volume (parabolicCylinder d s) q

/-! ## Tools -/

/-- `C r^{-δ'} ≤ C r^{-δ}` for `r ≥ 1` and `δ ≤ δ'`. -/
theorem mul_rpow_neg_le_of_le {C δ δ' r : ℝ} (hC : 0 ≤ C) (hr : 1 ≤ r) (hδ : δ ≤ δ') :
    C * r ^ (-δ') ≤ C * r ^ (-δ) :=
  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr (by linarith)) hC

/-- The homogenized matrix of a law is symmetric and satisfies the bounds with `Λ`. -/
theorem homogenizedMatrix_symm_bounds {Λ : ℝ} (hΛ : 1 < Λ) {P : Measure (CoefficientField d Λ)}
    (hP : LawHypotheses P) :
    (homogenizedMatrix P).transpose = homogenizedMatrix P ∧
      HomogenizedMatrixBounds (homogenizedMatrix P) Λ := by
  have hΛ0 : (0 : ℝ) ≤ Λ := by linarith
  exact ⟨homogenizedMatrix_transpose hP hΛ0, fun ξ =>
    ⟨euclideanSq_le_dot_homogenizedMatrix hP hΛ0 ξ, (homogenizedMatrix_dot_bounds hP hΛ0 ξ).2⟩⟩

/-! ## (3.46) above a random scale -/

/-- **(3.46) above a random scale**: `(i)_k`, `(ii)_k`, `(iii')_k`, the parabolic (3.52) and the
deterministic (3.46) at `k + 1` give `(ii)_{k+1}`. -/
theorem parabolicStatementII_succ {Λ : ℝ} (hΛ : 1 < Λ) {s : ℝ} (hs : 0 < s) {k : ℕ}
    (H52 : ParabolicEquation352 d Λ s) (H346 : CaloricImplication346 d Λ (k + 1))
    (hI : ParabolicI d Λ s k) (hII : ParabolicII d Λ s k)
    (hIII : ParabolicStatementIIIPrime d Λ s k) : ParabolicII d Λ s (k + 1) := by
  obtain ⟨δ₁, hδ₁0, hδ₁2, C₁, CX₁, hC₁, hCX₁, hi1⟩ := hI
  obtain ⟨δ₂, hδ₂0, -, C₂, CX₂, hC₂, hCX₂, hii1⟩ := hII
  obtain ⟨δ₃, hδ₃0, -, hiii⟩ := hIII
  obtain ⟨γ, hγ, C52, CX52, hCX52, hC52, h352⟩ := H52
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = min (min δ₁ δ₂) (min δ₃ γ) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδdef]; exact lt_min (lt_min hδ₁0 hδ₂0) (lt_min hδ₃0 hγ)
  have hδ1 : δ ≤ δ₁ := by rw [hδdef]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ δ₂ := by rw [hδdef]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hδ3 : δ ≤ δ₃ := by rw [hδdef]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hδγ : δ ≤ γ := by rw [hδdef]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hδh : δ ≤ 1 / 2 := hδ1.trans hδ₁2
  obtain ⟨C₃, CX₃, hC₃, hCX₃, hiii3⟩ := hiii δ hδ0 hδ3
  obtain ⟨C, H, hC, hH1, h346⟩ := H346 δ (C52 (k + 1)) C₁ C₂ C₃ hδ0 (by linarith) (hC52 _) hC₁
    hC₂ hC₃
  refine ⟨δ, hδ0, hδh, C, (2 : ℝ) ^ s⁻¹ * max ((2 : ℝ) ^ s⁻¹ * max ((2 : ℝ) ^ s⁻¹ *
      max CX₁ CX₂) ((2 : ℝ) ^ s⁻¹ * max CX₃ CX52)) (H / Real.log 2 ^ s⁻¹), hC, by positivity,
    fun P hP => ?_⟩
  have : IsProbabilityMeasure P := hP.1
  obtain ⟨hAs, hbA⟩ := homogenizedMatrix_symm_bounds hΛ hP
  obtain ⟨X₁, hX₁os, hX₁1, hX₁ae⟩ := hi1 P hP
  obtain ⟨X₂, hX₂os, hX₂1, hX₂ae⟩ := hii1 P hP
  obtain ⟨X₃, hX₃os, hX₃1, hX₃ae⟩ := hiii3 P hP
  obtain ⟨X₅, hX₅os, hX₅1, hX₅ae⟩ := h352 P hP
  have hHos : OsBound P (fun _ => H) s (H / Real.log 2 ^ s⁻¹) :=
    osBound_of_le_const measurable_const hs (by linarith) (Eventually.of_forall fun _ => le_rfl)
  refine ⟨fun a => max (max (max (X₁ a) (X₂ a)) (max (X₃ a) (X₅ a))) H,
    osBound_max (osBound_max (osBound_max hX₁os hX₂os) (osBound_max hX₃os hX₅os)) hHos,
    fun a => le_max_of_le_right hH1, ?_⟩
  filter_upwards [hX₁ae, hX₂ae, hX₃ae, hX₅ae] with a ha1 ha2 ha3 ha5
  intro q hq
  obtain ⟨r₀, hr₀def⟩ : ∃ r₀, r₀ = max (max (max (X₁ a) (X₂ a)) (max (X₃ a) (X₅ a))) H :=
    ⟨_, rfl⟩
  rw [← hr₀def]
  have hX₁r : X₁ a ≤ r₀ := by
    rw [hr₀def]; exact le_max_of_le_left (le_max_of_le_left (le_max_left _ _))
  have hX₂r : X₂ a ≤ r₀ := by
    rw [hr₀def]; exact le_max_of_le_left (le_max_of_le_left (le_max_right _ _))
  have hX₃r : X₃ a ≤ r₀ := by
    rw [hr₀def]; exact le_max_of_le_left (le_max_of_le_right (le_max_left _ _))
  have hX₅r : X₅ a ≤ r₀ := by
    rw [hr₀def]; exact le_max_of_le_left (le_max_of_le_right (le_max_right _ _))
  have hHr : H ≤ r₀ := by rw [hr₀def]; exact le_max_right _ _
  have hr₀1 : 1 ≤ r₀ := hH1.trans hHr
  exact h346 a (homogenizedMatrix P) hAs hbA r₀ hHr
    (fun r hr q' hq' => by
      obtain ⟨u, hu, hb⟩ := ha5 (k + 1) r (hX₅r.trans hr) q' hq'
      exact ⟨u, hu, hb.trans (mul_le_mul_of_nonneg_right
        (mul_rpow_neg_le_of_le (hC52 _) (hr₀1.trans hr) hδγ) (Real.sqrt_nonneg _))⟩)
    (fun φ hφ => by
      obtain ⟨p, hp, hb⟩ := ha1 φ hφ
      exact ⟨p, hp, fun s' hs' => (hb s' (hX₁r.trans hs')).trans (mul_le_mul_of_nonneg_right
        (mul_rpow_neg_le_of_le hC₁ (hr₀1.trans hs') hδ1) (Real.sqrt_nonneg _))⟩)
    (fun p hp => by
      obtain ⟨φ, hφ, hb⟩ := ha2 p hp
      exact ⟨φ, hφ, fun s' hs' => (hb s' (hX₂r.trans hs')).trans (mul_le_mul_of_nonneg_right
        (mul_rpow_neg_le_of_le hC₂ (hr₀1.trans hs') hδ2) (Real.sqrt_nonneg _))⟩)
    (fun R hR w hw => by
      obtain ⟨φ, hφ, hb⟩ := ha3 R (hX₃r.trans hR) w hw
      exact ⟨φ, hφ, fun r hr hrR => hb r (hX₃r.trans hr) hrR⟩)
    q hq

/-! ## (3.47) above a random scale -/

/-- **(3.47) above a random scale**: `(i)_k`, `(ii)_{k+1}` and the parabolic (3.50) give
`(i)_{k+1}`, by `caloric_implication_347`. The exponent is the minimum of those of the inputs; the
conditions (3.55) and (3.59) on `r₀` hold above a constant `H`. -/
theorem parabolicStatementI_succ {Λ : ℝ} (hΛ : 1 < Λ) {s : ℝ} (hs : 0 < s) {k : ℕ}
    (H50 : ParabolicEquation350 d Λ s) (hI : ParabolicI d Λ s k)
    (hII : ParabolicII d Λ s (k + 1)) : ParabolicI d Λ s (k + 1) := by
  obtain ⟨δ₁, hδ₁0, hδ₁2, C₁, CX₁, hC₁, hCX₁, hi1⟩ := hI
  obtain ⟨δ₂, hδ₂0, -, C₂, CX₂, hC₂, hCX₂, hii2⟩ := hII
  obtain ⟨δ₀, hδ₀0, -, h50all⟩ := H50
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = min (min δ₁ δ₂) δ₀ := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδdef]; exact lt_min (lt_min hδ₁0 hδ₂0) hδ₀0
  have hδ1 : δ ≤ δ₁ := by rw [hδdef]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ δ₂ := by rw [hδdef]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hδδ₀ : δ ≤ δ₀ := by rw [hδdef]; exact min_le_right _ _
  have hδh : δ ≤ 1 / 2 := hδ1.trans hδ₁2
  obtain ⟨θ, C5, CX5, hCX5, hθC, h50⟩ := h50all δ hδ0 hδδ₀
  obtain ⟨hθ0, hθ1, hC50⟩ := hθC (k + 1 + 1)
  obtain ⟨Cp, hCp0, C₂₇, hC₂₇, h347⟩ := caloric_implication_347 d hΛ.le (k + 1) (by omega)
  set θ' := θ (k + 1 + 1) with hθ'
  set C₅ := C5 (k + 1 + 1) with hC₅
  have htδ : 0 < 1 - θ' ^ δ := sub_pos.2 (Real.rpow_lt_one hθ0.le (by linarith) hδ0)
  obtain ⟨H₁, hH₁1, hH₁⟩ := exists_scale_rpow_le (C₅ * (θ' ^ (k + 1 + 1))⁻¹)
    (by norm_num : (0 : ℝ) < 1 / 4) hδ0
  obtain ⟨H₂, hH₂1, hH₂⟩ := exists_scale_rpow_le (caloric360Constant d (k + 1) Cp θ' C₅ /
    (1 - θ' ^ δ)) (by norm_num : (0 : ℝ) < 1 / 2) hδ0
  refine ⟨δ, hδ0, hδh, C₂ * C₂₇ + C₁ * (1 + C₂₇),
    (2 : ℝ) ^ s⁻¹ * max ((2 : ℝ) ^ s⁻¹ * max ((2 : ℝ) ^ s⁻¹ * max CX₁ CX₂) CX5)
      (max H₁ H₂ / Real.log 2 ^ s⁻¹), by positivity, by positivity, fun P hP => ?_⟩
  have : IsProbabilityMeasure P := hP.1
  obtain ⟨hAs, hbA⟩ := homogenizedMatrix_symm_bounds hΛ hP
  obtain ⟨X₁, hX₁os, hX₁1, hX₁ae⟩ := hi1 P hP
  obtain ⟨X₂, hX₂os, hX₂1, hX₂ae⟩ := hii2 P hP
  obtain ⟨X₅, hX₅os, hX₅1, hX₅ae⟩ := h50 P hP
  have hHos : OsBound P (fun _ => max H₁ H₂) s (max H₁ H₂ / Real.log 2 ^ s⁻¹) :=
    osBound_of_le_const measurable_const hs (lt_of_lt_of_le one_pos (le_max_of_le_left hH₁1))
      (Eventually.of_forall fun _ => le_rfl)
  refine ⟨fun a => max (max (max (X₁ a) (X₂ a)) (X₅ a)) (max H₁ H₂),
    osBound_max (osBound_max (osBound_max hX₁os hX₂os) hX₅os) hHos,
    fun a => le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (hX₁1 a))), ?_⟩
  filter_upwards [hX₁ae, hX₂ae, hX₅ae] with a ha1 ha2 ha5
  intro u hu
  obtain ⟨r₀, hr₀def⟩ : ∃ r₀, r₀ = max (max (max (X₁ a) (X₂ a)) (X₅ a)) (max H₁ H₂) :=
    ⟨_, rfl⟩
  rw [← hr₀def]
  have hX₁r : X₁ a ≤ r₀ := by
    rw [hr₀def]; exact le_max_of_le_left (le_max_of_le_left (le_max_left _ _))
  have hX₂r : X₂ a ≤ r₀ := by
    rw [hr₀def]; exact le_max_of_le_left (le_max_of_le_left (le_max_right _ _))
  have hX₅r : X₅ a ≤ r₀ := by rw [hr₀def]; exact le_max_of_le_left (le_max_right _ _)
  have hH₁r : H₁ ≤ r₀ := by rw [hr₀def]; exact le_max_of_le_right (le_max_left _ _)
  have hH₂r : H₂ ≤ r₀ := by rw [hr₀def]; exact le_max_of_le_right (le_max_right _ _)
  have hr₀1 : 1 ≤ r₀ := hH₁1.trans hH₁r
  have h359 : caloric360Constant d (k + 1) Cp θ' C₅ * (r₀ ^ (-δ) / (1 - θ' ^ δ)) ≤ 1 / 2 := by
    have h := hH₂ r₀ hH₂r
    calc caloric360Constant d (k + 1) Cp θ' C₅ * (r₀ ^ (-δ) / (1 - θ' ^ δ))
        = caloric360Constant d (k + 1) Cp θ' C₅ / (1 - θ' ^ δ) * r₀ ^ (-δ) := by ring
      _ ≤ 1 / 2 := h
  have hδ1' : δ < 1 := by linarith
  exact h347 a (homogenizedMatrix P) hAs hbA θ' C₅ δ r₀ C₁ C₂ hθ0 (by linarith) hC50.le hδ0 hδ1'
    (by linarith)
    hC₁ hC₂
    (fun r hr v hv => by
      have h := ha5 (k + 1 + 1) r (hX₅r.trans hr) v hv
      exact_mod_cast h)
    (hH₁ r₀ hH₁r) h359
    (fun φ hφ => by
      obtain ⟨p, hp, hb⟩ := ha1 φ hφ
      exact ⟨p, hp, fun s' hs' => (hb s' (hX₁r.trans hs')).trans (mul_le_mul_of_nonneg_right
        (mul_rpow_neg_le_of_le hC₁ (hr₀1.trans hs') hδ1) (Real.sqrt_nonneg _))⟩)
    (fun p hp => by
      obtain ⟨φ, hφ, hb⟩ := ha2 p hp
      exact ⟨φ, hφ, fun s' hs' => (hb s' (hX₂r.trans hs')).trans (mul_le_mul_of_nonneg_right
        (mul_rpow_neg_le_of_le hC₂ (hr₀1.trans hs') hδ2) (Real.sqrt_nonneg _))⟩)
    u hu

/-! ## (3.48) above a random scale -/

theorem caloric348Constant_nonneg {θ δ Cg : ℝ} (hθ0 : 0 < θ) (hδ2 : δ < 2)
    (hCg : 0 ≤ Cg) (β : ℝ) : 0 ≤ caloric348Constant d θ β (1 - δ / 2) Cg := by
  have h : (1 / 2 : ℝ) ^ (1 - δ / 2) < 1 := Real.rpow_lt_one (by norm_num) (by norm_num)
    (by linarith)
  have h' : 0 < 1 - (1 / 2 : ℝ) ^ (1 - δ / 2) := by linarith
  unfold caloric348Constant caloric373Constant
  have := Real.rpow_pos_of_pos hθ0 (-β)
  positivity

/-- **(3.48) above a random scale**: `(i)_k`, `(ii)_k` and the parabolic (3.50) give `(iii')_k`,
by `caloric_implication_348` (as printed, from `(i)_k` and `(ii)_k`). The conditions (3.72) on `r₀`
hold above a constant `H`. -/
theorem parabolicStatementIIIPrime_of {Λ : ℝ} (hΛ : 1 < Λ) {s : ℝ} (hs : 0 < s) {k : ℕ}
    (H50 : ParabolicEquation350 d Λ s) (hI : ParabolicI d Λ s k) (hII : ParabolicII d Λ s k) :
    ParabolicStatementIIIPrime d Λ s k := by
  obtain ⟨δ₁, hδ₁0, hδ₁2, C₁, CX₁, hC₁, hCX₁, hi1⟩ := hI
  obtain ⟨δ₂, hδ₂0, -, C₂, CX₂, hC₂, hCX₂, hii1⟩ := hII
  obtain ⟨δ₀, hδ₀0, -, h50all⟩ := H50
  obtain ⟨Cg, hCg, h348⟩ := caloric_implication_348 d hΛ.le k
  refine ⟨min (min δ₁ δ₂) δ₀, lt_min (lt_min hδ₁0 hδ₂0) hδ₀0,
    (min_le_left _ _).trans ((min_le_left _ _).trans hδ₁2), fun δ hδ0 hδm => ?_⟩
  have hδ1 : δ ≤ δ₁ := hδm.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδ2 : δ ≤ δ₂ := hδm.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδδ₀ : δ ≤ δ₀ := hδm.trans (min_le_right _ _)
  have hδh : δ ≤ 1 / 2 := hδ1.trans hδ₁2
  obtain ⟨θ, C5, CX5, hCX5, hθC, h50⟩ := h50all δ hδ0 hδδ₀
  obtain ⟨hθ0, hθ1, hC50⟩ := hθC k
  set θ' := θ k with hθ'
  have hβ : 0 < θ' ^ ((k : ℝ) + 1 - δ / 2) := Real.rpow_pos_of_pos hθ0 _
  obtain ⟨H₁, hH₁1, hH₁⟩ := exists_scale_rpow_le (C5 k)
    (by positivity : (0 : ℝ) < 1 / 8 * θ' ^ ((k : ℝ) + 1 - δ / 2)) hδ0
  obtain ⟨H₂, hH₂1, hH₂⟩ := exists_scale_rpow_le (C₂ * (Real.sqrt ((1 / θ') ^ (d + 2)) + 1))
    (by positivity : (0 : ℝ) < 1 / 2 * θ' ^ ((k : ℝ) + 1 - δ / 2)) hδ0
  obtain ⟨H₃, hH₃1, hH₃⟩ := exists_scale_rpow_le C₁ (by norm_num : (0 : ℝ) < 1 / 2) hδ0
  set K := caloric348Constant d θ' ((k : ℝ) + 1 - δ / 2) (1 - δ / 2) Cg with hK
  have hK0 : 0 ≤ K := caloric348Constant_nonneg hθ0 (by linarith) hCg _
  refine ⟨K, (2 : ℝ) ^ s⁻¹ * max ((2 : ℝ) ^ s⁻¹ * max ((2 : ℝ) ^ s⁻¹ * max CX₁ CX₂) CX5)
      (max (max H₁ H₂) H₃ / Real.log 2 ^ s⁻¹), hK0, by positivity, fun P hP => ?_⟩
  have : IsProbabilityMeasure P := hP.1
  obtain ⟨hAs, hbA⟩ := homogenizedMatrix_symm_bounds hΛ hP
  obtain ⟨X₁, hX₁os, hX₁1, hX₁ae⟩ := hi1 P hP
  obtain ⟨X₂, hX₂os, hX₂1, hX₂ae⟩ := hii1 P hP
  obtain ⟨X₅, hX₅os, hX₅1, hX₅ae⟩ := h50 P hP
  have hHpos : 0 < max (max H₁ H₂) H₃ :=
    lt_of_lt_of_le one_pos (le_max_of_le_left (le_max_of_le_left hH₁1))
  have hHos : OsBound P (fun _ => max (max H₁ H₂) H₃) s
      (max (max H₁ H₂) H₃ / Real.log 2 ^ s⁻¹) :=
    osBound_of_le_const measurable_const hs hHpos (Eventually.of_forall fun _ => le_rfl)
  refine ⟨fun a => max (max (max (X₁ a) (X₂ a)) (X₅ a)) (max (max H₁ H₂) H₃),
    osBound_max (osBound_max (osBound_max hX₁os hX₂os) hX₅os) hHos,
    fun a => le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (hX₁1 a))), ?_⟩
  filter_upwards [hX₁ae, hX₂ae, hX₅ae] with a ha1 ha2 ha5
  intro R hR u hu
  obtain ⟨r₀, hr₀def⟩ : ∃ r₀, r₀ = max (max (max (X₁ a) (X₂ a)) (X₅ a)) (max (max H₁ H₂) H₃) :=
    ⟨_, rfl⟩
  rw [← hr₀def] at hR ⊢
  have hX₁r : X₁ a ≤ r₀ := by
    rw [hr₀def]; exact le_max_of_le_left (le_max_of_le_left (le_max_left _ _))
  have hX₂r : X₂ a ≤ r₀ := by
    rw [hr₀def]; exact le_max_of_le_left (le_max_of_le_left (le_max_right _ _))
  have hX₅r : X₅ a ≤ r₀ := by rw [hr₀def]; exact le_max_of_le_left (le_max_right _ _)
  have hH₁r : H₁ ≤ r₀ := by
    rw [hr₀def]; exact le_max_of_le_right (le_max_of_le_left (le_max_left _ _))
  have hH₂r : H₂ ≤ r₀ := by
    rw [hr₀def]; exact le_max_of_le_right (le_max_of_le_left (le_max_right _ _))
  have hH₃r : H₃ ≤ r₀ := by rw [hr₀def]; exact le_max_of_le_right (le_max_right _ _)
  have hr₀1 : 1 ≤ r₀ := hH₁1.trans hH₁r
  have h372b : C₂ * r₀ ^ (-δ) * (Real.sqrt ((1 / θ') ^ (d + 2)) + 1) ≤
      1 / 2 * θ' ^ ((k : ℝ) + 1 - δ / 2) := by
    have h := hH₂ r₀ hH₂r
    calc C₂ * r₀ ^ (-δ) * (Real.sqrt ((1 / θ') ^ (d + 2)) + 1)
        = C₂ * (Real.sqrt ((1 / θ') ^ (d + 2)) + 1) * r₀ ^ (-δ) := by ring
      _ ≤ _ := h
  exact h348 a (homogenizedMatrix P) hAs hbA r₀ θ' δ (C5 k) C₁ C₂ (by linarith) hθ0
    (by linarith) hδ0 (by linarith) hC₁ hC₂
    (fun r hr v hv => ha5 k r (hX₅r.trans hr) v hv)
    (fun φ hφ => by
      obtain ⟨p, hp, hb⟩ := ha1 φ hφ
      exact ⟨p, hp, fun s' hs' => (hb s' (hX₁r.trans hs')).trans (mul_le_mul_of_nonneg_right
        (mul_rpow_neg_le_of_le hC₁ (hr₀1.trans hs') hδ1) (Real.sqrt_nonneg _))⟩)
    (fun p hp => by
      obtain ⟨φ, hφ, hb⟩ := ha2 p hp
      exact ⟨φ, hφ, fun s' hs' => (hb s' (hX₂r.trans hs')).trans (mul_le_mul_of_nonneg_right
        (mul_rpow_neg_le_of_le hC₂ (hr₀1.trans hs') hδ2) (Real.sqrt_nonneg _))⟩)
    (hH₁ r₀ hH₁r) h372b (hH₃ r₀ hH₃r) R hR u hu

/-! ## (3.49) above a random scale -/

/-- **(3.49) above a random scale**: `(i)_{k+1}`, `(ii)_{k+1}` and `(iii')_{k+1}` give `(iii)_k`,
by `caloric_implication_349`. -/
theorem parabolicStatementIII_of {Λ : ℝ} (hΛ : 1 < Λ) {s : ℝ} (hs : 0 < s) {k : ℕ}
    (hI : ParabolicI d Λ s (k + 1)) (hII : ParabolicII d Λ s (k + 1))
    (hIII : ParabolicStatementIIIPrime d Λ s (k + 1)) : ParabolicIII d Λ s k := by
  obtain ⟨δ₁, hδ₁0, hδ₁2, C₁, CX₁, hC₁, hCX₁, hi2⟩ := hI
  obtain ⟨δ₂, hδ₂0, -, C₂, CX₂, hC₂, hCX₂, hii2⟩ := hII
  obtain ⟨δ₃, hδ₃0, hδ₃2, hiii⟩ := hIII
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = min (min δ₁ δ₂) δ₃ := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδdef]; exact lt_min (lt_min hδ₁0 hδ₂0) hδ₃0
  have hδ1 : δ ≤ δ₁ := by rw [hδdef]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ δ₂ := by rw [hδdef]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hδ3 : δ ≤ δ₃ := by rw [hδdef]; exact min_le_right _ _
  obtain ⟨C₃, CX₃, hC₃, hCX₃, hiii2⟩ := hiii δ hδ0 hδ3
  obtain ⟨C₂₇, hC₂₇, h349⟩ := caloric_implication_349 d hΛ.le k
  obtain ⟨H, hH1, hHs⟩ := exists_scale_rpow_le C₁ (by norm_num : (0 : ℝ) < 1 / 2) hδ0
  refine ⟨C₃ + 2 * (1 + C₂) * C₂₇ * (1 + C₃),
    (2 : ℝ) ^ s⁻¹ * max ((2 : ℝ) ^ s⁻¹ * max ((2 : ℝ) ^ s⁻¹ * max CX₁ CX₂) CX₃)
      (H / Real.log 2 ^ s⁻¹), by positivity, by positivity, fun P hP => ?_⟩
  have : IsProbabilityMeasure P := hP.1
  obtain ⟨hAs, hbA⟩ := homogenizedMatrix_symm_bounds hΛ hP
  obtain ⟨X₁, hX₁os, hX₁1, hX₁ae⟩ := hi2 P hP
  obtain ⟨X₂, hX₂os, hX₂1, hX₂ae⟩ := hii2 P hP
  obtain ⟨X₃, hX₃os, hX₃1, hX₃ae⟩ := hiii2 P hP
  have hHos : OsBound P (fun _ => H) s (H / Real.log 2 ^ s⁻¹) :=
    osBound_of_le_const measurable_const hs (by linarith) (Eventually.of_forall fun _ => le_rfl)
  refine ⟨fun a => max (max (max (X₁ a) (X₂ a)) (X₃ a)) H,
    osBound_max (osBound_max (osBound_max hX₁os hX₂os) hX₃os) hHos,
    fun a => le_max_of_le_right hH1, ?_⟩
  filter_upwards [hX₁ae, hX₂ae, hX₃ae] with a ha1 ha2 ha3
  intro R hR u hu
  obtain ⟨X, hXdef⟩ : ∃ X, X = max (max (max (X₁ a) (X₂ a)) (X₃ a)) H := ⟨_, rfl⟩
  rw [← hXdef] at hR ⊢
  have hX₁r : X₁ a ≤ X := by
    rw [hXdef]; exact le_max_of_le_left (le_max_of_le_left (le_max_left _ _))
  have hX₂r : X₂ a ≤ X := by
    rw [hXdef]; exact le_max_of_le_left (le_max_of_le_left (le_max_right _ _))
  have hX₃r : X₃ a ≤ X := by rw [hXdef]; exact le_max_of_le_left (le_max_right _ _)
  have hHr : H ≤ X := by rw [hXdef]; exact le_max_right _ _
  have hX1 : 1 ≤ X := hH1.trans hHr
  exact h349 a (homogenizedMatrix P) hAs hbA X δ C₁ C₂ C₃ hX1 hδ0 (by linarith) hC₁ hC₂ hC₃
    (hHs X hHr)
    (fun R' hR' w hw => by
      obtain ⟨ψ, hψ, hb⟩ := ha3 R' (hX₃r.trans hR') w hw
      exact ⟨ψ, hψ, fun r hr hrR => hb r (hX₃r.trans hr) hrR⟩)
    (fun ψ hψ => by
      obtain ⟨p, hp, hb⟩ := ha1 ψ hψ
      exact ⟨p, hp, fun s' hs' => (hb s' (hX₁r.trans hs')).trans (mul_le_mul_of_nonneg_right
        (mul_rpow_neg_le_of_le hC₁ (hX1.trans hs') hδ1) (Real.sqrt_nonneg _))⟩)
    (fun p hp => by
      obtain ⟨φ, hφ, hb⟩ := ha2 p hp
      exact ⟨φ, hφ, fun s' hs' => (hb s' (hX₂r.trans hs')).trans (mul_le_mul_of_nonneg_right
        (mul_rpow_neg_le_of_le hC₂ (hX1.trans hs') hδ2) (Real.sqrt_nonneg _))⟩)
    R hR u hu

/-! ## The induction -/

/-- **`(i)_k`, `(ii)_k` and `(iii')_k` for every `k`**, by induction on `k` (AKM.txt 5991-6028):
the case `k = 0`, then (3.46), (3.47) and (3.48) for `k + 1`. -/
theorem parabolic_statements_all {Λ : ℝ} (hΛ : 1 < Λ) {s : ℝ} (hs : 0 < s)
    (H0 : ParabolicBase d Λ s) (H50 : ParabolicEquation350 d Λ s)
    (H52 : ParabolicEquation352 d Λ s) (H346 : ∀ k : ℕ, 1 ≤ k → CaloricImplication346 d Λ k) :
    ∀ k : ℕ, ParabolicI d Λ s k ∧ ParabolicII d Λ s k ∧ ParabolicStatementIIIPrime d Λ s k := by
  intro k
  induction k with
  | zero => exact H0
  | succ k ih =>
    obtain ⟨hI, hII, hIII⟩ := ih
    have hII' := parabolicStatementII_succ hΛ hs H52 (H346 (k + 1) (by omega)) hI hII hIII
    have hI' := parabolicStatementI_succ hΛ hs H50 hI hII'
    exact ⟨hI', hII', parabolicStatementIIIPrime_of hΛ hs H50 hI' hII'⟩

/-- **Theorem 8.12 for every `k`** (per-`k` form, D1 of the plan): under the case `k = 0`, the
parabolic (3.50) and (3.52) above a random scale and the deterministic (3.46), the statements
`(i)_k`, `(ii)_k` and `(iii)_k` (`parabolicStatementI`, `parabolicStatementII`,
`parabolicStatementIII`) hold for every `k`; `(iii)_k` by (3.49) from the statements for `k + 1`. -/
theorem theorem_8_12_per_k {Λ s : ℝ}
    (H0 : 2 ≤ d → 1 < Λ → 0 < s → s < d → ParabolicBase d Λ s)
    (H50 : 2 ≤ d → 1 < Λ → 0 < s → s < d → ParabolicEquation350 d Λ s)
    (H52 : 2 ≤ d → 1 < Λ → 0 < s → s < d → ParabolicEquation352 d Λ s)
    (H346 : ∀ k : ℕ, 1 ≤ k → CaloricImplication346 d Λ k) (k : ℕ) :
    parabolicStatementI d Λ s k ∧ parabolicStatementII d Λ s k ∧
      parabolicStatementIII d Λ s k := by
  refine ⟨fun hd hΛ hs hsd => ?_, fun hd hΛ hs hsd => ?_, fun hd hΛ hs hsd => ?_⟩
  · exact (parabolic_statements_all hΛ hs (H0 hd hΛ hs hsd) (H50 hd hΛ hs hsd)
      (H52 hd hΛ hs hsd) H346 k).1
  · exact (parabolic_statements_all hΛ hs (H0 hd hΛ hs hsd) (H50 hd hΛ hs hsd)
      (H52 hd hΛ hs hsd) H346 k).2.1
  · obtain ⟨hI, hII, hIII⟩ := parabolic_statements_all hΛ hs (H0 hd hΛ hs hsd)
      (H50 hd hΛ hs hsd) (H52 hd hΛ hs hsd) H346 (k + 1)
    exact parabolicStatementIII_of hΛ hs hI hII hIII

end QSH
