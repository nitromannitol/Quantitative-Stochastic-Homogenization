import Mathlib

/-!
# Restated from `QuantitativeStochasticHomogenization.Front.Notation`

The declarations of the module `QuantitativeStochasticHomogenization.Front.Notation` that the
challenge statements use, copied from the library source with their context. This file imports
Mathlib, modules of the dependencies CoarseGraining and EllipticRegularityLean, and other files of
this folder.
-/

open MeasureTheory

open scoped ENNReal

noncomputable section

namespace QSH

/-- Points of `ℝ^d` in coordinates. -/
abbrev Vec (d : ℕ) := Fin d → ℝ

/-- Real `d × d` matrices. -/
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

/-- The Euclidean scalar product. -/
def dot {d : ℕ} (x y : Vec d) : ℝ := ∑ i, x i * y i

/-- The squared Euclidean norm. -/
def euclideanSq {d : ℕ} (x : Vec d) : ℝ := dot x x

/-- The Euclidean norm `|x|`. -/
def euclideanNorm {d : ℕ} (x : Vec d) : ℝ := Real.sqrt (euclideanSq x)

/-- The coordinate unit vector `e_i`. -/
def unitVector {d : ℕ} (i : Fin d) : Vec d := Pi.single i 1

/-- The open Euclidean ball `B_r(x)`. -/
def ball {d : ℕ} (x : Vec d) (r : ℝ) : Set (Vec d) := {y | euclideanNorm (y - x) < r}

/-- Lattice points `ℤ^d`. -/
abbrev LatticeIndex (d : ℕ) := Fin d → ℤ

/-- The lattice point `z ∈ ℤ^d` as a point of `ℝ^d`. -/
def latticeShift {d : ℕ} (z : LatticeIndex d) : Vec d := fun i => (z i : ℝ)

/-- The centered unit cube `□_0 = [-1/2, 1/2)^d`. -/
def unitCell (d : ℕ) : Set (Vec d) := Set.pi Set.univ (fun _ => Set.Ico (-1 / 2) (1 / 2))

/-- The triadic cube `□_n = (-3^n/2, 3^n/2)^d`, (0.20). -/
def triadicCube (d n : ℕ) : Set (Vec d) :=
  Set.pi Set.univ (fun _ => Set.Ioo (-((3 : ℝ) ^ n) / 2) (((3 : ℝ) ^ n) / 2))

-- The library generates the equation lemma `triadicCube.eq_1` in an early module; generating it
-- here as well keeps the names of the auxiliary lemmas of later proofs the same.
section
attribute [local simp] triadicCube.eq_1
end

/-- The open cube `□_R(z)` of side `R` centered at `z`. -/
def cube {d : ℕ} (z : Vec d) (R : ℝ) : Set (Vec d) := {x | ∀ i, |x i - z i| < R / 2}

/-- The coordinate derivative `∂_i f`. -/
def coordinateDerivative {d : ℕ} (i : Fin d) (f : Vec d → ℝ) (x : Vec d) : ℝ :=
  fderiv ℝ f x (unitVector i)

/-- The gradient `∇f`. -/
def gradient {d : ℕ} (f : Vec d → ℝ) (x : Vec d) : Vec d := fun i => coordinateDerivative i f x

/-- A smooth compactly supported test function in `U`. -/
def IsSpatialTest {d : ℕ} (U : Set (Vec d)) (φ : Vec d → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U

/-- A locally integrable weak coordinate derivative in `U`. -/
def HasWeakPartialDerivative {d : ℕ} (U : Set (Vec d)) (i : Fin d) (f g : Vec d → ℝ) : Prop :=
  LocallyIntegrableOn f U volume ∧ LocallyIntegrableOn g U volume ∧
  ∀ φ : Vec d → ℝ, IsSpatialTest U φ →
    (∫ x in U, f x * coordinateDerivative i φ x) = -(∫ x in U, g x * φ x)

/-- `g` is the weak gradient of `f` in `U`. -/
def HasWeakGradient {d : ℕ} (U : Set (Vec d)) (f : Vec d → ℝ) (g : Vec d → Vec d) : Prop :=
  ∀ i : Fin d, HasWeakPartialDerivative U i f (fun x => g x i)

/-- `div F = h` weakly in `U`. -/
def HasWeakDivergence {d : ℕ} (U : Set (Vec d)) (F : Vec d → Vec d) (h : Vec d → ℝ) : Prop :=
  (∀ i : Fin d, LocallyIntegrableOn (fun x => F x i) U volume) ∧
  LocallyIntegrableOn h U volume ∧
  ∀ φ : Vec d → ℝ, IsSpatialTest U φ →
    (∫ x in U, dot (F x) (gradient φ x)) = -(∫ x in U, h x * φ x)

end QSH
