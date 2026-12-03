import QuantitativeStochasticHomogenization.Ch05.Sec02.DyadicHaarOrthonormalFamily
import QuantitativeStochasticHomogenization.Ch05.Sec02.GaussianSeries

/-!
# Coupling dyadic Haar coefficients across scales

One index type contains the level-zero indicators and all nonconstant Haar
functions at natural levels. Their Gaussian coordinates are taken on a single
product probability space, so finite-level families share their coordinates.
-/

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

noncomputable section

namespace QSH.WhiteNoise

/-- Indices for the level-zero indicators and all natural-level Haar details. -/
def DyadicHaarGlobalIndex (d : ℕ) :=
  (Fin d → ℤ) ⊕ (ℕ × (Fin d → ℤ) × {m : Fin d → Fin 2 // m ≠ 0})

/-- Embed the finite-level Haar indices into the common index type. -/
def dyadicHaarIndexEmbedding (d n : ℕ) :
    DyadicHaarFamilyIndex d n ↪ DyadicHaarGlobalIndex d where
  toFun
    | .inl z => .inl z
    | .inr (k, z, m) => .inr (k.val, z, m)
  inj' := by
    intro i j h
    cases i with
    | inl z =>
      cases j with
      | inl w =>
        change (Sum.inl z : DyadicHaarGlobalIndex d) = Sum.inl w at h
        exact congrArg Sum.inl (Sum.inl.inj h)
      | inr j => cases j; cases h
    | inr i =>
      obtain ⟨k, z, m⟩ := i
      cases j with
      | inl w => cases h
      | inr j =>
        obtain ⟨l, w, a⟩ := j
        change (Sum.inr (k.val, z, m) : DyadicHaarGlobalIndex d) = Sum.inr (l.val, w, a) at h
        have hprod := Sum.inr.inj h
        simp only [Prod.mk.injEq] at hprod
        obtain ⟨hk, hz, hm⟩ := hprod
        subst w
        subst a
        exact congrArg (fun i => Sum.inr (i, z, m)) (Fin.ext hk)

/-- All the Haar functions in the common family. -/
def dyadicHaarGlobalFamily (d : ℕ) : DyadicHaarGlobalIndex d →
    Lp ℝ 2 (volume : Measure (Fin d → ℝ))
  | .inl z => dyadicCellIndicator 0 z
  | .inr (k, z, m) => dyadicHaar (k : ℤ) z m

@[simp] theorem dyadicHaarGlobalFamily_indexEmbedding (d n : ℕ)
    (i : DyadicHaarFamilyIndex d n) :
    dyadicHaarGlobalFamily d (dyadicHaarIndexEmbedding d n i) = dyadicHaarFamily d n i := by
  cases i with
  | inl z => rfl
  | inr i => obtain ⟨k, z, m⟩ := i; rfl

/-- Regard an index below level `n` as an index below a larger level. -/
def dyadicHaarIndexCast {d n m : ℕ} (h : n ≤ m) :
    DyadicHaarFamilyIndex d n → DyadicHaarFamilyIndex d m
  | .inl z => .inl z
  | .inr (k, z, a) => .inr (Fin.castLE h k, z, a)

@[simp] theorem dyadicHaarIndexEmbedding_cast {d n m : ℕ} (h : n ≤ m)
    (i : DyadicHaarFamilyIndex d n) :
    dyadicHaarIndexEmbedding d m (dyadicHaarIndexCast h i) =
      dyadicHaarIndexEmbedding d n i := by
  cases i with
  | inl z => rfl
  | inr i => obtain ⟨k, z, a⟩ := i; rfl

/-- Corresponding coordinates of nested prefixes agree on the common space. -/
theorem dyadicHaarGaussian_coord_cast {d n m : ℕ} (h : n ≤ m)
    (i : DyadicHaarFamilyIndex d n) :
    coordLp (dyadicHaarIndexEmbedding d m (dyadicHaarIndexCast h i)) =
      coordLp (dyadicHaarIndexEmbedding d n i) := by
  rw [dyadicHaarIndexEmbedding_cast]

/-- Each global index occurs in a finite-level family. -/
theorem exists_dyadicHaarIndexEmbedding (d : ℕ) (i : DyadicHaarGlobalIndex d) :
    ∃ (n : ℕ) (j : DyadicHaarFamilyIndex d n), dyadicHaarIndexEmbedding d n j = i := by
  cases i with
  | inl z => exact ⟨0, .inl z, rfl⟩
  | inr i =>
    obtain ⟨k, z, m⟩ := i
    exact ⟨k + 1, .inr (⟨k, Nat.lt_succ_self k⟩, z, m), rfl⟩

/-- Every pair of global indices occurs in a common finite-level family. -/
theorem exists_dyadicHaarIndexEmbedding_pair (d : ℕ) (i j : DyadicHaarGlobalIndex d) :
    ∃ (n : ℕ) (a b : DyadicHaarFamilyIndex d n),
      dyadicHaarIndexEmbedding d n a = i ∧ dyadicHaarIndexEmbedding d n b = j := by
  let level : DyadicHaarGlobalIndex d → ℕ
    | .inl _ => 0
    | .inr (k, _, _) => k
  let n := max (level i) (level j) + 1
  have lift (x : DyadicHaarGlobalIndex d) (hx : level x < n) :
      ∃ a : DyadicHaarFamilyIndex d n, dyadicHaarIndexEmbedding d n a = x := by
    cases x with
    | inl z => exact ⟨.inl z, rfl⟩
    | inr x =>
      obtain ⟨k, z, m⟩ := x
      exact ⟨.inr (⟨k, hx⟩, z, m), rfl⟩
  obtain ⟨a, ha⟩ := lift i (by dsimp [n]; omega)
  obtain ⟨b, hb⟩ := lift j (by dsimp [n]; omega)
  exact ⟨n, a, b, ha, hb⟩

/-- The common Haar family is orthonormal. -/
theorem orthonormal_dyadicHaarGlobalFamily (d : ℕ) :
    Orthonormal ℝ (dyadicHaarGlobalFamily d) := by
  constructor
  · intro i
    obtain ⟨n, a, ha⟩ := exists_dyadicHaarIndexEmbedding d i
    rw [← ha, dyadicHaarGlobalFamily_indexEmbedding]
    exact (orthonormal_dyadicHaarFamily d n).norm_eq_one a
  · intro i j hij
    obtain ⟨n, a, b, ha, hb⟩ := exists_dyadicHaarIndexEmbedding_pair d i j
    rw [← ha, ← hb, dyadicHaarGlobalFamily_indexEmbedding,
      dyadicHaarGlobalFamily_indexEmbedding]
    apply (orthonormal_dyadicHaarFamily d n).inner_eq_zero
    intro h
    apply hij
    rw [← ha, ← hb, h]

/-- The common Gaussian sample space has independent standard Gaussian coordinates. -/
theorem iIndepFun_dyadicHaarGaussian (d : ℕ) :
    iIndepFun (fun i (ω : DyadicHaarGlobalIndex d → ℝ) => ω i)
      (gaussSeq (DyadicHaarGlobalIndex d)) :=
  iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id)

/-- Each coordinate of the common Gaussian family has the standard Gaussian law. -/
theorem map_dyadicHaarGaussian_coord (d : ℕ) (i : DyadicHaarGlobalIndex d) :
    (gaussSeq (DyadicHaarGlobalIndex d)).map (fun ω => ω i) = gaussianReal 0 1 :=
  Measure.infinitePi_map_eval (fun _ => gaussianReal 0 1) i

/-- Restricting the common Gaussian sample to a finite prefix preserves its product law. -/
theorem map_dyadicHaarGaussian_prefix (d n : ℕ) :
    (gaussSeq (DyadicHaarGlobalIndex d)).map
        (fun ω i => ω (dyadicHaarIndexEmbedding d n i)) =
      gaussSeq (DyadicHaarFamilyIndex d n) :=
  Measure.map_infinitePi_infinitePi_of_inj (dyadicHaarIndexEmbedding d n).injective

end QSH.WhiteNoise
