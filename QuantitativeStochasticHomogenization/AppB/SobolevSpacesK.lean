import QuantitativeStochasticHomogenization.AppB.W2p
import PDEFoundation.Measure.NormalizedLp

/-!
# Sobolev spaces `W^{k,p}(U)` for every `k` (Definition B.2)

Armstrong–Kuusi–Mourrat, Definition B.2 for every `k`: `u ∈ W^{k,p}(U)` given with its weak
derivatives `g l = ∂_{l₁} ⋯ ∂_{l_m} u` along the lists `l` of coordinates of length `m ≤ k`
(`IsWkp`), the norm (B.1) (`wkpNorm`, summed over lists, so each multi-index `β` is counted
`|β|!/β!` times: an equivalent norm up to `C(k, d)`), the rescaled norm (`wkpNormRescaled`),
`W^{k,p}_0(U)` (`IsW0kp`), `W^{k,p}_loc(U)` (`IsWkpLoc`) and `|∇^k u|` (`kGradNorm`).

The cases `k = 1` and `k = 2` agree with `IsW1p`/`w1pNorm` and `IsW2p`
(`isWkp_one_iff`, `wkpNorm_one`, `IsWkp.isW2p`). Each `g l`, `|l| < k`, is in `W^{1,p}(U)`
(`IsWkp.isW1p`), and `∂_i u ∈ W^{k-1,p}(U)` (`IsWkp.shift`).
-/

open MeasureTheory Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-- `∂_{l₁} ⋯ ∂_{l_m} φ` (classical derivatives) for a list `l` of coordinates. -/
def listDerivative (l : List (Fin d)) (φ : Vec d → ℝ) : Vec d → ℝ :=
  l.foldr (fun i f => coordinateDerivative i f) φ

/-- `u ∈ W^{k,p}(U)` with its weak derivatives `g l = ∂_{l₁} ⋯ ∂_{l_m} u`, `|l| ≤ k`
(Definition B.2). -/
structure IsWkp (U : Set (Vec d)) (p : ℝ≥0∞) (k : ℕ) (u : Vec d → ℝ)
    (g : List (Fin d) → Vec d → ℝ) : Prop where
  nil : g [] = u
  memLp : ∀ l : List (Fin d), l.length ≤ k → MemLp (g l) p (volume.restrict U)
  weak : ∀ (l : List (Fin d)) (i : Fin d), l.length < k →
    HasWeakPartialDerivative U i (g l) (g (i :: l))

/-- The norm (B.1), `Σ_{|l| ≤ k} ‖g l‖_{L^p(U)}` (over lists of coordinates). -/
def wkpNorm (U : Set (Vec d)) (p : ℝ≥0∞) (k : ℕ) (g : List (Fin d) → Vec d → ℝ) : ℝ≥0∞ :=
  ∑ j ∈ Finset.range (k + 1), ∑ w : Fin j → Fin d, eLpNorm (g (List.ofFn w)) p (volume.restrict U)

/-- The rescaled norm `Σ_{|l| ≤ k} |U|^{(|l| - k)/d} ‖g l‖_{L̲^p(U)}`. -/
def wkpNormRescaled (U : Set (Vec d)) (p : ℝ≥0∞) (k : ℕ) (g : List (Fin d) → Vec d → ℝ) :
    ℝ≥0∞ :=
  ∑ j ∈ Finset.range (k + 1), ∑ w : Fin j → Fin d,
    volume U ^ (((j : ℝ) - k) / d) * PDE.eLpMeanNormOn U p (g (List.ofFn w))

/-- `u ∈ W^{k,p}_0(U)`: the closure of `C_c^∞(U)` in the norm (B.1). -/
def IsW0kp (U : Set (Vec d)) (p : ℝ≥0∞) (k : ℕ) (u : Vec d → ℝ)
    (g : List (Fin d) → Vec d → ℝ) : Prop :=
  IsWkp U p k u g ∧ ∃ φ : ℕ → Vec d → ℝ, (∀ n, IsSpatialTest U (φ n)) ∧
    Tendsto (fun n => wkpNorm U p k (fun l x => listDerivative l (φ n) x - g l x)) atTop (𝓝 0)

/-- `u ∈ W^{k,p}_loc(U)`: `u ∈ W^{k,p}(V)` for every compact `V ⊆ U` (the derivatives of `u` taken
on `U`). -/
def IsWkpLoc (U : Set (Vec d)) (p : ℝ≥0∞) (k : ℕ) (u : Vec d → ℝ)
    (g : List (Fin d) → Vec d → ℝ) : Prop :=
  g [] = u ∧
    (∀ l : List (Fin d), l.length < k → ∀ i, HasWeakPartialDerivative U i (g l) (g (i :: l))) ∧
    ∀ V ⊆ U, IsCompact V → ∀ l : List (Fin d), l.length ≤ k → MemLp (g l) p (volume.restrict V)

/-- `|∇^k v|`, `(Σ_{|l| = k} |g l|²)^{1/2}`. -/
def kGradNorm (k : ℕ) (g : List (Fin d) → Vec d → ℝ) (x : Vec d) : ℝ :=
  Real.sqrt (∑ w : Fin k → Fin d, g (List.ofFn w) x ^ 2)

variable {U : Set (Vec d)} {p : ℝ≥0∞}

/-- A `W^{k',p}` family is a `W^{k,p}` family for `k ≤ k'`. -/
theorem IsWkp.mono_order {k k' : ℕ} {u : Vec d → ℝ} {g : List (Fin d) → Vec d → ℝ}
    (h : IsWkp U p k' u g) (hk : k ≤ k') : IsWkp U p k u g :=
  ⟨h.nil, fun l hl => h.memLp l (hl.trans hk), fun l i hl => h.weak l i (lt_of_lt_of_le hl hk)⟩

/-- Each `g l` with `|l| < k` is in `W^{1,p}(U)`, with weak gradient `(g (i :: l))_i`. -/
theorem IsWkp.isW1p {k : ℕ} {u : Vec d → ℝ} {g : List (Fin d) → Vec d → ℝ} (h : IsWkp U p k u g)
    {l : List (Fin d)} (hl : l.length < k) : IsW1p U p (g l) (fun x i => g (i :: l) x) :=
  ⟨h.memLp l hl.le,
    memLp_pi_iff.2 fun i => h.memLp (i :: l) (by simp only [List.length_cons]; omega),
    fun i => h.weak l i hl⟩

/-- `∂_i u ∈ W^{k,p}(U)` when `u ∈ W^{k+1,p}(U)`, with the derivatives `l ↦ g (l ++ [i])`. -/
theorem IsWkp.shift {k : ℕ} {u : Vec d → ℝ} {g : List (Fin d) → Vec d → ℝ}
    (h : IsWkp U p (k + 1) u g) (i : Fin d) : IsWkp U p k (g [i]) (fun l => g (l ++ [i])) :=
  ⟨rfl, fun l hl => h.memLp _ (by simp only [List.length_append, List.length_singleton]; omega),
    fun l j hl =>
      h.weak (l ++ [i]) j (by simp only [List.length_append, List.length_singleton]; omega)⟩

/-- **`k = 1`**: `IsWkp U p 1 u g` is `u ∈ W^{1,p}(U)` with weak gradient `(g [i])_i`. -/
theorem isWkp_one_iff {u : Vec d → ℝ} {g : List (Fin d) → Vec d → ℝ} :
    IsWkp U p 1 u g ↔ g [] = u ∧ IsW1p U p u (fun x i => g [i] x) := by
  constructor
  · intro h
    have h1 := h.isW1p (l := []) (by simp)
    rw [h.nil] at h1
    exact ⟨h.nil, h1⟩
  · rintro ⟨hnil, hw⟩
    refine ⟨hnil, fun l hl => ?_, fun l i hl => ?_⟩
    · match l, hl with
      | [], _ => rw [hnil]; exact hw.1
      | [j], _ => exact memLp_pi_iff.1 hw.2.1 j
      | _ :: _ :: _, hl => simp at hl
    · match l, hl with
      | [], _ => rw [hnil]; exact hw.2.2 i

/-- **`k = 1`**: the norm (B.1) is `w1pNorm`. -/
theorem wkpNorm_one (g : List (Fin d) → Vec d → ℝ) :
    wkpNorm U p 1 g = w1pNorm U p (g []) (fun x i => g [i] x) := by
  rw [wkpNorm, w1pNorm, Finset.sum_range_succ, Finset.sum_range_one]
  congr 1
  · simp
  · exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin d)) _ _ fun w => by
      simp [List.ofFn_succ]

/-- **`k = 2`**: a `W^{2,p}` family gives `IsW2p` with `Du = (g [i])_i`, `D2u i = (g [j, i])_j`. -/
theorem IsWkp.isW2p {u : Vec d → ℝ} {g : List (Fin d) → Vec d → ℝ} (h : IsWkp U p 2 u g) :
    IsW2p U p u (fun x i => g [i] x) (fun i x j => g [j, i] x) := by
  have h1 := h.isW1p (l := []) (by simp)
  rw [h.nil] at h1
  exact ⟨h1, fun i => h.isW1p (l := [i]) (by simp)⟩

end QSH
