import QuantitativeStochasticHomogenization.Front.Notation

/-!
# Definition B.1: `C^{k,α}` domains and Lipschitz domains

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Appendix B, Definition B.1: for `k ∈ ℕ` and `α ∈ (0, 1]`, a domain `U ⊆ ℝ^d` is a `C^{k,α}` domain
if every point of `∂U` has a neighborhood `N` such that `∂U ∩ N` can be represented, up to a change
of variables, as the graph of a `C^{k,α}` function of `d - 1` of the variables. A `C^{0,1}` domain is
a Lipschitz domain.

We use the standard one-sided interpretation for open connected domains, with orthogonal
coordinates (see Grisvard, *Elliptic Problems in Nonsmooth Domains*, Definition 1.2.1.1,
and Evans, *Partial Differential Equations*, Appendix C.1). Graph regularity is imposed on an open
set of horizontal coordinates, so no global extension of a local graph is required. The boundary graph property follows from the one-sided
chart. The book specifies `0 < α ≤ 1`; the definitions below also have values outside this range.

An open set with `C^{k,α}` boundary (`IsCkAlphaOpenSet`) has the same charts without connectedness;
a `C^{k,α}` domain is a connected one (`isCkAlphaDomain_iff`). It is used for the auxiliary set `Ũ`
of the proof of Lemma 7.15 (`Ch07/Sec02/Statements.lean`).
-/

open Set Filter
open scoped NNReal Matrix Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The `d - 1` coordinates `(y_j)_{j ≠ i}` of `y ∈ ℝ^d`. -/
def coordsExcept (i : Fin d) (y : Vec d) : {j : Fin d // j ≠ i} → ℝ := fun j => y j

/-- `C^{k,α}` regularity on a set, using the ordinary derivatives of the ambient function.
On an open set these derivatives depend only on the restriction of the function to the set. -/
def IsCkAlphaOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) (α : ℝ≥0)
    (γ : E → ℝ) (s : Set E) : Prop :=
  ContDiffOn ℝ k γ s ∧ ∃ C : ℝ≥0, HolderOnWith C α (iteratedFDeriv ℝ k γ) s

/-- **Definition B.1 (`C^{k,α}` domain).** Every boundary point has a one-sided orthogonal
chart with a `C^{k,α}` graph on an open set of horizontal coordinates. -/
def IsCkAlphaDomain (k : ℕ) (α : ℝ≥0) (U : Set (Vec d)) : Prop :=
  IsOpen U ∧ IsConnected U ∧
    ∀ x ∈ frontier U, ∃ N : Set (Vec d), IsOpen N ∧ x ∈ N ∧
      ∃ Q ∈ Matrix.orthogonalGroup (Fin d) ℝ, ∃ (i : Fin d)
        (γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ) (W : Set ({j : Fin d // j ≠ i} → ℝ)),
        IsOpen W ∧ MapsTo (fun y => coordsExcept i (Q *ᵥ y)) N W ∧
        IsCkAlphaOn k α γ W ∧
        U ∩ N = {y ∈ N | γ (coordsExcept i (Q *ᵥ y)) < (Q *ᵥ y) i}

/-- **Definition B.1 (Lipschitz domain).** A `C^{0,1}` domain. -/
def IsLipschitzDomain (U : Set (Vec d)) : Prop :=
  IsCkAlphaDomain 0 1 U

/-- **An open set with `C^{k,α}` boundary**: `U` is open and every point of `∂U` has the one-sided
orthogonal chart of Definition B.1 (`IsCkAlphaDomain`), with a `C^{k,α}` graph on an open set of
horizontal coordinates. Connectedness is not required: a `C^{k,α}` domain is a connected open set
with `C^{k,α}` boundary (`isCkAlphaDomain_iff`). -/
def IsCkAlphaOpenSet (k : ℕ) (α : ℝ≥0) (U : Set (Vec d)) : Prop :=
  IsOpen U ∧
    ∀ x ∈ frontier U, ∃ N : Set (Vec d), IsOpen N ∧ x ∈ N ∧
      ∃ Q ∈ Matrix.orthogonalGroup (Fin d) ℝ, ∃ (i : Fin d)
        (γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ) (W : Set ({j : Fin d // j ≠ i} → ℝ)),
        IsOpen W ∧ Set.MapsTo (fun y => coordsExcept i (Q *ᵥ y)) N W ∧
        IsCkAlphaOn k α γ W ∧
        U ∩ N = {y ∈ N | γ (coordsExcept i (Q *ᵥ y)) < (Q *ᵥ y) i}

/-- A `C^{k,α}` domain is exactly a connected open set with `C^{k,α}` boundary. -/
theorem isCkAlphaDomain_iff {k : ℕ} {α : ℝ≥0} {U : Set (Vec d)} :
    IsCkAlphaDomain k α U ↔ IsCkAlphaOpenSet k α U ∧ IsConnected U :=
  ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1.2⟩⟩

/-- A `C^{k,α}` domain is an open set with `C^{k,α}` boundary. -/
theorem IsCkAlphaDomain.isCkAlphaOpenSet {k : ℕ} {α : ℝ≥0} {U : Set (Vec d)}
    (hU : IsCkAlphaDomain k α U) : IsCkAlphaOpenSet k α U :=
  (isCkAlphaDomain_iff.1 hU).1

/-- On any set, `C^{0,1}` regularity is equivalent to a Lipschitz bound. -/
theorem isCkAlphaOn_zero_one_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : E → ℝ} {s : Set E} : IsCkAlphaOn 0 1 γ s ↔ ∃ L : ℝ≥0, LipschitzOnWith L γ s := by
  have hiso : Isometry (continuousMultilinearCurryFin0 ℝ E ℝ).symm :=
    (continuousMultilinearCurryFin0 ℝ E ℝ).symm.isometry
  have hL : ∀ C : ℝ≥0, HolderOnWith C 1 (iteratedFDeriv ℝ 0 γ) s ↔
      LipschitzOnWith C γ s := fun C => by
    rw [holderOnWith_one, iteratedFDeriv_zero_eq_comp]
    simp only [LipschitzOnWith, Function.comp_apply, hiso.edist_eq]
  constructor
  · rintro ⟨-, C, hC⟩
    exact ⟨C, (hL C).1 hC⟩
  · rintro ⟨L, hγ⟩
    exact ⟨contDiffOn_zero.2 hγ.continuousOn, L, (hL L).2 hγ⟩

theorem coordsExcept_add_smul_single (i : Fin d) (y : Vec d) (t : ℝ) :
    coordsExcept i (y + t • Pi.single i 1) = coordsExcept i y := by
  ext j
  simp [coordsExcept, j.2]

theorem continuous_coordsExcept (i : Fin d) : Continuous (coordsExcept i) :=
  continuous_pi fun j => continuous_apply j.1

theorem mulVec_transpose_mulVec_of_mem_orthogonalGroup {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) (v : Vec d) : Q *ᵥ (Qᵀ *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).1 hQ, Matrix.one_mulVec]

/-- The boundary of a one-sided chart with a locally continuous graph is the graph. -/
theorem frontier_inter_eq_graph_of_continuousOn {U N : Set (Vec d)} (hUo : IsOpen U) (hNo : IsOpen N)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) {i : Fin d}
    {γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ}
    {W : Set ({j : Fin d // j ≠ i} → ℝ)} (hγ : ContinuousOn γ W)
    (hNW : MapsTo (fun y => coordsExcept i (Q *ᵥ y)) N W)
    (hUN : U ∩ N = {y ∈ N | γ (coordsExcept i (Q *ᵥ y)) < (Q *ᵥ y) i}) :
    frontier U ∩ N = {y ∈ N | (Q *ᵥ y) i = γ (coordsExcept i (Q *ᵥ y))} := by
  set h : Vec d → ℝ := fun y => (Q *ᵥ y) i - γ (coordsExcept i (Q *ᵥ y)) with hhdef
  have hQc : Continuous fun y : Vec d => Q *ᵥ y := continuous_const.matrix_mulVec continuous_id
  have hhc : ContinuousOn h N :=
    ((continuous_apply i).comp hQc).continuousOn.sub
      (hγ.comp (((continuous_coordsExcept i).comp hQc).continuousOn) hNW)
  have hmemU : ∀ y ∈ N, 0 < h y → y ∈ U := fun y hy hpos => by
    have : y ∈ U ∩ N := by rw [hUN]; exact ⟨hy, by simp only [hhdef] at hpos; linarith⟩
    exact this.1
  have hposU : ∀ y ∈ N, y ∈ U → 0 < h y := fun y hy hyU => by
    have : y ∈ U ∩ N := ⟨hyU, hy⟩
    rw [hUN] at this
    simp only [hhdef]
    linarith [this.2]
  rw [hUo.frontier_eq]
  ext y
  simp only [mem_inter_iff, Set.mem_sdiff, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hycl, hyU⟩, hyN⟩
    refine ⟨hyN, ?_⟩
    have hle : h y ≤ 0 := not_lt.1 fun hpos => hyU (hmemU y hyN hpos)
    have hge : 0 ≤ h y := by
      by_contra hneg
      push Not at hneg
      obtain ⟨w, hwW, hwU⟩ := mem_closure_iff.1 hycl (N ∩ h ⁻¹' Iio 0)
        (hhc.isOpen_inter_preimage hNo isOpen_Iio) ⟨hyN, hneg⟩
      exact absurd (hposU w hwW.1 hwU) (not_lt.2 (le_of_lt hwW.2))
    have : h y = 0 := le_antisymm hle hge
    simp only [hhdef] at this
    linarith
  · rintro ⟨hyN, hyeq⟩
    have hy0 : h y = 0 := by simp only [hhdef]; linarith
    refine ⟨⟨?_, fun hyU => (hposU y hyN hyU).ne' hy0⟩, hyN⟩
    set ν : Vec d := Qᵀ *ᵥ Pi.single i 1 with hν
    have hQν : Q *ᵥ ν = Pi.single i 1 := mulVec_transpose_mulVec_of_mem_orthogonalGroup hQ _
    have hht : ∀ t : ℝ, h (y + t • ν) = h y + t := fun t => by
      simp only [hhdef, Matrix.mulVec_add, Matrix.mulVec_smul, hQν, coordsExcept_add_smul_single]
      simp
      ring
    have hf : Continuous fun t : ℝ => y + t • ν := continuous_const.add (continuous_id.smul
      continuous_const)
    have htend : Tendsto (fun t : ℝ => y + t • ν) (𝓝[>] 0) (𝓝 y) := by
      have := (hf.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using this
    refine mem_closure_of_tendsto htend ?_
    have hN : ∀ᶠ t in 𝓝[>] (0 : ℝ), y + t • ν ∈ N :=
      htend.eventually (hNo.mem_nhds hyN)
    filter_upwards [hN, self_mem_nhdsWithin] with t htN ht
    exact hmemU _ htN (by rw [hht, hy0]; simpa using ht)

/-- The boundary of a `C^{k,α}` domain is locally the graph in its one-sided chart. -/
theorem IsCkAlphaDomain.exists_frontier_inter_eq {k : ℕ} {α : ℝ≥0} {U : Set (Vec d)}
    (hU : IsCkAlphaDomain k α U) {x : Vec d} (hx : x ∈ frontier U) :
    ∃ N : Set (Vec d), IsOpen N ∧ x ∈ N ∧
      ∃ Q ∈ Matrix.orthogonalGroup (Fin d) ℝ, ∃ (i : Fin d)
        (γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ) (W : Set ({j : Fin d // j ≠ i} → ℝ)),
        IsOpen W ∧ MapsTo (fun y => coordsExcept i (Q *ᵥ y)) N W ∧
        IsCkAlphaOn k α γ W ∧
        frontier U ∩ N = {y ∈ N | (Q *ᵥ y) i = γ (coordsExcept i (Q *ᵥ y))} := by
  obtain ⟨N, hNo, hxN, Q, hQ, i, γ, W, hWo, hNW, hγ, hUN⟩ := hU.2.2 x hx
  exact ⟨N, hNo, hxN, Q, hQ, i, γ, W, hWo, hNW, hγ,
    frontier_inter_eq_graph_of_continuousOn hU.1 hNo hQ hγ.1.continuousOn hNW hUN⟩

end QSH
