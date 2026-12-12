import QuantitativeStochasticHomogenization.Ch03.Sec05.Theorem338Base
import QuantitativeStochasticHomogenization.Ch03.Sec05.GrowthIterationHalfBall
import QuantitativeStochasticHomogenization.Ch03.Sec03.GrowthIterationHigher

/-!
# (3.146)⁰: the flatness over the zero-trace polynomials `Ā_k⁰` (plan row H11.5)

Armstrong–Kuusi–Mourrat, proof of Theorem 3.38 (Exercise 3.39, AKM 7962-7966), ruling qa-358r G9d
(lc-chk2, `coord-check-qa-358r`; CONFIRMED by lc-coord2): for zero boundary data the iteration of
the proof of (3.48) on `H_e` runs with the flatness of (3.146) taken over
`Ā_k⁰ = {p ∈ Ā_k : p = 0 on ∂H_e}`, on both sides.

* `zeroTraceHarmonicPolys A e k`: `Ā_k⁰` as a linear subspace of `Ā_k`
  (`zeroTraceHarmonicPolys_le`), finite-dimensional (`finiteDimensional_zeroTraceHarmonicPolys`);
  the infimum `zeroTraceFlatness` over it is attained (`exists_eq_zeroTraceFlatness`), so the
  near-minimizer selection of the iteration stays in `Ā_k⁰`.
* `lemma_3_37_zeroTrace`: (3.146)⁰, by Lemma 3.37's printed proof (AKM 7902-7916) with `p ∈ Ā_k⁰`,
  through `lemma335_real_trace` at `g = 0` (the frozen `lemma_3_35` is unchanged).
* `H50_zeroTrace_halfSpace`: (3.146)⁰ above the random scale of Lemma 3.31 at `H_e`, in the shape of
  `equation_3_50` / `HalfSpace347.H50_halfSpace`.

Filled gap (G9d; lc-chk2 qa-358r: ACCEPT): Theorem 3.38 is left as Exercise 3.39 ('follows closely
that of Theorem 3.8', AKM 7962-7966); on H_e the iteration of the proof of (3.48) (AKM 6545-6583) is
run with the flatness of (3.146) taken over the zero-trace polynomials
Ā_k⁰ = {p ∈ Ā_k : p = 0 on ∂H_e}, for zero boundary data. The printed proof of Lemma 3.35
(AKM 7848-7880) gives a zero-trace approximant when g = 0 (q = 0, and the Taylor polynomial of v_r
vanishes on ∂H_e), and (ii)_k preserves the trace, so every correction has zero trace. With the
infimum over all of Ā_k, the corrections carry nonzero polynomial traces whose data terms in
(3.146) do not decay at the rate θ^{(k+1−δ/2)(n−j)} for k ⩾ 1.
-/

open MeasureTheory Filter Set MvPolynomial

noncomputable section

namespace QSH

namespace HalfSpaceFlat0

variable {d : ℕ}

/-! ## `Ā_k⁰` -/

/-- `Ā_k⁰ = {p ∈ Ā_k : p = 0 on ∂H_e}`, the `A`-harmonic polynomials of degree at most `k`
vanishing on `∂H_e = {x · e = 0}`, as a linear subspace of functions. -/
def zeroTraceHarmonicPolys (A : Mat d) (e : Vec d) (k : ℕ) : Submodule ℝ (Vec d → ℝ) where
  carrier := {p | p ∈ harmonicPolys A k ∧ ∀ x, dot x e = 0 → p x = 0}
  zero_mem' := ⟨zero_mem_harmonicPolys A k, fun _ _ => rfl⟩
  add_mem' := fun hp hq => ⟨add_mem_harmonicPolys hp.1 hq.1, fun x hx => by
    show _ + _ = (0 : ℝ)
    rw [hp.2 x hx, hq.2 x hx, add_zero]⟩
  smul_mem' := fun c _ hp => ⟨const_mul_mem_harmonicPolys hp.1 c, fun x hx => by
    show c * _ = (0 : ℝ)
    rw [hp.2 x hx, mul_zero]⟩

theorem mem_zeroTraceHarmonicPolys {A : Mat d} {e : Vec d} {k : ℕ} {p : Vec d → ℝ} :
    p ∈ zeroTraceHarmonicPolys A e k ↔ p ∈ harmonicPolys A k ∧ ∀ x, dot x e = 0 → p x = 0 :=
  Iff.rfl

/-- `Ā_k⁰` is a subspace of `Ā_k`. -/
theorem zeroTraceHarmonicPolys_le (A : Mat d) (e : Vec d) (k : ℕ) :
    zeroTraceHarmonicPolys A e k ≤ harmonicPolysSubmodule A k :=
  fun _ hp => hp.1

/-- `Ā_k⁰` is finite-dimensional. -/
theorem finiteDimensional_zeroTraceHarmonicPolys (A : Mat d) (e : Vec d) (k : ℕ) :
    FiniteDimensional ℝ (zeroTraceHarmonicPolys A e k) :=
  haveI := finiteDimensional_harmonicPolysSubmodule A k
  Submodule.finiteDimensional_of_le (zeroTraceHarmonicPolys_le A e k)

/-- The flatness over `Ā_k⁰` on `E_r = B_r ∩ H_e`:
`inf_{p ∈ Ā_k⁰} ‖u − p‖_{L̲²(E_r)}`. -/
def zeroTraceFlatness (A : Mat d) (e : Vec d) (k : ℕ) (u : Vec d → ℝ) (r : ℝ) : ℝ :=
  ⨅ p : zeroTraceHarmonicPolys A e k,
    scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => u x - (p : Vec d → ℝ) x)

theorem zeroTraceFlatness_nonneg (A : Mat d) (e : Vec d) (k : ℕ) (u : Vec d → ℝ) (r : ℝ) :
    0 ≤ zeroTraceFlatness A e k u r :=
  Real.iInf_nonneg fun _ => scalarRms_nonneg _ _

theorem zeroTraceFlatness_le {A : Mat d} {e : Vec d} {k : ℕ} (u : Vec d → ℝ) (r : ℝ)
    {p : Vec d → ℝ} (hp : p ∈ zeroTraceHarmonicPolys A e k) :
    zeroTraceFlatness A e k u r ≤
      scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => u x - p x) :=
  ciInf_le ⟨0, by rintro _ ⟨p, rfl⟩; exact scalarRms_nonneg _ _⟩
    (⟨p, hp⟩ : zeroTraceHarmonicPolys A e k)

/-- **The minimizer over `Ā_k⁰`**: the infimum `zeroTraceFlatness` is attained (orthogonal
projection in `L²(E_r)` onto the finite-dimensional `Ā_k⁰`), so the near-minimizer selection of
the iteration can be taken in `Ā_k⁰` (ruling qa-358r G9d, condition 2). -/
theorem exists_eq_zeroTraceFlatness (A : Mat d) (e : Vec d) (k : ℕ) {u : Vec d → ℝ} {r : ℝ}
    (hu : MemLp u 2 (volume.restrict (ball (0 : Vec d) r ∩ halfSpace e))) :
    ∃ p ∈ zeroTraceHarmonicPolys A e k,
      scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => u x - p x) =
        zeroTraceFlatness A e k u r := by
  classical
  set V := zeroTraceHarmonicPolys A e k
  have := finiteDimensional_zeroTraceHarmonicPolys A e k
  set μ := volume.restrict (ball (0 : Vec d) r ∩ halfSpace e) with hμ
  have hmemV : ∀ f : V, MemLp (f : Vec d → ℝ) 2 μ := fun f => by
    obtain ⟨⟨⟨P, -, hPe⟩, -⟩, -⟩ := f.2
    rw [funext hPe]; exact (HalfSpace346.memLp_eval_halfBall P e r).1
  let T : V →ₗ[ℝ] Lp ℝ 2 μ :=
    { toFun := fun f => (hmemV f).toLp _
      map_add' := fun f g => by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (Eventually.of_forall fun x => rfl)
      map_smul' := fun c f => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (Eventually.of_forall fun x => rfl) }
  have hTf : ∀ f, T f = (hmemV f).toLp _ := fun f => rfl
  set K := LinearMap.range T
  have hK : IsComplete (K : Set (Lp ℝ 2 μ)) := Submodule.complete_of_finiteDimensional K
  obtain ⟨v, hvK, hv⟩ := K.exists_norm_eq_iInf_of_complete_subspace hK (hu.toLp u)
  obtain ⟨f, rfl⟩ := LinearMap.mem_range.1 hvK
  refine ⟨f, f.2, le_antisymm ?_ (zeroTraceFlatness_le u r f.2)⟩
  have hN : ∀ g : V, scalarRms volume (ball 0 r ∩ halfSpace e)
      (fun x => u x - (g : Vec d → ℝ) x) =
      Real.sqrt (volume.real (ball (0 : Vec d) r ∩ halfSpace e))⁻¹ * ‖hu.toLp u - T g‖ :=
    fun g => by
      have h := scalarRms_eq_mul_norm_toLp (U := ball (0 : Vec d) r ∩ halfSpace e)
        (g := fun x => u x - (g : Vec d → ℝ) x) (hu.sub (hmemV g))
      rw [h, hTf, ← MemLp.toLp_sub]
      rfl
  have : Nonempty V := ⟨0⟩
  refine le_ciInf fun p => ?_
  rw [hN f, hN p]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  rw [hv]
  exact ciInf_le ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩
    (⟨T p, LinearMap.mem_range_self T _⟩ : (K : Set (Lp ℝ 2 μ)))

end HalfSpaceFlat0

end QSH
