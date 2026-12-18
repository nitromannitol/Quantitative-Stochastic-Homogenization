import QuantitativeStochasticHomogenization.Ch10.Sec02.Lemma109
import QuantitativeStochasticHomogenization.Ch06.Sec04.DualProblem
import QuantitativeStochasticHomogenization.Ch01.Sec02.TestPoincare
import QuantitativeStochasticHomogenization.Ch03.Sec03.KernelSmoothing
import Homogenization.Sobolev.PotentialSolenoidalExact
import Homogenization.Sobolev.Foundations.H10Graph

/-!
# `L²_sol(U)^⊥ = ∇H¹₀(U)` on a bounded set

Armstrong–Kuusi–Mourrat, Chapter 10, Section 10.2. The proofs of Lemma 10.5 (with Exercise 10.6)
and of Lemma 10.7 use that the space `∇H¹₀(U)` of gradients of `H¹₀(U)` functions is closed in
`L²(U)`, so that `L²_sol(U)^⊥ = L²_pot,0(U)` (p. 399 and its mirror, and (10.26)). The
closedness is a consequence of the zero-trace Poincaré inequality, which holds on every bounded set.
This file proves it for a bounded set `U`, with no other hypothesis on `U`.

* `exists_norm_toScalarL2_le_of_isBounded`: the Poincaré inequality `‖u‖_{L²(U)} ≤ C ‖∇u‖_{L²(U)}`
  for `u ∈ H¹₀(U)`, in the norms of the coarse-graining library (`setIntegral_sq_le_of_H01`).
* `isClosed_hilbertPotentialZeroTrace_of_isBounded`: `∇H¹₀(U)` is closed in `L²(U)`. If `∇uₙ`
  converges in `L²(U)`, the Poincaré inequality makes `uₙ` a Cauchy sequence, and the limit of the
  pairs `(uₙ, ∇uₙ)` is in `H¹₀(U)` (`H01_of_tendsto_L2`).
* `isL2Pot0On_of_forall_isL2SolOn_of_isBounded`: a field of `L²(U)` orthogonal to every field of
  `L²_sol(U)` is in `L²_pot,0(U)`.
* `hasPotentialZeroTraceClosureRealization_of_isBounded`: the same fact in the form of the
  coarse-graining library (the closure of the zero-trace potential fields is realized by `H¹₀(U)`
  gradients).

The first section collects the passage between fields and the Hilbert-space `L²(U)` of the
coarse-graining library (`PotentialSolenoidalExact`).
-/

open MeasureTheory Filter
open scoped Topology

namespace QSH

variable {d : ℕ}

section Bridges

open _root_.Homogenization

variable {U : Set (Vec d)}

/-- The potential component of a block field built from components. -/
theorem hilbertBlockL2PotentialCLM_toHilbertBlockL2OfComponents {f g : Vec d → Vec d}
    (hf : MemVectorL2 U f) (hg : MemVectorL2 U g) :
    hilbertBlockL2PotentialCLM (U := U) (toHilbertBlockL2OfComponents hf hg) =
      toHilbertVectorL2OfVecField hf := by
  apply Lp.ext
  filter_upwards [coeFn_hilbertBlockL2PotentialCLM (U := U) (toHilbertBlockL2OfComponents hf hg),
    coeFn_toHilbertBlockL2OfComponents hf hg, coeFn_toHilbertVectorL2OfVecField hf]
    with x h1 h2 h3
  rw [h1, h2, h3]
  simp [hilbertBlockField, hilbertifyBlockField, hilbertifyVecField, blockField]

/-- The flux component of a block field built from components. -/
theorem hilbertBlockL2FluxCLM_toHilbertBlockL2OfComponents {f g : Vec d → Vec d}
    (hf : MemVectorL2 U f) (hg : MemVectorL2 U g) :
    hilbertBlockL2FluxCLM (U := U) (toHilbertBlockL2OfComponents hf hg) =
      toHilbertVectorL2OfVecField hg := by
  apply Lp.ext
  filter_upwards [coeFn_hilbertBlockL2FluxCLM (U := U) (toHilbertBlockL2OfComponents hf hg),
    coeFn_toHilbertBlockL2OfComponents hf hg, coeFn_toHilbertVectorL2OfVecField hg]
    with x h1 h2 h3
  rw [h1, h2, h3]
  simp [hilbertBlockField, hilbertifyBlockField, hilbertifyVecField, blockField]

/-- A block field is determined by its two components. -/
theorem hilbertBlockL2_ext {F G : HilbertBlockL2 U}
    (h1 : hilbertBlockL2PotentialCLM (U := U) F = hilbertBlockL2PotentialCLM (U := U) G)
    (h2 : hilbertBlockL2FluxCLM (U := U) F = hilbertBlockL2FluxCLM (U := U) G) : F = G := by
  apply Lp.ext
  filter_upwards [coeFn_hilbertBlockL2PotentialCLM (U := U) F,
    coeFn_hilbertBlockL2PotentialCLM (U := U) G, coeFn_hilbertBlockL2FluxCLM (U := U) F,
    coeFn_hilbertBlockL2FluxCLM (U := U) G,
    (Lp.ext_iff.1 h1 : _ =ᵐ[volumeMeasureOn U] _), (Lp.ext_iff.1 h2 : _ =ᵐ[volumeMeasureOn U] _)]
    with x hF1 hG1 hF2 hG2 e1 e2
  exact HilbertBlockVec.ext (by rw [← hF1, ← hG1, e1]) (by rw [← hF2, ← hG2, e2])

/-- The zero field. -/
theorem toHilbertVectorL2OfVecField_zero (hz : MemVectorL2 U (fun _ => (0 : Vec d))) :
    toHilbertVectorL2OfVecField hz = 0 := by
  apply Lp.ext
  filter_upwards [coeFn_toHilbertVectorL2OfVecField hz, Lp.coeFn_zero (HilbertVec d) 2
    (volumeMeasureOn U)] with x h1 h2
  rw [h1, h2]
  ext i
  simp [hilbertifyVecField]

/-- A field of `L²(U)` is the field of its representative. -/
theorem toHilbertVectorL2OfVecField_hilbertVectorL2ToVectorL2 (s : HilbertVectorL2 U) :
    toHilbertVectorL2OfVecField (Lp.memLp (hilbertVectorL2ToVectorL2 (U := U) s)) = s := by
  rw [← vectorL2ToHilbertVectorL2_toVectorL2 (Lp.memLp (hilbertVectorL2ToVectorL2 (U := U) s))]
  rw [show toVectorL2 (Lp.memLp (hilbertVectorL2ToVectorL2 (U := U) s)) =
    hilbertVectorL2ToVectorL2 (U := U) s from Lp.toLp_coeFn _ _]
  exact vectorL2ToHilbertVectorL2_hilbertVectorL2ToVectorL2 s

/-- A field of `L²_sol(U)` is in the space `L²_sol(U)` of the Hilbert-space construction. -/
theorem toHilbertVectorL2OfVecField_mem_solenoidal {g : Vec d → Vec d} (hg : IsL2SolOn U g) :
    toHilbertVectorL2OfVecField hg.1 ∈ PotentialSolenoidalExact.solenoidal U := by
  rw [PotentialSolenoidalExact.mem_solenoidal_iff]
  intro u
  rw [H1Function.gradToHilbertVectorL2, inner_toHilbertVectorL2OfVecField_eq_integral]
  exact hg.2 u

/-- The representative of an element of the space `L²_sol(U)` of the Hilbert-space construction
is in `L²_sol(U)`. -/
theorem isL2SolOn_of_mem_solenoidal {s : HilbertVectorL2 U}
    (hs : s ∈ PotentialSolenoidalExact.solenoidal U) :
    IsL2SolOn U (hilbertVectorL2ToVectorL2 (U := U) s) := by
  refine ⟨Lp.memLp _, fun u => ?_⟩
  have h := (PotentialSolenoidalExact.mem_solenoidal_iff s).1 hs u
  rw [← toHilbertVectorL2OfVecField_hilbertVectorL2ToVectorL2 s, H1Function.gradToHilbertVectorL2,
    inner_toHilbertVectorL2OfVecField_eq_integral] at h
  exact h

/-- The square of the norm of a field of `L²(U)` is the integral of its square. -/
theorem norm_toHilbertVectorL2OfVecField_sq {f : Vec d → Vec d} (hf : MemVectorL2 U f) :
    ‖toHilbertVectorL2OfVecField hf‖ ^ 2 = ∫ x in U, euclideanSq (f x) := by
  rw [← real_inner_self_eq_norm_sq, inner_toHilbertVectorL2OfVecField_eq_integral]
  rfl

end Bridges

section BoundedSet

open _root_.Homogenization

variable {U : Set (Vec d)}

/-- **The Poincaré inequality in `H¹₀(U)` on a bounded set** (P2), in the norms of the
coarse-graining library: `‖u‖_{L²(U)} ≤ C ‖∇u‖_{L²(U)}` (from `setIntegral_sq_le_of_H01`, with
`U` in a cube). -/
theorem exists_norm_toScalarL2_le_of_isBounded [NeZero d] (hUb : Bornology.IsBounded U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : H10Function U,
      ‖u.toH1Function.toScalarL2‖ ≤ C * ‖u.toH1Function.gradToHilbertVectorL2‖ := by
  have hUfin : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  obtain ⟨R, hR, hUR⟩ := exists_subset_cube_of_isBounded hUb
  have hK : 0 ≤ testPoincareConstant d * R ^ 2 :=
    mul_nonneg (testPoincareConstant_nonneg d) (sq_nonneg _)
  refine ⟨Real.sqrt (testPoincareConstant d * R ^ 2), Real.sqrt_nonneg _, fun u => ?_⟩
  have hP := setIntegral_sq_le_of_H01 0 hR hUR (H01.ofCGH10Function hUfin u)
  have h1 : ‖u.toH1Function.toScalarL2‖ =
      Real.sqrt (∫ x in U, u.toH1Function.toFun x ^ 2) :=
    norm_toLp_eq_sqrt u.toH1Function.memL2
  have h2 : ‖u.toH1Function.gradToHilbertVectorL2‖ =
      Real.sqrt (∫ x in U, euclideanSq (u.toH1Function.grad x)) := by
    rw [← norm_toHilbertVectorL2OfVecField_sq u.toH1Function.grad_memVectorL2,
      Real.sqrt_sq (norm_nonneg _)]
    rfl
  rw [h1, h2, ← Real.sqrt_mul hK]
  exact Real.sqrt_le_sqrt hP

/-- **`∇H¹₀(U)` is closed in `L²(U)` on a bounded set** (P2). A limit `F` of gradients `∇uₙ`
of `H¹₀(U)` functions: by the Poincaré inequality `uₙ` is a Cauchy sequence in `L²(U)`; with its
limit `u`, the pair `(u, F)` is in `H¹₀(U)` (`H01_of_tendsto_L2`). -/
theorem isClosed_hilbertPotentialZeroTrace_of_isBounded [NeZero d]
    (hUb : Bornology.IsBounded U) :
    IsClosed ((PotentialSolenoidalExact.potentialZeroTrace U : Submodule ℝ (HilbertVectorL2 U)) :
      Set (HilbertVectorL2 U)) := by
  have hUfin : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  obtain ⟨C, hC0, hC⟩ := exists_norm_toScalarL2_le_of_isBounded hUb
  refine isClosed_of_closure_subset fun F hF => ?_
  obtain ⟨G, hGmem, hGF⟩ := mem_closure_iff_seq_limit.1 hF
  have hGmem' : ∀ n, ∃ u : H10Function U, u.toH1Function.gradToHilbertVectorL2 = G n :=
    fun n => (PotentialSolenoidalExact.mem_potentialZeroTrace_iff _).1 (hGmem n)
  choose φ hφ using hGmem'
  -- the values form a Cauchy sequence in `L²(U)`
  have hdiff : ∀ n m, ‖(φ n).toH1Function.toScalarL2 - (φ m).toH1Function.toScalarL2‖ ≤
      C * ‖G n - G m‖ := by
    intro n m
    obtain ⟨u, hu1, hu2⟩ := (h10GraphSubmodule U).sub_mem
      (h10_pair_mem_h10GraphSubmodule (φ n)) (h10_pair_mem_h10GraphSubmodule (φ m))
    simp only [Prod.fst_sub, Prod.snd_sub] at hu1 hu2
    have h := hC u
    rw [hu1, hu2, hφ n, hφ m] at h
    exact h
  have hwc : CauchySeq fun n => (φ n).toH1Function.toScalarL2 := by
    obtain ⟨b, hb0, hb, hblim⟩ := cauchySeq_iff_le_tendsto_0.1 hGF.cauchySeq
    refine cauchySeq_iff_le_tendsto_0.2 ⟨fun N => C * b N, fun N => mul_nonneg hC0 (hb0 N),
      fun n m N hn hm => ?_, by simpa using hblim.const_mul C⟩
    rw [dist_eq_norm]
    refine (hdiff n m).trans (mul_le_mul_of_nonneg_left ?_ hC0)
    rw [← dist_eq_norm]
    exact hb n m N hn hm
  obtain ⟨W, hW⟩ := cauchySeq_tendsto_of_complete hwc
  -- the limit field and a representative of it
  set f : Vec d → Vec d := ⇑(hilbertVectorL2ToVectorL2 (U := U) F) with hfdef
  have hf : MemLp f 2 (volume.restrict U) := Lp.memLp _
  have hfF : toHilbertVectorL2OfVecField hf = F :=
    toHilbertVectorL2OfVecField_hilbertVectorL2ToVectorL2 F
  have hH : ∀ n, H01 U (φ n).toH1Function.toFun (φ n).toH1Function.grad :=
    fun n => H01.ofCGH10Function hUfin (φ n)
  have hu : Tendsto (fun n => ∫ x in U, ((φ n).toH1Function.toFun x - W x) ^ 2) atTop (𝓝 0) := by
    have e : ∀ n, ∫ x in U, ((φ n).toH1Function.toFun x - W x) ^ 2 =
        dist (φ n).toH1Function.toScalarL2 W ^ 2 := by
      intro n
      have h1 : (Lp.memLp W).toLp W = W := Lp.toLp_coeFn W (Lp.memLp W)
      have h2 : dist (φ n).toH1Function.toScalarL2 W =
          dist ((φ n).toH1Function.memL2.toLp (φ n).toH1Function.toFun)
            ((Lp.memLp W).toLp W) := by
        rw [h1]
        rfl
      rw [h2, dist_toLp_eq_sqrt (φ n).toH1Function.memL2 (Lp.memLp W),
        Real.sq_sqrt (integral_nonneg fun x => sq_nonneg _)]
    simp_rw [e]
    have h := (tendsto_iff_dist_tendsto_zero.1 hW).pow 2
    simpa using h
  have hg : Tendsto (fun n => ∫ x in U, euclideanSq ((φ n).toH1Function.grad x - f x)) atTop
      (𝓝 0) := by
    have e : ∀ n, ∫ x in U, euclideanSq ((φ n).toH1Function.grad x - f x) = ‖G n - F‖ ^ 2 := by
      intro n
      rw [← hφ n, ← hfF, H1Function.gradToHilbertVectorL2,
        ← toHilbertVectorL2OfVecField_sub, norm_toHilbertVectorL2OfVecField_sq]
      rfl
    simp_rw [e]
    have h := (tendsto_iff_norm_sub_tendsto_zero.1 hGF).pow 2
    simpa using h
  have h0 : H01 U (⇑W) f := H01_of_tendsto_L2 hUfin hH (Lp.memLp W) hf hu hg
  exact (PotentialSolenoidalExact.mem_potentialZeroTrace_iff F).2 ⟨h0.toCGH10Function, hfF⟩

/-- **`L²_sol(U)^⊥ = ∇H¹₀(U)` on a bounded set** (the closure of `L²_pot,0`, as used in the mirror
of p. 399): a field of `L²(U)` orthogonal to every field of `L²_sol(U)` is in
`L²_pot,0(U)`. -/
theorem isL2Pot0On_of_forall_isL2SolOn_of_isBounded [NeZero d] (hUb : Bornology.IsBounded U)
    {f : Vec d → Vec d} (hf : MemLp f 2 (volume.restrict U))
    (horth : ∀ g : Vec d → Vec d, IsL2SolOn U g → ∫ x in U, dot (g x) (f x) = 0) :
    IsL2Pot0On U f := by
  have hF : toHilbertVectorL2OfVecField (U := U) hf ∈
      (PotentialSolenoidalExact.solenoidal U)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro s hs
    have hg := isL2SolOn_of_mem_solenoidal hs
    rw [← toHilbertVectorL2OfVecField_hilbertVectorL2ToVectorL2 s,
      inner_toHilbertVectorL2OfVecField_eq_integral]
    exact horth _ hg
  rw [PotentialSolenoidalExact.solenoidal, Submodule.orthogonal_orthogonal_eq_closure,
    IsClosed.submodule_topologicalClosure_eq
      (isClosed_hilbertPotentialZeroTrace_of_isBounded hUb)] at hF
  obtain ⟨u, hu⟩ := hF
  refine ⟨hf, u, ?_⟩
  filter_upwards [coeFn_toHilbertVectorL2OfVecField (U := U) hf,
    u.toH1Function.coeFn_gradToHilbertVectorL2] with x h1 h2
  rw [← hu, h2] at h1
  have e := congrArg HilbertVec.toVec h1
  simpa [hilbertifyVecField] using e.symm

/-- **The closure realization of the coarse-graining library on a bounded set** (P2): every field
of the closure of the zero-trace potential fields in `L²(U)` is the gradient of an `H¹₀(U)`
function. Each zero-trace potential field is in `∇H¹₀(U)` of the Hilbert-space construction, which
is closed (`isClosed_hilbertPotentialZeroTrace_of_isBounded`). -/
theorem hasPotentialZeroTraceClosureRealization_of_isBounded [NeZero d]
    (hUb : Bornology.IsBounded U) :
    PotentialSolenoidalL2Data.HasPotentialZeroTraceClosureRealization U := by
  intro F hF
  have hF_closure : F ∈ closure ((PotentialSolenoidalL2Data.potentialZeroTraceSubmodule U :
      Submodule ℝ (VectorL2 U)) : Set (VectorL2 U)) := by
    have hFSub : F ∈ (PotentialSolenoidalL2Data.potentialZeroTraceSubmodule U).topologicalClosure :=
      hF
    simpa [Submodule.topologicalClosure_coe] using! hFSub
  set S : Set (HilbertVectorL2 U) :=
    ((PotentialSolenoidalExact.potentialZeroTrace U : Submodule ℝ (HilbertVectorL2 U)) :
      Set (HilbertVectorL2 U)) with hSdef
  have hsub : ((PotentialSolenoidalL2Data.potentialZeroTraceSubmodule U :
      Submodule ℝ (VectorL2 U)) : Set (VectorL2 U)) ⊆
      (vectorL2ToHilbertVectorL2 (U := U)) ⁻¹' S := by
    rintro _ ⟨g, hg, rfl, u, rfl⟩
    refine (PotentialSolenoidalExact.mem_potentialZeroTrace_iff _).2 ⟨u, ?_⟩
    rw [vectorL2ToHilbertVectorL2_toVectorL2]
    rfl
  have hFS : vectorL2ToHilbertVectorL2 (U := U) F ∈ S :=
    closure_minimal hsub ((isClosed_hilbertPotentialZeroTrace_of_isBounded hUb).preimage
      (vectorL2ToHilbertVectorL2 (U := U)).continuous) hF_closure
  obtain ⟨u, hu⟩ := (PotentialSolenoidalExact.mem_potentialZeroTrace_iff _).1 hFS
  have hF_back : F = toVectorL2 u.toH1Function.grad_memVectorL2 := by
    rw [← hilbertVectorL2ToVectorL2_vectorL2ToHilbertVectorL2 (U := U) F, ← hu]
    exact hilbertVectorL2ToVectorL2_toHilbertVectorL2 _
  have hae : u.toH1Function.grad =ᵐ[volume.restrict U] ⇑F := by
    rw [hF_back]
    exact (coeFn_toVectorL2 u.toH1Function.grad_memVectorL2).symm
  exact IsPotentialZeroTraceOn.congr_ae hae ⟨u, rfl⟩

end BoundedSet

end QSH
