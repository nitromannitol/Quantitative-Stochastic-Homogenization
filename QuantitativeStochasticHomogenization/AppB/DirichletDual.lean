import QuantitativeStochasticHomogenization.AppB.DirichletDualPoincare
import QuantitativeStochasticHomogenization.AppB.DirichletDualProjection
import QuantitativeStochasticHomogenization.AppB.DefinitionB1
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Group.Quotient

/-!
# Duality for the zero-boundary Dirichlet problem

The adjoint of the bounded conjugate-exponent Dirichlet projection gives a
density at the target exponent. It belongs to the closed gradient range:
every functional annihilating that range has a conjugate-exponent density
whose Dirichlet projection is zero. Hahn--Banach then gives the desired
membership. This argument also gives uniqueness and the Sobolev estimate.
-/

open MeasureTheory Filter Set
open scoped ENNReal RealInnerProductSpace

noncomputable section
namespace QSH.Dirichlet

variable {d : ℕ} {U : Set (Vec d)}

private theorem mem_range_of_annihilating
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : X →L[ℝ] Y) (hc : IsClosed (Set.range T)) (y : Y)
    (h : ∀ L : Y →L[ℝ] ℝ, (∀ x, L (T x) = 0) → L y = 0) :
    y ∈ Set.range T := by
  by_contra hy
  let S := T.range
  let : IsClosed (S : Set Y) := hc
  have hy' : S.mkQL y ≠ 0 := by
    intro he
    exact hy ((Submodule.Quotient.mk_eq_zero S).mp he)
  obtain ⟨L, -, hL⟩ := exists_dual_vector (𝕜 := ℝ) (S.mkQL y) (norm_ne_zero_iff.mpr hy')
  have hzero : L (S.mkQL y) = 0 := h (L.comp S.mkQL) fun x => by
    change L (S.mkQL (T x)) = 0
    have hx : S.mkQL (T x) = 0 := (Submodule.Quotient.mk_eq_zero S).mpr ⟨x, rfl⟩
    rw [hx, map_zero]
  exact norm_ne_zero_iff.mpr hy' (hL.symm.trans hzero)

/-- Compare the native sum norm with the inherited maximum norm of the
complete graph. -/
theorem graph_w1pNorm_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (z : PDE.W1pGraph U p) :
    w1pNorm U p (⇑z.1.1) (fieldRep z.1.2) ≤ ENNReal.ofReal ((1 + d) * ‖z‖) := by
  have hv : eLpNorm (⇑z.1.1) p (volume.restrict U) = ENNReal.ofReal ‖z.1.1‖ := by
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp z.1.1).eLpNorm_ne_top]
  have hg (i : Fin d) : eLpNorm (fun x => fieldRep z.1.2 x i) p (volume.restrict U) ≤
      ENNReal.ofReal ‖z.1.2‖ := by
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp z.1.2).eLpNorm_ne_top]
    apply eLpNorm_mono ((fieldRep_memLp z.1.2).eval i).aestronglyMeasurable
    intro x
    rw [Real.norm_eq_abs, PDE.HilbertVec.norm_eq_vecEuclideanNorm]
    exact PDE.abs_apply_le_vecEuclideanNorm (z.1.2 x).toVec i
  have hval : ‖z.1.1‖ ≤ ‖z‖ := le_max_left _ _
  have hgrad : ‖z.1.2‖ ≤ ‖z‖ := le_max_right _ _
  calc
    _ ≤ ENNReal.ofReal ‖z‖ + ∑ _i : Fin d, ENNReal.ofReal ‖z‖ := by
      unfold w1pNorm
      exact add_le_add (hv.le.trans (ENNReal.ofReal_le_ofReal hval))
        (Finset.sum_le_sum fun i _ => (hg i).trans (ENNReal.ofReal_le_ofReal hgrad))
    _ = _ := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg z),
        ← ENNReal.ofReal_add (norm_nonneg z) (Finset.sum_nonneg fun _ _ => norm_nonneg z),
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      congr 1
      ring

/-- Exact Hilbert-vector duality in terms of the two explicitly given real
conjugate exponents. Substitution handles the corresponding dependent Lp
normed space instances. -/
private theorem exists_paired_density {r s : ℝ} (hr : 1 < r) (hs : s = r / (r-1))
    [Fact (1 ≤ ENNReal.ofReal r)] [Fact (1 ≤ ENNReal.ofReal s)]
    [ENNReal.HolderConjugate (ENNReal.ofReal r) (ENNReal.ofReal s)]
    [IsFiniteMeasure (volume.restrict U)]
    (L : PDE.HilbertVectorLp U (ENNReal.ofReal s) →L[ℝ] ℝ) :
    ∃ g : PDE.HilbertVectorLp U (ENNReal.ofReal r),
      ∀ b : PDE.HilbertVectorLp U (ENNReal.ofReal s), L b = pairing g b := by
  subst s
  obtain ⟨g, hrep, -⟩ := PDE.Internal.exists_hilbertVectorLp_dual_density hr L
  refine ⟨g, fun b => ?_⟩
  rw [hrep, pairing, ContinuousLinearMap.lpPairing_eq_integral]; rfl

/-- The estimate at a conjugate exponent implies the estimate at p.
In particular, this is the range 3/2 < p < 2 of Proposition B.16 when the
conjugate estimate in (2,3) has been established. -/
theorem vectorEstimate_of_conjugate (hd : 0 < d) (hU : IsOpen U)
    (hb : Bornology.IsBounded U) {r : ℝ} (hr : 1 < r)
    (h : VectorEstimate U (r / (r - 1))) : VectorEstimate U r := by
  let s := r / (r - 1)
  have hs : 1 < s := (one_lt_div (sub_pos.mpr hr)).mpr (by linarith)
  have hsr : s / (s - 1) = r := by
    have he : s - 1 = 1 / (r - 1) := by
      dsimp [s]
      field_simp [ne_of_gt (sub_pos.mpr hr)]; ring
    rw [he]
    dsimp [s]
    field_simp [ne_of_gt (sub_pos.mpr hr)]
  let p := ENNReal.ofReal r
  let q := ENNReal.ofReal s
  let : Fact (1 ≤ p) := ⟨ENNReal.one_le_ofReal.mpr hr.le⟩
  let : Fact (1 ≤ q) := ⟨ENNReal.one_le_ofReal.mpr hs.le⟩
  let hpq : ENNReal.HolderConjugate p q := (Real.HolderConjugate.conjExponent hr).ennrealOfReal
  let : ENNReal.HolderConjugate q p := hpq.symm
  let : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let X := PDE.W10pGraph (p := p) hU
  let Y := PDE.HilbertVectorLp U p
  let : NormedAddCommGroup X := inferInstance
  let : NormedSpace ℝ X := inferInstance
  let : NormedAddCommGroup Y := inferInstance
  let : NormedSpace ℝ Y := inferInstance
  let T : X →L[ℝ] Y := PDE.w10pGradientCLM p hU
  let S := PDE.w10pGradientCLM q hU
  obtain ⟨K, hK, hk⟩ := graph_poincare hd hU hb hr
  have hc := gradient_range_closed hd hU hb hr
  obtain ⟨C, hC, P, hPnorm, hPrange, hPfixed, hPtest, hPzero⟩ :=
    exists_gradient_projection (q := p) hU hb h
  have hdual (L : PDE.HilbertVectorLp U p →L[ℝ] ℝ) :
      ∃ b : PDE.HilbertVectorLp U q, ∀ x : PDE.HilbertVectorLp U p, L x = pairing b x := by
    exact exists_paired_density hs hsr.symm L
  refine ⟨(1 + d) * K * C, by positivity, fun F hF => ?_⟩
  let f := fieldLp hF
  let A := (pairing (q := q) f).comp P
  obtain ⟨g, hrep, hgnorm⟩ := PDE.Internal.exists_hilbertVectorLp_dual_density hr A
  have hgpair (b : PDE.HilbertVectorLp U q) : pairing g b = pairing f (P b) := by
    calc
      pairing g b = ∫ x in U, inner ℝ (g x) (b x) := by
        rw [pairing, ContinuousLinearMap.lpPairing_eq_integral]; rfl
      _ = A b := (hrep b).symm
      _ = pairing f (P b) := rfl
  have hfnorm : ‖pairing (q := q) f‖ = ‖f‖ := PDE.norm_hilbertLpPairing_eq hr f
  have hgNorm : ‖g‖ ≤ C * ‖f‖ := by
    rw [hgnorm]
    calc
      ‖A‖ ≤ ‖pairing (q := q) f‖ * ‖P‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖f‖ * C := by rw [hfnorm]; gcongr
      _ = C * ‖f‖ := mul_comm _ _
  have hgRange : g ∈ Set.range T := by
    refine mem_range_of_annihilating (X := X) (Y := Y) T hc g ?_
    intro L hL
    obtain ⟨b, hbRep⟩ := hdual L
    have hPb : P b = 0 := by
      apply hPzero
      intro φ
      rw [← hbRep]
      exact hL (PDE.smoothCompactlySupportedW1pGraphToW10pGraph (p := p) hU φ)
    rw [hbRep, pairing_comm, hgpair, hPb, map_zero]
  obtain ⟨z, hz⟩ := hgRange
  have hsol : GraphSolution (q := q) hU f z := by
    intro φ
    change pairing (T z) (S _) = pairing f (S _)
    rw [hz, hgpair, hPfixed]
  have hznorm : ‖z‖ ≤ K * (C * ‖f‖) :=
    (hk z).trans (by rw [hz]; exact mul_le_mul_of_nonneg_left hgNorm hK.le)
  have hest : w1pNorm U p (graphValue z) (graphGradient z) ≤
      ENNReal.ofReal ((1 + d) * K * C) * eLpNorm
        (fun x => euclideanNorm (F x)) p (volume.restrict U) := by
    refine (graph_w1pNorm_le z.1).trans ?_
    have hscale : (1 + (d : ℝ)) * ‖z‖ ≤ ((1+d) * K * C) * ‖f‖ := by
      calc
        _ ≤ (1 + (d : ℝ)) * (K * (C * ‖f‖)) :=
          mul_le_mul_of_nonneg_left hznorm (by positivity)
        _ = _ := by ring
    refine (ENNReal.ofReal_le_ofReal hscale).trans ?_
    rw [ENNReal.ofReal_mul (by positivity), fieldLp_norm hF,
      ENNReal.ofReal_toReal (fieldLp_memLp_norm hF).eLpNorm_ne_top]
  refine ⟨graphValue z, graphGradient z, graph_isW01p hb z,
    (graphSolution_iff hb hF z).1 hsol, hest, ?_⟩
  intro v G hv hvTest
  let w := zeroGraph hU hv
  have hwsol : GraphSolution (q := q) hU f w := by
    refine (graphSolution_iff hb hF w).2 fun φ => ?_
    refine (integral_congr_ae ?_).trans (hvTest φ)
    filter_upwards [zeroGraph_gradient_ae hv] with x hx
    rw [hx]
  have hhom (b : PDE.HilbertVectorLp U q) : pairing (T (w-z)) b = 0 := by
    rw [pairing_comm, ← hPtest b (w-z), pairing_comm]
    obtain ⟨y, hy⟩ := hPrange b
    rw [← hy, map_sub, map_sub, sub_apply,
      hwsol.all_tests y, hsol.all_tests y, sub_self]
  have hzero : T (w-z) = 0 := by
    have he : pairing (q := q) (T (w-z)) = 0 := by
      ext b
      exact hhom b
    have hn : ‖pairing (q := q) (T (w-z))‖ = ‖T (w-z)‖ :=
      PDE.norm_hilbertLpPairing_eq hr _
    rw [he, norm_zero] at hn
    exact norm_eq_zero.mp hn.symm
  have hwz : w = z := by
    have hh := hk (w-z)
    rw [hzero, norm_zero, mul_zero] at hh
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hh)
  have hfields := (zeroGraph_eq_iff (hU := hU) hv (graph_isW01p hb z)).1
    (hwz.trans (zeroGraph_graphRep hb z).symm)
  exact hfields

/-- The missing lower-exponent zero-boundary estimate in Proposition B.16,
from the higher conjugate-exponent estimate. -/
theorem vectorEstimate_below_two (hd : 0 < d) (hU : IsLipschitzDomain U)
    (hb : Bornology.IsBounded U) {p : ℝ} (hp : 3 / 2 < p) (_hp2 : p < 2)
    (h : VectorEstimate U (p / (p - 1))) : VectorEstimate U p :=
  vectorEstimate_of_conjugate hd hU.1 hb (by linarith) h

end QSH.Dirichlet
