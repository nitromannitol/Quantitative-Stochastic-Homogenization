import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricAffineHeatKernelDerivative

/-!
# Iterated directional derivatives of the affine heat kernel

Ordered parameter derivatives expand into finite signed lists of ordered spatial
kernel derivatives away from the pole. Lists retain repeated terms.
-/

open Filter
open scoped Topology BigOperators

noncomputable section

namespace QSH

variable {d : ℕ}

/-- A time or coordinate direction in the affine kernel parameter. -/
inductive CaloricParameterDirection (d : ℕ)
  | time
  | space (i : Fin d)

/-- The vector associated with a parameter direction. -/
def CaloricParameterDirection.vector : CaloricParameterDirection d → Vec d × ℝ
  | .time => (0, 1)
  | .space i => (PDE.basisVec i, 0)

/-- The directions are applied from the end of the list to its beginning. -/
def caloricIteratedDirectionalDeriv : List (CaloricParameterDirection d) →
    ((Vec d × ℝ) → ℝ) → (Vec d × ℝ) → ℝ
  | [], f => f
  | a :: as, f => fun p => fderiv ℝ (caloricIteratedDirectionalDeriv as f) p a.vector

/-- A signed ordered spatial word, represented with its integer coefficient. -/
abbrev CaloricSignedWord (d : ℕ) := ℤ × List (Fin d)

/-- Differentiation of each signed word in a parameter direction. -/
def caloricDirectionalStep (a : CaloricParameterDirection d)
    (W : List (CaloricSignedWord d)) : List (CaloricSignedWord d) :=
  match a with
  | .time => W.flatMap fun w => (List.finRange d).map fun i => (w.1, w.2 ++ [i, i])
  | .space i => W.map fun w => (-w.1, i :: w.2)

/-- The signed words corresponding to a list of parameter directions. -/
def caloricDirectionalWords : List (CaloricParameterDirection d) →
    List (CaloricSignedWord d) → List (CaloricSignedWord d)
  | [], W => W
  | a :: as, W => caloricDirectionalStep a (caloricDirectionalWords as W)

/-- The affine zero-extended ordered kernel at a fixed data point. -/
def caloricAffineOrderedKernel (z : Vec d × ℝ) (l : List (Fin d))
    (p : Vec d × ℝ) : ℝ :=
  heatKernelDerivZeroExtension l (p.2 - z.2, z.1 - p.1)

/-- Evaluation of a finite signed list of affine ordered kernels. -/
def caloricAffineKernelWordSum (z : Vec d × ℝ) (W : List (CaloricSignedWord d))
    (p : Vec d × ℝ) : ℝ :=
  (W.map fun w => (w.1 : ℝ) * caloricAffineOrderedKernel z w.2 p).sum

private def caloricAffineKernelWordSumFDeriv (z p : Vec d × ℝ)
    (W : List (CaloricSignedWord d)) : (Vec d × ℝ) →L[ℝ] ℝ :=
  (W.map fun w => (w.1 : ℝ) • fderiv ℝ (caloricAffineOrderedKernel z w.2) p).sum

private theorem hasFDerivAt_caloricAffineKernelWordSum (z p : Vec d × ℝ)
    (hp : (p.2 - z.2, z.1 - p.1) ∈ heatKernelZeroExtensionDomain d)
    (W : List (CaloricSignedWord d)) :
    HasFDerivAt (caloricAffineKernelWordSum z W)
      (caloricAffineKernelWordSumFDeriv z p W) p := by
  induction W with
  | nil =>
      have h0 : caloricAffineKernelWordSum z ([] : List (CaloricSignedWord d)) =
          fun _ => (0 : ℝ) := by
        funext q
        simp [caloricAffineKernelWordSum]
      have h1 : caloricAffineKernelWordSumFDeriv z p ([] : List (CaloricSignedWord d)) = 0 := by
        simp [caloricAffineKernelWordSumFDeriv]
      rw [h0, h1]
      exact hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) p
  | cons w W ih =>
      have hw := (hasFDerivAt_heatKernelDerivZeroExtension_affine w.2 p z hp)
      have hw' : HasFDerivAt (caloricAffineOrderedKernel z w.2)
          (fderiv ℝ (caloricAffineOrderedKernel z w.2) p) p := by
        exact hw.differentiableAt.hasFDerivAt
      have hf : caloricAffineKernelWordSum z (w :: W) =
          (fun y => (w.1 : ℝ) * caloricAffineOrderedKernel z w.2 y) +
            caloricAffineKernelWordSum z W := by
        funext q
        simp [caloricAffineKernelWordSum]
      have hF : caloricAffineKernelWordSumFDeriv z p (w :: W) =
          (w.1 : ℝ) • fderiv ℝ (caloricAffineOrderedKernel z w.2) p +
            caloricAffineKernelWordSumFDeriv z p W := by
        simp [caloricAffineKernelWordSumFDeriv]
      rw [hf, hF]
      exact (hw'.const_mul (w.1 : ℝ)).add ih

private theorem fderiv_caloricAffineKernelWordSum_apply (z p v : Vec d × ℝ)
    (hp : (p.2 - z.2, z.1 - p.1) ∈ heatKernelZeroExtensionDomain d)
    (W : List (CaloricSignedWord d)) :
    fderiv ℝ (caloricAffineKernelWordSum z W) p v =
      (W.map fun w => (w.1 : ℝ) * fderiv ℝ (caloricAffineOrderedKernel z w.2) p v).sum := by
  rw [(hasFDerivAt_caloricAffineKernelWordSum z p hp W).fderiv]
  induction W with
  | nil => simp [caloricAffineKernelWordSumFDeriv]
  | cons w W ih =>
      simp only [caloricAffineKernelWordSumFDeriv, List.map_cons, List.sum_cons,
        add_apply, smul_apply, smul_eq_mul] at ih ⊢
      rw [ih]

private theorem caloricAffineKernelWordSum_time (z p : Vec d × ℝ)
    (W : List (CaloricSignedWord d)) :
    caloricAffineKernelWordSum z (caloricDirectionalStep .time W) p =
      (W.map fun w => (w.1 : ℝ) * ∑ i : Fin d,
        caloricAffineOrderedKernel z (w.2 ++ [i, i]) p).sum := by
  induction W with
  | nil => simp [caloricDirectionalStep, caloricAffineKernelWordSum]
  | cons w W ih =>
      simp only [caloricDirectionalStep, List.flatMap_cons, caloricAffineKernelWordSum,
        List.map_append, List.sum_append, List.map_map, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]
      simp only [Function.comp_def, ← List.sum_toFinset _ (List.nodup_finRange _),
        List.toFinset_finRange, Finset.mul_sum]

private theorem caloricAffineKernelWordSum_space (z p : Vec d × ℝ)
    (W : List (CaloricSignedWord d)) (i : Fin d) :
    caloricAffineKernelWordSum z (caloricDirectionalStep (.space i) W) p =
      (W.map fun w => (w.1 : ℝ) * -caloricAffineOrderedKernel z (i :: w.2) p).sum := by
  simp only [caloricAffineKernelWordSum, caloricDirectionalStep, List.map_map]
  refine congrArg List.sum (List.map_congr_left ?_)
  intro w _
  simp [mul_neg]

private theorem fderiv_caloricAffineKernelWordSum_direction (z p : Vec d × ℝ)
    (hp : (p.2 - z.2, z.1 - p.1) ∈ heatKernelZeroExtensionDomain d)
    (W : List (CaloricSignedWord d)) (a : CaloricParameterDirection d) :
    fderiv ℝ (caloricAffineKernelWordSum z W) p a.vector =
      caloricAffineKernelWordSum z (caloricDirectionalStep a W) p := by
  rw [fderiv_caloricAffineKernelWordSum_apply z p a.vector hp W]
  cases a with
  | time =>
      rw [caloricAffineKernelWordSum_time]
      refine congrArg List.sum (List.map_congr_left ?_)
      intro w _
      exact congrArg (fun x : ℝ => (w.1 : ℝ) * x)
        (fderiv_heatKernelDerivZeroExtension_affine_time w.2 p z hp)
  | space i =>
      rw [caloricAffineKernelWordSum_space]
      refine congrArg List.sum (List.map_congr_left ?_)
      intro w _
      exact congrArg (fun x : ℝ => (w.1 : ℝ) * x)
        (fderiv_heatKernelDerivZeroExtension_affine_space w.2 p z hp i)

/-- Any ordered list of parameter directions has the indicated signed spatial
expansion at every point of the affine off-pole domain. -/
theorem caloricIteratedDirectionalDeriv_affine (z p : Vec d × ℝ)
    (hp : (p.2 - z.2, z.1 - p.1) ∈ heatKernelZeroExtensionDomain d)
    (l : List (Fin d)) (as : List (CaloricParameterDirection d)) :
    caloricIteratedDirectionalDeriv as (caloricAffineOrderedKernel z l) p =
      caloricAffineKernelWordSum z (caloricDirectionalWords as [(1, l)]) p := by
  induction as generalizing p with
  | nil => simp [caloricIteratedDirectionalDeriv, caloricDirectionalWords,
      caloricAffineKernelWordSum]
  | cons a as ih =>
      have hopen : IsOpen {q : Vec d × ℝ |
          (q.2 - z.2, z.1 - q.1) ∈ heatKernelZeroExtensionDomain d} := by
        exact isOpen_heatKernelZeroExtensionDomain.preimage (by fun_prop)
      have hev : caloricIteratedDirectionalDeriv as (caloricAffineOrderedKernel z l) =ᶠ[𝓝 p]
          caloricAffineKernelWordSum z (caloricDirectionalWords as [(1, l)]) := by
        filter_upwards [hopen.mem_nhds hp] with q hq
        exact ih q hq
      have hderiv := (hasFDerivAt_caloricAffineKernelWordSum z p hp
        (caloricDirectionalWords as [(1, l)])).congr_of_eventuallyEq hev
      change fderiv ℝ (caloricIteratedDirectionalDeriv as (caloricAffineOrderedKernel z l))
        p a.vector = caloricAffineKernelWordSum z
          (caloricDirectionalStep a (caloricDirectionalWords as [(1, l)])) p
      rw [hderiv.fderiv, ← (hasFDerivAt_caloricAffineKernelWordSum z p hp
        (caloricDirectionalWords as [(1, l)])).fderiv]
      exact fderiv_caloricAffineKernelWordSum_direction z p hp _ a

end QSH
