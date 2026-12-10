import QuantitativeStochasticHomogenization.AppB.W2p

/-!
# Kadlec's inequality `‖∇²u‖_{L²(U)} ≤ ‖Δu‖_{L²(U)}` by approximation

Armstrong–Kuusi–Mourrat, Appendix B, Proposition B.18 (AKM 28572-28586), which cites
Grisvard 3.1.2.1 for convex domains. This is row K3 of the plan for B.18 on convex domains:
for `u ∈ H² ∩ H¹₀(U)` on a smooth convex domain, `∑_{j,k} ‖∂_j ∂_k u‖²_{L²(U)} ≤ ‖Δu‖²_{L²(U)}`.

Filled gap (AKM 28572-28586 cite the result without proof). The route is Grisvard's:
1. for functions smooth up to the boundary and vanishing on it, the identity of row K2
   (`AppB/KadlecIdentity.lean`) gives `∫_U (Δφ)² - abs(∇²φ)² ≥ 0` on a convex domain;
2. such functions approximate every `u ∈ H² ∩ H¹₀(U)` in the second derivatives;
3. the inequality passes to the limit, since the `L²` norm is continuous.

This file proves step 3 (`kadlecHessL2Sq_le_of_tendsto`) and the assembly
(`kadlec_inequality_of_identitySign`). Steps 1 and 2 enter as the hypotheses
`KadlecIdentitySign U` and `HasKadlecApproximation U`.

Notation: `D2 k x j` is `∂_j ∂_k u (x)` (the convention of `IsW2p`), and `smoothHess φ` is this
family for a `C³` function `φ`.
-/

open MeasureTheory Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The two sides of the inequality -/

/-- The squared `L²(U)` norm of the Hessian, `∑_{k,j} ‖∂_j ∂_k u‖²_{L²(U)}`. -/
def kadlecHessL2Sq (U : Set (Vec d)) (D2 : Fin d → Vec d → Vec d) : ℝ≥0∞ :=
  ∑ k : Fin d, ∑ j : Fin d, eLpNorm (fun x => D2 k x j) 2 (volume.restrict U) ^ 2

/-- The squared `L²(U)` norm of the Laplacian, `‖∑_k ∂_k ∂_k u‖²_{L²(U)}`. -/
def kadlecLapL2Sq (U : Set (Vec d)) (D2 : Fin d → Vec d → Vec d) : ℝ≥0∞ :=
  eLpNorm (fun x => ∑ k : Fin d, D2 k x k) 2 (volume.restrict U) ^ 2

/-- The second derivatives of a function, `smoothHess φ k x j = ∂_j ∂_k φ (x)`. -/
def smoothHess (φ : Vec d → ℝ) : Fin d → Vec d → Vec d :=
  fun k x j => coordinateDerivative j (coordinateDerivative k φ) x

/-- The second derivatives of a `C³` function are continuous. -/
theorem continuous_smoothHess {φ : Vec d → ℝ} (hφ : ContDiff ℝ 3 φ) (k j : Fin d) :
    Continuous fun x => smoothHess φ k x j := by
  have h1 : ContDiff ℝ 2 (coordinateDerivative k φ) :=
    (hφ.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const
  show Continuous fun x => fderiv ℝ (coordinateDerivative k φ) x (unitVector j)
  exact (h1.continuous_fderiv (by norm_num)).clm_apply continuous_const

/-! ## Continuity of the `L²` norm -/

/-- If `‖fₙ - g‖_{L²} → 0` and `‖g‖_{L²} < ∞`, then `‖fₙ‖_{L²} → ‖g‖_{L²}`. -/
theorem tendsto_eLpNorm_of_tendsto_eLpNorm_sub_kad {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : ℕ → α → ℝ} {g : α → ℝ} (hgfin : eLpNorm g 2 μ ≠ ∞)
    (h : Tendsto (fun n => eLpNorm (fun x => f n x - g x) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (f n) 2 μ) atTop (𝓝 (eLpNorm g 2 μ)) := by
  have hup : ∀ n, eLpNorm (f n) 2 μ ≤
      eLpNorm g 2 μ + eLpNorm (fun x => f n x - g x) 2 μ := by
    intro n
    have e : f n = g + fun x => f n x - g x := by
      funext x
      simp
    calc eLpNorm (f n) 2 μ = eLpNorm (g + fun x => f n x - g x) 2 μ := by rw [← e]
      _ ≤ _ := eLpNorm_add_le (by norm_num)
  have hlow : ∀ n, eLpNorm g 2 μ ≤
      eLpNorm (f n) 2 μ + eLpNorm (fun x => f n x - g x) 2 μ := by
    intro n
    have e : g = f n + fun x => g x - f n x := by
      funext x
      simp
    have hc : eLpNorm (fun x => g x - f n x) 2 μ = eLpNorm (fun x => f n x - g x) 2 μ :=
      eLpNorm_sub_comm g (f n) 2 μ
    calc eLpNorm g 2 μ = eLpNorm (f n + fun x => g x - f n x) 2 μ := by rw [← e]
      _ ≤ eLpNorm (f n) 2 μ + eLpNorm (fun x => g x - f n x) 2 μ :=
          eLpNorm_add_le (by norm_num)
      _ = _ := by rw [hc]
  have hconst : Tendsto (fun _ : ℕ => eLpNorm g 2 μ) atTop (𝓝 (eLpNorm g 2 μ)) :=
    tendsto_const_nhds
  have h1 : Tendsto (fun n => eLpNorm g 2 μ + eLpNorm (fun x => f n x - g x) 2 μ) atTop
      (𝓝 (eLpNorm g 2 μ)) := by
    simpa using hconst.add h
  have h2 : Tendsto (fun n => eLpNorm g 2 μ - eLpNorm (fun x => f n x - g x) 2 μ) atTop
      (𝓝 (eLpNorm g 2 μ)) := by
    simpa using ENNReal.Tendsto.sub hconst h (Or.inl hgfin)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h2 h1
    (fun n => tsub_le_iff_right.2 (hlow n)) hup

/-- Squares of a convergent sequence in `ℝ≥0∞` converge. -/
theorem tendsto_sq_of_tendsto_kad {a : ℕ → ℝ≥0∞} {b : ℝ≥0∞} (h : Tendsto a atTop (𝓝 b)) :
    Tendsto (fun n => a n ^ 2) atTop (𝓝 (b ^ 2)) :=
  ((ENNReal.continuous_pow 2).tendsto b).comp h

/-- If `Fₙ,ᵢ → Gᵢ` in `L²` for each `i`, then `∑ᵢ Fₙ,ᵢ → ∑ᵢ Gᵢ` in `L²`. -/
theorem tendsto_eLpNorm_sum_sub_kad {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} [Fintype ι] {F : ℕ → ι → α → ℝ} {G : ι → α → ℝ}
    (h : ∀ i, Tendsto (fun n => eLpNorm (fun x => F n i x - G i x) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun x => (∑ i, F n i x) - ∑ i, G i x) 2 μ) atTop (𝓝 0) := by
  have hle : ∀ n, eLpNorm (fun x => (∑ i, F n i x) - ∑ i, G i x) 2 μ ≤
      ∑ i, eLpNorm (fun x => F n i x - G i x) 2 μ := by
    intro n
    have e : (fun x => (∑ i, F n i x) - ∑ i, G i x) = ∑ i, fun x => F n i x - G i x := by
      funext x
      simp [Finset.sum_apply, Finset.sum_sub_distrib]
    rw [e]
    exact eLpNorm_sum_le (by norm_num)
  have hsum : Tendsto (fun n => ∑ i, eLpNorm (fun x => F n i x - G i x) 2 μ) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.univ : Finset ι) fun i _ => h i
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => by simp) hle

/-! ## Passage to the limit (step 3) -/

/-- **Kadlec's inequality passes to `L²` limits of the second derivatives.** If the families
`Φₙ` satisfy `∑_{k,j} ‖Φₙ k · j‖²_{L²(U)} ≤ ‖∑_k Φₙ k · k‖²_{L²(U)}` and `Φₙ k · j → D2 k · j` in
`L²(U)` for all `k, j`, with `D2 k · j ∈ L²(U)`, then `D2` satisfies the same inequality.
Filled gap: step 3 of the route in the module docstring (AKM 28572-28586 cite the result). -/
theorem kadlecHessL2Sq_le_of_tendsto {U : Set (Vec d)} {D2 : Fin d → Vec d → Vec d}
    {Φ : ℕ → Fin d → Vec d → Vec d}
    (hD2 : ∀ k j, MemLp (fun x => D2 k x j) 2 (volume.restrict U))
    (hconv : ∀ k j, Tendsto (fun n => eLpNorm (fun x => Φ n k x j - D2 k x j) 2
      (volume.restrict U)) atTop (𝓝 0))
    (hineq : ∀ n, kadlecHessL2Sq U (Φ n) ≤ kadlecLapL2Sq U (Φ n)) :
    kadlecHessL2Sq U D2 ≤ kadlecLapL2Sq U D2 := by
  have hL : Tendsto (fun n => kadlecHessL2Sq U (Φ n)) atTop (𝓝 (kadlecHessL2Sq U D2)) := by
    unfold kadlecHessL2Sq
    refine tendsto_finsetSum _ fun k _ => tendsto_finsetSum _ fun j _ => ?_
    exact tendsto_sq_of_tendsto_kad (tendsto_eLpNorm_of_tendsto_eLpNorm_sub_kad
      (memLp_iff.mp (hD2 k j)).ne (hconv k j))
  have hΔ : MemLp (fun x => ∑ k : Fin d, D2 k x k) 2 (volume.restrict U) :=
    memLp_finsetSum _ fun k _ => hD2 k k
  have hR : Tendsto (fun n => kadlecLapL2Sq U (Φ n)) atTop (𝓝 (kadlecLapL2Sq U D2)) := by
    unfold kadlecLapL2Sq
    refine tendsto_sq_of_tendsto_kad (tendsto_eLpNorm_of_tendsto_eLpNorm_sub_kad
      (memLp_iff.mp hΔ).ne ?_)
    exact tendsto_eLpNorm_sum_sub_kad (F := fun n k x => Φ n k x k) (G := fun k x => D2 k x k)
      fun k => hconv k k
  exact le_of_tendsto_of_tendsto' hL hR hineq

/-! ## From the integral form of the identity -/

/-- `‖f‖²_{L²} = ∫ f²` for `f ∈ L²`. -/
theorem eLpNorm_two_sq_eq_ofReal_integral_kad {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : MemLp f 2 μ) :
    eLpNorm f 2 μ ^ 2 = ENNReal.ofReal (∫ x, f x ^ 2 ∂μ) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  have h0 : 0 ≤ ∫ x, ‖f x‖ ^ (2 : ℝ≥0∞).toReal ∂μ :=
    integral_nonneg fun x => by positivity
  rw [← ENNReal.ofReal_pow (Real.rpow_nonneg h0 _), ← Real.rpow_natCast,
    ← Real.rpow_mul h0, ENNReal.toReal_ofNat]
  norm_num

/-- The integral form `∫_U ∑_{k,j} (∂_j ∂_k u)² ≤ ∫_U (Δu)²` gives the `eLpNorm` form, for second
derivatives in `L²(U)`. -/
theorem kadlecHessL2Sq_le_of_integral {U : Set (Vec d)} {D2 : Fin d → Vec d → Vec d}
    (hD2 : ∀ k j, MemLp (fun x => D2 k x j) 2 (volume.restrict U))
    (h : ∫ x in U, ∑ k, ∑ j, D2 k x j ^ 2 ≤ ∫ x in U, (∑ k, D2 k x k) ^ 2) :
    kadlecHessL2Sq U D2 ≤ kadlecLapL2Sq U D2 := by
  have hΔ : MemLp (fun x => ∑ k : Fin d, D2 k x k) 2 (volume.restrict U) :=
    memLp_finsetSum _ fun k _ => hD2 k k
  have hint : ∀ k j, Integrable (fun x => D2 k x j ^ 2) (volume.restrict U) :=
    fun k j => (hD2 k j).integrable_sq
  have e : ∑ k : Fin d, ∑ j : Fin d, ENNReal.ofReal (∫ x in U, D2 k x j ^ 2) =
      ENNReal.ofReal (∫ x in U, ∑ k, ∑ j, D2 k x j ^ 2) := by
    rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun j _ => hint k j,
      ENNReal.ofReal_sum_of_nonneg fun k _ =>
        integral_nonneg fun x => Finset.sum_nonneg fun j _ => sq_nonneg _]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_finsetSum _ fun j _ => hint k j,
      ENNReal.ofReal_sum_of_nonneg fun j _ => integral_nonneg fun x => sq_nonneg _]
  unfold kadlecHessL2Sq kadlecLapL2Sq
  simp only [eLpNorm_two_sq_eq_ofReal_integral_kad (hD2 _ _),
    eLpNorm_two_sq_eq_ofReal_integral_kad hΔ]
  rw [e]
  exact ENNReal.ofReal_le_ofReal h

/-! ## The hypotheses of steps 1 and 2, and the assembly -/

/-- The class of row K2: `C³` functions on `ℝ^d` that vanish on `∂U`. -/
def KadlecSmoothClass (U : Set (Vec d)) (φ : Vec d → ℝ) : Prop :=
  ContDiff ℝ 3 φ ∧ ∀ x ∈ frontier U, φ x = 0

/-- Step 1 in integral form (the sign of row K2): for every `φ` in the class of K2 with second
derivatives in `L²(U)`, `∫_U abs(∇²φ)² ≤ ∫_U (Δφ)²`. -/
def KadlecIdentitySign (U : Set (Vec d)) : Prop :=
  ∀ φ : Vec d → ℝ, KadlecSmoothClass U φ →
    (∀ k j, MemLp (fun x => smoothHess φ k x j) 2 (volume.restrict U)) →
    ∫ x in U, ∑ k, ∑ j, smoothHess φ k x j ^ 2 ≤ ∫ x in U, (∑ k, smoothHess φ k x k) ^ 2

/-- Step 2 (density): every `u ∈ H² ∩ H¹₀(U)` is approximated by functions of the class of K2
whose second derivatives are in `L²(U)` and converge to those of `u` in `L²(U)`. -/
def HasKadlecApproximation (U : Set (Vec d)) : Prop :=
  ∀ (u : Vec d → ℝ) (Du : Vec d → Vec d) (D2u : Fin d → Vec d → Vec d),
    IsW01p U 2 u Du → IsW2p U 2 u Du D2u →
    ∃ φ : ℕ → Vec d → ℝ, (∀ n, KadlecSmoothClass U (φ n)) ∧
      (∀ n k j, MemLp (fun x => smoothHess (φ n) k x j) 2 (volume.restrict U)) ∧
      ∀ k j, Tendsto (fun n => eLpNorm (fun x => smoothHess (φ n) k x j - D2u k x j) 2
        (volume.restrict U)) atTop (𝓝 0)

/-- **Kadlec's inequality on `H² ∩ H¹₀(U)`, from steps 1 and 2.** If the sign of the identity
of K2 holds on `U` (`KadlecIdentitySign U`) and `H² ∩ H¹₀(U)` is approximated by the class of K2
(`HasKadlecApproximation U`), then `∑_{k,j} ‖∂_j ∂_k u‖²_{L²(U)} ≤ ‖Δu‖²_{L²(U)}` for every
`u ∈ H² ∩ H¹₀(U)`. Filled gap: AKM 28572-28586 cite Grisvard 3.1.2.1; this is its last step. -/
theorem kadlec_inequality_of_identitySign {U : Set (Vec d)} (hK : KadlecIdentitySign U)
    (hA : HasKadlecApproximation U) {u : Vec d → ℝ} {Du : Vec d → Vec d}
    {D2u : Fin d → Vec d → Vec d} (hu0 : IsW01p U 2 u Du) (hu : IsW2p U 2 u Du D2u) :
    kadlecHessL2Sq U D2u ≤ kadlecLapL2Sq U D2u := by
  obtain ⟨φ, hφ, hφ2, hconv⟩ := hA u Du D2u hu0 hu
  exact kadlecHessL2Sq_le_of_tendsto (fun k j => (hu.2 k).2.1.eval j) hconv
    (fun n => kadlecHessL2Sq_le_of_integral (hφ2 n) (hK (φ n) (hφ n) (hφ2 n)))

end QSH
