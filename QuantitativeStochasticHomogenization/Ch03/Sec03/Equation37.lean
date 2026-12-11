import QuantitativeStochasticHomogenization.Ch03.Sec03.Equation327Statement
import QuantitativeStochasticHomogenization.Ch03.Sec02.HarmonicTaylorBall
import QuantitativeStochasticHomogenization.Ch03.Sec02.Lemma34
import QuantitativeStochasticHomogenization.Ch03.Sec05.HalfBallSmooth
import QuantitativeStochasticHomogenization.Ch11.Sec04.DifferenceEquation
import QuantitativeStochasticHomogenization.Ch11.Sec04.BallTranslation
import PDEFoundation.PDE.HarmonicLinfty

/-!
# (3.7): interior regularity of `ā`-harmonic functions

Armstrong–Kuusi–Mourrat, Section 3.1, (3.6)–(3.7), AKM 5262-5270: for every `k ∈ ℕ` there is
`C(k, d, Λ)` such that every `ā`-harmonic `u` on `B_R` satisfies
`‖∇^k u‖_{L^∞(B_{R/2})} ⩽ C R^{-k} ‖u‖_{L̲²(B_R)}`.

Filled gap (AKM 5263-5266, cited from [53], [79]): the book cites the estimate. The proof here is
the one of the cited sources. By the change of variables `x = M y`, `M Mᵀ = ā`
(`|ξ| ⩽ |Mᵀ ξ| ⩽ Λ^{1/2} |ξ|`, so `|M⁻¹ x| ⩽ |x|` and `|M y| ⩽ Λ^{1/2} |y|`), the function
`y ↦ u(M y + x)` is weakly harmonic on `B_ρ`, `ρ = R / (2 Λ^{1/2})`, for every `x ∈ B_{R/2}`; the
estimate for harmonic functions at the centre of `B_ρ` (`PDE.harmonicPointwise_of_representative`
through `TaylorHarmonic.frob_iteratedFDeriv_le` for `k ⩾ 1`, the mean value bound
`PDE.abs_harmonic_le_pow_mul_sqrt_integralAverage_sq` for `k = 0`, on the representative of
`PDE.exists_harmonicWeylRepresentative`) gives the bound at `x`, with the entries of `M⁻¹`
bounded by `1` and `‖·‖_{L̲²(M B_ρ + x)} ⩽ (Λ^{d/2} 2^d)^{1/2} ‖·‖_{L̲²(B_R)}`.
The smooth representative on `B_R` is `exists_contDiffOn_of_constant`.
-/

open MeasureTheory Filter Set Topology

noncomputable section

namespace QSH

variable {d : ℕ}

namespace Equation37

/-- Translation of an `A`-harmonic function: `x ↦ u(x + z)` is `A`-harmonic in `B_s` when
`|z| + s ⩽ b`. -/
theorem isL2HarmonicOn_comp_add {A : Mat d} {b s : ℝ} {u : Vec d → ℝ}
    (hu : IsL2HarmonicOn A (ball (0 : Vec d) b) u) {z : Vec d} (hz : euclideanNorm z + s ≤ b) :
    IsL2HarmonicOn A (ball (0 : Vec d) s) (fun x => u (x + z)) := by
  obtain ⟨hL2, g, hg, hgrad, hdiv⟩ := hu
  have hV : ∀ x ∈ ball (0 : Vec d) s, x + z ∈ ball (0 : Vec d) b := fun x hx => by
    rw [mem_ball_zero_iff'] at hx ⊢
    linarith [euclideanNorm_add_le' x z]
  have hV' : ∀ x ∈ ball (0 : Vec d) s, (1 : ℝ) • x + z ∈ ball (0 : Vec d) b := fun x hx => by
    rw [one_smul]; exact hV x hx
  have h1 := MemLp.comp_smul_add_restrict (measurableSet_ball' 0 b) (measurableSet_ball' 0 s)
    one_ne_zero z hV' hL2
  have h2 : ∀ i, MemLp (fun x => g ((1 : ℝ) • x + z) i) 2 (volume.restrict (ball 0 s)) := fun i =>
    MemLp.comp_smul_add_restrict (f := fun x => g x i) (measurableSet_ball' 0 b)
      (measurableSet_ball' 0 s) one_ne_zero z hV' (hg i)
  simp only [one_smul] at h1 h2
  exact ⟨h1, fun x => g (x + z), h2,
    hasWeakGradient_comp_add_of_subset (isOpen_ball_vitali 0 b) (isOpen_ball_vitali 0 s) hV hgrad,
    hasWeakDivergence_comp_add_of_subset (isOpen_ball_vitali 0 b) (isOpen_ball_vitali 0 s) hV hdiv⟩

/-- An `A`-harmonic function stays `A`-harmonic after a change on a null set. -/
theorem isL2HarmonicOn_congr_ae {A : Mat d} {U : Set (Vec d)} (hU : IsOpen U) {u v : Vec d → ℝ}
    (hu : IsL2HarmonicOn A U u) (h : ∀ᵐ x ∂(volume.restrict U), v x = u x) :
    IsL2HarmonicOn A U v := by
  obtain ⟨hL2, g, hg, hgrad, hdiv⟩ := hu
  have h' : u =ᵐ[volume.restrict U] v := h.mono fun _ hx => hx.symm
  exact ⟨hL2.ae_eq h', g, hg, hasWeakGradient_congr_ae hU hgrad h' Filter.EventuallyEq.rfl, hdiv⟩

/-- **The centre estimate for harmonic functions** ((3.7) for `ā = Id` at the point `0`, the centre
of the ball; `zero` in the name is this point, not the order `m`): for `u` weakly harmonic in
`B_ρ` and a representative `v` smooth in `B_ρ`, `|∇^m v(0)| ⩽ K ρ^{-m} ‖u‖_{L̲²(B_ρ)}` with
`K(m, d)`. -/
theorem frob_iteratedFDeriv_zero_le (hd : 0 < d) (m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ρ : ℝ, 0 < ρ → ∀ u v : Vec d → ℝ,
      IsL2HarmonicOn 1 (ball (0 : Vec d) ρ) u → ContDiffOn ℝ (⊤ : ℕ∞) v (ball 0 ρ) →
      (∀ᵐ x ∂(volume.restrict (ball (0 : Vec d) ρ)), v x = u x) →
      Real.sqrt (∑ ι : Fin m → Fin d, (iteratedFDeriv ℝ m v 0 (fun l => Pi.single (ι l) 1)) ^ 2) ≤
        K * ρ ^ (-(m : ℤ)) * scalarRms volume (ball 0 ρ) u := by
  have hCW := PDE.harmonicPointwiseConst_pos hd
  refine ⟨2 ^ d + (2 * PDE.harmonicPointwiseConst d * m) ^ m * Real.sqrt (2 ^ d), by positivity,
    fun ρ hρ u v hu hvs hvae => ?_⟩
  have hu' := hu
  obtain ⟨hL2, g, hg, hgrad, hdiv⟩ := hu'
  have hsol := isWeakDivergenceFormSolutionOn_toH1Function hρ hL2 hg hgrad hdiv
  obtain ⟨w, hws, hwh, hwae, -⟩ :=
    PDE.exists_harmonicWeylRepresentative hd hρ (toH1Function hρ hL2 hg hgrad) hsol
  have hwae' : ∀ᵐ x ∂(volume.restrict (ball (0 : Vec d) ρ)), w x = u x := by
    rw [ball_zero_eq_pdeEuclideanBall hρ]; exact hwae
  -- `v = w` on `B_ρ`
  have hvw : EqOn v w (ball (0 : Vec d) ρ) := by
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ (isOpen_ball_vitali 0 ρ) hvs.continuousOn ?_
    · filter_upwards [hvae, hwae'] with x h1 h2
      rw [h1, h2]
    · rw [ball_zero_eq_pdeEuclideanBall hρ]; exact hws.continuousOn
  have h0 : (0 : Vec d) ∈ ball (0 : Vec d) ρ := by
    rw [mem_ball_zero_iff']; simpa [euclideanNorm, euclideanSq, dot] using hρ
  have hev : v =ᶠ[𝓝 (0 : Vec d)] w :=
    Filter.eventuallyEq_of_mem ((isOpen_ball_vitali 0 ρ).mem_nhds h0) hvw
  have hiter : iteratedFDeriv ℝ m v 0 = iteratedFDeriv ℝ m w 0 :=
    (hev.iteratedFDeriv ℝ m).eq_of_nhds
  rw [hiter]
  have hS0 : 0 ≤ scalarRms volume (ball (0 : Vec d) ρ) u := scalarRms_nonneg _ _
  have hzpow : ρ ^ (-(m : ℤ)) = (ρ ^ m)⁻¹ := by rw [zpow_neg, zpow_natCast]
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    have hlhs : Real.sqrt (∑ ι : Fin 0 → Fin d,
        (iteratedFDeriv ℝ 0 w 0 (fun l => Pi.single (ι l) 1)) ^ 2) = |w 0| := by
      simp [iteratedFDeriv_zero_apply, Real.sqrt_sq_eq_abs]
    rw [hlhs]
    have hI : IntegrableOn (fun z => w z ^ 2) (PDE.euclideanBall (0 : Vec d) ρ) := by
      rw [← ball_zero_eq_pdeEuclideanBall hρ]
      exact hL2.integrable_sq.congr (hwae'.mono fun x hx => by simp only [hx])
    have hmv := PDE.abs_harmonic_le_pow_mul_sqrt_integralAverage_sq hd hρ hws hwh hI
      (y := 0) (by
        rw [PDE.mem_euclideanClosedBall_iff_vecEuclideanNorm_le (by positivity), sub_zero]
        have : PDE.vecEuclideanNorm (0 : Vec d) = 0 := by
          change Real.sqrt (euclideanSq (0 : Vec d)) = 0
          simp [euclideanSq, dot]
        rw [this]; positivity)
    rw [← scalarRms_ball_eq_sqrt_integralAverage hρ, scalarRms_congr_ae hwae'] at hmv
    refine hmv.trans ?_
    simp only [Nat.cast_zero, neg_zero, zpow_zero, mul_one]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hS0
  · have hfrob := TaylorHarmonic.frob_iteratedFDeriv_le hρ hd hu hws hwh
      hwae'
      (z := 0) (by simp [euclideanNorm, euclideanSq, dot]; positivity) m hm
    have hosc : scalarRms volume (ball 0 ρ) (fun x => u x - ⨍ y in ball 0 ρ, u y) ≤
        scalarRms volume (ball 0 ρ) u := by
      have h := scalarRms_sub_setAverage_le_sub_const (volume_ball_ne_top' 0 ρ) hL2 0
      simpa only [sub_zero] using h
    refine hfrob.trans ?_
    have e : (PDE.harmonicPointwiseConst d * m / (ρ / 2)) ^ m =
        (2 * PDE.harmonicPointwiseConst d * m) ^ m * (ρ ^ m)⁻¹ := by
      rw [← div_eq_mul_inv, ← div_pow]; congr 1; field_simp
    rw [e, hzpow]
    calc (2 * PDE.harmonicPointwiseConst d * m) ^ m * (ρ ^ m)⁻¹ *
          (Real.sqrt (2 ^ d) * scalarRms volume (ball 0 ρ) (fun x => u x - ⨍ y in ball 0 ρ, u y))
        ≤ (2 * PDE.harmonicPointwiseConst d * m) ^ m * (ρ ^ m)⁻¹ *
          (Real.sqrt (2 ^ d) * scalarRms volume (ball 0 ρ) u) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hosc (Real.sqrt_nonneg _))
            (by positivity)
      _ = (2 * PDE.harmonicPointwiseConst d * m) ^ m * Real.sqrt (2 ^ d) * (ρ ^ m)⁻¹ *
          scalarRms volume (ball 0 ρ) u := by ring
      _ ≤ (2 ^ d + (2 * PDE.harmonicPointwiseConst d * m) ^ m * Real.sqrt (2 ^ d)) * (ρ ^ m)⁻¹ *
          scalarRms volume (ball 0 ρ) u := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) hS0
          exact le_add_of_nonneg_left (by positivity)

/-- The derivatives of `f ∘ N` in the coordinate directions, for a matrix `N` with entries
bounded by `1`: `|∇^k (f ∘ N)(x)| ⩽ d^k d^k |∇^k f(N x)|`. -/
theorem frob_iteratedFDeriv_comp_mulVec_le (hd : 0 < d) {N : Mat d} (hN : N.det ≠ 0)
    (hNe : ∀ a b, |N a b| ≤ 1) (f : Vec d → ℝ) (k : ℕ) (x : Vec d) :
    Real.sqrt (∑ ι : Fin k → Fin d,
        (iteratedFDeriv ℝ k (fun y => f (N.mulVec y)) x (fun l => Pi.single (ι l) 1)) ^ 2) ≤
      (d : ℝ) ^ k * ((d : ℝ) ^ k * Real.sqrt (∑ ι : Fin k → Fin d,
        (iteratedFDeriv ℝ k f (N.mulVec x) (fun l => Pi.single (ι l) 1)) ^ 2)) := by
  classical
  set G := matrixCLE N hN with hG
  have hxU : x ∈ G ⁻¹' (Set.univ : Set (Vec d)) := Set.mem_univ _
  have hcomp := G.iteratedFDerivWithin_comp_right f isOpen_univ.uniqueDiffOn (x := x) hxU k
  simp only [Set.preimage_univ, iteratedFDerivWithin_univ] at hcomp
  have hfun : (f ∘ G) = fun y => f (N.mulVec y) := by
    funext y; simp [hG, matrixCLE_apply]
  rw [hfun] at hcomp
  have hcol : ∀ m : Fin d, G (Pi.single m 1) = ∑ r, N r m • (Pi.single r 1 : Vec d) := by
    intro m
    funext a
    simp [hG, matrixCLE_apply, Matrix.mulVec, dotProduct, Pi.single_apply, Finset.sum_apply]
  have hGx : G x = N.mulVec x := by simp [hG, matrixCLE_apply]
  set F := Real.sqrt (∑ ι : Fin k → Fin d,
    (iteratedFDeriv ℝ k f (N.mulVec x) (fun l => Pi.single (ι l) 1)) ^ 2) with hF
  have hF0 : 0 ≤ F := Real.sqrt_nonneg _
  have hentry : ∀ ρ : Fin k → Fin d,
      |iteratedFDeriv ℝ k f (N.mulVec x) (fun l => Pi.single (ρ l) 1)| ≤ F := fun ρ =>
    Real.abs_le_sqrt (Finset.single_le_sum
      (f := fun ι : Fin k → Fin d =>
        (iteratedFDeriv ℝ k f (N.mulVec x) (fun l => Pi.single (ι l) 1)) ^ 2)
      (fun ι _ => sq_nonneg _) (Finset.mem_univ ρ))
  have hT : ∀ ι : Fin k → Fin d,
      |iteratedFDeriv ℝ k (fun y => f (N.mulVec y)) x (fun l => Pi.single (ι l) 1)| ≤
        (d : ℝ) ^ k * F := by
    intro ι
    rw [hcomp, ContinuousMultilinearMap.compContinuousLinearMap_apply]
    simp only [ContinuousLinearEquiv.coe_coe, hcol]
    rw [ContinuousMultilinearMap.map_sum, hGx]
    calc |∑ r : Fin k → Fin d, (iteratedFDeriv ℝ k f (N.mulVec x))
            (fun l => N (r l) (ι l) • (Pi.single (r l) 1 : Vec d))|
        ≤ ∑ r : Fin k → Fin d, |(iteratedFDeriv ℝ k f (N.mulVec x))
            (fun l => N (r l) (ι l) • (Pi.single (r l) 1 : Vec d))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r : Fin k → Fin d, F := by
          refine Finset.sum_le_sum fun r _ => ?_
          rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul, abs_mul]
          have hprod : |∏ l, N (r l) (ι l)| ≤ 1 := by
            rw [Finset.abs_prod]
            exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun l _ => hNe _ _
          calc |∏ l, N (r l) (ι l)| *
                |iteratedFDeriv ℝ k f (N.mulVec x) (fun l => Pi.single (r l) 1)|
              ≤ 1 * F := mul_le_mul hprod (hentry r) (abs_nonneg _) zero_le_one
            _ = F := one_mul F
      _ = (d : ℝ) ^ k * F := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
  have hdk : (1 : ℝ) ≤ (d : ℝ) ^ k := one_le_pow₀ (by exact_mod_cast hd)
  rw [Real.sqrt_le_left (by positivity)]
  calc ∑ ι : Fin k → Fin d,
        (iteratedFDeriv ℝ k (fun y => f (N.mulVec y)) x (fun l => Pi.single (ι l) 1)) ^ 2
      ≤ ∑ _ι : Fin k → Fin d, ((d : ℝ) ^ k * F) ^ 2 :=
        Finset.sum_le_sum fun ι _ => by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hT ι) 2
    _ = (d : ℝ) ^ k * ((d : ℝ) ^ k * F) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring
    _ ≤ ((d : ℝ) ^ k * ((d : ℝ) ^ k * F)) ^ 2 := by
        have h1 : (d : ℝ) ^ k ≤ ((d : ℝ) ^ k) ^ 2 := by nlinarith
        calc (d : ℝ) ^ k * ((d : ℝ) ^ k * F) ^ 2 ≤ ((d : ℝ) ^ k) ^ 2 * ((d : ℝ) ^ k * F) ^ 2 :=
              mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
          _ = ((d : ℝ) ^ k * ((d : ℝ) ^ k * F)) ^ 2 := by ring

section Geometry

variable {M : Mat d} (hdet : M.det ≠ 0) {Λ : ℝ} (hΛ : 0 < Λ)
  (hA : HomogenizedMatrixBounds (M * M.transpose) Λ)
  (hsym : (M * M.transpose).transpose = M * M.transpose)
include hdet hΛ hA hsym

/-- For `x ∈ B_{R/2}` and `ρ = R / (2 Λ^{1/2})`: `M B_ρ + x ⊆ B_R`. -/
theorem mulVec_add_mem_ball {R : ℝ} (hR : 0 < R) {x : Vec d}
    (hx : x ∈ ball (0 : Vec d) (R / 2)) {z : Vec d}
    (hz : z ∈ ball (0 : Vec d) (R / (2 * Real.sqrt Λ))) :
    M.mulVec z + x ∈ ball (0 : Vec d) R := by
  have hκ : 0 < Real.sqrt Λ := Real.sqrt_pos.2 hΛ
  have h1 := matrixEllipsoid_subset_ball_sqrt hdet hΛ hA hsym (R / (2 * Real.sqrt Λ))
    (⟨z, hz, rfl⟩ : Matrix.toLin' M z ∈ matrixEllipsoid M (R / (2 * Real.sqrt Λ)))
  rw [Matrix.toLin'_apply, mem_ball_zero_iff',
    show Real.sqrt Λ * (R / (2 * Real.sqrt Λ)) = R / 2 by field_simp] at h1
  rw [mem_ball_zero_iff'] at hx ⊢
  linarith [euclideanNorm_add_le' (M.mulVec z) x]

/-- The change of variables `x' = M y + x`: an `M Mᵀ`-harmonic function on `B_R` gives a harmonic
function on `B_ρ`, `ρ = R / (2 Λ^{1/2})`, for `x ∈ B_{R/2}`. -/
theorem isL2HarmonicOn_comp_affine {R : ℝ} (hR : 0 < R) {x : Vec d}
    (hx : x ∈ ball (0 : Vec d) (R / 2)) {u : Vec d → ℝ}
    (hu : IsL2HarmonicOn (M * M.transpose) (ball (0 : Vec d) R) u) :
    IsL2HarmonicOn 1 (ball (0 : Vec d) (R / (2 * Real.sqrt Λ))) (fun z => u (M.mulVec z + x)) := by
  have hκ : 0 < Real.sqrt Λ := Real.sqrt_pos.2 hΛ
  have hx' : euclideanNorm x + R / 2 ≤ R := by
    rw [mem_ball_zero_iff'] at hx; linarith
  have hux := isL2HarmonicOn_comp_add hu hx'
  have hsub := matrixEllipsoid_subset_ball_sqrt hdet hΛ hA hsym (R / (2 * Real.sqrt Λ))
  rw [show Real.sqrt Λ * (R / (2 * Real.sqrt Λ)) = R / 2 by field_simp] at hsub
  exact (hux.mono hsub).comp_matrixEllipsoid hdet

/-- The `L̲²` norm after the change of variables: for `x ∈ B_{R/2}` and `ρ = R / (2 Λ^{1/2})`,
`‖f(M · + x)‖_{L̲²(B_ρ)} ⩽ (Λ^{d/2})^{1/2} (2^d)^{1/2} ‖f‖_{L̲²(B_R)}`. -/
theorem scalarRms_comp_affine_le {R : ℝ} (hR : 0 < R) {x : Vec d}
    (hx : x ∈ ball (0 : Vec d) (R / 2)) {f : Vec d → ℝ}
    (hf : MemLp f 2 (volume.restrict (ball (0 : Vec d) R))) :
    scalarRms volume (ball (0 : Vec d) (R / (2 * Real.sqrt Λ))) (fun z => f (M.mulVec z + x)) ≤
      Real.sqrt (Real.sqrt Λ ^ d) * (Real.sqrt (2 ^ d) * scalarRms volume (ball 0 R) f) := by
  have hκ : 0 < Real.sqrt Λ := Real.sqrt_pos.2 hΛ
  set ρ := R / (2 * Real.sqrt Λ) with hρdef
  have hρ : 0 < ρ := by positivity
  have hκρ : Real.sqrt Λ * ρ = R / 2 := by rw [hρdef]; field_simp
  have hsub := matrixEllipsoid_subset_ball_sqrt hdet hΛ hA hsym ρ
  rw [hκρ] at hsub
  have hxs : ball x (R / 2) ⊆ ball (0 : Vec d) R := by
    intro y hy
    have hy' : euclideanNorm (y - x) < R / 2 := hy
    rw [mem_ball_zero_iff'] at hx ⊢
    have := euclideanNorm_add_le' (y - x) x
    rw [sub_add_cancel] at this
    linarith
  -- the translated function
  have hfx : MemLp (fun y => f (y + x)) 2 (volume.restrict (ball (0 : Vec d) (R / 2))) := by
    have hV : ∀ y ∈ ball (0 : Vec d) (R / 2), (1 : ℝ) • y + x ∈ ball (0 : Vec d) R :=
      fun y hy => by
        rw [one_smul]
        refine hxs ?_
        show euclideanNorm (y + x - x) < R / 2
        rw [add_sub_cancel_right]; exact mem_ball_zero_iff'.1 hy
    have h := MemLp.comp_smul_add_restrict (measurableSet_ball' 0 R)
      (measurableSet_ball' 0 (R / 2)) one_ne_zero x hV hf
    simpa only [one_smul] using h
  have h1 : scalarRms volume (ball (0 : Vec d) ρ) (fun z => f (M.mulVec z + x)) =
      scalarRms volume (matrixEllipsoid M ρ) (fun y => f (y + x)) :=
    (scalarRms_matrixEllipsoid_eq hdet ρ (fun y => f (y + x))).symm
  have hE0 : volume (matrixEllipsoid M ρ) ≠ 0 := fun h0 =>
    volume_ball_ne_zero' 0 hρ (measure_mono_null (ball_subset_matrixEllipsoid hdet hA ρ) h0)
  have hvol1 : volume.real (ball (0 : Vec d) (R / 2)) ≤
      Real.sqrt Λ ^ d * volume.real (matrixEllipsoid M ρ) := by
    rw [← hκρ, volume_real_ball_mul hκ]
    exact mul_le_mul_of_nonneg_left (measureReal_mono (ball_subset_matrixEllipsoid hdet hA ρ)
      (volume_matrixEllipsoid_lt_top M ρ).ne) (by positivity)
  have h2 := scalarRms_le_sqrt_mul_of_subset hsub hE0 (volume_ball_ne_top' 0 (R / 2)) hvol1
    (by positivity) hfx.integrable_sq
  have h3 : scalarRms volume (ball (0 : Vec d) (R / 2)) (fun y => f (y + x)) =
      scalarRms volume (ball x (R / 2)) f := (scalarRms_ball_translate x (R / 2) f).symm
  have hvol2 : volume.real (ball (0 : Vec d) R) ≤ 2 ^ d * volume.real (ball x (R / 2)) := by
    rw [volume_real_ball_eq_mul 0 hR, volume_real_ball_eq_mul x (by positivity), div_pow]
    field_simp
    rfl
  have hx0 : volume (ball x (R / 2)) ≠ 0 := by
    exact volume_ball_ne_zero' x (by positivity)
  have h4 := scalarRms_le_sqrt_mul_of_subset hxs hx0 (volume_ball_ne_top' 0 R) hvol2
    (by positivity) hf.integrable_sq
  rw [h1]
  refine h2.trans ?_
  rw [h3]
  exact mul_le_mul_of_nonneg_left h4 (Real.sqrt_nonneg _)

end Geometry

/-- `|M⁻¹_{ab}| ⩽ 1` when `M Mᵀ ⩾ Id`. -/
theorem abs_inv_entry_le_one {M : Mat d} {Λ : ℝ}
    (hA : HomogenizedMatrixBounds (M * M.transpose) Λ) (a b : Fin d) : |M⁻¹ a b| ≤ 1 := by
  have h1 := (dot_inv_mulVec_nonneg_le (fun ξ => (hA ξ).1) (unitVector b)).2
  rw [← euclideanSq_inv_mulVec_eq] at h1
  have h2 : euclideanNorm (M⁻¹.mulVec (unitVector b)) ≤ 1 := by
    rw [← euclideanNorm_unitVector b]
    exact Real.sqrt_le_sqrt h1
  have e : M⁻¹.mulVec (unitVector b) a = M⁻¹ a b := by
    simp [Matrix.mulVec, dotProduct, unitVector, Pi.single_apply]
  rw [← e]
  exact (abs_apply_le_euclideanNorm _ a).trans h2

end Equation37

open Equation37 in
/-- **(3.7)** (AKM 5262-5270): for `ā` symmetric with `Id ⩽ ā ⩽ Λ Id` and every `k`, there is
`C(k, d, Λ)` such that every `ā`-harmonic `u` on `B_R` has a smooth representative `v` on `B_R`
with `|∇^k v(x)| ⩽ C R^{-k} ‖u‖_{L̲²(B_R)}` for every `x ∈ B_{R/2}`.

Filled gap (AKM 5263-5266, cited from [53], [79]): the estimate for the Laplacian
(`PDE.harmonicPointwise_of_representative`, `PDE.exists_harmonicWeylRepresentative`) at the centre
of the ball `B_{R/(2Λ^{1/2})}` after the change of variables `x' = M y + x`, `M Mᵀ = ā`, for
every `x ∈ B_{R/2}`. -/
theorem equation_3_7 (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A : Mat d, A.transpose = A → HomogenizedMatrixBounds A Λ →
      ∀ R : ℝ, 0 < R → ∀ u : Vec d → ℝ, IsL2HarmonicOn A (ball 0 R) u →
        ∃ v : Vec d → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) v (ball 0 R) ∧
          (∀ᵐ x ∂(volume.restrict (ball (0 : Vec d) R)), v x = u x) ∧
          ∀ x ∈ ball (0 : Vec d) (R / 2),
            Real.sqrt (∑ ι : Fin k → Fin d,
                (iteratedFDeriv ℝ k v x (fun l => Pi.single (ι l) 1)) ^ 2) ≤
              C * R ^ (-(k : ℤ)) * scalarRms volume (ball 0 R) u := by
  have hd0 : 0 < d := by omega
  have hΛ0 : 0 < Λ := by linarith
  have hκ : 0 < Real.sqrt Λ := Real.sqrt_pos.2 hΛ0
  obtain ⟨K, hK0, hK⟩ := frob_iteratedFDeriv_zero_le hd0 k
  set κ := Real.sqrt Λ with hκdef
  refine ⟨(d : ℝ) ^ k * ((d : ℝ) ^ k * (K * (2 * κ) ^ k *
    (Real.sqrt (κ ^ d) * Real.sqrt (2 ^ d)))), by positivity,
    fun A hAt hA R hR u hu => ?_⟩
  obtain ⟨M, hdet, hMM⟩ := exists_mul_transpose_eq hAt hA
  have hA' : HomogenizedMatrixBounds (M * M.transpose) Λ := hMM ▸ hA
  have hsym : (M * M.transpose).transpose = M * M.transpose := by rw [hMM]; exact hAt
  -- the smooth representative
  obtain ⟨hL2, g, hg, hw, hdiv⟩ := hu
  obtain ⟨v, hvs, hvae⟩ := exists_contDiffOn_of_constant hd0 hAt (fun ξ => (hA ξ).1)
    (isOpen_ball_vitali 0 R) hL2 hg hw hdiv
  have hvh : IsL2HarmonicOn (M * M.transpose) (ball (0 : Vec d) R) v := by
    rw [hMM]; exact isL2HarmonicOn_congr_ae (isOpen_ball_vitali 0 R) ⟨hL2, g, hg, hw, hdiv⟩ hvae
  refine ⟨v, hvs, hvae, fun x hx => ?_⟩
  set ρ := R / (2 * κ) with hρdef
  have hρ : 0 < ρ := by positivity
  set N : Mat d := M⁻¹ with hNdef
  have hMN : ∀ w, M.mulVec (N.mulVec w) = w := fun w => by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.2 hdet),
      Matrix.one_mulVec]
  have hNdet : N.det ≠ 0 := (Matrix.isUnit_nonsing_inv_det M (isUnit_iff_ne_zero.2 hdet)).ne_zero
  -- `v = f ∘ N` with `f = v ∘ M`, and `f (· + N x) = v (M · + x)`
  set vt : Vec d → ℝ := fun z => v (M.mulVec z + x) with hvtdef
  have hvtf : vt = fun z => (fun w => v (M.mulVec w)) (z + N.mulVec x) := by
    funext z; simp only [hvtdef, Matrix.mulVec_add, hMN]
  have hit : iteratedFDeriv ℝ k vt 0 =
      iteratedFDeriv ℝ k (fun w => v (M.mulVec w)) (N.mulVec x) := by
    have h := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := fun w => v (M.mulVec w)) k
      (N.mulVec x)
    rw [hvtf]
    exact (h 0).trans (by rw [zero_add])
  have h1 : Real.sqrt (∑ ι : Fin k → Fin d,
        (iteratedFDeriv ℝ k v x (fun l => Pi.single (ι l) 1)) ^ 2) ≤
      (d : ℝ) ^ k * ((d : ℝ) ^ k * Real.sqrt (∑ ι : Fin k → Fin d,
        (iteratedFDeriv ℝ k vt 0 (fun l => Pi.single (ι l) 1)) ^ 2)) := by
    have h := frob_iteratedFDeriv_comp_mulVec_le hd0 hNdet (abs_inv_entry_le_one hA')
      (fun w => v (M.mulVec w)) k x
    rw [hit]
    calc _ = Real.sqrt (∑ ι : Fin k → Fin d, (iteratedFDeriv ℝ k
          (fun y => v (M.mulVec (N.mulVec y))) x (fun l => Pi.single (ι l) 1)) ^ 2) := by
          simp only [hMN]
      _ ≤ _ := h
  -- the centre estimate for `vt`
  have hvth : IsL2HarmonicOn 1 (ball (0 : Vec d) ρ) vt :=
    isL2HarmonicOn_comp_affine hdet hΛ0 hA' hsym hR hx hvh
  have hvts : ContDiffOn ℝ (⊤ : ℕ∞) vt (ball 0 ρ) :=
    hvs.comp ((Matrix.toLin' M).toContinuousLinearMap.contDiff.add contDiff_const).contDiffOn
      fun z hz => by
        simpa using mulVec_add_mem_ball hdet hΛ0 hA' hsym hR hx hz
  have h2 := hK ρ hρ vt vt hvth hvts (Eventually.of_forall fun _ => rfl)
  have h3 := scalarRms_comp_affine_le hdet hΛ0 hA' hsym hR hx hvh.1
  rw [scalarRms_congr_ae hvae] at h3
  have hρk : ρ ^ (-(k : ℤ)) = (2 * κ) ^ k * R ^ (-(k : ℤ)) := by
    rw [hρdef, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, div_pow]
    field_simp
  rw [hρk] at h2
  have hRk : 0 ≤ R ^ (-(k : ℤ)) := zpow_nonneg hR.le _
  have hP : 0 ≤ (d : ℝ) ^ k * ((d : ℝ) ^ k * (K * ((2 * κ) ^ k * R ^ (-(k : ℤ))))) := by
    positivity
  calc _ ≤ _ := h1
    _ ≤ (d : ℝ) ^ k * ((d : ℝ) ^ k * (K * ((2 * κ) ^ k * R ^ (-(k : ℤ))) *
          scalarRms volume (ball 0 ρ) vt)) := by gcongr
    _ = (d : ℝ) ^ k * ((d : ℝ) ^ k * (K * ((2 * κ) ^ k * R ^ (-(k : ℤ))))) *
          scalarRms volume (ball 0 ρ) vt := by ring
    _ ≤ (d : ℝ) ^ k * ((d : ℝ) ^ k * (K * ((2 * κ) ^ k * R ^ (-(k : ℤ))))) *
          (Real.sqrt (κ ^ d) * (Real.sqrt (2 ^ d) * scalarRms volume (ball 0 R) u)) :=
        mul_le_mul_of_nonneg_left h3 hP
    _ = _ := by ring

/-- **(3.7) holds** in the book's setting. -/
theorem equation37Statement_holds : Equation37Statement d :=
  fun hd _ hΛ k => equation_3_7 hd hΛ k

end QSH
