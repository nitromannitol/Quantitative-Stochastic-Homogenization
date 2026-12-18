import QuantitativeStochasticHomogenization.Ch06.Sec01.CorrectorFluxGaussianAverage
import QuantitativeStochasticHomogenization.Ch06.Sec01.StochasticHeatHessianBound
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorDivergenceProof
import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatHessianSmoothL2
import QuantitativeStochasticHomogenization.AppC.NegativeSobolevPairing
import QuantitativeStochasticHomogenization.Ch03.Sec03.ScalarRmsCalculus
import QuantitativeStochasticHomogenization.Ch03.Sec04.HeatKernelConvolution
import QuantitativeStochasticHomogenization.Ch01.Sec05.TwoScaleDeviationBound
import QuantitativeStochasticHomogenization.AppD.HeatSmoothing
import QuantitativeStochasticHomogenization.Ch05.Sec04.NegativeSobolevCorrectorAt
import QuantitativeStochasticHomogenization.Ch06.Sec01.StochasticSeries
import QuantitativeStochasticHomogenization.Ch06.Sec01.GaussianTestPairing
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorPrinted

/-!
# Heat Hessian decay for the actual corrector flux

Armstrong–Kuusi–Mourrat, Lemma 6.1, (6.11) (p. 246): "According to Theorem 4.24, for
each `x ∈ ℝ^d`, `t > 0` and `i, j`, `|∫ g_{e,i}(y) ∇∂_{x_j}Φ(t, y − x) dy| ≤ O_s(C t^{−1−d/4}) ∧
O_{2+δ}(C t^{−1−1/4})`". The print only cites Theorem 4.24; the steps from (4.126) to (6.11) are
a filled gap, one for both branches, from a rate `O_q(C ε^β)` of (4.126) in the normalized
`H^{−m}(B_1)` norm (`NegativeSobolevCorrectorRate`):

1. the rescaling `ε = t^{−1/2}` (`heatHessianConv_eq_rescale`): the pairing is `ε²` times the
   pairing of `g(ε⁻¹ ·)` with `Ψ(εx − ·)`, `Ψ = ∂_j∂_iΦ(1, ·)`;
2. one lattice shift by stationarity (`exists_latticeShift_euclideanNorm_sub_le`), after which
   the centre has norm at most `√d`, and the partition of `Ψ` into pieces supported in the balls
   `B_{4(k+1)}`, whose `H^m` norms in the unit variable decay faster than any power of `k`
   (`exists_integerSobolevTestNorm_ringPiece_heatHessian_le`);
3. each piece paired through the definition (0.29) of the `H^{−m}(B_1)` norm
   (`ofReal_abs_setAverage_mul_le_negativeIntegerSobolevNorm`), which the rate bounds at the
   scale `ε / (4(k+1)) < 1/2`, applied to the slope `e/2`
   (`abs_integral_ringPiece_le_of_negativeIntegerSobolevNorm`);
4. the sum over the pieces by Lemma A.4 (`osBound_tsum_of_summable_scale`).

`exists_corrector_flux_heatHessian_bound_of_rate` is the resulting bound `O_q(C t^{−1−β/2})` for
all `t ≥ 1`. The `O_s` branch, `exists_corrector_flux_heatHessian_bound_of_one_le'`, is its case
`α = m = d > d/2`, `p = 2`, as printed (`negativeSobolevCorrectorAt_holds`, `β = d/2`);
`exists_corrector_flux_heatHessian_bound` is the case `t ≥ 2` of that. The `O_{2+δ}` branch is in
`CorrectorFluxStrongHeatHessian.lean`.
-/

open MeasureTheory Filter

noncomputable section

namespace QSH

section NegativeSobolevDuality

variable {d : ℕ}

/-- Iterated coordinate derivatives of a smooth function are smooth. -/
private theorem contDiff_foldr_coordinateDerivative (L : List (Fin d)) {ψ : Vec d → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) : ContDiff ℝ (⊤ : ℕ∞) (L.foldr coordinateDerivative ψ) := by
  induction L with
  | nil => simpa using hψ
  | cons i L ih => simpa only [List.foldr_cons] using contDiff_coordinateDerivative_top ih i

/-- Iterated coordinate derivatives commute with multiplication by a constant. -/
private theorem foldr_coordinateDerivative_const_mul (L : List (Fin d)) {ψ : Vec d → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (c : ℝ) :
    L.foldr coordinateDerivative (fun x => c * ψ x) =
      fun x => c * L.foldr coordinateDerivative ψ x := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    simp only [List.foldr_cons]
    rw [ih]
    exact coordinateDerivative_const_mul (contDiff_foldr_coordinateDerivative L hψ) c i

/-- The normalized `H^m(U)` norm (0.26) is positively homogeneous. -/
private theorem integerSobolevTestNorm_const_mul (m : ℕ) (U : Set (Vec d)) {ψ : Vec d → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) {c : ℝ} (hc : 0 ≤ c) :
    integerSobolevTestNorm m U (fun x => c * ψ x) = c * integerSobolevTestNorm m U ψ := by
  simp only [integerSobolevTestNorm, multiIndexDerivative,
    foldr_coordinateDerivative_const_mul _ hψ c, scalarRms_const_mul, abs_of_nonneg hc,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  split_ifs <;> ring

/-- **The defining bound of the normalized `H^{-m}(U)` norm (0.29)** for a test function of any
size: `|⨍_U f ψ| ≤ ‖f‖_{H̲^{-m}(U)} N` whenever `ψ` is a test function in `U` with
`‖ψ‖_{H̲^m(U)} ≤ N`, `N > 0` (the supremum in (0.29) is over tests with norm at most one). -/
theorem ofReal_abs_setAverage_mul_le_negativeIntegerSobolevNorm (m : ℕ) {U : Set (Vec d)}
    (f : Vec d → ℝ) {ψ : Vec d → ℝ} (hψ : IsSpatialTest U ψ) {N : ℝ} (hN : 0 < N)
    (hψN : integerSobolevTestNorm m U ψ ≤ N) :
    ENNReal.ofReal |⨍ x in U, f x * ψ x ∂volume| ≤
      negativeIntegerSobolevNorm m U f * ENNReal.ofReal N := by
  have hNi : 0 ≤ N⁻¹ := inv_nonneg.mpr hN.le
  have htest : IsSpatialTest U (fun x => N⁻¹ * ψ x) ∧
      integerSobolevTestNorm m U (fun x => N⁻¹ * ψ x) ≤ 1 := by
    refine ⟨isSpatialTest_const_mul hψ _, ?_⟩
    rw [integerSobolevTestNorm_const_mul m U hψ.1 hNi]
    calc N⁻¹ * integerSobolevTestNorm m U ψ ≤ N⁻¹ * N := mul_le_mul_of_nonneg_left hψN hNi
      _ = 1 := inv_mul_cancel₀ hN.ne'
  have hle := le_iSup (fun ψ' : {ψ' : Vec d → ℝ //
      IsSpatialTest U ψ' ∧ integerSobolevTestNorm m U ψ' ≤ 1} =>
        ENNReal.ofReal |⨍ x in U, f x * ψ'.1 x ∂volume|) ⟨_, htest⟩
  have hav : (⨍ x in U, f x * (N⁻¹ * ψ x) ∂volume) = N⁻¹ * ⨍ x in U, f x * ψ x ∂volume := by
    have e : (fun x => f x * (N⁻¹ * ψ x)) = fun x => N⁻¹ * (f x * ψ x) :=
      funext fun x => by ring
    rw [e, setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, integral_const_mul]
    ring
  have h1 : ENNReal.ofReal (N⁻¹ * |⨍ x in U, f x * ψ x ∂volume|) ≤
      negativeIntegerSobolevNorm m U f := by
    have := hle
    simp only [hav, abs_mul, abs_of_nonneg hNi] at this
    exact this
  calc ENNReal.ofReal |⨍ x in U, f x * ψ x ∂volume|
      = ENNReal.ofReal (N⁻¹ * |⨍ x in U, f x * ψ x ∂volume|) * ENNReal.ofReal N := by
        rw [← ENNReal.ofReal_mul (mul_nonneg hNi (abs_nonneg _))]
        congr 1
        field_simp
    _ ≤ negativeIntegerSobolevNorm m U f * ENNReal.ofReal N := by gcongr

end NegativeSobolevDuality

section HeatHessianScaling

variable {d : ℕ}

/-- **Parabolic scaling of the heat Hessian** (step 1 of (6.11), the rescaling `ε = t^{-1/2}`):
`∂_j∂_iΦ(t, y) = t^{-d/2} t^{-1} (∂_j∂_iΦ)(1, t^{-1/2} y)`, written with `√t`. -/
theorem coordinateDerivative_heatKernel_rescale {t : ℝ} (ht : 0 < t) (i j : Fin d) (y : Vec d) :
    coordinateDerivative j (coordinateDerivative i (euclideanHeatKernel t)) y =
      (Real.sqrt t ^ d)⁻¹ * (Real.sqrt t)⁻¹ ^ 2 *
        coordinateDerivative j (coordinateDerivative i (euclideanHeatKernel 1))
          ((Real.sqrt t)⁻¹ • y) := by
  set s := Real.sqrt t with hsdef
  have hs : 0 < s := Real.sqrt_pos.2 ht
  have h0 : euclideanHeatKernel (d := d) t =
      fun y => (s ^ d)⁻¹ * euclideanHeatKernel 1 (s⁻¹ • y) := by
    funext y
    rw [hsdef, ← euclideanHeatKernel_sqrt_smul ht, ← hsdef, smul_inv_smul₀ hs.ne']
  have hΦ : ContDiff ℝ (⊤ : ℕ∞) (euclideanHeatKernel (d := d) 1) :=
    contDiff_euclideanHeatKernel 1
  have h1 : coordinateDerivative i (euclideanHeatKernel (d := d) t) =
      fun y => ((s ^ d)⁻¹ * s⁻¹) * coordinateDerivative i (euclideanHeatKernel 1) (s⁻¹ • y) := by
    funext y
    rw [h0, TwoScale.coordinateDerivative_const_mul_comp_smul (hΦ.differentiable (by simp))]
    ring
  rw [h1, TwoScale.coordinateDerivative_const_mul_comp_smul
    ((contDiff_coordinateDerivative_top hΦ i).differentiable (by simp))]
  ring

/-- **The rescaled pairing** (step 1 of (6.11)): with `ε = t^{-1/2}` and `Ψ = ∂_j∂_iΦ(1, ·)`,
`∫ ∂_j∂_iΦ(t, x - y) f(y) dy = ε² ∫ Ψ(εx - z) f(ε⁻¹z) dz`. -/
theorem heatHessianConv_eq_rescale {t : ℝ} (ht : 0 < t) (i j : Fin d) (f : Vec d → ℝ)
    (x : Vec d) :
    heatHessianConv t i j f x =
      (Real.sqrt t)⁻¹ ^ 2 * ∫ z, coordinateDerivative j
        (coordinateDerivative i (euclideanHeatKernel 1)) ((Real.sqrt t)⁻¹ • x - z) *
          f (Real.sqrt t • z) := by
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hsd : 0 < Real.sqrt t ^ d := pow_pos hs d
  unfold heatHessianConv
  have h1 := Measure.integral_comp_smul (volume : Measure (Vec d))
    (fun y => coordinateDerivative j (coordinateDerivative i (euclideanHeatKernel t)) (x - y) *
      f y) (Real.sqrt t)
  rw [Module.finrank_fin_fun, smul_eq_mul, abs_of_pos (inv_pos.mpr hsd)] at h1
  have h2 : (∫ y, coordinateDerivative j (coordinateDerivative i (euclideanHeatKernel t))
      (x - y) * f y) = Real.sqrt t ^ d * ∫ z, coordinateDerivative j
        (coordinateDerivative i (euclideanHeatKernel t)) (x - Real.sqrt t • z) *
          f (Real.sqrt t • z) := by
    rw [h1, ← mul_assoc, mul_inv_cancel₀ hsd.ne', one_mul]
  have h3 : (fun z => coordinateDerivative j (coordinateDerivative i (euclideanHeatKernel t))
      (x - Real.sqrt t • z) * f (Real.sqrt t • z)) = fun z =>
        (Real.sqrt t ^ d)⁻¹ * (Real.sqrt t)⁻¹ ^ 2 * (coordinateDerivative j
          (coordinateDerivative i (euclideanHeatKernel 1)) ((Real.sqrt t)⁻¹ • x - z) *
            f (Real.sqrt t • z)) := by
    funext z
    rw [coordinateDerivative_heatKernel_rescale ht, smul_sub, inv_smul_smul₀ hs.ne']
    ring
  rw [h2, h3, integral_const_mul, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hsd.ne', one_mul]

end HeatHessianScaling

section LatticeCentre

variable {d : ℕ}

/-- **The lattice point next to a centre** (the one stationarity shift of step 2 of (6.11)): every
`x ∈ ℝ^d` lies within `√d` of a point of `ℤ^d`, namely `⌊x⌋` taken coordinatewise. -/
theorem exists_latticeShift_euclideanNorm_sub_le (x : Vec d) :
    ∃ k : LatticeIndex d, euclideanNorm (x - latticeShift k) ≤ Real.sqrt d := by
  refine ⟨fun i => ⌊x i⌋, ?_⟩
  unfold euclideanNorm
  apply Real.sqrt_le_sqrt
  have h : ∀ i : Fin d, (x i - (⌊x i⌋ : ℝ)) * (x i - (⌊x i⌋ : ℝ)) ≤ 1 := by
    intro i
    have h0 := Int.floor_le (x i)
    have h1 := Int.lt_floor_add_one (x i)
    nlinarith
  calc euclideanSq (x - latticeShift fun i => ⌊x i⌋)
      = ∑ i : Fin d, (x i - (⌊x i⌋ : ℝ)) * (x i - (⌊x i⌋ : ℝ)) := by
        simp only [euclideanSq, dot, latticeShift, Pi.sub_apply]
    _ ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ => h i
    _ = d := by simp

end LatticeCentre

section IteratedCoordinateDerivatives

variable {d : ℕ}

/-- Iterated coordinate derivatives are additive on smooth functions. -/
private theorem foldr_coordinateDerivative_add (L : List (Fin d)) {f g : Vec d → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    L.foldr coordinateDerivative (fun x => f x + g x) =
      fun x => L.foldr coordinateDerivative f x + L.foldr coordinateDerivative g x := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    simp only [List.foldr_cons]
    rw [ih]
    funext x
    exact coordinateDerivative_add'
      ((contDiff_foldr_coordinateDerivative L hf).differentiable (by simp))
      ((contDiff_foldr_coordinateDerivative L hg).differentiable (by simp)) i x

/-- A coordinate derivative lowers the order of the full derivative by one:
`‖Dⁿ(∂_l g)‖ ≤ ‖Dⁿ⁺¹g‖`. -/
theorem norm_iteratedFDeriv_coordinateDerivative_le {g : Vec d → ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (l : Fin d) (n : ℕ) (u : Vec d) :
    ‖iteratedFDeriv ℝ n (coordinateDerivative l g) u‖ ≤ ‖iteratedFDeriv ℝ (n + 1) g u‖ := by
  set Lm : ((Vec d) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (unitVector l) with hL
  have hT : coordinateDerivative l g = ⇑Lm ∘ fderiv ℝ g := rfl
  have hf : ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ g) u :=
    hg.contDiffAt.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  rw [hT, Lm.iteratedFDeriv_comp_left hf (i := n) (by exact_mod_cast le_top),
    ← norm_iteratedFDeriv_fderiv]
  set A := iteratedFDeriv ℝ n (fderiv ℝ g) u with hA
  have h01 : ‖unitVector (d := d) l‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => by
      unfold unitVector
      rw [Pi.single_apply]
      split_ifs <;> simp
  refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun v => ?_
  rw [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply, hL,
    ContinuousLinearMap.apply_apply]
  calc ‖A v (unitVector l)‖ ≤ ‖A v‖ * ‖unitVector (d := d) l‖ := (A v).le_opNorm _
    _ ≤ ‖A v‖ * 1 := mul_le_mul_of_nonneg_left h01 (norm_nonneg _)
    _ = ‖A v‖ := mul_one _
    _ ≤ ‖A‖ * ∏ i, ‖v i‖ := A.le_opNorm v

/-- An iterated coordinate derivative of order `n` is bounded by the norm of the `n`-th full
derivative. -/
theorem abs_foldr_coordinateDerivative_le_norm_iteratedFDeriv (L : List (Fin d)) :
    ∀ {g : Vec d → ℝ}, ContDiff ℝ (⊤ : ℕ∞) g → ∀ u : Vec d,
      |L.foldr coordinateDerivative g u| ≤ ‖iteratedFDeriv ℝ L.length g u‖ := by
  induction L using List.reverseRecOn with
  | nil =>
    intro g _ u
    rw [List.foldr_nil, List.length_nil, norm_iteratedFDeriv_zero, Real.norm_eq_abs]
  | append_singleton L l ih =>
    intro g hg u
    rw [List.foldr_append, List.length_append]
    exact (ih (contDiff_coordinateDerivative_top hg l) u).trans
      (norm_iteratedFDeriv_coordinateDerivative_le hg l L.length u)

/-- The coordinate derivative of `v ↦ θ(v) f(w - R v)`. -/
theorem coordinateDerivative_mul_comp_sub_smul {θ f : Vec d → ℝ} (hθ : Differentiable ℝ θ)
    (hf : Differentiable ℝ f) (w : Vec d) (R : ℝ) (l : Fin d) :
    coordinateDerivative l (fun v => θ v * f (w - R • v)) =
      fun v => coordinateDerivative l θ v * f (w - R • v) +
        (-R) * (θ v * coordinateDerivative l f (w - R • v)) := by
  funext u
  have h1 : HasFDerivAt (fun v : Vec d => w - R • v)
      (-(R • ContinuousLinearMap.id ℝ (Vec d))) u :=
    ((hasFDerivAt_id (𝕜 := ℝ) u).const_smul R).const_sub w
  have h3 : HasFDerivAt (fun v : Vec d => f (w - R • v))
      ((fderiv ℝ f (w - R • u)).comp (-(R • ContinuousLinearMap.id ℝ (Vec d)))) u :=
    (hf (w - R • u)).hasFDerivAt.comp u h1
  have hcomp : Differentiable ℝ (fun v : Vec d => f (w - R • v)) := fun v =>
    ((hf (w - R • v)).hasFDerivAt.comp v
      (((hasFDerivAt_id (𝕜 := ℝ) v).const_smul R).const_sub w)).differentiableAt
  have h2 : coordinateDerivative l (fun v : Vec d => f (w - R • v)) u =
      -R * coordinateDerivative l f (w - R • u) := by
    show fderiv ℝ (fun v : Vec d => f (w - R • v)) u (unitVector l) = _
    rw [h3.fderiv]
    simp [coordinateDerivative]
  rw [coordinateDerivative_mul_apply hθ hcomp l u, h2]
  ring

/-- **Leibniz bound at a point** for the pieces of a rescaled kernel: if the iterated coordinate
derivatives of `θ` at `u` are bounded by `T` and those of `f` at `w - R u` by `F`, up to the
order of `L`, then `|∂^L (θ f(w - R ·))(u)| ≤ (2R)^{|L|} T F` for `R ≥ 1`. -/
theorem abs_foldr_coordinateDerivative_mul_comp_le (L : List (Fin d)) :
    ∀ {θ f : Vec d → ℝ}, ContDiff ℝ (⊤ : ℕ∞) θ → ContDiff ℝ (⊤ : ℕ∞) f →
      ∀ (w u : Vec d) {R T F : ℝ}, 1 ≤ R → 0 ≤ T → 0 ≤ F →
      (∀ L' : List (Fin d), L'.length ≤ L.length →
        |L'.foldr coordinateDerivative θ u| ≤ T) →
      (∀ L' : List (Fin d), L'.length ≤ L.length →
        |L'.foldr coordinateDerivative f (w - R • u)| ≤ F) →
      |L.foldr coordinateDerivative (fun v => θ v * f (w - R • v)) u| ≤
        (2 * R) ^ L.length * (T * F) := by
  induction L using List.reverseRecOn with
  | nil =>
    intro θ f _ _ w u R T F _ hT0 _ hT hF
    have h1 := hT [] le_rfl
    have h2 := hF [] le_rfl
    simp only [List.foldr_nil, List.length_nil, pow_zero, one_mul] at h1 h2 ⊢
    rw [abs_mul]
    exact mul_le_mul h1 h2 (abs_nonneg _) hT0
  | append_singleton L l ih =>
    intro θ f hθ hf w u R T F hR hT0 hF0 hT hF
    have hR0 : 0 ≤ R := zero_le_one.trans hR
    have hlen : (L ++ [l]).length = L.length + 1 := by simp
    have hθ' := contDiff_coordinateDerivative_top hθ l
    have hf' := contDiff_coordinateDerivative_top hf l
    have haff : ContDiff ℝ (⊤ : ℕ∞) (fun v : Vec d => w - R • v) :=
      contDiff_const.sub (contDiff_id.const_smul R)
    have hA : ContDiff ℝ (⊤ : ℕ∞)
        (fun v => coordinateDerivative l θ v * f (w - R • v)) := hθ'.mul (hf.comp haff)
    have hB : ContDiff ℝ (⊤ : ℕ∞)
        (fun v => θ v * coordinateDerivative l f (w - R • v)) := hθ.mul (hf'.comp haff)
    have hBc : ContDiff ℝ (⊤ : ℕ∞)
        (fun v => (-R) * (θ v * coordinateDerivative l f (w - R • v))) := contDiff_const.mul hB
    have hstep : ([l].foldr coordinateDerivative fun v => θ v * f (w - R • v)) =
        fun v => coordinateDerivative l θ v * f (w - R • v) +
          (-R) * (θ v * coordinateDerivative l f (w - R • v)) :=
      coordinateDerivative_mul_comp_sub_smul (hθ.differentiable (by simp))
        (hf.differentiable (by simp)) w R l
    have hsplit : (L ++ [l]).foldr coordinateDerivative (fun v => θ v * f (w - R • v)) u =
        L.foldr coordinateDerivative (fun v => coordinateDerivative l θ v * f (w - R • v)) u +
          (-R) * L.foldr coordinateDerivative
            (fun v => θ v * coordinateDerivative l f (w - R • v)) u := by
      rw [List.foldr_append, hstep, foldr_coordinateDerivative_add L hA hBc,
        foldr_coordinateDerivative_const_mul L hB (-R)]
    have e1 := ih hθ' hf w u hR hT0 hF0
      (fun L' hL' => by
        have h := hT (L' ++ [l]) (by rw [hlen, List.length_append]; simpa using hL')
        simpa only [List.foldr_append, List.foldr_cons, List.foldr_nil] using h)
      (fun L' hL' => hF L' (by rw [hlen]; omega))
    have e2 := ih hθ hf' w u hR hT0 hF0
      (fun L' hL' => hT L' (by rw [hlen]; omega))
      (fun L' hL' => by
        have h := hF (L' ++ [l]) (by rw [hlen, List.length_append]; simpa using hL')
        simpa only [List.foldr_append, List.foldr_cons, List.foldr_nil] using h)
    have hX : 0 ≤ (2 * R) ^ L.length * (T * F) :=
      mul_nonneg (pow_nonneg (by linarith) _) (mul_nonneg hT0 hF0)
    rw [hsplit, hlen, pow_succ]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_neg, abs_of_nonneg hR0]
    nlinarith [mul_le_mul_of_nonneg_left e2 hR0, mul_nonneg (sub_nonneg.mpr hR) hX]

end IteratedCoordinateDerivatives

section GaussianPolynomials

variable {d : ℕ}

/-- The functions `p Φ(1, ·)` with `p` a polynomial: the class generated by the heat kernel at
time one under multiplication by coordinates, sums and constant multiples. It contains the
derivatives of all orders of the heat kernel at time one. -/
inductive IsGaussianPolynomial : (Vec d → ℝ) → Prop
  | base : IsGaussianPolynomial (euclideanHeatKernel 1)
  | coord (l : Fin d) {f : Vec d → ℝ} :
      IsGaussianPolynomial f → IsGaussianPolynomial (fun z => z l * f z)
  | add {f g : Vec d → ℝ} :
      IsGaussianPolynomial f → IsGaussianPolynomial g → IsGaussianPolynomial (fun z => f z + g z)
  | const_mul (c : ℝ) {f : Vec d → ℝ} :
      IsGaussianPolynomial f → IsGaussianPolynomial (fun z => c * f z)

/-- The members of the class are smooth. -/
theorem IsGaussianPolynomial.contDiff {f : Vec d → ℝ} (h : IsGaussianPolynomial f) :
    ContDiff ℝ (⊤ : ℕ∞) f := by
  induction h with
  | base => exact contDiff_euclideanHeatKernel_top 1
  | coord l _ ih => exact (contDiff_apply ℝ ℝ l).mul ih
  | add _ _ ihf ihg => exact ihf.add ihg
  | const_mul c _ ih => exact contDiff_const.mul ih

/-- The class is stable under coordinate derivatives. -/
theorem IsGaussianPolynomial.coordDeriv {f : Vec d → ℝ} (h : IsGaussianPolynomial f)
    (i : Fin d) : IsGaussianPolynomial (coordinateDerivative i f) := by
  induction h with
  | base =>
    have e : coordinateDerivative i (euclideanHeatKernel (d := d) 1) =
        fun z => (-(1 / 2)) * (z i * euclideanHeatKernel 1 z) := by
      funext z
      show fderiv ℝ (euclideanHeatKernel (d := d) 1) z (unitVector i) = _
      rw [fderiv_euclideanHeatKernel]
      have hsum : ∑ j, z j * unitVector i j = z i := by simp [unitVector, Pi.single_apply]
      rw [hsum]
      ring
    rw [e]
    exact (IsGaussianPolynomial.base.coord i).const_mul _
  | @coord l f hf ih =>
    have e : coordinateDerivative i (fun z => z l * f z) =
        fun z => (if l = i then (1 : ℝ) else 0) * f z + z l * coordinateDerivative i f z := by
      funext z
      rw [coordinateDerivative_mul_coord (hf.contDiff.differentiable (by simp))]
      split_ifs <;> simp
    rw [e]
    exact (hf.const_mul _).add (ih.coord l)
  | @add f g hf hg ihf ihg =>
    have e : coordinateDerivative i (fun z => f z + g z) =
        fun z => coordinateDerivative i f z + coordinateDerivative i g z :=
      funext fun z => coordinateDerivative_add' (hf.contDiff.differentiable (by simp))
        (hg.contDiff.differentiable (by simp)) i z
    rw [e]
    exact ihf.add ihg
  | @const_mul c f hf ih =>
    rw [coordinateDerivative_const_mul hf.contDiff c i]
    exact ih.const_mul c

/-- A member of the class is a polynomially growing multiple of the heat kernel. -/
theorem IsGaussianPolynomial.exists_bound {f : Vec d → ℝ} (h : IsGaussianPolynomial f) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧
      ∀ z, |f z| ≤ C * (1 + euclideanNorm z) ^ N * euclideanHeatKernel 1 z := by
  induction h with
  | base =>
    exact ⟨1, 0, zero_le_one, fun z => by
      rw [abs_of_nonneg (euclideanHeatKernel_nonneg zero_le_one z)]
      simp⟩
  | @coord l f hf ih =>
    obtain ⟨C, N, hC, hb⟩ := ih
    refine ⟨C, N + 1, hC, fun z => ?_⟩
    have hn := euclideanNorm_nonneg z
    have hl : |z l| ≤ 1 + euclideanNorm z := (abs_apply_le_euclideanNorm z l).trans (by linarith)
    rw [abs_mul]
    calc |z l| * |f z| ≤ (1 + euclideanNorm z) *
          (C * (1 + euclideanNorm z) ^ N * euclideanHeatKernel 1 z) :=
          mul_le_mul hl (hb z) (abs_nonneg _) (by linarith)
      _ = C * (1 + euclideanNorm z) ^ (N + 1) * euclideanHeatKernel 1 z := by ring
  | @add f g hf hg ihf ihg =>
    obtain ⟨C₁, N₁, hC₁, h₁⟩ := ihf
    obtain ⟨C₂, N₂, hC₂, h₂⟩ := ihg
    refine ⟨C₁ + C₂, N₁ + N₂, add_nonneg hC₁ hC₂, fun z => ?_⟩
    have hK := euclideanHeatKernel_nonneg (d := d) zero_le_one z
    have h1 : (1 : ℝ) ≤ 1 + euclideanNorm z := by linarith [euclideanNorm_nonneg z]
    have p1 : (1 + euclideanNorm z) ^ N₁ ≤ (1 + euclideanNorm z) ^ (N₁ + N₂) :=
      pow_le_pow_right₀ h1 (Nat.le_add_right _ _)
    have p2 : (1 + euclideanNorm z) ^ N₂ ≤ (1 + euclideanNorm z) ^ (N₁ + N₂) :=
      pow_le_pow_right₀ h1 (Nat.le_add_left _ _)
    calc |f z + g z| ≤ |f z| + |g z| := abs_add_le _ _
      _ ≤ C₁ * (1 + euclideanNorm z) ^ N₁ * euclideanHeatKernel 1 z +
          C₂ * (1 + euclideanNorm z) ^ N₂ * euclideanHeatKernel 1 z := add_le_add (h₁ z) (h₂ z)
      _ ≤ C₁ * (1 + euclideanNorm z) ^ (N₁ + N₂) * euclideanHeatKernel 1 z +
          C₂ * (1 + euclideanNorm z) ^ (N₁ + N₂) * euclideanHeatKernel 1 z := by gcongr
      _ = (C₁ + C₂) * (1 + euclideanNorm z) ^ (N₁ + N₂) * euclideanHeatKernel 1 z := by ring
  | @const_mul c f hf ih =>
    obtain ⟨C, N, hC, hb⟩ := ih
    refine ⟨|c| * C, N, by positivity, fun z => ?_⟩
    rw [abs_mul]
    calc |c| * |f z| ≤ |c| * (C * (1 + euclideanNorm z) ^ N * euclideanHeatKernel 1 z) :=
          mul_le_mul_of_nonneg_left (hb z) (abs_nonneg _)
      _ = |c| * C * (1 + euclideanNorm z) ^ N * euclideanHeatKernel 1 z := by ring

/-- A member of the class decays faster than any power. -/
theorem IsGaussianPolynomial.exists_decay {f : Vec d → ℝ} (h : IsGaussianPolynomial f)
    (M : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z, |f z| * (1 + euclideanNorm z) ^ M ≤ C := by
  obtain ⟨C, N, hC, hb⟩ := h.exists_bound
  set n := N + M with hn
  set c0 : ℝ := (4 * Real.pi * 1) ^ (-(d : ℝ) / 2) with hc0
  have hc0' : 0 ≤ c0 := by positivity
  refine ⟨C * (c0 * (Real.exp (3 / 4) * (2 ^ n * n.factorial))), by positivity, fun z => ?_⟩
  set r := euclideanNorm z with hrdef
  have hr : 0 ≤ r := euclideanNorm_nonneg z
  have hx : 0 ≤ (1 + r) / 2 := by positivity
  have h1 := Real.pow_div_factorial_le_exp ((1 + r) / 2) hx n
  have h2 : (1 + r) ^ n ≤ 2 ^ n * n.factorial * Real.exp ((1 + r) / 2) := by
    rw [div_le_iff₀ (by positivity), div_pow, div_le_iff₀ (by positivity)] at h1
    linarith
  have h3 : Real.exp (-(r ^ 2) / (4 * 1)) ≤ Real.exp (3 / 4) * Real.exp (-((1 + r) / 2)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [sq_nonneg (r - 1)]
  have hk : euclideanHeatKernel 1 z = c0 * Real.exp (-(r ^ 2) / (4 * 1)) := by
    unfold euclideanHeatKernel
    rw [euclideanSq_eq_euclideanNorm_sq]
  have hcancel : Real.exp ((1 + r) / 2) * Real.exp (-((1 + r) / 2)) = 1 := by
    rw [← Real.exp_add]
    simp
  calc |f z| * (1 + r) ^ M ≤ C * (1 + r) ^ N * euclideanHeatKernel 1 z * (1 + r) ^ M :=
        mul_le_mul_of_nonneg_right (hb z) (by positivity)
    _ = C * (c0 * ((1 + r) ^ n * Real.exp (-(r ^ 2) / (4 * 1)))) := by
        rw [hk, hn, pow_add]
        ring
    _ ≤ C * (c0 * ((2 ^ n * n.factorial * Real.exp ((1 + r) / 2)) *
          (Real.exp (3 / 4) * Real.exp (-((1 + r) / 2))))) := by gcongr
    _ = C * (c0 * (Real.exp (3 / 4) * (2 ^ n * n.factorial))) := by
        linear_combination (C * c0 * 2 ^ n * n.factorial * Real.exp (3 / 4)) * hcancel

/-- The iterated coordinate derivatives up to a given order of a member of the class decay
faster than any power, with one constant. -/
theorem IsGaussianPolynomial.exists_decay_foldr (M n : ℕ) :
    ∀ {f : Vec d → ℝ}, IsGaussianPolynomial f → ∃ C : ℝ, 0 ≤ C ∧
      ∀ L : List (Fin d), L.length ≤ n →
        ∀ z, |L.foldr coordinateDerivative f z| * (1 + euclideanNorm z) ^ M ≤ C := by
  induction n with
  | zero =>
    intro f hf
    obtain ⟨C, hC, hb⟩ := hf.exists_decay M
    refine ⟨C, hC, fun L hL z => ?_⟩
    have hnil : L = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hL)
    subst hnil
    exact hb z
  | succ n ih =>
    intro f hf
    obtain ⟨C₀, hC₀, hb₀⟩ := hf.exists_decay M
    choose C hC hb using fun l : Fin d => ih (hf.coordDeriv l)
    have hsum : 0 ≤ ∑ l, C l := Finset.sum_nonneg fun l _ => hC l
    refine ⟨C₀ + ∑ l, C l, add_nonneg hC₀ hsum, fun L hL z => ?_⟩
    rcases List.eq_nil_or_concat L with rfl | ⟨L', l, rfl⟩
    · exact (hb₀ z).trans (le_add_of_nonneg_right hsum)
    · rw [List.concat_eq_append, List.foldr_append]
      have hL' : L'.length ≤ n := by
        rw [List.length_concat] at hL
        omega
      refine (hb l L' hL' z).trans ?_
      have := Finset.single_le_sum (fun i _ => hC i) (Finset.mem_univ l)
      linarith

/-- The Hessian of the heat kernel at time one is in the class. -/
theorem isGaussianPolynomial_heatHessian (i j : Fin d) :
    IsGaussianPolynomial
      (coordinateDerivative j (coordinateDerivative i (euclideanHeatKernel (d := d) 1))) :=
  (IsGaussianPolynomial.base.coordDeriv i).coordDeriv j

end GaussianPolynomials

section TestNorm

variable {d : ℕ}

/-- The normalized `L²(U)` norm of a function bounded by `B` is at most `B`. -/
private theorem scalarRms_le_of_forall_abs_le {U : Set (Vec d)} (hU : volume U < ⊤)
    {h : Vec d → ℝ} {B : ℝ} (hB : 0 ≤ B) (hh : ∀ x, |h x| ≤ B) : scalarRms volume U h ≤ B := by
  unfold scalarRms
  rw [← Real.sqrt_sq hB]
  apply Real.sqrt_le_sqrt
  rw [setAverage_eq, smul_eq_mul]
  have h1 : ‖∫ x in U, h x ^ 2‖ ≤ B ^ 2 * volume.real U :=
    norm_setIntegral_le_of_norm_le_const hU fun x _ => by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hh x) 2
  have h2 : ∫ x in U, h x ^ 2 ≤ B ^ 2 * volume.real U := (le_abs_self _).trans h1
  by_cases hv : volume.real U = 0
  · rw [hv, inv_zero, zero_mul]
    exact sq_nonneg B
  · have hpos : 0 < volume.real U := lt_of_le_of_ne measureReal_nonneg (Ne.symm hv)
    calc (volume.real U)⁻¹ * ∫ x in U, h x ^ 2
        ≤ (volume.real U)⁻¹ * (B ^ 2 * volume.real U) :=
          mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hpos.le)
      _ = B ^ 2 := by field_simp

/-- The order of the multi-index derivative `∂^β`. -/
theorem length_flatMap_replicate_finRange {m : ℕ} (β : Fin d → Fin (m + 1)) :
    ((List.finRange d).flatMap fun j => List.replicate (β j).val j).length =
      ∑ j : Fin d, (β j).val := by
  simp [List.length_flatMap, Fin.sum_univ_def]

/-- The normalized `H^m(B_1)` norm (0.26) of a function whose iterated coordinate derivatives
up to order `m` are bounded by `B`. -/
theorem integerSobolevTestNorm_le_of_forall_abs_le (m : ℕ) {ψ : Vec d → ℝ} {B : ℝ}
    (hB : 0 ≤ B)
    (hψ : ∀ L : List (Fin d), L.length ≤ m → ∀ u, |L.foldr coordinateDerivative ψ u| ≤ B) :
    integerSobolevTestNorm m (originBall d 1) ψ ≤
      (∑ β : Fin d → Fin (m + 1), (volume (originBall d 1)).toReal ^
        ((((∑ j : Fin d, (β j).val : ℕ) : ℝ) - m) / d)) * B := by
  unfold integerSobolevTestNorm
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun β _ => ?_
  have hv : 0 ≤ (volume (originBall d 1)).toReal ^
      ((((∑ j : Fin d, (β j).val : ℕ) : ℝ) - m) / d) :=
    Real.rpow_nonneg ENNReal.toReal_nonneg _
  split_ifs with h
  · refine mul_le_mul_of_nonneg_left
      (scalarRms_le_of_forall_abs_le volume_originBall_lt_top hB fun x => ?_) hv
    exact hψ ((List.finRange d).flatMap fun j => List.replicate (β j).val j)
      (by rw [length_flatMap_replicate_finRange]; exact h) x
  · exact mul_nonneg hv hB

end TestNorm


section RingPieces

variable {d : ℕ}

/-- The `k`-th cutoff in the unit variable `u = z / (4(k+1))`. -/
theorem ringCutoff_one_smul (χ : Vec d → ℝ) (k : ℕ) (u : Vec d) :
    ringCutoff χ 1 k ((4 * ((k : ℝ) + 1)) • u) = χ ((2 * (1 / 4 : ℝ))⁻¹ • u) := by
  unfold ringCutoff
  rw [smul_smul]
  congr 2
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-- The `k`-th cutoff in the unit variable of the next piece, `u = z / (4(k+2))`. -/
theorem ringCutoff_one_smul_succ (χ : Vec d → ℝ) (k : ℕ) (u : Vec d) :
    ringCutoff χ 1 k ((4 * (((k + 1 : ℕ) : ℝ) + 1)) • u) =
      χ ((2 * (((k : ℝ) + 1) / (4 * ((k : ℝ) + 2))))⁻¹ • u) := by
  unfold ringCutoff
  rw [smul_smul]
  congr 2
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- **The pieces of the partition of unity in the unit variable.** The `k`-th piece of the
partition of unity `ringPiece χ 1`, read in the variable `u = z / (4(k+1))`, is a test function in
`B_1` whose derivatives up to a given order are bounded uniformly in `k`, and for `k ≥ 1` it
vanishes near every point of `B_{1/4}`. -/
theorem exists_ringPiece_unit_bound {χ : Vec d → ℝ} {D : ℝ}
    (hχ : IsSpatialTest (originBall d 2) χ) (hχb : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hχ1 : ∀ x ∈ originBall d 1, χ x = 1) (hD : ∀ x, euclideanSq (gradient χ x) ≤ D ^ 2)
    (m : ℕ) :
    ∃ Θ : ℝ, 0 ≤ Θ ∧ ∀ k : ℕ,
      IsSpatialTest (originBall d 1) (fun u => ringPiece χ 1 k ((4 * ((k : ℝ) + 1)) • u)) ∧
      (∀ L : List (Fin d), L.length ≤ m → ∀ u, |L.foldr coordinateDerivative
        (fun u => ringPiece χ 1 k ((4 * ((k : ℝ) + 1)) • u)) u| ≤ Θ) ∧
      (1 ≤ k → ∀ u, euclideanNorm u < 1 / 4 → ∀ L : List (Fin d), L.foldr coordinateDerivative
        (fun u => ringPiece χ 1 k ((4 * ((k : ℝ) + 1)) • u)) u = 0) := by
  choose X hX using fun n : ℕ =>
    (hχ.1.continuous_iteratedFDeriv (m := n)
      (by exact_mod_cast le_top)).bounded_above_of_compact_support
        (hχ.2.1.iteratedFDeriv (𝕜 := ℝ) n)
  have hX0 : ∀ n, 0 ≤ X n := fun n => (norm_nonneg _).trans (hX n 0)
  set X' : ℝ := ∑ n ∈ Finset.range (m + 1), X n with hX'
  have hX'0 : 0 ≤ X' := Finset.sum_nonneg fun n _ => hX0 n
  have hscale : ∀ c : ℝ, 0 ≤ c → c ≤ 4 → ∀ n ≤ m, ∀ u : Vec d,
      ‖iteratedFDeriv ℝ n (fun z => χ (c • z)) u‖ ≤ 4 ^ m * X' := by
    intro c hc0 hc4 n hn u
    rw [iteratedFDeriv_comp_const_smul c (hχ.1.of_le (by exact_mod_cast le_top)), norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hc0 n)]
    have h1 : c ^ n ≤ 4 ^ m := (pow_le_pow_left₀ hc0 hc4 n).trans
      (pow_le_pow_right₀ (by norm_num) hn)
    have h2 : X n ≤ X' := Finset.single_le_sum (fun i _ => hX0 i)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
    exact mul_le_mul h1 ((hX n _).trans h2) (norm_nonneg _) (by positivity)
  have hbase := rescale_reference_spatial_cutoff (R := (1 / 4 : ℝ)) (by norm_num) hχ hχb hχ1 hD
  have hc1 : (0 : ℝ) ≤ (2 * (1 / 4 : ℝ))⁻¹ ∧ (2 * (1 / 4 : ℝ))⁻¹ ≤ 4 := by norm_num
  refine ⟨2 * (4 ^ m * X'), by positivity, fun k => ?_⟩
  cases k with
  | zero =>
    have hfun : (fun u : Vec d => ringPiece χ 1 0 ((4 * (((0 : ℕ) : ℝ) + 1)) • u)) =
        fun u => χ ((2 * (1 / 4 : ℝ))⁻¹ • u) := funext fun u => ringCutoff_one_smul χ 0 u
    rw [hfun]
    obtain ⟨h1, -, -, -⟩ := hbase
    have h1' : IsSpatialTest (originBall d 1) (fun u : Vec d => χ ((2 * (1 / 4 : ℝ))⁻¹ • u)) := by
      have e : (4 : ℝ) * (1 / 4) = 1 := by norm_num
      rw [e] at h1
      exact h1
    refine ⟨h1', fun L hL u => ?_, fun h => absurd h (by norm_num)⟩
    refine (abs_foldr_coordinateDerivative_le_norm_iteratedFDeriv L h1'.1 u).trans ?_
    refine (hscale _ hc1.1 hc1.2 L.length hL u).trans ?_
    linarith [mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) m) hX'0]
  | succ k =>
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    set R₂ : ℝ := ((k : ℝ) + 1) / (4 * ((k : ℝ) + 2)) with hR₂
    have hR₂pos : 0 < R₂ := by positivity
    have hsecond := rescale_reference_spatial_cutoff hR₂pos hχ hχb hχ1 hD
    have hfun : (fun u : Vec d => ringPiece χ 1 (k + 1) ((4 * (((k + 1 : ℕ) : ℝ) + 1)) • u)) =
        fun u => χ ((2 * (1 / 4 : ℝ))⁻¹ • u) - χ ((2 * R₂)⁻¹ • u) := by
      funext u
      show ringCutoff χ 1 (k + 1) ((4 * (((k + 1 : ℕ) : ℝ) + 1)) • u) -
        ringCutoff χ 1 k ((4 * (((k + 1 : ℕ) : ℝ) + 1)) • u) = _
      rw [ringCutoff_one_smul, ringCutoff_one_smul_succ]
    rw [hfun]
    obtain ⟨h1, -, h1one, -⟩ := hbase
    obtain ⟨h2, -, h2one, -⟩ := hsecond
    have e4 : (4 : ℝ) * (1 / 4) = 1 := by norm_num
    rw [e4] at h1
    have h4R : 4 * R₂ ≤ 1 := by
      rw [hR₂, ← mul_div_assoc, div_le_one (by positivity)]
      linarith
    have h2R : 1 / 4 ≤ 2 * R₂ := by
      rw [hR₂, ← mul_div_assoc, div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith
    have hc2 : (0 : ℝ) ≤ (2 * R₂)⁻¹ ∧ (2 * R₂)⁻¹ ≤ 4 := by
      refine ⟨by positivity, ?_⟩
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      linarith
    have htest : IsSpatialTest (originBall d 1)
        (fun u : Vec d => χ ((2 * (1 / 4 : ℝ))⁻¹ • u) - χ ((2 * R₂)⁻¹ • u)) :=
      ⟨h1.1.sub h2.1, h1.2.1.sub h2.2.1, (tsupport_sub _ _).trans (Set.union_subset h1.2.2
        (h2.2.2.trans (originBall_subset_originBall h4R)))⟩
    have hsub : ∀ (n : ℕ) (u : Vec d), iteratedFDeriv ℝ n
        (fun u : Vec d => χ ((2 * (1 / 4 : ℝ))⁻¹ • u) - χ ((2 * R₂)⁻¹ • u)) u =
        iteratedFDeriv ℝ n (fun u : Vec d => χ ((2 * (1 / 4 : ℝ))⁻¹ • u)) u -
          iteratedFDeriv ℝ n (fun u : Vec d => χ ((2 * R₂)⁻¹ • u)) u := fun n u =>
      iteratedFDeriv_sub_apply ((h1.1.of_le (by exact_mod_cast le_top)).contDiffAt)
        ((h2.1.of_le (by exact_mod_cast le_top)).contDiffAt)
    refine ⟨htest, fun L hL u => ?_, fun _ u hu L => ?_⟩
    · refine (abs_foldr_coordinateDerivative_le_norm_iteratedFDeriv L htest.1 u).trans ?_
      rw [hsub]
      refine (norm_sub_le _ _).trans ?_
      linarith [hscale _ hc1.1 hc1.2 L.length hL u, hscale _ hc2.1 hc2.2 L.length hL u]
    · have hev : (fun u : Vec d => χ ((2 * (1 / 4 : ℝ))⁻¹ • u) - χ ((2 * R₂)⁻¹ • u)) =ᶠ[nhds u]
          fun _ => (0 : ℝ) := by
        refine Filter.eventuallyEq_of_mem ((isOpen_originBall (1 / 4)).mem_nhds hu) fun z hz => ?_
        have hz1 : χ ((2 * (1 / 4 : ℝ))⁻¹ • z) = 1 :=
          h1one z (originBall_subset_originBall (by norm_num) hz)
        have hz2 : χ ((2 * R₂)⁻¹ • z) = 1 := h2one z (originBall_subset_originBall h2R hz)
        simp only [hz1, hz2, sub_self]
      have h0 := abs_foldr_coordinateDerivative_le_norm_iteratedFDeriv L htest.1 u
      rw [(hev.iteratedFDeriv ℝ L.length).eq_of_nhds, iteratedFDeriv_fun_zero] at h0
      simpa using h0

/-- **The `H^m(B_1)` norm of the pieces of the heat Hessian** (step 2 of (6.11)): the `k`-th
piece of `Ψ(w - ·)`, `Ψ = ∂_j∂_iΦ(1, ·)`, read in the unit variable `u = z / (4(k+1))`, is a test
function in `B_1` with normalized `H^m` norm at most `C (k+1)^m (k+1)^{-M}`, uniformly in the
centres `|w| ≤ √d`. -/
theorem exists_integerSobolevTestNorm_ringPiece_heatHessian_le {χ : Vec d → ℝ} {D : ℝ}
    (hχ : IsSpatialTest (originBall d 2) χ) (hχb : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hχ1 : ∀ x ∈ originBall d 1, χ x = 1) (hD : ∀ x, euclideanSq (gradient χ x) ≤ D ^ 2)
    (m M : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (i j : Fin d) (k : ℕ) (w : Vec d), euclideanNorm w ≤ Real.sqrt d →
      IsSpatialTest (originBall d 1) (fun u => ringPiece χ 1 k ((4 * ((k : ℝ) + 1)) • u) *
        coordinateDerivative j (coordinateDerivative i (euclideanHeatKernel 1))
          (w - (4 * ((k : ℝ) + 1)) • u)) ∧
      integerSobolevTestNorm m (originBall d 1) (fun u =>
        ringPiece χ 1 k ((4 * ((k : ℝ) + 1)) • u) *
          coordinateDerivative j (coordinateDerivative i (euclideanHeatKernel 1))
            (w - (4 * ((k : ℝ) + 1)) • u)) ≤
        C * ((k : ℝ) + 1) ^ m / ((k : ℝ) + 1) ^ M := by
  obtain ⟨Θ, hΘ, hθ⟩ := exists_ringPiece_unit_bound hχ hχb hχ1 hD m
  choose CΨ hCΨ hΨ using fun p : Fin d × Fin d =>
    IsGaussianPolynomial.exists_decay_foldr M m (isGaussianPolynomial_heatHessian p.1 p.2)
  set CS : ℝ := ∑ p, CΨ p with hCS
  have hCS0 : 0 ≤ CS := Finset.sum_nonneg fun p _ => hCΨ p
  set Kv : ℝ := ∑ β : Fin d → Fin (m + 1), (volume (originBall d 1)).toReal ^
    ((((∑ j : Fin d, (β j).val : ℕ) : ℝ) - m) / d) with hKv
  have hKv0 : 0 ≤ Kv := Finset.sum_nonneg fun β _ => Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hsd : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
  refine ⟨1 + Kv * (8 ^ m * (Θ * (CS * (1 + Real.sqrt d) ^ M))), by positivity,
    fun i j k w hw => ?_⟩
  obtain ⟨htest, hbd, hvan⟩ := hθ k
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  set R : ℝ := 4 * ((k : ℝ) + 1) with hR
  have hR1 : 1 ≤ R := by rw [hR]; linarith
  set Ψ : Vec d → ℝ := coordinateDerivative j (coordinateDerivative i (euclideanHeatKernel 1))
    with hΨdef
  have hΨs : ContDiff ℝ (⊤ : ℕ∞) Ψ := contDiff_heatHessian 1 i j
  have hC0 : 0 ≤ CΨ (i, j) := hCΨ (i, j)
  have hCle : CΨ (i, j) ≤ CS := Finset.single_le_sum (fun p _ => hCΨ p) (Finset.mem_univ (i, j))
  set q : ℝ := ((k : ℝ) + 1) / (1 + Real.sqrt d) with hq
  have hqpos : 0 < q := by positivity
  refine ⟨⟨htest.1.mul (hΨs.comp (contDiff_const.sub (contDiff_id.const_smul R))),
    htest.2.1.mul_right, (tsupport_mul_subset_left).trans htest.2.2⟩, ?_⟩
  set B : ℝ := (2 * R) ^ m * (Θ * (CΨ (i, j) / q ^ M)) with hB
  have hB0 : 0 ≤ B := by positivity
  have hall : ∀ L : List (Fin d), L.length ≤ m → ∀ u, |L.foldr coordinateDerivative
      (fun u => ringPiece χ 1 k (R • u) * Ψ (w - R • u)) u| ≤ B := by
    intro L hL u
    have hΨpt : ∀ L' : List (Fin d), L'.length ≤ L.length →
        |L'.foldr coordinateDerivative Ψ (w - R • u)| *
          (1 + euclideanNorm (w - R • u)) ^ M ≤ CΨ (i, j) :=
      fun L' hL' => hΨ (i, j) L' (hL'.trans hL) _
    have hone : (1 : ℝ) ≤ 1 + euclideanNorm (w - R • u) := by
      linarith [euclideanNorm_nonneg (w - R • u)]
    by_cases hz : 1 ≤ k ∧ euclideanNorm u < 1 / 4
    · have h := abs_foldr_coordinateDerivative_mul_comp_le L htest.1 hΨs w u hR1 le_rfl hC0
        (fun L' _ => by rw [hvan hz.1 u hz.2 L', abs_zero])
        (fun L' hL' => (le_mul_of_one_le_right (abs_nonneg _)
          (one_le_pow₀ hone)).trans (hΨpt L' hL'))
      rw [zero_mul, mul_zero] at h
      exact h.trans hB0
    · have hqle : q ≤ 1 + euclideanNorm (w - R • u) := by
        rw [hq, div_le_iff₀ (by positivity)]
        have ha := euclideanNorm_nonneg (w - R • u)
        rcases Nat.eq_zero_or_pos k with hk | hk
        · subst hk
          simp only [Nat.cast_zero, zero_add]
          nlinarith [mul_nonneg ha hsd]
        · have hu : 1 / 4 ≤ euclideanNorm u := not_lt.mp fun hlt => hz ⟨hk, hlt⟩
          have h1 := euclideanNorm_le_add_sub w (R • u)
          rw [euclideanNorm_smul_abs, abs_of_nonneg (by linarith)] at h1
          have h2 : (k : ℝ) + 1 ≤ R * euclideanNorm u := by
            rw [hR]
            nlinarith
          nlinarith [mul_nonneg ha hsd]
      have hF : ∀ L' : List (Fin d), L'.length ≤ L.length →
          |L'.foldr coordinateDerivative Ψ (w - R • u)| ≤ CΨ (i, j) / q ^ M := by
        intro L' hL'
        rw [le_div_iff₀ (by positivity)]
        exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hqpos.le hqle M)
          (abs_nonneg _)).trans (hΨpt L' hL')
      have h := abs_foldr_coordinateDerivative_mul_comp_le L htest.1 hΨs w u hR1 hΘ
        (by positivity) (fun L' hL' => hbd L' (hL'.trans hL) u) hF
      refine h.trans ?_
      rw [hB]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) hL) (by positivity)
  refine (integerSobolevTestNorm_le_of_forall_abs_le m hB0 hall).trans ?_
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hs1 : (0 : ℝ) < 1 + Real.sqrt d := by positivity
  have e1 : (2 * R) ^ m = 8 ^ m * ((k : ℝ) + 1) ^ m := by
    rw [hR, ← mul_pow]
    congr 1
    ring
  have e2 : CΨ (i, j) / q ^ M = CΨ (i, j) * (1 + Real.sqrt d) ^ M / ((k : ℝ) + 1) ^ M := by
    rw [hq, div_pow]
    field_simp
  have hmain : Kv * B = Kv * (8 ^ m * (Θ * (CΨ (i, j) * (1 + Real.sqrt d) ^ M))) *
      ((k : ℝ) + 1) ^ m / ((k : ℝ) + 1) ^ M := by
    rw [hB, e1, e2]
    ring
  rw [← hKv, hmain]
  have hfac : 0 ≤ ((k : ℝ) + 1) ^ m / ((k : ℝ) + 1) ^ M := by positivity
  have hle : Kv * (8 ^ m * (Θ * (CΨ (i, j) * (1 + Real.sqrt d) ^ M))) ≤
      1 + Kv * (8 ^ m * (Θ * (CS * (1 + Real.sqrt d) ^ M))) := by
    have : Kv * (8 ^ m * (Θ * (CΨ (i, j) * (1 + Real.sqrt d) ^ M))) ≤
        Kv * (8 ^ m * (Θ * (CS * (1 + Real.sqrt d) ^ M))) := by gcongr
    linarith
  calc Kv * (8 ^ m * (Θ * (CΨ (i, j) * (1 + Real.sqrt d) ^ M))) * ((k : ℝ) + 1) ^ m /
        ((k : ℝ) + 1) ^ M
      = Kv * (8 ^ m * (Θ * (CΨ (i, j) * (1 + Real.sqrt d) ^ M))) *
          (((k : ℝ) + 1) ^ m / ((k : ℝ) + 1) ^ M) := by ring
    _ ≤ (1 + Kv * (8 ^ m * (Θ * (CS * (1 + Real.sqrt d) ^ M)))) *
          (((k : ℝ) + 1) ^ m / ((k : ℝ) + 1) ^ M) := mul_le_mul_of_nonneg_right hle hfac
    _ = _ := by ring

/-- **Summation of the pieces** (step 4 of (6.11), the deterministic part): if the integral of
each piece of the partition of unity `ringPiece χ 1` against `G` is at most `b k`, with `b`
summable, then `|∫ G| ≤ ∑ b`. -/
theorem abs_integral_le_tsum_of_ringPiece {χ : Vec d → ℝ} {D : ℝ}
    (hχ : IsSpatialTest (originBall d 2) χ) (hχb : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hχ1 : ∀ x ∈ originBall d 1, χ x = 1) (hD : ∀ x, euclideanSq (gradient χ x) ≤ D ^ 2)
    {G : Vec d → ℝ} {b : ℕ → ℝ} (hb : Summable b)
    (hpiece : ∀ k, |∫ z, ringPiece χ 1 k z * G z| ≤ b k) : |∫ z, G z| ≤ ∑' k, b k := by
  have hb0 : ∀ k, 0 ≤ b k := fun k => (abs_nonneg _).trans (hpiece k)
  by_cases hG : Integrable G volume
  swap
  · rw [integral_undef hG, abs_zero]
    exact tsum_nonneg hb0
  have hcut : ∀ N : ℕ, Continuous (ringCutoff χ 1 N) ∧
      (∀ y, 0 ≤ ringCutoff χ 1 N y ∧ ringCutoff χ 1 N y ≤ 1) ∧
      ∀ y ∈ originBall d (2 * (((N : ℝ) + 1) * 1)), ringCutoff χ 1 N y = 1 := by
    intro N
    obtain ⟨h1, h2, h3, -⟩ := rescale_reference_spatial_cutoff
      (by positivity : (0 : ℝ) < ((N : ℝ) + 1) * 1) hχ hχb hχ1 hD
    exact ⟨h1.1.continuous, h2, h3⟩
  have habs : ∀ N y, |ringCutoff χ 1 N y| ≤ 1 := fun N y => by
    rw [abs_le]
    exact ⟨by linarith [((hcut N).2.1 y).1], ((hcut N).2.1 y).2⟩
  have hpc : ∀ k : ℕ, Continuous (ringPiece χ 1 k) ∧ ∀ y, |ringPiece χ 1 k y| ≤ 1 := by
    intro k
    cases k with
    | zero => exact ⟨(hcut 0).1, habs 0⟩
    | succ k =>
      refine ⟨(hcut (k + 1)).1.sub (hcut k).1, fun y => ?_⟩
      show |ringCutoff χ 1 (k + 1) y - ringCutoff χ 1 k y| ≤ 1
      rw [abs_le]
      constructor <;> linarith [((hcut (k + 1)).2.1 y).1, ((hcut (k + 1)).2.1 y).2,
        ((hcut k).2.1 y).1, ((hcut k).2.1 y).2]
  have hmulint : ∀ {ρ : Vec d → ℝ}, Continuous ρ → (∀ y, |ρ y| ≤ 1) →
      Integrable (fun z => ρ z * G z) volume := by
    intro ρ hρ hρ1
    refine hG.norm.mono' (hρ.aestronglyMeasurable.mul hG.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun z => ?_)
    rw [norm_mul, Real.norm_eq_abs]
    calc |ρ z| * ‖G z‖ ≤ 1 * ‖G z‖ := mul_le_mul_of_nonneg_right (hρ1 z) (norm_nonneg _)
      _ = ‖G z‖ := one_mul _
  have hsum : ∀ N : ℕ, ∫ z, ringCutoff χ 1 N z * G z =
      ∑ k ∈ Finset.range (N + 1), ∫ z, ringPiece χ 1 k z * G z := by
    intro N
    rw [← integral_finsetSum _ fun k _ => hmulint (hpc k).1 (hpc k).2]
    congr 1
    funext z
    rw [← sum_ringPiece χ 1 N z, Finset.sum_mul]
  have hbound : ∀ N : ℕ, |∫ z, ringCutoff χ 1 N z * G z| ≤ ∑' k, b k := by
    intro N
    rw [hsum N]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun k _ => hpiece k).trans ?_
    exact hb.sum_le_tsum _ fun k _ => hb0 k
  have hlim : Tendsto (fun N : ℕ => ∫ z, ringCutoff χ 1 N z * G z) atTop
      (nhds (∫ z, G z)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => ‖G z‖) (fun N => ?_)
      hG.norm (fun N => Filter.Eventually.of_forall fun z => ?_)
      (Filter.Eventually.of_forall fun z => ?_)
    · exact (hmulint (hcut N).1 (habs N)).aestronglyMeasurable
    · rw [norm_mul, Real.norm_eq_abs]
      calc |ringCutoff χ 1 N z| * ‖G z‖ ≤ 1 * ‖G z‖ :=
            mul_le_mul_of_nonneg_right (habs N z) (norm_nonneg _)
        _ = ‖G z‖ := one_mul _
    · obtain ⟨N₀, hN₀⟩ := exists_nat_gt (euclideanNorm z / 2)
      refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨N₀, fun N hN => ?_⟩)
      have hNz : z ∈ originBall d (2 * (((N : ℝ) + 1) * 1)) := by
        have h1 : euclideanNorm z < 2 * N₀ := by
          rw [div_lt_iff₀ (by norm_num)] at hN₀
          linarith
        have h2 : (N₀ : ℝ) ≤ N := by exact_mod_cast hN
        show euclideanNorm z < 2 * (((N : ℝ) + 1) * 1)
        linarith
      simp only [(hcut N).2.2 z hNz, one_mul]
  exact le_of_tendsto ((continuous_abs.tendsto _).comp hlim) (Filter.Eventually.of_forall hbound)

/-- **A piece as an average over the unit ball** (step 3 of (6.11), the change of variables
`z = R u`). -/
theorem integral_mul_eq_setAverage_originBall (ρ Ψ' H : Vec d → ℝ) {R : ℝ} (hR : 0 < R)
    (hsupp : ∀ u, u ∉ originBall d 1 → ρ (R • u) * Ψ' (R • u) = 0) :
    ∫ z, ρ z * (Ψ' z * H z) = R ^ d * (volume (originBall d 1)).toReal *
      ⨍ u in originBall d 1, H (R • u) * (ρ (R • u) * Ψ' (R • u)) ∂volume := by
  have h1 := Measure.integral_comp_smul (volume : Measure (Vec d))
    (fun z => ρ z * (Ψ' z * H z)) R
  rw [Module.finrank_fin_fun, smul_eq_mul, abs_of_pos (inv_pos.mpr (pow_pos hR d))] at h1
  have h2 : ∫ u in originBall d 1, H (R • u) * (ρ (R • u) * Ψ' (R • u)) =
      ∫ u, ρ (R • u) * (Ψ' (R • u) * H (R • u)) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun u hu => by rw [hsupp u hu, mul_zero])]
    exact integral_congr_ae (Filter.Eventually.of_forall fun u => by ring)
  have hV : (volume (originBall d 1)).toReal ≠ 0 :=
    (ENNReal.toReal_pos volume_originBall_pos.ne' volume_originBall_lt_top.ne).ne'
  have hRd : R ^ d ≠ 0 := (pow_pos hR d).ne'
  rw [setAverage_eq, smul_eq_mul, h2, h1, measureReal_def]
  field_simp

/-- **One piece through the `H^{-m}(B_1)` norm** (step 3 of (6.11)): if the `n`-th piece of
`Ψ(w - ·)`, read in the unit variable `u = z / (4(n+1))`, is a test function in `B_1` with
normalized `H^m` norm at most `C₂ (n+1)^m (n+1)^{-(m+d+2)}`, and `Z` bounds the normalized
`H^{-m}(B_1)` norm (0.29) of `g(ρ 4(n+1) ·)`, then the piece paired with `2 g(ρ ·)` is at most
`2 · 4^d |B_1| C₂ (n+1)^{-2} max(Z, 0)`. -/
private theorem abs_integral_ringPiece_le_of_negativeIntegerSobolevNorm {χ Ψ g gk : Vec d → ℝ}
    {m : ℕ} {C₂ ρ Z : ℝ} (hC₂ : 0 < C₂) (n : ℕ) (w : Vec d)
    (htest : IsSpatialTest (originBall d 1) (fun u =>
      ringPiece χ 1 n ((4 * ((n : ℝ) + 1)) • u) * Ψ (w - (4 * ((n : ℝ) + 1)) • u)))
    (hN : integerSobolevTestNorm m (originBall d 1) (fun u =>
      ringPiece χ 1 n ((4 * ((n : ℝ) + 1)) • u) * Ψ (w - (4 * ((n : ℝ) + 1)) • u)) ≤
        C₂ * ((n : ℝ) + 1) ^ m / ((n : ℝ) + 1) ^ (m + d + 2))
    (hgk : ∀ u, gk u = g (ρ • (4 * ((n : ℝ) + 1)) • u))
    (hk : negativeIntegerSobolevNorm m (originBall d 1) gk ≤ ENNReal.ofReal Z) :
    |∫ z, ringPiece χ 1 n z * (Ψ (w - z) * (2 * g (ρ • z)))| ≤
      2 * 4 ^ d * (volume (originBall d 1)).toReal * C₂ * (((n : ℝ) + 1) ^ 2)⁻¹ * max Z 0 := by
  have hVpos : 0 < (volume (originBall d 1)).toReal :=
    ENNReal.toReal_pos volume_originBall_pos.ne' volume_originBall_lt_top.ne
  have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hRpos : (0 : ℝ) < 4 * ((n : ℝ) + 1) := by positivity
  obtain ⟨ψt, hψt⟩ : ∃ ψt : Vec d → ℝ, ∀ u, ψt u =
      ringPiece χ 1 n ((4 * ((n : ℝ) + 1)) • u) * Ψ (w - (4 * ((n : ℝ) + 1)) • u) :=
    ⟨_, fun _ => rfl⟩
  have hψt' : ψt = fun u =>
      ringPiece χ 1 n ((4 * ((n : ℝ) + 1)) • u) * Ψ (w - (4 * ((n : ℝ) + 1)) • u) :=
    funext hψt
  rw [← hψt'] at htest hN
  obtain ⟨avg, havg⟩ : ∃ avg : ℝ,
      avg = ⨍ u in originBall d 1, gk u * ψt u ∂volume := ⟨_, rfl⟩
  have hsupp : ∀ u, u ∉ originBall d 1 →
      ringPiece χ 1 n ((4 * ((n : ℝ) + 1)) • u) *
        (fun z => Ψ (w - z)) ((4 * ((n : ℝ) + 1)) • u) = 0 := by
    intro u hu
    by_contra hne
    refine hu (htest.2.2 (subset_tsupport _ ?_))
    rw [Function.mem_support, hψt]
    exact hne
  have hF := integral_mul_eq_setAverage_originBall (ringPiece χ 1 n) (fun z => Ψ (w - z))
    (fun z => 2 * g (ρ • z)) hRpos hsupp
  have hpiece_eq : ∫ z, ringPiece χ 1 n z * (Ψ (w - z) * (2 * g (ρ • z))) =
      (4 * ((n : ℝ) + 1)) ^ d * (volume (originBall d 1)).toReal * (2 * avg) := by
    rw [hF]
    congr 1
    show (⨍ u in originBall d 1, 2 * g (ρ • (4 * ((n : ℝ) + 1)) • u) *
      (ringPiece χ 1 n ((4 * ((n : ℝ) + 1)) • u) * Ψ (w - (4 * ((n : ℝ) + 1)) • u))
        ∂volume) = 2 * avg
    have efun : (fun u : Vec d => 2 * g (ρ • (4 * ((n : ℝ) + 1)) • u) *
        (ringPiece χ 1 n ((4 * ((n : ℝ) + 1)) • u) * Ψ (w - (4 * ((n : ℝ) + 1)) • u))) =
        fun u => 2 * (gk u * ψt u) := by
      funext u
      rw [hgk, hψt]
      ring
    rw [efun, havg, setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul,
      integral_const_mul]
    ring
  have hNpos : 0 < C₂ * ((n : ℝ) + 1) ^ m / ((n : ℝ) + 1) ^ (m + d + 2) := by positivity
  have hdual := ofReal_abs_setAverage_mul_le_negativeIntegerSobolevNorm m gk htest hNpos hN
  rw [← havg] at hdual
  have hAavg : |avg| ≤ max Z 0 * (C₂ * ((n : ℝ) + 1) ^ m / ((n : ℝ) + 1) ^ (m + d + 2)) := by
    have h1 : ENNReal.ofReal |avg| ≤ ENNReal.ofReal (max Z 0 *
        (C₂ * ((n : ℝ) + 1) ^ m / ((n : ℝ) + 1) ^ (m + d + 2))) := by
      calc ENNReal.ofReal |avg| ≤ negativeIntegerSobolevNorm m (originBall d 1) gk *
            ENNReal.ofReal (C₂ * ((n : ℝ) + 1) ^ m / ((n : ℝ) + 1) ^ (m + d + 2)) := hdual
        _ ≤ ENNReal.ofReal (max Z 0) *
            ENNReal.ofReal (C₂ * ((n : ℝ) + 1) ^ m / ((n : ℝ) + 1) ^ (m + d + 2)) :=
            mul_le_mul' (hk.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))) le_rfl
        _ = _ := (ENNReal.ofReal_mul (le_max_right _ _)).symm
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (le_max_right _ _) hNpos.le)).mp h1
  have hRN : (4 * ((n : ℝ) + 1)) ^ d *
      (C₂ * ((n : ℝ) + 1) ^ m / ((n : ℝ) + 1) ^ (m + d + 2)) =
      4 ^ d * C₂ * (((n : ℝ) + 1) ^ 2)⁻¹ := by
    rw [mul_pow, pow_add, pow_add]
    field_simp
  have hfacpos : 0 < (4 * ((n : ℝ) + 1)) ^ d * (volume (originBall d 1)).toReal * 2 :=
    mul_pos (mul_pos (pow_pos hRpos d) hVpos) two_pos
  calc |∫ z, ringPiece χ 1 n z * (Ψ (w - z) * (2 * g (ρ • z)))|
      = (4 * ((n : ℝ) + 1)) ^ d * (volume (originBall d 1)).toReal * 2 * |avg| := by
        rw [hpiece_eq, show (4 * ((n : ℝ) + 1)) ^ d * (volume (originBall d 1)).toReal *
          (2 * avg) = ((4 * ((n : ℝ) + 1)) ^ d * (volume (originBall d 1)).toReal * 2) *
            avg by ring, abs_mul, abs_of_pos hfacpos]
    _ ≤ (4 * ((n : ℝ) + 1)) ^ d * (volume (originBall d 1)).toReal * 2 *
        (max Z 0 * (C₂ * ((n : ℝ) + 1) ^ m / ((n : ℝ) + 1) ^ (m + d + 2))) :=
        mul_le_mul_of_nonneg_left hAavg hfacpos.le
    _ = 2 * 4 ^ d * (volume (originBall d 1)).toReal * C₂ * (((n : ℝ) + 1) ^ 2)⁻¹ * max Z 0 := by
        linear_combination (2 * (volume (originBall d 1)).toReal * max Z 0) * hRN

end RingPieces

section FluxHessian

/-- The comparison series `∑ (n+1)^{-2}` of the sum over the pieces converges to a positive
number. -/
private theorem summable_inv_succ_sq :
    Summable (fun n : ℕ => (((n : ℝ) + 1) ^ 2)⁻¹) ∧ 0 < ∑' n : ℕ, (((n : ℝ) + 1) ^ 2)⁻¹ := by
  have h := (summable_nat_add_iff (f := fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) 1).mpr
    (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2))
  have hS : Summable (fun n : ℕ => (((n : ℝ) + 1) ^ 2)⁻¹) := by
    refine h.congr fun n => ?_
    rw [Nat.cast_add, Nat.cast_one]
  exact ⟨hS, hS.tsum_pos (fun n => by positivity) 0 (by positivity)⟩

/-- The linearized corrector of `e` has twice the gradient of the one of `e / 2`. -/
private theorem linearize_grad_eq_two_smul_half {d : ℕ} {K : ℝ}
    {P : Measure (CoefficientField d K)} (H : HomogenizationData P) (e : Vec d)
    (a : CoefficientField d K) (y : Vec d) :
    (H.linearize.corrector e).grad a y =
      (2 : ℝ) • (H.linearize.corrector ((1 / 2 : ℝ) • e)).grad a y := by
  rw [HomogenizationData.linearize_grad, HomogenizationData.linearize_grad, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [smul_smul]
  congr 1
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- The heat Hessian of a scalar component of the centered flux at a point is measurable in
the coefficient field. -/
private theorem measurable_abs_heatHessianConv_representativeFlux {d : ℕ} {K : ℝ}
    {P : Measure (CoefficientField d K)} {e : Vec d} (φ : Corrector P e) (T : ℝ)
    (i j k : Fin d) (x : Vec d) :
    Measurable (fun a => |heatHessianConv T i j (fun y => representativeFlux φ a y k) x|) := by
  unfold heatHessianConv
  have hker : Measurable (fun p : CoefficientField d K × Vec d =>
      coordinateDerivative j (coordinateDerivative i (euclideanHeatKernel T)) (x - p.2)) :=
    (contDiff_coordinateDerivative_top (contDiff_coordinateDerivative_top
      (contDiff_euclideanHeatKernel T) i) j).continuous.measurable.comp
      (measurable_const.sub measurable_snd)
  exact (((hker.mul (measurable_representativeFlux φ k)).stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure (Vec d)))).measurable).abs

/-- **(4.126) at a rate, in the normalized `H^{-m}(B_1)` norm (0.29)**: `O_q(C ε^β)` for the
rescaled gradient and flux of the corrector of every slope `|e| < 1`, with `C` chosen before the
law. `NegativeSobolevCorrectorAt` (`m > d/2`, `q = s`, `β = d/2`) and
`NegativeSobolevCorrectorBelow` (`m < d/2`, `q = 2 + δ`, `β = m`) have this form. -/
def NegativeSobolevCorrectorRate (d : ℕ) (K : ℝ) (m : ℕ) (q β C : ℝ) : Prop :=
  ∀ P : Measure (CoefficientField d K), LawHypotheses P →
    ∃ S : HomogenizationData P, ∀ e : Vec d, euclideanNorm e < 1 →
    ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∃ Z : CoefficientField d K → ℝ, Measurable Z ∧ OsBound P Z q (C * ε ^ β) ∧
        ∀ᵐ a ∂P,
          vectorNegativeIntegerSobolevNorm m (originBall d 1)
            (fun x => (S.corrector e).grad a (ε⁻¹ • x)) +
          vectorNegativeIntegerSobolevNorm m (originBall d 1)
            (fun x => (a (ε⁻¹ • x)).mulVec (e + (S.corrector e).grad a (ε⁻¹ • x)) -
              S.homogenized.mulVec e) ≤
          ENNReal.ofReal (Z a)

/-- **(6.11) from (4.126) at a rate** for each scalar component of the centered flux and all times
`t ≥ 1` (p. 246, "According to Theorem 4.24"): if Theorem 4.24 gives the rate
`O_q(C ε^β)` in the normalized `H^{−m}(B_1)` norm (`NegativeSobolevCorrectorRate`), then
`|∫ g_{e,k}(y) ∂_j∂_iΦ(t, x − y) dy| ≤ O_q(C t^{−1−β/2})`. Filled gap between (4.126) and (6.11),
one mark for both branches of (6.11): the rescaling `ε = t^{−1/2}`, one lattice shift by
stationarity, the pieces of `∂_j∂_iΦ(1, ·)` paired through (0.29) with the `H^{−m}(B_1)` norm of
the rescaled flux of the slope `e/2` (Theorem 4.24 at the scale `ε/(4(k+1))`, order `m`, rate
`ε^β`), and the sum of the pieces by Lemma A.4. The `k`-th summand is `≲ (k+1)^{d+m−M−β}`,
`M = m+d+2`, summable for `β ≥ 0`. The time enters only through `t > 0` and `√t ≥ 1`, which makes
every scale `ε/(4(k+1))` less than `1/2`. -/
theorem exists_corrector_flux_heatHessian_bound_of_rate (d : ℕ) (hd : 2 ≤ d) (K : ℝ) (hK : 1 < K)
    (m : ℕ) {q β C₁ : ℝ} (hq : 1 ≤ q) (hβ : 0 ≤ β) (hC₁ : 0 < C₁)
    (h424 : NegativeSobolevCorrectorRate d K m q β C₁) :
    ∃ C > 0, ∀ (P : Measure (CoefficientField d K)), LawHypotheses P →
      ∀ (e : Vec d), euclideanNorm e = 1 → ∀ (φ : Corrector P e)
        (i j k : Fin d) (x : Vec d) (T : ℝ), 1 ≤ T →
          OsBound P (fun a => |heatHessianConv T i j (fun y => representativeFlux φ a y k) x|)
            q (C * T ^ (-(1 + β / 2))) := by
  obtain ⟨χ, D, -, hχtest, hχb, hχ1, hχD⟩ := exists_nonnegative_reference_spatial_cutoff d
  obtain ⟨C₂, hC₂, hnorm⟩ :=
    exists_integerSobolevTestNorm_ringPiece_heatHessian_le hχtest hχb hχ1 hχD m (m + d + 2)
  have hVpos : 0 < (volume (originBall d 1)).toReal :=
    ENNReal.toReal_pos volume_originBall_pos.ne' volume_originBall_lt_top.ne
  obtain ⟨hS, hSpos⟩ := summable_inv_succ_sq
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = 2 * 4 ^ d * (volume (originBall d 1)).toReal * C₂ :=
    ⟨_, rfl⟩
  have hc₀pos : 0 < c₀ := by rw [hc₀]; exact mul_pos (mul_pos (by positivity) hVpos) hC₂
  refine ⟨c₀ * (∑' n : ℕ, (((n : ℝ) + 1) ^ 2)⁻¹) * C₁, mul_pos (mul_pos hc₀pos hSpos) hC₁, ?_⟩
  intro P hP e he φ i j k x T hT
  have : IsProbabilityMeasure P := hP.1
  obtain ⟨H₀, hH₀⟩ := h424 P hP
  have hT0 : 0 < T := by linarith
  obtain ⟨rT, hrT⟩ : ∃ rT : ℝ, rT = Real.sqrt T := ⟨_, rfl⟩
  have hrT1 : 1 ≤ rT := by rw [hrT]; exact Real.one_le_sqrt.mpr (by linarith)
  have hrT0 : 0 < rT := by linarith
  have hrTsq : rT⁻¹ ^ 2 = T⁻¹ := by rw [hrT, inv_pow, Real.sq_sqrt hT0.le]
  obtain ⟨e', he'⟩ : ∃ e' : Vec d, e' = (1 / 2 : ℝ) • e := ⟨_, rfl⟩
  have hee : e = (2 : ℝ) • e' := by rw [he', smul_smul]; norm_num
  have he'lt : euclideanNorm e' < 1 := by
    rw [he', euclideanNorm_smul_abs, he]
    norm_num
  obtain ⟨k₀, hk₀⟩ := exists_latticeShift_euclideanNorm_sub_le x
  obtain ⟨τ, hτ⟩ : ∃ τ : CoefficientField d K → CoefficientField d K,
      τ = translate (latticeShift k₀) := ⟨_, rfl⟩
  have hτmp : MeasurePreserving τ P P := by
    rw [hτ]; exact ⟨measurable_translateCoefficient _, hP.2.1 k₀⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Corrector P e', ψ = H₀.corrector e' := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : Mat d, A = H₀.homogenized := ⟨_, rfl⟩
  have h424' := hH₀ e' he'lt
  rw [← hψ, ← hA] at h424'
  obtain ⟨rk, hrk⟩ : ∃ rk : ℕ → ℝ, ∀ n, rk n = rT * (4 * ((n : ℝ) + 1)) := ⟨_, fun _ => rfl⟩
  have hrkT : ∀ n, rT ≤ rk n := fun n => by
    rw [hrk]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith [mul_nonneg hrT0.le hn]
  have hrkpos : ∀ n, 0 < rk n := fun n => hrT0.trans_le (hrkT n)
  have hrk4 : ∀ n, 4 ≤ rk n := fun n => by
    rw [hrk]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith [mul_nonneg hrT0.le hn]
  have hεlt : ∀ n, (rk n)⁻¹ < 1 / 2 := fun n =>
    lt_of_le_of_lt (inv_anti₀ (by norm_num) (hrk4 n)) (by norm_num)
  choose Z hZm hZos hZae using fun n => h424' (rk n)⁻¹ (inv_pos.mpr (hrkpos n)) (hεlt n)
  simp only [inv_inv] at hZae
  have hTp : 0 < T ^ (-β / 2) := Real.rpow_pos_of_pos hT0 _
  have hεpow : ∀ n, ((rk n)⁻¹) ^ β ≤ T ^ (-β / 2) := fun n => by
    have h1 : (rk n)⁻¹ ≤ rT⁻¹ := inv_anti₀ hrT0 (hrkT n)
    calc ((rk n)⁻¹) ^ β ≤ (rT⁻¹) ^ β :=
          Real.rpow_le_rpow (inv_nonneg.mpr (hrkpos n).le) h1 hβ
      _ = T ^ (-β / 2) := by
          rw [hrT, Real.sqrt_eq_rpow, ← Real.rpow_neg hT0.le, ← Real.rpow_mul hT0.le]
          congr 1
          ring
  have hmm : ∀ t : ℝ, max (max t 0) 0 = max t 0 := fun t => max_eq_left (le_max_right _ _)
  have hcn : ∀ n : ℕ, 0 < c₀ * (((n : ℝ) + 1) ^ 2)⁻¹ := fun n =>
    mul_pos hc₀pos (inv_pos.mpr (by positivity))
  have hXos : ∀ n : ℕ, OsBound P
      (fun a => c₀ * (((n : ℝ) + 1) ^ 2)⁻¹ * max (Z n (τ a)) 0) q
      (c₀ * (((n : ℝ) + 1) ^ 2)⁻¹ * (C₁ * T ^ (-β / 2))) := fun n => by
    have h0 := ((hZos n).comp_measurePreserving hτmp).mono_scale
      (mul_le_mul_of_nonneg_left (hεpow n) hC₁.le)
    have h1 : OsBound P (fun a => max (Z n (τ a)) 0) q (C₁ * T ^ (-β / 2)) :=
      ⟨h0.1.max measurable_const, h0.2.1, h0.2.2.1, by simpa only [hmm] using h0.2.2.2⟩
    exact h1.const_mul (hcn n)
  have hθsum : Summable
      (fun n : ℕ => c₀ * (((n : ℝ) + 1) ^ 2)⁻¹ * (C₁ * T ^ (-β / 2))) :=
    (hS.mul_left c₀).mul_right _
  have hθval : ∑' n : ℕ, c₀ * (((n : ℝ) + 1) ^ 2)⁻¹ * (C₁ * T ^ (-β / 2)) =
      c₀ * (∑' n : ℕ, (((n : ℝ) + 1) ^ 2)⁻¹) * (C₁ * T ^ (-β / 2)) := by
    rw [tsum_mul_right, tsum_mul_left]
  obtain ⟨hsumm, hY⟩ := osBound_tsum_of_summable_scale (P := P)
    (X := fun (n : ℕ) a => c₀ * (((n : ℝ) + 1) ^ 2)⁻¹ * max (Z n (τ a)) 0) hq
    (fun n a => mul_nonneg (hcn n).le (le_max_right _ _)) hθsum
    (by
      rw [hθval]
      exact mul_pos (mul_pos hc₀pos hSpos) (mul_pos hC₁ hTp)) hXos
  have hq_smul : Measure.QuasiMeasurePreserving (fun z : Vec d => rT • z) volume volume :=
    Measure.quasiMeasurePreserving_smul volume hrT0.ne'
  have hmain : ∀ᵐ a ∂P, |heatHessianConv T i j (fun y => representativeFlux φ a y k) x| ≤
      T⁻¹ * ∑' n : ℕ, c₀ * (((n : ℝ) + 1) ^ 2)⁻¹ * max (Z n (τ a)) 0 := by
    filter_upwards [ae_heatFormulaHypotheses_representativeFlux_printed hd hK hP he φ,
      φ.ae_grad_eq hd hK.le hP (H₀.linearize.corrector e),
      ψ.ae_grad_eq hd hK.le hP (H₀.linearize.corrector e'), ψ.stationary k₀,
      ae_all_iff.mpr fun n => hτmp.quasiMeasurePreserving.ae (hZae n), hsumm]
      with a ha h2 h3 h4 h5 hsm
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (A.mulVec e) k - (meanFlux φ) k := ⟨_, rfl⟩
    obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : Vec d → ℝ,
        Ψ = coordinateDerivative j (coordinateDerivative i (euclideanHeatKernel 1)) := ⟨_, rfl⟩
    obtain ⟨G, hG⟩ : ∃ G : CoefficientField d K → Vec d → ℝ,
        ∀ b y, G b y = ((b y).mulVec (e' + ψ.grad b y) - A.mulVec e') k :=
      ⟨_, fun _ _ => rfl⟩
    -- the constant drops out, and the pairing is rescaled to time one
    have heq := heatHessianConv_add_const hT0 i j x
      ((ha.moments k).integrable_heatHessian_mul hT0 i j (ha.measurable k) x) (-c)
    have hresc := heatHessianConv_eq_rescale hT0 i j
      (fun y => representativeFlux φ a y k + -c) x
    rw [← hrT, ← hΨ] at hresc
    -- the flux of `e` is twice the flux of `e / 2`
    have hFae : ∀ᵐ y ∂(volume : Measure (Vec d)),
        representativeFlux φ a y k + -c = 2 * G a y := by
      filter_upwards [representativeFlux_ae_eq φ a, h2, h3] with y hy h2y h3y
      have hrep : representativeFlux φ a y k =
          ((a y).mulVec (e + φ.grad a y)) k - (meanFlux φ) k := by
        rw [hy]
        rfl
      have e2 : e + φ.grad a y = (2 : ℝ) • (e' + ψ.grad a y) := by
        rw [h2y, linearize_grad_eq_two_smul_half H₀ e a y, ← he', ← h3y, smul_add, ← hee]
      have hA1 : ((a y).mulVec (e + φ.grad a y)) k =
          2 * ((a y).mulVec (e' + ψ.grad a y)) k := by
        rw [e2, Matrix.mulVec_smul]
        rfl
      have hA2 : (A.mulVec e) k = 2 * (A.mulVec e') k := by
        have h : A.mulVec e = (2 : ℝ) • A.mulVec e' := by rw [← Matrix.mulVec_smul, ← hee]
        rw [h]
        rfl
      rw [hG, hrep, hc, Pi.sub_apply, hA1, hA2]
      ring
    -- stationarity: one lattice shift
    have hstat : ∀ᵐ y ∂(volume : Measure (Vec d)),
        G a (y + latticeShift k₀) = G (τ a) y := by
      filter_upwards [h4] with y hy
      have hτy : (τ a) y = a (y + latticeShift k₀) := by
        rw [hτ]
        show a.field (latticeShift k₀ + y) = a.field (y + latticeShift k₀)
        rw [add_comm]
      rw [hG, hG, hy, hτy, hτ]
    obtain ⟨w, hw⟩ : ∃ w : Vec d, w = rT⁻¹ • (x - latticeShift k₀) := ⟨_, rfl⟩
    obtain ⟨v, hv⟩ : ∃ v : Vec d, v = rT⁻¹ • latticeShift k₀ := ⟨_, rfl⟩
    have hwn : euclideanNorm w ≤ Real.sqrt d := by
      rw [hw, euclideanNorm_smul_abs, abs_of_pos (inv_pos.mpr hrT0)]
      calc rT⁻¹ * euclideanNorm (x - latticeShift k₀) ≤ 1 * Real.sqrt d :=
            mul_le_mul (inv_le_one_of_one_le₀ hrT1) hk₀ (euclideanNorm_nonneg _) zero_le_one
        _ = Real.sqrt d := one_mul _
    have hI : ∫ z, Ψ (rT⁻¹ • x - z) * (representativeFlux φ a (rT • z) k + -c) =
        ∫ z, Ψ (w - z) * (2 * G (τ a) (rT • z)) := by
      calc ∫ z, Ψ (rT⁻¹ • x - z) * (representativeFlux φ a (rT • z) k + -c)
          = ∫ z, Ψ (rT⁻¹ • x - z) * (2 * G a (rT • z)) :=
            integral_congr_ae (by
              filter_upwards [hq_smul.ae hFae] with z hz
              have hz' : representativeFlux φ a (rT • z) k + -c = 2 * G a (rT • z) := hz
              rw [hz'])
        _ = ∫ z, Ψ (rT⁻¹ • x - (z + v)) * (2 * G a (rT • (z + v))) :=
            (integral_add_right_eq_self
              (fun z => Ψ (rT⁻¹ • x - z) * (2 * G a (rT • z))) v).symm
        _ = ∫ z, Ψ (w - z) * (2 * G (τ a) (rT • z)) :=
            integral_congr_ae (by
              filter_upwards [hq_smul.ae hstat] with z hz
              have hz' : G a (rT • z + latticeShift k₀) = G (τ a) (rT • z) := hz
              have e1 : rT⁻¹ • x - (z + v) = w - z := by
                rw [hw, hv, smul_sub]
                abel
              have e2 : rT • (z + v) = rT • z + latticeShift k₀ := by
                rw [hv, smul_add, smul_inv_smul₀ hrT0.ne']
              rw [e1, e2, hz'])
    -- each piece by Theorem 4.24 at the origin
    -- each piece by Theorem 4.24 at the origin
    have hpieces : ∀ n : ℕ,
        |∫ z, ringPiece χ 1 n z * (Ψ (w - z) * (2 * G (τ a) (rT • z)))| ≤
          c₀ * (((n : ℝ) + 1) ^ 2)⁻¹ * max (Z n (τ a)) 0 := by
      intro n
      obtain ⟨htest, hN⟩ := hnorm i j n w hwn
      rw [← hΨ] at htest hN
      rw [hc₀]
      refine abs_integral_ringPiece_le_of_negativeIntegerSobolevNorm hC₂ n w htest hN
        (gk := fun u => ((τ a (rk n • u)).mulVec (e' + ψ.grad (τ a) (rk n • u)) -
          A.mulVec e') k) (fun u => by rw [hG, smul_smul, ← hrk n]) ?_
      refine le_trans ?_ (le_trans le_add_self (h5 n))
      unfold vectorNegativeIntegerSobolevNorm
      exact Finset.single_le_sum (f := fun l : Fin d =>
        negativeIntegerSobolevNorm m (originBall d 1) (fun u =>
          ((τ a (rk n • u)).mulVec (e' + ψ.grad (τ a) (rk n • u)) - A.mulVec e') l))
        (fun _ _ => zero_le) (Finset.mem_univ k)
    have hfinal := abs_integral_le_tsum_of_ringPiece hχtest hχb hχ1 hχD
      (G := fun z => Ψ (w - z) * (2 * G (τ a) (rT • z))) hsm hpieces
    rw [← heq, hresc, hI, abs_mul, abs_of_nonneg (by positivity), hrTsq]
    exact mul_le_mul_of_nonneg_left hfinal (inv_nonneg.mpr hT0.le)
  have hfin : OsBound P (fun a => |heatHessianConv T i j
      (fun y => representativeFlux φ a y k) x|) q
      (T⁻¹ * ∑' n : ℕ, c₀ * (((n : ℝ) + 1) ^ 2)⁻¹ * (C₁ * T ^ (-β / 2))) :=
    (hY.const_mul (inv_pos.mpr hT0)).of_le_ae
      (measurable_abs_heatHessianConv_representativeFlux φ T i j k x) hmain
  have hscale : T⁻¹ * (∑' n : ℕ, c₀ * (((n : ℝ) + 1) ^ 2)⁻¹ * (C₁ * T ^ (-β / 2))) =
      c₀ * (∑' n : ℕ, (((n : ℝ) + 1) ^ 2)⁻¹) * C₁ * T ^ (-(1 + β / 2)) := by
    rw [hθval, show -(1 + β / 2) = -1 + -β / 2 by ring, Real.rpow_add hT0,
      Real.rpow_neg_one]
    ring
  rw [hscale] at hfin
  exact hfin

/-- **The `O_s` branch of (6.11)** for each scalar component of the centered flux and all times
`t ≥ 1` (p. 246, "According to Theorem 4.24"):
`|∫ g_{e,k}(y) ∂_j∂_iΦ(t, x − y) dy| ≤ O_s(C t^{−1−d/4})`. Theorem 4.24, (4.126) with
`α = m = d > d/2` and `p = 2`, as printed (`negativeSobolevCorrectorAt_holds`), gives the rate
`O_{max(1,s)}(C ε^{d/2})`; the filled gap between (4.126) and (6.11) is
`exists_corrector_flux_heatHessian_bound_of_rate` at `m = d`, `β = d/2`. -/
theorem exists_corrector_flux_heatHessian_bound_of_one_le' (d : ℕ) (hd : 2 ≤ d)
    (K s : ℝ) (hK : 1 < K) (hs : 0 < s) (hs₂ : s < 2) :
    ∃ C > 0, ∀ (P : Measure (CoefficientField d K)), LawHypotheses P →
      ∀ (e : Vec d), euclideanNorm e = 1 → ∀ (φ : Corrector P e)
        (i j k : Fin d) (x : Vec d) (T : ℝ), 1 ≤ T →
          OsBound P (fun a => |heatHessianConv T i j (fun y => representativeFlux φ a y k) x|)
            s (C * T ^ (-(1 + (d : ℝ) / 4))) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  obtain ⟨C₁, hC₁, h424⟩ := negativeSobolevCorrectorAt_holds d hd K (max 1 s) hK
    (zero_lt_one.trans_le (le_max_left _ _)) (max_lt (by norm_num) hs₂) d (by linarith)
  obtain ⟨C, hC, h⟩ := exists_corrector_flux_heatHessian_bound_of_rate d hd K hK d
    (le_max_left 1 s) (by positivity) hC₁ h424
  refine ⟨(2 * Real.exp 1 - 1) ^ s⁻¹ * C,
    mul_pos (Real.rpow_pos_of_pos (by linarith [Real.add_one_le_exp (1 : ℝ)]) _) hC,
    fun P hP e he φ i j k x T hT => ?_⟩
  have : IsProbabilityMeasure P := hP.1
  have hb := (h P hP e he φ i j k x T hT).mono_exponent hs (le_max_right 1 s)
  rw [show -(1 + (d : ℝ) / 2 / 2) = -(1 + (d : ℝ) / 4) by ring] at hb
  simpa only [mul_assoc] using hb

/-- **The `O_s` branch of (6.11)** for times `t ≥ 2`: the case `t ≥ 2` of
`exists_corrector_flux_heatHessian_bound_of_one_le'`. -/
theorem exists_corrector_flux_heatHessian_bound (d : ℕ) (hd : 2 ≤ d)
    (K s : ℝ) (hK : 1 < K) (hs : 0 < s) (hs₂ : s < 2) :
    ∃ C > 0, ∀ (P : Measure (CoefficientField d K)), LawHypotheses P →
      ∀ (e : Vec d), euclideanNorm e = 1 → ∀ (φ : Corrector P e)
        (i j k : Fin d) (x : Vec d) (T : ℝ), 2 ≤ T →
          OsBound P (fun a => |heatHessianConv T i j (fun y => representativeFlux φ a y k) x|)
            s (C * T ^ (-(1 + (d : ℝ) / 4))) := by
  obtain ⟨C, hC, h⟩ := exists_corrector_flux_heatHessian_bound_of_one_le' d hd K s hK hs hs₂
  exact ⟨C, hC, fun P hP e he φ i j k x T hT => h P hP e he φ i j k x T (by linarith)⟩

end FluxHessian

end QSH
