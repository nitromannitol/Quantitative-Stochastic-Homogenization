import QuantitativeStochasticHomogenization.AppB.H2Statements
import QuantitativeStochasticHomogenization.AppB.H2Energy
import QuantitativeStochasticHomogenization.AppB.InteriorH2
import QuantitativeStochasticHomogenization.AppB.HalfBallH2Normal
import QuantitativeStochasticHomogenization.AppB.C11FlatteningH2
import QuantitativeStochasticHomogenization.AppB.C11ChartCover

/-!
# Proposition B.18 on `C^{1,1}` domains: local `H²` bounds

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Appendix B, Proposition B.18 (global `H²` estimate) for `-∇·A∇` on bounded `C^{1,1}` domains, by
the route of Grisvard, *Elliptic Problems in Nonsmooth Domains*, 2.4.2.5: local `H²` bounds near
every point of `Ū`, at interior points from Lemma B.17 and at boundary points by flattening the
boundary in a `C^{1,1}` chart and the `H²` estimate at a flat boundary. The bounds are assembled in
`AppB/PropositionB18C11.lean`.

* `IsLocalH2Bound U Λ V C`: for every constant symmetric `A` with ellipticity `[1, Λ]`, every
  solution `ψ ∈ H¹₀(U)` of `-∇·(A∇ψ) = h` in `U` is in `H²(U ∩ V)` with
  `‖ψ‖_{H²(U ∩ V)} ≤ C (‖ψ‖_{L²(U)} + ‖∇ψ‖_{L²(U)} + ‖h‖_{L²(U)})`.
* `exists_isLocalH2Bound_of_mem`: a local bound near a point of `U` (interior estimate on a ball).
* `exists_isLocalH2Bound_of_mem_frontier`: a local bound near a boundary point of a `C^{1,1}`
  domain. In a chart ball `B_ρ(x)` let `η` be a cutoff equal to `1` on `B_{ρ/4}(x)` and supported in
  `B_ρ(x)`; then `ηψ ∈ H¹₀(U ∩ B_ρ(x))`, and `w = (ηψ) ∘ Ψ` (`Ψ = chartUnflatten`) is in `H¹₀` of
  the flattened set. On a half ball `B_R(Φ x) ∩ {y_i > 0}` that `Ψ` maps into `B_{ρ/4}(x)`, `w`
  solves `-∇·(B∇w) = c h∘Ψ` with `B = c DΦ A DΦᵀ` and `c = 2(1 + dM²)`; `B` is symmetric, elliptic
  with constants `[1, c²Λ]` and Lipschitz, and `w` vanishes on the flat part. The `H²` estimate at a
  flat boundary gives `w ∈ H²` on the half ball of radius `R/2`, and the flattening `Φ` brings this
  back to a neighborhood of `x` in `U`, where `ηψ = ψ`.

All constants depend on `U`, `d`, `Λ` and the chart, not on `A`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **A local `H²` bound near `V`.** For every constant symmetric `A` with
`|ξ|² ≤ ξ·Aξ ≤ Λ|ξ|²`, every `h ∈ L²(U)` and every `ψ ∈ H¹₀(U)` with `-∇·(A∇ψ) = h` in `U`, the
function `ψ` is in `H²(U ∩ V)` with
`‖ψ‖_{H²(U ∩ V)} ≤ C (‖ψ‖_{L²(U)} + ‖∇ψ‖_{L²(U)} + ‖h‖_{L²(U)})`. -/
def IsLocalH2Bound (U : Set (Vec d)) (Λ : ℝ) (V : Set (Vec d)) (C : ℝ) : Prop :=
  ∀ A : Mat d, A.transpose = A →
    (∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (A.mulVec ξ) ∧ dot ξ (A.mulVec ξ) ≤ Λ * euclideanSq ξ) →
    ∀ h : Vec d → ℝ, MemLp h 2 (volume.restrict U) →
    ∀ (ψ : Vec d → ℝ) (Dψ : Vec d → Vec d), H01 U ψ Dψ →
      HasWeakDivergence U (fun x => A.mulVec (Dψ x)) (fun x => -h x) →
      ∃ D2ψ : Fin d → Vec d → Vec d, IsW2p (U ∩ V) 2 ψ Dψ D2ψ ∧
        w2pNorm (U ∩ V) 2 ψ Dψ D2ψ ≤ ENNReal.ofReal C *
          (eLpNorm ψ 2 (volume.restrict U) +
            eLpNorm (fun x => euclideanNorm (Dψ x)) 2 (volume.restrict U) +
            eLpNorm h 2 (volume.restrict U))

/-! ## Elementary facts -/

private theorem c11l_continuous_euclideanNorm : Continuous (euclideanNorm : Vec d → ℝ) := by
  have : Continuous fun v : Vec d => Real.sqrt (∑ i, v i * v i) :=
    Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ =>
      (continuous_apply i).mul (continuous_apply i))
  exact this

private theorem c11l_euclideanNorm_nonneg (v : Vec d) : 0 ≤ euclideanNorm v := Real.sqrt_nonneg _

private theorem c11l_sq_euclideanNorm (v : Vec d) : euclideanNorm v ^ 2 = euclideanSq v :=
  Real.sq_sqrt (euclideanSq_nonneg v)

private theorem c11l_norm_le_euclideanNorm (v : Vec d) : ‖v‖ ≤ euclideanNorm v :=
  (pi_norm_le_iff_of_nonneg (c11l_euclideanNorm_nonneg v)).2 fun k =>
    norm_apply_le_euclideanNorm v k

private theorem c11l_isOpen_ball (z : Vec d) (r : ℝ) : IsOpen (ball z r) :=
  isOpen_lt (c11l_continuous_euclideanNorm.comp (continuous_id.sub continuous_const))
    continuous_const

private theorem c11l_ball_subset (z : Vec d) (r : ℝ) : ball z r ⊆ Metric.ball z r :=
  fun y hy => by
    rw [Metric.mem_ball, dist_eq_norm]
    exact (c11l_norm_le_euclideanNorm _).trans_lt hy

private theorem c11l_mem_ball_self {z : Vec d} {r : ℝ} (hr : 0 < r) : z ∈ ball z r := by
  show euclideanNorm (z - z) < r
  simpa [euclideanNorm, euclideanSq, dot] using hr

private theorem c11l_dot_smul (c : ℝ) (u v : Vec d) : dot u (c • v) = c * dot u v := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- `|A v| ≤ (∑_{ab} |A_{ab}|) |v|`. -/
private theorem c11l_euclideanNorm_mulVec_le_sum_abs (A : Mat d) (v : Vec d) :
    euclideanNorm (A *ᵥ v) ≤ (∑ a, ∑ b, |A a b|) * euclideanNorm v := by
  have hle : ∀ w : Vec d, euclideanNorm w ≤ ∑ a, |w a| := fun w => by
    rw [euclideanNorm, Real.sqrt_le_iff]
    refine ⟨Finset.sum_nonneg fun a _ => abs_nonneg _, ?_⟩
    have h := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun a => |w a|)
      fun a _ => abs_nonneg _
    simp only [sq_abs] at h
    simpa [euclideanSq, dot, pow_two] using h
  refine (hle _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Finset.sum_mul]
  calc |(A *ᵥ v) a| = |∑ b, A a b * v b| := by simp [Matrix.mulVec, dotProduct]
    _ ≤ ∑ b, |A a b * v b| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ b, |A a b| * euclideanNorm v := Finset.sum_le_sum fun b _ => by
        rw [abs_mul, ← Real.norm_eq_abs (v b)]
        exact mul_le_mul_of_nonneg_left (norm_apply_le_euclideanNorm v b) (abs_nonneg _)

/-- A weak divergence identity on `O` is kept under multiplication by a constant, for fields and
sources that agree with the scaled ones on `O`. -/
private theorem c11l_hasWeakDivergence_smul {O : Set (Vec d)} (hO : MeasurableSet O)
    {F F' : Vec d → Vec d} {f f' : Vec d → ℝ} (c : ℝ) (H : HasWeakDivergence O F f)
    (hF : ∀ y ∈ O, F' y = c • F y) (hf : ∀ y ∈ O, f' y = c * f y) :
    HasWeakDivergence O F' f' := by
  obtain ⟨hFl, hfl, hint⟩ := H
  refine ⟨fun k => ?_, ?_, fun φ hφ => ?_⟩
  · exact LocallyIntegrableOn.congr
      (ae_restrict_of_forall_mem hO fun y hy => by simp [hF y hy]) ((hFl k).smul c)
  · exact LocallyIntegrableOn.congr
      (ae_restrict_of_forall_mem hO fun y hy => by simp [hf y hy]) (hfl.smul c)
  · have e1 : ∫ x in O, dot (F' x) (gradient φ x) = ∫ x in O, c * dot (F x) (gradient φ x) :=
      setIntegral_congr_fun hO fun y hy => by
        simp only [hF y hy, dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
    have e2 : ∫ x in O, f' x * φ x = ∫ x in O, c * (f x * φ x) :=
      setIntegral_congr_fun hO fun y hy => by simp only [hf y hy, mul_assoc]
    rw [e1, e2, integral_const_mul, integral_const_mul, hint φ hφ, mul_neg]

/-- `∫_V f² ≤ C (∫_W |G|² + ∫_W g²)` gives `‖f‖_{L²(V)} ≤ √C (‖G‖_{L²(W)} + ‖g‖_{L²(W)})`. -/
private theorem c11l_eLpNorm_le_of_integral_sq_le {V W : Set (Vec d)} {f : Vec d → ℝ}
    (hf : MemLp f 2 (volume.restrict V)) {G : Vec d → Vec d} {g : Vec d → ℝ}
    (hG : MemLp (fun x => euclideanNorm (G x)) 2 (volume.restrict W))
    (hg : MemLp g 2 (volume.restrict W)) {C : ℝ} (hC : 0 ≤ C)
    (h : ∫ x in V, f x ^ 2 ≤ C * ((∫ x in W, euclideanSq (G x)) + ∫ x in W, g x ^ 2)) :
    eLpNorm f 2 (volume.restrict V) ≤ ENNReal.ofReal (Real.sqrt C) *
      (eLpNorm (fun x => euclideanNorm (G x)) 2 (volume.restrict W) +
        eLpNorm g 2 (volume.restrict W)) := by
  have ha : ∫ x in W, euclideanSq (G x) = ∫ x in W, euclideanNorm (G x) ^ 2 := by
    congr 1; funext x; rw [c11l_sq_euclideanNorm]
  rw [ha] at h
  have ha0 : 0 ≤ ∫ x in W, euclideanNorm (G x) ^ 2 := integral_nonneg fun x => sq_nonneg _
  have hb0 : 0 ≤ ∫ x in W, g x ^ 2 := integral_nonneg fun x => sq_nonneg _
  rw [eLpNorm_two_eq_ofReal_sqrt_integral_sq hG, eLpNorm_two_eq_ofReal_sqrt_integral_sq hg,
    ← ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
    ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  set a := ∫ x in W, euclideanNorm (G x) ^ 2
  set b := ∫ x in W, g x ^ 2
  have hab : a + b ≤ (Real.sqrt a + Real.sqrt b) ^ 2 := by
    nlinarith [Real.sq_sqrt ha0, Real.sq_sqrt hb0,
      mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]
  have hkey : C * (a + b) ≤ (Real.sqrt C * (Real.sqrt a + Real.sqrt b)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hC]
    exact mul_le_mul_of_nonneg_left hab hC
  have := eLpNorm_two_le_of_integral_sq_le hf (h.trans hkey)
  rwa [Real.sqrt_sq (by positivity)] at this

/-- The `W^{2,2}` norm from bounds on its three parts. -/
private theorem c11l_w2pNorm_le {O : Set (Vec d)} {u : Vec d → ℝ} {Du : Vec d → Vec d}
    {D2u : Fin d → Vec d → Vec d} {S : ℝ≥0∞} {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h0 : eLpNorm u 2 (volume.restrict O) ≤ ENNReal.ofReal a * S)
    (h1 : ∀ k, eLpNorm (fun x => Du x k) 2 (volume.restrict O) ≤ ENNReal.ofReal b * S)
    (h2 : ∀ k j, eLpNorm (fun x => D2u k x j) 2 (volume.restrict O) ≤ ENNReal.ofReal c * S) :
    w2pNorm O 2 u Du D2u ≤ ENNReal.ofReal (a + d * b + d ^ 2 * c) * S := by
  have e : ENNReal.ofReal (a + d * b + d ^ 2 * c) =
      ENNReal.ofReal a + (d : ℝ≥0∞) * ENNReal.ofReal b +
        (d : ℝ≥0∞) ^ 2 * ENNReal.ofReal c := by
    rw [ENNReal.ofReal_add (p := a + d * b) (q := d ^ 2 * c) (by positivity) (by positivity),
      ENNReal.ofReal_add (p := a) (q := d * b) ha (by positivity),
      ENNReal.ofReal_mul (p := (d : ℝ)) (Nat.cast_nonneg d),
      ENNReal.ofReal_mul (p := (d : ℝ) ^ 2) (by positivity),
      ENNReal.ofReal_pow (Nat.cast_nonneg d), ENNReal.ofReal_natCast]
  unfold w2pNorm
  calc _ ≤ ENNReal.ofReal a * S + ∑ _k : Fin d, ENNReal.ofReal b * S +
        ∑ _k : Fin d, ∑ _j : Fin d, ENNReal.ofReal c * S :=
        add_le_add (add_le_add h0 (Finset.sum_le_sum fun k _ => h1 k))
          (Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun j _ => h2 k j)
    _ = ENNReal.ofReal (a + d * b + d ^ 2 * c) * S := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [e]
        ring

/-! ## Transport through the chart -/

section Chart

variable {Q : Mat d} {i : Fin d} {γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ}
  {W : Set ({j : Fin d // j ≠ i} → ℝ)}

private theorem c11l_eLpNorm_comp (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) (hW : IsOpen W)
    (hγ : DifferentiableOn ℝ γ W) {V : Set (Vec d)} (hV : MeasurableSet V)
    (hVW : V ⊆ chartDomain Q i W) {E : Type*} [NormedAddCommGroup E] {g : Vec d → E}
    (hg : AEStronglyMeasurable g (volume.restrict V)) :
    eLpNorm (fun y => g (chartUnflatten Q i γ y)) 2
        (volume.restrict (chartUnflatten Q i γ ⁻¹' V)) =
      eLpNorm g 2 (volume.restrict V) := by
  have hmap := map_restrict_preimage_chartUnflatten hQ hW hγ hV hVW
  rw [← hmap] at hg ⊢
  exact (eLpNorm_map_measure hg (aemeasurable_chartUnflatten hQ hW hγ hV hVW)).symm

private theorem c11l_memLp_comp (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) (hW : IsOpen W)
    (hγ : DifferentiableOn ℝ γ W) {V : Set (Vec d)} (hV : MeasurableSet V)
    (hVW : V ⊆ chartDomain Q i W) {g : Vec d → ℝ} (hg : MemLp g 2 (volume.restrict V)) :
    MemLp (fun y => g (chartUnflatten Q i γ y)) 2
      (volume.restrict (chartUnflatten Q i γ ⁻¹' V)) := by
  rw [← map_restrict_preimage_chartUnflatten hQ hW hγ hV hVW] at hg
  exact hg.comp_of_map (aemeasurable_chartUnflatten hQ hW hγ hV hVW)

/-- The flattened coefficient `B = c DΦ A DΦᵀ`, `c = 2(1 + dM²)`, of a constant symmetric `A`
with ellipticity `[1, Λ]`: `|ξ|² ≤ ξ·Bξ`, `|Bξ| ≤ c²Λ|ξ|`, and `B` is Lipschitz. -/
private theorem c11l_flattenedCoefficient_bounds (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {M L₁ Λ : ℝ} (hΛ : 0 ≤ Λ) (hM0 : 0 ≤ M) (hM : ∀ k, ∀ p ∈ W, |shearSlope i γ k p| ≤ M)
    (hL : ∀ y ∈ chartFlatDomain i W, ∀ z ∈ chartFlatDomain i W, ∀ a b : Fin d,
      |shearMatrix i γ y a b - shearMatrix i γ z a b| ≤ L₁ * ‖y - z‖) (hL₁ : 0 ≤ L₁)
    {A : Mat d} (hAt : A.transpose = A)
    (hA : ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (A.mulVec ξ) ∧ dot ξ (A.mulVec ξ) ≤ Λ * euclideanSq ξ) :
    (∀ y ∈ chartFlatDomain i W, ∀ ξ : Vec d, euclideanSq ξ ≤
      dot ξ (((2 * (1 + d * M ^ 2)) • flattenedCoefficient Q i γ (fun _ => A) y) *ᵥ ξ)) ∧
    (∀ y ∈ chartFlatDomain i W, ∀ ξ : Vec d,
      euclideanNorm (((2 * (1 + d * M ^ 2)) • flattenedCoefficient Q i γ (fun _ => A) y) *ᵥ ξ) ≤
        2 * (1 + d * M ^ 2) * (2 * (1 + d * M ^ 2) * Λ) * euclideanNorm ξ) ∧
    (∀ y ∈ chartFlatDomain i W, ∀ y' ∈ chartFlatDomain i W, ∀ ξ : Vec d,
      euclideanNorm (((2 * (1 + d * M ^ 2)) • flattenedCoefficient Q i γ (fun _ => A) y -
        (2 * (1 + d * M ^ 2)) • flattenedCoefficient Q i γ (fun _ => A) y') *ᵥ ξ) ≤
        d ^ 2 * (2 * (1 + d * M ^ 2) * (2 * d ^ 4 * Λ * (1 + M) * L₁)) * euclideanNorm (y - y') *
          euclideanNorm ξ) := by
  set c : ℝ := 2 * (1 + d * M ^ 2) with hcdef
  have hc0 : 0 < c := by rw [hcdef]; positivity
  have hdot : ∀ (B : Mat d) (ξ : Vec d), dot ξ ((c • B) *ᵥ ξ) = c * dot ξ (B *ᵥ ξ) :=
    fun B ξ => by rw [Matrix.smul_mulVec, c11l_dot_smul]
  have hell : ∀ y ∈ chartFlatDomain i W, ∀ ξ : Vec d,
      euclideanSq ξ ≤ c * dot ξ (flattenedCoefficient Q i γ (fun _ => A) y *ᵥ ξ) ∧
      dot ξ (flattenedCoefficient Q i γ (fun _ => A) y *ᵥ ξ) ≤ c * Λ * euclideanSq ξ :=
    fun y hy ξ => flattenedCoefficient_elliptic hQ (A := fun _ => A)
      (fun k => hM k (coordsExcept i y) hy) (fun ξ => hA ξ) ξ
  refine ⟨fun y hy ξ => by rw [hdot]; exact (hell y hy ξ).1, fun y hy ξ => ?_,
    fun y hy y' hy' ξ => ?_⟩
  · refine euclideanNorm_mulVec_le_of_abs_dot_le ?_ (mul_nonneg hc0.le (mul_nonneg hc0.le hΛ))
      (fun u => ?_) ξ
    · rw [Matrix.transpose_smul, flattenedCoefficient_transpose i γ (fun _ => hAt) y]
    · have h1 := hell y hy u
      have h2 : 0 ≤ dot u (flattenedCoefficient Q i γ (fun _ => A) y *ᵥ u) := by
        nlinarith [h1.1, euclideanSq_nonneg u]
      rw [hdot, abs_of_nonneg (mul_nonneg hc0.le h2)]
      calc c * dot u (flattenedCoefficient Q i γ (fun _ => A) y *ᵥ u)
          ≤ c * (c * Λ * euclideanSq u) := mul_le_mul_of_nonneg_left h1.2 hc0.le
        _ = c * (c * Λ) * euclideanSq u := by ring
  · have hAab : ∀ a b, |A a b| ≤ Λ := abs_apply_le_of_dot_le hAt hΛ
      (fun v => (euclideanSq_nonneg v).trans (hA v).1) (fun v => (hA v).2)
    set K : ℝ := 2 * d ^ 4 * Λ * (1 + M) * L₁ with hKdef
    have hK : 0 ≤ K := by
      rw [hKdef]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hΛ) (by linarith)) hL₁
    have hent : ∀ a b, |(c • flattenedCoefficient Q i γ (fun _ => A) y -
        c • flattenedCoefficient Q i γ (fun _ => A) y') a b| ≤ c * K * ‖y - y'‖ := fun a b => by
      rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
        ← mul_sub, abs_mul, abs_of_nonneg hc0.le]
      exact (mul_le_mul_of_nonneg_left (abs_flattenedCoefficient_sub_le hQ hM hL hAab hy hy' a b)
        hc0.le).trans_eq (by rw [hKdef]; ring)
    have hξ := c11l_euclideanNorm_nonneg ξ
    calc _ ≤ (∑ a, ∑ b, |(c • flattenedCoefficient Q i γ (fun _ => A) y -
            c • flattenedCoefficient Q i γ (fun _ => A) y') a b|) * euclideanNorm ξ :=
          c11l_euclideanNorm_mulVec_le_sum_abs _ ξ
      _ ≤ (∑ _a : Fin d, ∑ _b : Fin d, c * K * ‖y - y'‖) * euclideanNorm ξ :=
          mul_le_mul_of_nonneg_right
            (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hent a b) hξ
      _ = d ^ 2 * (c * K) * ‖y - y'‖ * euclideanNorm ξ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ ≤ d ^ 2 * (c * K) * euclideanNorm (y - y') * euclideanNorm ξ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (c11l_norm_le_euclideanNorm _) (mul_nonneg (by positivity) (mul_nonneg hc0.le hK))) hξ

end Chart

/-! ## Interior points -/

/-- **A local `H²` bound at an interior point** (Lemma B.17 for constant coefficients): near a
point of the open set `U`, from the interior estimate on a ball `B_r(x) ⊆ U`. -/
theorem exists_isLocalH2Bound_of_mem {U : Set (Vec d)} (hUo : IsOpen U) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    {x : Vec d} (hx : x ∈ U) :
    ∃ V : Set (Vec d), ∃ C : ℝ, IsOpen V ∧ x ∈ V ∧ 0 ≤ C ∧ IsLocalH2Bound U Λ V C := by
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hUo x hx
  have hbU : ball x r ⊆ U := (c11l_ball_subset x r).trans hrU
  have hbU' : volume.restrict (ball x r) ≤ volume.restrict U := Measure.restrict_mono hbU le_rfl
  set C₃ : ℝ := 8 + 4 * ((4 * Λ ^ 2 + 7) * (64 / r) ^ 2 + 3 * 0 ^ 2) with hC₃def
  have hC₃ : 0 ≤ C₃ := by rw [hC₃def]; positivity
  refine ⟨ball x (r / 2), 1 + d * 1 + d ^ 2 * Real.sqrt C₃, c11l_isOpen_ball x (r / 2),
    c11l_mem_ball_self (by positivity), by positivity, ?_⟩
  unfold IsLocalH2Bound
  intro A hAt hA h hh ψ Dψ hψ hdiv
  have hbdd : ∀ ξ : Vec d, euclideanNorm (A *ᵥ ξ) ≤ Λ * euclideanNorm ξ :=
    euclideanNorm_mulVec_le_of_abs_dot_le hAt hΛ fun u => by
      rw [abs_of_nonneg ((euclideanSq_nonneg u).trans (hA u).1)]; exact (hA u).2
  obtain ⟨D2, hD2, hint⟩ := exists_isW2p_ball_of_hasWeakDivergence (Λ := Λ) (L := 0) (z := x) hr
    (B := fun _ => A) (fun _ _ ξ => (hA ξ).1) (fun _ _ ξ => hbdd ξ)
    (fun _ _ _ _ ξ => by simp [euclideanNorm, euclideanSq, dot])
    ⟨hψ.1.mono_measure hbU', hψ.2.1.mono_measure hbU', hψ.2.2.1.mono hbU⟩
    (hh.mono_measure hbU') (hdiv.mono' hbU)
  refine ⟨D2, hD2.mono inter_subset_right, ?_⟩
  set S := eLpNorm ψ 2 (volume.restrict U) +
    eLpNorm (fun x => euclideanNorm (Dψ x)) 2 (volume.restrict U) +
    eLpNorm h 2 (volume.restrict U) with hSdef
  have hsubU : volume.restrict (U ∩ ball x (r / 2)) ≤ volume.restrict U :=
    Measure.restrict_mono inter_subset_left le_rfl
  have hDψn := memLp_euclideanNorm_of_memLp_two hψ.2.1
  refine c11l_w2pNorm_le zero_le_one zero_le_one (Real.sqrt_nonneg _) ?_ (fun k => ?_)
    (fun k j => ?_)
  · rw [ENNReal.ofReal_one, one_mul]
    exact (eLpNorm_mono_measure _ hsubU).trans (le_add_right (le_add_right le_rfl))
  · rw [ENNReal.ofReal_one, one_mul]
    calc _ ≤ eLpNorm (fun y => euclideanNorm (Dψ y)) 2 (volume.restrict (U ∩ ball x (r / 2))) :=
          eLpNorm_mono_real ((continuous_apply k).comp_aestronglyMeasurable
            (hψ.2.1.aestronglyMeasurable.mono_measure hsubU)) fun y => norm_apply_le_euclideanNorm (Dψ y) k
      _ ≤ eLpNorm (fun y => euclideanNorm (Dψ y)) 2 (volume.restrict U) :=
          eLpNorm_mono_measure _ hsubU
      _ ≤ S := le_add_right (le_add_left le_rfl)
  · calc _ ≤ eLpNorm (fun y => D2 k y j) 2 (volume.restrict (ball x (r / 2))) :=
          eLpNorm_mono_measure _ (Measure.restrict_mono inter_subset_right le_rfl)
      _ ≤ ENNReal.ofReal (Real.sqrt C₃) *
            (eLpNorm (fun y => euclideanNorm (Dψ y)) 2 (volume.restrict (ball x r)) +
              eLpNorm h 2 (volume.restrict (ball x r))) :=
          c11l_eLpNorm_le_of_integral_sq_le ((hD2.2 k).2.1.eval j) (hDψn.mono_measure hbU')
            (hh.mono_measure hbU') hC₃ (hint k j)
      _ ≤ ENNReal.ofReal (Real.sqrt C₃) * S := by
          refine mul_le_mul_of_nonneg_left ((add_le_add (eLpNorm_mono_measure _ hbU')
            (eLpNorm_mono_measure _ hbU')).trans ?_) zero_le
          rw [hSdef, add_assoc]
          exact le_add_self

/-! ## Boundary points -/

/-- **A local `H²` bound at a boundary point of a `C^{1,1}` domain** (Grisvard 2.4.2.5): flatten
the boundary in a chart ball, apply the `H²` estimate at a flat boundary to the flattened
equation, and come back with the flattening. -/
theorem exists_isLocalH2Bound_of_mem_frontier {U : Set (Vec d)} (hU : IsCkAlphaDomain 1 1 U)
    {Λ : ℝ} (hΛ : 0 ≤ Λ) {x : Vec d} (hx : x ∈ frontier U) :
    ∃ V : Set (Vec d), ∃ C : ℝ, IsOpen V ∧ x ∈ V ∧ 0 ≤ C ∧ IsLocalH2Bound U Λ V C := by
  have hUo : IsOpen U := hU.1
  obtain ⟨M, L, ρ, Q, i, γ, W, hρ, hQ, hW, hmaps, hγ11, hγd, hM, hL, hUN⟩ :=
    exists_c11ChartBall hU hx
  have hγ1 : ContDiffOn ℝ 1 γ W := by exact_mod_cast hγ11.1
  have hγc : ContinuousOn γ W := hγd.continuousOn
  have hMs : ∀ k, ∀ p ∈ W, |shearSlope i γ k p| ≤ (M : ℝ) :=
    abs_shearSlope_le_of_norm_fderiv_le hM
  have hLs : ∀ k, LipschitzOnWith L (shearSlope i γ k) W := lipschitzOnWith_shearSlope hL
  obtain ⟨L₁, hL₁, hL₁S⟩ := exists_abs_shearMatrix_sub_le hγ11
  have hBall : Metric.ball x ρ ⊆ chartDomain Q i W := fun y hy => hmaps hy
  have hball4 : Metric.ball x (ρ / 4) ⊆ Metric.ball x ρ := Metric.ball_subset_ball (by linarith)
  -- the cutoff `η`, equal to `1` on `B_{ρ/4}(x)`
  obtain ⟨η, hηin, hηout⟩ : ∃ η : ContDiffBump x, η.rIn = ρ / 4 ∧ η.rOut = ρ / 2 :=
    ⟨⟨ρ / 4, ρ / 2, by positivity, by linarith⟩, rfl, rfl⟩
  have hηt : tsupport (⇑η) ⊆ Metric.ball x ρ := by
    rw [η.tsupport_eq, hηout]; exact Metric.closedBall_subset_ball (by linarith)
  have hη1 : ∀ y ∈ Metric.ball x (ρ / 4), η y = 1 ∧ gradient (⇑η) y = 0 := by
    intro y hy
    have he := η.eventuallyEq_one_of_mem_ball (by rwa [hηin])
    have h0 : fderiv ℝ (⇑η) y = 0 := he.fderiv_eq.trans (fderiv_const_apply (1 : ℝ))
    refine ⟨he.eq_of_nhds, funext fun k => ?_⟩
    show fderiv ℝ (⇑η) y (unitVector k) = 0
    rw [h0]; rfl
  -- the flattened center and a half ball mapped into `B_{ρ/4}(x)`
  set z := chartFlatten Q i γ x with hz
  have hΨz : chartUnflatten Q i γ z = x := chartUnflatten_chartFlatten hQ i γ x
  obtain ⟨R, hR, hRsub⟩ := Metric.isOpen_iff.1
    (isOpen_preimage_chartUnflatten hQ hW hγc Metric.isOpen_ball (hball4.trans hBall)) z
    (by rw [mem_preimage, hΨz]; exact Metric.mem_ball_self (by positivity))
  have hRΨ : ∀ y ∈ ball z R, chartUnflatten Q i γ y ∈ Metric.ball x (ρ / 4) :=
    fun y hy => hRsub (c11l_ball_subset z R hy)
  -- `U` in flattened coordinates is the upper half space
  have hposΦ : ∀ y ∈ U ∩ Metric.ball x ρ, 0 < chartFlatten Q i γ y i := fun y hy => by
    have := (hUN.subset hy).2
    rw [chartFlatten_apply_self]; linarith
  have hmemU : ∀ y, chartUnflatten Q i γ y ∈ Metric.ball x ρ → 0 < y i →
      chartUnflatten Q i γ y ∈ U := fun y hy hpos => by
    have h1 := chartFlatten_apply_self Q i γ (chartUnflatten Q i γ y)
    rw [chartFlatten_chartUnflatten hQ] at h1
    exact (hUN.symm.subset ⟨hy, by linarith⟩).1
  have hposΨ : ∀ y, chartUnflatten Q i γ y ∈ U ∩ Metric.ball x ρ → 0 < y i := fun y hy => by
    have h1 := chartFlatten_apply_self Q i γ (chartUnflatten Q i γ y)
    rw [chartFlatten_chartUnflatten hQ] at h1
    have := (hUN.subset hy).2
    linarith
  -- the sets
  set V := U ∩ Metric.ball x ρ with hVdef
  have hVo : IsOpen V := hUo.inter Metric.isOpen_ball
  have hVW : V ⊆ chartDomain Q i W := inter_subset_right.trans hBall
  have hVU : volume.restrict V ≤ volume.restrict U := Measure.restrict_mono inter_subset_left le_rfl
  set P := chartUnflatten Q i γ ⁻¹' V with hPdef
  have hPW : P ⊆ chartFlatDomain i W := preimage_chartUnflatten_subset hQ hVW
  set O := ball z R ∩ {y : Vec d | 0 < y i} with hOdef
  set O2 := ball z (R / 2) ∩ {y : Vec d | 0 < y i} with hO2def
  have hhalf : IsOpen {y : Vec d | 0 < y i} := isOpen_lt continuous_const (continuous_apply i)
  have hOo : IsOpen O := (c11l_isOpen_ball z R).inter hhalf
  have hO2o : IsOpen O2 := (c11l_isOpen_ball z (R / 2)).inter hhalf
  have hO2O : O2 ⊆ O := inter_subset_inter_left _ fun y (hy : euclideanNorm (y - z) < R / 2) =>
    (show euclideanNorm (y - z) < R by linarith)
  have hOP : O ⊆ P := fun y hy => ⟨hmemU y (hball4 (hRΨ y hy.1)) hy.2, hball4 (hRΨ y hy.1)⟩
  have hOP' : volume.restrict O ≤ volume.restrict P := Measure.restrict_mono hOP le_rfl
  have hO2P' : volume.restrict O2 ≤ volume.restrict P := Measure.restrict_mono (hO2O.trans hOP) le_rfl
  -- the neighborhood of `x`
  set Vx := Metric.ball x (ρ / 4) ∩ (chartDomain Q i W ∩ chartFlatten Q i γ ⁻¹' ball z (R / 2))
    with hVxdef
  have hVxo : IsOpen Vx := Metric.isOpen_ball.inter
    ((continuousOn_chartFlatten Q hγc).isOpen_inter_preimage (isOpen_chartDomain Q i hW)
      (c11l_isOpen_ball z (R / 2)))
  have hxVx : x ∈ Vx := ⟨Metric.mem_ball_self (by positivity), hBall (Metric.mem_ball_self hρ),
    c11l_mem_ball_self (by positivity)⟩
  have hVxO2 : U ∩ Vx ⊆ chartFlatten Q i γ ⁻¹' O2 := fun y hy =>
    ⟨hy.2.2.2, hposΦ y ⟨hy.1, hball4 hy.2.1⟩⟩
  -- the constants
  set c : ℝ := 2 * (1 + d * (M : ℝ) ^ 2) with hcdef
  have hc0 : 0 ≤ c := by rw [hcdef]; positivity
  obtain ⟨C₄, hC₄, hH4⟩ := exists_isW2p_halfBall_of_hasWeakDivergence i z hR (c * (c * Λ))
    (d ^ 2 * (c * (2 * d ^ 4 * Λ * (1 + M) * L₁)))
  set K : ℝ := 1 + d ^ 2 * (1 + (M : ℝ)) + d ^ 4 * (1 + (M : ℝ)) ^ 2 + d ^ 4 * (L : ℝ) with hKdef
  have hK0 : 0 ≤ K := by rw [hKdef]; positivity
  set C' : ℝ := 1 + d * Real.sqrt c + d ^ 2 * (Real.sqrt C₄ * (Real.sqrt c + c)) with hC'def
  have hC'0 : 0 ≤ C' := by
    rw [hC'def]
    exact add_nonneg (add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg d) (Real.sqrt_nonneg c)))
      (mul_nonneg (pow_nonneg (Nat.cast_nonneg d) 2)
        (mul_nonneg (Real.sqrt_nonneg C₄) (add_nonneg (Real.sqrt_nonneg c) hc0)))
  refine ⟨Vx, K * C', hVxo, hxVx, mul_nonneg hK0 hC'0, ?_⟩
  unfold IsLocalH2Bound
  intro A hAt hA h hh ψ Dψ hψ hdiv
  obtain ⟨hBcoer, hBbdd, hBLip⟩ := c11l_flattenedCoefficient_bounds hQ hΛ M.coe_nonneg hMs hL₁S
    hL₁ hAt hA
  -- `ηψ` and its flattening `w`
  have hψV : H01 V (fun y => η y * ψ y) (fun y => η y • Dψ y + ψ y • gradient (⇑η) y) :=
    hψ.smooth_mul_of_subset η.contDiff η.hasCompactSupport inter_subset_left
      (fun y hy => ⟨hy.2, hηt hy.1⟩)
  set w : Vec d → ℝ := fun y => η (chartUnflatten Q i γ y) * ψ (chartUnflatten Q i γ y)
    with hwdef
  set Dw : Vec d → Vec d := fun y => (chartUnflattenJacobian Q i γ y)ᵀ *ᵥ
    (η (chartUnflatten Q i γ y) • Dψ (chartUnflatten Q i γ y) +
      ψ (chartUnflatten Q i γ y) • gradient (⇑η) (chartUnflatten Q i γ y)) with hDwdef
  have hw : H01 P w Dw := H01.comp_chartUnflatten hQ hW hγ1 hMs hVo hVW hψV
  have hwO : ∀ y ∈ O, w y = ψ (chartUnflatten Q i γ y) ∧
      Dw y = (chartUnflattenJacobian Q i γ y)ᵀ *ᵥ Dψ (chartUnflatten Q i γ y) := fun y hy => by
    obtain ⟨h1, h2⟩ := hη1 _ (hRΨ y hy.1)
    constructor
    · simp only [hwdef, h1, one_mul]
    · simp only [hDwdef, h1, h2, one_smul, smul_zero, add_zero]
  -- the flattened equation on the half ball
  have hdivP := HasWeakDivergence.comp_chartUnflatten_mulVec hQ hW hγ1 hVo hVW (A := fun _ => A)
    (hdiv.mono' inter_subset_left)
  have hdivO : HasWeakDivergence O
      (fun y => (c • flattenedCoefficient Q i γ (fun _ => A) y) *ᵥ Dw y)
      (fun y => -(c * h (chartUnflatten Q i γ y))) :=
    c11l_hasWeakDivergence_smul hOo.measurableSet c (hdivP.mono' hOP)
      (fun y hy => by rw [(hwO y hy).2, Matrix.smul_mulVec]) (fun y _ => by ring)
  have hcut : ∀ η' : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) η' → HasCompactSupport η' →
      tsupport η' ⊆ ball z R →
      H01 O (fun y => η' y * w y) (fun y => η' y • Dw y + w y • gradient η' y) :=
    fun η' h1 h2 h3 => hw.smooth_mul_of_subset h1 h2 hOP fun y hy => ⟨h3 hy.1, hposΨ y hy.2⟩
  have hhP : MemLp (fun y => h (chartUnflatten Q i γ y)) 2 (volume.restrict P) :=
    c11l_memLp_comp hQ hW hγd hVo.measurableSet hVW (hh.mono_measure hVU)
  have hh' : MemLp (fun y => c * h (chartUnflatten Q i γ y)) 2 (volume.restrict O) :=
    (hhP.const_mul c).mono_measure hOP'
  obtain ⟨D2w, hD2w, hint⟩ := hH4 (fun y => c • flattenedCoefficient Q i γ (fun _ => A) y) w Dw
    (fun y => c * h (chartUnflatten Q i γ y))
    (fun y hy ξ => hBcoer y (hPW (hOP hy)) ξ) (fun y hy ξ => hBbdd y (hPW (hOP hy)) ξ)
    (fun y hy y' hy' ξ => hBLip y (hPW (hOP hy)) y' (hPW (hOP hy')) ξ)
    ⟨hw.1.mono_measure hOP', hw.2.1.mono_measure hOP', hw.2.2.1.mono hOP⟩ hcut hh' hdivO
  -- the bounds on the half ball
  set S := eLpNorm ψ 2 (volume.restrict U) +
    eLpNorm (fun x => euclideanNorm (Dψ x)) 2 (volume.restrict U) +
    eLpNorm h 2 (volume.restrict U) with hSdef
  have hw0 : eLpNorm w 2 (volume.restrict O2) ≤ ENNReal.ofReal 1 * S := by
    rw [ENNReal.ofReal_one, one_mul]
    calc eLpNorm w 2 (volume.restrict O2) ≤ eLpNorm w 2 (volume.restrict P) :=
          eLpNorm_mono_measure _ hO2P'
      _ = eLpNorm (fun y => η y * ψ y) 2 (volume.restrict V) :=
          c11l_eLpNorm_comp hQ hW hγd hVo.measurableSet hVW hψV.1.aestronglyMeasurable
      _ ≤ ENNReal.ofReal 1 * eLpNorm ψ 2 (volume.restrict V) :=
          eLpNorm_mul_le_of_forall_norm_le (hψ.1.aestronglyMeasurable.mono_measure hVU) η.continuous fun y => by
            rw [Real.norm_of_nonneg η.nonneg]; exact η.le_one
      _ ≤ eLpNorm ψ 2 (volume.restrict U) := by
          rw [ENNReal.ofReal_one, one_mul]; exact eLpNorm_mono_measure _ hVU
      _ ≤ S := le_add_right (le_add_right le_rfl)
  have hDwpt : ∀ y ∈ O, euclideanNorm (Dw y) ≤
      Real.sqrt c * euclideanNorm (Dψ (chartUnflatten Q i γ y)) := fun y hy => by
    rw [(hwO y hy).2]
    have h1 := euclideanSq_chartUnflattenJacobian_transpose_mulVec_le hQ
      (fun k => hMs k (coordsExcept i y) (hPW (hOP hy))) (Dψ (chartUnflatten Q i γ y))
    unfold euclideanNorm
    rw [← Real.sqrt_mul hc0]
    exact Real.sqrt_le_sqrt h1
  have hDψn := memLp_euclideanNorm_of_memLp_two hψ.2.1
  have hEw : eLpNorm (fun y => euclideanNorm (Dw y)) 2 (volume.restrict O) ≤
      ENNReal.ofReal (Real.sqrt c) * S := by
    calc _ ≤ ENNReal.ofReal (Real.sqrt c) * eLpNorm
            (fun y => euclideanNorm (Dψ (chartUnflatten Q i γ y))) 2 (volume.restrict O) :=
          eLpNorm_le_mul_eLpNorm_of_ae_le_mul
            ((memLp_euclideanNorm_of_memLp_two hw.2.1).aestronglyMeasurable.mono_measure hOP')
            (ae_restrict_of_forall_mem hOo.measurableSet fun y hy => by
              rw [Real.norm_of_nonneg (c11l_euclideanNorm_nonneg _),
                Real.norm_of_nonneg (c11l_euclideanNorm_nonneg _)]
              exact hDwpt y hy) 2
      _ ≤ ENNReal.ofReal (Real.sqrt c) * eLpNorm
            (fun y => euclideanNorm (Dψ (chartUnflatten Q i γ y))) 2 (volume.restrict P) :=
          mul_le_mul_of_nonneg_left (eLpNorm_mono_measure _ hOP') zero_le
      _ = ENNReal.ofReal (Real.sqrt c) *
            eLpNorm (fun y => euclideanNorm (Dψ y)) 2 (volume.restrict V) := by
          rw [c11l_eLpNorm_comp hQ hW hγd hVo.measurableSet hVW (hDψn.aestronglyMeasurable.mono_measure hVU)]
      _ ≤ ENNReal.ofReal (Real.sqrt c) * S :=
          mul_le_mul_of_nonneg_left ((eLpNorm_mono_measure _ hVU).trans
            (le_add_right (le_add_left le_rfl))) zero_le
  have hw1 : ∀ k, eLpNorm (fun y => Dw y k) 2 (volume.restrict O2) ≤
      ENNReal.ofReal (Real.sqrt c) * S := fun k =>
    calc _ ≤ eLpNorm (fun y => euclideanNorm (Dw y)) 2 (volume.restrict O2) :=
          eLpNorm_mono_real ((continuous_apply k).comp_aestronglyMeasurable
            (hw.2.1.aestronglyMeasurable.mono_measure hO2P')) fun y => norm_apply_le_euclideanNorm (Dw y) k
      _ ≤ eLpNorm (fun y => euclideanNorm (Dw y)) 2 (volume.restrict O) :=
          eLpNorm_mono_measure _ (Measure.restrict_mono hO2O le_rfl)
      _ ≤ _ := hEw
  have hhO : eLpNorm (fun y => c * h (chartUnflatten Q i γ y)) 2 (volume.restrict O) ≤
      ENNReal.ofReal c * S :=
    calc _ ≤ ENNReal.ofReal c * eLpNorm (fun y => h (chartUnflatten Q i γ y)) 2
            (volume.restrict O) :=
          eLpNorm_mul_le_of_forall_norm_le (ζ := fun _ => c) (hhP.aestronglyMeasurable.mono_measure hOP')
            continuous_const fun _ => (Real.norm_of_nonneg hc0).le
      _ ≤ ENNReal.ofReal c * eLpNorm (fun y => h (chartUnflatten Q i γ y)) 2
            (volume.restrict P) :=
          mul_le_mul_of_nonneg_left (eLpNorm_mono_measure _ hOP') zero_le
      _ = ENNReal.ofReal c * eLpNorm h 2 (volume.restrict V) := by
          rw [c11l_eLpNorm_comp hQ hW hγd hVo.measurableSet hVW (hh.aestronglyMeasurable.mono_measure hVU)]
      _ ≤ ENNReal.ofReal c * S :=
          mul_le_mul_of_nonneg_left ((eLpNorm_mono_measure _ hVU).trans le_add_self) zero_le
  have hw2 : ∀ k j, eLpNorm (fun y => D2w k y j) 2 (volume.restrict O2) ≤
      ENNReal.ofReal (Real.sqrt C₄ * (Real.sqrt c + c)) * S := fun k j => by
    refine (c11l_eLpNorm_le_of_integral_sq_le ((hD2w.2 k).2.1.eval j)
      (memLp_euclideanNorm_of_memLp_two (hw.2.1.mono_measure hOP')) hh' hC₄ (hint k j)).trans ?_
    rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), mul_assoc,
      ENNReal.ofReal_add (Real.sqrt_nonneg _) hc0, add_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add hEw hhO) zero_le
  have hwnorm : w2pNorm O2 2 w Dw D2w ≤ ENNReal.ofReal C' * S :=
    c11l_w2pNorm_le zero_le_one (Real.sqrt_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (add_nonneg (Real.sqrt_nonneg _) hc0)) hw0 hw1 hw2
  -- back through the flattening
  obtain ⟨D2u, hD2u, hD2un⟩ :=
    IsW2p.comp_chartFlatten hQ hW hγ1 hMs hLs hO2o (hO2O.trans (hOP.trans hPW)) hD2w
  have e1 : (fun y => w (chartFlatten Q i γ y)) = fun y => η y * ψ y := by
    funext y; simp only [hwdef, chartUnflatten_chartFlatten hQ]
  have e2 : (fun y => (chartFlattenJacobian Q i γ (chartFlatten Q i γ y))ᵀ *ᵥ
      Dw (chartFlatten Q i γ y)) = fun y => η y • Dψ y + ψ y • gradient (⇑η) y := by
    funext y
    have hJ := chartUnflattenJacobian_mul_chartFlattenJacobian hQ i γ (chartFlatten Q i γ y)
    simp only [hDwdef, chartUnflatten_chartFlatten hQ]
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hJ, Matrix.transpose_one,
      Matrix.one_mulVec]
  rw [e1, e2] at hD2u hD2un
  have hUVx : MeasurableSet (U ∩ Vx) := (hUo.inter hVxo).measurableSet
  have hae1 : (fun y => η y * ψ y) =ᵐ[volume.restrict (U ∩ Vx)] ψ :=
    ae_restrict_of_forall_mem hUVx fun y hy => by simp [(hη1 y hy.2.1).1]
  have hae2 : (fun y => η y • Dψ y + ψ y • gradient (⇑η) y) =ᵐ[volume.restrict (U ∩ Vx)] Dψ :=
    ae_restrict_of_forall_mem hUVx fun y hy => by simp [(hη1 y hy.2.1).1, (hη1 y hy.2.1).2]
  refine ⟨D2u, (hD2u.mono hVxO2).congr_ae hae1 hae2 fun k => Filter.EventuallyEq.rfl, ?_⟩
  calc w2pNorm (U ∩ Vx) 2 ψ Dψ D2u = w2pNorm (U ∩ Vx) 2 (fun y => η y * ψ y)
        (fun y => η y • Dψ y + ψ y • gradient (⇑η) y) D2u :=
        (w2pNorm_congr_ae hae1 hae2 fun k => Filter.EventuallyEq.rfl).symm
    _ ≤ w2pNorm (chartFlatten Q i γ ⁻¹' O2) 2 (fun y => η y * ψ y)
        (fun y => η y • Dψ y + ψ y • gradient (⇑η) y) D2u := w2pNorm_mono hVxO2 _ _ _
    _ ≤ ENNReal.ofReal K * w2pNorm O2 2 w Dw D2w := hD2un
    _ ≤ ENNReal.ofReal K * (ENNReal.ofReal C' * S) := mul_le_mul_of_nonneg_left hwnorm zero_le
    _ = ENNReal.ofReal (K * C') * S := by rw [ENNReal.ofReal_mul hK0, mul_assoc]

end QSH
