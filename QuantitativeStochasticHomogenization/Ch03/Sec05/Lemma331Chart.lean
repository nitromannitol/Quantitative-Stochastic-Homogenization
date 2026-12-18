import QuantitativeStochasticHomogenization.Ch03.Sec05.GraphCylinder
import QuantitativeStochasticHomogenization.Ch03.Sec05.BoundaryStarShaped

/-!
# Lemma 3.31: the sandwich domains in the class `G_η` (gap erratum L331-unif)

Let `U` be a `C^{1,γ}` domain with `0 ∈ ∂U`, `γ > 0`. In the chart `(Q, i, γ_U)` at `0` with
`∇γ_U(0) = 0` (`exists_c1HolderChartBall_fderiv_eq_zero`) there is `T > 0` such that for every
`t ∈ (0, T]` the graph cylinder `V_t` of side `3/10` of `ψ_t(z) = (2t)⁻¹ γ_U(2t · clamp(z))`
(`clamp` the coordinatewise projection onto `[-3/10, 3/10]`, so that `ψ_t` is globally Lipschitz)
satisfies (`exists_graphCylinder_sandwich`):
* `V_t ∈ G_{1/20}` of side `3/10`: `ψ_t(0) = 0` and `ψ_t` is `1/20`-Lipschitz, since
  `|∇γ_U(z)| ≤ H|z|^γ ≤ H(3t/5)^γ ≤ 1/20` on the cube of half-side `3t/5`;
* `V_t` is open and `V_t ⊆ B_{7/16} ⊆ □_0`;
* `B_{t/2} ∩ U ⊆ 2t V_t ⊆ B_{7t/8} ∩ U` (the sandwich);
* `|B_{t/16}| ≤ |B_{t/2} ∩ U|` (`exists_starShaped_ball_inter`), for the volume ratios.

Moreover `t⁻¹W_t` lies in one class, so the
constants of Theorem 2.18 on the class do not depend on `t`.
-/

open MeasureTheory Set
open scoped Matrix
open scoped NNReal Pointwise
open QSH.BoundaryChartNormal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The coordinatewise projection onto the cube `[-r, r]^ι`. -/
def clampCoords {ι : Type*} (r : ℝ) (z : ι → ℝ) : ι → ℝ := fun k => max (-r) (min r (z k))

theorem clampCoords_eq_self {ι : Type*} [Fintype ι] {r : ℝ} {z : ι → ℝ} (hz : ‖z‖ ≤ r) :
    clampCoords r z = z := by
  funext k
  have h := (norm_le_pi_norm z k).trans hz
  rw [Real.norm_eq_abs, abs_le] at h
  simp only [clampCoords]
  rw [min_eq_right h.2, max_eq_right h.1]

theorem norm_clampCoords_le {ι : Type*} [Fintype ι] {r : ℝ} (hr : 0 ≤ r) (z : ι → ℝ) :
    ‖clampCoords r z‖ ≤ r := by
  refine (pi_norm_le_iff_of_nonneg hr).2 fun k => ?_
  rw [Real.norm_eq_abs, abs_le]
  simp only [clampCoords]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem dist_clampCoords_le {ι : Type*} [Fintype ι] (r : ℝ) (z w : ι → ℝ) :
    dist (clampCoords r z) (clampCoords r w) ≤ dist z w := by
  have hL : LipschitzWith 1 fun s : ℝ => max (-r) (min r s) :=
    (LipschitzWith.id.const_min r).const_max (-r)
  refine (dist_pi_le_iff dist_nonneg).2 fun k => ?_
  refine le_trans ?_ (dist_le_pi_dist z w k)
  have h := hL.dist_le_mul (z k) (w k)
  rwa [NNReal.coe_one, one_mul] at h

theorem volume_ball_center_eq (p : Vec d) (r : ℝ) :
    volume (ball p r) = volume (ball (0 : Vec d) r) := by
  have e : ball p r = (fun x => x + -p) ⁻¹' ball 0 r := by
    ext x
    simp only [ball, Set.mem_ofPred_eq, mem_preimage, sub_eq_add_neg, neg_zero, add_zero]
  rw [e, measure_preimage_add_right]

theorem mem_ball_zero_iff'' {x : Vec d} {r : ℝ} : x ∈ ball (0 : Vec d) r ↔ euclideanNorm x < r := by
  show euclideanNorm (x - 0) < r ↔ _
  rw [sub_zero]

/-- **The sandwich domains in a chart ball** (geometry): for a chart ball `(Q, i, γ)` at
`0 ∈ ∂U` with `∇γ(0) = 0` and Hölder constant `H`, and `ρ₀` such that `B_ρ ∩ U` contains a ball
of radius `ρ/8` for `ρ ≤ ρ₀`, the conclusion of `exists_graphCylinder_sandwich` holds for
`t ≤ min (min (ρ/2) (ε/2)) (min (2ρ₀) ((1/20)/(H + 1))^{1/γ})`. -/
theorem graphCylinder_sandwich_of_chartBall {γ₀ : ℝ≥0} {U : Set (Vec d)} (hUo : IsOpen U)
    (hγ : 0 < γ₀) (h0 : (0 : Vec d) ∈ frontier U) {H ρ ε ρ₀ : ℝ} {Q : Mat d} {i : Fin d}
    {γ : ({k : Fin d // k ≠ i} → ℝ) → ℝ} (hH0 : 0 ≤ H)
    (hch : IsC1HolderChartBall U γ₀ H 0 ρ Q i γ ε) (hD : fderiv ℝ γ 0 = 0)
    (hstar : ∀ ρ' : ℝ, 0 < ρ' → ρ' ≤ ρ₀ → ∃ p : Vec d, ball p (ρ' / 8) ⊆ ball 0 ρ' ∩ U) :
    ∀ t : ℝ, 0 < t →
      t ≤ min (min (ρ / 2) (ε / 2)) (min (2 * ρ₀) (((1 / 20) / (H + 1)) ^ (1 / (γ₀ : ℝ)))) →
      ∃ V : Set (Vec d),
        InGraphClass (1 / 20) (3 / 10) V ∧ IsOpen V ∧ V ⊆ ball 0 (7 / 16) ∧
        ball 0 (t / 2) ∩ U ⊆ (2 * t) • V ∧ (2 * t) • V ⊆ ball 0 (7 / 8 * t) ∩ U ∧
        volume (ball (0 : Vec d) (t / 16)) ≤ volume (ball 0 (t / 2) ∩ U) := by
  have hz0 : coordsExcept i (Q *ᵥ (0 : Vec d)) = 0 := by rw [Matrix.mulVec_zero]; rfl
  have hγ0 : γ 0 = 0 := by
    have h := hch.apply_eq hUo h0
    rwa [hz0, Matrix.mulVec_zero, Pi.zero_apply] at h
  have hρ : 0 < ρ := hch.1
  have hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ := hch.2.1
  have hset := hch.2.2.2.2.2
  have hHol := hch.2.2.2.2.1
  rw [hz0] at hHol
  have hdiff := hch.differentiableOn
  rw [hz0] at hdiff
  have hε : 0 < ε := by
    have h0ρ : (0 : Vec d) ∈ ball 0 ρ := mem_ball_zero_iff''.2 (by
      simpa [euclideanNorm, euclideanSq, dot] using hρ)
    have h := hch.2.2.1 h0ρ
    rw [hz0] at h
    exact Metric.pos_of_mem_ball h
  have hα : (0 : ℝ) < γ₀ := hγ
  set L : ℝ := ((1 / 20) / (H + 1)) ^ (1 / (γ₀ : ℝ)) with hL
  have hL0 : 0 < L := Real.rpow_pos_of_pos (by positivity) _
  intro t ht htT
  have htρ : t ≤ ρ / 2 := htT.trans ((min_le_left _ _).trans (min_le_left _ _))
  have htε : t ≤ ε / 2 := htT.trans ((min_le_left _ _).trans (min_le_right _ _))
  have htρ₀ : t ≤ 2 * ρ₀ := htT.trans ((min_le_right _ _).trans (min_le_left _ _))
  have htL : t ≤ L := htT.trans ((min_le_right _ _).trans (min_le_right _ _))
  set c : ℝ := 2 * t with hc
  have hc0 : 0 < c := by positivity
  set ψ : ({k : Fin d // k ≠ i} → ℝ) → ℝ := fun z => c⁻¹ * γ (c • clampCoords (3 / 10) z) with hψ
  -- the Lipschitz bound of `γ` on the cube of half-side `3c/10`
  set K : Set ({k : Fin d // k ≠ i} → ℝ) := Metric.closedBall 0 (c * (3 / 10)) with hK
  have hKε : ∀ z ∈ K, z ∈ Metric.ball (0 : {k : Fin d // k ≠ i} → ℝ) ε := fun z hz => by
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  have hpow : H * (c * (3 / 10)) ^ (γ₀ : ℝ) ≤ 1 / 20 := by
    have h1 : c * (3 / 10) ≤ L := by rw [hc]; linarith
    have h2 : (c * (3 / 10)) ^ (γ₀ : ℝ) ≤ L ^ (γ₀ : ℝ) :=
      Real.rpow_le_rpow (by positivity) h1 hα.le
    have h3 : L ^ (γ₀ : ℝ) = (1 / 20) / (H + 1) := by
      rw [hL, ← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one]
    rw [h3] at h2
    calc H * (c * (3 / 10)) ^ (γ₀ : ℝ) ≤ H * ((1 / 20) / (H + 1)) :=
          mul_le_mul_of_nonneg_left h2 hH0
      _ ≤ 1 / 20 := by
          rw [mul_div_assoc', div_le_iff₀ (by linarith)]
          nlinarith
  have hLipK : LipschitzOnWith (Real.toNNReal (1 / 20)) γ K := by
    refine (convex_closedBall _ _).lipschitzOnWith_of_nnnorm_fderiv_le (𝕜 := ℝ)
      (fun z hz => hdiff.differentiableAt (Metric.isOpen_ball.mem_nhds (hKε z hz))) ?_
    intro z hz
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ (by norm_num)]
    have h := hHol z (hKε z hz) 0 (Metric.mem_ball_self hε)
    rw [hD, sub_zero, sub_zero] at h
    refine h.trans ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) ?_ hα.le)
      hH0).trans hpow)
    rwa [Metric.mem_closedBall, dist_zero_right] at hz
  have hclK : ∀ z, c • clampCoords (3 / 10) z ∈ K := fun z => by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hc0.le]
    exact mul_le_mul_of_nonneg_left (norm_clampCoords_le (by norm_num) z) hc0.le
  have hψL : LipschitzWith (Real.toNNReal (1 / 20)) ψ := by
    refine LipschitzWith.of_dist_le_mul fun z w => ?_
    have h := hLipK.dist_le_mul _ (hclK z) _ (hclK w)
    rw [dist_smul₀, Real.norm_of_nonneg hc0.le] at h
    simp only [hψ, Real.dist_eq]
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hc0)]
    rw [Real.dist_eq] at h
    have h2 := dist_clampCoords_le (3 / 10) z w
    have hnn : (0 : ℝ) ≤ (Real.toNNReal (1 / 20) : ℝ) := NNReal.coe_nonneg _
    calc c⁻¹ * |γ (c • clampCoords (3 / 10) z) - γ (c • clampCoords (3 / 10) w)|
        ≤ c⁻¹ * ((Real.toNNReal (1 / 20) : ℝ) *
            (c * dist (clampCoords (3 / 10) z) (clampCoords (3 / 10) w))) :=
          mul_le_mul_of_nonneg_left h (inv_nonneg.2 hc0.le)
      _ = (Real.toNNReal (1 / 20) : ℝ) *
          dist (clampCoords (3 / 10) z) (clampCoords (3 / 10) w) := by
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 hnn
  have hψ0 : ψ 0 = 0 := by
    simp only [hψ]
    rw [clampCoords_eq_self (by rw [norm_zero]; norm_num), smul_zero, hγ0, mul_zero]
  set V := graphCylinder Q i ψ (3 / 10) with hV
  have hVsq : ∀ y ∈ V, euclideanSq y < (7 / 16) ^ 2 := fun y hy => by
    have h := euclideanSq_lt_of_mem_graphCylinder hQ (by norm_num : (0 : ℝ) ≤ 1 / 20)
      (by norm_num : (0 : ℝ) < 3 / 10) hψ0 hψL hy
    linarith
  have hVb : V ⊆ ball 0 (7 / 16) := fun y hy => by
    rw [mem_ball_zero_iff'']
    unfold euclideanNorm
    rw [Real.sqrt_lt' (by norm_num)]
    exact hVsq y hy
  -- the chart in coordinates
  have hcoord : ∀ x : Vec d, coordsExcept i (Q *ᵥ (c⁻¹ • x)) = c⁻¹ • coordsExcept i (Q *ᵥ x) :=
    fun x => by rw [Matrix.mulVec_smul]; rfl
  have hcoordi : ∀ x : Vec d, (Q *ᵥ (c⁻¹ • x)) i = c⁻¹ * (Q *ᵥ x) i := fun x => by
    rw [Matrix.mulVec_smul]; rfl
  have hnQ : ∀ v : Vec d, euclideanNorm (Q *ᵥ v) = euclideanNorm v := fun v => by
    unfold euclideanNorm euclideanSq
    rw [ConvexChart.dot_mulVec_self ((Matrix.mem_orthogonalGroup_iff' (n := Fin d) (R := ℝ)).1 hQ)]
  have hψx : ∀ x : Vec d, ‖coordsExcept i (Q *ᵥ (c⁻¹ • x))‖ ≤ 3 / 10 →
      ψ (coordsExcept i (Q *ᵥ (c⁻¹ • x))) = c⁻¹ * γ (coordsExcept i (Q *ᵥ x)) := fun x hx => by
    simp only [hψ]
    rw [clampCoords_eq_self hx, hcoord, smul_inv_smul₀ hc0.ne']
  have hUρ : ∀ x : Vec d, x ∈ ball 0 ρ →
      (x ∈ U ↔ γ (coordsExcept i (Q *ᵥ x)) < (Q *ᵥ x) i) := fun x hx => by
    constructor
    · intro hxU
      have h : x ∈ U ∩ ball 0 ρ := ⟨hxU, hx⟩
      rw [hset] at h
      exact h.2
    · intro h
      have h' : x ∈ {y ∈ ball 0 ρ | γ (coordsExcept i (Q *ᵥ y)) < (Q *ᵥ y) i} := ⟨hx, h⟩
      rw [← hset] at h'
      exact h'.1
  have hnorm_inv : ∀ x : Vec d, euclideanNorm (c⁻¹ • x) = c⁻¹ * euclideanNorm x := fun x => by
    rw [euclideanNorm_smul, abs_of_pos (inv_pos.2 hc0)]
  refine ⟨V, ⟨Q, i, ψ, hQ, hψ0, hψL, rfl⟩,
    isOpen_graphCylinder Q i hψL.continuous _, hVb, ?_, ?_, ?_⟩
  · -- `B_{t/2} ∩ U ⊆ 2t V`
    rintro x ⟨hxB, hxU⟩
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hc0.ne']
    have hx := mem_ball_zero_iff''.1 hxB
    have hy : euclideanNorm (c⁻¹ • x) < 1 / 4 := by
      rw [hnorm_inv, hc, inv_mul_lt_iff₀ (by positivity)]
      linarith
    have hyQ : euclideanNorm (Q *ᵥ (c⁻¹ • x)) < 1 / 4 := by rw [hnQ]; exact hy
    have hy' : ‖coordsExcept i (Q *ᵥ (c⁻¹ • x))‖ < 1 / 4 :=
      (norm_coordsExcept_le i _).trans_lt hyQ
    have hxρ : x ∈ ball 0 ρ := mem_ball_zero_iff''.2 (by linarith)
    have hγx := (hUρ x hxρ).1 hxU
    have hψe := hψx x (by linarith)
    have hψb : |ψ (coordsExcept i (Q *ᵥ (c⁻¹ • x)))| ≤ 1 / 80 := by
      have h := hψL.dist_le_mul (coordsExcept i (Q *ᵥ (c⁻¹ • x))) 0
      rw [hψ0, Real.dist_eq, sub_zero, dist_zero_right,
        Real.coe_toNNReal _ (by norm_num)] at h
      linarith
    have hi : |(Q *ᵥ (c⁻¹ • x)) i| < 1 / 4 := (abs_apply_le' _ i).trans_lt hyQ
    refine ⟨?_, ?_, ?_⟩
    · have hs := euclideanSq_eq_sq_add_sum_ne i (Q *ᵥ (c⁻¹ • x))
      have hsq : euclideanSq (Q *ᵥ (c⁻¹ • x)) < 1 / 16 := by
        have h0 : 0 ≤ euclideanSq (Q *ᵥ (c⁻¹ • x)) := by
          unfold euclideanSq dot; exact Finset.sum_nonneg fun k _ => mul_self_nonneg _
        have h := (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1 / 4)).1 hyQ
        linarith
      nlinarith [sq_nonneg ((Q *ᵥ (c⁻¹ • x)) i)]
    · rw [hψe, hcoordi]
      exact mul_lt_mul_of_pos_left hγx (inv_pos.2 hc0)
    · rw [abs_le] at hψb
      rw [abs_lt] at hi
      linarith [hψb.1, hi.2]
  · -- `2t V ⊆ B_{7t/8} ∩ U`
    intro x hx
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hc0.ne'] at hx
    have hyb := mem_ball_zero_iff''.1 (hVb hx)
    have hxn : euclideanNorm x < 7 / 8 * t := by
      rw [hnorm_inv, hc, inv_mul_lt_iff₀ (by positivity)] at hyb
      linarith
    have hxρ : x ∈ ball 0 ρ := mem_ball_zero_iff''.2 (by linarith)
    refine ⟨mem_ball_zero_iff''.2 hxn, (hUρ x hxρ).2 ?_⟩
    have hy' := norm_coordsExcept_lt_of_mem_graphCylinder (by norm_num : (0 : ℝ) < 3 / 10) hx
    have h1 := hx.2.1
    rw [hψx x hy'.le, hcoordi] at h1
    exact lt_of_mul_lt_mul_left h1 (inv_nonneg.2 hc0.le)
  · -- the volume of `B_{t/2} ∩ U`
    obtain ⟨p, hp⟩ := hstar (t / 2) (by positivity) (by linarith)
    rw [← volume_ball_center_eq p]
    have e : t / 2 / 8 = t / 16 := by ring
    rw [e] at hp
    exact measure_mono hp

/-- **The sandwich domains** (geometry): see the module docstring. -/
theorem exists_graphCylinder_sandwich {γ₀ : ℝ≥0} {U : Set (Vec d)} (hU : IsCkAlphaDomain 1 γ₀ U)
    (hγ : 0 < γ₀) (h0 : (0 : Vec d) ∈ frontier U) :
    ∃ T : ℝ, 0 < T ∧ ∀ t : ℝ, 0 < t → t ≤ T → ∃ V : Set (Vec d),
      InGraphClass (1 / 20) (3 / 10) V ∧ IsOpen V ∧ V ⊆ ball 0 (7 / 16) ∧
      ball 0 (t / 2) ∩ U ⊆ (2 * t) • V ∧ (2 * t) • V ⊆ ball 0 (7 / 8 * t) ∩ U ∧
      volume (ball (0 : Vec d) (t / 16)) ≤ volume (ball 0 (t / 2) ∩ U) := by
  obtain ⟨H, ρ, ε, Q, i, γ, hH0, hch, hD⟩ := exists_c1HolderChartBall_fderiv_eq_zero hU h0
  obtain ⟨ρ₀, hρ₀, hstar⟩ := exists_starShaped_ball_inter hU h0
  have hε : 0 < ε := (hch.exists_slope_radius one_pos).1
  exact ⟨_, lt_min (lt_min (half_pos hch.1) (half_pos hε)) (lt_min (mul_pos two_pos hρ₀)
    (Real.rpow_pos_of_pos (div_pos (by norm_num) (by linarith)) _)),
    graphCylinder_sandwich_of_chartBall hU.1 hγ h0 hH0 hch hD
      fun ρ' h1 h2 => (hstar ρ' h1 h2).imp fun _ hp => hp.1⟩

end QSH
