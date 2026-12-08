import QuantitativeStochasticHomogenization.AppB.HalfBallH2

/-!
# The `H²` estimate at a flat boundary: the normal second derivative

Armstrong–Kuusi–Mourrat, Appendix B, Proposition B.18 on `C^{1,1}` domains, the boundary step of
Grisvard 2.4.2.5, continued from `AppB/HalfBallH2`. In the half-ball `W = B_R(z) ∩ {y_i > 0}` let
`w ∈ H¹(W)` vanish on the flat part and solve `-∇·(B∇w) = h` with `h ∈ L²(W)`, where `B` is
elliptic with constants `[1, Λ]` and Lipschitz with constant `L` in `W`. The tangential derivatives
`∂_k ∇w`, `k ≠ i`, are in `L²(V)`, `V = B_{R/2}(z) ∩ {y_i > 0}`
(`exists_hasWeakPartialDerivative_halfBall_tangential`). The normal derivative `∂_i ∂_i w` comes
from the equation:

* the mixed derivatives: `∂_i ∂_k w = ∂_k ∂_i w` for `k ≠ i`, by the symmetry of weak derivatives;
* the tangential flux derivatives `∂_j (B∇w)_j`, `j ≠ i`, are in `L²(V)`, by difference quotients;
* the equation gives `∂_i (B∇w)_i = -h - ∑_{j ≠ i} ∂_j (B∇w)_j ∈ L²(V)`;
* since `B_ii ≥ 1`, the difference quotient `D_s^i ∂_i w` is bounded by `D_s^i (B∇w)_i`, the mixed
  derivatives and `∇w`, so `∂_i ∂_i w ∈ L²(V)`.

The result is `exists_isW2p_halfBall_of_hasWeakDivergence`: `w ∈ H²(V)` with
`‖∂_k ∂_j w‖²_{L²(V)} ≤ C (‖∇w‖²_{L²(W)} + ‖h‖²_{L²(W)})`, `C` depending only on `d`, `R`, `Λ`,
`L`.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology Matrix

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ### Preliminaries -/

private theorem hbn_sq_apply_le_euclideanSq (x : Vec d) (i : Fin d) : x i ^ 2 ≤ euclideanSq x := by
  unfold euclideanSq dot
  rw [sq]
  exact Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg (x j))
    (Finset.mem_univ i)

private theorem hbn_euclideanSq_smul (c : ℝ) (v : Vec d) :
    euclideanSq (c • v) = c ^ 2 * euclideanSq v := by
  simp only [euclideanSq, dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem hbn_isOpen_halfBall (z : Vec d) (r : ℝ) (i : Fin d) :
    IsOpen (ball z r ∩ {y | 0 < y i}) :=
  (isOpen_ball z r).inter (isOpen_lt continuous_const (continuous_apply i))

private theorem hbn_halfBall_mono {z : Vec d} {r r' : ℝ} (h : r ≤ r') (i : Fin d) :
    ball z r ∩ {y | 0 < y i} ⊆ ball z r' ∩ {y | 0 < y i} :=
  fun _ hx => ⟨lt_of_lt_of_le (show euclideanNorm _ < r from hx.1) h, hx.2⟩

private theorem hbn_isOpen_setOf_forall_add_smul_mem {U : Set (Vec d)} (hU : IsOpen U)
    (k : Fin d) (r : ℝ) : IsOpen {x : Vec d | ∀ t, |t| ≤ r → x + t • unitVector k ∈ U} := by
  rw [Metric.isOpen_iff]
  intro x hx
  set S := (fun t : ℝ => x + t • unitVector k) '' Icc (-r) r
  have hS : IsCompact S := isCompact_Icc.image (by fun_prop)
  have hSU : S ⊆ U := by
    rintro _ ⟨t, ht, rfl⟩
    exact hx t (abs_le.2 ht)
  obtain ⟨δ, hδ, hδU⟩ := hS.exists_cthickening_subset_open hU hSU
  refine ⟨δ, hδ, fun y hy t ht => hδU (Metric.mem_cthickening_of_dist_le _ (x + t • unitVector k)
    δ S ⟨t, abs_le.1 ht, rfl⟩ ?_)⟩
  rw [dist_add_right]
  exact (Metric.mem_ball.1 hy).le

private theorem hbn_memLp_test {U : Set (Vec d)} {φ : Vec d → ℝ} (hφ : IsSpatialTest U φ)
    (V : Set (Vec d)) : MemLp φ 2 (volume.restrict V) :=
  (hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1).restrict V

private theorem hbn_memLp_coordinateDerivative {U : Set (Vec d)} {φ : Vec d → ℝ}
    (hφ : IsSpatialTest U φ) (k : Fin d) (V : Set (Vec d)) :
    MemLp (coordinateDerivative k φ) 2 (volume.restrict V) :=
  (((hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
    (hφ.2.1.fderiv_apply (𝕜 := ℝ) (unitVector k))).restrict V

/-- `D_s^k u ∈ L²(V)` for `u ∈ L²(U)` when `V ⊆ U` and `V + s e_k ⊆ U`. -/
private theorem hbn_memLp_differenceQuotient {U V : Set (Vec d)} {u : Vec d → ℝ}
    (hu : MemLp u 2 (volume.restrict U)) {k : Fin d} {s : ℝ} (hV : ∀ x ∈ V, x ∈ U)
    (hVs : ∀ x ∈ V, x + s • unitVector k ∈ U) :
    MemLp (differenceQuotient k s u) 2 (volume.restrict V) := by
  have h1 := memLp_comp_add_restrict_of_add_mem hu hVs
  convert (h1.sub (hu.mono_measure (Measure.restrict_mono hV le_rfl))).mul_const s⁻¹ using 1
  funext x
  simp only [differenceQuotient, div_eq_mul_inv, Pi.sub_apply]

/-- `∫_V (D_s^k u)² ≤ ∫_U (∂_k u)²` when `V + t e_k ⊆ U` for `|t| ≤ |s|`. -/
private theorem hbn_integral_sq_differenceQuotient_le {U V : Set (Vec d)} (hU : IsOpen U)
    {k : Fin d} {u g : Vec d → ℝ} (hu : HasWeakPartialDerivative U k u g)
    (huL : MemLp u 2 (volume.restrict U)) (hg : MemLp g 2 (volume.restrict U)) {s : ℝ}
    (hV : ∀ t, |t| ≤ |s| → ∀ x ∈ V, x + t • unitVector k ∈ U) :
    ∫ x in V, differenceQuotient k s u x ^ 2 ≤ ∫ x in U, g x ^ 2 := by
  have hm := hbn_memLp_differenceQuotient huL (fun x hx => by simpa using hV 0 (by simp) x hx)
    (hV s le_rfl)
  refine integral_sq_le_of_eLpNorm_two_le hm (integral_nonneg fun _ => sq_nonneg _) ?_
  rw [← eLpNorm_two_eq_ofReal_sqrt_integral_sq hg]
  exact eLpNorm_differenceQuotient_le hU hu huL hg hV

/-- The difference quotient of the flux: `D_s^k (B∇w)(x) = B(x + s e_k) D_s^k ∇w(x) + E` with
`|E| ≤ L |∇w(x)|`. -/
private theorem hbn_flux_differenceQuotient {L : ℝ} {W : Set (Vec d)} {B : Vec d → Mat d}
    (hLip : ∀ x ∈ W, ∀ y ∈ W, ∀ ξ,
      euclideanNorm ((B x - B y) *ᵥ ξ) ≤ L * euclideanNorm (x - y) * euclideanNorm ξ)
    (Dw : Vec d → Vec d) (k : Fin d) {s : ℝ} (hs : s ≠ 0) {x : Vec d} (hx : x ∈ W)
    (hxs : x + s • unitVector k ∈ W) :
    ∃ E : Vec d, (∀ m, differenceQuotient k s (fun y => (B y *ᵥ Dw y) m) x =
        (B (x + s • unitVector k) *ᵥ (s⁻¹ • (Dw (x + s • unitVector k) - Dw x))) m + E m) ∧
      euclideanSq E ≤ L ^ 2 * euclideanSq (Dw x) := by
  refine ⟨s⁻¹ • ((B (x + s • unitVector k) - B x) *ᵥ Dw x), fun m => ?_, ?_⟩
  · simp only [differenceQuotient, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_smul,
      Matrix.mulVec_sub, Matrix.sub_mulVec, Pi.sub_apply, div_eq_mul_inv]
    ring
  · rw [hbn_euclideanSq_smul]
    have h1 := hLip _ hxs x hx (Dw x)
    rw [add_sub_cancel_left, euclideanNorm_smul_unitVector_eq_abs] at h1
    have h2 := euclideanSq_le_of_euclideanNorm_le_mul h1
    calc s⁻¹ ^ 2 * euclideanSq ((B (x + s • unitVector k) - B x) *ᵥ Dw x) ≤
        s⁻¹ ^ 2 * ((L * |s|) ^ 2 * euclideanSq (Dw x)) :=
          mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ = L ^ 2 * euclideanSq (Dw x) := by
          rw [mul_pow, sq_abs]
          field_simp

/-! ### The mixed derivatives -/

/-- Weak mixed derivatives commute: if `∇w = Dw` weakly in `U` and `∂_k (∂_m w) = g` weakly, then
`∂_m (∂_k w) = g` weakly. -/
private theorem hbn_hasWeakPartialDerivative_comm {U : Set (Vec d)} {w : Vec d → ℝ}
    {Dw : Vec d → Vec d} (hw : HasWeakGradient U w Dw) {k m : Fin d} {g : Vec d → ℝ}
    (hg : HasWeakPartialDerivative U k (fun x => Dw x m) g) :
    HasWeakPartialDerivative U m (fun x => Dw x k) g := by
  refine ⟨(hw k).2.1, hg.2.1, fun φ hφ => ?_⟩
  have h1 := (hw k).2.2 (coordinateDerivative m φ) (isSpatialTest_coordinateDerivative hφ m)
  have h2 := (hw m).2.2 (coordinateDerivative k φ) (isSpatialTest_coordinateDerivative hφ k)
  have h3 := hg.2.2 φ hφ
  have hc : coordinateDerivative k (coordinateDerivative m φ) =
      coordinateDerivative m (coordinateDerivative k φ) :=
    funext fun x => coordinateDerivative_comm_of_contDiff_two
      (hφ.1.of_le (by simp)) k m x
  rw [hc] at h1
  beta_reduce at h1 h2 h3 ⊢
  linarith

/-! ### The tangential flux derivatives -/

/-- For a direction `j` along which `V` can be shifted inside `W`, a bound `T` on the difference
quotients `D_s^j ∇w` in `L²(V)` gives `∂_j (B∇w)_j ∈ L²(V)` with
`‖∂_j (B∇w)_j‖²_{L²(V)} ≤ 2Λ² T + 2L² ‖∇w‖²_{L²(W)}`. -/
private theorem hbn_flux_partial {Λ L : ℝ} {W V : Set (Vec d)} (hVo : IsOpen V) (hVW : V ⊆ W)
    {B : Vec d → Mat d}
    (hbdd : ∀ x ∈ W, ∀ ξ, euclideanNorm (B x *ᵥ ξ) ≤ Λ * euclideanNorm ξ)
    (hLip : ∀ x ∈ W, ∀ y ∈ W, ∀ ξ,
      euclideanNorm ((B x - B y) *ᵥ ξ) ≤ L * euclideanNorm (x - y) * euclideanNorm ξ)
    {Dw : Vec d → Vec d} (hDw : MemLp Dw 2 (volume.restrict W))
    (hF : MemLp (fun x => B x *ᵥ Dw x) 2 (volume.restrict W)) {j : Fin d} {s₀ T : ℝ}
    (hs₀ : 0 < s₀) (hshift : ∀ s, |s| < s₀ → ∀ x ∈ V, x + s • unitVector j ∈ W)
    (htan : ∀ s, s ≠ 0 → |s| < s₀ →
      ∫ x in V, euclideanSq (s⁻¹ • (Dw (x + s • unitVector j) - Dw x)) ≤ T) :
    ∃ G : Vec d → ℝ, MemLp G 2 (volume.restrict V) ∧
      ∫ x in V, G x ^ 2 ≤ 2 * Λ ^ 2 * T + 2 * L ^ 2 * ∫ x in W, euclideanSq (Dw x) ∧
      HasWeakPartialDerivative V j (fun x => (B x *ᵥ Dw x) j) G := by
  have hT : 0 ≤ T := (integral_nonneg fun _ => euclideanSq_nonneg _).trans
    (htan (s₀ / 2) (by positivity) (by rw [abs_of_pos (by positivity)]; linarith))
  have hY : 0 ≤ ∫ x in W, euclideanSq (Dw x) := integral_nonneg fun _ => euclideanSq_nonneg _
  have hM : 0 ≤ 2 * Λ ^ 2 * T + 2 * L ^ 2 * ∫ x in W, euclideanSq (Dw x) :=
    add_nonneg (mul_nonneg (by positivity) hT) (mul_nonneg (by positivity) hY)
  have hFj := hF.eval j
  have hDwV : MemLp Dw 2 (volume.restrict V) :=
    hDw.mono_measure (Measure.restrict_mono hVW le_rfl)
  have key : ∀ s : ℝ, s ≠ 0 → |s| < s₀ → ∀ V' : Set (Vec d),
      (∀ t, |t| ≤ |s| → ∀ x ∈ V', x + t • unitVector j ∈ V) →
      eLpNorm (differenceQuotient j s fun x => (B x *ᵥ Dw x) j) 2 (volume.restrict V') ≤
        ENNReal.ofReal √(2 * Λ ^ 2 * T + 2 * L ^ 2 * ∫ x in W, euclideanSq (Dw x)) := by
    intro s hs hs₀' V' hV'
    obtain ⟨S, hSdef⟩ : ∃ S : Set (Vec d),
        S = {x | ∀ t, |t| ≤ |s| → x + t • unitVector j ∈ V} := ⟨_, rfl⟩
    have hSo : IsOpen S := hSdef ▸ hbn_isOpen_setOf_forall_add_smul_mem hVo j |s|
    have hV'S : V' ⊆ S := fun x hx => by
      rw [hSdef]
      exact fun t ht => hV' t ht x hx
    have hSsh : ∀ t, |t| ≤ |s| → ∀ x ∈ S, x + t • unitVector j ∈ V := fun t ht x hx => by
      rw [hSdef] at hx
      exact hx t ht
    have hSV : ∀ x ∈ S, x ∈ V := fun x hx => by simpa using hSsh 0 (by simp) x hx
    have hSs : ∀ x ∈ S, x + s • unitVector j ∈ V := hSsh s le_rfl
    refine (eLpNorm_mono_measure _ (Measure.restrict_mono hV'S le_rfl)).trans ?_
    have hm := hbn_memLp_differenceQuotient hFj (fun x hx => hVW (hSV x hx))
      (fun x hx => hVW (hSs x hx))
    refine eLpNorm_two_le_of_integral_sq_le hm ?_
    have hq : MemLp (fun x => s⁻¹ • (Dw (x + s • unitVector j) - Dw x)) 2
        (volume.restrict V) :=
      ((memLp_comp_add_restrict_of_add_mem hDw (hshift s hs₀')).sub hDwV).const_smul s⁻¹
    have iq : Integrable (fun x => euclideanSq (s⁻¹ • (Dw (x + s • unitVector j) - Dw x)))
        (volume.restrict V) := integrable_dot_of_memLp_two hq hq
    have ip : Integrable (fun x => euclideanSq (Dw x)) (volume.restrict V) :=
      integrable_dot_of_memLp_two hDwV hDwV
    have ib : Integrable (fun x =>
        2 * Λ ^ 2 * euclideanSq (s⁻¹ • (Dw (x + s • unitVector j) - Dw x)) +
          2 * L ^ 2 * euclideanSq (Dw x)) (volume.restrict V) :=
      (iq.const_mul _).add (ip.const_mul _)
    have hpt : ∀ x ∈ S, differenceQuotient j s (fun x => (B x *ᵥ Dw x) j) x ^ 2 ≤
        2 * Λ ^ 2 * euclideanSq (s⁻¹ • (Dw (x + s • unitVector j) - Dw x)) +
          2 * L ^ 2 * euclideanSq (Dw x) := by
      intro x hx
      obtain ⟨E, hE, hEb⟩ := hbn_flux_differenceQuotient hLip Dw j hs (hVW (hSV x hx))
        (hVW (hSs x hx))
      rw [hE j]
      have h1 := (hbn_sq_apply_le_euclideanSq
        (B (x + s • unitVector j) *ᵥ (s⁻¹ • (Dw (x + s • unitVector j) - Dw x))) j).trans
        (euclideanSq_le_of_euclideanNorm_le_mul (hbdd _ (hVW (hSs x hx)) _))
      have h2 := (hbn_sq_apply_le_euclideanSq E j).trans hEb
      nlinarith [sq_nonneg
        ((B (x + s • unitVector j) *ᵥ (s⁻¹ • (Dw (x + s • unitVector j) - Dw x))) j - E j)]
    calc ∫ x in S, differenceQuotient j s (fun x => (B x *ᵥ Dw x) j) x ^ 2
        ≤ ∫ x in S, (2 * Λ ^ 2 * euclideanSq (s⁻¹ • (Dw (x + s • unitVector j) - Dw x)) +
            2 * L ^ 2 * euclideanSq (Dw x)) :=
          setIntegral_mono_on hm.integrable_sq
            (ib.mono_measure (Measure.restrict_mono hSV le_rfl)) hSo.measurableSet hpt
      _ ≤ ∫ x in V, (2 * Λ ^ 2 * euclideanSq (s⁻¹ • (Dw (x + s • unitVector j) - Dw x)) +
            2 * L ^ 2 * euclideanSq (Dw x)) :=
          setIntegral_mono_set ib (Eventually.of_forall fun x =>
            add_nonneg (mul_nonneg (by positivity) (euclideanSq_nonneg _))
              (mul_nonneg (by positivity) (euclideanSq_nonneg _)))
            (show S ⊆ V from hSV).eventuallyLE
      _ = 2 * Λ ^ 2 * (∫ x in V, euclideanSq (s⁻¹ • (Dw (x + s • unitVector j) - Dw x))) +
            2 * L ^ 2 * ∫ x in V, euclideanSq (Dw x) := by
          rw [integral_add (iq.const_mul _) (ip.const_mul _), integral_const_mul,
            integral_const_mul]
      _ ≤ 2 * Λ ^ 2 * T + 2 * L ^ 2 * ∫ x in W, euclideanSq (Dw x) := by
          have h1 := mul_le_mul_of_nonneg_left (htan s hs hs₀') (sq_nonneg Λ)
          have h2' : ∫ x in V, euclideanSq (Dw x) ≤ ∫ x in W, euclideanSq (Dw x) :=
            setIntegral_mono_set (integrable_dot_of_memLp_two hDw hDw)
              (Eventually.of_forall fun x => euclideanSq_nonneg _) hVW.eventuallyLE
          have h2 := mul_le_mul_of_nonneg_left h2' (sq_nonneg L)
          linarith
  obtain ⟨G, hG, hGM, hGd⟩ := exists_hasWeakPartialDerivative_of_eLpNorm_differenceQuotient_le
    hVo (hFj.mono_measure (Measure.restrict_mono hVW le_rfl)) ENNReal.ofReal_ne_top hs₀ key
  exact ⟨G, hG, integral_sq_le_of_eLpNorm_two_le hG hM hGM, hGd⟩

/-! ### The normal flux derivative, from the equation -/

private theorem hbn_card_erase_le (i : Fin d) : ((Finset.univ.erase i).card : ℝ) ≤ d := by
  have h := Finset.card_erase_le (s := (Finset.univ : Finset (Fin d))) (a := i)
  rw [Finset.card_univ, Fintype.card_fin] at h
  exact_mod_cast h

/-- The equation `∇·F = -h` and the tangential derivatives `∂_j F_j = G_j`, `j ≠ i`, give
`∂_i F_i = -h - ∑_{j ≠ i} G_j`. -/
private theorem hbn_normal_flux {W V : Set (Vec d)} (hVW : V ⊆ W) {F : Vec d → Vec d}
    {h : Vec d → ℝ} (heq : HasWeakDivergence W F (fun x => -h x))
    (hF : MemLp F 2 (volume.restrict V)) (hh : MemLp h 2 (volume.restrict V)) {i : Fin d}
    {G : Fin d → Vec d → ℝ}
    (hG : ∀ j, j ≠ i → HasWeakPartialDerivative V j (fun x => F x j) (G j))
    (hGL : ∀ j, j ≠ i → MemLp (G j) 2 (volume.restrict V)) {T : ℝ} (hT : 0 ≤ T)
    (hGb : ∀ j, j ≠ i → ∫ x in V, G j x ^ 2 ≤ T) :
    MemLp (fun x => -(h x + ∑ j ∈ Finset.univ.erase i, G j x)) 2 (volume.restrict V) ∧
      ∫ x in V, (-(h x + ∑ j ∈ Finset.univ.erase i, G j x)) ^ 2 ≤
        2 * (∫ x in V, h x ^ 2) + 2 * d * (d * T) ∧
      HasWeakPartialDerivative V i (fun x => F x i)
        (fun x => -(h x + ∑ j ∈ Finset.univ.erase i, G j x)) := by
  have hGL' : ∀ j ∈ Finset.univ.erase i, MemLp (G j) 2 (volume.restrict V) :=
    fun j hj => hGL j (Finset.ne_of_mem_erase hj)
  have hS : MemLp (fun x => ∑ j ∈ Finset.univ.erase i, G j x) 2 (volume.restrict V) :=
    memLp_finsetSum _ hGL'
  have hm : MemLp (fun x => -(h x + ∑ j ∈ Finset.univ.erase i, G j x)) 2
      (volume.restrict V) := (hh.add hS).neg
  refine ⟨hm, ?_, (heq.1 i).mono_set hVW,
    locallyIntegrableOn_of_locallyIntegrable_restrict (hm.locallyIntegrable one_le_two),
    fun φ hφ => ?_⟩
  · -- the bound
    have hpt : ∀ x, (-(h x + ∑ j ∈ Finset.univ.erase i, G j x)) ^ 2 ≤
        2 * h x ^ 2 + 2 * d * ∑ j ∈ Finset.univ.erase i, G j x ^ 2 := by
      intro x
      have h1 := sq_sum_le_card_mul_sum_sq (s := Finset.univ.erase i) (f := fun j => G j x)
      beta_reduce at h1
      have h2 : (0 : ℝ) ≤ ∑ j ∈ Finset.univ.erase i, G j x ^ 2 :=
        Finset.sum_nonneg fun j _ => sq_nonneg _
      have h3 := mul_le_mul_of_nonneg_right (hbn_card_erase_le i) h2
      nlinarith [sq_nonneg (h x - ∑ j ∈ Finset.univ.erase i, G j x)]
    have iG2 : ∀ j ∈ Finset.univ.erase i, Integrable (fun x => G j x ^ 2) (volume.restrict V) :=
      fun j hj => (hGL' j hj).integrable_sq
    have iS := integrable_finsetSum _ iG2
    have hsT : ∑ j ∈ Finset.univ.erase i, ∫ x in V, G j x ^ 2 ≤ d * T :=
      (Finset.sum_le_sum fun j hj => hGb j (Finset.ne_of_mem_erase hj)).trans (by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hbn_card_erase_le i) hT)
    calc ∫ x in V, (-(h x + ∑ j ∈ Finset.univ.erase i, G j x)) ^ 2
        ≤ ∫ x in V, (2 * h x ^ 2 + 2 * d * ∑ j ∈ Finset.univ.erase i, G j x ^ 2) :=
          integral_mono hm.integrable_sq ((hh.integrable_sq.const_mul 2).add (iS.const_mul _)) hpt
      _ = 2 * (∫ x in V, h x ^ 2) + 2 * d * ∑ j ∈ Finset.univ.erase i, ∫ x in V, G j x ^ 2 := by
          rw [integral_add (hh.integrable_sq.const_mul 2) (iS.const_mul _), integral_const_mul,
            integral_const_mul, integral_finsetSum _ iG2]
      _ ≤ 2 * (∫ x in V, h x ^ 2) + 2 * d * (d * T) := by
          have : (0 : ℝ) ≤ 2 * d := by positivity
          nlinarith
  · -- the weak derivative
    have hφL := hbn_memLp_test hφ V
    have h1 := (heq.mono' hVW).2.2 φ hφ
    beta_reduce at h1
    have hd : ∀ x, dot (F x) (gradient φ x) = ∑ j, F x j * coordinateDerivative j φ x :=
      fun x => rfl
    simp only [hd] at h1
    have iF : ∀ j ∈ (Finset.univ : Finset (Fin d)),
        Integrable (fun x => F x j * coordinateDerivative j φ x) (volume.restrict V) :=
      fun j _ => (hF.eval j).integrable_mul (hbn_memLp_coordinateDerivative hφ j V)
    rw [integral_finsetSum _ iF, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h1
    have hsum : ∑ j ∈ Finset.univ.erase i, ∫ x in V, F x j * coordinateDerivative j φ x =
        ∑ j ∈ Finset.univ.erase i, -∫ x in V, G j x * φ x :=
      Finset.sum_congr rfl fun j hj => (hG j (Finset.ne_of_mem_erase hj)).2.2 φ hφ
    have iGφ : ∀ j ∈ Finset.univ.erase i,
        Integrable (fun x => G j x * φ x) (volume.restrict V) :=
      fun j hj => (hGL' j hj).integrable_mul hφL
    have ihφ : Integrable (fun x => h x * φ x) (volume.restrict V) := hh.integrable_mul hφL
    have e2 : ∫ x in V, -(h x + ∑ j ∈ Finset.univ.erase i, G j x) * φ x =
        -((∫ x in V, h x * φ x) + ∑ j ∈ Finset.univ.erase i, ∫ x in V, G j x * φ x) := by
      rw [← integral_finsetSum _ iGφ, ← integral_add ihφ (integrable_finsetSum _ iGφ),
        ← integral_neg]
      congr 1
      funext x
      rw [neg_mul, add_mul, Finset.sum_mul]
    have e3 : ∫ x in V, -h x * φ x = -∫ x in V, h x * φ x := by
      simp only [neg_mul, integral_neg]
    rw [hsum, Finset.sum_neg_distrib, e3] at h1
    beta_reduce
    rw [e2]
    linarith

/-! ### The normal second derivative -/

/-- The pointwise bound of the normal difference quotient: with `b = (M e_i)_i ≥ 1`,
`q_i b = (Mq)_i - (MP)_i` where `P = q - q_i e_i`, so
`q_i² ≤ 3 ((Mq)_i + E_i)² + 3Λ² ∑_{k ≠ i} q_k² + 3 |E_i|²`. -/
private theorem hbn_normal_pointwise {Λ L : ℝ} {M : Mat d} {q E p : Vec d} {i : Fin d}
    (hcoer : euclideanSq (unitVector i : Vec d) ≤ dot (unitVector i) (M *ᵥ unitVector i))
    (hbdd : ∀ ξ, euclideanNorm (M *ᵥ ξ) ≤ Λ * euclideanNorm ξ)
    (hE : euclideanSq E ≤ L ^ 2 * euclideanSq p) :
    q i ^ 2 ≤ 3 * ((M *ᵥ q) i + E i) ^ 2 + 3 * Λ ^ 2 * ∑ k ∈ Finset.univ.erase i, q k ^ 2 +
      3 * L ^ 2 * euclideanSq p := by
  have hb : 1 ≤ (M *ᵥ unitVector i) i := by
    have h1 : euclideanSq (unitVector i : Vec d) = 1 := by
      simp [euclideanSq, dot, unitVector, Pi.single_apply]
    have h2 : dot (unitVector i) (M *ᵥ unitVector i) = (M *ᵥ unitVector i) i := by
      simp only [dot, unitVector, Pi.single_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [h1, h2] at hcoer
    exact hcoer
  obtain ⟨P, hPdef⟩ : ∃ P : Vec d, P = q - q i • unitVector i := ⟨_, rfl⟩
  have hMq : (M *ᵥ q) i = q i * (M *ᵥ unitVector i) i + (M *ᵥ P) i := by
    rw [hPdef, Matrix.mulVec_sub, Matrix.mulVec_smul]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hP : euclideanSq P = ∑ k ∈ Finset.univ.erase i, q k ^ 2 := by
    unfold euclideanSq dot
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hPi : P i = 0 := by simp [hPdef, unitVector]
    rw [hPi, mul_zero, zero_add]
    exact Finset.sum_congr rfl fun k hk => by
      rw [hPdef, sq]
      simp [unitVector, Finset.ne_of_mem_erase hk]
  have hc : (M *ᵥ P) i ^ 2 ≤ Λ ^ 2 * ∑ k ∈ Finset.univ.erase i, q k ^ 2 := by
    rw [← hP]
    exact (hbn_sq_apply_le_euclideanSq _ i).trans (euclideanSq_le_of_euclideanNorm_le_mul (hbdd P))
  have he : E i ^ 2 ≤ L ^ 2 * euclideanSq p := (hbn_sq_apply_le_euclideanSq E i).trans hE
  have hqb : q i ^ 2 ≤ (q i * (M *ᵥ unitVector i) i) ^ 2 := by
    rw [mul_pow]
    have hb2 : 1 ≤ (M *ᵥ unitVector i) i ^ 2 := by nlinarith
    nlinarith [sq_nonneg (q i)]
  rw [hMq]
  nlinarith [sq_nonneg (q i * (M *ᵥ unitVector i) i + (M *ᵥ P) i + E i + (M *ᵥ P) i),
    sq_nonneg (q i * (M *ᵥ unitVector i) i + (M *ᵥ P) i + E i + E i),
    sq_nonneg ((M *ᵥ P) i - E i)]

/-- The normal second derivative: if `∂_i (B∇w)_i = G_i ∈ L²(V)` and the mixed derivatives
`∂_i ∂_k w = g_k`, `k ≠ i`, are in `L²(V)` with `‖g_k‖²_{L²(V)} ≤ T`, then `∂_i ∂_i w ∈ L²(V)` with
`‖∂_i ∂_i w‖²_{L²(V)} ≤ 3 (‖G_i‖²_{L²(V)} + Λ² d T + L² ‖∇w‖²_{L²(W)})`. -/
private theorem hbn_normal {Λ L : ℝ} {W V : Set (Vec d)} (hVo : IsOpen V) (hVW : V ⊆ W)
    {B : Vec d → Mat d} (hcoer : ∀ x ∈ W, ∀ ξ, euclideanSq ξ ≤ dot ξ (B x *ᵥ ξ))
    (hbdd : ∀ x ∈ W, ∀ ξ, euclideanNorm (B x *ᵥ ξ) ≤ Λ * euclideanNorm ξ)
    (hLip : ∀ x ∈ W, ∀ y ∈ W, ∀ ξ,
      euclideanNorm ((B x - B y) *ᵥ ξ) ≤ L * euclideanNorm (x - y) * euclideanNorm ξ)
    {Dw : Vec d → Vec d} (hDw : MemLp Dw 2 (volume.restrict W))
    (hF : MemLp (fun x => B x *ᵥ Dw x) 2 (volume.restrict W)) {i : Fin d} {Gi : Vec d → ℝ}
    (hGi : HasWeakPartialDerivative V i (fun x => (B x *ᵥ Dw x) i) Gi)
    (hGiL : MemLp Gi 2 (volume.restrict V)) {g : Fin d → Vec d → ℝ}
    (hg : ∀ k, k ≠ i → HasWeakPartialDerivative V i (fun x => Dw x k) (g k))
    (hgL : ∀ k, k ≠ i → MemLp (g k) 2 (volume.restrict V)) {T : ℝ} (hT : 0 ≤ T)
    (hgb : ∀ k, k ≠ i → ∫ x in V, g k x ^ 2 ≤ T) :
    ∃ G : Vec d → ℝ, MemLp G 2 (volume.restrict V) ∧
      ∫ x in V, G x ^ 2 ≤
        3 * ((∫ x in V, Gi x ^ 2) + Λ ^ 2 * (d * T) + L ^ 2 * ∫ x in W, euclideanSq (Dw x)) ∧
      HasWeakPartialDerivative V i (fun x => Dw x i) G := by
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ,
      M = 3 * ((∫ x in V, Gi x ^ 2) + Λ ^ 2 * (d * T) + L ^ 2 * ∫ x in W, euclideanSq (Dw x)) :=
    ⟨_, rfl⟩
  have hY : 0 ≤ ∫ x in W, euclideanSq (Dw x) := integral_nonneg fun _ => euclideanSq_nonneg _
  have hM : 0 ≤ M := by
    rw [hMdef]
    have h1 : 0 ≤ ∫ x in V, Gi x ^ 2 := integral_nonneg fun _ => sq_nonneg _
    have h2 : 0 ≤ Λ ^ 2 * (d * T) := by positivity
    have h3 : 0 ≤ L ^ 2 * ∫ x in W, euclideanSq (Dw x) := mul_nonneg (sq_nonneg _) hY
    linarith
  have hFV : MemLp (fun x => B x *ᵥ Dw x) 2 (volume.restrict V) :=
    hF.mono_measure (Measure.restrict_mono hVW le_rfl)
  have hDwV : MemLp Dw 2 (volume.restrict V) :=
    hDw.mono_measure (Measure.restrict_mono hVW le_rfl)
  have key : ∀ s : ℝ, s ≠ 0 → |s| < 1 → ∀ V' : Set (Vec d),
      (∀ t, |t| ≤ |s| → ∀ x ∈ V', x + t • unitVector i ∈ V) →
      eLpNorm (differenceQuotient i s fun x => Dw x i) 2 (volume.restrict V') ≤
        ENNReal.ofReal √M := by
    intro s hs _ V' hV'
    obtain ⟨S, hSdef⟩ : ∃ S : Set (Vec d),
        S = {x | ∀ t, |t| ≤ |s| → x + t • unitVector i ∈ V} := ⟨_, rfl⟩
    have hSo : IsOpen S := hSdef ▸ hbn_isOpen_setOf_forall_add_smul_mem hVo i |s|
    have hV'S : V' ⊆ S := fun x hx => by
      rw [hSdef]
      exact fun t ht => hV' t ht x hx
    have hSsh : ∀ t, |t| ≤ |s| → ∀ x ∈ S, x + t • unitVector i ∈ V := fun t ht x hx => by
      rw [hSdef] at hx
      exact hx t ht
    have hSV : ∀ x ∈ S, x ∈ V := fun x hx => by simpa using hSsh 0 (by simp) x hx
    have hSs : ∀ x ∈ S, x + s • unitVector i ∈ V := hSsh s le_rfl
    refine (eLpNorm_mono_measure _ (Measure.restrict_mono hV'S le_rfl)).trans ?_
    have hm := hbn_memLp_differenceQuotient (hDwV.eval i) hSV hSs
    refine eLpNorm_two_le_of_integral_sq_le hm ?_
    have hmF := hbn_memLp_differenceQuotient (hFV.eval i) hSV hSs
    have ik : ∀ k ∈ Finset.univ.erase i, Integrable
        (fun x => differenceQuotient i s (fun x => Dw x k) x ^ 2) (volume.restrict S) :=
      fun k _ => (hbn_memLp_differenceQuotient (hDwV.eval k) hSV hSs).integrable_sq
    have iS := integrable_finsetSum _ ik
    have hDwS : MemLp Dw 2 (volume.restrict S) :=
      hDwV.mono_measure (Measure.restrict_mono hSV le_rfl)
    have ip : Integrable (fun x => euclideanSq (Dw x)) (volume.restrict S) :=
      integrable_dot_of_memLp_two hDwS hDwS
    have i1 : Integrable (fun x => 3 * differenceQuotient i s (fun x => (B x *ᵥ Dw x) i) x ^ 2)
        (volume.restrict S) := hmF.integrable_sq.const_mul 3
    have i2 : Integrable (fun x => 3 * Λ ^ 2 *
        ∑ k ∈ Finset.univ.erase i, differenceQuotient i s (fun x => Dw x k) x ^ 2)
        (volume.restrict S) := iS.const_mul _
    have i3 : Integrable (fun x => 3 * L ^ 2 * euclideanSq (Dw x)) (volume.restrict S) :=
      ip.const_mul _
    have i12 : Integrable (fun x => 3 * differenceQuotient i s (fun x => (B x *ᵥ Dw x) i) x ^ 2 +
        3 * Λ ^ 2 * ∑ k ∈ Finset.univ.erase i, differenceQuotient i s (fun x => Dw x k) x ^ 2)
        (volume.restrict S) := i1.add i2
    have i123 : Integrable (fun x => 3 * differenceQuotient i s (fun x => (B x *ᵥ Dw x) i) x ^ 2 +
        3 * Λ ^ 2 * ∑ k ∈ Finset.univ.erase i, differenceQuotient i s (fun x => Dw x k) x ^ 2 +
        3 * L ^ 2 * euclideanSq (Dw x)) (volume.restrict S) := i12.add i3
    have hpt : ∀ x ∈ S, differenceQuotient i s (fun x => Dw x i) x ^ 2 ≤
        3 * differenceQuotient i s (fun x => (B x *ᵥ Dw x) i) x ^ 2 +
          3 * Λ ^ 2 * ∑ k ∈ Finset.univ.erase i, differenceQuotient i s (fun x => Dw x k) x ^ 2 +
          3 * L ^ 2 * euclideanSq (Dw x) := by
      intro x hx
      obtain ⟨E, hE, hEb⟩ := hbn_flux_differenceQuotient hLip Dw i hs (hVW (hSV x hx))
        (hVW (hSs x hx))
      have hpw := hbn_normal_pointwise (i := i) (q := s⁻¹ • (Dw (x + s • unitVector i) - Dw x))
        (hcoer _ (hVW (hSs x hx)) (unitVector i)) (hbdd _ (hVW (hSs x hx))) hEb
      rw [← hE i] at hpw
      have hq : ∀ k, (s⁻¹ • (Dw (x + s • unitVector i) - Dw x)) k =
          differenceQuotient i s (fun x => Dw x k) x := fun k => by
        simp only [differenceQuotient, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, div_eq_mul_inv]
        ring
      simp only [hq] at hpw
      exact hpw
    have e1 : ∫ x in S, differenceQuotient i s (fun x => (B x *ᵥ Dw x) i) x ^ 2 ≤
        ∫ x in V, Gi x ^ 2 :=
      hbn_integral_sq_differenceQuotient_le hVo hGi (hFV.eval i) hGiL hSsh
    have e2 : ∑ k ∈ Finset.univ.erase i,
        ∫ x in S, differenceQuotient i s (fun x => Dw x k) x ^ 2 ≤ d * T :=
      (Finset.sum_le_sum fun k hk =>
        (hbn_integral_sq_differenceQuotient_le hVo (hg k (Finset.ne_of_mem_erase hk))
          (hDwV.eval k) (hgL k (Finset.ne_of_mem_erase hk)) hSsh).trans
          (hgb k (Finset.ne_of_mem_erase hk))).trans (by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hbn_card_erase_le i) hT)
    have e3 : ∫ x in S, euclideanSq (Dw x) ≤ ∫ x in W, euclideanSq (Dw x) :=
      setIntegral_mono_set (integrable_dot_of_memLp_two hDw hDw)
        (Eventually.of_forall fun x => euclideanSq_nonneg _)
        (show S ⊆ W from fun x hx => hVW (hSV x hx)).eventuallyLE
    calc ∫ x in S, differenceQuotient i s (fun x => Dw x i) x ^ 2
        ≤ ∫ x in S, (3 * differenceQuotient i s (fun x => (B x *ᵥ Dw x) i) x ^ 2 +
          3 * Λ ^ 2 * ∑ k ∈ Finset.univ.erase i, differenceQuotient i s (fun x => Dw x k) x ^ 2 +
          3 * L ^ 2 * euclideanSq (Dw x)) :=
          setIntegral_mono_on hm.integrable_sq i123 hSo.measurableSet hpt
      _ = 3 * (∫ x in S, differenceQuotient i s (fun x => (B x *ᵥ Dw x) i) x ^ 2) +
          3 * Λ ^ 2 * ∑ k ∈ Finset.univ.erase i,
            (∫ x in S, differenceQuotient i s (fun x => Dw x k) x ^ 2) +
          3 * L ^ 2 * ∫ x in S, euclideanSq (Dw x) := by
          rw [integral_add i12 i3, integral_add i1 i2, integral_const_mul,
            integral_const_mul, integral_const_mul, integral_finsetSum _ ik]
      _ ≤ M := by
          rw [hMdef]
          have f2 := mul_le_mul_of_nonneg_left e2 (sq_nonneg Λ)
          have f3 := mul_le_mul_of_nonneg_left e3 (sq_nonneg L)
          linarith
  obtain ⟨G, hG, hGM, hGd⟩ := exists_hasWeakPartialDerivative_of_eLpNorm_differenceQuotient_le
    hVo (hDwV.eval i) ENNReal.ofReal_ne_top one_pos key
  exact ⟨G, hG, hMdef ▸ integral_sq_le_of_eLpNorm_two_le hG hM hGM, hGd⟩

/-! ### The `H²` estimate on the half-ball -/

/-- **`H²` estimate at a flat boundary** (Armstrong–Kuusi–Mourrat, Proposition B.18, the boundary
step of Grisvard 2.4.2.5). Let `W = B_R(z) ∩ {y_i > 0}` and `V = B_{R/2}(z) ∩ {y_i > 0}`. There is
`C(d, R, Λ, L)` such that: if `B` satisfies `|ξ|² ≤ ξ·B(x)ξ`, `|B(x)ξ| ≤ Λ|ξ|` and
`|(B(x) - B(y))ξ| ≤ L|x - y||ξ|` in `W`, `w ∈ H¹(W)` vanishes on the flat part (`ηw ∈ H¹₀(W)`, with
gradient `η∇w + w∇η`, for every smooth `η` with compact support in `B_R(z)`), and
`-∇·(B∇w) = h` in `W` with `h ∈ L²(W)`, then `w ∈ H²(V)` with second derivatives `D2w` and
`‖∂_k ∂_j w‖²_{L²(V)} ≤ C (‖∇w‖²_{L²(W)} + ‖h‖²_{L²(W)})` for all `j`, `k`. -/
theorem exists_isW2p_halfBall_of_hasWeakDivergence (i : Fin d) (z : Vec d) {R : ℝ} (hR : 0 < R)
    (Λ L : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : Vec d → Mat d) (w : Vec d → ℝ) (Dw : Vec d → Vec d)
      (h : Vec d → ℝ),
      (∀ x ∈ ball z R ∩ {y | 0 < y i}, ∀ ξ, euclideanSq ξ ≤ dot ξ (B x *ᵥ ξ)) →
      (∀ x ∈ ball z R ∩ {y | 0 < y i}, ∀ ξ, euclideanNorm (B x *ᵥ ξ) ≤ Λ * euclideanNorm ξ) →
      (∀ x ∈ ball z R ∩ {y | 0 < y i}, ∀ y ∈ ball z R ∩ {y | 0 < y i}, ∀ ξ,
        euclideanNorm ((B x - B y) *ᵥ ξ) ≤ L * euclideanNorm (x - y) * euclideanNorm ξ) →
      H1 (ball z R ∩ {y | 0 < y i}) w Dw →
      (∀ η : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η → tsupport η ⊆ ball z R →
        H01 (ball z R ∩ {y | 0 < y i}) (fun x => η x * w x)
          (fun x => η x • Dw x + w x • gradient η x)) →
      MemLp h 2 (volume.restrict (ball z R ∩ {y | 0 < y i})) →
      HasWeakDivergence (ball z R ∩ {y | 0 < y i}) (fun x => B x *ᵥ Dw x) (fun x => -h x) →
      ∃ D2w : Fin d → Vec d → Vec d, IsW2p (ball z (R / 2) ∩ {y | 0 < y i}) 2 w Dw D2w ∧
        ∀ j k : Fin d, ∫ x in ball z (R / 2) ∩ {y | 0 < y i}, D2w j x k ^ 2 ≤
          C * ((∫ x in ball z R ∩ {y | 0 < y i}, euclideanSq (Dw x)) +
            ∫ x in ball z R ∩ {y | 0 < y i}, h x ^ 2) := by
  -- the constants
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ,
      C₁ = 8 + 4 * ((4 * Λ ^ 2 + 7) * (32 / (5 * R / 8 - R / 2)) ^ 2 + 3 * L ^ 2) := ⟨_, rfl⟩
  have hC₁0 : 0 ≤ C₁ := by rw [hC₁]; positivity
  obtain ⟨Mb, hMb⟩ : ∃ Mb : ℝ, Mb = 2 * Λ ^ 2 * C₁ + 2 * L ^ 2 := ⟨_, rfl⟩
  have hMb0 : 0 ≤ Mb := by rw [hMb]; positivity
  obtain ⟨Mc, hMc⟩ : ∃ Mc : ℝ, Mc = 2 + 2 * d * (d * Mb) := ⟨_, rfl⟩
  have hMc0 : 0 ≤ Mc := by rw [hMc]; positivity
  obtain ⟨Md, hMd⟩ : ∃ Md : ℝ, Md = 3 * (Mc + Λ ^ 2 * (d * C₁) + L ^ 2) := ⟨_, rfl⟩
  have hMd0 : 0 ≤ Md := by rw [hMd]; positivity
  refine ⟨C₁ + Md, add_nonneg hC₁0 hMd0,
    fun B w Dw h hcoer hbdd hLip hw hbc hh heq => ?_⟩
  -- the sets and the data
  have hVo := hbn_isOpen_halfBall z (R / 2) i
  have hVW : ball z (R / 2) ∩ {y | 0 < y i} ⊆ ball z R ∩ {y | 0 < y i} :=
    hbn_halfBall_mono (by linarith) i
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ∫ x in ball z R ∩ {y | 0 < y i}, euclideanSq (Dw x) := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H, H = ∫ x in ball z R ∩ {y | 0 < y i}, h x ^ 2 := ⟨_, rfl⟩
  have hY0 : 0 ≤ Y := hY ▸ integral_nonneg fun x => euclideanSq_nonneg _
  have hH0 : 0 ≤ H := hH ▸ integral_nonneg fun x => sq_nonneg _
  have hYH : 0 ≤ Y + H := add_nonneg hY0 hH0
  have hF := memLp_mulVec_of_euclideanNorm_le (hbn_isOpen_halfBall z R i).measurableSet hbdd
    hw.2.1 heq.1
  have hFV := hF.mono_measure (Measure.restrict_mono hVW le_rfl)
  have hDwV := hw.2.1.mono_measure (Measure.restrict_mono hVW le_rfl)
  have hhV := hh.mono_measure (Measure.restrict_mono hVW le_rfl)
  -- the tangential second derivatives
  have htan := fun (k : Fin d) (hk : k ≠ i) (j : Fin d) =>
    exists_hasWeakPartialDerivative_halfBall_tangential hk hR hcoer hbdd hLip hw hbc hh heq j
  choose gT hgTL hgTb hgTd using htan
  simp only [← hC₁, ← hY, ← hH] at hgTb
  -- the tangential flux derivatives
  have hflux : ∀ j, j ≠ i → ∃ G : Vec d → ℝ,
      MemLp G 2 (volume.restrict (ball z (R / 2) ∩ {y | 0 < y i})) ∧
      ∫ x in ball z (R / 2) ∩ {y | 0 < y i}, G x ^ 2 ≤ Mb * (Y + H) ∧
      HasWeakPartialDerivative (ball z (R / 2) ∩ {y | 0 < y i}) j
        (fun x => (B x *ᵥ Dw x) j) G := by
    intro j hj
    obtain ⟨G, hG, hGb, hGd⟩ := hbn_flux_partial hVo hVW hbdd hLip hw.2.1 hF (j := j)
      (s₀ := R / 8) (T := C₁ * (Y + H)) (by positivity)
      (fun s hs x hx => add_smul_unitVector_mem_halfBall hj hx (by linarith))
      (fun s hs0 hs => by
        rw [hC₁, hY, hH]
        exact integral_euclideanSq_differenceQuotient_gradient_halfBall_le hj hR hcoer hbdd hLip
          hw hbc hh heq hs0 hs)
    refine ⟨G, hG, hGb.trans ?_, hGd⟩
    rw [← hY, hMb]
    nlinarith [mul_nonneg (sq_nonneg L) hH0]
  choose GF hGFL hGFb hGFd using hflux
  obtain ⟨G, hGdef⟩ : ∃ G : Fin d → Vec d → ℝ,
      G = fun j => if hj : j = i then 0 else GF j hj := ⟨_, rfl⟩
  have hGj : ∀ j (hj : j ≠ i), G j = GF j hj := fun j hj => by
    rw [hGdef]
    simp [hj]
  -- the normal flux derivative
  obtain ⟨hGiL, hGib, hGid⟩ := hbn_normal_flux hVW heq hFV hhV (i := i) (G := G)
    (fun j hj => by rw [hGj j hj]; exact hGFd j hj) (fun j hj => by rw [hGj j hj]; exact hGFL j hj)
    (mul_nonneg hMb0 hYH) (fun j hj => by rw [hGj j hj]; exact hGFb j hj)
  have hhVH : ∫ x in ball z (R / 2) ∩ {y | 0 < y i}, h x ^ 2 ≤ H := hH ▸
    setIntegral_mono_set hh.integrable_sq (Eventually.of_forall fun x => sq_nonneg _)
      hVW.eventuallyLE
  -- the normal second derivative
  obtain ⟨gN, hgNL, hgNb, hgNd⟩ := hbn_normal hVo hVW hcoer hbdd hLip hw.2.1 hF hGid hGiL
    (g := fun k => if hk : k = i then 0 else gT k hk i)
    (fun k hk => by
      simp only [hk, ↓reduceDIte]
      exact hbn_hasWeakPartialDerivative_comm (hw.2.2.mono hVW) (hgTd k hk i))
    (fun k hk => by simp only [hk, ↓reduceDIte]; exact hgTL k hk i) (mul_nonneg hC₁0 hYH)
    (fun k hk => by simp only [hk, ↓reduceDIte]; exact hgTb k hk i)
  rw [← hY] at hgNb
  have hgNb' : ∫ x in ball z (R / 2) ∩ {y | 0 < y i}, gN x ^ 2 ≤ Md * (Y + H) := by
    refine hgNb.trans ?_
    rw [hMd, hMc]
    nlinarith [mul_nonneg (sq_nonneg L) hH0, mul_nonneg hMb0 hYH]
  -- the assembly
  obtain ⟨D2w, hD2w⟩ : ∃ D2w : Fin d → Vec d → Vec d, D2w = fun k x m =>
      if hm : m = i then (if hk : k = i then gN x else gT k hk i x) else gT m hm k x := ⟨_, rfl⟩
  have hDne : ∀ k m (hm : m ≠ i), (fun x => D2w k x m) = gT m hm k := fun k m hm => by
    funext x
    rw [hD2w]
    simp [hm]
  have hDki : ∀ k (hk : k ≠ i), (fun x => D2w k x i) = gT k hk i := fun k hk => by
    funext x
    rw [hD2w]
    simp [hk]
  have hDii : (fun x => D2w i x i) = gN := by
    funext x
    rw [hD2w]
    simp
  refine ⟨D2w, ⟨⟨hw.1.mono_measure (Measure.restrict_mono hVW le_rfl), hDwV, hw.2.2.mono hVW⟩,
    fun k => ⟨hDwV.eval k, MemLp.of_eval fun m => ?_, fun m => ?_⟩⟩, fun j k => ?_⟩
  · by_cases hm : m = i
    · rw [hm]
      by_cases hk : k = i
      · rw [hk, hDii]
        exact hgNL
      · rw [hDki k hk]
        exact hgTL k hk i
    · rw [hDne k m hm]
      exact hgTL m hm k
  · by_cases hm : m = i
    · rw [hm]
      by_cases hk : k = i
      · rw [hk, hDii]
        exact hgNd
      · rw [hDki k hk]
        exact hbn_hasWeakPartialDerivative_comm (hw.2.2.mono hVW) (hgTd k hk i)
    · rw [hDne k m hm]
      exact hgTd m hm k
  · rw [← hY, ← hH]
    have hC₁le : C₁ * (Y + H) ≤ (C₁ + Md) * (Y + H) := by nlinarith [mul_nonneg hMd0 hYH]
    by_cases hk : k = i
    · rw [hk]
      by_cases hj : j = i
      · have e : ∀ x, D2w j x i = gN x := fun x => by rw [hj]; exact congrFun hDii x
        simp only [e]
        exact hgNb'.trans (by nlinarith [mul_nonneg hC₁0 hYH])
      · have e : ∀ x, D2w j x i = gT j hj i x := fun x => congrFun (hDki j hj) x
        simp only [e]
        exact (hgTb j hj i).trans hC₁le
    · have e : ∀ x, D2w j x k = gT k hk j x := fun x => congrFun (hDne j k hk) x
      simp only [e]
      exact (hgTb k hk j).trans hC₁le

end QSH
