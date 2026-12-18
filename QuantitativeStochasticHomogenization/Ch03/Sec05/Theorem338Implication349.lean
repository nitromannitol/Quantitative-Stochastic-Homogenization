import QuantitativeStochasticHomogenization.Ch03.Sec05.Theorem338Implication349Psi

/-!
# Theorem 3.38, (iii)_k with boundary data: the implication (3.49) on `H_e`

Armstrong–Kuusi–Mourrat, proof of Theorem 3.38 (Exercise 3.39, p. 117), the step (3.49) of
the proof of Theorem 3.8 (pp. 93–94) on the half balls `E_r = B_r ∩ H_e`, with boundary data
(below `r₀` the estimate is `enlarge_iii_halfSpace`):
* `exists_phi_of_psi`: from `ψ ∈ A_{k+1}(H_e)` with a trace of degree at most `k` and
  `(3.74)` with the data term (`exists_psi_data`), `(i)_{k+1}` gives `p_ψ`, which agrees a.e.
  on `H_e` with `q_ψ ∈ Ā_{k+1}` (by (3.143)); the top component `π_{k+1} q_ψ` vanishes on `∂H_e`
  (`HalfSpace358.eval_homogeneousComponent_trace_eq` at degree `k + 1`); `(ii)_{k+1}` (with the trace clause)
  gives `ψ̃` with the trace `π_{k+1} q_ψ`, hence zero trace; `φ := ψ − ψ̃ ∈ A_k(H_e)`; (3.75)
  with the data term and the triangle inequality, as printed;
* `implication_349_halfSpace`: the frozen form of `(iii)_k` (ENNReal, with
  `[∇^k g]_{C^{0,γ}(B_R ∩ ∂H_e)}`) above `r₀`, for one coefficient field; for
  `[∇^k g]_{C^{0,γ}} = ∞` the estimate holds with `φ = 0`.

Filled gap: Theorem 3.38 is left as Exercise 3.39
(p. 117); its template, (3.49) (pp. 93–94), has no boundary data. On H_e, (iii)_k with
data g ∈ C^{k,γ} (k ⩾ 1) is reduced to zero data as follows:
- subtract φ_q, where q ∈ Ā_k has trace T_k g and
  ‖q‖_{L̲²(E_R)} ⩽ C(‖u‖_{L̲²(E_R)} + R^{k+γ}[∇^k g]) (Lemma 3.31 at scale R and the trace bound of
  E-3.35-q);
- replace by the a-harmonic v with zero trace on E_R, whose error is bounded at every r ∈ [X, R]
  by C R^{k+γ}[∇^k g], using the step of (3.146)⁰ at degree 0 with the data (g − T_k g)∘π_e;
- apply the zero-data (iii')_{k+1};
- run (3.49) as printed, (3.75) with the data term. The top part of q_ψ vanishes on ∂H_e by the
  Step 4 trace lemma.
A single replacement controls the error only in L̲²(E_R): the factor (r/s)^{d/2} of (3.144) is not
in (3.149).
-/

open MeasureTheory Filter Set Topology MvPolynomial
open scoped ENNReal

noncomputable section

namespace QSH

namespace HalfSpace349

open HalfSpace346 HalfSpace348 HalfSpace350

variable {n : ℕ}

/-! ## The step (3.49) -/

/-- The bound `‖ψ − π_{k+1} q‖_{L̲²(E_r)} ⩽ M r^{k+1−δ}` above `r₀ ⩾ 1`, from
`‖ψ − q‖_{L̲²(E_r)} ⩽ C₁ r^{−δ} ‖q‖_{L̲²(E_r)}` (`(i)_{k+1}`), the growth of `q` and of
`q − π_{k+1} q` (`scalarRms_poly_growth_halfBall`), and `δ ⩽ 1`. -/
private theorem exists_top_growth {e : Vec (n + 1)} (he : euclideanNorm e = 1) {k : ℕ}
    {r₀ δ C₁ : ℝ} (hr₀ : 1 ≤ r₀) (hδ1 : δ ≤ 1) (hC₁ : 0 ≤ C₁) {ψ : Vec (n + 1) → ℝ}
    (hψm : ∀ t : ℝ, 0 < t → MemLp ψ 2 (volume.restrict (ball (0 : Vec (n + 1)) t ∩ halfSpace e)))
    {Q : MvPolynomial (Fin (n + 1)) ℝ} (hQ : Q.totalDegree ≤ k + 1)
    (hb : ∀ r : ℝ, r₀ ≤ r → scalarRms volume (ball 0 r ∩ halfSpace e)
      (fun x => ψ x - eval x Q) ≤
        C₁ * r ^ (-δ) * scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => eval x Q)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r : ℝ, r₀ ≤ r → scalarRms volume (ball 0 r ∩ halfSpace e)
      (fun x => ψ x - eval x (homogeneousComponent (k + 1) Q)) ≤
        M * r ^ (((k + 1 : ℕ) : ℝ) - δ) := by
  obtain ⟨Cg, hCg, hg⟩ := scalarRms_poly_growth_halfBall (n := n) (k + 1)
  obtain ⟨Cg', hCg', hg'⟩ := scalarRms_poly_growth_halfBall (n := n) k
  set n1 := scalarRms volume (ball (0 : Vec (n + 1)) 1 ∩ halfSpace e) (fun x => eval x Q)
  set n3 := scalarRms volume (ball (0 : Vec (n + 1)) 1 ∩ halfSpace e)
    (fun x => eval x (truncPoly k Q))
  have hn1 : 0 ≤ n1 := scalarRms_nonneg _ _
  have hn3 : 0 ≤ n3 := scalarRms_nonneg _ _
  refine ⟨C₁ * Cg * n1 + Cg' * n3, by positivity, fun r hr => ?_⟩
  have hr1 : 1 ≤ r := hr₀.trans hr
  have hr0 : 0 < r := by linarith
  have h1 : scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => eval x Q) ≤ Cg * r ^ (k + 1) * n1 :=
    by simpa only [mul_one] using hg e he Q hQ r 1 one_pos hr1
  have h3 : scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => eval x (truncPoly k Q)) ≤
      Cg' * r ^ k * n3 := by
    simpa only [mul_one] using hg' e he _ (totalDegree_truncPoly k Q) r 1 one_pos hr1
  have hsplit : (fun x => ψ x - eval x (homogeneousComponent (k + 1) Q)) =
      fun x => (ψ x - eval x Q) + eval x (truncPoly k Q) := by
    funext x; rw [eval_eq_truncPoly_add hQ x]; ring
  have hm : scalarRms volume (ball 0 r ∩ halfSpace e)
      (fun x => ψ x - eval x (homogeneousComponent (k + 1) Q)) ≤
      scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => ψ x - eval x Q) +
        scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => eval x (truncPoly k Q)) := by
    rw [hsplit]
    exact scalarRms_add_le (f := fun x => ψ x - eval x Q) (g := fun x => eval x (truncPoly k Q))
      ((hψm r hr0).sub (memLp_eval_halfBall Q e r).1) (memLp_eval_halfBall (truncPoly k Q) e r).1
  have hpow1 : r ^ (-δ) * r ^ (k + 1) = r ^ (((k + 1 : ℕ) : ℝ) - δ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hr0]; ring_nf
  have hpow2 : r ^ k ≤ r ^ (((k + 1 : ℕ) : ℝ) - δ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hr1 (by push_cast; linarith)
  have hδ0 : 0 ≤ r ^ (-δ) := Real.rpow_nonneg hr0.le _
  calc _ ≤ _ := hm
    _ ≤ C₁ * r ^ (-δ) * (Cg * r ^ (k + 1) * n1) + Cg' * r ^ k * n3 :=
        add_le_add ((hb r hr).trans (mul_le_mul_of_nonneg_left h1 (by positivity))) h3
    _ = C₁ * Cg * n1 * (r ^ (-δ) * r ^ (k + 1)) + Cg' * n3 * r ^ k := by ring
    _ ≤ C₁ * Cg * n1 * r ^ (((k + 1 : ℕ) : ℝ) - δ) + Cg' * n3 * r ^ (((k + 1 : ℕ) : ℝ) - δ) := by
        rw [hpow1]; gcongr
    _ = _ := by ring

/-- `φ = ψ − ψ̃ ∈ A_k(H_e)` (the printed growth `r^{k+1−δ}`, as in `implication_349`): with
`‖ψ − π‖_{L̲²(E_r)} ⩽ M r^{k+1−δ}` and `‖ψ̃ − π‖_{L̲²(E_r)} ⩽ C₂ r^{−δ} ‖π‖_{L̲²(E_r)}` for
`r ⩾ r₀`, `π` homogeneous of degree `k + 1`, `r^{−(k+1)} ‖ψ − ψ̃‖_{L̲²(E_r)} → 0`. -/
private theorem tendsto_sub_corrector {e : Vec (n + 1)} (he : euclideanNorm e = 1) {k : ℕ}
    {r₀ δ M C₂ : ℝ} (hr₀ : 0 < r₀) (hδ : 0 < δ) {ψ ψt : Vec (n + 1) → ℝ}
    (hψm : ∀ t : ℝ, 0 < t → MemLp ψ 2 (volume.restrict (ball (0 : Vec (n + 1)) t ∩ halfSpace e)))
    (hψtm : ∀ t : ℝ, 0 < t →
      MemLp ψt 2 (volume.restrict (ball (0 : Vec (n + 1)) t ∩ halfSpace e)))
    {Q : MvPolynomial (Fin (n + 1)) ℝ}
    (hM : ∀ r : ℝ, r₀ ≤ r → scalarRms volume (ball 0 r ∩ halfSpace e)
      (fun x => ψ x - eval x (homogeneousComponent (k + 1) Q)) ≤
        M * r ^ (((k + 1 : ℕ) : ℝ) - δ))
    (hψt : ∀ r : ℝ, r₀ ≤ r → scalarRms volume (ball 0 r ∩ halfSpace e)
      (fun x => ψt x - eval x (homogeneousComponent (k + 1) Q)) ≤
        C₂ * r ^ (-δ) * scalarRms volume (ball 0 r ∩ halfSpace e)
          (fun x => eval x (homogeneousComponent (k + 1) Q))) :
    Tendsto (fun r : ℝ => (r ^ (k + 1))⁻¹ * scalarRms volume (ball 0 r ∩ halfSpace e)
      (fun x => ψ x - ψt x)) atTop (𝓝 0) := by
  set π := fun x => eval x (homogeneousComponent (k + 1) Q) with hπ
  set nπ := scalarRms volume (ball (0 : Vec (n + 1)) 1 ∩ halfSpace e) π
  have hlim : Tendsto (fun r : ℝ => (M + C₂ * nπ) * r ^ (-δ)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hδ).const_mul (M + C₂ * nπ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with r hr
    exact mul_nonneg (by positivity) (scalarRms_nonneg _ _)
  filter_upwards [eventually_ge_atTop r₀] with r hr
  have hr0 : 0 < r := lt_of_lt_of_le hr₀ hr
  have hπm := (memLp_eval_halfBall (homogeneousComponent (k + 1) Q) e r).1
  have hπr : scalarRms volume (ball 0 r ∩ halfSpace e) π = r ^ (k + 1) * nπ := by
    simpa only [mul_one] using scalarRms_halfBall_homogeneousComponent he (k + 1) Q hr0 1
  have h3 : scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => ψ x - ψt x) ≤
      scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => ψ x - π x) +
        scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => ψt x - π x) := by
    rw [show (fun x => ψ x - ψt x) = fun x => (ψ x - π x) - (ψt x - π x) from
      funext fun x => by ring]
    exact scalarRms_sub_le (f := fun x => ψ x - π x) (g := fun x => ψt x - π x)
      ((hψm r hr0).sub hπm) ((hψtm r hr0).sub hπm)
  have h2 := hψt r hr
  rw [hπr] at h2
  have hrk : 0 < r ^ (k + 1) := pow_pos hr0 _
  have hpow : r ^ (((k + 1 : ℕ) : ℝ) - δ) = r ^ (k + 1) * r ^ (-δ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hr0]; ring_nf
  have hsum := h3.trans (add_le_add (hM r hr) h2)
  rw [hpow] at hsum
  calc (r ^ (k + 1))⁻¹ * scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => ψ x - ψt x)
      ≤ (r ^ (k + 1))⁻¹ * (M * (r ^ (k + 1) * r ^ (-δ)) + C₂ * r ^ (-δ) * (r ^ (k + 1) * nπ)) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hrk.le)
    _ = _ := by field_simp

/-- **The step (3.49)** (filled gap): `(3.49)` on `H_e` from `ψ` (`exists_psi_data`). Above `r₀ ⩾ 1`, with
`(i)_{k+1}` (constant `C₁`, exponent `δ ∈ (0, 1]`, smallness `C₁ r₀^{−δ} ⩽ ½`), `(ii)_{k+1}` in
the form with the trace clause (constant `C₂`) and `HalfSpaceApprox` (for the Step 4 trace lemma): if
`ψ ∈ A_{k+1}(H_e)` has the trace `Pp` with `deg Pp ⩽ k` and
`‖u − ψ‖_{L̲²(E_r)} ⩽ K₄ ((r/R)^η (‖u‖_{L̲²(E_R)} + B) + B)` for `r ∈ [r₀, R]`, `η ⩾ k + 1`, then
some `φ ∈ A_k(H_e)` has `‖u − φ‖_{L̲²(E_r)} ⩽ C_f (r/R)^{k+1} ‖u‖_{L̲²(E_R)} + 2 C_f B` with
`C_f = K₄ + 2 (1 + C₂) C₂₇ (1 + 2K₄)`. Proof as printed (pp. 93–94): `p_ψ` from `(i)_{k+1}`,
`q_ψ ∈ Ā_{k+1}` with `p_ψ = q_ψ` a.e. on `H_e` (by (3.143)); `π_{k+1} q_ψ = 0` on `∂H_e`
(`HalfSpace358.eval_homogeneousComponent_trace_eq` at degree `k + 1`, with trace `Pp`); `ψ̃` from
`(ii)_{k+1}` for `π_{k+1} q_ψ`, so `ψ̃` has zero trace and `φ := ψ − ψ̃` has the trace `Pp`;
(3.75) with the data term: `‖ψ̃‖_{L̲²(E_r)} ⩽ 2 (1 + C₂) C₂₇ (1 + 2K₄) (r/R)^{k+1}
(‖u‖_{L̲²(E_R)} + B)` by the half-ball (3.27) (`scalarRms_homogeneousComponents_halfBall`). -/
theorem exists_phi_of_psi (hd : 2 ≤ n + 1) {Λ : ℝ} (hΛ : 1 ≤ Λ) (k : ℕ) :
    ∃ C27 : ℝ, 0 ≤ C27 ∧
    ∀ P : Measure (CoefficientField (n + 1) Λ), HomogenizedMatrixBounds (homogenizedMatrix P) Λ →
    ∀ e : Vec (n + 1), euclideanNorm e = 1 → ∀ (α s Ca Xa : ℝ) (a : CoefficientField (n + 1) Λ),
      0 < α * (((n + 1 : ℕ) : ℝ) - s) → HalfSpaceApprox P e α s Ca Xa a →
    ∀ r₀ δ C₁ C₂ K₄ η R B : ℝ, 1 ≤ r₀ → r₀ ≤ R → 0 < δ → δ ≤ 1 → 0 ≤ C₁ → 0 ≤ C₂ → 0 ≤ K₄ →
      (k : ℝ) + 1 ≤ η → 0 ≤ B → C₁ * r₀ ^ (-δ) ≤ 1 / 2 →
    (∀ ψ ∈ halfSpaceGrowthSpace a e (k + 1),
      ∃ p ∈ halfSpaceHarmonicSpace (homogenizedMatrix P) e (k + 1), ∀ R' : ℝ, r₀ ≤ R' →
        scalarRms volume (ball 0 R' ∩ halfSpace e) (fun x => ψ x - p x) ≤
          C₁ * R' ^ (-δ) * scalarRms volume (ball 0 R' ∩ halfSpace e) p) →
    (∀ p ∈ harmonicPolys (homogenizedMatrix P) (k + 1),
      ∃ φ ∈ halfSpaceGrowthSpace a e (k + 1),
        (∀ R' : ℝ, 0 < R' → IsSolutionHalfBall a e R' p φ) ∧ ∀ R' : ℝ, r₀ ≤ R' →
          scalarRms volume (ball 0 R' ∩ halfSpace e) (fun x => φ x - p x) ≤
            C₂ * R' ^ (-δ) * scalarRms volume (ball 0 R' ∩ halfSpace e) p) →
    ∀ u : Vec (n + 1) → ℝ, MemLp u 2 (volume.restrict (ball 0 R ∩ halfSpace e)) →
    ∀ ψ ∈ halfSpaceGrowthSpace a e (k + 1), ∀ Pp : MvPolynomial (Fin (n + 1)) ℝ,
      Pp.totalDegree ≤ k → (∀ R' : ℝ, 0 < R' → IsSolutionHalfBall a e R' (fun x => eval x Pp) ψ) →
      (∀ r : ℝ, r₀ ≤ r → r ≤ R →
        scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => u x - ψ x) ≤
          K₄ * ((r / R) ^ η * (scalarRms volume (ball 0 R ∩ halfSpace e) u + B) + B)) →
    ∃ φ ∈ halfSpaceGrowthSpace a e k, ∀ r : ℝ, r₀ ≤ r → r ≤ R →
      scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => u x - φ x) ≤
        (K₄ + 2 * (1 + C₂) * C27 * (1 + 2 * K₄)) * (r / R) ^ (k + 1) *
            scalarRms volume (ball 0 R ∩ halfSpace e) u +
          2 * (K₄ + 2 * (1 + C₂) * C27 * (1 + 2 * K₄)) * B := by
  obtain ⟨C27, hC27, h27⟩ := scalarRms_homogeneousComponents_halfBall (n := n) (k + 1)
  refine ⟨C27, hC27, fun P hA e he α s Ca Xa a hβ ha r₀ δ C₁ C₂ K₄ η R B hr₀ hR hδ hδ1 hC₁ hC₂
    hK₄ hη hB hsmall Hi Hii u hu ψ hψ Pp hPp hψtr hψb => ?_⟩
  have hr₀0 : 0 < r₀ := by linarith
  have hR0 : 0 < R := by linarith
  set E := fun t : ℝ => ball (0 : Vec (n + 1)) t ∩ halfSpace e with hE
  have hψm : ∀ t : ℝ, 0 < t → MemLp ψ 2 (volume.restrict (E t)) :=
    fun t ht => memLp_of_mem_halfSpaceGrowthSpace hψ ht
  -- `p_ψ` from `(i)_{k+1}`, and `q_ψ ∈ Ā_{k+1}` (by (3.143))
  obtain ⟨p, hp, hpb⟩ := Hi ψ hψ
  obtain ⟨q, hq, hpq, -⟩ :=
    HalfSpace338.exists_harmonicPolys_ae_eq_of_mem_halfSpaceHarmonicSpace hd hΛ hA he hp
  obtain ⟨⟨Q, hQ, hqQ⟩, -⟩ := id hq
  have hqfun : q = fun x => eval x Q := funext hqQ
  have hqb : ∀ r : ℝ, r₀ ≤ r → scalarRms volume (E r) (fun x => ψ x - eval x Q) ≤
      C₁ * r ^ (-δ) * scalarRms volume (E r) (fun x => eval x Q) := fun r hr => by
    have h1 : (fun x => ψ x - p x) =ᵐ[volume.restrict (halfSpace e)]
        fun x => ψ x - eval x Q := by
      filter_upwards [hpq] with x hx; rw [hx, hqQ]
    have h := hpb r hr
    rwa [scalarRms_halfBall_congr h1, scalarRms_halfBall_congr hpq, hqfun] at h
  -- the top component vanishes on `∂H_e` (Step 4 trace lemma at degree `k + 1`)
  set Pπ := homogeneousComponent (k + 1) Q with hPπ
  obtain ⟨M, hM0, hMb⟩ := exists_top_growth he hr₀ hδ1 hC₁ hψm hQ hqb
  have htr : ∀ x : Vec (n + 1), dot x e = 0 → eval x Pπ = 0 := fun x hx => by
    have h := HalfSpace358.eval_homogeneousComponent_trace_eq hd hΛ hA he hβ ha
      (Nat.le_add_left 1 k) (hPp.trans (Nat.le_succ k)) (fun R' hR' => hψtr R' hR')
      (homogeneousComponent_mem (k + 1) Q)
      (homogeneousComponent_mem_harmonicPolys hq hQ hqQ (k + 1))
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hr₀0 hM0 hδ
      (fun j => hMb _ (le_div_self hr₀0.le (pow_pos (by norm_num) j)
        (pow_le_one₀ (by norm_num) (by norm_num)))) hx
    rw [← h, homogeneousComponent_eq_zero _ _ (by omega)]
    simp
  -- `ψ̃` from `(ii)_{k+1}`
  obtain ⟨ψt, hψt, hψttr, hψtb⟩ :=
    Hii _ (homogeneousComponent_mem_harmonicPolys hq hQ hqQ (k + 1))
  have hψtm : ∀ t : ℝ, 0 < t → MemLp ψt 2 (volume.restrict (E t)) :=
    fun t ht => memLp_of_mem_halfSpaceGrowthSpace hψt ht
  refine ⟨fun x => ψ x - ψt x, ⟨⟨Pp, hPp, fun R' hR' => ?_⟩,
    tendsto_sub_corrector he hr₀0 hδ hψm hψtm hMb hψtb⟩, fun r hr hrR => ?_⟩
  · -- the trace of `ψ − ψ̃` is `Pp`
    have hd1 : ContDiff ℝ 1 (fun x : Vec (n + 1) => eval x Pp) := contDiff_eval_mvPolynomial Pp
    have hd2 : ContDiff ℝ 1 (fun x : Vec (n + 1) => eval x Pπ) := contDiff_eval_mvPolynomial Pπ
    have h := (hψtr R' hR').sub (hd1.differentiable one_ne_zero)
      (hd2.differentiable one_ne_zero) (hψttr R' hR')
    exact isSolutionHalfBall_congr_trace he (hd1.sub hd2) hd1
      (fun x hx => by simp only [htr x hx, sub_zero]) h
  -- the estimate
  have hr0 : 0 < r := by linarith
  set U := scalarRms volume (E R) u with hU
  have hU0 : 0 ≤ U := scalarRms_nonneg _ _
  have hπm : ∀ t : ℝ, MemLp (fun x => eval x Pπ) 2 (volume.restrict (E t)) :=
    fun t => (memLp_eval_halfBall Pπ e t).1
  have hQm : ∀ t : ℝ, MemLp (fun x => eval x Q) 2 (volume.restrict (E t)) :=
    fun t => (memLp_eval_halfBall Q e t).1
  -- the sizes at the scale `R`
  have hψR : scalarRms volume (E R) ψ ≤ (1 + 2 * K₄) * (U + B) := by
    have h := hψb R hR le_rfl
    rw [div_self hR0.ne', Real.one_rpow, one_mul] at h
    have h2 := scalarRms_le_add_of_sub hu (hψm R hR0)
    nlinarith
  have hQR : scalarRms volume (E R) (fun x => eval x Q) ≤ 2 * scalarRms volume (E R) ψ := by
    have h := hqb R hR
    have hs : C₁ * R ^ (-δ) ≤ 1 / 2 :=
      le_trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hr₀0 hR (by linarith)) hC₁) hsmall
    have h2 := scalarRms_le_add_of_sub (hψm R hR0) (hQm R)
    have hn := scalarRms_nonneg (E R) (fun x => eval x Q)
    nlinarith
  have hπR : scalarRms volume (E R) (fun x => eval x Pπ) ≤
      C27 * scalarRms volume (E R) (fun x => eval x Q) := by
    obtain ⟨-, h2⟩ := h27 e he Q hQ R hR0
    have hs := Finset.single_le_sum (f := fun m => scalarRms volume (E R)
      (fun x => eval x (homogeneousComponent m Q))) (fun i _ => scalarRms_nonneg _ _)
      (Finset.self_mem_range_succ (k + 1))
    exact hs.trans h2
  have hπr : scalarRms volume (E r) (fun x => eval x Pπ) =
      (r / R) ^ (k + 1) * scalarRms volume (E R) (fun x => eval x Pπ) := by
    have h := scalarRms_halfBall_homogeneousComponent he (k + 1) Q (div_pos hr0 hR0) R
    rwa [div_mul_cancel₀ _ hR0.ne'] at h
  have hρ0 : 0 ≤ (r / R) ^ (k + 1) := pow_nonneg (div_pos hr0 hR0).le _
  have hρ1 : (r / R) ^ (k + 1) ≤ 1 := pow_le_one₀ (div_pos hr0 hR0).le ((div_le_one hR0).2 hrR)
  -- (3.75) with the data term
  have hψtr' : scalarRms volume (E r) ψt ≤
      2 * (1 + C₂) * C27 * (1 + 2 * K₄) * (r / R) ^ (k + 1) * (U + B) := by
    have h1 := hψtb r hr
    have hrδ : r ^ (-δ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (hr₀.trans hr) (by linarith)
    have hπ0 := scalarRms_nonneg (E r) (fun x => eval x Pπ)
    have h2 : scalarRms volume (E r) ψt ≤ scalarRms volume (E r) (fun x => ψt x - eval x Pπ) +
        scalarRms volume (E r) (fun x => eval x Pπ) := by
      conv_lhs => rw [show ψt = fun x => (ψt x - eval x Pπ) + eval x Pπ from
        funext fun x => by ring]
      exact scalarRms_add_le (f := fun x => ψt x - eval x Pπ) (g := fun x => eval x Pπ)
        ((hψtm r hr0).sub (hπm r)) (hπm r)
    have h3 : C₂ * r ^ (-δ) * scalarRms volume (E r) (fun x => eval x Pπ) ≤
        C₂ * scalarRms volume (E r) (fun x => eval x Pπ) :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC₂ hrδ) hπ0
    have h4 : scalarRms volume (E r) ψt ≤ (1 + C₂) * scalarRms volume (E r) (fun x => eval x Pπ) :=
      by change scalarRms volume (E r) (fun x => ψt x - eval x Pπ) ≤ _ at h1; linarith
    calc _ ≤ _ := h4
      _ = (1 + C₂) * ((r / R) ^ (k + 1) * scalarRms volume (E R) (fun x => eval x Pπ)) := by
          rw [hπr]
      _ ≤ (1 + C₂) * ((r / R) ^ (k + 1) * (C27 * (2 * ((1 + 2 * K₄) * (U + B))))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hρ0) (by linarith)
          exact hπR.trans (mul_le_mul_of_nonneg_left (hQR.trans
            (mul_le_mul_of_nonneg_left hψR (by norm_num))) hC27)
      _ = _ := by ring
  -- the triangle inequality, as printed
  have hexp : (r / R) ^ η ≤ (r / R) ^ (k + 1) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge (div_pos hr0 hR0) ((div_le_one hR0).2 hrR)
      (by push_cast; linarith)
  have h1 : scalarRms volume (E r) (fun x => u x - ψ x) ≤
      K₄ * ((r / R) ^ (k + 1) * (U + B) + B) :=
    (hψb r hr hrR).trans (mul_le_mul_of_nonneg_left (by gcongr) hK₄)
  have h3 : scalarRms volume (E r) (fun x => u x - (ψ x - ψt x)) ≤
      scalarRms volume (E r) (fun x => u x - ψ x) + scalarRms volume (E r) ψt := by
    rw [show (fun x => u x - (ψ x - ψt x)) = fun x => (u x - ψ x) + ψt x from
      funext fun x => by ring]
    exact scalarRms_add_le (f := fun x => u x - ψ x) (g := ψt)
      ((memLp_halfBall_mono hu hrR).sub (hψm r hr0)) (hψtm r hr0)
  have hc : 0 ≤ 2 * (1 + C₂) * C27 * (1 + 2 * K₄) := by positivity
  have hρB : (r / R) ^ (k + 1) * B ≤ B := mul_le_of_le_one_left hB hρ1
  have h5 : 2 * (1 + C₂) * C27 * (1 + 2 * K₄) * ((r / R) ^ (k + 1) * B) ≤
      2 * (1 + C₂) * C27 * (1 + 2 * K₄) * B := mul_le_mul_of_nonneg_left hρB hc
  have h6 : K₄ * ((r / R) ^ (k + 1) * B) ≤ K₄ * B := mul_le_mul_of_nonneg_left hρB hK₄
  nlinarith

/-! ## `(iii)_k` in the frozen form above `r₀` (below `r₀` it is `enlarge_iii_halfSpace`) -/

/-- The constant of `implication_349_halfSpace`: `2 C_f + 1` with
`C_f = K₄ + 2 (1 + C₂) C₂₇ (1 + 2K₄)` and `K₄ = (1 + C₂)(1 + C₃) C₀` (`exists_phi_of_psi`,
`exists_psi_data`). -/
def constant349 (C₀ C27 C₂ C₃ : ℝ) : ℝ :=
  2 * ((1 + C₂) * (1 + C₃) * C₀ + 2 * (1 + C₂) * C27 * (1 + 2 * ((1 + C₂) * (1 + C₃) * C₀))) + 1

/-- **The implication (3.49) on `H_e`, with boundary data** (filled gap;
deterministic, for one coefficient field `a` with the conclusion `HalfSpaceApprox` of
`lemma_3_31_half_space`): above `r₀ ⩾ X_A ∨ H₃`, `(i)_{k+1}` (constant `C₁`, exponent
`δ ∈ (0, 1]`, smallness `C₁ r₀^{−δ} ⩽ ½`), `(ii)_k` and `(ii)_{k+1}` with the trace clause (constant
`C₂`) and the zero-data `(iii')_{k+1}` (constant `C₃`, exponent `η ⩾ k + 1`) give `(iii)_k` in the
form of the frozen statement (3.149) (`Theorem338Statement`): for every `R ⩾ r₀` and every
`a`-harmonic `u` in `E_R` with `u = g ∈ C^k` on `B_R ∩ ∂H_e`, some `φ ∈ A_k(H_e)` has
`‖u − φ‖_{L̲²(E_r)} ⩽ C (r/R)^{k+1} ‖u‖_{L̲²(E_R)} + C R^{k+γ} [∇^k g]_{C^{0,γ}(B_R ∩ ∂H_e)}`
for every `r ∈ [r₀, R]`, with `C = constant349 C₀ C₂₇ C₂ C₃` (`C₀`, `C₂₇` depend only on
`k, d, Λ`). Here `k ⩾ 1`: it is used for `|∇ĝ| ⩽ B r^{k−1+γ}/(k−1)!`, for `ĝ ∈ H¹` and for the
`‖∇g‖_∞` term of (3.136). The scales are in `r₀`: the
Lemma 3.31 scale `X_A`, the deterministic `H₃` of `exists_psi_data`, and the scale
of `(i)_{k+1}`, `(ii)_k`, `(ii)_{k+1}`, `(iii')_{k+1}`. Proof:
* `[∇^k g]_{C^{0,γ}} = ∞`: `φ = 0`, the right side is `∞`;
* otherwise, with `B = R^{k+γ} [∇^k g]_{C^{0,γ}}` (real form,
  `frob_sub_le_of_iteratedHolderSeminorm`): `ψ` from `exists_psi_data`, then
  `exists_phi_of_psi`: (3.49) as printed, with (3.75) with the data term
  and `‖ψ‖_{L̲²(E_R)} ⩽ C (‖u‖_{L̲²(E_R)} + R^{k+γ} [∇^k g])`, so
  `‖ψ̃‖_{L̲²(E_r)} ⩽ C (r/R)^{k+1} (‖u‖_{L̲²(E_R)} + R^{k+γ} [∇^k g])`.

Filled gap: Theorem 3.38 is left as Exercise 3.39
(p. 117); its template, (3.49) (pp. 93–94), has no boundary data. On H_e, (iii)_k with
data g ∈ C^{k,γ} (k ⩾ 1) is reduced to zero data as follows:
- subtract φ_q, where q ∈ Ā_k has trace T_k g and
  ‖q‖_{L̲²(E_R)} ⩽ C(‖u‖_{L̲²(E_R)} + R^{k+γ}[∇^k g]) (Lemma 3.31 at scale R and the trace bound of
  E-3.35-q);
- replace by the a-harmonic v with zero trace on E_R, whose error is bounded at every r ∈ [X, R]
  by C R^{k+γ}[∇^k g], using the step of (3.146)⁰ at degree 0 with the data (g − T_k g)∘π_e;
- apply the zero-data (iii')_{k+1};
- run (3.49) as printed, (3.75) with the data term. The top part of q_ψ vanishes on ∂H_e by the
  Step 4 trace lemma.
A single replacement controls the error only in L̲²(E_R): the factor (r/s)^{d/2} of (3.144) is not
in (3.149). -/
theorem implication_349_halfSpace (hd : 2 ≤ n + 1) {Λ : ℝ} (hΛ : 1 ≤ Λ) (k : ℕ) (hk : 1 ≤ k) :
    ∃ C₀ C27 : ℝ, 0 ≤ C₀ ∧ 0 ≤ C27 ∧ ∀ Ca α s : ℝ, 0 ≤ Ca →
    0 < α * (((n + 1 : ℕ) : ℝ) - s) → ∃ H₃ : ℝ, 1 ≤ H₃ ∧
    ∀ P : Measure (CoefficientField (n + 1) Λ), HomogenizedMatrixBounds (homogenizedMatrix P) Λ →
    ∀ e : Vec (n + 1), euclideanNorm e = 1 → ∀ (Xa : ℝ) (a : CoefficientField (n + 1) Λ),
      HalfSpaceApprox P e α s Ca Xa a →
    ∀ r₀ δ C₁ C₂ C₃ η : ℝ, Xa ≤ r₀ → H₃ ≤ r₀ → 0 < δ → δ ≤ 1 → 0 ≤ C₁ → 0 ≤ C₂ → 0 ≤ C₃ →
      (k : ℝ) + 1 ≤ η → C₁ * r₀ ^ (-δ) ≤ 1 / 2 →
    (∀ ψ ∈ halfSpaceGrowthSpace a e (k + 1),
      ∃ p ∈ halfSpaceHarmonicSpace (homogenizedMatrix P) e (k + 1), ∀ R' : ℝ, r₀ ≤ R' →
        scalarRms volume (ball 0 R' ∩ halfSpace e) (fun x => ψ x - p x) ≤
          C₁ * R' ^ (-δ) * scalarRms volume (ball 0 R' ∩ halfSpace e) p) →
    (∀ p ∈ harmonicPolys (homogenizedMatrix P) k, ∃ φ ∈ halfSpaceGrowthSpace a e k,
      (∀ R' : ℝ, 0 < R' → IsSolutionHalfBall a e R' p φ) ∧ ∀ R' : ℝ, r₀ ≤ R' →
        scalarRms volume (ball 0 R' ∩ halfSpace e) (fun x => φ x - p x) ≤
          C₂ * R' ^ (-δ) * scalarRms volume (ball 0 R' ∩ halfSpace e) p) →
    (∀ p ∈ harmonicPolys (homogenizedMatrix P) (k + 1),
      ∃ φ ∈ halfSpaceGrowthSpace a e (k + 1),
        (∀ R' : ℝ, 0 < R' → IsSolutionHalfBall a e R' p φ) ∧ ∀ R' : ℝ, r₀ ≤ R' →
          scalarRms volume (ball 0 R' ∩ halfSpace e) (fun x => φ x - p x) ≤
            C₂ * R' ^ (-δ) * scalarRms volume (ball 0 R' ∩ halfSpace e) p) →
    (∀ R' : ℝ, r₀ ≤ R' → ∀ w, IsSolutionHalfBall a e R' (fun _ => 0) w →
      ∃ φ ∈ halfSpaceGrowthSpace a e (k + 1),
        (∀ R'' : ℝ, 0 < R'' → IsSolutionHalfBall a e R'' (fun _ => 0) φ) ∧
        ∀ r : ℝ, r₀ ≤ r → r ≤ R' →
          scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => w x - φ x) ≤
            C₃ * (r / R') ^ η * scalarRms volume (ball 0 R' ∩ halfSpace e) w) →
    ∀ γ : ℝ, 0 < γ → ∀ R : ℝ, r₀ ≤ R → ∀ g : Vec (n + 1) → ℝ, ContDiff ℝ k g →
    ∀ (u : Vec (n + 1) → ℝ) (G : Vec (n + 1) → Vec (n + 1)),
      H1 (ball 0 R ∩ halfSpace e) u G →
      HasWeakDivergence (ball 0 R ∩ halfSpace e) (fun x => (a x).mulVec (G x)) (fun _ => 0) →
      VanishesOnFrontierWithin (ball 0 R) (halfSpace e) (fun x => u x - g x)
        (fun x => G x - gradient g x) →
      ∃ φ ∈ halfSpaceGrowthSpace a e k, ∀ r : ℝ, r₀ ≤ r → r ≤ R →
        ENNReal.ofReal (scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => u x - φ x)) ≤
          ENNReal.ofReal (constant349 C₀ C27 C₂ C₃ * (r / R) ^ (k + 1) *
              scalarRms volume (ball 0 R ∩ halfSpace e) u) +
            ENNReal.ofReal (constant349 C₀ C27 C₂ C₃ * R ^ ((k : ℝ) + γ)) *
              iteratedHolderSeminorm k γ (ball 0 R ∩ frontier (halfSpace e)) g := by
  obtain ⟨C₀, hC₀, hpsi⟩ := exists_psi_data hd hΛ k hk
  obtain ⟨C27, hC27, hphi⟩ := exists_phi_of_psi hd hΛ k
  refine ⟨C₀, C27, hC₀, hC27, fun Ca α s hCa hβ => ?_⟩
  obtain ⟨H₃, hH₃1, hH₃⟩ := hpsi Ca α s hCa hβ
  refine ⟨H₃, hH₃1, ?_⟩
  intro P hA e he Xa a ha r₀ δ C₁ C₂ C₃ η hXr hHr hδ hδ1 hC₁ hC₂ hC₃ hη hsmall Hi Hii Hii1 Hiii
    γ hγ R hR g hg u G hu hdiv hvan
  have hr₀1 : 1 ≤ r₀ := hH₃1.trans hHr
  have hR0 : 0 < R := by linarith
  set K₄ := (1 + C₂) * (1 + C₃) * C₀ with hK₄
  have hK₄0 : 0 ≤ K₄ := by positivity
  set Cf := K₄ + 2 * (1 + C₂) * C27 * (1 + 2 * K₄) with hCf
  have hCf0 : 0 ≤ Cf := by positivity
  have hC : constant349 C₀ C27 C₂ C₃ = 2 * Cf + 1 := by rw [constant349, hCf, hK₄]
  have hCpos : 0 < constant349 C₀ C27 C₂ C₃ := by rw [hC]; linarith
  set S := iteratedHolderSeminorm k γ (ball 0 R ∩ frontier (halfSpace e)) g with hS
  -- the case `[∇^k g]_{C^{0,γ}} = ∞`: `φ = 0`
  by_cases hfin : S = ⊤
  · refine ⟨fun _ => 0, zero_mem_halfSpaceGrowthSpace a e k, fun r _ _ => ?_⟩
    rw [hfin, ENNReal.mul_top (ENNReal.ofReal_pos.2 (mul_pos hCpos
      (Real.rpow_pos_of_pos hR0 _))).ne', add_top]
    exact le_top
  -- the real form of the Hölder seminorm
  set H := S.toReal with hHdef
  have hH0 : 0 ≤ H := ENNReal.toReal_nonneg
  have hHol := frob_sub_le_of_iteratedHolderSeminorm (k := k) (γ := γ) hfin
  set B := R ^ ((k : ℝ) + γ) * H with hB
  have hB0 : 0 ≤ B := mul_nonneg (Real.rpow_nonneg hR0.le _) hH0
  -- `ψ`
  obtain ⟨ψ, hψ, Pp, hPp, hψtr, hψb⟩ := hH₃ P hA e he Xa a ha r₀ δ C₂ C₃ η hXr hHr hδ.le hC₂
    hC₃ Hii Hiii γ hγ R hR g hg H hH0 hHol u G hu hdiv hvan
  -- `φ = ψ − ψ̃`
  obtain ⟨φ, hφ, hφb⟩ := hphi P hA e he α s Ca Xa a hβ ha r₀ δ C₁ C₂ K₄ η R B hr₀1 hR hδ hδ1 hC₁
    hC₂ hK₄0 hη hB0 hsmall Hi Hii1 u hu.1 ψ hψ Pp hPp hψtr hψb
  refine ⟨φ, hφ, fun r hr hrR => ?_⟩
  have hr0 : 0 < r := by linarith
  have hU0 := scalarRms_nonneg (ball (0 : Vec (n + 1)) R ∩ halfSpace e) u
  have hρ0 : 0 ≤ (r / R) ^ (k + 1) := pow_nonneg (div_pos hr0 hR0).le _
  have h1 : Cf * (r / R) ^ (k + 1) * scalarRms volume (ball 0 R ∩ halfSpace e) u ≤
      constant349 C₀ C27 C₂ C₃ * (r / R) ^ (k + 1) * scalarRms volume (ball 0 R ∩ halfSpace e) u :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by rw [hC]; linarith) hρ0) hU0
  have h2 : 2 * Cf * B ≤ constant349 C₀ C27 C₂ C₃ * R ^ ((k : ℝ) + γ) * H := by
    rw [hB, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by rw [hC]; linarith)
      (Real.rpow_nonneg hR0.le _)) hH0
  have hreal := (hφb r hr hrR).trans (add_le_add h1 h2)
  calc ENNReal.ofReal (scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => u x - φ x))
      ≤ ENNReal.ofReal (constant349 C₀ C27 C₂ C₃ * (r / R) ^ (k + 1) *
            scalarRms volume (ball 0 R ∩ halfSpace e) u +
          constant349 C₀ C27 C₂ C₃ * R ^ ((k : ℝ) + γ) * H) := ENNReal.ofReal_le_ofReal hreal
    _ ≤ _ := ENNReal.ofReal_add_le.trans (by
        rw [ENNReal.ofReal_mul (mul_nonneg hCpos.le (Real.rpow_nonneg hR0.le _)), hHdef,
          ENNReal.ofReal_toReal hfin])

end HalfSpace349

end QSH
