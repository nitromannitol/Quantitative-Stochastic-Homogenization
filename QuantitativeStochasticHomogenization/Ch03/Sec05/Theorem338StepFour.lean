import QuantitativeStochasticHomogenization.Ch03.Sec05.Theorem338StepFourTrace

/-!
# Theorem 3.38, Step 4 of (3.47) on `H_e` (plan row H11a4)

Armstrong–Kuusi–Mourrat, proof of Theorem 3.38 (AKM 7962-7963: it "follows closely that of
Theorem 3.8"), Step 4 of the proof of (3.47) (AKM 6460-6517) on the half balls
`E_r = B_r ∩ H_e`: `(i)_{k−1}` and `(ii)_k` on half balls give `(i)_k` on half balls
(`implication_347_halfSpace`, the analogue of `implication_347`, step by step).

* Steps 1–3: `HalfSpace347.exists_homogeneous_growth` on the half balls (`family347_halfBall`,
  `halfBall_open_vol`, with the hypothesis `H50` in the form of `HalfSpace347.H50_halfSpace`, data
  term `C₅ K'_Q r^{k−δ}`) gives `q ∈ Ā_k` homogeneous of degree `k` with
  `‖u − q‖_{L̲²(E_{r_j})} ⩽ M r_j^{k−δ}` along `r_j = r₁ θ^{−j}`.
* Step 4: `(ii)_k` (in the form `HalfStatementII`: the solution has the trace of `q`, gap G9)
  gives `φ_q ∈ A_k(H_e)` with trace `q`. The printed "u − φ_q ∈ A_{k−1}" needs the trace
  `Q − q` of `u − φ_q` to have degree at most `k − 1`: `Q − q = (Q − π_k Q) + (π_k Q − q)`, the
  first part has degree at most `k − 1`, and the second vanishes on `∂H_e`
  (`HalfSpace358.eval_homogeneousComponent_trace_eq`, with `HalfSpaceApprox` from
  `lemma_3_31_half_space`), so it is dropped from the trace
  (`vanishesOnFrontierWithin_of_eq_zero_on_hyperplane`). The growth `o(r^k)` of `u − φ_q` is the
  printed triangle inequality. Then `(i)_{k−1}` gives `q̃ ∈ Ā_{k−1}(H_e)`, which agrees a.e. on
  `H_e` with an element of `Ā_{k−1}` by (3.143) (gap G3), and `p = q + q̃` concludes by (3.27).

Filled gap (G9, trace of the Step 4 polynomial): on H_e, Step 4 of (3.47) (AKM 6157-6517, via
'follows closely Theorem 3.8', 7962) needs the degree-k part of u's trace to equal q on dH_e,
which Steps 1-3 (an L2 infimum over A_{k+1}, (3.146)) do not give; it is proved from the
approximants w_r of (3.145) and Lemma 3.35 with the trace of its polynomial (printed proof,
7848-7880).
-/

open MeasureTheory Filter Set Topology MvPolynomial

noncomputable section

namespace QSH

namespace HalfSpace358

open HalfSpace338 HalfSpace346 HalfSpace347 HalfSpace350

variable {n : ℕ}

private theorem differentiable_eval' (P : MvPolynomial (Fin (n + 1)) ℝ) :
    Differentiable ℝ fun x : Vec (n + 1) => eval x P :=
  (PDE.contDiff_eval_mvPolynomial P (n := 1)).differentiable one_ne_zero

/-- **The trace changes by a polynomial vanishing on `∂H_e`**: a solution with trace `P₁` on
`B_R ∩ ∂H_e` has trace `P₂` there if `P₁ = P₂` on `∂H_e`
(`vanishesOnFrontierWithin_of_eq_zero_on_hyperplane`). -/
private theorem isSolutionHalfBall_of_eqOn_hyperplane {Λ : ℝ} {a : CoefficientField (n + 1) Λ}
    {e : Vec (n + 1)} (he : euclideanNorm e = 1) {R : ℝ}
    {P₁ P₂ : MvPolynomial (Fin (n + 1)) ℝ} (h : ∀ x, dot x e = 0 → eval x P₁ = eval x P₂)
    {w : Vec (n + 1) → ℝ} (hw : IsSolutionHalfBall a e R (fun x => eval x P₁) w) :
    IsSolutionHalfBall a e R (fun x => eval x P₂) w := by
  obtain ⟨G, hH1, hdiv, hvan⟩ := hw
  refine ⟨G, hH1, hdiv, ?_⟩
  have h0 := vanishesOnFrontierWithin_of_eq_zero_on_hyperplane n.succ_pos he
    (PDE.contDiff_eval_mvPolynomial (P₁ - P₂) (n := 1))
    (fun x hx => by rw [map_sub, h x hx, sub_self]) (ball 0 R)
  have hs := hasWeakGradient_add hvan h0
  unfold VanishesOnFrontierWithin
  convert hs using 1
  · funext x
    by_cases hx : x ∈ halfSpace e
    · simp only [indicator_of_mem hx, map_sub]
      ring
    · simp [hx]
  · funext x
    by_cases hx : x ∈ halfSpace e
    · simp only [indicator_of_mem hx, gradient_eval]
      funext i
      simp only [Pi.sub_apply, Pi.add_apply, map_sub]
      ring
    · simp [hx]

/-- From the radii `r_j = r₁ θ^{−j}` to every radius `r ⩾ r₁`, on the half balls (as
`scalarRms_le_of_radii`). -/
private theorem scalarRms_halfBall_le_of_radii {e : Vec (n + 1)} (he : euclideanNorm e = 1)
    {θ r₁ M σ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hr₁ : 0 < r₁) (hσ : 0 ≤ σ) (hM : 0 ≤ M)
    {f : Vec (n + 1) → ℝ}
    (hf : ∀ R : ℝ, 0 < R →
      MemLp f 2 (volume.restrict (ball (0 : Vec (n + 1)) R ∩ halfSpace e)))
    (h : ∀ j : ℕ,
      scalarRms volume (ball 0 (r₁ / θ ^ j) ∩ halfSpace e) f ≤ M * (r₁ / θ ^ j) ^ σ)
    {r : ℝ} (hr : r₁ ≤ r) :
    scalarRms volume (ball 0 r ∩ halfSpace e) f ≤
      θ⁻¹ ^ (((n + 1 : ℕ) : ℝ) / 2) * M * θ ^ (-σ) * r ^ σ := by
  classical
  have hr0 : 0 < r := lt_of_lt_of_le hr₁ hr
  have hex : ∃ j : ℕ, r ≤ r₁ / θ ^ j := by
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (r / r₁) ((one_lt_inv₀ hθ0).2 hθ1)
    refine ⟨j, ?_⟩
    rw [inv_pow, div_lt_iff₀ hr₁, ← div_eq_inv_mul] at hj
    exact hj.le
  obtain ⟨j, hjdef⟩ : ∃ j, j = Nat.find hex := ⟨_, rfl⟩
  have hj1 : r ≤ r₁ / θ ^ j := by rw [hjdef]; exact Nat.find_spec hex
  have hj2 : r₁ / θ ^ j ≤ r / θ := by
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · rw [h0, pow_zero, div_one, le_div_iff₀ hθ0]
      nlinarith
    · have hmin := Nat.find_min hex (show j - 1 < Nat.find hex by rw [← hjdef]; omega)
      push Not at hmin
      have e : r₁ / θ ^ j = r₁ / θ ^ (j - 1) / θ := by
        rw [div_div, ← pow_succ, Nat.sub_add_cancel hpos]
      rw [e]
      exact div_le_div_of_nonneg_right hmin.le hθ0.le
  have hrj : 0 < r₁ / θ ^ j := div_pos hr₁ (pow_pos hθ0 j)
  have h1 := scalarRms_halfBall_dir_le he hr0 hj1 (hf _ hrj).integrable_sq
  have hratio : (r₁ / θ ^ j / r) ^ (((n + 1 : ℕ) : ℝ) / 2) ≤
      θ⁻¹ ^ (((n + 1 : ℕ) : ℝ) / 2) := by
    refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    rw [div_le_iff₀ hr0]
    calc r₁ / θ ^ j ≤ r / θ := hj2
      _ = θ⁻¹ * r := by rw [div_eq_inv_mul]
  have hpow : (r₁ / θ ^ j) ^ σ ≤ θ ^ (-σ) * r ^ σ := by
    calc (r₁ / θ ^ j) ^ σ ≤ (r / θ) ^ σ := Real.rpow_le_rpow hrj.le hj2 hσ
      _ = θ ^ (-σ) * r ^ σ := by
        rw [Real.div_rpow hr0.le hθ0.le, Real.rpow_neg hθ0.le, div_eq_inv_mul]
  calc scalarRms volume (ball 0 r ∩ halfSpace e) f
      ≤ (r₁ / θ ^ j / r) ^ (((n + 1 : ℕ) : ℝ) / 2) *
          scalarRms volume (ball 0 (r₁ / θ ^ j) ∩ halfSpace e) f := h1
    _ ≤ θ⁻¹ ^ (((n + 1 : ℕ) : ℝ) / 2) * (M * (θ ^ (-σ) * r ^ σ)) :=
        mul_le_mul hratio ((h j).trans (mul_le_mul_of_nonneg_left hpow hM))
          (scalarRms_nonneg _ _) (by positivity)
    _ = _ := by ring

/-- **The growth of `u − φ_q`** (Step 4, the printed triangle inequality, as in
`implication_347`): with `‖u − q‖_{L̲²(E_{r_j})} ⩽ M r_j^{k−δ}` along `r_j = r₁ θ^{−j}` and
`‖φ_q − q‖_{L̲²(E_r)} ⩽ C₂ r^{−δ₂} ‖q‖_{L̲²(E_r)}` for `r ⩾ r₀`, `q` homogeneous of degree `k`,
`r^{−k} ‖u − φ_q‖_{L̲²(E_r)} → 0`. -/
private theorem tendsto_scalarRms_sub_div_pow {e : Vec (n + 1)} (he : euclideanNorm e = 1)
    {θ r₀ r₁ M δ C₂ δ₂ : ℝ} {k : ℕ} (hk' : (1 : ℝ) ≤ k) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hr₁ : 0 < r₁) (hr₁r : r₀ ≤ r₁) (hM : 0 ≤ M) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hδ₂ : 0 < δ₂)
    {u φ : Vec (n + 1) → ℝ} {Pq : MvPolynomial (Fin (n + 1)) ℝ} (hPqh : Pq.IsHomogeneous k)
    (hmemu : ∀ R : ℝ, 0 < R →
      MemLp u 2 (volume.restrict (ball (0 : Vec (n + 1)) R ∩ halfSpace e)))
    (hmemφ : ∀ R : ℝ, 0 < R →
      MemLp φ 2 (volume.restrict (ball (0 : Vec (n + 1)) R ∩ halfSpace e)))
    (hgrowth' : ∀ j : ℕ, scalarRms volume (ball 0 (r₁ / θ ^ j) ∩ halfSpace e)
      (fun x => u x - eval x Pq) ≤ M * (r₁ / θ ^ j) ^ ((k : ℝ) - δ))
    (hφb : ∀ R : ℝ, r₀ ≤ R →
      scalarRms volume (ball 0 R ∩ halfSpace e) (fun x => φ x - eval x Pq) ≤
        C₂ * R ^ (-δ₂) * scalarRms volume (ball 0 R ∩ halfSpace e) (fun x => eval x Pq)) :
    Tendsto (fun r : ℝ => (r ^ k)⁻¹ * scalarRms volume (ball 0 r ∩ halfSpace e)
      (fun x => u x - φ x)) atTop (𝓝 0) := by
  have hfam := family347_halfBall he
  have hmemq : ∀ R : ℝ,
      MemLp (fun x => eval x Pq) 2 (volume.restrict (ball (0 : Vec (n + 1)) R ∩ halfSpace e)) :=
    fun R => (memLp_eval_halfBall Pq e R).1
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = (k : ℝ) - δ := ⟨_, rfl⟩
  rw [← hσ] at hgrowth'
  have hσ0 : 0 ≤ σ := by rw [hσ]; linarith
  obtain ⟨K0, hK0⟩ : ∃ K0, K0 = θ⁻¹ ^ (((n + 1 : ℕ) : ℝ) / 2) * M * θ ^ (-σ) := ⟨_, rfl⟩
  obtain ⟨nq, hnq⟩ : ∃ nq,
      nq = scalarRms volume (ball (0 : Vec (n + 1)) 1 ∩ halfSpace e) (fun x => eval x Pq) :=
    ⟨_, rfl⟩
  have hqball : ∀ r : ℝ, 0 < r →
      scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => eval x Pq) = r ^ k * nq :=
    fun r hr => by
      have h : _ = _ := hfam.hom k Pq r hr
      rw [homogeneousComponent_eq_self hPqh] at h
      rw [hnq]
      exact h
  have hlim : Tendsto (fun r : ℝ => K0 * r ^ (-((k : ℝ) - σ)) + C₂ * nq * r ^ (-δ₂)) atTop
      (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop (by linarith : 0 < (k : ℝ) - σ)).const_mul K0).add
      ((tendsto_rpow_neg_atTop hδ₂).const_mul (C₂ * nq))
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with r hr
    exact mul_nonneg (by positivity) (scalarRms_nonneg _ _)
  · filter_upwards [eventually_ge_atTop r₁] with r hr
    have hr0 : 0 < r := lt_of_lt_of_le hr₁ hr
    have h1 : scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => u x - eval x Pq) ≤
        K0 * r ^ σ := by
      rw [hK0]
      exact scalarRms_halfBall_le_of_radii he hθ0 hθ1 hr₁ hσ0 hM
        (fun R hR => (hmemu R hR).sub (hmemq R)) hgrowth' hr
    have h2 : scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => φ x - eval x Pq) ≤
        C₂ * nq * r ^ (-δ₂) * r ^ k := by
      have h := hφb r (hr₁r.trans hr)
      rw [hqball r hr0] at h
      calc _ ≤ _ := h
        _ = _ := by ring
    have h3 : scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => u x - φ x) ≤
        scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => u x - eval x Pq) +
          scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => φ x - eval x Pq) := by
      calc _ = scalarRms volume (ball 0 r ∩ halfSpace e)
            (fun x => (u x - eval x Pq) - (φ x - eval x Pq)) := by
            congr 1
            funext x
            ring
        _ ≤ _ := scalarRms_sub_le ((hmemu r hr0).sub (hmemq r))
            ((hmemφ r hr0).sub (hmemq r))
    have hrk : 0 < r ^ k := pow_pos hr0 k
    have e1 : (r ^ k)⁻¹ * (K0 * r ^ σ) = K0 * r ^ (-((k : ℝ) - σ)) := by
      rw [neg_sub, Real.rpow_sub hr0, Real.rpow_natCast]
      field_simp
    have e2 : (r ^ k)⁻¹ * (C₂ * nq * r ^ (-δ₂) * r ^ k) = C₂ * nq * r ^ (-δ₂) := by
      field_simp
    calc (r ^ k)⁻¹ * scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => u x - φ x)
        ≤ (r ^ k)⁻¹ * (K0 * r ^ σ + C₂ * nq * r ^ (-δ₂) * r ^ k) :=
          mul_le_mul_of_nonneg_left (h3.trans (add_le_add h1 h2)) (inv_nonneg.2 hrk.le)
      _ = _ := by rw [mul_add, e1, e2]

/-- **The implication (3.47) on half balls** (Step 4, as `implication_347`; deterministic, for
one coefficient field `a` with the conclusion `HalfSpaceApprox` of `lemma_3_31_half_space` and
the hypothesis `H50` of `HalfSpace347.H50_halfSpace`): Steps 1–3
(`HalfSpace347.exists_homogeneous_growth` on the half balls) give `q ∈ Ā_k` homogeneous of
degree `k` with `‖u − q‖_{L̲²(E_{r_j})} ⩽ M r_j^{k−δ}`; Step 4: `(ii)_k` gives `φ_q` with trace
`q`, `u − φ_q ∈ A_{k−1}(H_e)` (its trace `Q − q` agrees on `∂H_e` with `π_{≤k−1} Q`, by
`eval_homogeneousComponent_trace_eq`), and `(i)_{k−1}` above `r₀` gives `(i)_k` above `r₀`.

Filled gap (G9, trace of the Step 4 polynomial): on H_e, Step 4 of (3.47) (AKM 6157-6517, via
'follows closely Theorem 3.8', 7962) needs the degree-k part of u's trace to equal q on dH_e,
which Steps 1-3 (an L2 infimum over A_{k+1}, (3.146)) do not give; it is proved from the
approximants w_r of (3.145) and Lemma 3.35 with the trace of its polynomial (printed proof,
7848-7880). -/
theorem implication_347_halfSpace (hd : 2 ≤ n + 1) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    {P : Measure (CoefficientField (n + 1) Λ)}
    (hA : HomogenizedMatrixBounds (homogenizedMatrix P) Λ)
    {e : Vec (n + 1)} (he : euclideanNorm e = 1) {α s Ca Xa : ℝ}
    (hβ : 0 < α * (((n + 1 : ℕ) : ℝ) - s)) {a : CoefficientField (n + 1) Λ}
    (ha : HalfSpaceApprox P e α s Ca Xa a)
    {θ C₅ δ X r₀ C₁ C₂ δ₁ δ₂ C27 : ℝ} {k : ℕ} (hk : 1 ≤ k) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hC₅ : 0 ≤ C₅) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hX1 : 1 ≤ X) (hXr : X ≤ r₀)
    (H50 : ∀ Q : MvPolynomial (Fin (n + 1)) ℝ, Q.totalDegree ≤ k →
      ∀ v : Vec (n + 1) → ℝ, (∀ R : ℝ, 0 < R →
        ∃ G : Vec (n + 1) → Vec (n + 1), H1 (ball 0 R ∩ halfSpace e) v G ∧
          HasWeakDivergence (ball 0 R ∩ halfSpace e) (fun x => (a x).mulVec (G x))
            (fun _ => 0) ∧
          VanishesOnFrontierWithin (ball 0 R) (halfSpace e) (fun x => v x - eval x Q)
            (fun x => G x - gradient (fun y => eval y Q) x)) →
      ∀ r : ℝ, X ≤ r →
        familyFlatness (homogenizedMatrix P) (k + 1) (fun t => ball 0 t ∩ halfSpace e) v
            (θ * r) ≤
          1 / 4 * θ ^ (((k + 1 : ℕ) : ℝ) + 1 - δ / 2) *
            familyFlatness (homogenizedMatrix P) (k + 1) (fun t => ball 0 t ∩ halfSpace e) v r +
          C₅ * r ^ (-δ) * scalarRms volume (ball 0 r ∩ halfSpace e) v +
          C₅ * polyDataConst Q * r ^ ((k : ℝ) - δ))
    (hC27 : 0 ≤ C27)
    (h27 : ∀ Q : MvPolynomial (Fin (n + 1)) ℝ, Q.totalDegree ≤ k + 1 → ∀ r : ℝ, 0 < r →
      ∑ m ∈ Finset.range (k + 1 + 1), scalarRms volume (ball 0 r ∩ halfSpace e)
          (fun x => eval x (homogeneousComponent m Q)) ≤
        C27 * scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => eval x Q))
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hδ₂ : 0 < δ₂)
    (Hii : ∀ p ∈ halfSpaceHarmonicSpace (homogenizedMatrix P) e k,
      ∃ φ ∈ halfSpaceGrowthSpace a e k,
        (∀ q ∈ harmonicPolys (homogenizedMatrix P) k,
          p =ᵐ[volume.restrict (halfSpace e)] q →
          ∀ R : ℝ, 0 < R → IsSolutionHalfBall a e R q φ) ∧
        ∀ R : ℝ, r₀ ≤ R → scalarRms volume (ball 0 R ∩ halfSpace e) (fun x => φ x - p x) ≤
          C₂ * R ^ (-δ₂) * scalarRms volume (ball 0 R ∩ halfSpace e) p)
    (Hi : ∀ w ∈ halfSpaceGrowthSpace a e (k - 1),
      ∃ p ∈ halfSpaceHarmonicSpace (homogenizedMatrix P) e (k - 1), ∀ R : ℝ, r₀ ≤ R →
        scalarRms volume (ball 0 R ∩ halfSpace e) (fun x => w x - p x) ≤
          C₁ * R ^ (-δ₁) * scalarRms volume (ball 0 R ∩ halfSpace e) p)
    {u : Vec (n + 1) → ℝ} (hu : u ∈ halfSpaceGrowthSpace a e k) :
    ∃ p ∈ halfSpaceHarmonicSpace (homogenizedMatrix P) e k, ∀ R : ℝ, r₀ ≤ R →
      scalarRms volume (ball 0 R ∩ halfSpace e) (fun x => u x - p x) ≤
        (C₂ * C27 + C₁ * (1 + C27)) * R ^ (-min δ₁ δ₂) *
          scalarRms volume (ball 0 R ∩ halfSpace e) p := by
  have hfam := family347_halfBall he
  obtain ⟨hE1, hvol⟩ := halfBall_open_vol he
  have hr₀1 : 1 ≤ r₀ := hX1.trans hXr
  have hr₀ : 0 < r₀ := by linarith
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨⟨Q, hQ, hQR⟩, hu2⟩ := hu
  have hmemu : ∀ R : ℝ, 0 < R →
      MemLp u 2 (volume.restrict (ball (0 : Vec (n + 1)) R ∩ halfSpace e)) :=
    fun R hR => (hQR R hR).choose_spec.1.1
  -- Steps 1–3
  obtain ⟨q, hq, r₁, hr₁r, M, hM, hgrowth⟩ := HalfSpace347.exists_homogeneous_growth hfam hE1 hvol
    (A := homogenizedMatrix P) hk hθ0 hθ1 hC₅ (mul_nonneg hC₅ (polyDataConst_nonneg Q)) hδ0
    hδ1 hX1 hXr hC27 h27 (H50 Q hQ u hQR) hmemu hu2
  have hr₁ : 0 < r₁ := lt_of_lt_of_le hr₀ hr₁r
  obtain ⟨hqA, Pq, hPq, hqP⟩ := hq
  obtain rfl : q = fun x => eval x Pq := funext hqP
  have hPqh : Pq.IsHomogeneous k := hPq
  have hgrowth' : ∀ j : ℕ, scalarRms volume (ball 0 (r₁ / θ ^ j) ∩ halfSpace e)
      (fun x => u x - eval x Pq) ≤ M * (r₁ / θ ^ j) ^ ((k : ℝ) - δ) := hgrowth
  -- the trace of the limit polynomial (filled gap G9)
  have htr : ∀ x, dot x e = 0 → eval x (homogeneousComponent k Q) = eval x Pq :=
    fun x hx => eval_homogeneousComponent_trace_eq hd hΛ hA he hβ ha hk hQ hQR hPq hqA hθ0 hθ1
      hr₁ hM hδ0 hgrowth' hx
  -- Step 4: `φ_q` from `(ii)_k`, with the trace `q`
  obtain ⟨φ, -, hφtr, hφb⟩ := Hii _ (mem_halfSpaceHarmonicSpace_of_mem_harmonicPolys he hqA)
  have hφsol := hφtr _ hqA EventuallyEq.rfl
  have hmemφ : ∀ R : ℝ, 0 < R →
      MemLp φ 2 (volume.restrict (ball (0 : Vec (n + 1)) R ∩ halfSpace e)) :=
    fun R hR => (hφsol R hR).choose_spec.1.1
  have hmemq : ∀ R : ℝ,
      MemLp (fun x => eval x Pq) 2 (volume.restrict (ball (0 : Vec (n + 1)) R ∩ halfSpace e)) :=
    fun R => (memLp_eval_halfBall Pq e R).1
  -- `u − φ_q ∈ A_{k−1}(H_e)`: the trace `Q − q` agrees with `π_{≤k−1} Q` on `∂H_e`
  have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hk
  have hsol : ∀ R : ℝ, 0 < R → IsSolutionHalfBall a e R
      (fun x => eval x (truncPoly (k - 1) Q)) (fun x => u x - φ x) := by
    intro R hR
    have h1 := IsSolutionHalfBall.sub (differentiable_eval' Q) (differentiable_eval' Pq)
      (hQR R hR) (hφsol R hR)
    have e1 : (fun x => eval x Q - eval x Pq) = fun x => eval x (Q - Pq) :=
      funext fun x => (map_sub _ _ _).symm
    rw [e1] at h1
    refine isSolutionHalfBall_of_eqOn_hyperplane he (fun x hx => ?_) h1
    have hsp := eval_eq_truncPoly_add (k := k - 1) (hQ.trans_eq hk1.symm) x
    rw [hk1] at hsp
    rw [map_sub, hsp, htr x hx]
    ring
  have hA' : (fun x => u x - φ x) ∈ halfSpaceGrowthSpace a e (k - 1) := by
    refine ⟨⟨truncPoly (k - 1) Q, totalDegree_truncPoly _ _, hsol⟩, ?_⟩
    rw [hk1]
    exact tendsto_scalarRms_sub_div_pow he hk' hθ0 hθ1 hr₁ hr₁r hM hδ0 hδ1 hδ₂ hPqh hmemu
      hmemφ hgrowth' hφb
  -- `(i)_{k−1}`, and `q̃ ∈ Ā_{k−1}(H_e)` agrees a.e. on `H_e` with an element of `Ā_{k−1}` (G3)
  obtain ⟨pt, hpt, hptb⟩ := Hi _ hA'
  obtain ⟨qt, hqt, hptq, -⟩ :=
    exists_harmonicPolys_ae_eq_of_mem_halfSpaceHarmonicSpace hd hΛ hA he hpt
  obtain ⟨⟨Pt, hPt, hqtP⟩, hqth⟩ := hqt
  obtain rfl : qt = fun x => eval x Pt := funext hqtP
  have hqt' : (fun x => eval x Pt) ∈ harmonicPolys (homogenizedMatrix P) k :=
    ⟨⟨Pt, hPt.trans (Nat.sub_le k 1), hqtP⟩, hqth⟩
  refine ⟨fun x => eval x Pq + eval x Pt,
    mem_halfSpaceHarmonicSpace_of_mem_harmonicPolys he (add_mem_harmonicPolys hqA hqt'),
    fun R hR => ?_⟩
  have hR0 : 0 < R := lt_of_lt_of_le hr₀ hR
  have hR1 : 1 ≤ R := hr₀1.trans hR
  -- (3.27): `‖q‖ ⩽ C27 ‖p‖`
  have hQdeg : (Pq + Pt).totalDegree ≤ k :=
    (totalDegree_add _ _).trans (max_le hPqh.totalDegree_le (hPt.trans (Nat.sub_le k 1)))
  have hQk : homogeneousComponent k (Pq + Pt) = Pq := by
    rw [map_add, homogeneousComponent_eq_self hPqh,
      homogeneousComponent_eq_zero _ _ (by omega), add_zero]
  have hqp : scalarRms volume (ball 0 R ∩ halfSpace e) (fun x => eval x Pq) ≤
      C27 * scalarRms volume (ball 0 R ∩ halfSpace e) (fun x => eval x Pq + eval x Pt) := by
    have h := h27 (Pq + Pt) (hQdeg.trans (Nat.le_succ k)) R hR0
    have hsingle := Finset.single_le_sum (f := fun m => scalarRms volume
      (ball 0 R ∩ halfSpace e) (fun x => eval x (homogeneousComponent m (Pq + Pt))))
      (fun m _ => scalarRms_nonneg _ _) (Finset.mem_range.2 (show k < k + 1 + 1 by omega))
    simp only [hQk] at hsingle
    have e2 : (fun x => eval x Pq + eval x Pt) = fun x => eval x (Pq + Pt) :=
      funext fun x => (map_add _ _ _).symm
    rw [e2]
    exact hsingle.trans h
  have hptp : scalarRms volume (ball 0 R ∩ halfSpace e) (fun x => eval x Pt) ≤
      (1 + C27) * scalarRms volume (ball 0 R ∩ halfSpace e)
        (fun x => eval x Pq + eval x Pt) := by
    have h := scalarRms_le_add_of_sub (f := fun x => eval x Pq + eval x Pt)
      (g := fun x => eval x Pt) ((hmemq R).add (memLp_eval_halfBall Pt e R).1)
      (memLp_eval_halfBall Pt e R).1
    have e : (fun x => (eval x Pq + eval x Pt) - eval x Pt) = fun x => eval x Pq :=
      funext fun x => by ring
    rw [e] at h
    linarith
  -- the estimate
  have hm1 : R ^ (-δ₁) ≤ R ^ (-min δ₁ δ₂) :=
    Real.rpow_le_rpow_of_exponent_le hR1 (by have := min_le_left δ₁ δ₂; linarith)
  have hm2 : R ^ (-δ₂) ≤ R ^ (-min δ₁ δ₂) :=
    Real.rpow_le_rpow_of_exponent_le hR1 (by have := min_le_right δ₁ δ₂; linarith)
  have hφq := hφb R hR
  have hae : (fun x => u x - φ x - pt x) =ᵐ[volume.restrict (halfSpace e)]
      fun x => u x - φ x - eval x Pt := by
    filter_upwards [hptq] with x hx
    rw [hx]
  have hupt : scalarRms volume (ball 0 R ∩ halfSpace e) (fun x => u x - φ x - eval x Pt) ≤
      C₁ * R ^ (-δ₁) * scalarRms volume (ball 0 R ∩ halfSpace e) (fun x => eval x Pt) := by
    rw [← scalarRms_halfBall_congr hae R, ← scalarRms_halfBall_congr hptq R]
    exact hptb R hR
  have hmu : MemLp (fun x => u x - φ x - eval x Pt) 2
      (volume.restrict (ball (0 : Vec (n + 1)) R ∩ halfSpace e)) :=
    ((hmemu R hR0).sub (hmemφ R hR0)).sub (memLp_eval_halfBall Pt e R).1
  have hsplit : scalarRms volume (ball 0 R ∩ halfSpace e)
      (fun x => u x - (eval x Pq + eval x Pt)) ≤
      scalarRms volume (ball 0 R ∩ halfSpace e) (fun x => φ x - eval x Pq) +
        scalarRms volume (ball 0 R ∩ halfSpace e) (fun x => u x - φ x - eval x Pt) := by
    calc _ = scalarRms volume (ball 0 R ∩ halfSpace e)
          (fun x => (φ x - eval x Pq) + (u x - φ x - eval x Pt)) := by
          congr 1
          funext x
          ring
      _ ≤ _ := scalarRms_add_le ((hmemφ R hR0).sub (hmemq R)) hmu
  have hn0 := scalarRms_nonneg (ball (0 : Vec (n + 1)) R ∩ halfSpace e) (fun x => eval x Pq)
  have hn1 := scalarRms_nonneg (ball (0 : Vec (n + 1)) R ∩ halfSpace e) (fun x => eval x Pt)
  have hRm : 0 ≤ R ^ (-min δ₁ δ₂) := Real.rpow_nonneg hR0.le _
  have hb1 : C₂ * R ^ (-δ₂) * scalarRms volume (ball 0 R ∩ halfSpace e) (fun x => eval x Pq) ≤
      C₂ * R ^ (-min δ₁ δ₂) * (C27 * scalarRms volume (ball 0 R ∩ halfSpace e)
        (fun x => eval x Pq + eval x Pt)) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hm2 hC₂) hqp hn0 (mul_nonneg hC₂ hRm)
  have hb2 : C₁ * R ^ (-δ₁) * scalarRms volume (ball 0 R ∩ halfSpace e) (fun x => eval x Pt) ≤
      C₁ * R ^ (-min δ₁ δ₂) * ((1 + C27) * scalarRms volume (ball 0 R ∩ halfSpace e)
        (fun x => eval x Pq + eval x Pt)) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hm1 hC₁) hptp hn1 (mul_nonneg hC₁ hRm)
  calc _ ≤ _ := hsplit
    _ ≤ C₂ * R ^ (-δ₂) * scalarRms volume (ball 0 R ∩ halfSpace e) (fun x => eval x Pq) +
        C₁ * R ^ (-δ₁) * scalarRms volume (ball 0 R ∩ halfSpace e) (fun x => eval x Pt) :=
        add_le_add hφq hupt
    _ ≤ _ := add_le_add hb1 hb2
    _ = _ := by ring

end HalfSpace358

end QSH
