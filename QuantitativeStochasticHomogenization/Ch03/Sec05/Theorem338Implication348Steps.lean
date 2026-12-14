import QuantitativeStochasticHomogenization.Ch03.Sec05.Theorem338Flatness0
import QuantitativeStochasticHomogenization.Ch03.Sec05.Implication346HalfSpaceRandom
import QuantitativeStochasticHomogenization.Ch03.Sec05.Lemma335HalfSpace
import QuantitativeStochasticHomogenization.Ch03.Sec03.Implication348

/-!
# The steps of (3.48) on half balls, for zero data (plan row H12a, part 1)

Armstrong–Kuusi–Mourrat, proof of Theorem 3.38 (Exercise 3.39, AKM 7962-7966), the proof of (3.48)
(AKM 6545-6583) on the half balls `E_r = B_r ∩ H_e`, as Ch03/Sec03/Implication348.lean
(ruling qa-358r G9d; the mark and the overview are in `Theorem338Implication348.lean`):
* `zeroTraceGrowthSpace`: `A_k(H_e)` with zero trace, closed under differences and finite sums;
  `isSolutionHalfBall_zero_of_mem_zeroTraceHarmonicPolys`: `(ii)_k` preserves the trace, so for
  `p ∈ Ā_k⁰` the solution has trace `0`;
* `scalarRms_growth_of_near_halfSpaceHarmonic`: the growth of `A_k(H_e)` (as
  `scalarRms_growth_of_near_harmonicPoly`);
* `exists_correction_step_halfSpace`: one step, with the selection `p ∈ Ā_k⁰` (`Ā_k⁰` is a linear
  subspace of `Ā_k` closed under the near-minimizer selection, `exists_eq_zeroTraceFlatness`;
  ruling qa-358r G9d, condition 2);
* `exists_correction_iteration_halfSpace`, `scalarRms_main_term_le_halfSpace`,
  `estimate_3_73_halfSpace`: the iteration along `θ^j R` and (3.73) on half balls.
-/


open MeasureTheory Filter Set Topology MvPolynomial

noncomputable section

namespace QSH

namespace HalfSpace348

open HalfSpace346 HalfSpaceFlat0

variable {n : ℕ} {Λ : ℝ}

/-! ## Zero-trace solutions and `A_k(H_e)` with zero trace -/

/-- A solution on `E_R` is in `L²(E_R)`. -/
theorem memLp_of_isSolutionHalfBall {a : CoefficientField (n + 1) Λ} {e : Vec (n + 1)}
    {R : ℝ} {q u : Vec (n + 1) → ℝ} (h : IsSolutionHalfBall a e R q u) :
    MemLp u 2 (volume.restrict (ball 0 R ∩ halfSpace e)) := by
  obtain ⟨G, hG⟩ := h
  exact hG.1.1

/-- An element of `A_k(H_e)` is in `L²(E_t)`. -/
theorem memLp_of_mem_halfSpaceGrowthSpace {a : CoefficientField (n + 1) Λ}
    {e : Vec (n + 1)} {k : ℕ} {φ : Vec (n + 1) → ℝ} (hφ : φ ∈ halfSpaceGrowthSpace a e k)
    {t : ℝ} (ht : 0 < t) :
    MemLp φ 2 (volume.restrict (ball (0 : Vec (n + 1)) t ∩ halfSpace e)) := by
  obtain ⟨⟨P, -, hPR⟩, -⟩ := hφ
  obtain ⟨G, hG, -⟩ := hPR t ht
  exact hG.1

/-- `L²(E_R) ⊆ L²(E_t)` for `t ⩽ R`. -/
theorem memLp_halfBall_mono {e : Vec (n + 1)} {f : Vec (n + 1) → ℝ} {t R : ℝ}
    (hf : MemLp f 2 (volume.restrict (ball (0 : Vec (n + 1)) R ∩ halfSpace e))) (htR : t ≤ R) :
    MemLp f 2 (volume.restrict (ball (0 : Vec (n + 1)) t ∩ halfSpace e)) :=
  hf.mono_measure (Measure.restrict_mono
    (inter_subset_inter_left _ (ball_zero_subset_ball_zero htR)) le_rfl)

private theorem isSolutionHalfBall_zero_sub {a : CoefficientField (n + 1) Λ} {e : Vec (n + 1)}
    {R : ℝ} {u v : Vec (n + 1) → ℝ} (hu : IsSolutionHalfBall a e R (fun _ => 0) u)
    (hv : IsSolutionHalfBall a e R (fun _ => 0) v) :
    IsSolutionHalfBall a e R (fun _ => 0) (fun x => u x - v x) := by
  have h := hu.sub (differentiable_const 0) (differentiable_const 0) hv
  simpa only [sub_self] using h

private theorem isSolutionHalfBall_zero_add {a : CoefficientField (n + 1) Λ} {e : Vec (n + 1)}
    {R : ℝ} {u v : Vec (n + 1) → ℝ} (hu : IsSolutionHalfBall a e R (fun _ => 0) u)
    (hv : IsSolutionHalfBall a e R (fun _ => 0) v) :
    IsSolutionHalfBall a e R (fun _ => 0) (fun x => u x + v x) := by
  have h := hu.add (differentiable_const 0) (differentiable_const 0) hv
  simpa only [add_zero] using h

/-- `A_k(H_e)` with zero trace: the `φ ∈ A_k(H_e)` with `φ = 0` on `B_R ∩ ∂H_e` for every `R`
(the corrections of `HalfStatementIIIPrime`). -/
def zeroTraceGrowthSpace (a : CoefficientField (n + 1) Λ) (e : Vec (n + 1)) (k : ℕ) :
    Set (Vec (n + 1) → ℝ) :=
  {φ | φ ∈ halfSpaceGrowthSpace a e k ∧ ∀ R : ℝ, 0 < R → IsSolutionHalfBall a e R (fun _ => 0) φ}

theorem zero_mem_zeroTraceGrowthSpace (a : CoefficientField (n + 1) Λ) (e : Vec (n + 1))
    (k : ℕ) : (fun _ => (0 : ℝ)) ∈ zeroTraceGrowthSpace a e k :=
  ⟨zero_mem_halfSpaceGrowthSpace a e k, fun R _ => isSolutionHalfBall_const a e R 0⟩

theorem sub_mem_zeroTraceGrowthSpace {a : CoefficientField (n + 1) Λ} {e : Vec (n + 1)} {k : ℕ}
    {φ ψ : Vec (n + 1) → ℝ} (hφ : φ ∈ zeroTraceGrowthSpace a e k)
    (hψ : ψ ∈ zeroTraceGrowthSpace a e k) :
    (fun x => φ x - ψ x) ∈ zeroTraceGrowthSpace a e k :=
  ⟨sub_mem_halfSpaceGrowthSpace hφ.1 hψ.1,
    fun R hR => isSolutionHalfBall_zero_sub (hφ.2 R hR) (hψ.2 R hR)⟩

theorem sum_mem_zeroTraceGrowthSpace {a : CoefficientField (n + 1) Λ} {e : Vec (n + 1)} {k : ℕ}
    (s : Finset ℕ) {Φ : ℕ → Vec (n + 1) → ℝ} (hΦ : ∀ m ∈ s, Φ m ∈ zeroTraceGrowthSpace a e k) :
    (fun x => ∑ m ∈ s, Φ m x) ∈ zeroTraceGrowthSpace a e k := by
  induction s using Finset.induction_on with
  | empty => simpa using zero_mem_zeroTraceGrowthSpace a e k
  | insert m s hm ih =>
    have h1 := hΦ m (Finset.mem_insert_self m s)
    have h2 := ih fun m' hm' => hΦ m' (Finset.mem_insert_of_mem hm')
    have h : (fun x => Φ m x + ∑ m' ∈ s, Φ m' x) ∈ zeroTraceGrowthSpace a e k :=
      ⟨add_mem_halfSpaceGrowthSpace h1.1 h2.1,
        fun R hR => isSolutionHalfBall_zero_add (h1.2 R hR) (h2.2 R hR)⟩
    simpa only [Finset.sum_insert hm] using h

/-- **`(ii)_k` preserves the trace**: for `p ∈ Ā_k⁰`, a solution with trace `p` on `B_R ∩ ∂H_e`
has trace `0` there (`p` vanishes on `∂H_e`:
`vanishesOnFrontierWithin_of_eq_zero_on_hyperplane`). -/
theorem isSolutionHalfBall_zero_of_mem_zeroTraceHarmonicPolys {a : CoefficientField (n + 1) Λ}
    {A : Mat (n + 1)} {e : Vec (n + 1)} (he : euclideanNorm e = 1) {k : ℕ} {R : ℝ}
    {p φ : Vec (n + 1) → ℝ} (hp : p ∈ zeroTraceHarmonicPolys A e k)
    (hφ : IsSolutionHalfBall a e R p φ) : IsSolutionHalfBall a e R (fun _ => 0) φ := by
  obtain ⟨⟨⟨P, -, hPe⟩, -⟩, hp0⟩ := mem_zeroTraceHarmonicPolys.1 hp
  have hc : ContDiff ℝ 1 p := by
    rw [show p = fun x => eval x P from funext hPe]
    exact PDE.contDiff_eval_mvPolynomial P
  obtain ⟨G, hH1, hdiv, hvan⟩ := hφ
  refine ⟨G, hH1, hdiv, ?_⟩
  have h0 := vanishesOnFrontierWithin_of_eq_zero_on_hyperplane n.succ_pos he hc hp0 (ball 0 R)
  have hs := hasWeakGradient_add hvan h0
  unfold VanishesOnFrontierWithin
  convert hs using 1
  · funext x
    by_cases hx : x ∈ halfSpace e
    · simp only [indicator_of_mem hx, sub_zero, sub_add_cancel]
    · simp [hx]
  · funext x
    by_cases hx : x ∈ halfSpace e
    · simp only [indicator_of_mem hx, HalfSpace338.gradient_const_eq_zero, sub_zero,
        sub_add_cancel]
    · simp [hx]

/-! ## The growth of `A_k(H_e)` and the correction step -/

/-- **The growth of an element of `A_k(H_e)` close to `Ā_k(H_e)`** (as
`scalarRms_growth_of_near_harmonicPoly`, AKM 6592-6595): if `p ∈ Ā_k(H_e)` and
`‖φ − p‖_{L̲²(E_s)} ⩽ C s^{−δ} ‖p‖_{L̲²(E_s)}` for `s ⩾ r₀`, with `C r₀^{−δ} ⩽ ½`, then
`‖φ‖_{L̲²(E_s)} ⩽ G (s/t)^k ‖φ‖_{L̲²(E_t)}` for `s ⩾ t ⩾ r₀`, by the growth (3.27) of `p` on half
balls (`growth_halfSpaceHarmonicSpace`). With `(i)_k` this is the growth of every element of
`A_k(H_e)`. -/
theorem scalarRms_growth_of_near_halfSpaceHarmonic (hd : 2 ≤ n + 1) (hΛ : 1 ≤ Λ) (k : ℕ) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ A : Mat (n + 1), HomogenizedMatrixBounds A Λ →
      ∀ e : Vec (n + 1), euclideanNorm e = 1 → ∀ r₀ C₁ δ : ℝ, 0 < r₀ → 0 ≤ C₁ → 0 ≤ δ →
      C₁ * r₀ ^ (-δ) ≤ 1 / 2 → ∀ p ∈ halfSpaceHarmonicSpace A e k, ∀ φ : Vec (n + 1) → ℝ,
      (∀ t : ℝ, 0 < t → MemLp φ 2 (volume.restrict (ball (0 : Vec (n + 1)) t ∩ halfSpace e))) →
      (∀ s : ℝ, r₀ ≤ s → scalarRms volume (ball 0 s ∩ halfSpace e) (fun x => φ x - p x) ≤
        C₁ * s ^ (-δ) * scalarRms volume (ball 0 s ∩ halfSpace e) p) →
      ∀ t s : ℝ, r₀ ≤ t → t ≤ s →
        scalarRms volume (ball 0 s ∩ halfSpace e) φ ≤
          G * (s / t) ^ k * scalarRms volume (ball 0 t ∩ halfSpace e) φ := by
  obtain ⟨C₂₇, hC₂₇, hgrow⟩ := growth_halfSpaceHarmonicSpace hd hΛ k
  refine ⟨4 * C₂₇, by positivity, ?_⟩
  intro A hA e he r₀ C₁ δ hr₀ hC₁ hδ hs1 p hp φ hφ hφp t s ht hts
  have hrpow : ∀ x : ℝ, r₀ ≤ x → x ^ (-δ) ≤ r₀ ^ (-δ) := fun x hx =>
    Real.rpow_le_rpow_of_nonpos hr₀ hx (by linarith)
  have ht0 : 0 < t := lt_of_lt_of_le hr₀ ht
  have hs0 : 0 < s := lt_of_lt_of_le ht0 hts
  have hpL2 : ∀ r : ℝ, 0 < r →
      MemLp p 2 (volume.restrict (ball (0 : Vec (n + 1)) r ∩ halfSpace e)) := fun r hr => by
    obtain ⟨⟨P, -, hPR⟩, -⟩ := hp
    obtain ⟨W, hW, -⟩ := hPR r hr
    exact hW.1
  -- `‖p‖_t ≤ 2 ‖φ‖_t`
  have h1 : scalarRms volume (ball 0 t ∩ halfSpace e) p ≤
      2 * scalarRms volume (ball 0 t ∩ halfSpace e) φ := by
    have h := scalarRms_le_add_of_sub (hφ t ht0) (hpL2 t ht0)
    have h' := hφp t ht
    have : C₁ * t ^ (-δ) ≤ 1 / 2 := (mul_le_mul_of_nonneg_left (hrpow t ht) hC₁).trans hs1
    have := scalarRms_nonneg (ball (0 : Vec (n + 1)) t ∩ halfSpace e) p
    nlinarith
  -- `‖φ‖_s ≤ 2 ‖p‖_s`
  have h2 : scalarRms volume (ball 0 s ∩ halfSpace e) φ ≤
      2 * scalarRms volume (ball 0 s ∩ halfSpace e) p := by
    have h := scalarRms_le_add_of_sub (hpL2 s hs0) (hφ s hs0)
    have hfe : (fun x => p x - φ x) = fun x => -1 * (φ x - p x) := by funext x; ring
    rw [hfe, scalarRms_const_mul, abs_neg, abs_one, one_mul] at h
    have h' := hφp s (ht.trans hts)
    have : C₁ * s ^ (-δ) ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left (hrpow s (ht.trans hts)) hC₁).trans hs1
    have := scalarRms_nonneg (ball (0 : Vec (n + 1)) s ∩ halfSpace e) p
    nlinarith
  have h3 := hgrow A hA e he p hp (s / t) t ht0 ((one_le_div ht0).2 hts)
  rw [div_mul_cancel₀ s ht0.ne'] at h3
  calc scalarRms volume (ball 0 s ∩ halfSpace e) φ
      ≤ 2 * scalarRms volume (ball 0 s ∩ halfSpace e) p := h2
    _ ≤ 2 * (C₂₇ * (s / t) ^ k * scalarRms volume (ball 0 t ∩ halfSpace e) p) := by linarith
    _ ≤ 2 * (C₂₇ * (s / t) ^ k * (2 * scalarRms volume (ball 0 t ∩ halfSpace e) φ)) := by
        gcongr
    _ = 4 * C₂₇ * (s / t) ^ k * scalarRms volume (ball 0 t ∩ halfSpace e) φ := by ring

/-- **One correction step of (3.48) on half balls** (as `exists_correction_step`): from (3.146)⁰
and `(ii)_k`, with `r₀` large, a solution `v` in `E_r` with zero trace, `θ r ⩾ r₀`, has
`φ ∈ A_k(H_e)` with zero trace and `‖v − φ‖_{L̲²(E_{θr})} ⩽ θ^{k+1−δ/2} ‖v‖_{L̲²(E_r)}`.
The selection: `p ∈ Ā_k⁰` attains the flatness over `Ā_k⁰` at `θ r`
(`exists_eq_zeroTraceFlatness`: `Ā_k⁰` is a linear subspace of `Ā_k`, finite-dimensional, so it
is closed under the near-minimizer selection; ruling qa-358r G9d, condition 2), and `(ii)_k`
gives `φ` with the trace of `p`, which is `0`. -/
theorem exists_correction_step_halfSpace {a : CoefficientField (n + 1) Λ} {A : Mat (n + 1)}
    {e : Vec (n + 1)} (he : euclideanNorm e = 1) (k : ℕ) {r₀ θ δ C₅₀ C₂ : ℝ}
    (hr₀ : 0 < r₀) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hC₂ : 0 ≤ C₂)
    (H50 : ∀ r : ℝ, r₀ ≤ r → ∀ v, IsSolutionHalfBall a e r (fun _ => 0) v →
      zeroTraceFlatness A e k v (θ * r) ≤
        1 / 4 * θ ^ ((k : ℝ) + 1 - δ / 2) * zeroTraceFlatness A e k v r +
          C₅₀ * r ^ (-δ) * scalarRms volume (ball 0 r ∩ halfSpace e) v)
    (Hii : ∀ p ∈ zeroTraceHarmonicPolys A e k, ∃ φ ∈ halfSpaceGrowthSpace a e k,
      (∀ R : ℝ, 0 < R → IsSolutionHalfBall a e R p φ) ∧ ∀ s : ℝ, r₀ ≤ s →
        scalarRms volume (ball 0 s ∩ halfSpace e) (fun x => φ x - p x) ≤
          C₂ * s ^ (-δ) * scalarRms volume (ball 0 s ∩ halfSpace e) p)
    (hs50 : C₅₀ * r₀ ^ (-δ) ≤ 1 / 8 * θ ^ ((k : ℝ) + 1 - δ / 2))
    (hs2 : C₂ * r₀ ^ (-δ) * ((1 / θ) ^ (((n + 1 : ℕ) : ℝ) / 2) + 1) ≤
      1 / 2 * θ ^ ((k : ℝ) + 1 - δ / 2))
    {r : ℝ} (hθr : r₀ ≤ θ * r) {v : Vec (n + 1) → ℝ}
    (hv : IsSolutionHalfBall a e r (fun _ => 0) v) :
    ∃ φ ∈ zeroTraceGrowthSpace a e k,
      scalarRms volume (ball 0 (θ * r) ∩ halfSpace e) (fun x => v x - φ x) ≤
        θ ^ ((k : ℝ) + 1 - δ / 2) * scalarRms volume (ball 0 r ∩ halfSpace e) v := by
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = (k : ℝ) + 1 - δ / 2 := ⟨_, rfl⟩
  rw [← hβ] at H50 hs50 hs2 ⊢
  have hr : 0 < r := by nlinarith
  have hθr0 : 0 < θ * r := mul_pos hθ0 hr
  have hθrr : θ * r ≤ r := by nlinarith
  have hr₀r : r₀ ≤ r := hθr.trans hθrr
  have hθβ0 : 0 < θ ^ β := Real.rpow_pos_of_pos hθ0 β
  have hθβ1 : θ ^ β ≤ 1 := Real.rpow_le_one hθ0.le hθ1.le (by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    rw [hβ]; linarith)
  have hκ : 0 ≤ (1 / θ) ^ (((n + 1 : ℕ) : ℝ) / 2) := by positivity
  have hrpow : ∀ x : ℝ, r₀ ≤ x → x ^ (-δ) ≤ r₀ ^ (-δ) := fun x hx =>
    Real.rpow_le_rpow_of_nonpos hr₀ hx (by linarith)
  have hvr := memLp_of_isSolutionHalfBall hv
  have hvθ := memLp_halfBall_mono hvr hθrr
  have hvball : scalarRms volume (ball 0 (θ * r) ∩ halfSpace e) v ≤
      (1 / θ) ^ (((n + 1 : ℕ) : ℝ) / 2) * scalarRms volume (ball 0 r ∩ halfSpace e) v := by
    have h := scalarRms_halfBall_dir_le he hθr0 hθrr hvr.integrable_sq
    rwa [show r / (θ * r) = 1 / θ by field_simp] at h
  have hv0 := scalarRms_nonneg (ball (0 : Vec (n + 1)) r ∩ halfSpace e) v
  -- the flatness over `Ā_k⁰` at `θ r`
  have hflat : zeroTraceFlatness A e k v (θ * r) ≤
      3 / 8 * θ ^ β * scalarRms volume (ball 0 r ∩ halfSpace e) v := by
    have h1 := zeroTraceFlatness_le v r (zero_mem (zeroTraceHarmonicPolys A e k))
    simp only [Pi.zero_apply, sub_zero] at h1
    have h2 : C₅₀ * r ^ (-δ) ≤ 1 / 8 * θ ^ β := by
      rcases le_or_gt 0 C₅₀ with hC | hC
      · exact (mul_le_mul_of_nonneg_left (hrpow r hr₀r) hC).trans hs50
      · have : C₅₀ * r ^ (-δ) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hC.le (Real.rpow_nonneg hr.le _)
        linarith
    have h3 := H50 r hr₀r v hv
    nlinarith [zeroTraceFlatness_nonneg A e k v r]
  -- the selection in `Ā_k⁰`: a minimizer
  obtain ⟨p, hp, hpb⟩ := exists_eq_zeroTraceFlatness A e k hvθ
  have hvp : scalarRms volume (ball 0 (θ * r) ∩ halfSpace e) (fun x => v x - p x) ≤
      1 / 2 * θ ^ β * scalarRms volume (ball 0 r ∩ halfSpace e) v := by
    rw [hpb]
    nlinarith [mul_nonneg hθβ0.le hv0]
  obtain ⟨φ, hφ, hφtr, hφp⟩ := Hii p hp
  refine ⟨φ, ⟨hφ, fun R hR =>
    isSolutionHalfBall_zero_of_mem_zeroTraceHarmonicPolys he hp (hφtr R hR)⟩, ?_⟩
  obtain ⟨⟨⟨P, -, hPe⟩, -⟩, -⟩ := mem_zeroTraceHarmonicPolys.1 hp
  have hpL2 : MemLp p 2 (volume.restrict (ball (0 : Vec (n + 1)) (θ * r) ∩ halfSpace e)) := by
    rw [show p = fun x => eval x P from funext hPe]
    exact (memLp_eval_halfBall P e (θ * r)).1
  have hφL2 := memLp_of_mem_halfSpaceGrowthSpace hφ hθr0
  -- `‖p‖_{θr} ≤ ((1/θ)^{d/2} + 1) ‖v‖_r`
  have hpn : scalarRms volume (ball 0 (θ * r) ∩ halfSpace e) p ≤
      ((1 / θ) ^ (((n + 1 : ℕ) : ℝ) / 2) + 1) * scalarRms volume (ball 0 r ∩ halfSpace e) v := by
    have h := scalarRms_le_add_of_sub hvθ hpL2
    nlinarith [mul_le_mul_of_nonneg_right hθβ1 hv0]
  have hsplit : scalarRms volume (ball 0 (θ * r) ∩ halfSpace e) (fun x => v x - φ x) ≤
      scalarRms volume (ball 0 (θ * r) ∩ halfSpace e) (fun x => v x - p x) +
        scalarRms volume (ball 0 (θ * r) ∩ halfSpace e) (fun x => φ x - p x) := by
    have hfe : (fun x => v x - φ x) = fun x => (v x - p x) - (φ x - p x) := by funext x; ring
    rw [hfe]
    exact scalarRms_sub_le (hvθ.sub hpL2) (hφL2.sub hpL2)
  have hφb := hφp (θ * r) hθr
  have hC₂r : C₂ * (θ * r) ^ (-δ) ≤ C₂ * r₀ ^ (-δ) :=
    mul_le_mul_of_nonneg_left (hrpow _ hθr) hC₂
  calc scalarRms volume (ball 0 (θ * r) ∩ halfSpace e) (fun x => v x - φ x)
      ≤ 1 / 2 * θ ^ β * scalarRms volume (ball 0 r ∩ halfSpace e) v +
          C₂ * r₀ ^ (-δ) * (((1 / θ) ^ (((n + 1 : ℕ) : ℝ) / 2) + 1) *
            scalarRms volume (ball 0 r ∩ halfSpace e) v) := by
        refine hsplit.trans (add_le_add hvp (hφb.trans ?_))
        exact mul_le_mul hC₂r hpn (scalarRms_nonneg _ _) (by positivity)
    _ ≤ 1 / 2 * θ ^ β * scalarRms volume (ball 0 r ∩ halfSpace e) v +
          1 / 2 * θ ^ β * scalarRms volume (ball 0 r ∩ halfSpace e) v := by
        rw [← mul_assoc]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hs2 hv0)
    _ = θ ^ β * scalarRms volume (ball 0 r ∩ halfSpace e) v := by ring

/-! ## The iteration and (3.73) on half balls -/

/-- **The iteration along the radii `θ^j R` on half balls** (as `exists_correction_iteration`):
if a solution in `E_{θ^j R}` with zero trace can be corrected by an element of `A_k(H_e)` with
zero trace with a gain `q` from `E_{θ^j R}` to `E_{θ^{j+1} R}` for `j < N`, then
`‖u − ∑_{m < j} Φ_m‖_{L̲²(E_{θ^j R})} ⩽ q^j ‖u‖_{L̲²(E_R)}` for `j ⩽ N`; every `u − ∑_{m < j} Φ_m`
has zero trace. -/
theorem exists_correction_iteration_halfSpace {a : CoefficientField (n + 1) Λ} {e : Vec (n + 1)}
    {k : ℕ} {θ q R : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hR : 0 < R) (hq : 0 ≤ q)
    {u : Vec (n + 1) → ℝ}
    (hu : IsSolutionHalfBall a e R (fun _ => 0) u) (N : ℕ)
    (hstep : ∀ j < N, ∀ v, IsSolutionHalfBall a e (θ ^ j * R) (fun _ => 0) v →
      ∃ φ ∈ zeroTraceGrowthSpace a e k,
        scalarRms volume (ball 0 (θ ^ (j + 1) * R) ∩ halfSpace e) (fun x => v x - φ x) ≤
          q * scalarRms volume (ball 0 (θ ^ j * R) ∩ halfSpace e) v) :
    ∃ Φ : ℕ → Vec (n + 1) → ℝ, (∀ m < N, Φ m ∈ zeroTraceGrowthSpace a e k) ∧ ∀ j ≤ N,
      scalarRms volume (ball 0 (θ ^ j * R) ∩ halfSpace e)
          (fun x => u x - ∑ m ∈ Finset.range j, Φ m x) ≤
        q ^ j * scalarRms volume (ball 0 R ∩ halfSpace e) u := by
  induction N with
  | zero =>
    refine ⟨fun _ _ => 0, fun m hm => absurd hm (Nat.not_lt_zero m), fun j hj => ?_⟩
    rw [Nat.le_zero.1 hj]
    simp
  | succ N ih =>
    obtain ⟨Φ, hΦ, hb⟩ := ih (fun j hj => hstep j (by omega))
    have hθn : θ ^ N * R ≤ R := by
      have : θ ^ N ≤ 1 := pow_le_one₀ hθ0.le hθ1
      nlinarith
    have hθpos : 0 < θ ^ N * R := by positivity
    have hsol : IsSolutionHalfBall a e (θ ^ N * R) (fun _ => 0)
        (fun x => u x - ∑ m ∈ Finset.range N, Φ m x) :=
      isSolutionHalfBall_zero_sub (hu.mono hθn) ((sum_mem_zeroTraceGrowthSpace _
        fun m hm => hΦ m (Finset.mem_range.1 hm)).2 _ hθpos)
    obtain ⟨φ, hφ, hbφ⟩ := hstep N (Nat.lt_succ_self N) _ hsol
    refine ⟨Function.update Φ N φ, fun m hm => ?_, fun j hj => ?_⟩
    · by_cases h : m = N
      · subst h; rw [Function.update_self]; exact hφ
      · rw [Function.update_of_ne h]; exact hΦ m (by omega)
    · have hsum : ∀ j ≤ N, ∀ x, ∑ m ∈ Finset.range j, Function.update Φ N φ m x =
          ∑ m ∈ Finset.range j, Φ m x := fun j hj x =>
        Finset.sum_congr rfl fun m hm => by
          rw [Function.update_of_ne (by have := Finset.mem_range.1 hm; omega)]
      rcases Nat.lt_or_ge j (N + 1) with hj' | hj'
      · simp_rw [hsum j (by omega)]
        exact hb j (by omega)
      · have hjn : j = N + 1 := by omega
        subst hjn
        have hfe : (fun x => u x - ∑ m ∈ Finset.range (N + 1), Function.update Φ N φ m x) =
            fun x => (u x - ∑ m ∈ Finset.range N, Φ m x) - φ x := by
          funext x
          rw [Finset.sum_range_succ, hsum N le_rfl x, Function.update_self]
          ring
        rw [hfe]
        refine hbφ.trans ?_
        rw [pow_succ, mul_comm (q ^ N) q, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hb N le_rfl) hq

/-- The main term of (3.48) on half balls (as `scalarRms_main_term_le`):
`‖u_j‖_{L̲²(E_r)} ⩽ θ^{−d/2} (r/(θR))^{k+γ} U` for `θ^{j+1} R < r ⩽ θ^j R` and
`‖u_j‖_{L̲²(E_{θ^j R})} ⩽ (θ^k ρ)^j U`, `ρ = θ^γ`. -/
theorem scalarRms_main_term_le_halfSpace {e : Vec (n + 1)} (he : euclideanNorm e = 1)
    {θ R r γ U : ℝ} {k j : ℕ} (hθ0 : 0 < θ) (hR0 : 0 < R) (hr0 : 0 < r) (hγ0 : 0 < γ)
    (hU : 0 ≤ U) (hjspec : θ ^ (j + 1) * R < r) (hjup : r ≤ θ ^ j * R) {uj : Vec (n + 1) → ℝ}
    (hmem : MemLp uj 2 (volume.restrict (ball (0 : Vec (n + 1)) (θ ^ j * R) ∩ halfSpace e)))
    (hb : scalarRms volume (ball 0 (θ ^ j * R) ∩ halfSpace e) uj ≤
      (θ ^ k) ^ j * (θ ^ γ) ^ j * U) :
    scalarRms volume (ball 0 r ∩ halfSpace e) uj ≤
      (1 / θ) ^ (((n + 1 : ℕ) : ℝ) / 2) * (r / (θ * R)) ^ ((k : ℝ) + γ) * U := by
  have hT0 : 0 ≤ r / (θ * R) := by positivity
  have hθjT : θ ^ j ≤ r / (θ * R) := by
    rw [le_div_iff₀ (by positivity)]
    rw [pow_succ] at hjspec
    nlinarith
  have h1 := scalarRms_halfBall_dir_le he hr0 hjup hmem.integrable_sq
  have hratio : θ ^ j * R / r ≤ 1 / θ := by
    rw [div_le_div_iff₀ hr0 hθ0]
    rw [pow_succ] at hjspec
    nlinarith
  have h2 : (θ ^ j * R / r) ^ (((n + 1 : ℕ) : ℝ) / 2) ≤ (1 / θ) ^ (((n + 1 : ℕ) : ℝ) / 2) :=
    Real.rpow_le_rpow (by positivity) hratio (by positivity)
  have hsq : 0 ≤ (1 / θ) ^ (((n + 1 : ℕ) : ℝ) / 2) := by positivity
  calc scalarRms volume (ball 0 r ∩ halfSpace e) uj
      ≤ (θ ^ j * R / r) ^ (((n + 1 : ℕ) : ℝ) / 2) *
          scalarRms volume (ball 0 (θ ^ j * R) ∩ halfSpace e) uj := h1
    _ ≤ (1 / θ) ^ (((n + 1 : ℕ) : ℝ) / 2) * ((θ ^ k) ^ j * (θ ^ γ) ^ j * U) :=
        mul_le_mul h2 hb (scalarRms_nonneg _ _) hsq
    _ ≤ (1 / θ) ^ (((n + 1 : ℕ) : ℝ) / 2) * ((r / (θ * R)) ^ ((k : ℝ) + γ) * U) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (pow_mul_rpow_le_rpow hθ0 hT0 hγ0 k j hθjT) hU) hsq
    _ = _ := by ring

/-- **(3.73) on half balls** (as `estimate_3_73`, AKM 6545-6583): under the assumptions of
`implication_348_halfSpace`, for every `r ∈ [r₀, R]` some `φ ∈ A_k(H_e)` with zero trace has
`‖u − φ‖_{L̲²(E_r)} ⩽ θ^{−d/2} θ^{−(k+1−δ/2)} (r/R)^{k+1−δ/2} ‖u‖_{L̲²(E_R)}`: the sum of the
corrections of `exists_correction_step_halfSpace` along the radii `θ^j R` down to `r`. -/
theorem estimate_3_73_halfSpace {a : CoefficientField (n + 1) Λ} {A : Mat (n + 1)}
    {e : Vec (n + 1)} (he : euclideanNorm e = 1) (k : ℕ) {r₀ θ δ C₅₀ C₂ : ℝ}
    (hr₀ : 0 < r₀) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hC₂ : 0 ≤ C₂)
    (H50 : ∀ r : ℝ, r₀ ≤ r → ∀ v, IsSolutionHalfBall a e r (fun _ => 0) v →
      zeroTraceFlatness A e k v (θ * r) ≤
        1 / 4 * θ ^ ((k : ℝ) + 1 - δ / 2) * zeroTraceFlatness A e k v r +
          C₅₀ * r ^ (-δ) * scalarRms volume (ball 0 r ∩ halfSpace e) v)
    (Hii : ∀ p ∈ zeroTraceHarmonicPolys A e k, ∃ φ ∈ halfSpaceGrowthSpace a e k,
      (∀ R : ℝ, 0 < R → IsSolutionHalfBall a e R p φ) ∧ ∀ s : ℝ, r₀ ≤ s →
        scalarRms volume (ball 0 s ∩ halfSpace e) (fun x => φ x - p x) ≤
          C₂ * s ^ (-δ) * scalarRms volume (ball 0 s ∩ halfSpace e) p)
    (hs50 : C₅₀ * r₀ ^ (-δ) ≤ 1 / 8 * θ ^ ((k : ℝ) + 1 - δ / 2))
    (hs2 : C₂ * r₀ ^ (-δ) * ((1 / θ) ^ (((n + 1 : ℕ) : ℝ) / 2) + 1) ≤
      1 / 2 * θ ^ ((k : ℝ) + 1 - δ / 2))
    {R : ℝ} (hR : r₀ ≤ R) {u : Vec (n + 1) → ℝ} (hu : IsSolutionHalfBall a e R (fun _ => 0) u)
    {r : ℝ} (hr₀r : r₀ ≤ r) (hrR : r ≤ R) :
    ∃ φ ∈ zeroTraceGrowthSpace a e k,
      scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => u x - φ x) ≤
        (1 / θ) ^ (((n + 1 : ℕ) : ℝ) / 2) * θ ^ (-((k : ℝ) + 1 - δ / 2)) *
          (r / R) ^ ((k : ℝ) + 1 - δ / 2) * scalarRms volume (ball 0 R ∩ halfSpace e) u := by
  have hR0 : 0 < R := lt_of_lt_of_le hr₀ hR
  have hr0 : 0 < r := lt_of_lt_of_le hr₀ hr₀r
  have hstep' := fun r' hr' v hv => exists_correction_step_halfSpace he k hr₀ hθ0 hθ1 hδ hδ1 hC₂
    H50 Hii hs50 hs2 (r := r') hr' (v := v) hv
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = 1 - δ / 2 := ⟨_, rfl⟩
  have hβγ : (k : ℝ) + 1 - δ / 2 = k + γ := by rw [hγ]; ring
  simp only [hβγ] at hstep' ⊢
  have hγ0 : 0 < γ := by rw [hγ]; linarith
  have hq : θ ^ ((k : ℝ) + γ) = θ ^ k * θ ^ γ := by
    rw [Real.rpow_add hθ0, Real.rpow_natCast]
  have hexj : ∃ j : ℕ, θ ^ (j + 1) * R < r := by
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (div_pos hr0 hR0) hθ1
    refine ⟨m, ?_⟩
    have : θ ^ (m + 1) ≤ θ ^ m := pow_le_pow_of_le_one hθ0.le hθ1.le (Nat.le_succ m)
    rw [lt_div_iff₀ hR0] at hm
    nlinarith [hR0]
  classical
  obtain ⟨j, hj⟩ : ∃ j, j = Nat.find hexj := ⟨_, rfl⟩
  have hjspec : θ ^ (j + 1) * R < r := by rw [hj]; exact Nat.find_spec hexj
  have hjmin : ∀ m < j, r ≤ θ ^ (m + 1) * R := fun m hm => by
    rw [hj] at hm; exact not_lt.1 (Nat.find_min hexj hm)
  have hjup : r ≤ θ ^ j * R := by
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · rw [h0, pow_zero, one_mul]; exact hrR
    · have h := hjmin (j - 1) (by omega)
      rwa [show j - 1 + 1 = j by omega] at h
  obtain ⟨Φ, hΦ, hb⟩ := exists_correction_iteration_halfSpace (k := k) hθ0 hθ1.le hR0
    (Real.rpow_pos_of_pos hθ0 _).le hu j
    (fun m hm v hv => by
      have h := hstep' (θ ^ m * R)
        (by rw [← mul_assoc, ← pow_succ']; exact hr₀r.trans (hjmin m hm)) v hv
      rwa [← mul_assoc, ← pow_succ'] at h)
  simp only [hq, mul_pow] at hb
  have hU := scalarRms_nonneg (ball (0 : Vec (n + 1)) R ∩ halfSpace e) u
  have hθle : θ ^ j * R ≤ R := by
    have : θ ^ j ≤ 1 := pow_le_one₀ hθ0.le hθ1.le
    nlinarith
  have hsumΦ := sum_mem_zeroTraceGrowthSpace (Finset.range j)
    fun m hm => hΦ m (Finset.mem_range.1 hm)
  have hsolj : MemLp (fun x => u x - ∑ m ∈ Finset.range j, Φ m x) 2
      (volume.restrict (ball (0 : Vec (n + 1)) (θ ^ j * R) ∩ halfSpace e)) :=
    (memLp_halfBall_mono (memLp_of_isSolutionHalfBall hu) hθle).sub
      (memLp_of_mem_halfSpaceGrowthSpace hsumΦ.1 (by positivity))
  refine ⟨fun x => ∑ m ∈ Finset.range j, Φ m x, hsumΦ, ?_⟩
  have hmain := scalarRms_main_term_le_halfSpace he (k := k) hθ0 hR0 hr0 hγ0 hU hjspec hjup
    hsolj (hb j le_rfl)
  have hTβ : (r / (θ * R)) ^ ((k : ℝ) + γ) =
      θ ^ (-((k : ℝ) + γ)) * (r / R) ^ ((k : ℝ) + γ) := by
    rw [show r / (θ * R) = (r / R) / θ by field_simp, Real.div_rpow (by positivity) hθ0.le,
      Real.rpow_neg hθ0.le]
    ring
  rw [hTβ] at hmain
  exact hmain.trans_eq (by ring)

end HalfSpace348

end QSH
