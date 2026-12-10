import QuantitativeStochasticHomogenization.Ch03.Sec03.Theorem38Base
import QuantitativeStochasticHomogenization.Ch03.Sec03.HomogeneousParts

/-!
# The implication (3.48) of the proof of Theorem 3.8

Armstrong–Kuusi–Mourrat, Section 3.3, proof of (3.48): `(i)_k` and `(ii)_k` imply `(iii')_k`. The
statement here is deterministic, for one coefficient field `a`: from `(i)_k`, `(ii)_k` and the
estimate (3.50) on the balls of radius at least `r₀`, with `r₀` large enough, every solution `u` in
`B_R`, `R ≥ r₀`, has some `φ ∈ A_k` with `‖u - φ‖_{L̲²(B_r)} ≤ C (r/R)^{k+1-δ/2} ‖u‖_{L̲²(B_R)}` for
`r ∈ [r₀, R]`. The proof is the book's (AKM 6545-6618):
* the corrections given by (3.50) and `(ii)_k` for the near-minimizers in `Ā_k` along the radii
  `θ^j R` give (3.73) at every radius `r ∈ [r₀, R]` (`estimate_3_73`);
* for each `r`, `φ_r ∈ A_k` attains the bound of (3.73) (the book takes a minimizer; only its
  bound is used); every element of `A_k` grows like `(s/t)^k` above `r₀`, by `(i)_k` and (3.27)
  (`scalarRms_growth_of_near_harmonicPoly`);
* `‖φ_ρ - φ_{2ρ}‖_{L̲²(B_ρ)} ≤ C (ρ/R)^{k+1-δ/2}`, the growth, the sum over the dyadic radii
  `2^i r₀` and `φ := φ_{r₀}` conclude (`scalarRms_dyadic_step`, `scalarRms_dyadic_sum`,
  `scalarRms_sub_fixed_le`).
-/

open MeasureTheory Filter Set Topology
open scoped Pointwise

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-- `u ∈ H¹(B_R)` is a weak solution of `-∇·(a∇u) = 0` in `B_R` (the space `A(B_R)`). -/
def IsSolutionBall (a : CoefficientField d Λ) (R : ℝ) (u : Vec d → ℝ) : Prop :=
  MemLp u 2 (volume.restrict (ball 0 R)) ∧ ∃ g : Vec d → Vec d,
    (∀ i, MemLp (fun x => g x i) 2 (volume.restrict (ball 0 R))) ∧ HasWeakGradient (ball 0 R) u g ∧
    HasWeakDivergence (ball 0 R) (fun x => (a x).mulVec (g x)) (fun _ => 0)

theorem IsSolutionBall.mono {a : CoefficientField d Λ} {r R : ℝ} {u : Vec d → ℝ}
    (hu : IsSolutionBall a R u) (hrR : r ≤ R) : IsSolutionBall a r u := by
  obtain ⟨hL2, g, hg, hgrad, hdiv⟩ := hu
  have hsub := ball_zero_subset_ball_zero (d := d) hrR
  exact ⟨hL2.mono_measure (Measure.restrict_mono hsub le_rfl), g,
    fun i => (hg i).mono_measure (Measure.restrict_mono hsub le_rfl), hgrad.mono hsub,
    hdiv.mono' hsub⟩

theorem IsSolutionBall.add {a : CoefficientField d Λ} {R : ℝ} {u v : Vec d → ℝ}
    (hu : IsSolutionBall a R u) (hv : IsSolutionBall a R v) :
    IsSolutionBall a R (fun x => u x + v x) := by
  obtain ⟨hu1, gu, hgu, hu2, hu3⟩ := hu
  obtain ⟨hv1, gv, hgv, hv2, hv3⟩ := hv
  refine ⟨hu1.add hv1, fun x => gu x + gv x, fun i => (hgu i).add (hgv i),
    hasWeakGradient_add hu2 hv2, ?_⟩
  have h := hasWeakDivergence_add hu3 hv3
  convert h using 1
  · funext x; rw [Matrix.mulVec_add]
  · funext x; simp

theorem IsSolutionBall.const_mul {a : CoefficientField d Λ} {R : ℝ} {u : Vec d → ℝ}
    (hu : IsSolutionBall a R u) (c : ℝ) : IsSolutionBall a R (fun x => c * u x) := by
  obtain ⟨hu1, gu, hgu, hu2, hu3⟩ := hu
  refine ⟨hu1.const_mul c, fun x => c • gu x, fun i => ?_, hu2.const_mul' c, ?_⟩
  · simpa only [Pi.smul_apply, smul_eq_mul] using (hgu i).const_mul c
  · convert hu3.const_smul' c using 2 with x
    rw [Matrix.mulVec_smul]

theorem IsSolutionBall.sub {a : CoefficientField d Λ} {R : ℝ} {u v : Vec d → ℝ}
    (hu : IsSolutionBall a R u) (hv : IsSolutionBall a R v) :
    IsSolutionBall a R (fun x => u x - v x) := by
  have h := hu.add (hv.const_mul (-1))
  convert h using 2 with x
  ring

theorem isSolutionBall_of_mem_solutionGrowthSpace {a : CoefficientField d Λ} {k : ℕ}
    {φ : Vec d → ℝ} (hφ : φ ∈ solutionGrowthSpace a k) {R : ℝ} (hR : 0 < R) :
    IsSolutionBall a R φ := hφ.1 R hR

theorem zero_mem_solutionGrowthSpace (a : CoefficientField d Λ) (k : ℕ) :
    (fun _ => (0 : ℝ)) ∈ solutionGrowthSpace a k := by
  refine ⟨fun R _ => ⟨MemLp.zero, fun _ => 0, fun _ => MemLp.zero,
    hasWeakGradient_mono (subset_univ _) (hasWeakGradient_const 0), ?_⟩, ?_⟩
  · simpa only [Matrix.mulVec_zero] using
      (hasWeakDivergence_const_field (0 : Vec d)).mono' (subset_univ (ball (0 : Vec d) R))
  · have h : (fun r : ℝ => (r ^ (k + 1))⁻¹ *
        scalarRms volume (ball (0 : Vec d) r) (fun _ => (0 : ℝ))) =
        fun _ => 0 := by
      funext r
      have : scalarRms volume (ball (0 : Vec d) r) (fun _ => (0 : ℝ)) = 0 := by
        unfold scalarRms; simp
      rw [this, mul_zero]
    rw [h]; exact tendsto_const_nhds

theorem add_mem_solutionGrowthSpace {a : CoefficientField d Λ} {k : ℕ} {φ ψ : Vec d → ℝ}
    (hφ : φ ∈ solutionGrowthSpace a k) (hψ : ψ ∈ solutionGrowthSpace a k) :
    (fun x => φ x + ψ x) ∈ solutionGrowthSpace a k := by
  refine ⟨fun R hR => (isSolutionBall_of_mem_solutionGrowthSpace hφ hR).add
    (isSolutionBall_of_mem_solutionGrowthSpace hψ hR), ?_⟩
  have hup := (hφ.2.add hψ.2)
  rw [add_zero] at hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with r hr
    exact mul_nonneg (by positivity) (scalarRms_nonneg _ _)
  · filter_upwards [eventually_gt_atTop 0] with r hr
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact scalarRms_add_le (hφ.1 r hr).1 (hψ.1 r hr).1

theorem sum_mem_solutionGrowthSpace {a : CoefficientField d Λ} {k : ℕ} (s : Finset ℕ)
    {Φ : ℕ → Vec d → ℝ} (hΦ : ∀ m ∈ s, Φ m ∈ solutionGrowthSpace a k) :
    (fun x => ∑ m ∈ s, Φ m x) ∈ solutionGrowthSpace a k := by
  induction s using Finset.induction_on with
  | empty => simpa using zero_mem_solutionGrowthSpace a k
  | insert m s hm ih =>
    have h := add_mem_solutionGrowthSpace (hΦ m (Finset.mem_insert_self m s))
      (ih fun m' hm' => hΦ m' (Finset.mem_insert_of_mem hm'))
    simpa only [Finset.sum_insert hm] using h

/-- **The iteration along the radii `θ^j R`**: if a solution in `B_{θ^j R}` can be corrected by a
good element of `A_k` with a gain `q` from `B_{θ^j R}` to `B_{θ^{j+1} R}` for `j < n`, then
`‖u - ∑_{m < j} Φ_m‖_{L̲²(B_{θ^j R})} ≤ q^j ‖u‖_{L̲²(B_R)}` for `j ≤ n`. -/
theorem exists_correction_iteration {a : CoefficientField d Λ} {k : ℕ} {θ q R : ℝ}
    (Good : (Vec d → ℝ) → Prop) (hGood : ∀ φ, Good φ → φ ∈ solutionGrowthSpace a k)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hR : 0 < R) (hq : 0 ≤ q) {u : Vec d → ℝ}
    (hu : IsSolutionBall a R u) (n : ℕ)
    (hstep : ∀ j < n, ∀ v, IsSolutionBall a (θ ^ j * R) v → ∃ φ, Good φ ∧
      scalarRms volume (ball 0 (θ ^ (j + 1) * R)) (fun x => v x - φ x) ≤
        q * scalarRms volume (ball 0 (θ ^ j * R)) v) :
    ∃ Φ : ℕ → Vec d → ℝ, (∀ m < n, Good (Φ m)) ∧ ∀ j ≤ n,
      scalarRms volume (ball 0 (θ ^ j * R)) (fun x => u x - ∑ m ∈ Finset.range j, Φ m x) ≤
        q ^ j * scalarRms volume (ball 0 R) u := by
  induction n with
  | zero =>
    refine ⟨fun _ _ => 0, fun m hm => absurd hm (Nat.not_lt_zero m), fun j hj => ?_⟩
    rw [Nat.le_zero.1 hj]
    simp
  | succ n ih =>
    obtain ⟨Φ, hΦ, hb⟩ := ih (fun j hj => hstep j (by omega))
    have hθn : θ ^ n * R ≤ R := by
      have : θ ^ n ≤ 1 := pow_le_one₀ hθ0.le hθ1
      nlinarith
    have hθpos : 0 < θ ^ n * R := by positivity
    have hsol : IsSolutionBall a (θ ^ n * R)
        (fun x => u x - ∑ m ∈ Finset.range n, Φ m x) :=
      (hu.mono hθn).sub (isSolutionBall_of_mem_solutionGrowthSpace
        (sum_mem_solutionGrowthSpace _ fun m hm => hGood _ (hΦ m (Finset.mem_range.1 hm))) hθpos)
    obtain ⟨φ, hφ, hbφ⟩ := hstep n (Nat.lt_succ_self n) _ hsol
    refine ⟨Function.update Φ n φ, fun m hm => ?_, fun j hj => ?_⟩
    · by_cases h : m = n
      · subst h; rw [Function.update_self]; exact hφ
      · rw [Function.update_of_ne h]; exact hΦ m (by omega)
    · have hsum : ∀ j ≤ n, ∀ x, ∑ m ∈ Finset.range j, Function.update Φ n φ m x =
          ∑ m ∈ Finset.range j, Φ m x := fun j hj x =>
        Finset.sum_congr rfl fun m hm => by
          rw [Function.update_of_ne (by have := Finset.mem_range.1 hm; omega)]
      rcases Nat.lt_or_ge j (n + 1) with hj' | hj'
      · simp_rw [hsum j (by omega)]
        exact hb j (by omega)
      · have hjn : j = n + 1 := by omega
        subst hjn
        have e : (fun x => u x - ∑ m ∈ Finset.range (n + 1), Function.update Φ n φ m x) =
            fun x => (u x - ∑ m ∈ Finset.range n, Φ m x) - φ x := by
          funext x
          rw [Finset.sum_range_succ, hsum n le_rfl x, Function.update_self]
          ring
        rw [e]
        refine hbφ.trans ?_
        rw [pow_succ, mul_comm (q ^ n) q, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hb n le_rfl) hq

theorem scalarRms_le_add_of_sub {U : Set (Vec d)} {f g : Vec d → ℝ}
    (hf : MemLp f 2 (volume.restrict U)) (hg : MemLp g 2 (volume.restrict U)) :
    scalarRms volume U g ≤ scalarRms volume U f + scalarRms volume U (fun x => f x - g x) := by
  have h := scalarRms_sub_le (f := f) (g := fun x => f x - g x) hf (hf.sub hg)
  have e : (fun x => f x - (f x - g x)) = g := by funext x; ring
  rwa [e] at h

/-- **The growth of an element of `A_k` close to `Ā_k`** (AKM 6592-6595): if `p ∈ Ā_k` and
`‖φ - p‖_{L̲²(B_s)} ≤ C s^{-δ} ‖p‖_{L̲²(B_s)}` for `s ≥ r₀`, with `C r₀^{-δ} ≤ ½`, then
`‖φ‖_{L̲²(B_s)} ≤ G (s/t)^k ‖φ‖_{L̲²(B_t)}` for `s ≥ t ≥ r₀`, by the growth (3.27) of `p`
(`scalarRms_poly_growth`). With `(i)_k` this is the growth of every element of `A_k`. -/
theorem scalarRms_growth_of_near_harmonicPoly (k : ℕ) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ (A : Mat d) (r₀ C₂ δ : ℝ), 0 < r₀ → 0 ≤ C₂ → 0 ≤ δ →
      C₂ * r₀ ^ (-δ) ≤ 1 / 2 → ∀ p ∈ harmonicPolys A k, ∀ φ : Vec d → ℝ,
      (∀ t : ℝ, 0 < t → MemLp φ 2 (volume.restrict (ball (0 : Vec d) t))) →
      (∀ s : ℝ, r₀ ≤ s → scalarRms volume (ball 0 s) (fun x => φ x - p x) ≤
        C₂ * s ^ (-δ) * scalarRms volume (ball 0 s) p) →
      ∀ t s : ℝ, r₀ ≤ t → t ≤ s →
        scalarRms volume (ball 0 s) φ ≤ G * (s / t) ^ k * scalarRms volume (ball 0 t) φ := by
  obtain ⟨C₂₇, hC₂₇, hgrow⟩ := scalarRms_poly_growth (d := d) k
  refine ⟨4 * C₂₇, by positivity, ?_⟩
  intro A r₀ C₂ δ hr₀ hC₂ hδ hs2' p hp φ hφ hφp t s ht hts
  have hrpow : ∀ x : ℝ, r₀ ≤ x → x ^ (-δ) ≤ r₀ ^ (-δ) := fun x hx =>
    Real.rpow_le_rpow_of_nonpos hr₀ hx (by linarith)
  have ht0 : 0 < t := lt_of_lt_of_le hr₀ ht
  have hs0 : 0 < s := lt_of_lt_of_le ht0 hts
  obtain ⟨⟨P, hP, hPe⟩, hph⟩ := hp
  have hpP : p = fun x => MvPolynomial.eval x P := funext hPe
  have hpt0 := scalarRms_nonneg (d := d) (ball 0 t) p
  have hps0 := scalarRms_nonneg (d := d) (ball 0 s) p
  -- `‖p‖_t ≤ 2 ‖φ‖_t`
  have h1 : scalarRms volume (ball 0 t) p ≤ 2 * scalarRms volume (ball 0 t) φ := by
    have h := scalarRms_le_add_of_sub (hφ t ht0) (hph t ht0).1
    have h' := hφp t ht
    have : C₂ * t ^ (-δ) ≤ 1 / 2 := (mul_le_mul_of_nonneg_left (hrpow t ht) hC₂).trans hs2'
    nlinarith
  -- `‖φ‖_s ≤ 2 ‖p‖_s`
  have h2 : scalarRms volume (ball 0 s) φ ≤ 2 * scalarRms volume (ball 0 s) p := by
    have h := scalarRms_le_add_of_sub (hph s hs0).1 (hφ s hs0)
    have e : (fun x => p x - φ x) = fun x => -1 * (φ x - p x) := by funext x; ring
    rw [e, scalarRms_const_mul, abs_neg, abs_one, one_mul] at h
    have h' := hφp s (ht.trans hts)
    have : C₂ * s ^ (-δ) ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left (hrpow s (ht.trans hts)) hC₂).trans hs2'
    nlinarith
  have h3 := hgrow P hP t s ht0 hts
  rw [← hpP] at h3
  have hst : 0 ≤ (s / t) ^ k := by positivity
  calc scalarRms volume (ball 0 s) φ ≤ 2 * scalarRms volume (ball 0 s) p := h2
    _ ≤ 2 * (C₂₇ * (s / t) ^ k * scalarRms volume (ball 0 t) p) := by linarith
    _ ≤ 2 * (C₂₇ * (s / t) ^ k * (2 * scalarRms volume (ball 0 t) φ)) := by
        gcongr
    _ = 4 * C₂₇ * (s / t) ^ k * scalarRms volume (ball 0 t) φ := by ring

/-- **One correction step of (3.48)**: from (3.50) and `(ii)_k`, with `r₀` large, a solution `v` in
`B_r`, `θ r ≥ r₀`, has `φ ∈ A_k` with `‖v - φ‖_{L̲²(B_{θr})} ≤ θ^{k+1-δ/2} ‖v‖_{L̲²(B_r)}`, and `φ`
grows like a polynomial of degree `k` above the scale `r₀`. -/
theorem exists_correction_step (k : ℕ) :
    ∃ Cg : ℝ, 0 ≤ Cg ∧ ∀ (a : CoefficientField d Λ) (A : Mat d) (r₀ θ δ C₅₀ C₂ : ℝ),
      0 < r₀ → 0 < θ → θ < 1 → 0 < δ → δ ≤ 1 → 0 ≤ C₂ →
      (∀ r : ℝ, r₀ ≤ r → ∀ v, IsSolutionBall a r v →
        harmonicFlatness A k v (θ * r) ≤
          1 / 4 * θ ^ ((k : ℝ) + 1 - δ / 2) * harmonicFlatness A k v r +
            C₅₀ * r ^ (-δ) * scalarRms volume (ball 0 r) v) →
      (∀ p ∈ harmonicPolys A k, ∃ φ ∈ solutionGrowthSpace a k, ∀ s : ℝ, r₀ ≤ s →
        scalarRms volume (ball 0 s) (fun x => φ x - p x) ≤
          C₂ * s ^ (-δ) * scalarRms volume (ball 0 s) p) →
      C₅₀ * r₀ ^ (-δ) ≤ 1 / 8 * θ ^ ((k : ℝ) + 1 - δ / 2) →
      C₂ * r₀ ^ (-δ) * (Real.sqrt ((1 / θ) ^ d) + 1) ≤ 1 / 2 * θ ^ ((k : ℝ) + 1 - δ / 2) →
      C₂ * r₀ ^ (-δ) ≤ 1 / 2 →
      ∀ r : ℝ, r₀ ≤ θ * r → ∀ v, IsSolutionBall a r v → ∃ φ,
        (φ ∈ solutionGrowthSpace a k ∧ ∀ t s : ℝ, r₀ ≤ t → t ≤ s →
          scalarRms volume (ball 0 s) φ ≤ Cg * (s / t) ^ k * scalarRms volume (ball 0 t) φ) ∧
        scalarRms volume (ball 0 (θ * r)) (fun x => v x - φ x) ≤
          θ ^ ((k : ℝ) + 1 - δ / 2) * scalarRms volume (ball 0 r) v := by
  obtain ⟨G, hG, hgood⟩ := scalarRms_growth_of_near_harmonicPoly (d := d) k
  refine ⟨G, hG, ?_⟩
  intro a A r₀ θ δ C₅₀ C₂ hr₀ hθ0 hθ1 hδ hδ1 hC₂ H50 Hii hs50 hs2 hs2' r hθr v hv
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = (k : ℝ) + 1 - δ / 2 := ⟨_, rfl⟩
  rw [← hβ] at H50 hs50 hs2 ⊢
  have hr : 0 < r := by
    by_contra h; push Not at h; nlinarith
  have hθr0 : 0 < θ * r := mul_pos hθ0 hr
  have hθrr : θ * r ≤ r := by nlinarith
  have hr₀r : r₀ ≤ r := hθr.trans hθrr
  have hθβ0 : 0 < θ ^ β := Real.rpow_pos_of_pos hθ0 β
  have hsq : 0 ≤ Real.sqrt ((1 / θ) ^ d) := Real.sqrt_nonneg _
  have hrpow : ∀ x : ℝ, r₀ ≤ x → x ^ (-δ) ≤ r₀ ^ (-δ) := fun x hx =>
    Real.rpow_le_rpow_of_nonpos hr₀ hx (by linarith)
  have hvθ : MemLp v 2 (volume.restrict (ball (0 : Vec d) (θ * r))) :=
    hv.1.mono_measure (Measure.restrict_mono (ball_zero_subset_ball_zero hθrr) le_rfl)
  have hvball : scalarRms volume (ball 0 (θ * r)) v ≤
      Real.sqrt ((1 / θ) ^ d) * scalarRms volume (ball 0 r) v := by
    have h := scalarRms_ball_le hθr0 hθrr hv.1
    rwa [show r / (θ * r) = 1 / θ by field_simp] at h
  have hv0 := scalarRms_nonneg (d := d) (ball 0 r) v
  rcases hv0.eq_or_lt with hv00 | hvpos
  · refine ⟨fun _ => 0, ⟨zero_mem_solutionGrowthSpace a k, fun t s _ _ => ?_⟩, ?_⟩
    · have e : ∀ ρ : ℝ, scalarRms volume (ball (0 : Vec d) ρ) (fun _ => (0 : ℝ)) = 0 := fun ρ => by
        unfold scalarRms; simp
      rw [e, e, mul_zero]
    · simp only [sub_zero]
      rw [← hv00] at hvball ⊢
      rw [mul_zero] at hvball ⊢
      exact hvball
  -- a near-minimizer in `Ā_k`
  have hflat : harmonicFlatness A k v (θ * r) ≤ 3 / 8 * θ ^ β * scalarRms volume (ball 0 r) v := by
    have h1 := harmonicFlatness_le v r (zero_mem_harmonicPolys A k)
    simp only [sub_zero] at h1
    have h2 : C₅₀ * r ^ (-δ) ≤ 1 / 8 * θ ^ β := by
      rcases le_or_gt 0 C₅₀ with hC | hC
      · exact (mul_le_mul_of_nonneg_left (hrpow r hr₀r) hC).trans hs50
      · have : C₅₀ * r ^ (-δ) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hC.le (Real.rpow_nonneg hr.le _)
        linarith
    have h3 := H50 r hr₀r v hv
    nlinarith [harmonicFlatness_nonneg A k v r]
  have : Nonempty (harmonicPolys A k) := ⟨⟨_, zero_mem_harmonicPolys A k⟩⟩
  have hlt : harmonicFlatness A k v (θ * r) < 1 / 2 * θ ^ β * scalarRms volume (ball 0 r) v := by
    have : 3 / 8 * θ ^ β * scalarRms volume (ball 0 r) v <
        1 / 2 * θ ^ β * scalarRms volume (ball 0 r) v := by
      have := mul_pos hθβ0 hvpos
      nlinarith
    linarith
  obtain ⟨⟨p, hp⟩, hpb⟩ := exists_lt_of_ciInf_lt hlt
  simp only at hpb
  obtain ⟨φ, hφ, hφp⟩ := Hii p hp
  refine ⟨φ, ⟨hφ, hgood A r₀ C₂ δ hr₀ hC₂ hδ.le hs2' p hp φ (fun t ht => (hφ.1 t ht).1) hφp⟩, ?_⟩
  have hpL2 := (hp.2 (θ * r) hθr0).1
  have hφL2 := (hφ.1 (θ * r) hθr0).1
  -- `‖p‖_{θr} ≤ (2^{d/2}θ^{-d/2} + ½θ^β) ‖v‖_r`
  have hpn : scalarRms volume (ball 0 (θ * r)) p ≤
      (Real.sqrt ((1 / θ) ^ d) + 1) * scalarRms volume (ball 0 r) v := by
    have h := scalarRms_le_add_of_sub hvθ hpL2
    have hθβ1 : θ ^ β ≤ 1 := Real.rpow_le_one hθ0.le hθ1.le (by
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      rw [hβ]; linarith)
    nlinarith
  have hsplit : scalarRms volume (ball 0 (θ * r)) (fun x => v x - φ x) ≤
      scalarRms volume (ball 0 (θ * r)) (fun x => v x - p x) +
        scalarRms volume (ball 0 (θ * r)) (fun x => φ x - p x) := by
    have e : (fun x => v x - φ x) = fun x => (v x - p x) - (φ x - p x) := by funext x; ring
    rw [e]
    exact scalarRms_sub_le (hvθ.sub hpL2) (hφL2.sub hpL2)
  have hφb := hφp (θ * r) hθr
  have hC₂r : C₂ * (θ * r) ^ (-δ) ≤ C₂ * r₀ ^ (-δ) :=
    mul_le_mul_of_nonneg_left (hrpow _ hθr) hC₂
  calc scalarRms volume (ball 0 (θ * r)) (fun x => v x - φ x)
      ≤ 1 / 2 * θ ^ β * scalarRms volume (ball 0 r) v +
          C₂ * r₀ ^ (-δ) * ((Real.sqrt ((1 / θ) ^ d) + 1) * scalarRms volume (ball 0 r) v) := by
        refine hsplit.trans (add_le_add hpb.le (hφb.trans ?_))
        exact mul_le_mul hC₂r hpn (scalarRms_nonneg _ _) (by positivity)
    _ ≤ 1 / 2 * θ ^ β * scalarRms volume (ball 0 r) v +
          1 / 2 * θ ^ β * scalarRms volume (ball 0 r) v := by
        rw [← mul_assoc]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hs2 hv0)
    _ = θ ^ β * scalarRms volume (ball 0 r) v := by ring

theorem pow_mul_rpow_le_rpow {θ T γ : ℝ} (hθ0 : 0 < θ) (hT0 : 0 ≤ T) (hγ0 : 0 < γ) (k i : ℕ)
    (hi : θ ^ i ≤ T) : (θ ^ k) ^ i * (θ ^ γ) ^ i ≤ T ^ ((k : ℝ) + γ) := by
  have e : (θ ^ k) ^ i * (θ ^ γ) ^ i = (θ ^ i) ^ k * (θ ^ i) ^ γ := by
    rw [← pow_mul, mul_comm k i, pow_mul, ← Real.rpow_natCast (θ ^ γ) i,
      ← Real.rpow_mul hθ0.le, ← Real.rpow_natCast θ i, ← Real.rpow_mul hθ0.le, mul_comm γ]
  rw [e, Real.rpow_add' hT0 (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) hγ0).ne',
    Real.rpow_natCast]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) hi k)
    (Real.rpow_le_rpow (by positivity) hi hγ0.le) (by positivity) (pow_nonneg hT0 k)

/-- The main term of (3.48): `‖u_j‖_{L̲²(B_r)} ≤ θ^{-d/2} (r/(θR))^{k+γ} U` for
`θ^{j+1} R < r ≤ θ^j R` and `‖u_j‖_{L̲²(B_{θ^j R})} ≤ (θ^k ρ)^j U`, `ρ = θ^γ`. -/
theorem scalarRms_main_term_le {θ R r γ U : ℝ} {k j : ℕ} (hθ0 : 0 < θ) (hR0 : 0 < R)
    (hr0 : 0 < r) (hγ0 : 0 < γ) (hU : 0 ≤ U) (hjspec : θ ^ (j + 1) * R < r) (hjup : r ≤ θ ^ j * R)
    {uj : Vec d → ℝ} (hmem : MemLp uj 2 (volume.restrict (ball (0 : Vec d) (θ ^ j * R))))
    (hb : scalarRms volume (ball 0 (θ ^ j * R)) uj ≤ (θ ^ k) ^ j * (θ ^ γ) ^ j * U) :
    scalarRms volume (ball 0 r) uj ≤
      Real.sqrt ((1 / θ) ^ d) * (r / (θ * R)) ^ ((k : ℝ) + γ) * U := by
  have hT0 : 0 ≤ r / (θ * R) := by positivity
  have hθjT : θ ^ j ≤ r / (θ * R) := by
    rw [le_div_iff₀ (by positivity)]
    rw [pow_succ] at hjspec
    nlinarith
  have h1 := scalarRms_ball_le hr0 hjup hmem
  have hratio : θ ^ j * R / r ≤ 1 / θ := by
    rw [div_le_div_iff₀ hr0 hθ0]
    rw [pow_succ] at hjspec
    nlinarith
  have h2 : Real.sqrt ((θ ^ j * R / r) ^ d) ≤ Real.sqrt ((1 / θ) ^ d) :=
    Real.sqrt_le_sqrt (pow_le_pow_left₀ (by positivity) hratio d)
  have hsq : 0 ≤ Real.sqrt ((1 / θ) ^ d) := Real.sqrt_nonneg _
  calc scalarRms volume (ball 0 r) uj
      ≤ Real.sqrt ((θ ^ j * R / r) ^ d) * scalarRms volume (ball 0 (θ ^ j * R)) uj := h1
    _ ≤ Real.sqrt ((1 / θ) ^ d) * ((θ ^ k) ^ j * (θ ^ γ) ^ j * U) :=
        mul_le_mul h2 hb (scalarRms_nonneg _ _) hsq
    _ ≤ Real.sqrt ((1 / θ) ^ d) * ((r / (θ * R)) ^ ((k : ℝ) + γ) * U) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (pow_mul_rpow_le_rpow hθ0 hT0 hγ0 k j hθjT) hU) hsq
    _ = _ := by ring


theorem const_mul_mem_solutionGrowthSpace {a : CoefficientField d Λ} {k : ℕ} {φ : Vec d → ℝ}
    (hφ : φ ∈ solutionGrowthSpace a k) (c : ℝ) :
    (fun x => c * φ x) ∈ solutionGrowthSpace a k := by
  refine ⟨fun R hR => (isSolutionBall_of_mem_solutionGrowthSpace hφ hR).const_mul c, ?_⟩
  have h := hφ.2.const_mul |c|
  rw [mul_zero] at h
  refine h.congr fun r => ?_
  rw [scalarRms_const_mul]
  ring

theorem sub_mem_solutionGrowthSpace {a : CoefficientField d Λ} {k : ℕ} {φ ψ : Vec d → ℝ}
    (hφ : φ ∈ solutionGrowthSpace a k) (hψ : ψ ∈ solutionGrowthSpace a k) :
    (fun x => φ x - ψ x) ∈ solutionGrowthSpace a k := by
  have e : (fun x => φ x - ψ x) = fun x => φ x + -1 * ψ x := by funext x; ring
  rw [e]
  exact add_mem_solutionGrowthSpace hφ (const_mul_mem_solutionGrowthSpace hψ (-1))

/-- **(3.73)**: under the assumptions of (3.48), for every `r ∈ [r₀, R]` some `φ ∈ A_k` has
`‖u - φ‖_{L̲²(B_r)} ≤ θ^{-d/2} θ^{-(k+1-δ/2)} (r/R)^{k+1-δ/2} ‖u‖_{L̲²(B_R)}` (AKM 6545-6583): the
sum of the corrections given by (3.50) and `(ii)_k` (`exists_correction_step`) along the radii
`θ^j R` down to `r` (the book: `θ^{-j} r₀` upward, a difference of form). -/
theorem estimate_3_73 (k : ℕ) {a : CoefficientField d Λ} {A : Mat d} {r₀ θ δ C₅₀ C₂ : ℝ}
    (hr₀ : 0 < r₀) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hC₂ : 0 ≤ C₂)
    (H50 : ∀ r : ℝ, r₀ ≤ r → ∀ v, IsSolutionBall a r v →
      harmonicFlatness A k v (θ * r) ≤
        1 / 4 * θ ^ ((k : ℝ) + 1 - δ / 2) * harmonicFlatness A k v r +
          C₅₀ * r ^ (-δ) * scalarRms volume (ball 0 r) v)
    (Hii : ∀ p ∈ harmonicPolys A k, ∃ φ ∈ solutionGrowthSpace a k, ∀ s : ℝ, r₀ ≤ s →
      scalarRms volume (ball 0 s) (fun x => φ x - p x) ≤
        C₂ * s ^ (-δ) * scalarRms volume (ball 0 s) p)
    (hs50 : C₅₀ * r₀ ^ (-δ) ≤ 1 / 8 * θ ^ ((k : ℝ) + 1 - δ / 2))
    (hs2 : C₂ * r₀ ^ (-δ) * (Real.sqrt ((1 / θ) ^ d) + 1) ≤ 1 / 2 * θ ^ ((k : ℝ) + 1 - δ / 2))
    (hs2' : C₂ * r₀ ^ (-δ) ≤ 1 / 2) {R : ℝ} (hR : r₀ ≤ R) {u : Vec d → ℝ}
    (hu : IsSolutionBall a R u) {r : ℝ} (hr₀r : r₀ ≤ r) (hrR : r ≤ R) :
    ∃ φ ∈ solutionGrowthSpace a k, scalarRms volume (ball 0 r) (fun x => u x - φ x) ≤
      Real.sqrt ((1 / θ) ^ d) * θ ^ (-((k : ℝ) + 1 - δ / 2)) * (r / R) ^ ((k : ℝ) + 1 - δ / 2) *
        scalarRms volume (ball 0 R) u := by
  obtain ⟨Cg, -, hstep⟩ := exists_correction_step (d := d) (Λ := Λ) k
  have hR0 : 0 < R := lt_of_lt_of_le hr₀ hR
  have hr0 : 0 < r := lt_of_lt_of_le hr₀ hr₀r
  have hstep' := hstep a A r₀ θ δ C₅₀ C₂ hr₀ hθ0 hθ1 hδ hδ1 hC₂ H50 Hii hs50 hs2 hs2'
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = 1 - δ / 2 := ⟨_, rfl⟩
  have hβγ : (k : ℝ) + 1 - δ / 2 = k + γ := by rw [hγ]; ring
  rw [hβγ] at hstep' ⊢
  have hγ0 : 0 < γ := by rw [hγ]; linarith
  have hq : θ ^ ((k : ℝ) + γ) = θ ^ k * θ ^ γ := by
    rw [Real.rpow_add hθ0, Real.rpow_natCast]
  have hexj : ∃ j : ℕ, θ ^ (j + 1) * R < r := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hr0 hR0) hθ1
    refine ⟨n, ?_⟩
    have : θ ^ (n + 1) ≤ θ ^ n := pow_le_pow_of_le_one hθ0.le hθ1.le (Nat.le_succ n)
    rw [lt_div_iff₀ hR0] at hn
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
  obtain ⟨Φ, hΦ, hb⟩ := exists_correction_iteration (a := a) (k := k)
    (fun φ => φ ∈ solutionGrowthSpace a k) (fun φ hφ => hφ) hθ0 hθ1.le hR0
    (Real.rpow_pos_of_pos hθ0 _).le hu j
    (fun m hm v hv => by
      have h := hstep' (θ ^ m * R)
        (by rw [← mul_assoc, ← pow_succ']; exact hr₀r.trans (hjmin m hm)) v hv
      rw [← mul_assoc, ← pow_succ'] at h
      obtain ⟨φ, hφ, hφb⟩ := h
      exact ⟨φ, hφ.1, hφb⟩)
  simp only [hq, mul_pow] at hb
  have hU := scalarRms_nonneg (d := d) (ball 0 R) u
  have hθle : θ ^ j * R ≤ R := by
    have : θ ^ j ≤ 1 := pow_le_one₀ hθ0.le hθ1.le
    nlinarith
  have hsolj : IsSolutionBall a (θ ^ j * R) (fun x => u x - ∑ m ∈ Finset.range j, Φ m x) :=
    (hu.mono hθle).sub (isSolutionBall_of_mem_solutionGrowthSpace
      (sum_mem_solutionGrowthSpace _ fun m hm => hΦ m (Finset.mem_range.1 hm)) (by positivity))
  refine ⟨fun x => ∑ m ∈ Finset.range j, Φ m x,
    sum_mem_solutionGrowthSpace _ fun m hm => hΦ m (Finset.mem_range.1 hm), ?_⟩
  have hmain := scalarRms_main_term_le (k := k) hθ0 hR0 hr0 hγ0 hU hjspec hjup hsolj.1
    (hb j le_rfl)
  have hTβ : (r / (θ * R)) ^ ((k : ℝ) + γ) =
      θ ^ (-((k : ℝ) + γ)) * (r / R) ^ ((k : ℝ) + γ) := by
    rw [show r / (θ * R) = (r / R) / θ by field_simp, Real.div_rpow (by positivity) hθ0.le,
      Real.rpow_neg hθ0.le]
    ring
  rw [hTβ] at hmain
  exact hmain.trans_eq (by ring)

/-- `(s/ρ)^k (ρ/R)^{k+γ} = (ρ/s)^γ (s/R)^{k+γ}`. -/
theorem div_pow_mul_div_rpow {ρ s R γ : ℝ} (k : ℕ) (hρ : 0 < ρ) (hs : 0 < s) (hR : 0 < R) :
    (s / ρ) ^ k * (ρ / R) ^ ((k : ℝ) + γ) = (ρ / s) ^ γ * (s / R) ^ ((k : ℝ) + γ) := by
  have e1 : ρ / R = (ρ / s) * (s / R) := by field_simp
  have hx : 0 < ρ / s := div_pos hρ hs
  rw [e1, Real.mul_rpow hx.le (div_pos hs hR).le, Real.rpow_add hx, Real.rpow_natCast,
    show s / ρ = (ρ / s)⁻¹ by rw [inv_div], inv_pow]
  have : (ρ / s) ^ k ≠ 0 := pow_ne_zero _ hx.ne'
  field_simp

/-- `4/3 ≤ 2^γ` for `γ ≥ 1/2`. -/
theorem four_thirds_le_two_rpow {γ : ℝ} (hγ : 1 / 2 ≤ γ) : 4 / 3 ≤ (2 : ℝ) ^ γ := by
  have h1 : (4 / 3 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  rw [Real.sqrt_eq_rpow] at h1
  exact h1.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hγ)

section Dyadic

variable {a : CoefficientField d Λ} {k : ℕ} {r₀ R K G γ U : ℝ} {u : Vec d → ℝ}
  {φ : ℝ → Vec d → ℝ}

/-- One dyadic step of the end of the proof of (3.48) (AKM 6587-6590): if `φ_r` satisfies (3.73)
on `B_r` for `r ∈ [r₀, R]`, then `‖φ_{2ρ} - φ_ρ‖_{L̲²(B_ρ)} ≤ K (1 + 2^{d/2} 2^{k+1}) (ρ/R)^{k+γ} U`
for `ρ ≥ r₀`, `2ρ ≤ R`. -/
theorem scalarRms_dyadic_step (hR : 0 < R) (hK : 0 ≤ K) (hγ1 : γ ≤ 1) (hU : 0 ≤ U)
    (hu : IsSolutionBall a R u) (hφ : ∀ r, φ r ∈ solutionGrowthSpace a k)
    (h73 : ∀ r, r₀ ≤ r → r ≤ R → scalarRms volume (ball 0 r) (fun x => u x - φ r x) ≤
      K * (r / R) ^ ((k : ℝ) + γ) * U)
    {ρ : ℝ} (hr₀ : 0 < r₀) (hρ : r₀ ≤ ρ) (h2ρ : 2 * ρ ≤ R) :
    scalarRms volume (ball 0 ρ) (fun x => φ (2 * ρ) x - φ ρ x) ≤
      K * (1 + Real.sqrt (2 ^ d) * 2 ^ (k + 1)) * (ρ / R) ^ ((k : ℝ) + γ) * U := by
  have hρ0 : 0 < ρ := lt_of_lt_of_le hr₀ hρ
  have hρ2 : ρ ≤ 2 * ρ := by linarith
  have hmu : ∀ t, 0 < t → t ≤ R → MemLp u 2 (volume.restrict (ball (0 : Vec d) t)) :=
    fun t _ htR => hu.1.mono_measure (Measure.restrict_mono (ball_zero_subset_ball_zero htR) le_rfl)
  have hmφ : ∀ r t, 0 < t → MemLp (φ r) 2 (volume.restrict (ball (0 : Vec d) t)) :=
    fun r t ht => ((hφ r).1 t ht).1
  have e : (fun x => φ (2 * ρ) x - φ ρ x) =
      fun x => (u x - φ ρ x) - (u x - φ (2 * ρ) x) := by funext x; ring
  rw [e]
  have h1 := scalarRms_sub_le (f := fun x => u x - φ ρ x) (g := fun x => u x - φ (2 * ρ) x)
    ((hmu ρ hρ0 (hρ2.trans h2ρ)).sub (hmφ ρ ρ hρ0))
    ((hmu ρ hρ0 (hρ2.trans h2ρ)).sub (hmφ (2 * ρ) ρ hρ0))
  have h2 := scalarRms_ball_le (f := fun x => u x - φ (2 * ρ) x) hρ0 hρ2
    ((hmu _ (by linarith) h2ρ).sub (hmφ (2 * ρ) _ (by linarith)))
  rw [show 2 * ρ / ρ = 2 by field_simp] at h2
  have h3 := h73 (2 * ρ) (hρ.trans hρ2) h2ρ
  have h4 := h73 ρ hρ (hρ2.trans h2ρ)
  have hx : 0 ≤ ρ / R := by positivity
  have h5 : (2 * ρ / R) ^ ((k : ℝ) + γ) ≤ 2 ^ (k + 1) * (ρ / R) ^ ((k : ℝ) + γ) := by
    rw [mul_div_assoc, Real.mul_rpow (by norm_num) hx]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num)
      (show (k : ℝ) + γ ≤ ((k + 1 : ℕ) : ℝ) by push_cast; linarith)
    rwa [Real.rpow_natCast] at this
  have hsq : 0 ≤ Real.sqrt (2 ^ d) := Real.sqrt_nonneg _
  have hX : 0 ≤ (ρ / R) ^ ((k : ℝ) + γ) := by positivity
  calc _ ≤ _ := h1
    _ ≤ K * (ρ / R) ^ ((k : ℝ) + γ) * U +
          Real.sqrt (2 ^ d) * (K * (2 ^ (k + 1) * (ρ / R) ^ ((k : ℝ) + γ)) * U) := by
        refine add_le_add h4 (h2.trans (mul_le_mul_of_nonneg_left (h3.trans ?_) hsq))
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5 hK) hU
    _ = _ := by ring

/-- The dyadic sum of the end of the proof of (3.48) (AKM 6591-6605): with the growth of the
elements of `A_k` from `(i)_k`, `‖φ_{2^n r₀} - φ_{r₀}‖_{L̲²(B_s)} ≤
3 G K (1 + 2^{d/2} 2^{k+1}) (2^n r₀/s)^γ (s/R)^{k+γ} U` for `2^n r₀ ≤ s ≤ R`. -/
theorem scalarRms_dyadic_sum (hR : 0 < R) (hK : 0 ≤ K) (hG : 0 ≤ G) (hγ0 : 1 / 2 ≤ γ)
    (hγ1 : γ ≤ 1) (hU : 0 ≤ U) (hu : IsSolutionBall a R u)
    (hφ : ∀ r, φ r ∈ solutionGrowthSpace a k)
    (h73 : ∀ r, r₀ ≤ r → r ≤ R → scalarRms volume (ball 0 r) (fun x => u x - φ r x) ≤
      K * (r / R) ^ ((k : ℝ) + γ) * U)
    (hgrow : ∀ ψ ∈ solutionGrowthSpace a k, ∀ t s : ℝ, r₀ ≤ t → t ≤ s →
      scalarRms volume (ball 0 s) ψ ≤ G * (s / t) ^ k * scalarRms volume (ball 0 t) ψ)
    (hr₀ : 0 < r₀) {s : ℝ} (hsR : s ≤ R) :
    ∀ n : ℕ, 2 ^ n * r₀ ≤ s →
      scalarRms volume (ball 0 s) (fun x => φ (2 ^ n * r₀) x - φ r₀ x) ≤
        3 * (G * (K * (1 + Real.sqrt (2 ^ d) * 2 ^ (k + 1)))) * (2 ^ n * r₀ / s) ^ γ *
          (s / R) ^ ((k : ℝ) + γ) * U := by
  have hmφ : ∀ r t, 0 < t → MemLp (φ r) 2 (volume.restrict (ball (0 : Vec d) t)) :=
    fun r t ht => ((hφ r).1 t ht).1
  have hA : 0 ≤ K * (1 + Real.sqrt (2 ^ d) * 2 ^ (k + 1)) := by positivity
  intro n
  induction n with
  | zero =>
    intro h0
    have hs0 : 0 < s := lt_of_lt_of_le (by positivity) h0
    have e : (fun x => φ (2 ^ 0 * r₀) x - φ r₀ x) = fun x => (0 : ℝ) * φ r₀ x := by
      funext x; simp
    rw [e, scalarRms_const_mul, abs_zero, zero_mul]
    positivity
  | succ n ih =>
    intro hns
    obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = 2 ^ n * r₀ := ⟨_, rfl⟩
    have h2n : (2 : ℝ) ^ (n + 1) * r₀ = 2 * ρ := by rw [hρ, pow_succ]; ring
    rw [h2n] at hns ⊢
    rw [← hρ] at ih
    have hρ0 : 0 < ρ := by rw [hρ]; positivity
    have hr₀ρ : r₀ ≤ ρ := by
      rw [hρ]; exact le_mul_of_one_le_left hr₀.le (one_le_pow₀ (by norm_num))
    have hs0 : 0 < s := by linarith
    have hρs : ρ ≤ s := by linarith
    have ih' := ih hρs
    have e : (fun x => φ (2 * ρ) x - φ r₀ x) =
        fun x => (φ (2 * ρ) x - φ ρ x) + (φ ρ x - φ r₀ x) := by funext x; ring
    rw [e]
    have h1 := scalarRms_add_le (f := fun x => φ (2 * ρ) x - φ ρ x)
      (g := fun x => φ ρ x - φ r₀ x) ((hmφ _ s hs0).sub (hmφ ρ s hs0))
      ((hmφ ρ s hs0).sub (hmφ r₀ s hs0))
    have h2 := hgrow _ (sub_mem_solutionGrowthSpace (hφ (2 * ρ)) (hφ ρ)) ρ s hr₀ρ hρs
    have h3 := scalarRms_dyadic_step hR hK hγ1 hU hu hφ h73 hr₀ hr₀ρ (hns.trans hsR)
    have hid := div_pow_mul_div_rpow (γ := γ) k hρ0 hs0 hR
    have h43 := four_thirds_le_two_rpow hγ0
    have h2x : (2 * ρ / s) ^ γ = 2 ^ γ * (ρ / s) ^ γ := by
      rw [mul_div_assoc, Real.mul_rpow (by norm_num) (by positivity)]
    rw [h2x]
    have hxγ : 0 ≤ (ρ / s) ^ γ := by positivity
    have hy : 0 ≤ (s / R) ^ ((k : ℝ) + γ) := by positivity
    have hstep : scalarRms volume (ball 0 s) (fun x => φ (2 * ρ) x - φ ρ x) ≤
        G * (K * (1 + Real.sqrt (2 ^ d) * 2 ^ (k + 1))) * (ρ / s) ^ γ *
          (s / R) ^ ((k : ℝ) + γ) * U := by
      calc _ ≤ _ := h2
        _ ≤ G * (s / ρ) ^ k * (K * (1 + Real.sqrt (2 ^ d) * 2 ^ (k + 1)) *
              (ρ / R) ^ ((k : ℝ) + γ) * U) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = G * (K * (1 + Real.sqrt (2 ^ d) * 2 ^ (k + 1))) *
              ((s / ρ) ^ k * (ρ / R) ^ ((k : ℝ) + γ)) * U := by ring
        _ = _ := by rw [hid]; ring
    have hP : 0 ≤ G * (K * (1 + Real.sqrt (2 ^ d) * 2 ^ (k + 1))) * (ρ / s) ^ γ *
        (s / R) ^ ((k : ℝ) + γ) * U := by positivity
    calc _ ≤ _ := h1
      _ ≤ G * (K * (1 + Real.sqrt (2 ^ d) * 2 ^ (k + 1))) * (ρ / s) ^ γ *
            (s / R) ^ ((k : ℝ) + γ) * U +
          3 * (G * (K * (1 + Real.sqrt (2 ^ d) * 2 ^ (k + 1)))) * (ρ / s) ^ γ *
            (s / R) ^ ((k : ℝ) + γ) * U := add_le_add hstep ih'
      _ = 4 * (G * (K * (1 + Real.sqrt (2 ^ d) * 2 ^ (k + 1))) * (ρ / s) ^ γ *
            (s / R) ^ ((k : ℝ) + γ) * U) := by ring
      _ ≤ 3 * 2 ^ γ * (G * (K * (1 + Real.sqrt (2 ^ d) * 2 ^ (k + 1))) * (ρ / s) ^ γ *
            (s / R) ^ ((k : ℝ) + γ) * U) := mul_le_mul_of_nonneg_right (by linarith) hP
      _ = _ := by ring

/-- **The end of the proof of (3.48)** (AKM 6584-6618): if `φ_r ∈ A_k` satisfies (3.73) on `B_r`
for every `r ∈ [r₀, R]` and every element of `A_k` grows like `(s/t)^k` above `r₀` (from `(i)_k`),
then `φ := φ_{r₀}` satisfies `‖u - φ‖_{L̲²(B_r)} ≤ K M (r/R)^{k+γ} U` for every `r ∈ [r₀, R]`.
Filled gap (the book sums over dyadic radii only): a radius `r` between `ρ = 2^n r₀` and `2ρ` is
compared with `ρ` by the growth, `‖φ_r - φ_ρ‖_{L̲²(B_r)} ≤ G 2^k ‖φ_r - φ_ρ‖_{L̲²(B_ρ)}`. -/
theorem scalarRms_sub_fixed_le (hR₀ : r₀ ≤ R) (hK : 0 ≤ K) (hG : 0 ≤ G) (hγ0 : 1 / 2 ≤ γ)
    (hγ1 : γ ≤ 1) (hU : 0 ≤ U) (hu : IsSolutionBall a R u)
    (hφ : ∀ r, φ r ∈ solutionGrowthSpace a k)
    (h73 : ∀ r, r₀ ≤ r → r ≤ R → scalarRms volume (ball 0 r) (fun x => u x - φ r x) ≤
      K * (r / R) ^ ((k : ℝ) + γ) * U)
    (hgrow : ∀ ψ ∈ solutionGrowthSpace a k, ∀ t s : ℝ, r₀ ≤ t → t ≤ s →
      scalarRms volume (ball 0 s) ψ ≤ G * (s / t) ^ k * scalarRms volume (ball 0 t) ψ)
    (hr₀ : 0 < r₀) {r : ℝ} (hr : r₀ ≤ r) (hrR : r ≤ R) :
    scalarRms volume (ball 0 r) (fun x => u x - φ r₀ x) ≤
      K * (1 + G * 2 ^ k * (Real.sqrt (2 ^ d) + 1) +
        3 * G * (1 + Real.sqrt (2 ^ d) * 2 ^ (k + 1))) * (r / R) ^ ((k : ℝ) + γ) * U := by
  have hR : 0 < R := lt_of_lt_of_le hr₀ hR₀
  have hr0 : 0 < r := lt_of_lt_of_le hr₀ hr
  have hmu : MemLp u 2 (volume.restrict (ball (0 : Vec d) r)) :=
    hu.1.mono_measure (Measure.restrict_mono (ball_zero_subset_ball_zero hrR) le_rfl)
  have hmφ : ∀ r' t, 0 < t → MemLp (φ r') 2 (volume.restrict (ball (0 : Vec d) t)) :=
    fun r' t ht => ((hφ r').1 t ht).1
  -- the dyadic radius `ρ = 2^n r₀ ≤ r < 2ρ`
  have hex : ∃ n : ℕ, r < 2 ^ (n + 1) * r₀ := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (r / r₀) (by norm_num : (1 : ℝ) < 2)
    refine ⟨n, ?_⟩
    rw [div_lt_iff₀ hr₀] at hn
    have : (2 : ℝ) ^ n ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)
    nlinarith
  classical
  obtain ⟨n, hn⟩ : ∃ n, n = Nat.find hex := ⟨_, rfl⟩
  have hnspec : r < 2 ^ (n + 1) * r₀ := by rw [hn]; exact Nat.find_spec hex
  have hnlow : 2 ^ n * r₀ ≤ r := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · rw [h0, pow_zero, one_mul]; exact hr
    · have h := Nat.find_min hex (show n - 1 < Nat.find hex by rw [← hn]; omega)
      rw [not_lt, show n - 1 + 1 = n by omega] at h
      exact h
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = 2 ^ n * r₀ := ⟨_, rfl⟩
  rw [← hρ] at hnlow
  have hr2ρ : r ≤ 2 * ρ := by rw [hρ, ← mul_assoc, ← pow_succ']; exact hnspec.le
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hr₀ρ : r₀ ≤ ρ := by
    rw [hρ]; exact le_mul_of_one_le_left hr₀.le (one_le_pow₀ (by norm_num))
  have hρR : ρ ≤ R := hnlow.trans hrR
  have hsq : 0 ≤ Real.sqrt (2 ^ d) := Real.sqrt_nonneg _
  have hy : 0 ≤ (r / R) ^ ((k : ℝ) + γ) := by positivity
  have hyρ : (ρ / R) ^ ((k : ℝ) + γ) ≤ (r / R) ^ ((k : ℝ) + γ) :=
    Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hnlow hR.le) (by positivity)
  -- `u - φ_{r₀} = (u - φ_r) + (φ_r - φ_ρ) + (φ_ρ - φ_{r₀})`
  have e : (fun x => u x - φ r₀ x) =
      fun x => ((u x - φ r x) + (φ r x - φ ρ x)) + (φ ρ x - φ r₀ x) := by funext x; ring
  rw [e]
  have hT1 := h73 r hr hrR
  -- the comparison of `φ_r` and `φ_ρ`
  have hT2 : scalarRms volume (ball 0 r) (fun x => φ r x - φ ρ x) ≤
      G * 2 ^ k * (K * (Real.sqrt (2 ^ d) + 1)) * (r / R) ^ ((k : ℝ) + γ) * U := by
    have hg := hgrow _ (sub_mem_solutionGrowthSpace (hφ r) (hφ ρ)) ρ r hr₀ρ hnlow
    have hrρ : (r / ρ) ^ k ≤ 2 ^ k :=
      pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hρ0).2 (by linarith)) k
    have e2 : (fun x => φ r x - φ ρ x) = fun x => (u x - φ ρ x) - (u x - φ r x) := by
      funext x; ring
    have hmuρ : MemLp u 2 (volume.restrict (ball (0 : Vec d) ρ)) :=
      hu.1.mono_measure (Measure.restrict_mono (ball_zero_subset_ball_zero hρR) le_rfl)
    have hb1 : scalarRms volume (ball 0 ρ) (fun x => φ r x - φ ρ x) ≤
        scalarRms volume (ball 0 ρ) (fun x => u x - φ ρ x) +
          scalarRms volume (ball 0 ρ) (fun x => u x - φ r x) := by
      rw [e2]
      exact scalarRms_sub_le (f := fun x => u x - φ ρ x) (g := fun x => u x - φ r x)
        (hmuρ.sub (hmφ ρ ρ hρ0)) (hmuρ.sub (hmφ r ρ hρ0))
    have hb2 := scalarRms_ball_le hρ0 hnlow (hmu.sub (hmφ r r hr0))
    have hsq2 : Real.sqrt ((r / ρ) ^ d) ≤ Real.sqrt (2 ^ d) :=
      Real.sqrt_le_sqrt (pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hρ0).2 (by linarith)) d)
    have hbρ : scalarRms volume (ball 0 ρ) (fun x => φ r x - φ ρ x) ≤
        K * (Real.sqrt (2 ^ d) + 1) * (r / R) ^ ((k : ℝ) + γ) * U := by
      have h4 := h73 ρ hr₀ρ hρR
      calc _ ≤ _ := hb1
        _ ≤ K * (r / R) ^ ((k : ℝ) + γ) * U +
              Real.sqrt (2 ^ d) * (K * (r / R) ^ ((k : ℝ) + γ) * U) := by
            refine add_le_add (h4.trans ?_) (hb2.trans ?_)
            · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hyρ hK) hU
            · exact mul_le_mul hsq2 hT1 (scalarRms_nonneg _ _) hsq
        _ = _ := by ring
    calc _ ≤ _ := hg
      _ ≤ G * 2 ^ k * (K * (Real.sqrt (2 ^ d) + 1) * (r / R) ^ ((k : ℝ) + γ) * U) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hrρ hG) hbρ (scalarRms_nonneg _ _)
            (by positivity)
      _ = _ := by ring
  -- the dyadic sum from `r₀` to `ρ`, on `B_r`
  have hT3 : scalarRms volume (ball 0 r) (fun x => φ ρ x - φ r₀ x) ≤
      3 * (G * (K * (1 + Real.sqrt (2 ^ d) * 2 ^ (k + 1)))) * (r / R) ^ ((k : ℝ) + γ) * U := by
    have h := scalarRms_dyadic_sum hR hK hG hγ0 hγ1 hU hu hφ h73 hgrow hr₀ hrR n
      (by rw [← hρ]; exact hnlow)
    rw [← hρ] at h
    have hx1 : (ρ / r) ^ γ ≤ 1 :=
      Real.rpow_le_one (by positivity) ((div_le_one hr0).2 hnlow) (by linarith)
    refine h.trans ?_
    have : 0 ≤ 3 * (G * (K * (1 + Real.sqrt (2 ^ d) * 2 ^ (k + 1)))) := by positivity
    calc 3 * (G * (K * (1 + Real.sqrt (2 ^ d) * 2 ^ (k + 1)))) * (ρ / r) ^ γ *
          (r / R) ^ ((k : ℝ) + γ) * U
        ≤ 3 * (G * (K * (1 + Real.sqrt (2 ^ d) * 2 ^ (k + 1)))) * 1 *
          (r / R) ^ ((k : ℝ) + γ) * U := by gcongr
      _ = _ := by ring
  have hm1 : MemLp (fun x => u x - φ r x) 2 (volume.restrict (ball (0 : Vec d) r)) :=
    hmu.sub (hmφ r r hr0)
  have hm2 : MemLp (fun x => φ r x - φ ρ x) 2 (volume.restrict (ball (0 : Vec d) r)) :=
    (hmφ r r hr0).sub (hmφ ρ r hr0)
  have hm3 : MemLp (fun x => φ ρ x - φ r₀ x) 2 (volume.restrict (ball (0 : Vec d) r)) :=
    (hmφ ρ r hr0).sub (hmφ r₀ r hr0)
  calc _ ≤ _ := scalarRms_add_le (hm1.add hm2) hm3
    _ ≤ (scalarRms volume (ball 0 r) (fun x => u x - φ r x) +
          scalarRms volume (ball 0 r) (fun x => φ r x - φ ρ x)) +
        scalarRms volume (ball 0 r) (fun x => φ ρ x - φ r₀ x) :=
        add_le_add (scalarRms_add_le hm1 hm2) le_rfl
    _ ≤ (K * (r / R) ^ ((k : ℝ) + γ) * U +
          G * 2 ^ k * (K * (Real.sqrt (2 ^ d) + 1)) * (r / R) ^ ((k : ℝ) + γ) * U) +
        3 * (G * (K * (1 + Real.sqrt (2 ^ d) * 2 ^ (k + 1)))) * (r / R) ^ ((k : ℝ) + γ) * U :=
        add_le_add (add_le_add hT1 hT2) hT3
    _ = _ := by ring

end Dyadic

/-- **The implication (3.48)**, deterministic form: for one coefficient field `a`, `(i)_k` and
`(ii)_k` above the scale `r₀`, with (3.50) above `r₀` and `r₀` large, give `(iii')_k`: every
solution `u` in `B_R`, `R ≥ r₀`, has some `φ ∈ A_k` with
`‖u - φ‖_{L̲²(B_r)} ≤ C (r/R)^{k+1-δ/2} ‖u‖_{L̲²(B_R)}` for every `r ∈ [r₀, R]`, with
`C(θ, δ, k, d)`.
The proof is the book's (AKM 6545-6618): (3.73) at every radius (`estimate_3_73`), the growth of
every element of `A_k` by `(i)_k` and (3.27) (`scalarRms_growth_of_near_harmonicPoly`), the sum
over dyadic radii and `φ := φ_{r₀}` (`scalarRms_sub_fixed_le`). Reading: the exponent `k + α` of
the summed display (AKM 6611) is `k + 1 - δ/2`. -/
theorem implication_348 (k : ℕ) :
    ∃ Cg : ℝ, 0 ≤ Cg ∧ ∀ (a : CoefficientField d Λ) (A : Mat d) (r₀ θ δ C₅₀ C₁ C₂ : ℝ),
      0 < r₀ → 0 < θ → θ < 1 → 0 < δ → δ ≤ 1 → 0 ≤ C₁ → 0 ≤ C₂ →
      (∀ r : ℝ, r₀ ≤ r → ∀ v, IsSolutionBall a r v →
        harmonicFlatness A k v (θ * r) ≤
          1 / 4 * θ ^ ((k : ℝ) + 1 - δ / 2) * harmonicFlatness A k v r +
            C₅₀ * r ^ (-δ) * scalarRms volume (ball 0 r) v) →
      (∀ φ ∈ solutionGrowthSpace a k, ∃ p ∈ harmonicPolys A k, ∀ s : ℝ, r₀ ≤ s →
        scalarRms volume (ball 0 s) (fun x => φ x - p x) ≤
          C₁ * s ^ (-δ) * scalarRms volume (ball 0 s) p) →
      (∀ p ∈ harmonicPolys A k, ∃ φ ∈ solutionGrowthSpace a k, ∀ s : ℝ, r₀ ≤ s →
        scalarRms volume (ball 0 s) (fun x => φ x - p x) ≤
          C₂ * s ^ (-δ) * scalarRms volume (ball 0 s) p) →
      C₅₀ * r₀ ^ (-δ) ≤ 1 / 8 * θ ^ ((k : ℝ) + 1 - δ / 2) →
      C₂ * r₀ ^ (-δ) * (Real.sqrt ((1 / θ) ^ d) + 1) ≤ 1 / 2 * θ ^ ((k : ℝ) + 1 - δ / 2) →
      C₂ * r₀ ^ (-δ) ≤ 1 / 2 → C₁ * r₀ ^ (-δ) ≤ 1 / 2 →
      ∀ R : ℝ, r₀ ≤ R → ∀ u, IsSolutionBall a R u → ∃ φ ∈ solutionGrowthSpace a k,
        ∀ r : ℝ, r₀ ≤ r → r ≤ R →
          scalarRms volume (ball 0 r) (fun x => u x - φ x) ≤
            (Real.sqrt ((1 / θ) ^ d) + Cg * (Real.sqrt ((1 / θ) ^ d) + 1) /
              (1 - θ ^ (1 - δ / 2))) * θ ^ (-((k : ℝ) + 1 - δ / 2)) *
              (r / R) ^ ((k : ℝ) + 1 - δ / 2) * scalarRms volume (ball 0 R) u := by
  obtain ⟨G, hG, hgrowth⟩ := scalarRms_growth_of_near_harmonicPoly (d := d) k
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 1 + G * 2 ^ k * (Real.sqrt (2 ^ d) + 1) +
      3 * G * (1 + Real.sqrt (2 ^ d) * 2 ^ (k + 1)) := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  refine ⟨M, hM0, ?_⟩
  intro a A r₀ θ δ C₅₀ C₁ C₂ hr₀ hθ0 hθ1 hδ hδ1 hC₁ hC₂ H50 Hi Hii hs50 hs2 hs2' hs1 R hR u hu
  -- (3.73) at every radius `r ∈ [r₀, R]`: the elements `φ_r`
  have h73 : ∀ r : ℝ, ∃ φ ∈ solutionGrowthSpace a k, r₀ ≤ r → r ≤ R →
      scalarRms volume (ball 0 r) (fun x => u x - φ x) ≤
        Real.sqrt ((1 / θ) ^ d) * θ ^ (-((k : ℝ) + 1 - δ / 2)) *
          (r / R) ^ ((k : ℝ) + 1 - δ / 2) * scalarRms volume (ball 0 R) u := fun r => by
    by_cases h : r₀ ≤ r ∧ r ≤ R
    · obtain ⟨φ, hφ, hb⟩ :=
        estimate_3_73 k hr₀ hθ0 hθ1 hδ hδ1 hC₂ H50 Hii hs50 hs2 hs2' hR hu h.1 h.2
      exact ⟨φ, hφ, fun _ _ => hb⟩
    · exact ⟨_, zero_mem_solutionGrowthSpace a k, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose φ hφ hφb using h73
  -- the growth of every element of `A_k`, from `(i)_k` and (3.27)
  have hgrow : ∀ ψ ∈ solutionGrowthSpace a k, ∀ t s : ℝ, r₀ ≤ t → t ≤ s →
      scalarRms volume (ball 0 s) ψ ≤ G * (s / t) ^ k * scalarRms volume (ball 0 t) ψ :=
    fun ψ hψ => by
      obtain ⟨p, hp, hpb⟩ := Hi ψ hψ
      exact hgrowth A r₀ C₁ δ hr₀ hC₁ hδ.le hs1 p hp ψ (fun t ht => (hψ.1 t ht).1) hpb
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = 1 - δ / 2 := ⟨_, rfl⟩
  have hβγ : (k : ℝ) + 1 - δ / 2 = k + γ := by rw [hγ]; ring
  rw [hβγ] at hφb ⊢
  rw [← hγ]
  have hsq : 0 ≤ Real.sqrt ((1 / θ) ^ d) := Real.sqrt_nonneg _
  have hK : 0 ≤ Real.sqrt ((1 / θ) ^ d) * θ ^ (-((k : ℝ) + γ)) := by positivity
  refine ⟨φ r₀, hφ r₀, fun r hr hrR => ?_⟩
  have h := scalarRms_sub_fixed_le hR hK hG (by rw [hγ]; linarith) (by rw [hγ]; linarith)
    (scalarRms_nonneg _ _) hu hφ hφb hgrow hr₀ hr hrR
  rw [← hM] at h
  refine h.trans ?_
  have hρ1 : θ ^ γ < 1 := Real.rpow_lt_one hθ0.le hθ1 (by rw [hγ]; linarith)
  have hρ0 : 0 < θ ^ γ := Real.rpow_pos_of_pos hθ0 _
  have hcmp : Real.sqrt ((1 / θ) ^ d) * M ≤
      Real.sqrt ((1 / θ) ^ d) + M * (Real.sqrt ((1 / θ) ^ d) + 1) / (1 - θ ^ γ) := by
    have h1 : M * (Real.sqrt ((1 / θ) ^ d) + 1) ≤
        M * (Real.sqrt ((1 / θ) ^ d) + 1) / (1 - θ ^ γ) :=
      le_div_self (by positivity) (by linarith) (by linarith)
    nlinarith
  have hX : 0 ≤ θ ^ (-((k : ℝ) + γ)) * (r / R) ^ ((k : ℝ) + γ) *
      scalarRms volume (ball 0 R) u := by
    have := scalarRms_nonneg (d := d) (ball 0 R) u
    have : 0 ≤ (r / R) ^ ((k : ℝ) + γ) := by
      have : 0 < R := lt_of_lt_of_le hr₀ hR
      have : 0 < r := lt_of_lt_of_le hr₀ hr
      positivity
    positivity
  calc Real.sqrt ((1 / θ) ^ d) * θ ^ (-((k : ℝ) + γ)) * M * (r / R) ^ ((k : ℝ) + γ) *
        scalarRms volume (ball 0 R) u
      = (Real.sqrt ((1 / θ) ^ d) * M) * (θ ^ (-((k : ℝ) + γ)) * (r / R) ^ ((k : ℝ) + γ) *
          scalarRms volume (ball 0 R) u) := by ring
    _ ≤ (Real.sqrt ((1 / θ) ^ d) + M * (Real.sqrt ((1 / θ) ^ d) + 1) / (1 - θ ^ γ)) *
          (θ ^ (-((k : ℝ) + γ)) * (r / R) ^ ((k : ℝ) + γ) * scalarRms volume (ball 0 R) u) :=
        mul_le_mul_of_nonneg_right hcmp hX
    _ = _ := by ring

end QSH
