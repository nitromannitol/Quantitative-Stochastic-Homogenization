import QuantitativeStochasticHomogenization.Ch03.Sec03.Equation37

/-!
# (3.27) in the book's setting, by the printed proof

Armstrong–Kuusi–Mourrat, Section 3.2, (3.25)–(3.27), AKM 5585-5616: for `ā` symmetric with
`Id ⩽ ā ⩽ Λ Id`, `p ∈ Ā_k`, a centre `y` and `r > 0`,
`‖p‖_{L̲²(B_r(y))} ⩽ ∑_{m ⩽ k} ‖(π_{m,y} − π_{m−1,y}) p‖_{L̲²(B_r(y))} ⩽ C_k ‖p‖_{L̲²(B_r(y))}`
with `C_k = C(k, d, Λ)`.

The proof is the printed one: the first inequality is the triangle inequality for the Taylor
expansion `p = ∑_{m ⩽ k} (π_{m,y} − π_{m−1,y}) p` (exact, `p` a polynomial of degree at most `k`);
the second is the sum over `m ⩽ k` of
`‖(π_{m,y} − π_{m−1,y}) p‖_{L̲²(B_r(y))} ⩽ r^m |∇^m p(y)| ⩽ C_m ‖p‖_{L̲²(B_r(y))}`
(`scalarRms_taylorPart_le`, and (3.7) at the centre `y` of `B_r(y)`, `pow_mul_frob_le`).
-/

open MeasureTheory Filter Set Topology

noncomputable section

namespace QSH

variable {d : ℕ}

namespace Equation327

/-- A pointwise bound gives a bound of the normalized `L²` norm. -/
theorem scalarRms_le_of_abs_le_on {V : Set (Vec d)} (hV : volume V ≠ ⊤) {f : Vec d → ℝ}
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ x ∈ V, |f x| ≤ B) : scalarRms volume V f ≤ B := by
  unfold scalarRms
  rw [setAverage_eq, smul_eq_mul]
  have h1 : ∫ x in V, f x ^ 2 ≤ B ^ 2 * volume.real V := by
    have h2 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := V)
      (f := fun x => f x ^ 2) hV.lt_top (fun x hx => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (h x hx) 2)
    rw [Real.norm_eq_abs] at h2
    exact (le_abs_self _).trans h2
  have h2 : (volume.real V)⁻¹ * ∫ x in V, f x ^ 2 ≤ B ^ 2 := by
    rcases (measureReal_nonneg : 0 ≤ volume.real V).eq_or_lt with h0 | hpos
    · rw [← h0, inv_zero, zero_mul]
      positivity
    · rw [inv_mul_le_iff₀ hpos]
      linarith [mul_comm (B ^ 2) (volume.real V)]
  calc Real.sqrt _ ≤ Real.sqrt (B ^ 2) := Real.sqrt_le_sqrt h2
    _ = B := Real.sqrt_sq hB

/-- The first inequality of the display before (3.27):
`‖(π_{m,y} − π_{m−1,y}) p‖_{L̲²(B_r(y))} ⩽ r^m |∇^m p(y)|`. -/
theorem scalarRms_taylorPart_le (m : ℕ) (p : Vec d → ℝ) (y : Vec d) {r : ℝ} (hr : 0 ≤ r) :
    scalarRms volume (ball y r)
        (fun x => (m.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ m p y (fun _ => x - y)) ≤
      r ^ m * Real.sqrt (∑ ι : Fin m → Fin d,
        (iteratedFDeriv ℝ m p y (fun l => Pi.single (ι l) 1)) ^ 2) := by
  set F := Real.sqrt (∑ ι : Fin m → Fin d,
    (iteratedFDeriv ℝ m p y (fun l => Pi.single (ι l) 1)) ^ 2) with hF
  have hF0 : 0 ≤ F := Real.sqrt_nonneg _
  refine scalarRms_le_of_abs_le_on (volume_ball_ne_top' y r) (by positivity) fun x hx => ?_
  have hx' : euclideanNorm (x - y) < r := hx
  have hfac : (1 : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  rw [abs_mul, abs_inv, abs_of_pos (by positivity : (0 : ℝ) < m.factorial)]
  have h1 := TaylorHarmonic.abs_diag_le (iteratedFDeriv ℝ m p y) (x - y)
  rw [← hF] at h1
  calc (m.factorial : ℝ)⁻¹ * |iteratedFDeriv ℝ m p y (fun _ => x - y)|
      ≤ 1 * (F * euclideanNorm (x - y) ^ m) :=
        mul_le_mul (inv_le_one_of_one_le₀ hfac) h1 (abs_nonneg _) zero_le_one
    _ ≤ r ^ m * F := by
        rw [one_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (Real.sqrt_nonneg _) hx'.le m) hF0

/-- The second inequality of the display before (3.27), from (3.7) at the centre `y` of `B_r(y)`:
`r^m |∇^m p(y)| ⩽ C_m ‖p‖_{L̲²(B_r(y))}` for `p` continuous and `ā`-harmonic in every ball, with
`C_m = C(m, d, Λ)`. -/
theorem pow_mul_frob_le (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A : Mat d, A.transpose = A → HomogenizedMatrixBounds A Λ →
      ∀ p : Vec d → ℝ, Continuous p → (∀ ρ : ℝ, 0 < ρ → IsL2HarmonicOn A (ball 0 ρ) p) →
      ∀ (y : Vec d) (r : ℝ), 0 < r →
        r ^ m * Real.sqrt (∑ ι : Fin m → Fin d,
            (iteratedFDeriv ℝ m p y (fun l => Pi.single (ι l) 1)) ^ 2) ≤
          C * scalarRms volume (ball y r) p := by
  obtain ⟨C, hC0, h37⟩ := equation_3_7 hd hΛ m
  refine ⟨C, hC0, fun A hAt hA p hpc hp y r hr => ?_⟩
  -- the translate `q = p(· + y)` is `ā`-harmonic on `B_r`
  have hq : IsL2HarmonicOn A (ball (0 : Vec d) r) (fun x => p (x + y)) :=
    Equation37.isL2HarmonicOn_comp_add (hp (euclideanNorm y + r)
      (by have := Real.sqrt_nonneg (euclideanSq y); unfold euclideanNorm; linarith)) le_rfl
  obtain ⟨v, hvs, hvae, hbd⟩ := h37 A hAt hA r hr _ hq
  -- `v = q` on `B_r`
  have hvq : EqOn v (fun x => p (x + y)) (ball (0 : Vec d) r) :=
    Measure.eqOn_open_of_ae_eq hvae (isOpen_ball_vitali 0 r) hvs.continuousOn
      (hpc.comp (continuous_id.add continuous_const)).continuousOn
  have h0 : ∀ {s : ℝ}, 0 < s → (0 : Vec d) ∈ ball (0 : Vec d) s := fun hs => by
    rw [mem_ball_zero_iff']; simpa [euclideanNorm, euclideanSq, dot] using hs
  have hev : v =ᶠ[𝓝 (0 : Vec d)] fun x => p (x + y) :=
    Filter.eventuallyEq_of_mem ((isOpen_ball_vitali 0 r).mem_nhds (h0 hr)) hvq
  have hiter : iteratedFDeriv ℝ m v 0 = iteratedFDeriv ℝ m p y := by
    rw [(hev.iteratedFDeriv ℝ m).eq_of_nhds, iteratedFDeriv_comp_add_right, zero_add]
  have h := hbd 0 (h0 (half_pos hr))
  rw [hiter, ← scalarRms_ball_translate y r p, zpow_neg, zpow_natCast] at h
  have hrm : 0 < r ^ m := pow_pos hr m
  calc r ^ m * Real.sqrt (∑ ι : Fin m → Fin d,
          (iteratedFDeriv ℝ m p y (fun l => Pi.single (ι l) 1)) ^ 2)
      ≤ r ^ m * (C * (r ^ m)⁻¹ * scalarRms volume (ball y r) p) :=
        mul_le_mul_of_nonneg_left h hrm.le
    _ = C * scalarRms volume (ball y r) p := by field_simp

end Equation327

open Equation327 in
/-- **(3.27)** (AKM 5585-5616) in the book's setting: for `ā` symmetric with `Id ⩽ ā ⩽ Λ Id`,
`p ∈ Ā_k`, a center `y` and `r > 0`, with the Taylor parts
`(π_{m,y} - π_{m-1,y}) p (x) = (1/m!) ∇^m p(y) (x - y)^{⊗m}`,
`‖p‖_{L̲²(B_r(y))} ⩽ ∑_{m ⩽ k} ‖(π_{m,y} - π_{m-1,y}) p‖_{L̲²(B_r(y))} ⩽ C ‖p‖_{L̲²(B_r(y))}`, with
`C(k, d, Λ)`. The proof is the printed one: the triangle inequality, and
`‖(π_{m,y} − π_{m−1,y}) p‖_{L̲²(B_r(y))} ⩽ r^m |∇^m p(y)| ⩽ C_m ‖p‖_{L̲²(B_r(y))}` by (3.7)
(`equation_3_7`) summed over `m ⩽ k`. -/
theorem equation_3_27_symmetric (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A : Mat d, A.transpose = A → HomogenizedMatrixBounds A Λ →
      ∀ p ∈ harmonicPolys A k, ∀ (y : Vec d) (r : ℝ), 0 < r →
        scalarRms volume (ball y r) p ≤
          ∑ m ∈ Finset.range (k + 1), scalarRms volume (ball y r)
            (fun x => (m.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ m p y (fun _ => x - y)) ∧
        ∑ m ∈ Finset.range (k + 1), scalarRms volume (ball y r)
            (fun x => (m.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ m p y (fun _ => x - y)) ≤
          C * scalarRms volume (ball y r) p := by
  choose C hC0 hC using fun m : ℕ => pow_mul_frob_le hd hΛ m
  refine ⟨∑ m ∈ Finset.range (k + 1), C m, Finset.sum_nonneg fun m _ => hC0 m,
    fun A hAt hA p hp y r hr => ⟨?_, ?_⟩⟩
  · -- the triangle inequality for `p = ∑_{m ⩽ k} (π_{m,y} − π_{m−1,y}) p`
    obtain ⟨⟨P, hP, hPe⟩, -⟩ := hp
    obtain ⟨Q, hQ⟩ : ∃ Q : MvPolynomial (Fin d) ℝ,
        Q = MvPolynomial.bind₁ (fun i => MvPolynomial.X i + MvPolynomial.C (y i)) P := ⟨_, rfl⟩
    have hQe : ∀ v, MvPolynomial.eval v Q = p (v + y) := fun v => by
      have e : (fun i => MvPolynomial.eval v (MvPolynomial.X i + MvPolynomial.C (y i))) =
          v + y := by
        funext i; simp
      rw [hQ, eval_bind₁', hPe, e]
    have hQdeg : Q.totalDegree ≤ k := by
      rw [hQ]
      refine (totalDegree_bind₁_le _ (fun i => ?_) P).trans hP
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · rw [MvPolynomial.totalDegree_X]
      · rw [MvPolynomial.totalDegree_C]; omega
    have hQfun : (fun x => MvPolynomial.eval x Q) = fun x => p (x + y) := funext hQe
    have hpart : ∀ m x, (m.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ m p y (fun _ => x + y - y) =
        MvPolynomial.eval x (MvPolynomial.homogeneousComponent m Q) := fun m x => by
      rw [eval_homogeneousComponent_eq_iteratedFDeriv, hQfun, iteratedFDeriv_comp_add_right,
        zero_add, add_sub_cancel_right]
    have hsum : ∀ m ∈ Finset.range (k + 1), scalarRms volume (ball y r)
        (fun x => (m.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ m p y (fun _ => x - y)) =
        scalarRms volume (ball 0 r)
          (fun x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent m Q)) :=
      fun m _ => by
        rw [scalarRms_ball_translate]
        congr 1
        funext x
        exact hpart m x
    have hp0 : scalarRms volume (ball y r) p =
        scalarRms volume (ball 0 r) (fun x => MvPolynomial.eval x Q) := by
      rw [scalarRms_ball_translate, hQfun]
    rw [Finset.sum_congr rfl hsum, hp0]
    have e : (fun x => MvPolynomial.eval x Q) = fun x => ∑ m ∈ Finset.range (k + 1),
        (1 : ℝ) * MvPolynomial.eval x (MvPolynomial.homogeneousComponent m Q) := by
      funext x; rw [eval_eq_sum_homogeneousComponent hQdeg]; simp
    rw [e]
    refine (scalarRms_finset_sum_le _ (fun m => memLp_eval_ball _ r) _).trans (le_of_eq ?_)
    simp
  · -- `‖(π_{m,y} − π_{m−1,y}) p‖ ⩽ r^m |∇^m p(y)| ⩽ C_m ‖p‖`, summed over `m ⩽ k`
    obtain ⟨⟨P, -, hPe⟩, hph⟩ := hp
    have hpc : Continuous p := by
      have e : p = fun x => MvPolynomial.eval x P := funext hPe
      rw [e]; exact MvPolynomial.continuous_eval P
    calc ∑ m ∈ Finset.range (k + 1), scalarRms volume (ball y r)
          (fun x => (m.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ m p y (fun _ => x - y))
        ≤ ∑ m ∈ Finset.range (k + 1), r ^ m * Real.sqrt (∑ ι : Fin m → Fin d,
          (iteratedFDeriv ℝ m p y (fun l => Pi.single (ι l) 1)) ^ 2) :=
          Finset.sum_le_sum fun m _ => scalarRms_taylorPart_le m p y hr.le
      _ ≤ ∑ m ∈ Finset.range (k + 1), C m * scalarRms volume (ball y r) p :=
          Finset.sum_le_sum fun m _ => hC m A hAt hA p hpc hph y r hr
      _ = (∑ m ∈ Finset.range (k + 1), C m) * scalarRms volume (ball y r) p :=
          (Finset.sum_mul _ _ _).symm

/-- **(3.27) holds** in the book's setting. -/
theorem equation327Statement_holds : Equation327Statement d :=
  fun hd _ hΛ k => equation_3_27_symmetric hd hΛ k

end QSH
