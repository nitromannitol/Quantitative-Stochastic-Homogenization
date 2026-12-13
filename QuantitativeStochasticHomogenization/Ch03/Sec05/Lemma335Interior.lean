import QuantitativeStochasticHomogenization.Ch03.Sec05.Lemma335TraceBound
import QuantitativeStochasticHomogenization.Ch03.Sec05.Lemma330
import QuantitativeStochasticHomogenization.Ch03.Sec02.HarmonicGrowth
import QuantitativeStochasticHomogenization.Ch03.Sec05.Lemma332
import QuantitativeStochasticHomogenization.Ch03.Sec05.Lemma335BoundaryValue

/-!
# Step 35.6 of Lemma 3.35: Lemma 3.30 and the Taylor polynomial of `v_r` at the boundary point

`exists_halfBallTaylorPoly`: a solution `w` of `−∇·(ā∇w) = 0` in `E_r` vanishing on
`B_r ∩ ∂H_e` has an `ā`-harmonic polynomial `P` of degree at most `k` with
`sup_{B_r} |P| ⩽ C ‖w‖_{L̲²(E_r)}` and `‖w − P‖_{L̲²(E_s)} ⩽ C (s/r)^{k+1} ‖w‖_{L̲²(E_r)}` for
`s ⩽ r/2`: Lemma 3.30 bounds `∇^m w` in `E_{r/2}` for `m ⩽ k + 1`, and `P` is the Taylor polynomial
of `w` at `0 ∈ ∂E_{r/2}` (`exists_boundaryTaylorPoly`). `P` vanishes on `∂H_e`, since `w` does
(`eval_eq_zero_of_vanishesOnFrontierWithin`): this is the trace of the polynomial of Lemma 3.35.
-/

open Set Filter Topology MvPolynomial MeasureTheory

noncomputable section

namespace QSH

open HalfSpace335

variable {d : ℕ}

private theorem norm_le_euclideanNorm_in (v : Vec d) : ‖v‖ ≤ euclideanNorm v :=
  (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => by
    rw [Real.norm_eq_abs]; exact abs_apply_le_euclideanNorm v i

/-- `‖B‖ ⩽ d^m |B|_F` for the operator norm with respect to the sup norm. -/
private theorem norm_le_card_pow_mul_frob {m : ℕ}
    (B : ContinuousMultilinearMap ℝ (fun _ : Fin m => Vec d) ℝ) :
    ‖B‖ ≤ (d : ℝ) ^ m * Real.sqrt (∑ ι : Fin m → Fin d, (B fun l => Pi.single (ι l) 1) ^ 2) := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
  rw [Real.norm_eq_abs]
  refine (abs_apply_le_frob B v).trans ?_
  have hv : ∀ l, euclideanNorm (v l) ≤ d * ‖v l‖ := fun l =>
    BoundaryChartNormal.euclideanNorm_le_card_mul_of_abs_le (norm_nonneg _) fun j => by
      rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (v l) j
  calc Real.sqrt (∑ ι : Fin m → Fin d, (B fun l => Pi.single (ι l) 1) ^ 2) *
        ∏ l, euclideanNorm (v l) ≤
      Real.sqrt (∑ ι : Fin m → Fin d, (B fun l => Pi.single (ι l) 1) ^ 2) *
        ∏ l, ((d : ℝ) * ‖v l‖) :=
        mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun l _ => Real.sqrt_nonneg _)
          fun l _ => hv l) (Real.sqrt_nonneg _)
    _ = _ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        ring

/-- **Step 35.6 of Lemma 3.35.** Filled gap (AKM lines 7878-7880): the printed "by Lemma 3.30"
is applied to `v_r` for every order `m ⩽ k + 1` (the representatives agree on `E_r`, being
continuous and a.e. equal), the operator norm is bounded by `d^m` times the Frobenius norm, and
the Taylor polynomial of `v_r` at the boundary point `0` is `exists_boundaryTaylorPoly`; it is
`ā`-harmonic since `v_r` solves the equation classically in `E_r`. It vanishes on `∂H_e`
(`eval_eq_zero_of_vanishesOnFrontierWithin`), since `v_r` has trace `0` there in the weak sense. -/
theorem exists_halfBallTaylorPoly (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A : Mat d, HomogenizedMatrixBounds A Λ → ∀ e : Vec d,
      euclideanNorm e = 1 → ∀ r : ℝ, 0 < r → ∀ (w : Vec d → ℝ) (Gw : Vec d → Vec d),
      MemLp w 2 (volume.restrict (ball 0 r ∩ halfSpace e)) →
      (∀ i, MemLp (fun x => Gw x i) 2 (volume.restrict (ball 0 r ∩ halfSpace e))) →
      HasWeakGradient (ball 0 r ∩ halfSpace e) w Gw →
      HasWeakDivergence (ball 0 r ∩ halfSpace e) (fun x => A.mulVec (Gw x)) (fun _ => 0) →
      VanishesOnFrontierWithin (ball 0 r) (halfSpace e) w Gw →
      ∃ P : MvPolynomial (Fin d) ℝ, P.totalDegree ≤ k ∧ P ∈ harmonicPolySpace A k ∧
        (∀ x, dot x e = 0 → eval x P = 0) ∧ (∀ x, euclideanNorm x ≤ r →
          |eval x P| ≤ C * scalarRms volume (ball 0 r ∩ halfSpace e) w) ∧
        ∀ s, 0 < s → s ≤ r / 2 →
          scalarRms volume (ball 0 s ∩ halfSpace e) (fun x => w x - eval x P) ≤
            C * (s / r) ^ (k + 1) * scalarRms volume (ball 0 r ∩ halfSpace e) w := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  choose C3 hC3 h3 using fun m => lemma_3_30 hd hΛ m
  set D : ℝ := ((n + 1 : ℕ) : ℝ) with hDdef
  have hD : 0 ≤ D := Nat.cast_nonneg _
  set C : ℝ := ∑ j ∈ Finset.range (k + 2), D ^ j * C3 j with hCdef
  have hCj : ∀ j ≤ k + 1, D ^ j * C3 j ≤ C := fun j hj =>
    Finset.single_le_sum (f := fun j => D ^ j * C3 j)
      (fun j _ => mul_nonneg (pow_nonneg hD j) (hC3 j)) (Finset.mem_range.2 (by omega))
  refine ⟨C, Finset.sum_nonneg fun j _ => mul_nonneg (pow_nonneg hD j) (hC3 j), ?_⟩
  intro A hA e he r hr w Gw hw hG hwg hdiv hvan
  set E := ball (0 : Vec (n + 1)) r ∩ halfSpace e with hEdef
  set ρ := scalarRms volume E w with hρ
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  have hEo : IsOpen E := (isOpen_ball 0 r).inter (halfSpace_isOpen e)
  choose v hvs hvw hvb using fun m => h3 m A hA e he r hr w Gw hw hG hwg hdiv hvan
  have hvv : ∀ m, EqOn (v m) (v 0) E := fun m =>
    Measure.eqOn_of_ae_eq (by filter_upwards [hvw m, hvw 0] with x h1 h2; rw [h1, h2])
      (hvs m).continuousOn (hvs 0).continuousOn (by rw [hEo.interior_eq]; exact subset_closure)
  set V := v 0 with hVdef
  set U := ball (0 : Vec (n + 1)) (r / 2) ∩ halfSpace e with hUdef
  have hUE : U ⊆ E := fun x hx =>
    ⟨lt_of_lt_of_le (show euclideanNorm (x - 0) < r / 2 from hx.1) (half_le_self hr.le), hx.2⟩
  have hUo : IsOpen U := (isOpen_ball 0 _).inter (halfSpace_isOpen e)
  set M : ℕ → ℝ := fun m => D ^ m * C3 m * (r ^ m)⁻¹ * ρ with hMdef
  have hM : ∀ m ≤ k + 1, ∀ x ∈ U, ‖iteratedFDeriv ℝ m V x‖ ≤ M m := by
    intro m _ x hx
    have heq : iteratedFDeriv ℝ m (v m) x = iteratedFDeriv ℝ m V x :=
      (Filter.EventuallyEq.iteratedFDeriv ℝ
        (Filter.eventuallyEq_of_mem (hEo.mem_nhds (hUE hx)) (hvv m)) m).eq_of_nhds
    rw [← heq]
    refine (norm_le_card_pow_mul_frob _).trans ?_
    have hb := hvb m x hx
    rw [zpow_neg, zpow_natCast] at hb
    calc D ^ m * Real.sqrt _ ≤ D ^ m * (C3 m * (r ^ m)⁻¹ * ρ) :=
          mul_le_mul_of_nonneg_left hb (pow_nonneg hD m)
      _ = M m := by simp only [M]; ring
  have hy : ∀ t : ℝ, 0 < t → t ≤ 1 → t • ((r / 4) • e) ∈ U := by
    intro t ht ht1
    have h := smul_mem_ball_halfSpace he (show 0 < t * (r / 2) by positivity)
    have e1 : t • ((r / 4) • e) = (t * (r / 2) / 2) • e := by rw [smul_smul]; ring_nf
    rw [e1]
    exact ⟨lt_of_lt_of_le h.1 (mul_le_of_le_one_left (by positivity) ht1), h.2⟩
  obtain ⟨P, hPdeg, hPrem, hPb, hPharm⟩ := exists_boundaryTaylorPoly hUo
    (convex_ball_halfSpace _ e) hy ((hvs 0).mono hUE) k hM
  -- harmonicity of `P`
  have hgV : HasWeakGradient E V (gradient V) := hasWeakGradient_gradient_of_contDiffOn hEo (hvs 0)
  have hgV' : HasWeakGradient E V Gw :=
    hwg.congr_fun_ae (by filter_upwards [hvw 0] with x hx; exact hx.symm)
  have hae := HasWeakGradient.ae_eq hEo hgV' hgV
  have hdivV : HasWeakDivergence U (fun x => A.mulVec (gradient V x)) (fun _ => 0) :=
    (hdiv.congr_ae_restrict hEo ((ae_restrict_iff' hEo.measurableSet).2
      (by filter_upwards [hae] with x hx hxE; rw [hx hxE]))).mono' hUE
  have hPh : P ∈ harmonicPolySpace A k :=
    hPharm A (sum_fderiv_fderiv_eq_zero_of_hasWeakDivergence hUo ((hvs 0).mono hUE) hdivV)
  -- the term bound
  have hterm : ∀ j a, 0 ≤ a → a ≤ r → M j * a ^ j / (j.factorial : ℝ) ≤ D ^ j * C3 j * ρ := by
    intro j a ha har
    have hK : 0 ≤ D ^ j * C3 j * ρ := mul_nonneg (mul_nonneg (pow_nonneg hD j) (hC3 j)) hρ0
    have h1 : a ^ j * (r ^ j)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (pow_pos hr j)]
      exact pow_le_pow_left₀ ha har j
    have hf : (1 : ℝ) ≤ (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
    calc M j * a ^ j / (j.factorial : ℝ) = D ^ j * C3 j * ρ * (a ^ j * (r ^ j)⁻¹) /
          (j.factorial : ℝ) := by simp only [M]; ring
      _ ≤ D ^ j * C3 j * ρ * (a ^ j * (r ^ j)⁻¹) :=
          div_le_self (mul_nonneg hK (by positivity)) hf
      _ ≤ D ^ j * C3 j * ρ := mul_le_of_le_one_right hK h1
  -- `P` vanishes on `∂H_e`
  have hPv : ∀ x, dot x e = 0 → eval x P = 0 := by
    have hBB : ball (0 : Vec (n + 1)) (r / 2) ⊆ ball 0 r := fun x hx =>
      lt_of_lt_of_le hx (half_le_self hr.le)
    have hBm : MeasurableSet (ball (0 : Vec (n + 1)) (r / 2)) := (isOpen_ball 0 _).measurableSet
    have hvanV : VanishesOnFrontierWithin (ball 0 (r / 2)) (halfSpace e) V (gradient V) := by
      refine (hasWeakGradient_mono hBB hvan).congr_ae ?_ ?_
      · refine (ae_restrict_iff' hBm).2 ?_
        filter_upwards [(ae_restrict_iff' hEo.measurableSet).1 (hvw 0)] with x hx hxB
        by_cases hxH : x ∈ halfSpace e
        · simp only [indicator_of_mem hxH, hx ⟨hBB hxB, hxH⟩, hVdef]
        · simp only [indicator_of_notMem hxH]
      · refine (ae_restrict_iff' hBm).2 ?_
        filter_upwards [hae] with x hx hxB
        by_cases hxH : x ∈ halfSpace e
        · simp only [indicator_of_mem hxH, hx ⟨hBB hxB, hxH⟩]
        · simp only [indicator_of_notMem hxH]
    have hM0 : 0 ≤ M (k + 1) := by
      simp only [M]
      exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hD _) (hC3 _)) (by positivity)) hρ0
    refine fun x hx => eval_eq_zero_of_vanishesOnFrontierWithin he (half_pos hr)
      (div_nonneg hM0 (Nat.cast_nonneg (k + 1).factorial))
      (((hvs 0).mono hUE).of_le (by exact_mod_cast le_top))
      (fun x hx => by have h := hM 0 (by omega) x hx; rwa [norm_iteratedFDeriv_zero,
        Real.norm_eq_abs] at h)
      (fun x hx => by have h := hM 1 (by omega) x hx; rwa [norm_iteratedFDeriv_one] at h)
      hvanV hPdeg (fun x hx => (hPrem x hx).trans_eq (div_mul_eq_mul_div _ _ _).symm) hx
  refine ⟨P, hPdeg, hPh, hPv, fun x hx => ?_, fun s hs hsr => ?_⟩
  · refine (hPb x).trans ?_
    have hx0 : ‖x‖ ≤ r := (norm_le_euclideanNorm_in x).trans hx
    calc ∑ j ∈ Finset.range (k + 1), M j * ‖x‖ ^ j / (j.factorial : ℝ)
        ≤ ∑ j ∈ Finset.range (k + 1), D ^ j * C3 j * ρ :=
          Finset.sum_le_sum fun j _ => hterm j _ (norm_nonneg x) hx0
      _ ≤ ∑ j ∈ Finset.range (k + 2), D ^ j * C3 j * ρ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
            fun j _ _ => mul_nonneg (mul_nonneg (pow_nonneg hD j) (hC3 j)) hρ0
      _ = C * ρ := by rw [hCdef, Finset.sum_mul]
  · set Es := ball (0 : Vec (n + 1)) s ∩ halfSpace e with hEsdef
    have hEsU : Es ⊆ U := fun x hx => ⟨lt_of_lt_of_le hx.1 hsr, hx.2⟩
    have hEst : volume Es ≠ ⊤ :=
      ((isBounded_ball 0 s).subset inter_subset_left).measure_lt_top.ne
    have hcongr : scalarRms volume Es (fun x => w x - eval x P) =
        scalarRms volume Es (fun x => V x - eval x P) :=
      scalarRms_congr_ae (by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset (hEsU.trans hUE) (hvw 0)] with x hx
        show w x - eval x P = v 0 x - eval x P
        rw [hx])
    rw [hcongr]
    have hK : 0 ≤ C * (s / r) ^ (k + 1) * ρ :=
      mul_nonneg (mul_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (pow_nonneg hD j)
        (hC3 j)) (by positivity)) hρ0
    refine Lemma332.scalarRms_le_of_forall_abs_le hEst hK fun x hx => ?_
    refine (hPrem x (hEsU hx)).trans ?_
    have hxs : ‖x‖ ≤ s := by
      have h1 : euclideanNorm (x - 0) < s := hx.1
      rw [sub_zero] at h1
      exact (norm_le_euclideanNorm_in x).trans h1.le
    have hf : (1 : ℝ) ≤ ((k + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have hM0 : 0 ≤ M (k + 1) := by
      simp only [M]
      exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hD _) (hC3 _)) (by positivity)) hρ0
    calc M (k + 1) * ‖x‖ ^ (k + 1) / ((k + 1).factorial : ℝ) ≤ M (k + 1) * ‖x‖ ^ (k + 1) :=
          div_le_self (mul_nonneg hM0 (by positivity)) hf
      _ ≤ M (k + 1) * s ^ (k + 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg x) hxs _) hM0
      _ = D ^ (k + 1) * C3 (k + 1) * (s / r) ^ (k + 1) * ρ := by
          simp only [M]; rw [div_pow]; field_simp
      _ ≤ C * (s / r) ^ (k + 1) * ρ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hCj _ le_rfl)
            (by positivity)) hρ0

end QSH
