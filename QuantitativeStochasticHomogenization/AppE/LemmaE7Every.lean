import QuantitativeStochasticHomogenization.AppE.LemmaE7Late

/-!
# Lemma E.7 for `d ≥ 1`: from almost every `t` to every `t`, and (E.20)

Armstrong–Kuusi–Mourrat, Appendix E, Lemma E.7 (AKM.txt 30457-30599).

(E.22) is proved for almost every `t` (`E22_ae`); the statement is for every `t > 0`.
Filled gap: the passage to every `t` (the print does not distinguish; AKM.txt 30484-30491):

* the gradient term is monotone in `t`, so (E.22) at one `t' ∈ (t, 2t)` bounds it;
* the slice term: with `t_n ↓ t` good times close enough to `t` that
  `ψ(t, ·) ≤ e^{1/2} ψ(t_n, ·)` on `B_{1/δ}` (`psiW_le_shift`), `u(t_n, ·) ψ(t, ·)` is bounded
  in `L²` and converges weakly to `u(t, ·) ψ(t, ·)` on compact balls
  (the weak continuity of `H¹_par`), and the `L²` norm is weakly
  lower semicontinuous (`sq_integral_le_of_weak`).

(E.20) follows from (E.22) and (E.26) (`m_t ≤ M`, used in `Phi_early`).
-/

open MeasureTheory Set Filter Function
open scoped Topology ENNReal NNReal

noncomputable section

namespace QSH
namespace E7

open MaximumPrinciple

variable {d : ℕ} {Λ : ℝ}

/-- `ψ(t, x) ≤ e^{1/2} ψ(t', x)` for `|x| < R` and `t ≤ t'` with `αR²(t' - t) ≤ 2(t + δ²)²`. -/
theorem psiW_le_shift {α δ R t t' : ℝ} (hα : 0 ≤ α) (hσ : 0 < t + δ ^ 2) (htt : t ≤ t')
    (hh : α * R ^ 2 * (t' - t) ≤ 2 * (t + δ ^ 2) ^ 2) {x : Vec d} (hx : euclideanSq x < R ^ 2) :
    psiW d α δ (x, t) ≤ Real.exp (1 / 2) * psiW d α δ (x, t') := by
  have hσ' : 0 < t' + δ ^ 2 := by linarith
  have hq : 0 ≤ euclideanSq x := euclideanSq_nonneg_mp _
  have h1 : (t + δ ^ 2) ^ ((d : ℝ) / 2) ≤ (t' + δ ^ 2) ^ ((d : ℝ) / 2) :=
    Real.rpow_le_rpow hσ.le (by linarith) (by positivity)
  have h2 : α * euclideanSq x / (4 * (t + δ ^ 2)) - α * euclideanSq x / (4 * (t' + δ ^ 2)) ≤
      1 / 2 := by
    rw [div_sub_div _ _ (by positivity) (by positivity), div_le_iff₀ (by positivity)]
    have ha : α * euclideanSq x * (t' - t) ≤ α * R ^ 2 * (t' - t) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx.le hα) (by linarith)
    have hb : (t + δ ^ 2) * (t + δ ^ 2) ≤ (t + δ ^ 2) * (t' + δ ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hσ.le
    nlinarith
  have h3 : Real.exp (α * euclideanSq x / (4 * (t + δ ^ 2))) ≤
      Real.exp (1 / 2) * Real.exp (α * euclideanSq x / (4 * (t' + δ ^ 2))) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  show (t + δ ^ 2) ^ ((d : ℝ) / 2) * Real.exp (α * euclideanSq x / (4 * (t + δ ^ 2))) ≤
    Real.exp (1 / 2) * ((t' + δ ^ 2) ^ ((d : ℝ) / 2) *
      Real.exp (α * euclideanSq x / (4 * (t' + δ ^ 2))))
  calc (t + δ ^ 2) ^ ((d : ℝ) / 2) * Real.exp (α * euclideanSq x / (4 * (t + δ ^ 2)))
      ≤ (t' + δ ^ 2) ^ ((d : ℝ) / 2) *
          (Real.exp (1 / 2) * Real.exp (α * euclideanSq x / (4 * (t' + δ ^ 2)))) :=
        mul_le_mul h1 h3 (Real.exp_pos _).le (Real.rpow_nonneg hσ'.le _)
    _ = _ := by ring

/-- `f ∈ L²(S)` and `S ⊆ B_R` give `f ψ(t, ·) ∈ L²(S)`. -/
theorem memLp_mul_psi {α δ R t : ℝ} (hδ : 0 < δ) (hR : 0 < R) (ht : 0 ≤ t) {S : Set (Vec d)}
    (hSm : MeasurableSet S) (hS : S ⊆ ball (0 : Vec d) R) {f : Vec d → ℝ}
    (hf : MemLp f 2 (volume.restrict S)) :
    MemLp (fun x => f x * psiW d α δ (x, t)) 2 (volume.restrict S) := by
  obtain ⟨Mp, hMp⟩ := psiW_bound (d := d) (α := α) hδ hR t
  have hwc : Continuous fun x : Vec d => psiW d α δ (x, t) :=
    (psiW_contDiffOn α δ).continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
      fun x => by show 0 < t + δ ^ 2; positivity
  refine (memLp_two_iff_integrable_sq (f := fun x => f x * psiW d α δ (x, t))
    (hf.aestronglyMeasurable.mul hwc.aestronglyMeasurable)).2 ?_
  refine (hf.integrable_sq.bdd_mul (c := Mp ^ 2) (hwc.pow 2).aestronglyMeasurable
    ((ae_restrict_mem hSm).mono fun x hx => ?_)).congr (Eventually.of_forall fun x => ?_)
  · show ‖psiW d α δ (x, t) ^ 2‖ ≤ Mp ^ 2
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hMp (x, t) ⟨hS hx, ht, le_rfl⟩) 2
  · show psiW d α δ (x, t) ^ 2 * f x ^ 2 = (f x * psiW d α δ (x, t)) ^ 2
    ring

/-- Measurability on `B_R` from measurability on the balls `B_r`, `r < R`. -/
theorem aesm_ball {R : ℝ} (hR : 0 < R) {f : Vec d → ℝ}
    (hf : ∀ r, 0 < r → r < R → AEStronglyMeasurable f (volume.restrict (ball (0 : Vec d) r))) :
    AEStronglyMeasurable f (volume.restrict (ball (0 : Vec d) R)) := by
  rw [← iUnion_ball_sub (d := d) hR, aestronglyMeasurable_iUnion_iff]
  intro n
  have hn1 : R / ((n : ℝ) + 2) < R := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have hn2 : 0 < R / ((n : ℝ) + 2) := by positivity
  exact hf _ (by linarith) (by linarith)

/-- A set of full measure in `(0, b)` meets every `(p, q) ⊆ (0, b)`. -/
theorem exists_mem_of_ae {T : Set ℝ} {b : ℝ} (hT : ∀ᵐ τ ∂(volume.restrict (Ioo 0 b)), τ ∈ T)
    {p q : ℝ} (hp : 0 ≤ p) (hpq : p < q) (hq : q ≤ b) : ∃ τ ∈ T, p < τ ∧ τ < q := by
  have hP : ∀ᵐ τ ∂(volume.restrict (Ioo p q)), τ ∈ T :=
    ae_restrict_of_ae_restrict_of_subset (show Ioo p q ⊆ Ioo 0 b from fun τ hτ =>
      ⟨lt_of_le_of_lt hp hτ.1, lt_of_lt_of_le hτ.2 hq⟩) hT
  have hne : volume.restrict (Ioo p q) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioo, ENNReal.ofReal_eq_zero, not_le]; linarith
  have := ae_neBot.2 hne
  obtain ⟨τ, hτ⟩ := (hP.and (ae_restrict_mem measurableSet_Ioo)).exists
  exact ⟨τ, hτ.1, hτ.2.1, hτ.2.2⟩

/-- The conclusion of `E22_ae` for one `u`. -/
def GoodTimes (Λ α δ M K : ℝ) (u : PDE.ParH1Function (ball (0 : Vec d) (1 / δ)) (Ici 0)) : Prop :=
  ∀ t₂ : ℝ, 0 < t₂ → ∃ T : Set ℝ, T ⊆ Ioo 0 t₂ ∧
    (∀ᵐ τ ∂(volume.restrict (Ioo 0 t₂)), τ ∈ T) ∧ ∀ t ∈ T,
    MemLp (fun x => u.toFun (x, t)) 2 (volume.restrict (ball (0 : Vec d) (1 / δ))) ∧
      (1 / 2) * (∫ x in ball (0 : Vec d) (1 / δ), (u.toFun (x, t) * psiW d α δ (x, t)) ^ 2) +
        epsE7 Λ α * (∫ z in ball (0 : Vec d) (1 / δ) ×ˢ Ioc 0 t,
          euclideanSq (u.grad z) * psiW d α δ z ^ 2) ≤
      K * M ^ 2 * (t + δ ^ 2) ^ ((d : ℝ) / 2)

/-- **The slice term of (E.22) at every `t > 0`**. Filled gap (AKM.txt 30484-30491): from good
times `t_n ↓ t` by the weak continuity of `u` and the weak lower semicontinuity of the `L²` norm. -/
theorem slice_every {α K : ℝ} (hα : 0 < α) (hK : 0 ≤ K) {δ M : ℝ} {a : CoefficientField d Λ}
    {u : PDE.ParH1Function (ball (0 : Vec d) (1 / δ)) (Ici 0)} (h : Hyp Λ δ M a u)
    (hε : 0 < epsE7 Λ α) (hT : GoodTimes Λ α δ M K u) {t : ℝ} (ht : 0 < t) :
    MemLp (fun x => u.toFun (x, t) * psiW d α δ (x, t)) 2
        (volume.restrict (ball (0 : Vec d) (1 / δ))) ∧
      ∫ x in ball (0 : Vec d) (1 / δ), (u.toFun (x, t) * psiW d α δ (x, t)) ^ 2 ≤
        Real.exp 1 * (2 * K * M ^ 2 * (2 * (t + δ ^ 2)) ^ ((d : ℝ) / 2)) := by
  have hδ := h.hδ
  have hR := h.R_pos
  have hσ : 0 < t + δ ^ 2 := by positivity
  have hBm := measurableSet_ball_zero (d := d) (1 / δ)
  obtain ⟨T, hTs, hTae, hTi⟩ := hT (2 * t) (by positivity)
  obtain ⟨h0, hh0⟩ : ∃ h0, h0 = min t (2 * (t + δ ^ 2) ^ 2 / (α * (1 / δ) ^ 2 + 1)) := ⟨_, rfl⟩
  have hh0pos : 0 < h0 := by rw [hh0]; exact lt_min ht (by positivity)
  have hh0t : h0 ≤ t := by rw [hh0]; exact min_le_left _ _
  have hh0R : h0 * (α * (1 / δ) ^ 2 + 1) ≤ 2 * (t + δ ^ 2) ^ 2 := by
    have := min_le_right t (2 * (t + δ ^ 2) ^ 2 / (α * (1 / δ) ^ 2 + 1))
    rw [← hh0, le_div_iff₀ (by positivity)] at this
    exact this
  choose tn htnT htn1 htn2 using fun n : ℕ => exists_mem_of_ae hTae ht.le
    (show t < t + min h0 (1 / ((n : ℝ) + 1)) by
      have := lt_min hh0pos (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)); linarith)
    (show t + min h0 (1 / ((n : ℝ) + 1)) ≤ 2 * t by
      have := min_le_left h0 (1 / ((n : ℝ) + 1)); linarith)
  have hlim : Tendsto tn atTop (𝓝 t) := by
    have hup : Tendsto (fun n : ℕ => t + 1 / ((n : ℝ) + 1)) atTop (𝓝 t) := by
      simpa using (tendsto_const_nhds (x := t)).add tendsto_one_div_add_atTop_nhds_zero_nat
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun n => (htn1 n).le)
      fun n => by linarith [htn2 n, min_le_right h0 (1 / ((n : ℝ) + 1))]
  have htn0 : ∀ n, 0 < tn n := fun n => lt_trans ht (htn1 n)
  -- the bounds at the good times
  have hA : ∀ n, ∫ x in ball (0 : Vec d) (1 / δ), (u.toFun (x, tn n) * psiW d α δ (x, tn n)) ^ 2 ≤
      2 * K * M ^ 2 * (2 * (t + δ ^ 2)) ^ ((d : ℝ) / 2) := by
    intro n
    obtain ⟨-, hb⟩ := hTi _ (htnT n)
    have hG0 : 0 ≤ ∫ z in ball (0 : Vec d) (1 / δ) ×ˢ Ioc 0 (tn n),
        euclideanSq (u.grad z) * psiW d α δ z ^ 2 :=
      integral_nonneg fun z => mul_nonneg (euclideanSq_nonneg_mp _) (sq_nonneg _)
    have hP : (tn n + δ ^ 2) ^ ((d : ℝ) / 2) ≤ (2 * (t + δ ^ 2)) ^ ((d : ℝ) / 2) := by
      have h1 := htn0 n
      have h2 := (hTs (htnT n)).2
      exact Real.rpow_le_rpow (by positivity) (by nlinarith [pow_pos hδ 2]) (by positivity)
    nlinarith [mul_nonneg hε.le hG0, mul_le_mul_of_nonneg_left hP
      (by positivity : (0 : ℝ) ≤ K * M ^ 2)]
  -- the weights
  have hw : ∀ n, ∀ x ∈ ball (0 : Vec d) (1 / δ),
      psiW d α δ (x, t) ^ 2 ≤ Real.exp 1 * psiW d α δ (x, tn n) ^ 2 := by
    intro n x hx
    have hxq := (mem_ball_zero_iff hR x).1 hx
    have hstep : α * (1 / δ) ^ 2 * (tn n - t) ≤ 2 * (t + δ ^ 2) ^ 2 := by
      have h1 : tn n - t ≤ h0 := by linarith [htn2 n, min_le_left h0 (1 / ((n : ℝ) + 1))]
      nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ α * (1 / δ) ^ 2), htn1 n]
    have hle := psiW_le_shift hα.le hσ (htn1 n).le hstep hxq
    have h0' : 0 ≤ psiW d α δ (x, t) := (psiW_pos α δ (show (x, t) ∈ psiDom d δ from hσ)).le
    calc psiW d α δ (x, t) ^ 2 ≤ (Real.exp (1 / 2) * psiW d α δ (x, tn n)) ^ 2 :=
          pow_le_pow_left₀ h0' hle 2
      _ = Real.exp 1 * psiW d α δ (x, tn n) ^ 2 := by
          rw [mul_pow, ← Real.exp_nat_mul]; norm_num
  -- the bound on every compact ball
  have hbound : ∀ r, 0 < r → r < 1 / δ →
      MemLp (fun x => u.toFun (x, t) * psiW d α δ (x, t)) 2
        (volume.restrict (ball (0 : Vec d) r)) ∧
      ∫ x in ball (0 : Vec d) r, (u.toFun (x, t) * psiW d α δ (x, t)) ^ 2 ≤
        Real.exp 1 * (2 * K * M ^ 2 * (2 * (t + δ ^ 2)) ^ ((d : ℝ) / 2)) := by
    intro r hr hrR
    have hSc := isCompact_closedEuclidean (d := d) hr
    have hSm : MeasurableSet {x : Vec d | euclideanSq x ≤ r ^ 2} := hSc.isClosed.measurableSet
    have hSB : {x : Vec d | euclideanSq x ≤ r ^ 2} ⊆ ball (0 : Vec d) (1 / δ) := fun x hx => by
      rw [mem_ball_zero_iff hR]; exact lt_of_le_of_lt hx (by nlinarith)
    have hBS : ball (0 : Vec d) r ⊆ {x : Vec d | euclideanSq x ≤ r ^ 2} :=
      fun x hx => ((mem_ball_zero_iff hr x).1 hx).le
    have hut : MemLp (fun x => u.toFun (x, t)) 2
        (volume.restrict {x : Vec d | euclideanSq x ≤ r ^ 2}) :=
      u.sliceL2loc t ht.le _ hSc hSB
    have hf₀ := memLp_mul_psi (α := α) (t := t) hδ hR ht.le hSm hSB hut
    have hfn : ∀ n, MemLp (fun x => u.toFun (x, tn n) * psiW d α δ (x, t)) 2
        (volume.restrict {x : Vec d | euclideanSq x ≤ r ^ 2}) := fun n =>
      memLp_mul_psi hδ hR ht.le hSm hSB
        (((hTi _ (htnT n)).1).mono_measure (Measure.restrict_mono hSB le_rfl))
    have hfnB : ∀ n, MemLp (fun x => u.toFun (x, tn n) * psiW d α δ (x, t)) 2
        (volume.restrict (ball (0 : Vec d) (1 / δ))) := fun n =>
      memLp_mul_psi hδ hR ht.le hBm subset_rfl (hTi _ (htnT n)).1
    have hfnB' : ∀ n, MemLp (fun x => u.toFun (x, tn n) * psiW d α δ (x, tn n)) 2
        (volume.restrict (ball (0 : Vec d) (1 / δ))) := fun n =>
      memLp_mul_psi hδ hR (htn0 n).le hBm subset_rfl (hTi _ (htnT n)).1
    have hAS : ∀ n, ∫ x in {x : Vec d | euclideanSq x ≤ r ^ 2},
        (u.toFun (x, tn n) * psiW d α δ (x, t)) ^ 2 ≤
          Real.exp 1 * (2 * K * M ^ 2 * (2 * (t + δ ^ 2)) ^ ((d : ℝ) / 2)) := by
      intro n
      calc ∫ x in {x : Vec d | euclideanSq x ≤ r ^ 2}, (u.toFun (x, tn n) * psiW d α δ (x, t)) ^ 2
          ≤ ∫ x in ball (0 : Vec d) (1 / δ), (u.toFun (x, tn n) * psiW d α δ (x, t)) ^ 2 :=
            setIntegral_mono_set (hfnB n).integrable_sq
              (Eventually.of_forall fun x => sq_nonneg _) (Eventually.of_forall hSB)
        _ ≤ ∫ x in ball (0 : Vec d) (1 / δ),
              Real.exp 1 * (u.toFun (x, tn n) * psiW d α δ (x, tn n)) ^ 2 :=
            integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _)
              ((hfnB' n).integrable_sq.const_mul _)
              ((ae_restrict_mem hBm).mono fun x hx => by
                show (u.toFun (x, tn n) * psiW d α δ (x, t)) ^ 2 ≤
                  Real.exp 1 * (u.toFun (x, tn n) * psiW d α δ (x, tn n)) ^ 2
                rw [mul_pow, mul_pow]
                nlinarith [mul_le_mul_of_nonneg_left (hw n x hx)
                  (sq_nonneg (u.toFun (x, tn n)))])
        _ = Real.exp 1 * ∫ x in ball (0 : Vec d) (1 / δ),
              (u.toFun (x, tn n) * psiW d α δ (x, tn n)) ^ 2 := integral_const_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left (hA n) (Real.exp_pos 1).le
    -- weak convergence on the compact ball
    have hgm : MemLp ({x : Vec d | euclideanSq x ≤ r ^ 2}.indicator
        fun x => u.toFun (x, t) * psiW d α δ (x, t) * psiW d α δ (x, t)) 2
        (volume.restrict (ball (0 : Vec d) (1 / δ))) := by
      rw [memLp_indicator_iff_restrict hSm, Measure.restrict_restrict hSm, inter_eq_left.2 hSB]
      exact memLp_mul_psi (α := α) (t := t) hδ hR ht.le hSm hSB hf₀
    have hgL : PDE.IsL2c (ball (0 : Vec d) (1 / δ)) ({x : Vec d | euclideanSq x ≤ r ^ 2}.indicator
        fun x => u.toFun (x, t) * psiW d α δ (x, t) * psiW d α δ (x, t)) :=
      ⟨hgm, _, hSc, hSB, fun x hx => Set.indicator_of_notMem hx _⟩
    have hcont := u.weakCont _ hgL
    have hfe : ∀ τ, ∫ x in ball (0 : Vec d) (1 / δ), u.toFun (x, τ) *
        {x : Vec d | euclideanSq x ≤ r ^ 2}.indicator
          (fun x => u.toFun (x, t) * psiW d α δ (x, t) * psiW d α δ (x, t)) x =
        ∫ x in {x : Vec d | euclideanSq x ≤ r ^ 2},
          (u.toFun (x, τ) * psiW d α δ (x, t)) * (u.toFun (x, t) * psiW d α δ (x, t)) := by
      intro τ
      have e : ∀ x, u.toFun (x, τ) * {x : Vec d | euclideanSq x ≤ r ^ 2}.indicator
          (fun x => u.toFun (x, t) * psiW d α δ (x, t) * psiW d α δ (x, t)) x =
          {x : Vec d | euclideanSq x ≤ r ^ 2}.indicator (fun x =>
            (u.toFun (x, τ) * psiW d α δ (x, t)) * (u.toFun (x, t) * psiW d α δ (x, t))) x := by
        intro x
        by_cases hx : x ∈ {x : Vec d | euclideanSq x ≤ r ^ 2}
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]; ring
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero]
      rw [integral_congr_ae (Eventually.of_forall e), integral_indicator hSm,
        Measure.restrict_restrict hSm, inter_eq_left.2 hSB]
    have hweak : Tendsto (fun n => ∫ x in {x : Vec d | euclideanSq x ≤ r ^ 2},
        (u.toFun (x, tn n) * psiW d α δ (x, t)) * (u.toFun (x, t) * psiW d α δ (x, t))) atTop
        (𝓝 (∫ x in {x : Vec d | euclideanSq x ≤ r ^ 2},
          (u.toFun (x, t) * psiW d α δ (x, t)) * (u.toFun (x, t) * psiW d α δ (x, t)))) := by
      have h1 := ((hcont t (Set.mem_Ici.2 ht.le)).tendsto).comp
        (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n =>
          Set.mem_Ici.2 (htn0 n).le⟩)
      simp only [Function.comp_def, hfe] at h1
      exact h1
    have hS := sq_integral_le_of_weak hf₀ hfn hAS hweak
    refine ⟨hf₀.mono_measure (Measure.restrict_mono hBS le_rfl), ?_⟩
    exact (setIntegral_mono_set hf₀.integrable_sq (Eventually.of_forall fun x => sq_nonneg _)
      (Eventually.of_forall hBS)).trans hS
  have hm : AEStronglyMeasurable (fun x => u.toFun (x, t) * psiW d α δ (x, t))
      (volume.restrict (ball (0 : Vec d) (1 / δ))) :=
    aesm_ball hR fun r hr hrR => (hbound r hr hrR).1.aestronglyMeasurable
  obtain ⟨hI, hle⟩ := setIntegral_ball_le_of_forall_lt' hR (fun x => sq_nonneg _) (hm.pow 2)
    fun r hr hrR => ⟨(hbound r hr hrR).1.integrable_sq, (hbound r hr hrR).2⟩
  exact ⟨(memLp_two_iff_integrable_sq hm).2 hI, hle⟩

/-- **The gradient term of (E.22) at every `t > 0`**: monotone in `t`, bounded by (E.22) at a good
time `t' ∈ (t, 2t)`. -/
theorem grad_every {α K : ℝ} (hK : 0 ≤ K) {δ M : ℝ} {a : CoefficientField d Λ}
    {u : PDE.ParH1Function (ball (0 : Vec d) (1 / δ)) (Ici 0)} (h : Hyp Λ δ M a u)
    (hε : 0 < epsE7 Λ α) (hT : GoodTimes Λ α δ M K u) {t : ℝ} (ht : 0 < t) :
    MemLp (fun z => greenWeight d α δ z.2 z.1 * euclideanNorm (u.grad z)) 2
        (volume.restrict (ball (0 : Vec d) (1 / δ) ×ˢ Ioo 0 t)) ∧
      ∫ z in ball (0 : Vec d) (1 / δ) ×ˢ Ioo 0 t,
          (greenWeight d α δ z.2 z.1 * euclideanNorm (u.grad z)) ^ 2 ≤
        K / epsE7 Λ α * M ^ 2 * (2 * (t + δ ^ 2)) ^ ((d : ℝ) / 2) := by
  have hδ := h.hδ
  have hR := h.R_pos
  obtain ⟨T, hTs, hTae, hTi⟩ := hT (2 * t) (by positivity)
  obtain ⟨t', ht'T, htt', -⟩ := exists_mem_of_ae hTae ht.le (by linarith : t < 2 * t) le_rfl
  have ht'2 := (hTs ht'T).2
  obtain ⟨-, hb⟩ := hTi t' ht'T
  have hsq : ∀ z : Vec d × ℝ, (greenWeight d α δ z.2 z.1 * euclideanNorm (u.grad z)) ^ 2 =
      euclideanSq (u.grad z) * psiW d α δ z ^ 2 := fun z => by
    show (psiW d α δ z * euclideanNorm (u.grad z)) ^ 2 = _
    rw [mul_pow, euclideanNorm, Real.sq_sqrt (euclideanSq_nonneg_mp _), mul_comm]
  have hSm : MeasurableSet (ball (0 : Vec d) (1 / δ) ×ˢ Ioo 0 t) :=
    (measurableSet_ball_zero _).prod measurableSet_Ioo
  have hmono : volume.restrict (ball (0 : Vec d) (1 / δ) ×ˢ Ioo 0 t) ≤
      volume.restrict (ball (0 : Vec d) (1 / δ) ×ˢ Ici 0) :=
    Measure.restrict_mono (show ball (0 : Vec d) (1 / δ) ×ˢ Ioo 0 t ⊆
      ball (0 : Vec d) (1 / δ) ×ˢ Ici 0 from prod_mono subset_rfl fun τ hτ =>
        Set.mem_Ici.2 (le_of_lt (Set.mem_Ioo.1 hτ).1)) le_rfl
  have hg2 : Integrable (fun z => euclideanSq (u.grad z))
      (volume.restrict (ball (0 : Vec d) (1 / δ) ×ˢ Ioo 0 t)) :=
    MaximumPrinciple.integrable_vecDot (fun i => (u.gradMemL2 i).mono_measure hmono)
      (fun i => (u.gradMemL2 i).mono_measure hmono)
  have hdom : ball (0 : Vec d) (1 / δ) ×ˢ Ioo 0 t ⊆ psiDom d δ := fun z hz => by
    show 0 < z.2 + δ ^ 2; nlinarith [hz.2.1, pow_pos hδ 2]
  have hpm : AEStronglyMeasurable (psiW d α δ)
      (volume.restrict (ball (0 : Vec d) (1 / δ) ×ˢ Ioo 0 t)) :=
    ((psiW_contDiffOn α δ).continuousOn.mono hdom).aestronglyMeasurable hSm
  have hfm : AEStronglyMeasurable (fun z => greenWeight d α δ z.2 z.1 * euclideanNorm (u.grad z))
      (volume.restrict (ball (0 : Vec d) (1 / δ) ×ˢ Ioo 0 t)) :=
    hpm.mul (Real.continuous_sqrt.comp_aestronglyMeasurable hg2.aestronglyMeasurable)
  have hI2 := (integrableOn_E23_terms (α := α) (C := 0) le_rfl hδ hR le_rfl
    (fun τ hτ => le_of_lt hτ.1 : Ioc 0 t' ⊆ Ici 0) u).2
  have hsub : ball (0 : Vec d) (1 / δ) ×ˢ Ioo 0 t ⊆ ball (0 : Vec d) (1 / δ) ×ˢ Ioc 0 t' :=
    prod_mono subset_rfl fun τ hτ => ⟨hτ.1, hτ.2.le.trans htt'.le⟩
  have hI : IntegrableOn (fun z => (greenWeight d α δ z.2 z.1 * euclideanNorm (u.grad z)) ^ 2)
      (ball (0 : Vec d) (1 / δ) ×ˢ Ioo 0 t) :=
    (hI2.mono_set hsub).congr_fun (fun z _ => (hsq z).symm) hSm
  refine ⟨(memLp_two_iff_integrable_sq hfm).2 hI, ?_⟩
  rw [setIntegral_congr_fun hSm fun z _ => hsq z]
  have hW0 : 0 ≤ ∫ x in ball (0 : Vec d) (1 / δ), (u.toFun (x, t') * psiW d α δ (x, t')) ^ 2 :=
    integral_nonneg fun x => sq_nonneg _
  have hP : (t' + δ ^ 2) ^ ((d : ℝ) / 2) ≤ (2 * (t + δ ^ 2)) ^ ((d : ℝ) / 2) :=
    Real.rpow_le_rpow (by nlinarith [pow_pos hδ 2]) (by nlinarith [pow_pos hδ 2])
      (by positivity)
  have hG : ∫ z in ball (0 : Vec d) (1 / δ) ×ˢ Ioc 0 t',
      euclideanSq (u.grad z) * psiW d α δ z ^ 2 ≤
        K / epsE7 Λ α * M ^ 2 * (2 * (t + δ ^ 2)) ^ ((d : ℝ) / 2) := by
    have e : K / epsE7 Λ α * M ^ 2 * (2 * (t + δ ^ 2)) ^ ((d : ℝ) / 2) =
        K * M ^ 2 * (2 * (t + δ ^ 2)) ^ ((d : ℝ) / 2) / epsE7 Λ α := by ring
    rw [e, le_div_iff₀ hε]
    nlinarith [mul_le_mul_of_nonneg_left hP (by positivity : (0 : ℝ) ≤ K * M ^ 2)]
  exact (setIntegral_mono_set hI2 (Eventually.of_forall fun z =>
    mul_nonneg (euclideanSq_nonneg_mp _) (sq_nonneg _)) (Eventually.of_forall hsub)).trans hG

/-- **Lemma E.7 for `d ≥ 1`** (AKM.txt 30457-30599), with `δ₀ = 1/2`: (E.20) from (E.22) at
every `t` (`grad_every`, `slice_every`, which use `E22_ae`). -/
theorem lemma_E_7_pos (hd : 0 < d) : lemmaE7_statement d Λ := by
  refine ⟨1 / 2, by norm_num, fun α hα => ?_⟩
  by_cases hΛ : 1 ≤ Λ
  swap
  · refine ⟨0, fun δ _ a => ?_⟩
    have : NeZero d := ⟨hd.ne'⟩
    exact absurd (one_le_of_coefficientField a) hΛ
  have hΛpos : 0 < Λ := by linarith
  have hαΛ : Λ * α < 1 := by
    have := mul_lt_mul_of_pos_left hα.2 hΛpos
    rwa [mul_inv_cancel₀ hΛpos.ne'] at this
  obtain ⟨K, hK, hE⟩ := E22_ae hd hα.1 hαΛ hΛ
  have hε : 0 < epsE7 Λ α := by unfold epsE7; linarith
  obtain ⟨c₁, hc₁⟩ : ∃ c : ℝ, c = Real.sqrt (K / epsE7 Λ α * 2 ^ ((d : ℝ) / 2)) := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c : ℝ, c = Real.sqrt (Real.exp 1 * (2 * K) * 2 ^ ((d : ℝ) / 2)) :=
    ⟨_, rfl⟩
  have hc₁0 : 0 ≤ c₁ := by rw [hc₁]; exact Real.sqrt_nonneg _
  have hc₂0 : 0 ≤ c₂ := by rw [hc₂]; exact Real.sqrt_nonneg _
  refine ⟨c₁ + c₂, fun δ hδ a u hu hH hsupp M hM hbd t ht => ?_⟩
  have h : Hyp Λ δ M a u := ⟨hΛ, hδ.1, hδ.2, hu, hH, hsupp, hM, hbd⟩
  have hT : GoodTimes Λ α δ M K u := hE δ M a u h
  obtain ⟨hGm, hG⟩ := grad_every hK h hε hT ht
  obtain ⟨hSm, hS⟩ := slice_every hα.1 hK h hε hT ht
  have hδ0 := hδ.1
  have hσ : 0 < t + δ ^ 2 := by positivity
  have hM0 : 0 ≤ M := by linarith
  have hQ : ((t + δ ^ 2) ^ ((d : ℝ) / 4)) ^ 2 = (t + δ ^ 2) ^ ((d : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hσ.le]
    congr 1
    push_cast
    ring
  have hQ0 : 0 ≤ (t + δ ^ 2) ^ ((d : ℝ) / 4) := Real.rpow_nonneg hσ.le _
  have hP2 : (2 * (t + δ ^ 2)) ^ ((d : ℝ) / 2) = 2 ^ ((d : ℝ) / 2) * (t + δ ^ 2) ^ ((d : ℝ) / 2) :=
    Real.mul_rpow (by norm_num) hσ.le
  have hgrad : eLpNorm (fun z => greenWeight d α δ z.2 z.1 * euclideanNorm (u.grad z)) 2
      (volume.restrict (ball (0 : Vec d) (1 / δ) ×ˢ Ioo 0 t)) ≤
      ENNReal.ofReal (c₁ * M * (t + δ ^ 2) ^ ((d : ℝ) / 4)) := by
    refine eLpNorm_le_of_integral_sq_le hGm (by positivity) (hG.trans (le_of_eq ?_))
    rw [mul_pow, mul_pow, hc₁, Real.sq_sqrt (by positivity), hQ, hP2]
    ring
  have hslice : eLpNorm (fun x => u.toFun (x, t) * greenWeight d α δ t x) 2
      (volume.restrict (ball (0 : Vec d) (1 / δ))) ≤
      ENNReal.ofReal (c₂ * M * (t + δ ^ 2) ^ ((d : ℝ) / 4)) := by
    refine eLpNorm_le_of_integral_sq_le hSm (by positivity) (hS.trans (le_of_eq ?_))
    rw [mul_pow, mul_pow, hc₂, Real.sq_sqrt (by positivity), hQ, hP2]
    ring
  rw [show (c₁ + c₂) * M * (t + δ ^ 2) ^ ((d : ℝ) / 4) =
      c₁ * M * (t + δ ^ 2) ^ ((d : ℝ) / 4) + c₂ * M * (t + δ ^ 2) ^ ((d : ℝ) / 4) by ring,
    ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add hgrad hslice

end E7
end QSH
