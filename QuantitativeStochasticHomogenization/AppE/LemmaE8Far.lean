import QuantitativeStochasticHomogenization.AppE.LemmaE8Column
import QuantitativeStochasticHomogenization.AppE.LemmaE8Holder
import QuantitativeStochasticHomogenization.Ch03.Sec03.WeakRestriction

/-!
# Appendix E: Lemma E.8, (E.28) — `u ∈ H¹_par` away from the pole down to `t = 0`

Armstrong–Kuusi–Mourrat, Lemma E.8 (AKM.txt 30603-30660), Step 1 of the proof (AKM.txt
30671-30676): "This, in turn, gives by Lemma E.4 and Proposition E.3 that the norm of u_δ in the
spaces indicated in (E.28) is uniformly bounded in δ. This implies that there is a u satisfying
(E.28) ...".

The two `H¹_par` clauses of (E.28) at the pole `0`, as the body of `lemmaE8_statement` at `y = 0` states them
(local in space, AKM.txt 18748-18754):
* on `B_R × [t₀, t₁]` with `0 < t₀ < t₁`: the witness of the equation (`IsHalfSpaceParabolicSolution`);
* on `(B_R \ B̄_ε) × (0, t₁]` (`limit_far_H1`): the gradient energy of `u_δ` there is bounded
  uniformly in `δ` by the first term of (E.35), since the weight `ψ_{α,δ}` is bounded below away
  from the pole (`uDelta_energy_le_far`); it passes to the limit by the `liminf` of Step 1
  (`limit_energy_far`); `u` is bounded there by (E.30).
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

namespace E8

variable {d : ℕ}

/-- The weight constant away from the pole: `m(α, ε') = min(1, (αε'²/4)ᵈ/d! · 2^{-d/2})`. -/
def farWeight (d : ℕ) (α ε' : ℝ) : ℝ :=
  min 1 ((α * ε' ^ 2 / 4) ^ d / d.factorial * 2 ^ (-(d : ℝ) / 2))

theorem farWeight_pos {α ε' : ℝ} (hα : 0 < α) (hε' : 0 < ε') : 0 < farWeight d α ε' :=
  lt_min one_pos (by positivity)

/-- `ψ_{α,δ}(τ, x) ⩾ m(α, ε')` when `|x| ⩾ ε'` (`rpow_mul_exp_ge'`). -/
theorem farWeight_le_greenWeight {α δ τ ε' : ℝ} (hα : 0 ≤ α) (hε' : 0 ≤ ε')
    (hs : 0 < τ + δ ^ 2) {x : Vec d} (hx : ε' ≤ euclideanNorm x) :
    farWeight d α ε' ≤ greenWeight d α δ τ x := by
  have he : ε' ^ 2 ≤ euclideanSq x := by
    have hn : euclideanNorm x ^ 2 = euclideanSq x := Real.sq_sqrt (euclideanSq_nonneg' _)
    rw [← hn]
    exact pow_le_pow_left₀ hε' hx 2
  refine (rpow_mul_exp_ge' (by positivity) hs).trans ?_
  unfold greenWeight
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.rpow_nonneg hs.le _)
  rw [div_div]
  gcongr

/-- **The energy of `u_δ` away from the pole down to `t = 0`, uniformly in `δ ⩽ 1`** (the
`L²(∇)` part of the second space in (E.28)): from the first term of (E.35), since
`ψ_{α,δ} ⩾ m(α, ε')` where `|x| ⩾ ε'`. -/
theorem uDelta_energy_le_far {δ α C R ε' : ℝ} (hα : 0 < α) (hC : 0 ≤ C) (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1) (hε' : 0 < ε') (hR : R ≤ 1 / δ) {S : Set (Vec d)} (hSm : MeasurableSet S)
    (hSR : S ⊆ ball (0 : Vec d) R) (hS : ∀ x ∈ S, ε' ≤ euclideanNorm x)
    {u : PDE.ParH1Function (ball (0 : Vec d) (1 / δ)) (Ici 0)}
    (hE : ∀ t : ℝ, 0 < t →
        eLpNorm (fun z => greenWeight d α δ z.2 z.1 * euclideanNorm (u.grad z)) 2
            (volume.restrict (ball (0 : Vec d) (1 / δ) ×ˢ Ioo 0 t)) +
          eLpNorm (fun x => u.toFun (x, t) * greenWeight d α δ t x) 2
            (volume.restrict (ball (0 : Vec d) (1 / δ))) ≤
        ENNReal.ofReal (C * 2 * (t + δ ^ 2) ^ ((d : ℝ) / 4))) {t₁ : ℝ} :
    ∫⁻ z in S ×ˢ Ioc 0 t₁, ENNReal.ofReal (euclideanSq (u.grad z)) ≤
      ENNReal.ofReal ((farWeight d α ε' ^ 2)⁻¹ * (C * 2 * (|t₁| + 3) ^ ((d : ℝ) / 4)) ^ 2) := by
  set T : ℝ := |t₁| + 1
  have hT : 0 < T := by simp only [T]; positivity
  set g : Vec d × ℝ → ℝ := fun z => greenWeight d α δ z.2 z.1 * euclideanNorm (u.grad z)
  set big := ball (0 : Vec d) (1 / δ) ×ˢ Ioo 0 T
  have hg : eLpNorm g 2 (volume.restrict big) ≤
      ENNReal.ofReal (C * 2 * (T + δ ^ 2) ^ ((d : ℝ) / 4)) := le_self_add.trans (hE T hT)
  set c : ℝ := farWeight d α ε'
  have hc0 : 0 < c := farWeight_pos hα hε'
  have hSbig : S ×ˢ Ioc 0 t₁ ⊆ big := by
    refine prod_mono (fun y hy => ?_) fun τ hτ => ⟨hτ.1, by
      simp only [T]; linarith [hτ.2, le_abs_self t₁]⟩
    have hy' : euclideanNorm (y - 0) < R := hSR hy
    show euclideanNorm (y - 0) < 1 / δ
    linarith
  have hSm' : MeasurableSet (S ×ˢ Ioc 0 t₁) := hSm.prod measurableSet_Ioc
  have hpt : ∀ z ∈ S ×ˢ Ioc 0 t₁, ENNReal.ofReal (euclideanSq (u.grad z)) ≤
      ENNReal.ofReal ((c ^ 2)⁻¹) * ENNReal.ofReal (g z ^ 2) := by
    intro z hz
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hs : 0 < z.2 + δ ^ 2 := by nlinarith [hz.2.1]
    have hw : c ≤ greenWeight d α δ z.2 z.1 :=
      farWeight_le_greenWeight hα.le hε'.le hs (hS _ hz.1)
    have hw2 : c ^ 2 ≤ greenWeight d α δ z.2 z.1 ^ 2 := pow_le_pow_left₀ hc0.le hw 2
    have hn : euclideanNorm (u.grad z) ^ 2 = euclideanSq (u.grad z) :=
      Real.sq_sqrt (euclideanSq_nonneg' _)
    have hs0 : 0 ≤ euclideanSq (u.grad z) := euclideanSq_nonneg' _
    simp only [g, mul_pow, hn]
    calc euclideanSq (u.grad z) = (c ^ 2)⁻¹ * (c ^ 2 * euclideanSq (u.grad z)) := by
          field_simp
      _ ≤ (c ^ 2)⁻¹ * (greenWeight d α δ z.2 z.1 ^ 2 * euclideanSq (u.grad z)) := by gcongr
  have hgm : AEStronglyMeasurable g (volume.restrict big) :=
    aestronglyMeasurable_of_eLpNorm_ne_top (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hg)
  have hb0 : 0 ≤ C * 2 * (T + δ ^ 2) ^ ((d : ℝ) / 4) := by
    have : 0 < T + δ ^ 2 := by positivity
    positivity
  calc ∫⁻ z in S ×ˢ Ioc 0 t₁, ENNReal.ofReal (euclideanSq (u.grad z))
      ≤ ∫⁻ z in S ×ˢ Ioc 0 t₁, ENNReal.ofReal ((c ^ 2)⁻¹) * ENNReal.ofReal (g z ^ 2) :=
        setLIntegral_mono' hSm' hpt
    _ ≤ ∫⁻ z in big, ENNReal.ofReal ((c ^ 2)⁻¹) * ENNReal.ofReal (g z ^ 2) :=
        lintegral_mono_set hSbig
    _ = ENNReal.ofReal ((c ^ 2)⁻¹) * eLpNorm g 2 (volume.restrict big) ^ 2 := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_ofReal_sq_eq _ hgm]
    _ ≤ ENNReal.ofReal ((c ^ 2)⁻¹) *
          ENNReal.ofReal (C * 2 * (T + δ ^ 2) ^ ((d : ℝ) / 4)) ^ 2 := by gcongr
    _ = ENNReal.ofReal ((c ^ 2)⁻¹ * (C * 2 * (T + δ ^ 2) ^ ((d : ℝ) / 4)) ^ 2) := by
        rw [← ENNReal.ofReal_pow hb0, ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have hT2 : T + δ ^ 2 ≤ |t₁| + 3 := by simp only [T]; nlinarith
        have h4 := Real.rpow_le_rpow (by positivity) hT2 (by positivity : 0 ≤ (d : ℝ) / 4)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb0
          (mul_le_mul_of_nonneg_left h4 (by positivity)) 2) (by positivity)

/-- `(0, t₁] ⊆ ⋃ₙ [1/(n+1), t₁]`, an increasing union. -/
theorem Ioc_subset_iUnion_Icc (t₁ : ℝ) :
    Ioc 0 t₁ ⊆ ⋃ n : ℕ, Icc (1 / ((n : ℝ) + 1)) t₁ := by
  intro τ hτ
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hτ.1
  exact mem_iUnion.2 ⟨n, hn.le, hτ.2⟩

theorem monotone_Icc_one_div (t₁ : ℝ) :
    Monotone fun n : ℕ => Icc (1 / ((n : ℝ) + 1)) t₁ := by
  intro m n hmn
  refine Icc_subset_Icc_left (one_div_le_one_div_of_le (by positivity) ?_)
  have : (m : ℝ) ≤ n := Nat.cast_le.2 hmn
  linarith

/-- **The energy bound away from the pole passes to the limit `u`**: on `U × (0, t₁]` with `U`
open, `U ⊆ B_R`, `|x| ⩾ ε'` on `U`, from the `liminf` of Step 1 and `uDelta_energy_le_far`. -/
theorem limit_energy_far {Λ α C : ℝ} (hα : 0 < α) (hC : 0 ≤ C) (δs : ℕ → ℝ)
    (hδs : ∀ k, 0 < δs k) (hlim : Tendsto δs atTop (𝓝 0)) (hδ2 : ∀ k, δs k ≤ 1 / 2)
    (a : CoefficientField d Λ)
    (us : ∀ k, PDE.ParH1Function (ball (0 : Vec d) (1 / δs k)) (Ici 0))
    (hU : ∀ k, IsUDelta Λ α C (hδs k) a (us k)) (Du : Vec d × ℝ → Vec d)
    (hen : ∀ U : Set (Vec d), IsOpen U → Bornology.IsBounded U → ∀ t₀ t₁ : ℝ, 0 < t₀ →
      ∫⁻ z in U ×ˢ Icc t₀ t₁, ENNReal.ofReal (euclideanSq (Du z)) ≤
        liminf (fun k => ∫⁻ z in U ×ˢ Icc t₀ t₁, ENNReal.ofReal (euclideanSq ((us k).grad z)))
          atTop)
    {U : Set (Vec d)} (hUo : IsOpen U) {R ε' : ℝ} (hR : 0 < R) (hε' : 0 < ε')
    (hUR : U ⊆ ball (0 : Vec d) R) (hUε : ∀ x ∈ U, ε' ≤ euclideanNorm x) (t₁ : ℝ) :
    ∫⁻ z in U ×ˢ Ioc 0 t₁, ENNReal.ofReal (euclideanSq (Du z)) ≤
      ENNReal.ofReal ((farWeight d α ε' ^ 2)⁻¹ * (C * 2 * (|t₁| + 3) ^ ((d : ℝ) / 4)) ^ 2) := by
  set B := ENNReal.ofReal ((farWeight d α ε' ^ 2)⁻¹ * (C * 2 * (|t₁| + 3) ^ ((d : ℝ) / 4)) ^ 2)
  have hUb : Bornology.IsBounded U := (isBounded_ball 0 R).subset hUR
  have hev : ∀ᶠ k in atTop, δs k ≤ 1 / R :=
    (hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / R by positivity))).mono fun k hk => hk.le
  have hpiece : ∀ n : ℕ, ∫⁻ z in U ×ˢ Icc (1 / ((n : ℝ) + 1)) t₁,
      ENNReal.ofReal (euclideanSq (Du z)) ≤ B := by
    intro n
    refine (hen U hUo hUb _ t₁ (by positivity)).trans (liminf_le_of_frequently_le' ?_)
    refine (hev.mono fun k hk => ?_).frequently
    have hRk : R ≤ 1 / δs k := by
      rw [le_div_iff₀ (hδs k)]
      rw [le_div_iff₀ hR] at hk
      linarith
    have hsub' : U ×ˢ Icc (1 / ((n : ℝ) + 1)) t₁ ⊆ U ×ˢ Ioc 0 t₁ := fun z hz =>
      ⟨hz.1, lt_of_lt_of_le (by positivity) hz.2.1, hz.2.2⟩
    refine (lintegral_mono_set hsub').trans ?_
    exact uDelta_energy_le_far hα hC (hδs k).le (by linarith [hδ2 k]) hε' hRk
      hUo.measurableSet hUR hUε (hU k).2.2.2
  have hsub : U ×ˢ Ioc 0 t₁ ⊆ ⋃ n : ℕ, U ×ˢ Icc (1 / ((n : ℝ) + 1)) t₁ := by
    rintro z ⟨hz1, hz2⟩
    obtain ⟨n, hn⟩ := mem_iUnion.1 (Ioc_subset_iUnion_Icc t₁ hz2)
    exact mem_iUnion.2 ⟨n, hz1, hn⟩
  have hdir : Directed (· ⊆ ·) fun n : ℕ => U ×ˢ Icc (1 / ((n : ℝ) + 1)) t₁ :=
    Monotone.directed_le fun m n hmn => prod_mono subset_rfl (monotone_Icc_one_div t₁ hmn)
  refine (lintegral_mono_set hsub).trans ?_
  rw [setLIntegral_iUnion_of_directed _ hdir]
  exact iSup_le hpiece

/-- The spatial gradient `Du` of a solution in `(0, ∞) × ℝ^d` is a.e. strongly measurable on
`B_R × (0, t₁]` (from the witnesses on the `B_R × [1/(n+1), |t₁| + 2]`). -/
theorem aestronglyMeasurable_grad_of_sol {Λ : ℝ} {a : CoefficientField d Λ}
    {u : Vec d × ℝ → ℝ} {Du : Vec d × ℝ → Vec d} (hsol : IsHalfSpaceParabolicSolution a u Du)
    (i : Fin d) {R : ℝ} (hR : 0 < R) (t₁ : ℝ) :
    AEStronglyMeasurable (fun z => Du z i)
      (volume.restrict (ball (0 : Vec d) R ×ˢ Ioc 0 t₁)) := by
  set T : ℝ := |t₁| + 2
  have hpiece : ∀ n : ℕ, AEStronglyMeasurable (fun z => Du z i)
      (volume.restrict (ball (0 : Vec d) R ×ˢ Icc (1 / ((n : ℝ) + 1)) T)) := by
    intro n
    have hn1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    obtain ⟨v, hv, -⟩ := hsol R hR (1 / ((n : ℝ) + 1)) T (by positivity)
      (by simp only [T]; linarith [abs_nonneg t₁])
    refine (v.gradMemL2 i).aestronglyMeasurable.congr ?_
    exact (ae_restrict_iff' ((isOpen_ball' 0 R).measurableSet.prod measurableSet_Icc)).2
      (Eventually.of_forall fun z hz => by simp only [(hv z hz).2])
  have hU : AEStronglyMeasurable (fun z => Du z i)
      (volume.restrict (⋃ n : ℕ, ball (0 : Vec d) R ×ˢ Icc (1 / ((n : ℝ) + 1)) T)) :=
    aestronglyMeasurable_iUnion_iff.2 hpiece
  refine hU.mono_measure (Measure.restrict_mono ?_ le_rfl)
  rintro z ⟨hz1, hz2⟩
  obtain ⟨n, hn⟩ := mem_iUnion.1 (Ioc_subset_iUnion_Icc t₁ hz2)
  exact mem_iUnion.2 ⟨n, hz1, hn.1, by simp only [T]; linarith [hn.2, le_abs_self t₁]⟩

/-- `|u(x, t)| ⩽ K m(α, ε)⁻¹` for `|x| ⩾ ε` and `t > 0`, from the Gaussian bound (E.30). -/
theorem gauss_le_far {α K ε t : ℝ} (hα : 0 < α) (hε : 0 < ε) (hK : 0 ≤ K) (ht : 0 < t)
    {x : Vec d} (hx : ε ≤ euclideanNorm x) :
    K * t ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq (x - 0) / (4 * t)) ≤
      K * (farWeight d α ε)⁻¹ := by
  have hw := farWeight_le_greenWeight (δ := 0) (τ := t) hα.le hε.le (by simpa using ht) hx
  have hm := farWeight_pos (d := d) hα hε
  unfold greenWeight at hw
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hw
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hK
  rw [sub_zero, le_inv_comm₀ (by positivity) hm]
  calc farWeight d α ε ≤ t ^ ((d : ℝ) / 2) * Real.exp (α * euclideanSq x / (4 * t)) := hw
    _ = (t ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq x / (4 * t)))⁻¹ := by
        rw [mul_inv, ← Real.rpow_neg ht.le, ← Real.exp_neg]
        ring_nf

/-- `B_R \ B̄_ε` is open. -/
theorem isOpen_ball_diff_closed (R ε : ℝ) :
    IsOpen (ball (0 : Vec d) R \ {x : Vec d | euclideanNorm (x - 0) ≤ ε}) := by
  refine (isOpen_ball' 0 R).sdiff ?_
  exact isClosed_le ((Real.continuous_sqrt.comp (by
    unfold euclideanSq dot; fun_prop)).comp (continuous_id.sub continuous_const))
    continuous_const

theorem le_norm_of_mem_ball_diff {R ε : ℝ} {x : Vec d}
    (hx : x ∈ ball (0 : Vec d) R \ {x : Vec d | euclideanNorm (x - 0) ≤ ε}) :
    ε ≤ euclideanNorm x := by
  have h : ¬ euclideanNorm (x - 0) ≤ ε := hx.2
  rw [sub_zero] at h
  exact (not_le.1 h).le

/-- **(E.28), the `H¹_par` clause away from the pole down to `t = 0`** (pole `0`): for `u`
continuous on `ℝ^d × (0, ∞)` with the Gaussian bound (E.30) for one `α > 0`, a weak gradient `Du`
of `u(t, ·)` for a.e. `t > 0`, solving the equation (for the measurability of `Du`), and with
finite gradient energy on `(B_R \ B̄_ε) × (0, t₁]`, `u` restricts to an element of
`H¹_par((0, t₁] × (B_R \ B̄_ε))` with gradient `Du`. -/
theorem limit_far_H1 {Λ α K : ℝ} (hα : 0 < α) (hK : 0 ≤ K) {a : CoefficientField d Λ}
    {u : Vec d × ℝ → ℝ} {Du : Vec d × ℝ → Vec d} (hcont : ContinuousOn u (univ ×ˢ Ioi 0))
    (hbd : ∀ t : ℝ, 0 < t → ∀ x : Vec d,
      |u (x, t)| ≤ K * t ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq (x - 0) / (4 * t)))
    (hgr : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      HasWeakGradient univ (PDE.parSlice u t) (PDE.parSlice Du t))
    (hsol : IsHalfSpaceParabolicSolution a u Du) {R ε t₁ : ℝ} (hR : 0 < R) (hε : 0 < ε)
    (hE : ∫⁻ z in (ball (0 : Vec d) R \ {x : Vec d | euclideanNorm (x - 0) ≤ ε}) ×ˢ Ioc 0 t₁,
      ENNReal.ofReal (euclideanSq (Du z)) ≠ ⊤) :
    ∃ v : PDE.ParH1Function (ball (0 : Vec d) R \ {x : Vec d | euclideanNorm (x - 0) ≤ ε})
        (Ioc 0 t₁),
      ∀ z ∈ (ball (0 : Vec d) R \ {x : Vec d | euclideanNorm (x - 0) ≤ ε}) ×ˢ Ioc 0 t₁,
        v.toFun z = u z ∧ v.grad z = Du z := by
  set U : Set (Vec d) := ball (0 : Vec d) R \ {x : Vec d | euclideanNorm (x - 0) ≤ ε} with hUdef
  have hUR : U ⊆ ball (0 : Vec d) R := sdiff_subset
  have hUε : ∀ x ∈ U, ε ≤ euclideanNorm x := fun x hx => le_norm_of_mem_ball_diff hx
  have hUo : IsOpen U := isOpen_ball_diff_closed R ε
  have hUm : MeasurableSet U := hUo.measurableSet
  set G : ℝ := K * (farWeight d α ε)⁻¹
  have hG : ∀ z ∈ U ×ˢ Ioc 0 t₁, |u z| ≤ G := fun z hz =>
    (hbd z.2 hz.2.1 z.1).trans (gauss_le_far hα hε hK hz.2.1 (hUε _ hz.1))
  have hSm : MeasurableSet (U ×ˢ Ioc 0 t₁) := hUm.prod measurableSet_Ioc
  have hSsub : U ×ˢ Ioc 0 t₁ ⊆ univ ×ˢ Ioi 0 := prod_mono (subset_univ _) Ioc_subset_Ioi_self
  have hfin : volume (U ×ˢ Ioc 0 t₁) ≠ ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top (ne_top_of_le_ne_top (volume_ball_ne_top' 0 R)
      (measure_mono hUR)) (by simp)
  have : IsFiniteMeasure (volume.restrict (U ×ˢ Ioc 0 t₁)) :=
    isFiniteMeasure_restrict.2 hfin
  -- `u ∈ L²`
  have hmL2 : MemLp u 2 (volume.restrict (U ×ˢ Ioc 0 t₁)) := by
    refine MemLp.of_bound ((hcont.mono hSsub).aestronglyMeasurable hSm) G ?_
    exact (ae_restrict_iff' hSm).2 (Eventually.of_forall fun z hz => by
      rw [Real.norm_eq_abs]; exact hG z hz)
  -- `Du ∈ L²`
  have hgL2 : ∀ i : Fin d, MemLp (fun z => Du z i) 2 (volume.restrict (U ×ˢ Ioc 0 t₁)) := by
    intro i
    have hm : AEStronglyMeasurable (fun z => Du z i) (volume.restrict (U ×ˢ Ioc 0 t₁)) :=
      (aestronglyMeasurable_grad_of_sol hsol i hR t₁).mono_measure
        (Measure.restrict_mono (prod_mono hUR subset_rfl) le_rfl)
    have h2 : eLpNorm (fun z => Du z i) 2 (volume.restrict (U ×ˢ Ioc 0 t₁)) ^ 2 ≠ ⊤ := by
      rw [← lintegral_ofReal_sq_eq _ hm]
      refine ne_top_of_le_ne_top hE (lintegral_mono fun z => ENNReal.ofReal_le_ofReal ?_)
      unfold euclideanSq dot
      rw [sq]
      exact Finset.single_le_sum (f := fun j => Du z j * Du z j) (fun j _ => mul_self_nonneg _)
        (Finset.mem_univ i)
    have hlt : eLpNorm (fun z => Du z i) 2 (volume.restrict (U ×ˢ Ioc 0 t₁)) < ⊤ :=
      lt_top_iff_ne_top.2 fun h => h2 (by rw [h]; rfl)
    exact hlt
  -- the slices have weak gradients for a.e. `t`
  have hsg : ∀ᵐ t ∂(volume.restrict (Ioc 0 t₁)),
      PDE.HasWeakGradientOn U (PDE.parSlice u t) (PDE.parSlice Du t) := by
    refine (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hgr).mono fun t ht => ?_
    have h := HasWeakGradient.mono_univ (U := U) ht
    intro i φ hφ hc hs
    simpa only [coordinateDerivative, unitVector, PDE.basisVec] using (h i).2.2 φ ⟨hφ, hc, hs⟩
  -- the slices are in `L²_loc`
  have hsl : ∀ t ∈ Ioc 0 t₁, ∀ K' : Set (Vec d), IsCompact K' → K' ⊆ U →
      MemLp (PDE.parSlice u t) 2 (volume.restrict K') := by
    intro t ht K' hK' hK'U
    have : IsFiniteMeasure (volume.restrict K') :=
      isFiniteMeasure_restrict.2 hK'.measure_lt_top.ne
    have hc : Continuous fun x : Vec d => u (x, t) :=
      hcont.comp_continuous (continuous_id.prodMk continuous_const)
        fun x => ⟨mem_univ _, ht.1⟩
    refine MemLp.of_bound hc.aestronglyMeasurable G ?_
    exact (ae_restrict_iff' hK'.measurableSet).2 (Eventually.of_forall fun x hx => by
      rw [Real.norm_eq_abs]; exact hG (x, t) ⟨hK'U hx, ht⟩)
  -- weak continuity in time
  have hwc : ∀ ψ : Vec d → ℝ, PDE.IsL2c U ψ →
      ContinuousOn (fun t => ∫ x in U, u (x, t) * ψ x) (Ioc 0 t₁) := by
    intro ψ hψ
    have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2
      (ne_top_of_le_ne_top (volume_ball_ne_top' 0 R) (measure_mono hUR))
    have hψi : Integrable ψ (volume.restrict U) :=
      hψ.1.integrable (by norm_num)
    refine continuousOn_of_dominated (bound := fun x => G * |ψ x|) ?_ ?_
      (hψi.abs.const_mul G) ?_
    · intro t ht
      have hc : Continuous fun x : Vec d => u (x, t) :=
        hcont.comp_continuous (continuous_id.prodMk continuous_const)
          fun x => ⟨mem_univ _, ht.1⟩
      exact hc.aestronglyMeasurable.mul hψi.aestronglyMeasurable
    · intro t ht
      refine (ae_restrict_iff' hUm).2 (Eventually.of_forall fun x hx => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hG (x, t) ⟨hx, ht⟩) (abs_nonneg _)
    · refine Eventually.of_forall fun x => ?_
      refine ContinuousOn.mul ?_ continuousOn_const
      exact hcont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun t ht => ⟨mem_univ _, ht.1⟩
  exact ⟨⟨u, Du, hmL2, hgL2, hsg, hsl, hwc⟩, fun z _ => ⟨rfl, rfl⟩⟩

/-- **(E.28) for the limit at the pole `0`**: for every `ε > 0`, `u ∈ H¹_par` on every
`B_R × [t₀, t₁]` with `ε² < t₀ < t₁` (the witnesses of the equation, Step 1), on every
`(B_R \ B̄_ε) × (0, t₁]` (`limit_far_H1`, `limit_energy_far`), with gradient `Du`, and
`u ∈ C^{0,β'}_par((ℝ^d × (0, ∞)) \ (B_ε × (0, ε²)))` with `β' = min γ₃ ½`
(`limit_isParabolicHolder`). AKM.txt 30671-30676. -/
theorem limit_E28 {Λ γ₃ CE α C K : ℝ} (hγ₃ : 0 < γ₃) (hC : propositionE3_balls_inner d Λ γ₃ CE)
    (hα : 0 < α) (hC0 : 0 ≤ C) (hK : 0 ≤ K) (δs : ℕ → ℝ) (hδs : ∀ k, 0 < δs k)
    (hlim : Tendsto δs atTop (𝓝 0)) (hδ2 : ∀ k, δs k ≤ 1 / 2) (a : CoefficientField d Λ)
    (us : ∀ k, PDE.ParH1Function (ball (0 : Vec d) (1 / δs k)) (Ici 0))
    (hU : ∀ k, IsUDelta Λ α C (hδs k) a (us k)) (u : Vec d × ℝ → ℝ) (Du : Vec d × ℝ → Vec d)
    (hconv : ∀ K ⊆ univ ×ˢ Ioi (0 : ℝ), IsCompact K →
      TendstoUniformlyOn (fun k => HolderRep.holderRep (us k).toFun) u atTop K)
    (hcont : ContinuousOn u (univ ×ˢ Ioi 0)) (hsol : IsHalfSpaceParabolicSolution a u Du)
    (hgr : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      HasWeakGradient univ (PDE.parSlice u t) (PDE.parSlice Du t))
    (hen : ∀ U : Set (Vec d), IsOpen U → Bornology.IsBounded U → ∀ t₀ t₁ : ℝ, 0 < t₀ →
      ∫⁻ z in U ×ˢ Icc t₀ t₁, ENNReal.ofReal (euclideanSq (Du z)) ≤
        liminf (fun k => ∫⁻ z in U ×ˢ Icc t₀ t₁, ENNReal.ofReal (euclideanSq ((us k).grad z)))
          atTop)
    (hbd : ∀ t : ℝ, 0 < t → ∀ x : Vec d,
      |u (x, t)| ≤ K * t ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq (x - 0) / (4 * t))) :
    ∀ ε : ℝ, 0 < ε →
      (∀ R : ℝ, 0 < R → ∀ t₀ t₁ : ℝ, ε ^ 2 < t₀ → t₀ < t₁ →
        ∃ v : PDE.ParH1Function (ball (0 : Vec d) R) (Icc t₀ t₁),
          ∀ z ∈ ball (0 : Vec d) R ×ˢ Icc t₀ t₁, v.toFun z = u z ∧ v.grad z = Du z) ∧
      (∀ R : ℝ, 0 < R → ∀ t₁ : ℝ, 0 < t₁ →
        ∃ v : PDE.ParH1Function (ball (0 : Vec d) R \ {x : Vec d | euclideanNorm (x - 0) ≤ ε})
            (Ioc 0 t₁),
          ∀ z ∈ (ball (0 : Vec d) R \ {x : Vec d | euclideanNorm (x - 0) ≤ ε}) ×ˢ Ioc 0 t₁,
            v.toFun z = u z ∧ v.grad z = Du z) ∧
      IsParabolicHolder (min γ₃ (1 / 2))
        ((univ ×ˢ Ioi 0) \ (ball (0 : Vec d) ε ×ˢ Ioo 0 (ε ^ 2))) u := by
  intro ε hε
  refine ⟨fun R hR t₀ t₁ ht₀ ht => ?_, fun R hR t₁ _ => ?_,
    limit_isParabolicHolder hγ₃ hC hα δs hδs hlim a us hU u hconv hcont hε⟩
  · obtain ⟨v, hv, -⟩ := hsol R hR t₀ t₁ (lt_of_le_of_lt (sq_nonneg ε) ht₀) ht
    exact ⟨v, hv⟩
  · have hUR : ball (0 : Vec d) R \ {x : Vec d | euclideanNorm (x - 0) ≤ ε} ⊆ ball 0 R :=
      sdiff_subset
    exact limit_far_H1 hα hK hcont hbd hgr hsol hR hε (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (limit_energy_far hα hC0 δs hδs hlim hδ2 a us hU Du hen (isOpen_ball_diff_closed R ε) hR hε
        hUR (fun x hx => le_norm_of_mem_ball_diff hx) t₁))

end E8

end QSH
