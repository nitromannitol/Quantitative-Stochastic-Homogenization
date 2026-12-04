import QuantitativeStochasticHomogenization.AppA.OsNotation

/-!
# A `(1 + δ)` form of Lemma A.7

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Appendix A, Lemma A.7, used in the proof of Theorem 11.4, where the factor `2` of (A.9) would
multiply a quantity that is not small.

Let `ρ(U) ∈ [0, K]` be a random variable for every cube `U`, measurable for a family of
σ-algebras with a unit range of dependence, with a law invariant under the translations of `ℤ^d`
and subadditive along the triadic subdivision. Then for every `δ ∈ (0, 1]` and `m, n ∈ ℕ`,
`ρ(□_{n+m+1}) ≤ (1 + δ) E[ρ(□_n)] + O_1(K δ⁻¹ 3^{-md})`
(`osBound_triadicCube_sub_one_add_mul_integral`). The proof is that of
`osBound_triadicCube_sub_two_integral`, with `K⁻¹` replaced by `δ K⁻¹` in the Laplace transform:
for `x ∈ [0, δ] ⊆ [0, 1]` one has `exp x ≤ 1 + x + x² ≤ 1 + (1 + δ) x`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace QSH

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- A `(1 + δ)` form of Lemma A.7: under the hypotheses of
`osBound_triadicCube_sub_two_integral`, for every `δ ∈ (0, 1]` and `m, n ∈ ℕ`,
`ρ(□_{n+m+1}) ≤ (1 + δ) E[ρ(□_n)] + O_1(K δ⁻¹ 3^{-md})`. -/
theorem osBound_triadicCube_sub_one_add_mul_integral [IsProbabilityMeasure P] {d : ℕ}
    {F : Set (Vec d) → MeasurableSpace Ω} (hF : HasUnitRange P F) (hmono : Monotone F)
    (hFle : ∀ U, F U ≤ (inferInstance : MeasurableSpace Ω)) {ρ : Set (Vec d) → Ω → ℝ} {K : ℝ}
    (hK : 0 < K) (hmeas : ∀ (c : Vec d) (R : ℝ), Measurable[F (cube c R)] (ρ (cube c R)))
    (hbd : ∀ (c : Vec d) (R : ℝ) (ω : Ω), 0 ≤ ρ (cube c R) ω ∧ ρ (cube c R) ω ≤ K)
    (hstat : ∀ (z : LatticeIndex d) (c : Vec d) (R : ℝ),
      IdentDistrib (ρ (cube (c + latticeShift z) R)) (ρ (cube c R)) P P)
    (hsub : ∀ (c : Vec d) (N k : ℕ) (ω : Ω), ρ (cube c ((3 : ℝ) ^ (N + k))) ω ≤
      ((3 : ℝ) ^ (k * d))⁻¹ * ∑ j : Fin d → Fin (3 ^ k),
        ρ (cube (c + (3 : ℝ) ^ N • triadicOffset k j) ((3 : ℝ) ^ N)) ω)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (m n : ℕ) :
    OsBound P (fun ω => ρ (triadicCube d (n + m + 1)) ω -
      (1 + δ) * ∫ ω', ρ (triadicCube d n) ω' ∂P) 1 (K / (δ * 3 ^ (m * d))) := by
  classical
  rw [triadicCube_eq_cube, triadicCube_eq_cube]
  set k : ℕ := m + 1 with hkdef
  set R : ℝ := (3 : ℝ) ^ n with hRdef
  have hR : 0 < R := by positivity
  set ρj : (Fin d → Fin (3 ^ k)) → Ω → ℝ :=
    fun j => ρ (cube (0 + (3 : ℝ) ^ n • triadicOffset k j) R) with hρjdef
  have hρjm : ∀ j, Measurable (ρj j) := fun j => (hmeas _ _).mono (hFle _) le_rfl
  have hρ0m : Measurable (ρ (cube 0 R)) := (hmeas _ _).mono (hFle _) le_rfl
  have hId : ∀ j, IdentDistrib (ρj j) (ρ (cube 0 R)) P P := by
    intro j
    obtain ⟨z, hz⟩ := exists_latticeShift_eq_triadicOffset n k j
    have h := hstat z 0 R
    rw [hz] at h
    exact h
  set E0 : ℝ := ∫ ω, ρ (cube 0 R) ω ∂P with hE0def
  obtain ⟨a, hadef⟩ : ∃ a : ℝ, a = δ * K⁻¹ := ⟨_, rfl⟩
  have hKi : 0 < a := by rw [hadef]; positivity
  have haK : a * K = δ := by rw [hadef, mul_assoc, inv_mul_cancel₀ hK.ne', mul_one]
  have haρ : ∀ (c : Vec d) (R' : ℝ) (ω : Ω), a * ρ (cube c R') ω ≤ δ := fun c R' ω =>
    haK ▸ mul_le_mul_of_nonneg_left (hbd c R' ω).2 hKi.le
  have hexpb : ∀ (c : Vec d) (R' : ℝ) (ω : Ω),
      Real.exp (a * ρ (cube c R') ω) ≤ 1 + (1 + δ) * (a * ρ (cube c R') ω) := by
    intro c R' ω
    have hy0 : 0 ≤ a * ρ (cube c R') ω := mul_nonneg hKi.le (hbd c R' ω).1
    have hy1 : a * ρ (cube c R') ω ≤ δ := haρ c R' ω
    have h := Real.abs_exp_sub_one_sub_id_le (x := a * ρ (cube c R') ω)
      (by rw [abs_of_nonneg hy0]; linarith)
    have hy2 : (a * ρ (cube c R') ω) ^ 2 ≤ δ * (a * ρ (cube c R') ω) := by nlinarith
    linarith [(abs_le.1 h).2]
  set M : ℝ := ∫ ω, Real.exp (a * ρ (cube 0 R) ω) ∂P with hMdef
  have hρ0i : Integrable (ρ (cube 0 R)) P :=
    Integrable.of_bound hρ0m.aestronglyMeasurable K (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hbd 0 R ω).1]
      exact (hbd 0 R ω).2)
  have hexp0i : Integrable (fun ω => Real.exp (a * ρ (cube 0 R) ω)) P :=
    Integrable.of_bound (measurable_const.mul hρ0m).exp.aestronglyMeasurable (Real.exp 1)
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        refine Real.exp_le_exp.2 ?_
        linarith [haρ 0 R ω])
  have hM : M ≤ Real.exp ((1 + δ) * a * E0) := by
    have hlin : Integrable (fun ω => 1 + (1 + δ) * (a * ρ (cube 0 R) ω)) P :=
      (integrable_const 1).add ((hρ0i.const_mul a).const_mul (1 + δ))
    calc M ≤ ∫ ω, (1 + (1 + δ) * (a * ρ (cube 0 R) ω)) ∂P :=
          integral_mono hexp0i hlin (hexpb 0 R)
      _ = 1 + (1 + δ) * a * E0 := by
          rw [integral_add (integrable_const 1) ((hρ0i.const_mul a).const_mul (1 + δ)),
            integral_const_mul, integral_const_mul, ← hE0def]
          simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
          ring
      _ ≤ Real.exp ((1 + δ) * a * E0) := by linarith [Real.add_one_le_exp ((1 + δ) * a * E0)]
  have hM0 : 0 < M := integral_exp_pos hexp0i
  -- the colour classes
  set κ := Fin d → ZMod 3
  set col : (Fin d → Fin (3 ^ k)) → κ := fun j i => ((j i : ℕ) : ZMod 3) with hcoldef
  set S : κ → Finset (Fin d → Fin (3 ^ k)) := fun c => Finset.univ.filter fun j => col j = c
    with hSdef
  have hclass : ∀ c : κ, ∫ ω, Real.exp (a * ∑ j ∈ S c, ρj j ω) ∂P = M ^ (S c).card := by
    intro c
    have hind : iIndepFun (fun j : S c => ρj j) P := by
      refine iIndepFun_of_separated hF hmono
        (U := fun j : S c => cube (0 + (3 : ℝ) ^ n • triadicOffset k j.1) R)
        (fun j => measurableSet_cube _ _) ?_ (fun j => hmeas _ _)
      intro j j' hjj
      have hcj : col j.1 = c := (Finset.mem_filter.mp j.2).2
      have hcj' : col j'.1 = c := (Finset.mem_filter.mp j'.2).2
      exact separatedByUnit_triadicOffset (fun h => hjj (Subtype.ext h)) (hcj.trans hcj'.symm) 0
    have hmgf := hind.mgf_sum (fun j => hρjm j) (Finset.univ : Finset (S c)) (t := a)
    have hlhs : mgf (∑ j : S c, ρj j) P a = ∫ ω, Real.exp (a * ∑ j ∈ S c, ρj j ω) ∂P := by
      simp only [mgf, Finset.sum_apply]
      congr 1
      funext ω
      rw [Finset.sum_coe_sort (S c) (fun j => ρj j ω)]
    have heach : ∀ j : S c, mgf (ρj j) P a = M := fun j =>
      ((hId j.1).comp (measurable_const.mul measurable_id).exp).integral_eq
    rw [← hlhs, hmgf, Finset.prod_congr rfl fun j _ => heach j, Finset.prod_const,
      Finset.card_univ, Fintype.card_coe]
  -- Hölder's inequality over the classes
  have hcardκ : (Fintype.card κ : ℝ) = (3 : ℝ) ^ d := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    push_cast
    ring
  set p : ℝ := ((3 : ℝ) ^ d)⁻¹ with hpdef
  have hp0 : 0 ≤ p := by positivity
  have hpsum : ∑ _c : κ, p = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardκ, hpdef,
      mul_inv_cancel₀ (by positivity)]
  set f : κ → Ω → ℝ≥0∞ := fun c ω => ENNReal.ofReal (Real.exp (a * ∑ j ∈ S c, ρj j ω))
    with hfdef
  have hfm : ∀ c, Measurable (f c) := fun c =>
    ENNReal.measurable_ofReal.comp
      (measurable_const.mul (Finset.measurable_sum _ fun j _ => hρjm j)).exp
  have hsumcol : ∀ ω, ∑ c : κ, ∑ j ∈ S c, ρj j ω = ∑ j, ρj j ω := fun ω =>
    Finset.sum_fiberwise_of_maps_to (fun j _ => Finset.mem_univ (col j)) _
  have hcardS : ∑ c : κ, ((S c).card : ℝ) = (3 : ℝ) ^ (k * d) := by
    have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin d → Fin (3 ^ k))))
      (t := (Finset.univ : Finset κ)) (f := col) (fun j _ => Finset.mem_univ _)
    have h' : (Finset.univ : Finset (Fin d → Fin (3 ^ k))).card = (3 ^ k) ^ d := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    rw [h'] at h
    have h'' : ((3 ^ k) ^ d : ℕ) = ∑ c : κ, (S c).card := h
    rw [← pow_mul] at h''
    exact_mod_cast h''.symm
  -- the bound on the Laplace transform of the large cube
  have hbig : ∫⁻ ω, ENNReal.ofReal (Real.exp (a * 3 ^ (m * d) *
      ρ (cube 0 ((3 : ℝ) ^ (n + m + 1))) ω)) ∂P ≤
      ENNReal.ofReal (Real.exp ((1 + δ) * a * E0 * 3 ^ (m * d))) := by
    have h3 : (3 : ℝ) ^ (m * d) * ((3 : ℝ) ^ (k * d))⁻¹ = p := by
      rw [hkdef, add_mul, one_mul, pow_add, mul_inv, ← mul_assoc,
        mul_inv_cancel₀ (by positivity), one_mul]
    have hpt : ∀ ω, ENNReal.ofReal (Real.exp (a * 3 ^ (m * d) *
        ρ (cube 0 ((3 : ℝ) ^ (n + m + 1))) ω)) ≤ ∏ c : κ, f c ω ^ p := by
      intro ω
      have hs := hsub 0 n k ω
      rw [show n + k = n + m + 1 by rw [hkdef]; ring] at hs
      have hle : a * 3 ^ (m * d) * ρ (cube 0 ((3 : ℝ) ^ (n + m + 1))) ω ≤
          ∑ c : κ, p * (a * ∑ j ∈ S c, ρj j ω) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, hsumcol, ← h3]
        have h0 : 0 ≤ a * 3 ^ (m * d) := by positivity
        calc a * 3 ^ (m * d) * ρ (cube 0 ((3 : ℝ) ^ (n + m + 1))) ω
            ≤ a * 3 ^ (m * d) * (((3 : ℝ) ^ (k * d))⁻¹ * ∑ j, ρj j ω) :=
              mul_le_mul_of_nonneg_left hs h0
          _ = 3 ^ (m * d) * ((3 : ℝ) ^ (k * d))⁻¹ * (a * ∑ j, ρj j ω) := by ring
      calc ENNReal.ofReal (Real.exp (a * 3 ^ (m * d) * ρ (cube 0 ((3 : ℝ) ^ (n + m + 1))) ω))
          ≤ ENNReal.ofReal (Real.exp (∑ c : κ, p * (a * ∑ j ∈ S c, ρj j ω))) :=
            ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hle)
        _ = ∏ c : κ, f c ω ^ p := by
            rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun c _ => (Real.exp_pos _).le]
            refine Finset.prod_congr rfl fun c _ => ?_
            rw [hfdef, ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hp0, ← Real.exp_mul,
              mul_comm]
    calc ∫⁻ ω, ENNReal.ofReal (Real.exp (a * 3 ^ (m * d) *
          ρ (cube 0 ((3 : ℝ) ^ (n + m + 1))) ω)) ∂P
        ≤ ∫⁻ ω, ∏ c : κ, f c ω ^ p ∂P := lintegral_mono hpt
      _ ≤ ∏ c : κ, (∫⁻ ω, f c ω ∂P) ^ p :=
          ENNReal.lintegral_prod_norm_pow_le Finset.univ (fun c _ => (hfm c).aemeasurable)
            hpsum (fun c _ => hp0)
      _ ≤ ∏ c : κ, ENNReal.ofReal (Real.exp ((1 + δ) * a * E0 * (S c).card)) ^ p := by
          refine Finset.prod_le_prod fun c _ => ENNReal.rpow_le_rpow ?_ hp0
          have hint : Integrable (fun ω => Real.exp (a * ∑ j ∈ S c, ρj j ω)) P := by
            refine Integrable.of_bound (measurable_const.mul
              (Finset.measurable_sum _ fun j _ => hρjm j)).exp.aestronglyMeasurable
              (Real.exp (a * ((S c).card * K))) (Filter.Eventually.of_forall fun ω => ?_)
            rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
            refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hKi.le)
            calc ∑ j ∈ S c, ρj j ω ≤ ∑ _j ∈ S c, K :=
                  Finset.sum_le_sum fun j _ => (hbd _ _ ω).2
              _ = (S c).card * K := by rw [Finset.sum_const, nsmul_eq_mul]
          rw [hfdef, ← ofReal_integral_eq_lintegral_ofReal hint
            (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le), hclass c]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [mul_comm ((1 + δ) * a * E0), Real.exp_nat_mul]
          exact pow_le_pow_left₀ hM0.le hM _
      _ = ENNReal.ofReal (Real.exp ((1 + δ) * a * E0 * 3 ^ (m * d))) := by
          rw [Finset.prod_congr rfl fun c _ =>
              ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hp0,
            ← ENNReal.ofReal_prod_of_nonneg fun c _ => Real.rpow_nonneg (Real.exp_pos _).le _]
          congr 1
          simp only [← Real.exp_mul]
          rw [← Real.exp_sum]
          congr 1
          rw [← Finset.sum_mul, ← Finset.mul_sum, hcardS, ← h3]
          field_simp
  -- the stochastic bound
  have hθ : 0 < K / (δ * 3 ^ (m * d)) := by positivity
  have hbm : Measurable (ρ (cube 0 ((3 : ℝ) ^ (n + m + 1)))) := (hmeas _ _).mono (hFle _) le_rfl
  refine ⟨hbm.sub measurable_const, one_pos, hθ, ?_⟩
  have hinv : (K / (δ * 3 ^ (m * d)))⁻¹ = a * 3 ^ (m * d) := by
    rw [hadef, inv_div]
    field_simp
  have hpt : ∀ ω, ENNReal.ofReal (Real.exp (((K / (δ * 3 ^ (m * d)))⁻¹ *
      max (ρ (cube 0 ((3 : ℝ) ^ (n + m + 1))) ω - (1 + δ) * E0) 0) ^ (1 : ℝ))) ≤
      ENNReal.ofReal (Real.exp (-((1 + δ) * a * E0 * 3 ^ (m * d)))) *
        ENNReal.ofReal (Real.exp (a * 3 ^ (m * d) * ρ (cube 0 ((3 : ℝ) ^ (n + m + 1))) ω)) +
        1 := by
    intro ω
    rw [Real.rpow_one, hinv, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (Real.exp_pos _).le zero_le_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have hc : 0 ≤ a * 3 ^ (m * d) := by positivity
    rcases le_total (ρ (cube 0 ((3 : ℝ) ^ (n + m + 1))) ω - (1 + δ) * E0) 0 with h | h
    · rw [max_eq_right h, mul_zero, Real.exp_zero]
      linarith [Real.exp_pos (-((1 + δ) * a * E0 * 3 ^ (m * d)) +
        a * 3 ^ (m * d) * ρ (cube 0 ((3 : ℝ) ^ (n + m + 1))) ω)]
    · rw [max_eq_left h]
      have e : a * 3 ^ (m * d) * (ρ (cube 0 ((3 : ℝ) ^ (n + m + 1))) ω - (1 + δ) * E0) =
          -((1 + δ) * a * E0 * 3 ^ (m * d)) +
            a * 3 ^ (m * d) * ρ (cube 0 ((3 : ℝ) ^ (n + m + 1))) ω := by ring
      rw [e]
      linarith
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (((K / (δ * 3 ^ (m * d)))⁻¹ *
        max (ρ (cube 0 ((3 : ℝ) ^ (n + m + 1))) ω - (1 + δ) * E0) 0) ^ (1 : ℝ))) ∂P
      ≤ ∫⁻ ω, (ENNReal.ofReal (Real.exp (-((1 + δ) * a * E0 * 3 ^ (m * d)))) *
          ENNReal.ofReal (Real.exp (a * 3 ^ (m * d) *
            ρ (cube 0 ((3 : ℝ) ^ (n + m + 1))) ω)) + 1) ∂P := lintegral_mono hpt
    _ = ENNReal.ofReal (Real.exp (-((1 + δ) * a * E0 * 3 ^ (m * d)))) *
          ∫⁻ ω, ENNReal.ofReal (Real.exp (a * 3 ^ (m * d) *
            ρ (cube 0 ((3 : ℝ) ^ (n + m + 1))) ω)) ∂P + 1 := by
        rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const, measure_univ, mul_one]
    _ ≤ ENNReal.ofReal (Real.exp (-((1 + δ) * a * E0 * 3 ^ (m * d)))) *
          ENNReal.ofReal (Real.exp ((1 + δ) * a * E0 * 3 ^ (m * d))) + 1 := by
        gcongr
    _ = 2 := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel,
          Real.exp_zero, ENNReal.ofReal_one, one_add_one_eq_two]

end QSH
