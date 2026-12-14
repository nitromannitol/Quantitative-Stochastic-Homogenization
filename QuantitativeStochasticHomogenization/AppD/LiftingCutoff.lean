import QuantitativeStochasticHomogenization.AppD.LiftingTestBounds
import QuantitativeStochasticHomogenization.AppD.HeatFlowRepresentation

/-!
# Appendix D, the observation of Proposition D.5, `α ∉ ℕ`: tests without compact support

Part of the filled gap d5l, conjunct F (`α = m + β`, `β ∈ (0, 1)`) of `liftingObservation_statement`
(AKM.txt 30018-30020; FILL ROUTE check lc-chk2 d5l: SOUND), step 7 of the route. The `S`-versions
for `u = ∑_{l ∈ S} ∂^l f_l` also serve the filled gap bsl (piece B1, `BesselLiftPairing.lean`).

The norm `negativeFractionalSobolevNormDeriv` is a supremum over `C_c^∞` tests, while the tests
`Ψ = P ∗ ∂^μ TH` of the remainder have no compact support. With the cutoffs `χ_n` of
`HeatFlowRepresentation`:

* `[∑_k f_k]_{σ,p} ≤ ∑_k [f_k]_{σ,p}` (`fractionalSeminorm_sum_le`);
* `‖χ_n Ψ‖_{W^{M+σ,p}} ≤ C ‖Ψ‖_{W^{M+σ,p}}` uniformly in `n`
  (`exists_fractionalSobolevNorm_heatCutoff_mul_le`), by main's Leibniz rule, the product rule
  `exists_fractionalSeminorm_mul_le` and `exists_fractionalSeminorm_le_fderiv` for the factors
  with fewer than `M` derivatives;
* `|⟨u, Ψ⟩| ≤ C ‖u‖_{W^{-(M+σ),q}} ‖Ψ‖_{W^{M+σ,q/(q-1)}}` for `u = ∑_{l ∈ S} ∂^l f_l`
  (`exists_abs_distribPairing_le`), through `tendsto_distribPairing_heatCutoff_mul` (a finite sum
  of `tendsto_integral_mul_foldr_heatCutoff`); on the
  singleton representation of `∂^l u` (`negativeFractionalSobolevNormDistrib_singleton`) it is
  `|∫ u ∂^l Ψ| ≤ C ‖∂^l u‖_{W^{-(M+σ),q}} ‖Ψ‖_{W^{M+σ,q/(q-1)}}`
  (`exists_abs_integral_mul_foldr_le`).
-/

open MeasureTheory Filter Set
open scoped ENNReal ContDiff Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The seminorm of a sum -/

/-- The seminorm as `(1 - σ)^{1/p}` times an `L^p` norm on `ℝ^d × ℝ^d`. -/
theorem fractionalSeminorm_eq_eLpNorm {σ p : ℝ} (hp0 : 0 < p) {h : Vec d → ℝ}
    (hh : AEMeasurable h volume) :
    fractionalSeminorm σ p h = ENNReal.ofReal (1 - σ) ^ (1 / p) *
      eLpNorm (gagliardoQuotient σ p h) (ENNReal.ofReal p) (volume.prod volume) := by
  rw [fractionalSeminorm_eq_lintegral_prod hp0 hh, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
      (aemeasurable_gagliardoQuotient σ p hh).aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]

/-- **Triangle inequality**: `[∑_k f_k]_{σ,p} ≤ ∑_k [f_k]_{σ,p}` for `p ≥ 1`. -/
theorem fractionalSeminorm_sum_le {σ p : ℝ} (hp : 1 ≤ p) {ι : Type*} (s : Finset ι)
    (f : ι → Vec d → ℝ) (hf : ∀ i, Measurable (f i)) :
    fractionalSeminorm σ p (fun x => ∑ i ∈ s, f i x) ≤ ∑ i ∈ s, fractionalSeminorm σ p (f i) := by
  have hp0 : 0 < p := by linarith
  rw [fractionalSeminorm_eq_eLpNorm hp0 (Finset.measurable_sum s fun i _ => hf i).aemeasurable,
    Finset.sum_congr rfl fun i _ => fractionalSeminorm_eq_eLpNorm hp0 (hf i).aemeasurable,
    ← Finset.mul_sum]
  refine mul_le_mul' le_rfl (le_trans (le_of_eq ?_) (eLpNorm_sum_le (s := s)
    (f := fun i => gagliardoQuotient σ p (f i)) (by rw [ENNReal.one_le_ofReal]; exact hp)))
  congr 1
  funext r
  simp only [gagliardoQuotient, Finset.sum_apply, ← Finset.sum_sub_distrib, Finset.sum_div]

/-! ## The cutoffs -/

/-- The derivatives of `χ_n` are bounded uniformly in `n`. -/
theorem exists_bound_foldr_heatCutoff (A : List (Fin d)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (n : ℕ) (y : Vec d),
      |A.foldr coordinateDerivative (heatCutoff n) y| ≤ M := by
  have hχ : ContDiff ℝ ∞ (heatCutoffBump : Vec d → ℝ) := heatCutoffBump.contDiff
  obtain ⟨M, hM0, hM⟩ := exists_bound_foldr_coordinateDerivative hχ
    heatCutoffBump.hasCompactSupport A
  refine ⟨M, hM0, fun n y => ?_⟩
  have hc0 : 0 ≤ ((n : ℝ) + 1)⁻¹ := by positivity
  have hc1 : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)])
  have heq := congrFun (foldr_coordinateDerivative_comp_smul hχ ((n : ℝ) + 1)⁻¹ A) y
  change A.foldr coordinateDerivative (fun x => heatCutoffBump (((n : ℝ) + 1)⁻¹ • x)) y = _ at heq
  unfold heatCutoff
  rw [heq, abs_mul, abs_of_nonneg (pow_nonneg hc0 _)]
  exact (mul_le_mul (pow_le_one₀ hc0 hc1) (hM _) (abs_nonneg _) zero_le_one).trans
    (le_of_eq (one_mul _))

/-- The derivatives of `χ_n` are Lipschitz uniformly in `n`. -/
theorem exists_lipschitz_foldr_heatCutoff (A : List (Fin d)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (n : ℕ) (x y : Vec d),
      |A.foldr coordinateDerivative (heatCutoff n) x -
        A.foldr coordinateDerivative (heatCutoff n) y| ≤ L * euclideanNorm (x - y) := by
  choose M hM0 hM using fun i : Fin d => exists_bound_foldr_heatCutoff (i :: A)
  refine ⟨∑ i, M i, Finset.sum_nonneg fun i _ => hM0 i, fun n x y => ?_⟩
  have hφ := foldr_coordinateDerivative_contDiff (contDiff_heatCutoff (d := d) n) A
  have hb : ∀ z ∈ (univ : Set (Vec d)),
      ‖fderiv ℝ (A.foldr coordinateDerivative (heatCutoff n)) z‖ ≤ ∑ i, M i := fun z _ =>
    (norm_clm_le_sum_coordinate _).trans (Finset.sum_le_sum fun i _ => hM i n z)
  have h := convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (hφ.differentiable (by simp)).differentiableAt) hb (mem_univ y) (mem_univ x)
  rw [Real.norm_eq_abs] at h
  refine h.trans (mul_le_mul_of_nonneg_left ((norm_le_euclideanNorm_lift _).trans
    (le_of_eq rfl)) (Finset.sum_nonneg fun i _ => hM0 i))

/-! ## The uniform bound for `χ_n Ψ` -/

/-- `[∂^B Ψ]_{σ,p} ≤ C ‖Ψ‖_{W^{M+σ,p}}` for `|B| ≤ M`: from the norm for `|B| = M`, and from
`exists_fractionalSeminorm_le_fderiv` for `|B| < M`. -/
theorem exists_fractionalSeminorm_foldr_le {σ p : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (hp : 1 < p)
    (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Ψ : Vec d → ℝ, ContDiff ℝ ∞ Ψ → ∀ B : List (Fin d), B.length ≤ M →
      fractionalSeminorm σ p (B.foldr coordinateDerivative Ψ) ≤
        ENNReal.ofReal C * fractionalSobolevNorm M σ p Ψ := by
  obtain ⟨CL, hCL, hL⟩ := exists_fractionalSeminorm_le_fderiv (d := d) hσ0 hσ1 hp
  refine ⟨1 + CL * (1 + d), by positivity, fun Ψ hΨ B hB => ?_⟩
  set N := fractionalSobolevNorm M σ p Ψ
  rcases hB.eq_or_lt with hB | hB
  · -- `|B| = M`: a term of the norm
    have hw : ∃ w : Fin M → Fin d, List.ofFn w = B := by subst hB; exact ⟨B.get, List.ofFn_get B⟩
    obtain ⟨w, rfl⟩ := hw
    calc fractionalSeminorm σ p ((List.ofFn w).foldr coordinateDerivative Ψ)
        ≤ N := by
          refine le_add_left (le_trans (le_of_eq rfl) (Finset.single_le_sum
            (f := fun w : Fin M → Fin d => fractionalSeminorm σ p
              ((List.ofFn w).foldr coordinateDerivative Ψ)) (fun _ _ => zero_le)
            (Finset.mem_univ w)))
      _ ≤ _ := le_mul_of_one_le_left zero_le (by
          have : 0 ≤ CL * (1 + (d : ℝ)) := by positivity
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (by linarith))
  · -- `|B| < M`: the first derivatives
    have hBΨ := foldr_coordinateDerivative_contDiff hΨ B
    have h0 : eLpNorm (B.foldr coordinateDerivative Ψ) (ENNReal.ofReal p) volume ≤ N :=
      eLpNorm_foldr_le_fractionalSobolevNorm Ψ B hB.le
    have h1 : ∀ i, eLpNorm (coordinateDerivative i (B.foldr coordinateDerivative Ψ))
        (ENNReal.ofReal p) volume ≤ N := fun i =>
      eLpNorm_foldr_le_fractionalSobolevNorm Ψ (i :: B) (by simp only [List.length_cons]; omega)
    calc _ ≤ ENNReal.ofReal CL * (eLpNorm (B.foldr coordinateDerivative Ψ) (ENNReal.ofReal p)
          volume + eLpNorm (fun x => ‖fderiv ℝ (B.foldr coordinateDerivative Ψ) x‖)
            (ENNReal.ofReal p) volume) := hL _ (hBΨ.of_le (by simp))
      _ ≤ ENNReal.ofReal CL * (N + ∑ _i : Fin d, N) := mul_le_mul' le_rfl (add_le_add h0
          ((eLpNorm_norm_fderiv_le_sum hp.le (hBΨ.of_le (by simp))).trans
            (Finset.sum_le_sum fun i _ => h1 i)))
      _ = ENNReal.ofReal (CL * (1 + d)) * N := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ENNReal.ofReal_mul hCL, ENNReal.ofReal_add zero_le_one (Nat.cast_nonneg _),
            ENNReal.ofReal_one, ENNReal.ofReal_natCast]
          ring
      _ ≤ _ := mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl

/-- The derivatives of `χ_n Ψ` of order `≤ M`, in `L^p` and in `[·]_{σ,p}`, uniformly in `n`. -/
theorem exists_foldr_heatCutoff_mul_le {σ p : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (hp : 1 < p)
    (M : ℕ) (l : List (Fin d)) :
    ∃ c : ℝ, 0 ≤ c ∧ (l.length ≤ M → ∀ (n : ℕ) (Ψ : Vec d → ℝ), ContDiff ℝ ∞ Ψ →
      eLpNorm (l.foldr coordinateDerivative (fun y => heatCutoff n y * Ψ y))
          (ENNReal.ofReal p) volume ≤ ENNReal.ofReal c * fractionalSobolevNorm M σ p Ψ ∧
      fractionalSeminorm σ p (l.foldr coordinateDerivative (fun y => heatCutoff n y * Ψ y)) ≤
          ENNReal.ofReal c * fractionalSobolevNorm M σ p Ψ) := by
  obtain ⟨ι, _, A, B, -, hlen, hLb⟩ := WhiteNoise.foldr_coordinateDerivative_mul (d := d) l
  choose Mk hMk0 hMk using fun k => exists_bound_foldr_heatCutoff (d := d) (A k)
  choose Lk hLk0 hLk using fun k => exists_lipschitz_foldr_heatCutoff (d := d) (A k)
  obtain ⟨Cp, hCp, hprod⟩ := exists_fractionalSeminorm_mul_le (d := d) hσ0 hσ1 hp
  obtain ⟨CF, hCF, hF⟩ := exists_fractionalSeminorm_foldr_le (d := d) hσ0 hσ1 hp M
  set t : ι → ℝ := fun k => Mk k + Mk k * CF + Cp * (Mk k + Lk k) with ht
  have ht0 : ∀ k, 0 ≤ t k := fun k => by have := hMk0 k; have := hLk0 k; positivity
  refine ⟨∑ k, t k, Finset.sum_nonneg fun k _ => ht0 k, fun hl n Ψ hΨ => ?_⟩
  set N := fractionalSobolevNorm M σ p Ψ
  have hB : ∀ k, (B k).length ≤ M := fun k => (hlen k).2.trans hl
  have hc : ∀ k, Continuous ((A k).foldr coordinateDerivative (heatCutoff (d := d) n)) := fun k =>
    (foldr_coordinateDerivative_contDiff (contDiff_heatCutoff n) (A k)).continuous
  have hψ : ∀ k, Continuous ((B k).foldr coordinateDerivative Ψ) := fun k =>
    (foldr_coordinateDerivative_contDiff hΨ (B k)).continuous
  have hsum : ENNReal.ofReal (∑ k, t k) * N = ∑ k, ENNReal.ofReal (t k) * N := by
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ => ht0 k, Finset.sum_mul]
  rw [hLb _ _ (contDiff_heatCutoff n) hΨ, hsum]
  constructor
  · rw [← Finset.sum_fn]
    refine (eLpNorm_sum_le (by rw [ENNReal.one_le_ofReal]; exact hp.le)).trans
      (Finset.sum_le_sum fun k _ => ?_)
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := (B k).foldr coordinateDerivative Ψ)
      (c := Mk k) ((hc k).mul (hψ k)).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_) (ENNReal.ofReal p)).trans ?_
    · rw [Real.norm_eq_abs, Real.norm_eq_abs, Pi.mul_apply, abs_mul]
      exact mul_le_mul_of_nonneg_right (hMk k n x) (abs_nonneg _)
    · exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by
        have := mul_nonneg (hMk0 k) hCF; have := mul_nonneg hCp (add_nonneg (hMk0 k) (hLk0 k))
        simp only [ht]; linarith)) (eLpNorm_foldr_le_fractionalSobolevNorm Ψ (B k) (hB k))
  · refine (fractionalSeminorm_sum_le hp.le Finset.univ _ fun k =>
      ((hc k).mul (hψ k)).measurable).trans (Finset.sum_le_sum fun k _ => ?_)
    refine (hprod _ _ (Mk k) (Lk k) (hc k) (hψ k).measurable (hMk0 k) (hLk0 k) (hMk k n)
      (hLk k n)).trans ?_
    calc _ ≤ ENNReal.ofReal (Mk k) * (ENNReal.ofReal CF * N) +
          ENNReal.ofReal (Cp * (Mk k + Lk k)) * N := add_le_add
          (mul_le_mul' le_rfl (hF Ψ hΨ (B k) (hB k)))
          (mul_le_mul' le_rfl (eLpNorm_foldr_le_fractionalSobolevNorm Ψ (B k) (hB k)))
      _ = ENNReal.ofReal (Mk k * CF + Cp * (Mk k + Lk k)) * N := by
          rw [ENNReal.ofReal_add (mul_nonneg (hMk0 k) hCF)
            (mul_nonneg hCp (add_nonneg (hMk0 k) (hLk0 k))), ENNReal.ofReal_mul (hMk0 k)]
          ring
      _ ≤ _ := mul_le_mul' (ENNReal.ofReal_le_ofReal (by simp only [ht]; linarith [hMk0 k]))
          le_rfl

/-- **The uniform bound**: `‖χ_n Ψ‖_{W^{M+σ,p}} ≤ C ‖Ψ‖_{W^{M+σ,p}}` for every `n`. -/
theorem exists_fractionalSobolevNorm_heatCutoff_mul_le {σ p : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hp : 1 < p) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (Ψ : Vec d → ℝ), ContDiff ℝ ∞ Ψ →
      fractionalSobolevNorm M σ p (fun y => heatCutoff n y * Ψ y) ≤
        ENNReal.ofReal C * fractionalSobolevNorm M σ p Ψ := by
  choose c hc0 hc using fun l : List (Fin d) => exists_foldr_heatCutoff_mul_le hσ0 hσ1 hp M l
  refine ⟨(∑ j ∈ Finset.range (M + 1), ∑ w : Fin j → Fin d, c (List.ofFn w)) +
    ∑ w : Fin M → Fin d, c (List.ofFn w), by
      exact add_nonneg (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun w _ => hc0 _)
        (Finset.sum_nonneg fun w _ => hc0 _), fun n Ψ hΨ => ?_⟩
  set N := fractionalSobolevNorm M σ p Ψ
  rw [ENNReal.ofReal_add (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun w _ => hc0 _)
    (Finset.sum_nonneg fun w _ => hc0 _), add_mul,
    ENNReal.ofReal_sum_of_nonneg fun j _ => Finset.sum_nonneg fun w _ => hc0 _,
    ENNReal.ofReal_sum_of_nonneg fun w _ => hc0 _, Finset.sum_mul, Finset.sum_mul]
  unfold fractionalSobolevNorm fractionalSobolevSeminorm
  refine add_le_add (Finset.sum_le_sum fun j hj => ?_) (Finset.sum_le_sum fun w _ => ?_)
  · rw [ENNReal.ofReal_sum_of_nonneg fun w _ => hc0 _, Finset.sum_mul]
    refine Finset.sum_le_sum fun w _ => (hc (List.ofFn w) ?_ n Ψ hΨ).1
    rw [List.length_ofFn]; exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  · exact (hc (List.ofFn w) (by rw [List.length_ofFn]) n Ψ hΨ).2

/-! ## The pairing of `u = ∑_{l ∈ S} ∂^l f_l` with tests (norm (B.4)) -/

/-- `⟨u, 0⟩ = 0`. -/
theorem distribPairing_zero_right (S : Finset (List (Fin d))) (f : List (Fin d) → Vec d → ℝ) :
    distribPairing S f (fun _ => 0) = 0 := by
  have h := distribPairing_const_mul (S := S) f (g := fun _ : Vec d => (0 : ℝ)) contDiff_const 0
  simpa only [zero_mul] using h

/-- **Scaling in the norm (B.4)**: `|⟨u, g⟩| ≤ ‖u‖_{W^{-(M+σ),q}} ‖g‖_{W^{M+σ,q/(q-1)}}` for
`g ∈ C_c^∞` with a finite norm. -/
theorem ofReal_abs_distribPairing_le_mul {M : ℕ} {σ q : ℝ} (hq : 1 < q)
    (S : Finset (List (Fin d))) (f : List (Fin d) → Vec d → ℝ) {g : Vec d → ℝ}
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (hfin : fractionalSobolevNorm M σ (q / (q - 1)) g ≠ ⊤) :
    ENNReal.ofReal |distribPairing S f g| ≤
      negativeFractionalSobolevNormDistrib M σ q S f *
        fractionalSobolevNorm M σ (q / (q - 1)) g := by
  have hq0 : 0 < q / (q - 1) := div_pos (by linarith) (by linarith)
  set B := fractionalSobolevNorm M σ (q / (q - 1)) g with hBdef
  rcases eq_zero_or_pos B with hB0 | hBpos
  · have h0 : eLpNorm g (ENNReal.ofReal (q / (q - 1))) volume = 0 :=
      le_antisymm ((eLpNorm_foldr_le_fractionalSobolevNorm (β := σ) g [] (Nat.zero_le M)).trans
        hB0.le) zero_le
    have hae := (eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.mpr hq0).ne').1 h0
    have hz : g = fun _ => 0 := (hg.continuous.ae_eq_iff_eq volume continuous_const).1 hae
    rw [hz, distribPairing_zero_right, abs_zero, ENNReal.ofReal_zero]
    exact zero_le
  · set C := B.toReal with hC
    have hCpos : 0 < C := ENNReal.toReal_pos hBpos.ne' hfin
    have hBC : B = ENNReal.ofReal C := (ENNReal.ofReal_toReal hfin).symm
    set g' : Vec d → ℝ := fun x => C⁻¹ * g x with hg'
    have hg'n : fractionalSobolevNorm M σ (q / (q - 1)) g' ≤ 1 := by
      rw [hg', fractionalSobolevNorm_const_mul hq0 hg, abs_of_pos (inv_pos.mpr hCpos), ← hBdef,
        hBC, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hCpos.ne', ENNReal.ofReal_one]
    have hle := le_iSup (fun g : {g : Vec d → ℝ // ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
        fractionalSobolevNorm M σ (q / (q - 1)) g ≤ 1} =>
      ENNReal.ofReal |distribPairing S f g.1|)
      ⟨g', contDiff_const.mul hg, hgc.mul_left, hg'n⟩
    have hint : distribPairing S f g' = C⁻¹ * distribPairing S f g :=
      distribPairing_const_mul (S := S) f hg C⁻¹
    simp only at hle
    rw [hBC, mul_comm]
    calc ENNReal.ofReal |distribPairing S f g|
        = ENNReal.ofReal C * ENNReal.ofReal |distribPairing S f g'| := by
          rw [hint, abs_mul, abs_of_pos (inv_pos.mpr hCpos), ← ENNReal.ofReal_mul hCpos.le,
            ← mul_assoc, mul_inv_cancel₀ hCpos.ne', one_mul]
      _ ≤ _ := mul_le_mul' le_rfl hle

/-- `⟨u, χ_n Ψ⟩ → ⟨u, Ψ⟩` for `u = ∑_{l ∈ S} ∂^l f_l`, `f_l ∈ L^q`, and a smooth `Ψ` whose
derivatives are all in `L^{q/(q-1)}`. -/
theorem tendsto_distribPairing_heatCutoff_mul {q : ℝ} (hq : 1 < q) {S : Finset (List (Fin d))}
    {f : List (Fin d) → Vec d → ℝ} (hf : ∀ l ∈ S, MemLp (f l) (ENNReal.ofReal q) volume)
    {Ψ : Vec d → ℝ} (hΨ : ContDiff ℝ ∞ Ψ)
    (hΨq : ∀ m : List (Fin d), MemLp (m.foldr coordinateDerivative Ψ)
      (ENNReal.ofReal (q / (q - 1))) volume) :
    Tendsto (fun n : ℕ => distribPairing S f (fun y => heatCutoff n y * Ψ y)) atTop
      (𝓝 (distribPairing S f Ψ)) := by
  unfold distribPairing
  exact tendsto_finsetSum _ fun l hl =>
    (tendsto_integral_mul_foldr_heatCutoff hq (hf l hl) hΨ hΨq l).const_mul _

/-- **The pairing with a test without compact support**: for `u = ∑ ∂^l f_l`, `f_l ∈ L^q`, and a
smooth `Ψ` whose derivatives are all in `L^{q/(q-1)}` and with `‖Ψ‖_{W^{M+σ,q/(q-1)}} < ∞`,
`|⟨u, Ψ⟩| ≤ C ‖u‖_{W^{-(M+σ),q}} ‖Ψ‖_{W^{M+σ,q/(q-1)}}`, `C` depending only on `d, σ, q, M`. -/
theorem exists_abs_distribPairing_le {σ q : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (hq : 1 < q)
    (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Finset (List (Fin d))) (f : List (Fin d) → Vec d → ℝ),
      (∀ l ∈ S, MemLp (f l) (ENNReal.ofReal q) volume) → ∀ Ψ : Vec d → ℝ, ContDiff ℝ ∞ Ψ →
      (∀ m : List (Fin d), MemLp (m.foldr coordinateDerivative Ψ)
        (ENNReal.ofReal (q / (q - 1))) volume) →
      fractionalSobolevNorm M σ (q / (q - 1)) Ψ ≠ ⊤ →
      ENNReal.ofReal |distribPairing S f Ψ| ≤
        ENNReal.ofReal C * negativeFractionalSobolevNormDistrib M σ q S f *
          fractionalSobolevNorm M σ (q / (q - 1)) Ψ := by
  have hq' : 1 < q / (q - 1) := by
    rw [lt_div_iff₀ (by linarith)]
    linarith
  obtain ⟨C, hC, hG⟩ := exists_fractionalSobolevNorm_heatCutoff_mul_le (d := d) hσ0 hσ1 hq' M
  refine ⟨C, hC, fun S f hf Ψ hΨ hΨq hfin => ?_⟩
  have ht := ((ENNReal.continuous_ofReal.comp continuous_abs).tendsto _).comp
    (tendsto_distribPairing_heatCutoff_mul hq hf hΨ hΨq)
  refine le_of_tendsto' ht fun n => ?_
  have hn := hG n Ψ hΨ
  calc _ ≤ negativeFractionalSobolevNormDistrib M σ q S f *
        fractionalSobolevNorm M σ (q / (q - 1)) (fun y => heatCutoff n y * Ψ y) :=
        ofReal_abs_distribPairing_le_mul hq S f ((contDiff_heatCutoff n).mul hΨ)
          ((hasCompactSupport_heatCutoff n).mul_right)
          (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hn)
    _ ≤ _ := by rw [mul_assoc, mul_left_comm]; exact mul_le_mul' le_rfl hn

/-! ## The singleton representation `∂^l u` -/

/-- The pairing of `∂^l u`, represented by `S = {l}` and `f_l = u`: `|⟨∂^l u, g⟩| = |∫ u ∂^l g|`,
since the sign `(-1)^{|l|}` drops under `|·|`. -/
theorem abs_distribPairing_singleton (l : List (Fin d)) (u g : Vec d → ℝ) :
    |distribPairing {l} (fun _ => u) g| = |∫ x, u x * l.foldr coordinateDerivative g x| := by
  simp [distribPairing, abs_mul]

/-- **The bridge**: the norm (B.4) of the singleton representation `∂^l u` is
`negativeFractionalSobolevNormDeriv`. -/
theorem negativeFractionalSobolevNormDistrib_singleton (M : ℕ) (σ q : ℝ) (l : List (Fin d))
    (u : Vec d → ℝ) :
    negativeFractionalSobolevNormDistrib M σ q {l} (fun _ => u) =
      negativeFractionalSobolevNormDeriv M σ q l u := by
  unfold negativeFractionalSobolevNormDistrib negativeFractionalSobolevNormDeriv
  simp only [abs_distribPairing_singleton]

/-- **Scaling in the norm (B.4)**: `|∫ u ∂^l g| ≤ ‖∂^l u‖_{W^{-(M+σ),q}} ‖g‖_{W^{M+σ,q/(q-1)}}`
for `g ∈ C_c^∞` with a finite norm. -/
theorem ofReal_abs_integral_mul_foldr_le_mul {M : ℕ} {σ q : ℝ} (hq : 1 < q) (l : List (Fin d))
    (u : Vec d → ℝ) {g : Vec d → ℝ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (hfin : fractionalSobolevNorm M σ (q / (q - 1)) g ≠ ⊤) :
    ENNReal.ofReal |∫ x, u x * l.foldr coordinateDerivative g x| ≤
      negativeFractionalSobolevNormDeriv M σ q l u * fractionalSobolevNorm M σ (q / (q - 1)) g := by
  have h := ofReal_abs_distribPairing_le_mul hq {l} (fun _ => u) hg hgc hfin
  rwa [abs_distribPairing_singleton, negativeFractionalSobolevNormDistrib_singleton] at h

/-- **The pairing with a test without compact support**: for `u ∈ L^q` and a smooth `Ψ` whose
derivatives are all in `L^{q/(q-1)}` and with `‖Ψ‖_{W^{M+σ,q/(q-1)}} < ∞`,
`|∫ u ∂^l Ψ| ≤ C ‖∂^l u‖_{W^{-(M+σ),q}} ‖Ψ‖_{W^{M+σ,q/(q-1)}}`. -/
theorem exists_abs_integral_mul_foldr_le {σ q : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (hq : 1 < q)
    (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (l : List (Fin d)) (u Ψ : Vec d → ℝ), MemLp u (ENNReal.ofReal q) volume →
      ContDiff ℝ ∞ Ψ → (∀ m : List (Fin d), MemLp (m.foldr coordinateDerivative Ψ)
        (ENNReal.ofReal (q / (q - 1))) volume) →
      fractionalSobolevNorm M σ (q / (q - 1)) Ψ ≠ ⊤ →
      ENNReal.ofReal |∫ x, u x * l.foldr coordinateDerivative Ψ x| ≤
        ENNReal.ofReal C * negativeFractionalSobolevNormDeriv M σ q l u *
          fractionalSobolevNorm M σ (q / (q - 1)) Ψ := by
  obtain ⟨C, hC, h⟩ := exists_abs_distribPairing_le (d := d) hσ0 hσ1 hq M
  refine ⟨C, hC, fun l u Ψ hu hΨ hΨq hfin => ?_⟩
  have h1 := h {l} (fun _ => u) (fun _ _ => hu) Ψ hΨ hΨq hfin
  rwa [abs_distribPairing_singleton, negativeFractionalSobolevNormDistrib_singleton] at h1

end QSH
