import QuantitativeStochasticHomogenization.AppB.PolynomialCorrection
import QuantitativeStochasticHomogenization.AppB.TheoremB8K
import QuantitativeStochasticHomogenization.AppB.TheoremB9
import QuantitativeStochasticHomogenization.Ch01.Sec02.DirichletEnergyTests

/-!
# Theorem B.9 for every `k`: the local Sobolev–Poincaré inequality in `W^{k,p}(B_r)`

Armstrong–Kuusi–Mourrat, Appendix B, Theorem B.9: for `k ≥ 1`, `p ∈ [1, d/k)` and `r > 0` there is
`C(k, p, d)` such that every `v ∈ W^{k,p}(B_r)` satisfies
`inf_{w ∈ P_{k-1}} ‖v - w‖_{L̲^{dp/(d-kp)}(B_r)} ≤ C r^k ‖∇^k v‖_{L̲^p(B_r)}` (B.7), and `w = 0` may
be taken if `v ∈ W^{k,p}_0(B_r)`. The case `k = 1` is `theorem_B_9_one`.

The book prints no proof (AKM 28266, "They can be found in [96]"). The proof here is by induction on
`k`, with `p₁ = dp/(d - p)`:
- (B.7): subtract the polynomial `P` of degree `≤ k` whose derivatives of order `k` are the averages
  of those of `v` (`IsWkp.exists_polynomial_correction`); the `k = 1` inequality with the average
  (`exists_mean_poincare_one`) bounds every `∂^l (v - P)`, `|l| = k`, in `L̲^{p₁}` by
  `C r ‖∇^{k+1} v‖_{L̲^p}`, and `v - P ∈ W^{k,p₁}(B_r)` (`appB_poincare_step`); the case `k` at `p₁`
  closes the induction (`theorem_B_9_poincare`).
- `W^{k,p}_0`: every `∂^l v`, `|l| ≤ k`, is in `W^{1,p}_0(B_r)` (`IsW0kp.isW01p`), so the `k = 1`
  zero-boundary inequality applies to it and `v ∈ W^{k,p₁}_0(B_r)` (`appB_zero_step`); the case
  `k` at `p₁` closes the induction (`theorem_B_9_zero`).
-/

open MeasureTheory Filter MvPolynomial
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ### Pointwise bounds for `|∇^k v|` -/

theorem kGradNorm_le_sum_abs (k : ℕ) (g : List (Fin d) → Vec d → ℝ) (x : Vec d) :
    kGradNorm k g x ≤ ∑ w : Fin k → Fin d, |g (List.ofFn w) x| := by
  have hS : 0 ≤ ∑ w : Fin k → Fin d, |g (List.ofFn w) x| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  rw [kGradNorm, ← Real.sqrt_sq hS]
  refine Real.sqrt_le_sqrt ?_
  rw [sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [← sq_abs, sq]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
    (f := fun v : Fin k → Fin d => |g (List.ofFn v) x|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ w)) (abs_nonneg _)

theorem euclideanNorm_cons_le_kGradNorm (g : List (Fin d) → Vec d → ℝ) (l : List (Fin d))
    (x : Vec d) : euclideanNorm (fun i => g (i :: l) x) ≤ kGradNorm (l.length + 1) g x := by
  have hs := appB_sum_sum_cons_ofFn (j := l.length) (fun l' => g l' x ^ 2)
  rw [euclideanNorm, euclideanSq, dot, kGradNorm, ← hs]
  refine Real.sqrt_le_sqrt ?_
  have h := Finset.single_le_sum
    (f := fun w : Fin l.length → Fin d => ∑ i, g (i :: List.ofFn w) x ^ 2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ l.get)
  simp only [List.ofFn_get] at h
  simpa only [sq] using h

theorem kGradNorm_one (g : List (Fin d) → Vec d → ℝ) (x : Vec d) :
    kGradNorm 1 g x = euclideanNorm (fun i => g [i] x) := by
  rw [kGradNorm, euclideanNorm, euclideanSq, dot]
  congr 1
  exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin d)) _ _ fun w => by
    simp [List.ofFn_succ, sq]

theorem aestronglyMeasurable_kGradNorm {μ : Measure (Vec d)} {k : ℕ}
    {g : List (Fin d) → Vec d → ℝ}
    (hg : ∀ w : Fin k → Fin d, AEStronglyMeasurable (g (List.ofFn w)) μ) :
    AEStronglyMeasurable (kGradNorm k g) μ :=
  Real.continuous_sqrt.comp_aestronglyMeasurable
    (Finset.aestronglyMeasurable_fun_sum _ fun w _ => (hg w).pow 2)

/-! ### Normalized norms -/

theorem eLpMeanNormOn_lt_top_iff {U : Set (Vec d)} (hU0 : volume U ≠ 0) (hUt : volume U ≠ ⊤)
    {q : ℝ≥0∞} {f : Vec d → ℝ} :
    PDE.eLpMeanNormOn U q f < ⊤ ↔ MemLp f q (volume.restrict U) := by
  rw [PDE.eLpMeanNormOn_eq_volume_inv_rpow_mul_eLpNormOn (lt_top_iff_ne_top.2 hUt)]
  have h0 : (volume U)⁻¹ ^ (1 / q).toReal ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.inv_pos.2 hUt) (ENNReal.inv_ne_top.2 hU0)).ne'
  have ht : (volume U)⁻¹ ^ (1 / q).toReal ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg (ENNReal.inv_ne_top.2 hU0)
  exact ⟨fun h => ENNReal.lt_top_of_mul_ne_top_right h.ne h0,
    fun h => ENNReal.mul_lt_top ht.lt_top h⟩

/-- The normalized `L^q` norm of `Σ_i |f_i|` is at most `Σ_i ‖f_i‖_{L̲^q}`, `q ≥ 1`. -/
theorem appB_eLpMeanNormOn_sum_abs_le {U : Set (Vec d)} {q : ℝ≥0∞} (hq : 1 ≤ q) {ι : Type*}
    (s : Finset ι) {f : ι → Vec d → ℝ}
    (hf : ∀ i ∈ s, AEStronglyMeasurable (f i) (volume.restrict U)) :
    PDE.eLpMeanNormOn U q (fun x => ∑ i ∈ s, |f i x|) ≤ ∑ i ∈ s, PDE.eLpMeanNormOn U q (f i) := by
  have hm : ∀ i ∈ s, AEStronglyMeasurable (fun x => ‖f i x‖) (PDE.normalizedVolumeOn U) :=
    fun i hi => ((hf i hi).norm).smul_measure _
  have e : (fun x => ∑ i ∈ s, |f i x|) = ∑ i ∈ s, fun x => ‖f i x‖ := by
    funext x
    simp [Finset.sum_apply, Real.norm_eq_abs]
  rw [PDE.eLpMeanNormOn, e]
  refine (eLpNorm_sum_le hq).trans (le_of_eq (Finset.sum_congr rfl fun i hi => ?_))
  exact eLpNorm_norm _ ((hf i hi).smul_measure _)

/-- `‖v - (v)_{B_r}‖_{L̲^{dp/(d-p)}(B_r)} ≤ C r ‖∇v‖_{L̲^p(B_r)}` for `v ∈ W^{1,p}(B_r(z))`
(the first part of `theorem_B_9_one`, with the average). -/
theorem exists_mean_poincare_one (p : ℝ) (hp : 1 ≤ p) (hpd : p < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Vec d) (r : ℝ), 0 < r → ∀ (v : Vec d → ℝ) (g : Vec d → Vec d),
      IsW1p (ball z r) (ENNReal.ofReal p) v g →
        PDE.eLpMeanNormOn (ball z r) (ENNReal.ofReal (d * p / (d - p)))
            (fun x => v x - PDE.integralAverage (ball z r) v) ≤
          ENNReal.ofReal (C * r) *
            PDE.eLpMeanNormOn (ball z r) (ENNReal.ofReal p) (fun x => euclideanNorm (g x)) := by
  have hd : 2 ≤ d := by
    have : 1 < d := by exact_mod_cast (show (1 : ℝ) < d by linarith)
    omega
  obtain ⟨C1, hC1, hP⟩ := PDE.exists_convexSobolevPoincare_constant d hd
  have hγ : 0 < p * ((d : ℝ) - 1) / ((d : ℝ) - p) :=
    div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  refine ⟨C1 * (p * ((d : ℝ) - 1) / ((d : ℝ) - p)) * 2, by positivity, fun z r hr v g hv => ?_⟩
  have hs := hP p hp hpd (ball z r) (2 * r) (isOpenBoundedConvexDomain_ball_of_pos z hr)
    (by rw [ball_eq_PDE_euclideanBall z hr]; exact PDE.euclideanBall_nonempty z hr)
    (by rw [ball_eq_PDE_euclideanBall z hr]; exact PDE.hasEuclideanDiameterLE_euclideanBall z hr)
    hv.toW1pFunction
  refine hs.trans (le_of_eq ?_)
  congr 2
  ring

theorem IsW1p.w1pNorm_lt_top {U : Set (Vec d)} {p : ℝ≥0∞} {f : Vec d → ℝ} {G : Vec d → Vec d}
    (h : IsW1p U p f G) : w1pNorm U p f G < ⊤ :=
  ENNReal.add_lt_top.2 ⟨h.1.eLpNorm_lt_top,
    ENNReal.sum_lt_top.2 fun i _ => (h.2.1.eval i).eLpNorm_lt_top⟩

/-- `W^{1,p}(B_r) ⊂ L^{dp/(d-p)}(B_r)`. -/
theorem IsW1p.memLp_sobolevConjugate {p : ℝ} (hp : 1 ≤ p) (hpd : p < d) {z : Vec d} {r : ℝ}
    (hr : 0 < r) {f : Vec d → ℝ} {G : Vec d → Vec d} (h : IsW1p (ball z r) (ENNReal.ofReal p) f G) :
    MemLp f (ENNReal.ofReal (d * p / (d - p))) (volume.restrict (ball z r)) := by
  obtain ⟨C, -, hA⟩ := exists_mean_poincare_one p hp hpd
  have hU0 := (volume_ball_pos_of_pos z hr).ne'
  have hUt := volume_ball_ne_top_of_pos z hr
  have hp1 : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have hG : PDE.eLpMeanNormOn (ball z r) (ENNReal.ofReal p) (fun x => euclideanNorm (G x)) < ⊤ :=
    (eLpMeanNormOn_lt_top_iff hU0 hUt).2
      ((h.eLpNorm_euclideanNorm_le_w1pNorm hp1).trans_lt h.w1pNorm_lt_top)
  have hdiff := (eLpMeanNormOn_lt_top_iff hU0 hUt).1
    ((hA z r hr f G h).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hG))
  have : IsFiniteMeasure (volume.restrict (ball z r)) := isFiniteMeasure_restrict.2 hUt
  have e : f = (fun x => f x - PDE.integralAverage (ball z r) f) +
      fun _ => PDE.integralAverage (ball z r) f := by
    funext x
    simp
  rw [e]
  exact hdiff.add (memLp_const _)

/-! ### The induction for (B.7) -/

/-- One step for (B.7): for `v ∈ W^{k+1,p}(B_r)` and the polynomial `P` of degree `≤ k` with
`∂^l P = (∂^l v)_{B_r}`, `|l| = k`, `v - P ∈ W^{k,p₁}(B_r)`, `p₁ = dp/(d - p)`, and
`‖∇^k (v - P)‖_{L̲^{p₁}} ≤ d^k C r ‖∇^{k+1} v‖_{L̲^p}`. -/
theorem appB_poincare_step (p : ℝ) (hp : 1 ≤ p) (hpd : p < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) (z : Vec d) (r : ℝ), 0 < r →
      ∀ (v : Vec d → ℝ) (g : List (Fin d) → Vec d → ℝ),
      IsWkp (ball z r) (ENNReal.ofReal p) (k + 1) v g →
        ∃ P : MvPolynomial (Fin d) ℝ, P.totalDegree ≤ k ∧
          IsWkp (ball z r) (ENNReal.ofReal (d * p / (d - p))) k (fun x => v x - eval x P)
            (fun l x => g l x - eval x (listPderiv l P)) ∧
          PDE.eLpMeanNormOn (ball z r) (ENNReal.ofReal (d * p / (d - p)))
              (kGradNorm k fun l x => g l x - eval x (listPderiv l P)) ≤
            ENNReal.ofReal ((d : ℝ) ^ k * C * r) *
              PDE.eLpMeanNormOn (ball z r) (ENNReal.ofReal p) (kGradNorm (k + 1) g) := by
  obtain ⟨CA, hCA, hA⟩ := exists_mean_poincare_one p hp hpd
  refine ⟨CA, hCA, fun k z r hr v g hv => ?_⟩
  obtain ⟨P, hPdeg, hPl⟩ := (hv.mono_order (Nat.le_succ k)).exists_polynomial_correction
    (isOpen_ball z r)
  have hw := hv.sub_eval (isBounded_ball z r) P
  have hq1 : 1 ≤ ENNReal.ofReal (d * p / (d - p)) := by
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  set h : List (Fin d) → Vec d → ℝ := fun l x => g l x - eval x (listPderiv l P) with hh
  have htop : ∀ w : Fin k → Fin d,
      PDE.eLpMeanNormOn (ball z r) (ENNReal.ofReal (d * p / (d - p))) (h (List.ofFn w)) ≤
        ENNReal.ofReal (CA * r) *
          PDE.eLpMeanNormOn (ball z r) (ENNReal.ofReal p) (kGradNorm (k + 1) g) := by
    intro w
    have hlen : (List.ofFn w).length = k := List.length_ofFn
    have e : h (List.ofFn w) = fun x =>
        g (List.ofFn w) x - PDE.integralAverage (ball z r) (g (List.ofFn w)) := by
      funext x
      simp only [hh, hPl _ hlen, eval_C]
    rw [e]
    refine (hA z r hr _ _ (hv.isW1p (l := List.ofFn w) (by omega))).trans
      (mul_le_mul' le_rfl ?_)
    have hG := (hv.isW1p (l := List.ofFn w) (by omega)).2.1.aestronglyMeasurable
    refine eLpNorm_mono_real
      ((PDE.continuous_vecEuclideanNorm.comp_aestronglyMeasurable hG).smul_measure _) fun x => ?_
    rw [Real.norm_of_nonneg (show 0 ≤ euclideanNorm _ from Real.sqrt_nonneg _)]
    simpa only [hlen] using euclideanNorm_cons_le_kGradNorm g (List.ofFn w) x
  refine ⟨P, hPdeg, ⟨hw.nil, fun l hl => (hw.isW1p (by omega)).memLp_sobolevConjugate hp hpd hr,
    fun l i hl => hw.weak l i (by omega)⟩, ?_⟩
  calc PDE.eLpMeanNormOn (ball z r) (ENNReal.ofReal (d * p / (d - p))) (kGradNorm k h)
      ≤ PDE.eLpMeanNormOn (ball z r) (ENNReal.ofReal (d * p / (d - p)))
          (fun x => ∑ w : Fin k → Fin d, |h (List.ofFn w) x|) := by
        refine eLpNorm_mono_real ((aestronglyMeasurable_kGradNorm fun w =>
          (hw.memLp (List.ofFn w) (by simp)).aestronglyMeasurable).smul_measure _) fun x => ?_
        rw [Real.norm_of_nonneg (show 0 ≤ kGradNorm k h x from Real.sqrt_nonneg _)]
        exact kGradNorm_le_sum_abs k h x
    _ ≤ ∑ w : Fin k → Fin d,
          PDE.eLpMeanNormOn (ball z r) (ENNReal.ofReal (d * p / (d - p))) (h (List.ofFn w)) :=
        appB_eLpMeanNormOn_sum_abs_le hq1 _ fun w _ =>
          (hw.memLp (List.ofFn w) (by simp)).aestronglyMeasurable
    _ ≤ ∑ _w : Fin k → Fin d, ENNReal.ofReal (CA * r) *
          PDE.eLpMeanNormOn (ball z r) (ENNReal.ofReal p) (kGradNorm (k + 1) g) :=
        Finset.sum_le_sum fun w _ => htop w
    _ = ENNReal.ofReal ((d : ℝ) ^ k * CA * r) *
          PDE.eLpMeanNormOn (ball z r) (ENNReal.ofReal p) (kGradNorm (k + 1) g) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, nsmul_eq_mul, ← mul_assoc]
        simp only [Fintype.card_fin]
        congr 1
        rw [mul_assoc ((d : ℝ) ^ k), ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (d : ℝ) ^ k),
          ENNReal.ofReal_pow (Nat.cast_nonneg d), ENNReal.ofReal_natCast, Nat.cast_pow]

/-- **(B.7) for every `k`**: for `p ∈ [1, d/k)` there is `C(k, p, d)` with
`inf_{w ∈ P_{k-1}} ‖v - w‖_{L̲^{dp/(d-kp)}(B_r(z))} ≤ C r^k ‖∇^k v‖_{L̲^p(B_r(z))}`. -/
theorem theorem_B_9_poincare (k : ℕ) (hk : 1 ≤ k) (p : ℝ) (hp : 1 ≤ p) (hpd : k * p < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Vec d) (r : ℝ), 0 < r →
      ∀ (v : Vec d → ℝ) (g : List (Fin d) → Vec d → ℝ),
      IsWkp (ball z r) (ENNReal.ofReal p) k v g →
        ⨅ P : {P : MvPolynomial (Fin d) ℝ // P.totalDegree ≤ k - 1},
          PDE.eLpMeanNormOn (ball z r) (ENNReal.ofReal (d * p / (d - k * p)))
            (fun x => v x - MvPolynomial.eval x P.1) ≤
          ENNReal.ofReal (C * r ^ k) *
            PDE.eLpMeanNormOn (ball z r) (ENNReal.ofReal p) (kGradNorm k g) := by
  induction k, hk using Nat.le_induction generalizing p with
  | base =>
    obtain ⟨C, hC, hS⟩ := theorem_B_9_one p hp (by simpa using hpd)
    refine ⟨C, hC, fun z r hr v g hv => ?_⟩
    obtain ⟨hnil, hw⟩ := isWkp_one_iff.1 hv
    have h1 := (hS z r hr v _).1 hw
    have e : kGradNorm 1 g = fun x => euclideanNorm (fun i => g [i] x) :=
      funext (kGradNorm_one g)
    simp only [Nat.cast_one, one_mul, pow_one, e]
    refine le_trans (le_iInf fun w => ?_) h1
    exact iInf_le_of_le ⟨MvPolynomial.C w, by simp⟩ (by simp)
  | succ k hk ih =>
    have hp0 : 0 < p := by linarith
    have hkp : p < d := by
      have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 k
      nlinarith
    obtain ⟨hk1, hexp⟩ := appB_sobolev_exponent_step hp0 hpd
    have hp1 : 1 ≤ d * p / (d - p) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    obtain ⟨C₁, hC₁, hstep⟩ := appB_poincare_step p hp hkp
    obtain ⟨C₂, hC₂, hS⟩ := ih (d * p / (d - p)) hp1 hk1
    have hd0 : (0 : ℝ) < d := by linarith
    refine ⟨C₂ * ((d : ℝ) ^ k * C₁), mul_pos hC₂ (mul_pos (pow_pos hd0 k) hC₁),
      fun z r hr v g hv => ?_⟩
    obtain ⟨P₀, hP₀, hw, hn⟩ := hstep k z r hr v g hv
    have hI := hS z r hr _ _ hw
    rw [← hexp]
    calc ⨅ P : {P : MvPolynomial (Fin d) ℝ // P.totalDegree ≤ k + 1 - 1},
          PDE.eLpMeanNormOn (ball z r)
            (ENNReal.ofReal (d * (d * p / (d - p)) / (d - k * (d * p / (d - p)))))
            (fun x => v x - MvPolynomial.eval x P.1)
        ≤ ⨅ Q : {Q : MvPolynomial (Fin d) ℝ // Q.totalDegree ≤ k - 1},
          PDE.eLpMeanNormOn (ball z r)
            (ENNReal.ofReal (d * (d * p / (d - p)) / (d - k * (d * p / (d - p)))))
            (fun x => (v x - eval x P₀) - MvPolynomial.eval x Q.1) := by
          refine le_iInf fun Q => iInf_le_of_le ⟨P₀ + Q.1, ?_⟩ (le_of_eq ?_)
          · refine (totalDegree_add _ _).trans (max_le ?_ ?_) <;> omega
          · congr 1
            funext x
            simp only [map_add]
            ring
      _ ≤ ENNReal.ofReal (C₂ * r ^ k) * (ENNReal.ofReal ((d : ℝ) ^ k * C₁ * r) *
            PDE.eLpMeanNormOn (ball z r) (ENNReal.ofReal p) (kGradNorm (k + 1) g)) :=
          hI.trans (mul_le_mul' le_rfl hn)
      _ = ENNReal.ofReal (C₂ * ((d : ℝ) ^ k * C₁) * r ^ (k + 1)) *
            PDE.eLpMeanNormOn (ball z r) (ENNReal.ofReal p) (kGradNorm (k + 1) g) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          ring

/-! ### The zero-boundary case -/

theorem isSpatialTest_listDerivative {U : Set (Vec d)} {φ : Vec d → ℝ} (hφ : IsSpatialTest U φ)
    (l : List (Fin d)) : IsSpatialTest U (listDerivative l φ) := by
  induction l with
  | nil => exact hφ
  | cons i l ih =>
    rw [listDerivative_cons]
    exact isSpatialTest_coordinateDerivative ih i

/-- `ψ - f ∈ W^{1,p}_0(U)` for a test `ψ` and `f ∈ W^{1,p}_0(U)`, `U` bounded. -/
theorem IsW01p.test_sub {U : Set (Vec d)} (hU : Bornology.IsBounded U) {p : ℝ≥0∞}
    {f : Vec d → ℝ} {G : Vec d → Vec d} (h : IsW01p U p f G) {ψ : Vec d → ℝ}
    (hψ : IsSpatialTest U ψ) :
    IsW01p U p (fun x => ψ x - f x) (fun x => gradient ψ x - G x) := by
  obtain ⟨⟨hf, hG, hw⟩, φ, hφ, hlim⟩ := h
  have hgψ : MemLp (gradient ψ) p (volume.restrict U) :=
    memLp_pi_iff.2 fun i => memLp_restrict_of_continuous_of_isBounded
      (contDiff_coordinateDerivative' hψ.1 i).continuous hU p
  refine ⟨⟨(memLp_restrict_of_continuous_of_isBounded hψ.1.continuous hU p).sub hf, hgψ.sub hG,
    fun i => hasWeakPartialDerivative_sub (hasWeakGradient_of_contDiff hψ.1 i) (hw i)⟩,
    fun n x => ψ x - φ n x, fun n => hψ.sub (hφ n), hlim.congr fun n => ?_⟩
  simp only [w1pNorm]
  congr 1
  · rw [← eLpNorm_neg]
    congr 1
    funext x
    simp only [Pi.neg_apply]
    ring
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← eLpNorm_neg]
    congr 1
    funext x
    rw [hψ.gradient_sub (hφ n) x]
    simp only [Pi.neg_apply, Pi.sub_apply]
    ring

/-- Every `∂^l v`, `|l| ≤ k`, of `v ∈ W^{k+1,p}_0(U)` is in `W^{1,p}_0(U)`. -/
theorem IsW0kp.isW01p {U : Set (Vec d)} {p : ℝ≥0∞} {k : ℕ} {v : Vec d → ℝ}
    {g : List (Fin d) → Vec d → ℝ} (h : IsW0kp U p (k + 1) v g) {l : List (Fin d)}
    (hl : l.length ≤ k) : IsW01p U p (g l) (fun x i => g (i :: l) x) := by
  obtain ⟨hw, φ, hφ, hlim⟩ := h
  refine ⟨hw.isW1p (by omega), fun n => listDerivative l (φ n),
    fun n => isSpatialTest_listDerivative (hφ n) l, ?_⟩
  set D : ℕ → List (Fin d) → Vec d → ℝ := fun n l x => listDerivative l (φ n) x - g l x
  have hb : ∀ n, w1pNorm U p (D n l) (fun x i => D n (i :: l) x) ≤
      2 * wkpNorm U p (k + 1) (D n) := by
    intro n
    set F : List (Fin d) → ℝ≥0∞ := fun l' => w1pNorm U p (D n l') (fun x i => D n (i :: l') x)
    calc F l = F (List.ofFn l.get) := by rw [List.ofFn_get]
      _ ≤ ∑ w : Fin l.length → Fin d, F (List.ofFn w) :=
          Finset.single_le_sum (f := fun w : Fin l.length → Fin d => F (List.ofFn w))
            (fun _ _ => zero_le) (Finset.mem_univ _)
      _ ≤ ∑ j ∈ Finset.range (k + 1), ∑ w : Fin j → Fin d, F (List.ofFn w) :=
          Finset.single_le_sum (f := fun j => ∑ w : Fin j → Fin d, F (List.ofFn w))
            (fun _ _ => zero_le) (Finset.mem_range.2 (by omega))
      _ ≤ 2 * wkpNorm U p (k + 1) (D n) := sum_w1pNorm_le_wkpNorm U p k (D n)
  have h2 : Tendsto (fun n => 2 * wkpNorm U p (k + 1) (D n)) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hlim (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun n => zero_le) hb

/-- One step for the zero-boundary case: `W^{k+1,p}_0(B_r) ⊂ W^{k,p₁}_0(B_r)`,
`p₁ = dp/(d - p)`. -/
theorem IsW0kp.lift_exponent {p : ℝ} (hp : 1 ≤ p) (hpd : p < d) {k : ℕ} {z : Vec d} {r : ℝ}
    (hr : 0 < r) {v : Vec d → ℝ} {g : List (Fin d) → Vec d → ℝ}
    (hv : IsW0kp (ball z r) (ENNReal.ofReal p) (k + 1) v g) :
    IsW0kp (ball z r) (ENNReal.ofReal (d * p / (d - p))) k v g := by
  obtain ⟨C0, -, hS⟩ := theorem_B_9_one p hp hpd
  have hp0 : 0 < p := by linarith
  have hd0 : (0 : ℝ) < d := by linarith
  have hq0 : 0 < d * p / (d - p) := div_pos (mul_pos hd0 hp0) (by linarith)
  have hp1 : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have hU0 := (volume_ball_pos_of_pos z hr).ne'
  have hUt := volume_ball_ne_top_of_pos z hr
  have h01 : ∀ l : List (Fin d), l.length ≤ k →
      IsW01p (ball z r) (ENNReal.ofReal p) (g l) (fun x i => g (i :: l) x) :=
    fun l hl => hv.isW01p hl
  obtain ⟨hw, φ, hφ, hlim⟩ := hv
  refine ⟨⟨hw.nil, fun l hl => (hw.isW1p (by omega)).memLp_sobolevConjugate hp hpd hr,
    fun l i hl => hw.weak l i (by omega)⟩, φ, hφ, ?_⟩
  set D : ℕ → List (Fin d) → Vec d → ℝ := fun n l x => listDerivative l (φ n) x - g l x
  set K : ℝ≥0∞ := ENNReal.ofReal (C0 * r) * volume (ball z r) ^ (-(1 / (d : ℝ)))
  have hK : K ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_ne_zero hU0 hUt)
  have hterm : ∀ n (l : List (Fin d)), l.length ≤ k →
      eLpNorm (D n l) (ENNReal.ofReal (d * p / (d - p))) (volume.restrict (ball z r)) ≤
        K * w1pNorm (ball z r) (ENNReal.ofReal p) (D n l) (fun x i => D n (i :: l) x) := by
    intro n l hl
    have hT := (h01 l hl).test_sub (isBounded_ball z r) (isSpatialTest_listDerivative (hφ n) l)
    have h1 := (hS z r hr _ _).2 hT
    exact (eLpNorm_le_of_eLpMeanNormOn_le hU0 hUt hp0 hq0 (one_div_sobolevConjugate hp0 hpd)
      h1).trans (mul_le_mul' le_rfl (hT.1.eLpNorm_euclideanNorm_le_w1pNorm hp1))
  have hb : ∀ n, wkpNorm (ball z r) (ENNReal.ofReal (d * p / (d - p))) k (D n) ≤
      K * (2 * wkpNorm (ball z r) (ENNReal.ofReal p) (k + 1) (D n)) := by
    intro n
    calc wkpNorm (ball z r) (ENNReal.ofReal (d * p / (d - p))) k (D n)
        ≤ ∑ j ∈ Finset.range (k + 1), ∑ w : Fin j → Fin d, K *
            w1pNorm (ball z r) (ENNReal.ofReal p) (D n (List.ofFn w))
              (fun x i => D n (i :: List.ofFn w) x) :=
          Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun w _ =>
            hterm n _ (by simpa [Nat.lt_succ_iff] using hj)
      _ = K * ∑ j ∈ Finset.range (k + 1), ∑ w : Fin j → Fin d,
            w1pNorm (ball z r) (ENNReal.ofReal p) (D n (List.ofFn w))
              (fun x i => D n (i :: List.ofFn w) x) := by
          simp only [Finset.mul_sum]
      _ ≤ K * (2 * wkpNorm (ball z r) (ENNReal.ofReal p) (k + 1) (D n)) :=
          mul_le_mul' le_rfl (sum_w1pNorm_le_wkpNorm _ _ _ _)
  have h2 : Tendsto (fun n => K * (2 * wkpNorm (ball z r) (ENNReal.ofReal p) (k + 1) (D n)))
      atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul
      (ENNReal.Tendsto.const_mul hlim (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))) (Or.inr hK)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun n => zero_le) hb

/-- One step for the zero-boundary case: for `v ∈ W^{k+1,p}_0(B_r)`,
`‖∇^k v‖_{L̲^{p₁}} ≤ d^k C r ‖∇^{k+1} v‖_{L̲^p}`. -/
theorem appB_zero_step (p : ℝ) (hp : 1 ≤ p) (hpd : p < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) (z : Vec d) (r : ℝ), 0 < r →
      ∀ (v : Vec d → ℝ) (g : List (Fin d) → Vec d → ℝ),
      IsW0kp (ball z r) (ENNReal.ofReal p) (k + 1) v g →
        PDE.eLpMeanNormOn (ball z r) (ENNReal.ofReal (d * p / (d - p))) (kGradNorm k g) ≤
          ENNReal.ofReal ((d : ℝ) ^ k * C * r) *
            PDE.eLpMeanNormOn (ball z r) (ENNReal.ofReal p) (kGradNorm (k + 1) g) := by
  obtain ⟨C0, hC0, hS⟩ := theorem_B_9_one p hp hpd
  refine ⟨C0, hC0, fun k z r hr v g hv => ?_⟩
  have hq1 : 1 ≤ ENNReal.ofReal (d * p / (d - p)) := by
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  have hw := hv.1
  have htop : ∀ w : Fin k → Fin d,
      PDE.eLpMeanNormOn (ball z r) (ENNReal.ofReal (d * p / (d - p))) (g (List.ofFn w)) ≤
        ENNReal.ofReal (C0 * r) *
          PDE.eLpMeanNormOn (ball z r) (ENNReal.ofReal p) (kGradNorm (k + 1) g) := by
    intro w
    have hlen : (List.ofFn w).length = k := List.length_ofFn
    refine ((hS z r hr _ _).2 (hv.isW01p hlen.le)).trans (mul_le_mul' le_rfl ?_)
    have hG := (hw.isW1p (l := List.ofFn w) (by omega)).2.1.aestronglyMeasurable
    refine eLpNorm_mono_real
      ((PDE.continuous_vecEuclideanNorm.comp_aestronglyMeasurable hG).smul_measure _) fun x => ?_
    rw [Real.norm_of_nonneg (show 0 ≤ euclideanNorm _ from Real.sqrt_nonneg _)]
    simpa only [hlen] using euclideanNorm_cons_le_kGradNorm g (List.ofFn w) x
  calc PDE.eLpMeanNormOn (ball z r) (ENNReal.ofReal (d * p / (d - p))) (kGradNorm k g)
      ≤ PDE.eLpMeanNormOn (ball z r) (ENNReal.ofReal (d * p / (d - p)))
          (fun x => ∑ w : Fin k → Fin d, |g (List.ofFn w) x|) := by
        refine eLpNorm_mono_real ((aestronglyMeasurable_kGradNorm fun w =>
          (hw.memLp (List.ofFn w) (by simp)).aestronglyMeasurable).smul_measure _) fun x => ?_
        rw [Real.norm_of_nonneg (show 0 ≤ kGradNorm k g x from Real.sqrt_nonneg _)]
        exact kGradNorm_le_sum_abs k g x
    _ ≤ ∑ w : Fin k → Fin d,
          PDE.eLpMeanNormOn (ball z r) (ENNReal.ofReal (d * p / (d - p))) (g (List.ofFn w)) :=
        appB_eLpMeanNormOn_sum_abs_le hq1 _ fun w _ =>
          (hw.memLp (List.ofFn w) (by simp)).aestronglyMeasurable
    _ ≤ ∑ _w : Fin k → Fin d, ENNReal.ofReal (C0 * r) *
          PDE.eLpMeanNormOn (ball z r) (ENNReal.ofReal p) (kGradNorm (k + 1) g) :=
        Finset.sum_le_sum fun w _ => htop w
    _ = ENNReal.ofReal ((d : ℝ) ^ k * C0 * r) *
          PDE.eLpMeanNormOn (ball z r) (ENNReal.ofReal p) (kGradNorm (k + 1) g) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, nsmul_eq_mul, ← mul_assoc]
        simp only [Fintype.card_fin]
        congr 1
        rw [mul_assoc ((d : ℝ) ^ k), ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (d : ℝ) ^ k),
          ENNReal.ofReal_pow (Nat.cast_nonneg d), ENNReal.ofReal_natCast, Nat.cast_pow]

/-- **The zero-boundary part of Theorem B.9 for every `k`**: for `p ∈ [1, d/k)` there is
`C(k, p, d)` with `‖v‖_{L̲^{dp/(d-kp)}(B_r(z))} ≤ C r^k ‖∇^k v‖_{L̲^p(B_r(z))}` for
`v ∈ W^{k,p}_0(B_r(z))`. -/
theorem theorem_B_9_zero (k : ℕ) (hk : 1 ≤ k) (p : ℝ) (hp : 1 ≤ p) (hpd : k * p < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Vec d) (r : ℝ), 0 < r →
      ∀ (v : Vec d → ℝ) (g : List (Fin d) → Vec d → ℝ),
      IsW0kp (ball z r) (ENNReal.ofReal p) k v g →
        PDE.eLpMeanNormOn (ball z r) (ENNReal.ofReal (d * p / (d - k * p))) v ≤
          ENNReal.ofReal (C * r ^ k) *
            PDE.eLpMeanNormOn (ball z r) (ENNReal.ofReal p) (kGradNorm k g) := by
  induction k, hk using Nat.le_induction generalizing p with
  | base =>
    obtain ⟨C, hC, hS⟩ := theorem_B_9_one p hp (by simpa using hpd)
    refine ⟨C, hC, fun z r hr v g hv => ?_⟩
    have h01 := IsW0kp.isW01p (k := 0) hv (l := []) le_rfl
    rw [hv.1.nil] at h01
    have e : kGradNorm 1 g = fun x => euclideanNorm (fun i => g [i] x) :=
      funext (kGradNorm_one g)
    simp only [Nat.cast_one, one_mul, pow_one, e]
    exact (hS z r hr v _).2 h01
  | succ k hk ih =>
    have hp0 : 0 < p := by linarith
    have hkp : p < d := by
      have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 k
      nlinarith
    obtain ⟨hk1, hexp⟩ := appB_sobolev_exponent_step hp0 hpd
    have hp1 : 1 ≤ d * p / (d - p) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    obtain ⟨C₁, hC₁, hstep⟩ := appB_zero_step p hp hkp
    obtain ⟨C₂, hC₂, hS⟩ := ih (d * p / (d - p)) hp1 hk1
    have hd0 : (0 : ℝ) < d := by linarith
    refine ⟨C₂ * ((d : ℝ) ^ k * C₁), mul_pos hC₂ (mul_pos (pow_pos hd0 k) hC₁),
      fun z r hr v g hv => ?_⟩
    have hI := hS z r hr v g (hv.lift_exponent hp hkp hr)
    rw [← hexp]
    calc PDE.eLpMeanNormOn (ball z r)
          (ENNReal.ofReal (d * (d * p / (d - p)) / (d - k * (d * p / (d - p))))) v
        ≤ ENNReal.ofReal (C₂ * r ^ k) * (ENNReal.ofReal ((d : ℝ) ^ k * C₁ * r) *
            PDE.eLpMeanNormOn (ball z r) (ENNReal.ofReal p) (kGradNorm (k + 1) g)) :=
          hI.trans (mul_le_mul' le_rfl (hstep k z r hr v g hv))
      _ = ENNReal.ofReal (C₂ * ((d : ℝ) ^ k * C₁) * r ^ (k + 1)) *
            PDE.eLpMeanNormOn (ball z r) (ENNReal.ofReal p) (kGradNorm (k + 1) g) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          ring

/-- **Theorem B.9** (local Sobolev–Poincaré inequality), every `k ≥ 1`: for `p ∈ [1, d/k)` there
is `C(k, p, d)` such that for every ball `B_r(z)` and `v ∈ W^{k,p}(B_r(z))`,
`inf_{w ∈ P_{k-1}} ‖v - w‖_{L̲^{dp/(d-kp)}(B_r(z))} ≤ C r^k ‖∇^k v‖_{L̲^p(B_r(z))}` (B.7), and
`w = 0` may be taken if `v ∈ W^{k,p}_0(B_r(z))`.

Filled gap (AKM 28266, cited from [96]): induction on `k` from `theorem_B_9_one`, subtracting the
polynomial of degree `≤ k - 1` whose derivatives of order `k - 1` are the averages of those of `v`
(none in the zero-boundary case), with `p₁ = dp/(d - p)` at each step. -/
theorem theorem_B_9 (k : ℕ) (hk : 1 ≤ k) (p : ℝ) (hp : 1 ≤ p) (hpd : k * p < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Vec d) (r : ℝ), 0 < r →
      ∀ (v : Vec d → ℝ) (g : List (Fin d) → Vec d → ℝ),
      (IsWkp (ball z r) (ENNReal.ofReal p) k v g →
        ⨅ P : {P : MvPolynomial (Fin d) ℝ // P.totalDegree ≤ k - 1},
          PDE.eLpMeanNormOn (ball z r) (ENNReal.ofReal (d * p / (d - k * p)))
            (fun x => v x - MvPolynomial.eval x P.1) ≤
          ENNReal.ofReal (C * r ^ k) *
            PDE.eLpMeanNormOn (ball z r) (ENNReal.ofReal p) (kGradNorm k g)) ∧
      (IsW0kp (ball z r) (ENNReal.ofReal p) k v g →
        PDE.eLpMeanNormOn (ball z r) (ENNReal.ofReal (d * p / (d - k * p))) v ≤
          ENNReal.ofReal (C * r ^ k) *
            PDE.eLpMeanNormOn (ball z r) (ENNReal.ofReal p) (kGradNorm k g)) := by
  obtain ⟨C₁, hC₁, h₁⟩ := theorem_B_9_poincare k hk p hp hpd
  obtain ⟨C₂, hC₂, h₂⟩ := theorem_B_9_zero k hk p hp hpd
  refine ⟨max C₁ C₂, lt_max_of_lt_left hC₁, fun z r hr v g => ⟨fun hv => ?_, fun hv => ?_⟩⟩
  · refine (h₁ z r hr v g hv).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hr.le k)
  · refine (h₂ z r hr v g hv).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hr.le k)

end QSH
