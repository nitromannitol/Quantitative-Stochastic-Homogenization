import QuantitativeStochasticHomogenization.Ch11.Sec03.EffectiveLagrangian
import QuantitativeStochasticHomogenization.Ch11.Sec03.MuMeasurability
import QuantitativeStochasticHomogenization.Ch11.Sec03.Stationarity
import QuantitativeStochasticHomogenization.Ch11.Sec01.LagrangianBasic

/-!
# The expectations `E[μ(□ₙ, p)]` and the limit (11.39)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 11.3, for a law `P` of Lagrangians satisfying `LagrangianLawHypotheses`:

* `integrable_mu_triadicCube`: `L ↦ μ(□ₙ, p)` is integrable, being measurable and bounded;
* `integrable_mu_partitionCube`, `integral_mu_partitionCube`: by stationarity, every subcube
  `z + □ₙ ⊆ □_{n+r}` has the same expected `μ(·, p)` as `□ₙ`;
* `tau_nonneg`: `τₙ(p) ≥ 0`, (11.42), from the subadditivity (11.21) and stationarity;
* `tendsto_integral_mu_effLagrangian`: `E[μ(□ₙ, p)] → L̄(p)`, (11.39).
-/

open MeasureTheory Filter

noncomputable section

namespace QSH

variable {d : ℕ} {Λ K : ℝ}

private theorem isBounded_triadicCube_aux (m : ℕ) : Bornology.IsBounded (triadicCube d m) := by
  refine (Metric.isBounded_closedBall (x := (0 : Vec d)) (r := (3 : ℝ) ^ m)).subset fun x hx => ?_
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have := mem_triadicCube_iff.mp hx i
  rw [Real.norm_eq_abs]
  have h0 : (0 : ℝ) < 3 ^ m := by positivity
  linarith

private theorem volume_triadicCube_ne_zero_aux (m : ℕ) : volume (triadicCube d m) ≠ 0 :=
  (isOpen_triadicCube m).measure_ne_zero volume
    ⟨0, mem_triadicCube_iff.mpr fun i => by simp⟩

/-- `L ↦ μ(□ₙ, p)` is integrable for a law of Lagrangians. -/
theorem integrable_mu_triadicCube {P : Measure (Lagrangian d Λ K)}
    (hP : LagrangianLawHypotheses P) (n : ℕ) (p : Vec d) :
    Integrable (fun L : Lagrangian d Λ K => L.mu (triadicCube d n) p) P := by
  have := hP.1
  have hb := isBounded_triadicCube_aux (d := d) n
  refine Integrable.of_bound
    ((measurable_mu (Λ := Λ) (K := K) (isOpen_triadicCube n) hb p).mono
      (lagrangianLocalSigma_le _) le_rfl).aestronglyMeasurable
    (max (K ^ 2 / 2) (Λ / 2 * euclideanSq p + K * euclideanNorm p))
    (Eventually.of_forall fun L => ?_)
  rw [Real.norm_eq_abs, abs_le]
  have h1 := L.neg_sq_div_two_le_mu hb.measure_lt_top.ne p
  have h2 := L.mu_le_growth hb (volume_triadicCube_ne_zero_aux n) p
  have h3 := le_max_left (K ^ 2 / 2) (Λ / 2 * euclideanSq p + K * euclideanNorm p)
  have h4 := le_max_right (K ^ 2 / 2) (Λ / 2 * euclideanSq p + K * euclideanNorm p)
  constructor <;> linarith [neg_div (2 : ℝ) (K ^ 2)]

/-- The translate identity: the subcube average is the unit-cube one at a translated
Lagrangian. -/
private theorem mu_partitionCube_eq (n : ℕ) {r : ℕ} (k : Fin d → Fin (3 ^ r)) (p : Vec d)
    (L : Lagrangian d Λ K) :
    L.mu (partitionCube n r k) p =
      (L.translate (latticeShift (partitionCenter n r k))).mu (triadicCube d n) p :=
  (L.mu_translate _ _ p).symm

/-- Stationarity: the subcubes `z + □ₙ ⊆ □_{n+r}` have the same expected `μ` as `□ₙ`. -/
theorem integral_mu_partitionCube {P : Measure (Lagrangian d Λ K)}
    (hP : LagrangianLawHypotheses P) (n : ℕ) {r : ℕ} (k : Fin d → Fin (3 ^ r)) (p : Vec d) :
    ∫ L, L.mu (partitionCube n r k) p ∂P = ∫ L, L.mu (triadicCube d n) p ∂P := by
  have hm : Measurable (fun L : Lagrangian d Λ K => L.mu (triadicCube d n) p) :=
    (measurable_mu (Λ := Λ) (K := K) (isOpen_triadicCube n) (isBounded_triadicCube_aux n)
      p).mono (lagrangianLocalSigma_le _) le_rfl
  simp_rw [mu_partitionCube_eq]
  rw [← integral_map (Lagrangian.measurable_translate _).aemeasurable hm.aestronglyMeasurable,
    hP.2.1 (partitionCenter n r k)]

/-- `L ↦ μ(z + □ₙ, p)` is integrable on every subcube `z + □ₙ ⊆ □_{n+r}`. -/
theorem integrable_mu_partitionCube {P : Measure (Lagrangian d Λ K)}
    (hP : LagrangianLawHypotheses P) (n : ℕ) {r : ℕ} (k : Fin d → Fin (3 ^ r)) (p : Vec d) :
    Integrable (fun L : Lagrangian d Λ K => L.mu (partitionCube n r k) p) P := by
  simp_rw [mu_partitionCube_eq]
  have h := integrable_mu_triadicCube hP n p
  rw [← hP.2.1 (partitionCenter n r k)] at h
  exact (integrable_map_measure h.aestronglyMeasurable
    (Lagrangian.measurable_translate _).aemeasurable).mp h

/-- `τₙ(p) ≥ 0`, (11.42). -/
theorem tau_nonneg {P : Measure (Lagrangian d Λ K)} (hP : LagrangianLawHypotheses P) (n : ℕ)
    (p : Vec d) : 0 ≤ tau P n p := by
  have hsum := integrable_finsetSum (Finset.univ : Finset (Fin d → Fin (3 ^ 1)))
    fun k _ => integrable_mu_partitionCube hP n k p
  have hle := integral_mono (integrable_mu_triadicCube hP (n + 1) p)
    (hsum.const_mul ((3 : ℝ) ^ d)⁻¹) fun L => L.mu_triadicCube_succ_le n p
  rw [integral_const_mul, integral_finsetSum _ fun k _ => integrable_mu_partitionCube hP n k p]
    at hle
  simp only [integral_mu_partitionCube hP n _ p, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul] at hle
  have h3 : ((3 : ℝ) ^ d)⁻¹ * ((3 ^ d : ℕ) * ∫ L, L.mu (triadicCube d n) p ∂P) =
      ∫ L, L.mu (triadicCube d n) p ∂P := by
    rw [← mul_assoc]
    push_cast
    rw [inv_mul_cancel₀ (by positivity), one_mul]
  unfold tau
  linarith

/-- (11.39): `E[μ(□ₙ, p)] → L̄(p)`. -/
theorem tendsto_integral_mu_effLagrangian {P : Measure (Lagrangian d Λ K)}
    (hP : LagrangianLawHypotheses P) (p : Vec d) :
    Tendsto (fun n : ℕ => ∫ L, L.mu (triadicCube d n) p ∂P) atTop
      (nhds (effLagrangian P p)) := by
  have := hP.1
  have hbdd : BddBelow (Set.range fun n : ℕ => ∫ L, L.mu (triadicCube d n) p ∂P) := by
    refine ⟨-(K ^ 2) / 2, ?_⟩
    rintro _ ⟨n, rfl⟩
    have := integral_mono (integrable_const (-(K ^ 2) / 2)) (integrable_mu_triadicCube hP n p)
      fun L => L.neg_sq_div_two_le_mu (isBounded_triadicCube_aux n).measure_lt_top.ne p
    simpa using this
  have hanti : Antitone fun n : ℕ => ∫ L, L.mu (triadicCube d n) p ∂P :=
    antitone_nat_of_succ_le fun n => by linarith [tau_nonneg hP n p, show tau P n p =
      (∫ L, L.mu (triadicCube d n) p ∂P) - ∫ L, L.mu (triadicCube d (n + 1)) p ∂P from rfl]
  have ht := tendsto_atTop_ciInf hanti hbdd
  rwa [effLagrangian, ht.limUnder_eq]

end QSH
