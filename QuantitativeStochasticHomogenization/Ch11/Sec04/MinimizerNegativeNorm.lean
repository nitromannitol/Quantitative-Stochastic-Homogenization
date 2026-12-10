import QuantitativeStochasticHomogenization.Ch11.Sec03.MinimizerSubcubes
import QuantitativeStochasticHomogenization.Ch01.Sec04.Proposition112
import QuantitativeStochasticHomogenization.Ch01.Sec04.Corollary114
import QuantitativeStochasticHomogenization.Ch01.Sec04.Proposition110

/-!
# The negative norm of the gradient of the minimizer

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 11.4, proof of Lemma 11.11, Step 1, the deterministic part (11.72): for the minimizer
`v = v(·, □_m, p)` of `μ(□_m, p)` with gradient `g`,
`‖g - p‖_{Ĥ⁻¹(□_m)} ≤ C ‖g - p‖_{L̲²(□_m)}
  + C Σ_{n=0}^{m-1} 3^n (|Z_n|⁻¹ Σ_z |(g)_{z+□_n} - p|²)^{1/2}`,
and, by (11.25) in the form of Lemma 11.6, `|Z_n|⁻¹ Σ_z |(g)_{z+□_n} - p|²` is at most twice the
subadditivity defect `|Z_n|⁻¹ Σ_z μ(z + □_n, p) - μ(□_m, p)`
(`Lagrangian.IsMinimizer.vectorHatNegativeSobolevNorm_sub_le`). The multiscale Poincaré inequality
(Proposition 1.12) is applied to each component of `g - p`, and the constant `C` depends only on
the dimension.

Moreover `‖g - p‖_{L̲²(□_m)} ≤ C (K + |p|)` with `C` depending only on `Λ`
(`Lagrangian.IsMinimizer.vectorRms_sub_le`): the quadratic response (11.25) against the competitor
`p` bounds `⨍ |g - p|²` by `2 (⨍ L(p, ·) - μ(□_m, p))`, where `⨍ L(p, ·) ≤ (Λ/2)|p|² + K|p|` by
(11.11) and `μ(□_m, p) = ⨍ L(g, ·) ≥ -K²/2` by (11.11). The two bounds are combined in
`Lagrangian.IsMinimizer.vectorHatNegativeSobolevNorm_sub_le_of_growth`.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

namespace Lagrangian

private theorem memLp_gradient_aux {Λ K : ℝ} {L : Lagrangian d Λ K} {U : Set (Vec d)}
    (hU : volume U ≠ ⊤) {p : Vec d} {v : Vec d → ℝ} {g : Vec d → Vec d}
    (hv : L.IsMinimizer U p v g) : MemLp g 2 (volume.restrict U) := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hU
  convert hv.1.2.1.add (memLp_const p) using 1
  funext x
  simp

private theorem average_component_sub_aux {Q : Set (Vec d)} (hQ0 : volume Q ≠ 0)
    (hQ : volume Q ≠ ⊤) {g : Vec d → Vec d} (hg : MemLp g 2 (volume.restrict Q)) (p : Vec d)
    (j : Fin d) :
    ⨍ x in Q, (g x j - p j) = vectorAverage Q g j - p j := by
  have : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_restrict.mpr hQ
  have hgj : Integrable (fun x => g x j) (volume.restrict Q) :=
    (hg.eval j).integrable one_le_two
  have hV : 0 < volume.real Q := ENNReal.toReal_pos hQ0 hQ
  simp only [vectorAverage, setAverage_eq, smul_eq_mul]
  rw [integral_sub hgj (integrable_const _), setIntegral_const, smul_eq_mul, mul_sub]
  field_simp

private theorem euclideanNorm_sq_aux (x : Vec d) : euclideanNorm x ^ 2 = euclideanSq x :=
  Real.sq_sqrt (euclideanSq_nonneg x)

private theorem sq_apply_le_euclideanSq_aux (x : Vec d) (j : Fin d) :
    x j ^ 2 ≤ euclideanSq x := by
  simp only [euclideanSq, dot]
  rw [sq]
  exact Finset.single_le_sum (f := fun i => x i * x i) (fun i _ => mul_self_nonneg _)
    (Finset.mem_univ j)

private theorem sqrt_component_le_aux {Λ K : ℝ} {L : Lagrangian d Λ K} (n r : ℕ) {p : Vec d}
    {v : Vec d → ℝ} {g : Vec d → Vec d} (hv : L.IsMinimizer (triadicCube d (n + r)) p v g)
    (j : Fin d) :
    √(1 / ((3 : ℝ) ^ r) ^ d * ∑ k : Fin d → Fin (3 ^ r),
        (⨍ x in partitionCube n r k, (g x j - p j)) ^ 2) ≤
      √(2 * ((((3 : ℝ) ^ r) ^ d)⁻¹ * ∑ z : Fin d → Fin (3 ^ r), L.mu (partitionCube n r z) p -
        L.mu (triadicCube d (n + r)) p)) := by
  refine Real.sqrt_le_sqrt ?_
  refine le_trans ?_ (hv.sum_euclideanSq_vectorAverage_sub_le n r)
  rw [one_div]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by positivity)
  have hgL := memLp_gradient_aux (volume_triadicCube_ne_top d (n + r)) hv
  have hgk : MemLp g 2 (volume.restrict (partitionCube n r k)) :=
    hgL.mono_measure (Measure.restrict_mono (partitionCube_subset n r k) le_rfl)
  rw [average_component_sub_aux (volume_partitionCube_ne_zero n r k)
    (volume_partitionCube_ne_top n r k) hgk p j]
  exact sq_apply_le_euclideanSq_aux (vectorAverage (partitionCube n r k) g - p) j

/-- **The negative norm of the gradient of the minimizer** (proof of Lemma 11.11, Step 1,
(11.72)): there is `C(d) ≥ 0`, independent of `Λ, K, L, m, p`, such that for every minimizer
`(v, g)` of `μ(□_m, p)`, `‖g - p‖_{Ĥ⁻¹(□_m)}` is at most
`C ‖g - p‖_{L̲²(□_m)} + C Σ_{n<m} 3^n (2 (|Z_n|⁻¹ Σ_z μ(z + □_n, p) - μ(□_m, p)))^{1/2}`. -/
theorem IsMinimizer.vectorHatNegativeSobolevNorm_sub_le [NeZero d] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Λ K : ℝ} (L : Lagrangian d Λ K) (m : ℕ) (p : Vec d)
      (v : Vec d → ℝ) (g : Vec d → Vec d), L.IsMinimizer (triadicCube d m) p v g →
      vectorHatNegativeSobolevNorm (triadicCube d m) (fun x => g x - p) ≤
        ENNReal.ofReal (C * vectorRms volume (triadicCube d m) (fun x => g x - p) +
          C * ∑ n ∈ Finset.range m, (3 : ℝ) ^ n *
            √(2 * ((((3 : ℝ) ^ (m - n)) ^ d)⁻¹ *
              ∑ z : Fin d → Fin (3 ^ (m - n)), L.mu (partitionCube n (m - n) z) p -
                L.mu (triadicCube d m) p))) := by
  obtain ⟨C₁₂, hC₁₂, h12⟩ := proposition_1_12 (d := d)
  refine ⟨d * C₁₂, by positivity, fun {Λ K} L m p v g hv => ?_⟩
  have hgp : MemLp (fun x => g x - p) 2 (volume.restrict (triadicCube d m)) := hv.1.2.1
  set T : ℝ := ∑ n ∈ Finset.range m, (3 : ℝ) ^ n *
    √(2 * ((((3 : ℝ) ^ (m - n)) ^ d)⁻¹ *
      ∑ z : Fin d → Fin (3 ^ (m - n)), L.mu (partitionCube n (m - n) z) p -
        L.mu (triadicCube d m) p)) with hT
  set R : ℝ := vectorRms volume (triadicCube d m) (fun x => g x - p) with hR
  have hcomp : ∀ j : Fin d, ∀ n ∈ Finset.range m,
      √(1 / ((3 : ℝ) ^ (m - n)) ^ d * ∑ k : Fin d → Fin (3 ^ (m - n)),
          (⨍ x in partitionCube n (m - n) k, (g x j - p j)) ^ 2) ≤
        √(2 * ((((3 : ℝ) ^ (m - n)) ^ d)⁻¹ *
          ∑ z : Fin d → Fin (3 ^ (m - n)), L.mu (partitionCube n (m - n) z) p -
            L.mu (triadicCube d m) p)) := fun j n hn => by
    have hnm : n + (m - n) = m := by
      have := Finset.mem_range.mp hn
      omega
    have h := sqrt_component_le_aux (n := n) (r := m - n) (by rwa [hnm]) j
    rwa [hnm] at h
  have hA : ∀ j : Fin d, C₁₂ * scalarRms volume (triadicCube d m) (fun x => g x j - p j) +
      C₁₂ * ∑ n ∈ Finset.range m, (3 : ℝ) ^ n *
        √(1 / ((3 : ℝ) ^ (m - n)) ^ d * ∑ k : Fin d → Fin (3 ^ (m - n)),
          (⨍ x in partitionCube n (m - n) k, (g x j - p j)) ^ 2) ≤ C₁₂ * R + C₁₂ * T := by
    intro j
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ hC₁₂)
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n hn => ?_) hC₁₂)
    · exact scalarRms_apply_le_vectorRms hgp j
    · exact mul_le_mul_of_nonneg_left (hcomp j n hn) (by positivity)
  have hnn : ∀ j : Fin d, 0 ≤ C₁₂ * scalarRms volume (triadicCube d m) (fun x => g x j - p j) +
      C₁₂ * ∑ n ∈ Finset.range m, (3 : ℝ) ^ n *
        √(1 / ((3 : ℝ) ^ (m - n)) ^ d * ∑ k : Fin d → Fin (3 ^ (m - n)),
          (⨍ x in partitionCube n (m - n) k, (g x j - p j)) ^ 2) := fun j =>
    add_nonneg (mul_nonneg hC₁₂ (Real.sqrt_nonneg _))
      (mul_nonneg hC₁₂ (Finset.sum_nonneg fun n _ => by positivity))
  unfold vectorHatNegativeSobolevNorm
  calc ∑ j : Fin d, hatNegativeSobolevNorm (triadicCube d m) (fun x => (g x - p) j)
      ≤ ∑ j : Fin d, ENNReal.ofReal (C₁₂ * scalarRms volume (triadicCube d m)
          (fun x => g x j - p j) + C₁₂ * ∑ n ∈ Finset.range m, (3 : ℝ) ^ n *
            √(1 / ((3 : ℝ) ^ (m - n)) ^ d * ∑ k : Fin d → Fin (3 ^ (m - n)),
              (⨍ x in partitionCube n (m - n) k, (g x j - p j)) ^ 2)) :=
        Finset.sum_le_sum fun j _ => h12 m (fun x => g x j - p j) (hgp.eval j)
    _ = ENNReal.ofReal (∑ j : Fin d, (C₁₂ * scalarRms volume (triadicCube d m)
          (fun x => g x j - p j) + C₁₂ * ∑ n ∈ Finset.range m, (3 : ℝ) ^ n *
            √(1 / ((3 : ℝ) ^ (m - n)) ^ d * ∑ k : Fin d → Fin (3 ^ (m - n)),
              (⨍ x in partitionCube n (m - n) k, (g x j - p j)) ^ 2))) :=
        (ENNReal.ofReal_sum_of_nonneg fun j _ => hnn j).symm
    _ ≤ ENNReal.ofReal (∑ _j : Fin d, (C₁₂ * R + C₁₂ * T)) :=
        ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun j _ => hA j)
    _ = _ := by
        congr 1
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

private theorem average_toFun_const_le_aux {Λ K : ℝ} (L : Lagrangian d Λ K) {U : Set (Vec d)}
    (hU0 : volume U ≠ 0) (hU : volume U ≠ ⊤) (p : Vec d) :
    ⨍ x in U, L.toFun p x ≤ Λ / 2 * euclideanSq p + K * euclideanNorm p := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hU
  have hint := L.integrable_toFun_comp hU (G := fun _ => p) (memLp_const p)
  calc ⨍ x in U, L.toFun p x ≤ ⨍ x in U, (Λ / 2 * euclideanSq p + K * euclideanNorm p) :=
        setAverage_mono_of_integrableOn hint (integrable_const _) fun x => L.growth_upper p x
    _ = _ := setAverage_const hU0 hU _

private theorem neg_sq_le_average_toFun_aux {Λ K : ℝ} (L : Lagrangian d Λ K) {U : Set (Vec d)}
    (hU0 : volume U ≠ 0) (hU : volume U ≠ ⊤) {g : Vec d → Vec d}
    (hg : MemLp g 2 (volume.restrict U)) :
    -(K ^ 2 / 2) ≤ ⨍ x in U, L.toFun (g x) x := by
  have hint := L.integrable_toFun_comp hU hg
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hU
  calc -(K ^ 2 / 2) = ⨍ x in U, -(K ^ 2 / 2) := (setAverage_const hU0 hU _).symm
    _ ≤ ⨍ x in U, L.toFun (g x) x :=
        setAverage_mono_of_integrableOn (integrable_const _) hint fun x => by
          have h := L.growth_lower (g x) x
          have hs := euclideanNorm_sq_aux (g x)
          nlinarith [sq_nonneg (euclideanNorm (g x) - K)]

private theorem euclideanSq_sub_comm_aux (x y : Vec d) :
    euclideanSq (x - y) = euclideanSq (y - x) := by
  simp only [euclideanSq, dot, Pi.sub_apply]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **The energy of the minimizer** (proof of Lemma 11.11, Step 1): for a minimizer `(v, g)` of
`μ(□_m, p)`, `⨍_{□_m} |g - p|² ≤ Λ |p|² + 2K|p| + K²`, by the quadratic response
(11.25) against the competitor `p` and (11.11). -/
theorem IsMinimizer.average_euclideanSq_sub_le {Λ K : ℝ} (L : Lagrangian d Λ K) (m : ℕ)
    (p : Vec d) (v : Vec d → ℝ) (g : Vec d → Vec d)
    (hv : L.IsMinimizer (triadicCube d m) p v g) :
    ⨍ x in triadicCube d m, euclideanSq (g x - p) ≤
      Λ * euclideanSq p + 2 * K * euclideanNorm p + K ^ 2 := by
  have hUb := isBounded_triadicCube (d := d) m
  have hU0 := volume_triadicCube_ne_zero d m
  have hU := volume_triadicCube_ne_top d m
  have hw : H01 (triadicCube d m) (fun x => dot p x - dot p x) (fun _ => p - p) := by
    have h := H01_zero (triadicCube d m)
    simpa only [sub_self] using h
  have hq := (hv.quadraticResponse hUb hU0 (w := fun x => dot p x) (h := fun _ => p) hw).1
  have h1 := average_toFun_const_le_aux L hU0 hU p
  have h2 := neg_sq_le_average_toFun_aux L hU0 hU (memLp_gradient_aux hU hv)
  rw [hv.2] at h2
  simp only [euclideanSq_sub_comm_aux p] at hq
  linarith

/-- **The size of the gradient of the minimizer** (proof of Lemma 11.11, Step 1): there is `C(Λ)`
such that `‖g - p‖_{L̲²(□_m)} ≤ C (K + |p|)` for every minimizer `(v, g)` of `μ(□_m, p)` and
`K ≥ 0`. -/
theorem IsMinimizer.vectorRms_sub_le (Λ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {K : ℝ}, 0 ≤ K → ∀ (L : Lagrangian d Λ K) (m : ℕ) (p : Vec d)
      (v : Vec d → ℝ) (g : Vec d → Vec d), L.IsMinimizer (triadicCube d m) p v g →
      vectorRms volume (triadicCube d m) (fun x => g x - p) ≤ C * (K + euclideanNorm p) := by
  refine ⟨1 + √|Λ|, by positivity, fun {K} hK L m p v g hv => ?_⟩
  have h := hv.average_euclideanSq_sub_le L m p v g
  have hp := euclideanNorm_nonneg p
  have hps := euclideanNorm_sq_aux p
  have hs := Real.sq_sqrt (abs_nonneg Λ)
  have hs0 := Real.sqrt_nonneg |Λ|
  have hΛ : Λ * euclideanSq p ≤ |Λ| * euclideanSq p :=
    mul_le_mul_of_nonneg_right (le_abs_self Λ) (euclideanSq_nonneg p)
  refine Real.sqrt_le_iff.mpr ⟨by positivity, h.trans ?_⟩
  have e : |Λ| * euclideanSq p = (√|Λ| * euclideanNorm p) ^ 2 := by
    rw [mul_pow, hs, hps]
  nlinarith [mul_nonneg hs0 hp, mul_nonneg hs0 hK, mul_nonneg hK hp,
    mul_nonneg hs0 (mul_nonneg hK hp)]

/-- **The negative norm of the gradient of the minimizer, in terms of the data** (proof of
Lemma 11.11, Step 1): there is `C(d, Λ)` such that for every minimizer `(v, g)` of `μ(□_m, p)` and
`K ≥ 0`, `‖g - p‖_{Ĥ⁻¹(□_m)}` is at most
`C (K + |p|) + C Σ_{n<m} 3^n (2 (|Z_n|⁻¹ Σ_z μ(z + □_n, p) - μ(□_m, p)))^{1/2}`. -/
theorem IsMinimizer.vectorHatNegativeSobolevNorm_sub_le_of_growth [NeZero d] (Λ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {K : ℝ}, 0 ≤ K → ∀ (L : Lagrangian d Λ K) (m : ℕ) (p : Vec d)
      (v : Vec d → ℝ) (g : Vec d → Vec d), L.IsMinimizer (triadicCube d m) p v g →
      vectorHatNegativeSobolevNorm (triadicCube d m) (fun x => g x - p) ≤
        ENNReal.ofReal (C * (K + euclideanNorm p) +
          C * ∑ n ∈ Finset.range m, (3 : ℝ) ^ n *
            √(2 * ((((3 : ℝ) ^ (m - n)) ^ d)⁻¹ *
              ∑ z : Fin d → Fin (3 ^ (m - n)), L.mu (partitionCube n (m - n) z) p -
                L.mu (triadicCube d m) p))) := by
  obtain ⟨C₁, hC₁, h1⟩ := IsMinimizer.vectorHatNegativeSobolevNorm_sub_le (d := d)
  obtain ⟨C₂, hC₂, h2⟩ := IsMinimizer.vectorRms_sub_le (d := d) Λ
  refine ⟨C₁ * C₂ + C₁, by positivity, fun {K} hK L m p v g hv => ?_⟩
  refine (h1 L m p v g hv).trans (ENNReal.ofReal_le_ofReal ?_)
  have hr := h2 hK L m p v g hv
  have hp := euclideanNorm_nonneg p
  have hS : 0 ≤ ∑ n ∈ Finset.range m, (3 : ℝ) ^ n *
      √(2 * ((((3 : ℝ) ^ (m - n)) ^ d)⁻¹ *
        ∑ z : Fin d → Fin (3 ^ (m - n)), L.mu (partitionCube n (m - n) z) p -
          L.mu (triadicCube d m) p)) :=
    Finset.sum_nonneg fun n _ => by positivity
  nlinarith [mul_le_mul_of_nonneg_left hr hC₁, mul_nonneg (mul_nonneg hC₁ hC₂) hS,
    mul_nonneg hC₁ (add_nonneg hK hp)]

end Lagrangian

end QSH
