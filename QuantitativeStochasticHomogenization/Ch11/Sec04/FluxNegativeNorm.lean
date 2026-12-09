import QuantitativeStochasticHomogenization.Ch11.Sec03.MinimizerSubcubes
import QuantitativeStochasticHomogenization.Ch11.Sec01.LagrangianBasic
import QuantitativeStochasticHomogenization.Ch11.Sec02.MuDerivative
import QuantitativeStochasticHomogenization.Ch01.Sec04.Proposition112
import QuantitativeStochasticHomogenization.Ch01.Sec04.Corollary114
import QuantitativeStochasticHomogenization.Ch03.Sec03.ScalarRmsCalculus
import QuantitativeStochasticHomogenization.Ch01.Sec04.Proposition110

/-!
# The negative norm of the flux of the minimizer

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 11.4, proof of Lemma 11.11, Step 2, the deterministic part (11.73): for the minimizer
`v = v(·, □_m, p)` of `μ(□_m, p)` with gradient `g` and a constant vector `c` (later
`c = D L̄(p)`), the multiscale Poincaré inequality (Proposition 1.12), applied to each component of
the flux `D_pL(g, ·) - c`, gives
`‖D_pL(g, ·) - c‖_{Ĥ⁻¹(□_m)} ≤ C ‖D_pL(g, ·) - c‖_{L̲²(□_m)}
  + C Σ_{n<m} 3^n (|Z_n|⁻¹ Σ_z |(D_pL(g, ·))_{z+□_n} - c|²)^{1/2}`
(`vectorHatNegativeSobolevNorm_le_multiscale`).

By (11.26), `(D_pL(g_n, ·))_{z+□_n} = D_p μ(z + □_n, p)` for the minimizer `v_n` of
`μ(z + □_n, p)`, so by (11.7) and Jensen's inequality
`|(D_pL(g, ·))_{z+□_n} - c|² ≤ 2Λ² ⨍_{z+□_n} |g - g_n|² + 2 |D_p μ(z + □_n, p) - c|²`.
Gluing the minimizers `v_n` into a competitor `h` of `μ(□_m, p)`, the quadratic response (11.25)
bounds the average over `z` of the first term by `2Λ² · 2 (|Z_n|⁻¹ Σ_z μ(z + □_n, p) - μ(□_m, p))`
(`Lagrangian.IsMinimizer.vectorHatNegativeSobolevNorm_flux_sub_le`).

Finally, by (11.8), `‖D_pL(g, ·) - c‖_{L̲²(□_m)} ≤ K + Λ (‖g - p‖_{L̲²(□_m)} + |p|) + |c|`
(`Lagrangian.IsMinimizer.vectorRms_flux_sub_le`).
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

private theorem sq_apply_le_euclideanSq_flux (x : Vec d) (j : Fin d) :
    x j ^ 2 ≤ euclideanSq x := by
  simp only [euclideanSq, dot]
  rw [sq]
  exact Finset.single_le_sum (f := fun i => x i * x i) (fun i _ => mul_self_nonneg _)
    (Finset.mem_univ j)

/-- **The multiscale Poincaré inequality for vector fields** (proof of Lemma 11.11, Step 2): there
is `C(d) ≥ 0` such that for every `F ∈ L²(□_m)`, `‖F‖_{Ĥ⁻¹(□_m)}` is at most
`C ‖F‖_{L̲²(□_m)} + C Σ_{n<m} 3^n (|Z_n|⁻¹ Σ_z |(F)_{z+□_n}|²)^{1/2}`. -/
theorem vectorHatNegativeSobolevNorm_le_multiscale [NeZero d] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ) (F : Vec d → Vec d),
      MemLp F 2 (volume.restrict (triadicCube d m)) →
      vectorHatNegativeSobolevNorm (triadicCube d m) F ≤
        ENNReal.ofReal (C * vectorRms volume (triadicCube d m) F +
          C * ∑ n ∈ Finset.range m, (3 : ℝ) ^ n *
            √((((3 : ℝ) ^ (m - n)) ^ d)⁻¹ * ∑ z : Fin d → Fin (3 ^ (m - n)),
              euclideanSq (vectorAverage (partitionCube n (m - n) z) F))) := by
  obtain ⟨C₁₂, hC₁₂, h12⟩ := proposition_1_12 (d := d)
  refine ⟨d * C₁₂, by positivity, fun m F hF => ?_⟩
  set T : ℝ := ∑ n ∈ Finset.range m, (3 : ℝ) ^ n *
    √((((3 : ℝ) ^ (m - n)) ^ d)⁻¹ * ∑ z : Fin d → Fin (3 ^ (m - n)),
      euclideanSq (vectorAverage (partitionCube n (m - n) z) F)) with hT
  set R : ℝ := vectorRms volume (triadicCube d m) F with hR
  have hcomp : ∀ j : Fin d, ∀ n ∈ Finset.range m,
      √(1 / ((3 : ℝ) ^ (m - n)) ^ d * ∑ k : Fin d → Fin (3 ^ (m - n)),
          (⨍ x in partitionCube n (m - n) k, F x j) ^ 2) ≤
        √((((3 : ℝ) ^ (m - n)) ^ d)⁻¹ * ∑ z : Fin d → Fin (3 ^ (m - n)),
          euclideanSq (vectorAverage (partitionCube n (m - n) z) F)) := fun j n _ => by
    refine Real.sqrt_le_sqrt ?_
    rw [one_div]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ =>
      sq_apply_le_euclideanSq_flux (vectorAverage (partitionCube n (m - n) k) F) j)
      (by positivity)
  have hA : ∀ j : Fin d, C₁₂ * scalarRms volume (triadicCube d m) (fun x => F x j) +
      C₁₂ * ∑ n ∈ Finset.range m, (3 : ℝ) ^ n *
        √(1 / ((3 : ℝ) ^ (m - n)) ^ d * ∑ k : Fin d → Fin (3 ^ (m - n)),
          (⨍ x in partitionCube n (m - n) k, F x j) ^ 2) ≤ C₁₂ * R + C₁₂ * T := by
    intro j
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ hC₁₂)
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n hn => ?_) hC₁₂)
    · exact scalarRms_apply_le_vectorRms hF j
    · exact mul_le_mul_of_nonneg_left (hcomp j n hn) (by positivity)
  have hnn : ∀ j : Fin d, 0 ≤ C₁₂ * scalarRms volume (triadicCube d m) (fun x => F x j) +
      C₁₂ * ∑ n ∈ Finset.range m, (3 : ℝ) ^ n *
        √(1 / ((3 : ℝ) ^ (m - n)) ^ d * ∑ k : Fin d → Fin (3 ^ (m - n)),
          (⨍ x in partitionCube n (m - n) k, F x j) ^ 2) := fun j =>
    add_nonneg (mul_nonneg hC₁₂ (Real.sqrt_nonneg _))
      (mul_nonneg hC₁₂ (Finset.sum_nonneg fun n _ => by positivity))
  unfold vectorHatNegativeSobolevNorm
  calc ∑ j : Fin d, hatNegativeSobolevNorm (triadicCube d m) (fun x => F x j)
      ≤ ∑ j : Fin d, ENNReal.ofReal (C₁₂ * scalarRms volume (triadicCube d m)
          (fun x => F x j) + C₁₂ * ∑ n ∈ Finset.range m, (3 : ℝ) ^ n *
            √(1 / ((3 : ℝ) ^ (m - n)) ^ d * ∑ k : Fin d → Fin (3 ^ (m - n)),
              (⨍ x in partitionCube n (m - n) k, F x j) ^ 2)) :=
        Finset.sum_le_sum fun j _ => h12 m (fun x => F x j) (hF.eval j)
    _ = ENNReal.ofReal (∑ j : Fin d, (C₁₂ * scalarRms volume (triadicCube d m)
          (fun x => F x j) + C₁₂ * ∑ n ∈ Finset.range m, (3 : ℝ) ^ n *
            √(1 / ((3 : ℝ) ^ (m - n)) ^ d * ∑ k : Fin d → Fin (3 ^ (m - n)),
              (⨍ x in partitionCube n (m - n) k, F x j) ^ 2))) :=
        (ENNReal.ofReal_sum_of_nonneg fun j _ => hnn j).symm
    _ ≤ ENNReal.ofReal (∑ _j : Fin d, (C₁₂ * R + C₁₂ * T)) :=
        ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun j _ => hA j)
    _ = _ := by
        congr 1
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- The average over `□ₙ₊ᵣ` is the mean over the subcubes of the averages over the subcubes. -/
private theorem setAverage_triadicCube_eq_subcubeMean_flux (n r : ℕ) {f : Vec d → ℝ}
    (hf : IntegrableOn f (triadicCube d (n + r))) :
    ⨍ x in triadicCube d (n + r), f x =
      subcubeMean r fun z => ⨍ x in partitionCube n r z, f x := by
  rw [subcubeMean, setAverage_eq, smul_eq_mul, setIntegral_triadicCube_eq_sum n r hf,
    Finset.mul_sum, Finset.mul_sum, volumeReal_triadicCube_add]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [setAverage_eq, smul_eq_mul, volumeReal_partitionCube]
  have h1 : (0 : ℝ) < ((3 : ℝ) ^ n) ^ d := by positivity
  have h2 : (0 : ℝ) < ((3 : ℝ) ^ r) ^ d := by positivity
  field_simp

/-- The average of a vector field minus a constant. -/
private theorem vectorAverage_sub_const_flux {Q : Set (Vec d)} (hQ0 : volume Q ≠ 0)
    (hQ : volume Q ≠ ⊤) {G : Vec d → Vec d} (hG : MemLp G 2 (volume.restrict Q)) (c : Vec d) :
    vectorAverage Q (fun x => G x - c) = vectorAverage Q G - c := by
  have : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_restrict.mpr hQ
  funext j
  have hGj : Integrable (fun x => G x j) (volume.restrict Q) :=
    (hG.eval j).integrable one_le_two
  have hV : 0 < volume.real Q := ENNReal.toReal_pos hQ0 hQ
  simp only [vectorAverage, Pi.sub_apply, setAverage_eq, smul_eq_mul]
  rw [integral_sub hGj (integrable_const _), setIntegral_const, smul_eq_mul, mul_sub]
  field_simp

/-- The average of a difference of two vector fields. -/
private theorem vectorAverage_sub_flux {Q : Set (Vec d)} (hQ : volume Q ≠ ⊤)
    {G H : Vec d → Vec d}
    (hG : MemLp G 2 (volume.restrict Q)) (hH : MemLp H 2 (volume.restrict Q)) :
    vectorAverage Q (fun x => G x - H x) = vectorAverage Q G - vectorAverage Q H := by
  have : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_restrict.mpr hQ
  funext j
  have hGj : Integrable (fun x => G x j) (volume.restrict Q) :=
    (hG.eval j).integrable one_le_two
  have hHj : Integrable (fun x => H x j) (volume.restrict Q) :=
    (hH.eval j).integrable one_le_two
  simp only [vectorAverage, Pi.sub_apply, setAverage_eq, smul_eq_mul]
  rw [integral_sub hGj hHj, mul_sub]

private theorem euclideanSq_add_le_two_flux (x y : Vec d) :
    euclideanSq (x + y) ≤ 2 * euclideanSq x + 2 * euclideanSq y := by
  unfold euclideanSq dot
  simp only [Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (x i - y i)]

private theorem euclideanSq_sub_comm_flux (x y : Vec d) :
    euclideanSq (x - y) = euclideanSq (y - x) := by
  simp only [euclideanSq, dot, Pi.sub_apply]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem euclideanNorm_sq_flux (x : Vec d) : euclideanNorm x ^ 2 = euclideanSq x :=
  Real.sq_sqrt (euclideanSq_nonneg x)

private theorem euclideanNorm_sub_le_flux (u v : Vec d) :
    euclideanNorm (u - v) ≤ euclideanNorm u + euclideanNorm v := by
  have h := euclideanNorm_add_le u ((-1 : ℝ) • v)
  rw [euclideanNorm_smul_abs, abs_neg, abs_one, one_mul] at h
  have huv : u + (-1 : ℝ) • v = u - v := by
    funext l
    simp [sub_eq_add_neg]
  rwa [huv] at h

/-- The Euclidean norm of a vector field with square integrable coordinates is square
integrable. -/
private theorem memLp_euclideanNorm_of_coord_flux {μ : Measure (Vec d)} {G : Vec d → Vec d}
    (hG : ∀ i, MemLp (fun x => G x i) 2 μ) : MemLp (fun x => euclideanNorm (G x)) 2 μ := by
  have hm : AEStronglyMeasurable (fun x => euclideanNorm (G x)) μ := by
    unfold euclideanNorm euclideanSq dot
    exact Real.continuous_sqrt.comp_aestronglyMeasurable
      (Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
        (hG i).aestronglyMeasurable.mul (hG i).aestronglyMeasurable)
  refine (memLp_two_iff_integrable_sq hm).2 ?_
  have hpt : (fun x => euclideanNorm (G x) ^ 2) = fun x => ∑ i, (G x i) ^ 2 := by
    funext x
    rw [euclideanNorm_sq_flux]
    simp only [euclideanSq, dot, sq]
  rw [hpt]
  exact integrable_finsetSum _ fun i _ => (hG i).integrable_sq

namespace Lagrangian

private theorem memLp_gradient_flux {Λ K : ℝ} {L : Lagrangian d Λ K} {U : Set (Vec d)}
    (hU : volume U ≠ ⊤) {p : Vec d} {v : Vec d → ℝ} {g : Vec d → Vec d}
    (hv : L.IsMinimizer U p v g) : MemLp g 2 (volume.restrict U) := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hU
  convert hv.1.2.1.add (memLp_const p) using 1
  funext x
  simp

private theorem euclideanSq_flux_sub_le_flux {Λ K : ℝ} (L : Lagrangian d Λ K) (a b x : Vec d) :
    euclideanSq (L.flux a x - L.flux b x) ≤ Λ ^ 2 * euclideanSq (a - b) := by
  have h := L.euclideanNorm_flux_sub_le a b x
  have h0 : 0 ≤ euclideanNorm (L.flux a x - L.flux b x) := Real.sqrt_nonneg _
  have := pow_le_pow_left₀ h0 h 2
  rw [euclideanNorm_sq_flux, mul_pow, euclideanNorm_sq_flux] at this
  exact this

/-- **The averages of the flux on the subcubes**: for the minimizer `(v, g)` of `μ(□_{n+r}, p)`
and a constant vector `c`, the averages of `D_pL(g, ·) - c` on the subcubes `z + □ₙ` satisfy
`|Z|⁻¹ Σ_z |(D_pL(g, ·))_{z+□ₙ} - c|² ≤
  4Λ² (|Z|⁻¹ Σ_z μ(z + □ₙ, p) - μ(□ₙ₊ᵣ, p)) + 2 |Z|⁻¹ Σ_z |D_p μ(z + □ₙ, p) - c|²`. -/
theorem IsMinimizer.sum_euclideanSq_vectorAverage_flux_sub_le {Λ K : ℝ} {L : Lagrangian d Λ K}
    (n r : ℕ) {p : Vec d} {v : Vec d → ℝ} {g : Vec d → Vec d}
    (hv : L.IsMinimizer (triadicCube d (n + r)) p v g) (c : Vec d) :
    (((3 : ℝ) ^ r) ^ d)⁻¹ * ∑ z : Fin d → Fin (3 ^ r),
        euclideanSq (vectorAverage (partitionCube n r z) (fun x => L.flux (g x) x - c)) ≤
      4 * Λ ^ 2 * ((((3 : ℝ) ^ r) ^ d)⁻¹ * ∑ z : Fin d → Fin (3 ^ r),
          L.mu (partitionCube n r z) p - L.mu (triadicCube d (n + r)) p) +
        2 * ((((3 : ℝ) ^ r) ^ d)⁻¹ * ∑ z : Fin d → Fin (3 ^ r),
          euclideanSq (gradient (L.mu (partitionCube n r z)) p - c)) := by
  classical
  have hWb : Bornology.IsBounded (triadicCube d (n + r)) := isBounded_triadicCube (n + r)
  have hWt : volume (triadicCube d (n + r)) ≠ ⊤ := volume_triadicCube_ne_top d (n + r)
  have hQt := volume_partitionCube_ne_top (d := d) n r
  have hQ0 := volume_partitionCube_ne_zero (d := d) n r
  have hQW := partitionCube_subset (d := d) n r
  have hfin : IsFiniteMeasure (volume.restrict (triadicCube d (n + r))) :=
    isFiniteMeasure_restrict.mpr hWt
  choose v' g' hm using fun z : Fin d → Fin (3 ^ r) =>
    L.exists_isMinimizer ((hWb.subset (hQW z))) (hQ0 z) p
  obtain ⟨h, hhL, hh, hqr⟩ := hv.exists_gradient_glue n r hm
  have hgL : MemLp g 2 (volume.restrict (triadicCube d (n + r))) :=
    memLp_gradient_flux hWt hv
  have hSint : IntegrableOn (fun x => euclideanSq (h x - g x)) (triadicCube d (n + r)) :=
    integrable_euclideanSq_of_memLp (hhL.sub hgL)
  have hz : ∀ z : Fin d → Fin (3 ^ r),
      euclideanSq (vectorAverage (partitionCube n r z) (fun x => L.flux (g x) x - c)) ≤
        2 * Λ ^ 2 * (⨍ x in partitionCube n r z, euclideanSq (h x - g x)) +
          2 * euclideanSq (gradient (L.mu (partitionCube n r z)) p - c) := by
    intro z
    have := isFiniteMeasure_restrict.mpr (hQt z)
    have hgz : MemLp g 2 (volume.restrict (partitionCube n r z)) :=
      hgL.mono_measure (Measure.restrict_mono (hQW z) le_rfl)
    have hhz : MemLp h 2 (volume.restrict (partitionCube n r z)) :=
      hhL.mono_measure (Measure.restrict_mono (hQW z) le_rfl)
    have hfg : MemLp (fun x => L.flux (g x) x) 2 (volume.restrict (partitionCube n r z)) :=
      L.memLp_flux_comp (hQt z) hgz
    have hfh : MemLp (fun x => L.flux (h x) x) 2 (volume.restrict (partitionCube n r z)) :=
      L.memLp_flux_comp (hQt z) hhz
    have hB : gradient (L.mu (partitionCube n r z)) p =
        vectorAverage (partitionCube n r z) (fun x => L.flux (h x) x) := by
      rw [(hm z).gradient_mu (hWb.subset (hQW z)) (hQ0 z)]
      funext i
      simp only [vectorAverage, setAverage_eq]
      congr 1
      exact setIntegral_congr_fun (isOpen_partitionCube n r z).measurableSet fun x hx => by
        simp only [hh z x hx]
    have hsplit : vectorAverage (partitionCube n r z) (fun x => L.flux (g x) x - c) =
        vectorAverage (partitionCube n r z) (fun x => L.flux (g x) x - L.flux (h x) x) +
          (gradient (L.mu (partitionCube n r z)) p - c) := by
      rw [vectorAverage_sub_const_flux (hQ0 z) (hQt z) hfg,
        vectorAverage_sub_flux (hQt z) hfg hfh, hB]
      abel
    have hJ : euclideanSq (vectorAverage (partitionCube n r z)
        (fun x => L.flux (g x) x - L.flux (h x) x)) ≤
          ⨍ x in partitionCube n r z, euclideanSq (L.flux (g x) x - L.flux (h x) x) :=
      euclideanSq_vectorAverage_le (hQ0 z) (hQt z) (hfg.sub hfh)
    have hM : ⨍ x in partitionCube n r z, euclideanSq (L.flux (g x) x - L.flux (h x) x) ≤
        Λ ^ 2 * ⨍ x in partitionCube n r z, euclideanSq (h x - g x) := by
      have hi1 : IntegrableOn (fun x => euclideanSq (L.flux (g x) x - L.flux (h x) x))
          (partitionCube n r z) := integrable_euclideanSq_of_memLp (hfg.sub hfh)
      have hi2 : IntegrableOn (fun x => Λ ^ 2 * euclideanSq (h x - g x))
          (partitionCube n r z) :=
        (integrable_euclideanSq_of_memLp (hhz.sub hgz)).const_mul _
      calc ⨍ x in partitionCube n r z, euclideanSq (L.flux (g x) x - L.flux (h x) x)
          ≤ ⨍ x in partitionCube n r z, Λ ^ 2 * euclideanSq (h x - g x) :=
            setAverage_mono_of_integrableOn hi1 hi2 fun x => by
              rw [euclideanSq_sub_comm_flux (h x)]
              exact euclideanSq_flux_sub_le_flux L (g x) (h x) x
        _ = Λ ^ 2 * ⨍ x in partitionCube n r z, euclideanSq (h x - g x) := by
            rw [setAverage_eq, setAverage_eq, integral_const_mul, smul_eq_mul, smul_eq_mul]
            ring
    rw [hsplit]
    refine (euclideanSq_add_le_two_flux _ _).trans ?_
    nlinarith [hJ, hM]
  have key : subcubeMean r (fun z => euclideanSq (vectorAverage (partitionCube n r z)
        (fun x => L.flux (g x) x - c))) ≤
      2 * Λ ^ 2 * (subcubeMean r fun z => ⨍ x in partitionCube n r z, euclideanSq (h x - g x)) +
        2 * subcubeMean r (fun z => euclideanSq (gradient (L.mu (partitionCube n r z)) p - c)) := by
    have h1 := subcubeMean_le r hz
    rw [subcubeMean_add, subcubeMean_const_mul, subcubeMean_const_mul] at h1
    exact h1
  rw [← setAverage_triadicCube_eq_subcubeMean_flux n r hSint] at key
  have hΛ2 : 0 ≤ 2 * Λ ^ 2 := by positivity
  have := mul_le_mul_of_nonneg_left hqr hΛ2
  simp only [subcubeMean, one_div] at key this ⊢
  linarith

/-- **The negative norm of the flux of the minimizer** (proof of Lemma 11.11, Step 2, (11.73)):
there is `C(d) ≥ 0`, independent of `Λ, K, L, m, p, c`, such that for every minimizer `(v, g)` of
`μ(□_m, p)` and every constant vector `c`, `‖D_pL(g, ·) - c‖_{Ĥ⁻¹(□_m)}` is at most
`C ‖D_pL(g, ·) - c‖_{L̲²(□_m)} + C Σ_{n<m} 3^n (4Λ² (|Z_n|⁻¹ Σ_z μ(z + □_n, p) - μ(□_m, p))
  + 2 |Z_n|⁻¹ Σ_z |D_p μ(z + □_n, p) - c|²)^{1/2}`. -/
theorem IsMinimizer.vectorHatNegativeSobolevNorm_flux_sub_le [NeZero d] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Λ K : ℝ} (L : Lagrangian d Λ K) (m : ℕ) (p : Vec d)
      (v : Vec d → ℝ) (g : Vec d → Vec d), L.IsMinimizer (triadicCube d m) p v g →
      ∀ c : Vec d,
      vectorHatNegativeSobolevNorm (triadicCube d m) (fun x => L.flux (g x) x - c) ≤
        ENNReal.ofReal (C * vectorRms volume (triadicCube d m) (fun x => L.flux (g x) x - c) +
          C * ∑ n ∈ Finset.range m, (3 : ℝ) ^ n *
            √(4 * Λ ^ 2 * ((((3 : ℝ) ^ (m - n)) ^ d)⁻¹ *
                ∑ z : Fin d → Fin (3 ^ (m - n)), L.mu (partitionCube n (m - n) z) p -
                  L.mu (triadicCube d m) p) +
              2 * ((((3 : ℝ) ^ (m - n)) ^ d)⁻¹ * ∑ z : Fin d → Fin (3 ^ (m - n)),
                euclideanSq (gradient (L.mu (partitionCube n (m - n) z)) p - c)))) := by
  obtain ⟨C, hC, hgen⟩ := vectorHatNegativeSobolevNorm_le_multiscale (d := d)
  refine ⟨C, hC, fun {Λ K} L m p v g hv c => ?_⟩
  have : IsFiniteMeasure (volume.restrict (triadicCube d m)) :=
    isFiniteMeasure_restrict.mpr (volume_triadicCube_ne_top d m)
  have hgL : MemLp g 2 (volume.restrict (triadicCube d m)) :=
    memLp_gradient_flux (volume_triadicCube_ne_top d m) hv
  have hF : MemLp (fun x => L.flux (g x) x - c) 2 (volume.restrict (triadicCube d m)) :=
    (L.memLp_flux_comp (volume_triadicCube_ne_top d m) hgL).sub (memLp_const c)
  refine (hgen m _ hF).trans (ENNReal.ofReal_le_ofReal ?_)
  refine add_le_add_right (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_)
      (by positivity)) hC) _
  have hnm : n + (m - n) = m := by
    have := Finset.mem_range.mp hn
    omega
  have hv' : L.IsMinimizer (triadicCube d (n + (m - n))) p v g := by rwa [hnm]
  have h := IsMinimizer.sum_euclideanSq_vectorAverage_flux_sub_le n (m - n) hv' c
  rwa [hnm] at h

/-- Monotonicity of the normalized `L²` norm for square-integrable functions. -/
private theorem scalarRms_le_of_ae_le_flux {U : Set (Vec d)} {f g : Vec d → ℝ}
    (hf : MemLp f 2 (volume.restrict U)) (hg : MemLp g 2 (volume.restrict U))
    (h0 : ∀ᵐ x ∂volume.restrict U, 0 ≤ f x) (h : ∀ᵐ x ∂volume.restrict U, f x ≤ g x) :
    scalarRms volume U f ≤ scalarRms volume U g := by
  refine Real.sqrt_le_sqrt ?_
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  refine mul_le_mul_of_nonneg_left (integral_mono_ae hf.integrable_sq hg.integrable_sq ?_)
    (inv_nonneg.mpr measureReal_nonneg)
  filter_upwards [h0, h] with x hx0 hx
  exact pow_le_pow_left₀ hx0 hx 2

/-- **The size of the flux of the minimizer** (proof of Lemma 11.11, Step 2): for a minimizer
`(v, g)` of `μ(□_m, p)` and `Λ ≥ 0`, `‖D_pL(g, ·) - c‖_{L̲²(□_m)} ≤
K + Λ (‖g - p‖_{L̲²(□_m)} + |p|) + |c|`, by (11.8). -/
theorem IsMinimizer.vectorRms_flux_sub_le {Λ K : ℝ} (hΛ : 0 ≤ Λ) {L : Lagrangian d Λ K}
    (m : ℕ) {p : Vec d} {v : Vec d → ℝ} {g : Vec d → Vec d}
    (hv : L.IsMinimizer (triadicCube d m) p v g) (c : Vec d) :
    vectorRms volume (triadicCube d m) (fun x => L.flux (g x) x - c) ≤
      K + Λ * (vectorRms volume (triadicCube d m) (fun x => g x - p) + euclideanNorm p) +
        euclideanNorm c := by
  have hU0 := volume_triadicCube_ne_zero d m
  have hU := volume_triadicCube_ne_top d m
  have : IsFiniteMeasure (volume.restrict (triadicCube d m)) := isFiniteMeasure_restrict.mpr hU
  have hgL : MemLp g 2 (volume.restrict (triadicCube d m)) := memLp_gradient_flux hU hv
  have hgp : MemLp (fun x => g x - p) 2 (volume.restrict (triadicCube d m)) := hv.1.2.1
  have hF : MemLp (fun x => L.flux (g x) x - c) 2 (volume.restrict (triadicCube d m)) :=
    (L.memLp_flux_comp hU hgL).sub (memLp_const c)
  have ht : MemLp (fun x => euclideanNorm (g x - p)) 2 (volume.restrict (triadicCube d m)) :=
    memLp_euclideanNorm_of_coord_flux fun i => hgp.eval i
  have hs : MemLp (fun x => euclideanNorm (L.flux (g x) x - c)) 2
      (volume.restrict (triadicCube d m)) := memLp_euclideanNorm_of_coord_flux fun i => hF.eval i
  have hK : 0 ≤ K := by
    obtain ⟨x, hx⟩ := L.ae_euclideanNorm_flux_le.exists
    have h0 := hx 0
    have hz : euclideanNorm (0 : Vec d) = 0 := by simp [euclideanNorm, euclideanSq, dot]
    rw [hz, mul_zero, add_zero] at h0
    exact (Real.sqrt_nonneg _).trans h0
  have hp := euclideanNorm_nonneg p
  have hc := euclideanNorm_nonneg c
  set a : ℝ := K + Λ * euclideanNorm p + euclideanNorm c with ha
  have ha0 : 0 ≤ a := by positivity
  have hmain : ∀ᵐ x ∂volume.restrict (triadicCube d m),
      euclideanNorm (L.flux (g x) x - c) ≤ a + Λ * euclideanNorm (g x - p) := by
    filter_upwards [ae_restrict_of_ae L.ae_euclideanNorm_flux_le] with x hx
    have h1 := hx (g x)
    have h2 := euclideanNorm_sub_le_flux (L.flux (g x) x) c
    have h3 : euclideanNorm (g x) ≤ euclideanNorm (g x - p) + euclideanNorm p := by
      simpa using euclideanNorm_add_le (g x - p) p
    nlinarith [mul_le_mul_of_nonneg_left h3 hΛ]
  have hvr : vectorRms volume (triadicCube d m) (fun x => L.flux (g x) x - c) =
      scalarRms volume (triadicCube d m) (fun x => euclideanNorm (L.flux (g x) x - c)) := by
    simp only [vectorRms, scalarRms, euclideanNorm_sq_flux]
  have hvt : vectorRms volume (triadicCube d m) (fun x => g x - p) =
      scalarRms volume (triadicCube d m) (fun x => euclideanNorm (g x - p)) := by
    simp only [vectorRms, scalarRms, euclideanNorm_sq_flux]
  have hconst : scalarRms volume (triadicCube d m) (fun _ => a) = a := by
    simp only [scalarRms, setAverage_const hU0 hU, Real.sqrt_sq ha0]
  have hbd : MemLp (fun x => a + Λ * euclideanNorm (g x - p)) 2
      (volume.restrict (triadicCube d m)) := (memLp_const a).add (ht.const_mul Λ)
  calc vectorRms volume (triadicCube d m) (fun x => L.flux (g x) x - c)
      = scalarRms volume (triadicCube d m) (fun x => euclideanNorm (L.flux (g x) x - c)) := hvr
    _ ≤ scalarRms volume (triadicCube d m) (fun x => a + Λ * euclideanNorm (g x - p)) :=
        scalarRms_le_of_ae_le_flux hs hbd (Filter.Eventually.of_forall fun x => Real.sqrt_nonneg _)
          hmain
    _ ≤ scalarRms volume (triadicCube d m) (fun _ => a) +
        scalarRms volume (triadicCube d m) (fun x => Λ * euclideanNorm (g x - p)) :=
        scalarRms_add_le (memLp_const a) (ht.const_mul Λ)
    _ = a + Λ * vectorRms volume (triadicCube d m) (fun x => g x - p) := by
        rw [hconst, scalarRms_const_mul, abs_of_nonneg hΛ, hvt]
    _ = _ := by rw [ha]; ring

end Lagrangian

end QSH
