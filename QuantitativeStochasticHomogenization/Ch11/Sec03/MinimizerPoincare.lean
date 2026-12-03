import QuantitativeStochasticHomogenization.Ch01.Sec04.Corollary114
import QuantitativeStochasticHomogenization.Ch11.Sec03.MinimizerSubcubes

/-!
# The multiscale Poincaré inequality for the minimizer

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 1.4, Corollary 1.14, and Section 11.3, Lemma 11.6, (11.50).

* `exists_scalarRms_le_multiscale_of_H01`: the `H¹₀` form of the multiscale Poincaré inequality
  (1.46): there is `C(d) < ∞` such that, for every `m ∈ ℕ` and `u ∈ H¹₀(□_m)`,
  `‖u‖_{L̲²(□_m)} ≤ C ‖∇u‖_{L̲²(□_m)} +
  C Σ_{n=0}^m 3^n (|Z_n|⁻¹ Σ_{y ∈ Z_n} |(∇u)_{y+□_n}|²)^{1/2}`. It follows as in Corollary 1.14
  from the second part of Lemma 1.13 and Proposition 1.12 for each component of `∇u`, without
  centering since `u` vanishes on the boundary.
* `exists_setAverage_sq_sub_dot_le_of_isMinimizer`: the deterministic form of (11.50). For the
  minimizer `(v, g)` of `μ(□ₙ₊₁, p)`, `⨍ |v - p·x|²` is controlled by the energy `⨍ |g - p|²` and
  by the subadditivity defects of `μ` at all scales `k ≤ n + 1`, since the averages of `g` on the
  subcubes are close to `p` (`Lagrangian.IsMinimizer.sum_euclideanSq_vectorAverage_sub_le`).
  The weighted sum is estimated by the Cauchy–Schwarz inequality
  `(Σ_{k=0}^{n+1} 3^k √(Y_k))² ≤ 3^{n+2}/2 Σ_{k=0}^{n+1} 3^k Y_k`, as in Lemma 2.15.
-/

open MeasureTheory Set

noncomputable section

namespace QSH

variable {d : ℕ}

open BaseExponent

/-- The Cauchy–Schwarz estimate `(Σ_{k=0}^{n+1} 3^k √(Y_k))² ≤ 3^{n+2}/2 Σ_{k=0}^{n+1} 3^k Y_k`,
as in Lemma 2.15 (`sq_sum_three_pow_sqrt_le` in `Ch02/Sec02/Lemma215.lean`). -/
private theorem sq_sum_three_pow_mul_sqrt_le (n : ℕ) (Y : ℕ → ℝ) (hY : ∀ k, 0 ≤ Y k) :
    (∑ k ∈ Finset.range (n + 2), (3 : ℝ) ^ k * Real.sqrt (Y k)) ^ 2 ≤
      (3 : ℝ) ^ (n + 2) / 2 * ∑ k ∈ Finset.range (n + 2), (3 : ℝ) ^ k * Y k := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (n + 2))
    (fun k => Real.sqrt ((3 : ℝ) ^ k)) (fun k => Real.sqrt ((3 : ℝ) ^ k) * Real.sqrt (Y k))
  have e1 : ∀ k, Real.sqrt ((3 : ℝ) ^ k) * (Real.sqrt ((3 : ℝ) ^ k) * Real.sqrt (Y k)) =
      (3 : ℝ) ^ k * Real.sqrt (Y k) := fun k => by
    rw [← mul_assoc, Real.mul_self_sqrt (by positivity)]
  have e2 : ∀ k, Real.sqrt ((3 : ℝ) ^ k) ^ 2 = (3 : ℝ) ^ k := fun k => Real.sq_sqrt (by positivity)
  have e3 : ∀ k, (Real.sqrt ((3 : ℝ) ^ k) * Real.sqrt (Y k)) ^ 2 = (3 : ℝ) ^ k * Y k := fun k => by
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (hY k)]
  simp only [e1, e2, e3] at hcs
  refine hcs.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun k _ =>
    mul_nonneg (by positivity) (hY k)))
  rw [geom_sum_eq (by norm_num : (3 : ℝ) ≠ 1)]
  have : (0 : ℝ) ≤ 1 := zero_le_one
  linarith

/-- The average of `g - p` over a set of positive finite volume on which `g` is square integrable
is `(g)_U - p`. -/
private theorem vectorAverage_sub_const_of_memLp {U : Set (Vec d)} (hU0 : volume U ≠ 0)
    (hU : volume U ≠ ⊤) {g : Vec d → Vec d} (hg : MemLp g 2 (volume.restrict U)) (p : Vec d) :
    vectorAverage U (fun x => g x - p) = vectorAverage U g - p := by
  have := isFiniteMeasure_restrict.mpr hU
  have hV : 0 < volume.real U := ENNReal.toReal_pos hU0 hU
  funext i
  simp only [vectorAverage, Pi.sub_apply]
  rw [setAverage_eq, setAverage_eq, integral_sub ((MemLp.eval hg i).integrable one_le_two)
    (integrable_const _), integral_const, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    measureReal_restrict_apply_univ]
  field_simp

/-- **The multiscale Poincaré inequality (1.46) for `u ∈ H¹₀(□_m)`, without centering**: from
the second part of Lemma 1.13 and Proposition 1.12, as Corollary 1.14. -/
theorem exists_scalarRms_le_multiscale_of_H01 [NeZero d] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ) (u : Vec d → ℝ) (g : Vec d → Vec d), H01 (triadicCube d m) u g →
      scalarRms volume (triadicCube d m) u ≤
        C * vectorRms volume (triadicCube d m) g +
          C * ∑ n ∈ Finset.range (m + 1), (3 : ℝ) ^ n *
            √(1 / ((3 : ℝ) ^ (m - n)) ^ d * ∑ k : Fin d → Fin (3 ^ (m - n)),
              euclideanSq (vectorAverage (partitionCube n (m - n) k) g)) := by
  obtain ⟨C₁₂, hC₁₂, h12⟩ := proposition_1_12 (d := d)
  obtain ⟨C₁₃, hC₁₃, h13⟩ := lemma_1_13 (d := d)
  refine ⟨C₁₃ * (d * C₁₂), by positivity, fun m u g hu => ?_⟩
  set T := ∑ n ∈ Finset.range (m + 1), (3 : ℝ) ^ n *
    √(1 / ((3 : ℝ) ^ (m - n)) ^ d * ∑ k : Fin d → Fin (3 ^ (m - n)),
      euclideanSq (vectorAverage (partitionCube n (m - n) k) g)) with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun n _ => mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  have hR0 : 0 ≤ vectorRms volume (triadicCube d m) g := Real.sqrt_nonneg _
  have hcomp : ∀ i, hatNegativeSobolevNorm (triadicCube d m) (fun x => g x i) ≤
      ENNReal.ofReal (C₁₂ * vectorRms volume (triadicCube d m) g + C₁₂ * T) := by
    intro i
    refine (h12 m (fun x => g x i) (hu.2.1.eval i)).trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 := scalarRms_apply_le_vectorRms hu.2.1 i
    have h2 : ∑ n ∈ Finset.range m, (3 : ℝ) ^ n *
        √(1 / ((3 : ℝ) ^ (m - n)) ^ d * ∑ k : Fin d → Fin (3 ^ (m - n)),
          (⨍ x in partitionCube n (m - n) k, g x i) ^ 2) ≤ T := by
      rw [hT, Finset.sum_range_succ]
      have hlast : 0 ≤ (3 : ℝ) ^ m * √(1 / ((3 : ℝ) ^ (m - m)) ^ d *
          ∑ k : Fin d → Fin (3 ^ (m - m)),
            euclideanSq (vectorAverage (partitionCube m (m - m) k) g)) :=
        mul_nonneg (by positivity) (Real.sqrt_nonneg _)
      refine le_add_of_le_of_nonneg (Finset.sum_le_sum fun n _ => ?_) hlast
      refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by positivity)
      exact sq_apply_le_euclideanSq (vectorAverage (partitionCube n (m - n) k) g) i
    have := mul_le_mul_of_nonneg_left h1 hC₁₂
    have := mul_le_mul_of_nonneg_left h2 hC₁₂
    linarith
  have hb0 : 0 ≤ C₁₂ * vectorRms volume (triadicCube d m) g + C₁₂ * T :=
    add_nonneg (mul_nonneg hC₁₂ hR0) (mul_nonneg hC₁₂ hT0)
  have hvec : vectorHatNegativeSobolevNorm (triadicCube d m) g ≤
      ENNReal.ofReal (d * (C₁₂ * vectorRms volume (triadicCube d m) g + C₁₂ * T)) := by
    unfold vectorHatNegativeSobolevNorm
    calc ∑ j, hatNegativeSobolevNorm (triadicCube d m) (fun x => g x j)
        ≤ ∑ _j : Fin d, ENNReal.ofReal (C₁₂ * vectorRms volume (triadicCube d m) g + C₁₂ * T) :=
          Finset.sum_le_sum fun j _ => hcomp j
      _ = ENNReal.ofReal (d * (C₁₂ * vectorRms volume (triadicCube d m) g + C₁₂ * T)) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (s := Finset.univ)
            (f := fun _ : Fin d => C₁₂ * vectorRms volume (triadicCube d m) g + C₁₂ * T)
            (fun j _ => hb0)]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h := ((h13 m u g).2 hu).trans (mul_le_mul' le_rfl hvec)
  rw [← ENNReal.ofReal_mul hC₁₃, ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg hC₁₃ (mul_nonneg (Nat.cast_nonneg d) hb0))] at h
  calc scalarRms volume (triadicCube d m) u
      ≤ C₁₃ * (d * (C₁₂ * vectorRms volume (triadicCube d m) g + C₁₂ * T)) := h
    _ = C₁₃ * (d * C₁₂) * vectorRms volume (triadicCube d m) g + C₁₃ * (d * C₁₂) * T := by ring

/-- **Deterministic form of (11.50)**: for the minimizer `(v, g)` of `μ(□ₙ₊₁, p)`, the `L²` norm
of `v - p·x` is controlled by the energy of `g - p` and by the subadditivity defects of `μ` at all
scales `k ≤ n + 1`. -/
theorem exists_setAverage_sq_sub_dot_le_of_isMinimizer [NeZero d] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Λ K : ℝ) (L : Lagrangian d Λ K) (n : ℕ) (p : Vec d) (v : Vec d → ℝ)
      (g : Vec d → Vec d), L.IsMinimizer (triadicCube d (n + 1)) p v g →
      ⨍ x in triadicCube d (n + 1), (v x - dot p x) ^ 2 ≤
        C * ⨍ x in triadicCube d (n + 1), euclideanSq (g x - p) +
          C * (3 : ℝ) ^ n * ∑ k ∈ Finset.range (n + 2), (3 : ℝ) ^ k *
            ((((3 : ℝ) ^ (n + 1 - k)) ^ d)⁻¹ * ∑ z : Fin d → Fin (3 ^ (n + 1 - k)),
                L.mu (partitionCube k (n + 1 - k) z) p - L.mu (triadicCube d (n + 1)) p) := by
  obtain ⟨C₁, hC₁, h⟩ := exists_scalarRms_le_multiscale_of_H01 (d := d)
  refine ⟨18 * C₁ ^ 2 + 1, by positivity, fun Λ K L n p v g hv => ?_⟩
  have hUt : volume (triadicCube d (n + 1)) ≠ ⊤ := volume_triadicCube_ne_top d (n + 1)
  have hfin : IsFiniteMeasure (volume.restrict (triadicCube d (n + 1))) :=
    isFiniteMeasure_restrict.mpr hUt
  have hgL : MemLp g 2 (volume.restrict (triadicCube d (n + 1))) := by
    convert hv.1.2.1.add (memLp_const p) using 1
    funext x
    simp
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ → ℝ, ∀ k, Y k = 1 / ((3 : ℝ) ^ (n + 1 - k)) ^ d *
      ∑ z : Fin d → Fin (3 ^ (n + 1 - k)),
        euclideanSq (vectorAverage (partitionCube k (n + 1 - k) z) fun x => g x - p) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : ℕ → ℝ, ∀ k, Z k = (((3 : ℝ) ^ (n + 1 - k)) ^ d)⁻¹ *
      ∑ z : Fin d → Fin (3 ^ (n + 1 - k)), L.mu (partitionCube k (n + 1 - k) z) p -
        L.mu (triadicCube d (n + 1)) p :=
    ⟨_, fun _ => rfl⟩
  have hY0 : ∀ k, 0 ≤ Y k := fun k => by
    rw [hY]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => euclideanSq_nonneg _)
  have hYZ : ∀ k ∈ Finset.range (n + 2), Y k ≤ 2 * Z k := by
    intro k hk
    have hk' : k ≤ n + 1 := by
      have := Finset.mem_range.mp hk
      omega
    have hv' : L.IsMinimizer (triadicCube d (k + (n + 1 - k))) p v g := by
      rwa [Nat.add_sub_cancel' hk']
    have hb := hv'.sum_euclideanSq_vectorAverage_sub_le k (n + 1 - k)
    rw [Nat.add_sub_cancel' hk'] at hb
    have hY' : Y k = (((3 : ℝ) ^ (n + 1 - k)) ^ d)⁻¹ *
        ∑ z : Fin d → Fin (3 ^ (n + 1 - k)),
          euclideanSq (vectorAverage (partitionCube k (n + 1 - k) z) g - p) := by
      rw [hY, one_div]
      congr 1
      refine Finset.sum_congr rfl fun z _ => ?_
      have hsub := partitionCube_subset (d := d) k (n + 1 - k) z
      rw [Nat.add_sub_cancel' hk'] at hsub
      rw [vectorAverage_sub_const_of_memLp (volume_partitionCube_ne_zero k (n + 1 - k) z)
        (volume_partitionCube_ne_top k (n + 1 - k) z)
        (hgL.mono_measure (Measure.restrict_mono hsub le_rfl))]
    rw [hY', hZ]
    exact hb
  have hT : (∑ k ∈ Finset.range (n + 1 + 1), (3 : ℝ) ^ k *
      √(1 / ((3 : ℝ) ^ (n + 1 - k)) ^ d * ∑ z : Fin d → Fin (3 ^ (n + 1 - k)),
        euclideanSq (vectorAverage (partitionCube k (n + 1 - k) z) fun x => g x - p))) =
      ∑ k ∈ Finset.range (n + 2), (3 : ℝ) ^ k * √(Y k) :=
    Finset.sum_congr rfl fun k _ => by rw [hY]
  have hle := h (n + 1) _ _ hv.1
  rw [hT] at hle
  set T := ∑ k ∈ Finset.range (n + 2), (3 : ℝ) ^ k * √(Y k) with hTdef
  set R := vectorRms volume (triadicCube d (n + 1)) fun x => g x - p with hR
  set S := ∑ k ∈ Finset.range (n + 2), (3 : ℝ) ^ k * Z k with hS
  have hT2 : T ^ 2 ≤ 9 * (3 : ℝ) ^ n * S := by
    have h1 := sq_sum_three_pow_mul_sqrt_le n Y hY0
    have h2 : ∑ k ∈ Finset.range (n + 2), (3 : ℝ) ^ k * Y k ≤ 2 * S := by
      rw [hS, Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      calc (3 : ℝ) ^ k * Y k ≤ (3 : ℝ) ^ k * (2 * Z k) :=
            mul_le_mul_of_nonneg_left (hYZ k hk) (by positivity)
        _ = 2 * ((3 : ℝ) ^ k * Z k) := by ring
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ (n + 2) / 2)
    have : (3 : ℝ) ^ (n + 2) = 9 * (3 : ℝ) ^ n := by ring
    rw [this] at h1 h3
    linarith
  have hA0 : ∀ f : Vec d → ℝ, 0 ≤ ⨍ x in triadicCube d (n + 1), f x ^ 2 := fun f => by
    rw [setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr measureReal_nonneg) (integral_nonneg fun x => sq_nonneg _)
  have hint : Integrable (fun x => euclideanSq (g x - p))
      (volume.restrict (triadicCube d (n + 1))) :=
    integrable_euclideanSq_of_memLp hv.1.2.1
  have hconst : ∀ c : ℝ, ⨍ x in triadicCube d (n + 1), (euclideanSq (g x - p) + c) =
      (⨍ x in triadicCube d (n + 1), euclideanSq (g x - p)) + c := fun c => by
    rw [setAverage_add_of_integrableOn hint (integrableOn_const hUt),
      setAverage_const (volume_triadicCube_ne_zero d (n + 1)) hUt]
  have hasq : scalarRms volume (triadicCube d (n + 1)) (fun x => v x - dot p x) ^ 2 =
      ⨍ x in triadicCube d (n + 1), (v x - dot p x) ^ 2 :=
    Real.sq_sqrt (hA0 fun x => v x - dot p x)
  have hsum : (∑ k ∈ Finset.range (n + 2), (3 : ℝ) ^ k *
      ((((3 : ℝ) ^ (n + 1 - k)) ^ d)⁻¹ * ∑ z : Fin d → Fin (3 ^ (n + 1 - k)),
        L.mu (partitionCube k (n + 1 - k) z) p - L.mu (triadicCube d (n + 1)) p)) = S :=
    Finset.sum_congr rfl fun k _ => by rw [hZ]
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k hk => mul_nonneg (by positivity)
    (by have := hYZ k hk; have := hY0 k; linarith)
  rw [hsum, hconst, ← hasq]
  obtain ⟨E, hE⟩ : ∃ E, E = ⨍ x in triadicCube d (n + 1), euclideanSq (g x - p) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by
    rw [hE, setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr measureReal_nonneg)
      (integral_nonneg fun x => euclideanSq_nonneg _)
  have hRsq : R ^ 2 = E := Real.sq_sqrt (by rw [← hE]; exact hE0) |>.trans hE.symm
  rw [← hE]
  clear_value T R S
  have h1 : scalarRms volume (triadicCube d (n + 1)) (fun x => v x - dot p x) ^ 2 ≤
      (C₁ * R + C₁ * T) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
  have h2 : (C₁ * R + C₁ * T) ^ 2 ≤ 2 * C₁ ^ 2 * R ^ 2 + 2 * C₁ ^ 2 * T ^ 2 := by
    nlinarith [sq_nonneg (C₁ * R - C₁ * T)]
  have h3 := mul_le_mul_of_nonneg_left hT2 (sq_nonneg C₁)
  have h4 := mul_nonneg (sq_nonneg C₁) hE0
  have h5 : C₁ ^ 2 * R ^ 2 = C₁ ^ 2 * E := by rw [hRsq]
  have hM : 0 ≤ (3 : ℝ) ^ n * S := mul_nonneg (by positivity) hS0
  have h6 : 18 * C₁ ^ 2 * ((3 : ℝ) ^ n * S) ≤ (18 * C₁ ^ 2 + 1) ^ 2 * ((3 : ℝ) ^ n * S) :=
    mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg C₁, sq_nonneg (C₁ ^ 2)]) hM
  nlinarith

end QSH
