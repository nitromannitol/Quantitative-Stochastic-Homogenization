import QuantitativeStochasticHomogenization.Ch02.Sec01.DualMaximizer
import QuantitativeStochasticHomogenization.AppB.LipschitzPoincareL2
import QuantitativeStochasticHomogenization.Ch01.Sec02.TestPoincare
import QuantitativeStochasticHomogenization.Ch01.Sec04.DivCurlBounds

/-!
# The maximizer of `μ*(U, q)` on a bounded Lipschitz domain

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 2.1, the sentence after (2.1) (p. 38): for a bounded Lipschitz domain `U` the
supremum (2.1) is attained. The print calls this routine and gives no proof. Here it is proved by
the direct method with the `L²` Poincaré inequality on bounded Lipschitz domains (Proposition B.11
at `p = 2d/(d+2)`, `exists_poincare_sq_of_isLipschitzDomain`), as for (11.17) in
`Ch11/Sec02/MaximizerExistence.lean`.

* `exists_isDualMaximizer_of_poincare`: a maximizer exists on every bounded set `U` of positive
  measure on which the Poincaré inequality `∫_U (u - (u)_U)² ≤ C ∫_U |∇u|²` holds for `H¹(U)`.
  The gradients of a maximizing sequence are Cauchy in `L²(U)` by the expansion of (2.1) at the
  midpoint and `a ≥ I`; the functions, with their averages subtracted, are Cauchy by the Poincaré
  inequality; the limit lies in `H¹(U)` and attains the supremum, since (2.1) is concave.
  The constant `C` enters only the existence, not the value `μ*(U, q)`.
* `exists_isDualMaximizer_of_isLipschitzDomain`: the case of a bounded Lipschitz domain; for
  `d ≤ 1` a Lipschitz domain is convex and `exists_isDualMaximizer` applies.
-/

open MeasureTheory Filter Set
open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-- The expansion of (2.1) along a line, from that of (2.9) at `p = 0`. -/
private theorem dualTrialEnergy_add_smul_aux (a : CoefficientField d Λ) {U : Set (Vec d)}
    (hU : volume U ≠ ⊤) (q : Vec d) {G H : Vec d → Vec d} (hG : MemLp G 2 (volume.restrict U))
    (hH : MemLp H 2 (volume.restrict U)) (t : ℝ) :
    dualTrialEnergy a U q (fun x => G x + t • H x) = dualTrialEnergy a U q G +
      t * (⨍ x in U, (-dot (H x) ((a x).mulVec (G x)) + dot q (H x))) -
      t ^ 2 * ⨍ x in U, (1 / 2 : ℝ) * dot (H x) ((a x).mulVec (H x)) := by
  have h := defectTrialEnergy_add_smul a hU 0 q hG hH t
  simp only [defectTrialEnergy_zero_left, dot_zero_left', sub_zero] at h
  exact h

/-- `½ ∫_U |H|² ≤ ∫_U ½ H·aH`, from `a ≥ I`. -/
private theorem integral_half_sq_le_aux (a : CoefficientField d Λ) {U : Set (Vec d)}
    {H : Vec d → Vec d} (hH : MemLp H 2 (volume.restrict U)) :
    (1 / 2 : ℝ) * ∫ x in U, euclideanSq (H x) ≤
      ∫ x in U, (1 / 2 : ℝ) * dot (H x) ((a x).mulVec (H x)) := by
  rw [← integral_const_mul]
  exact integral_mono ((integrable_euclideanSq_of_memLp hH).const_mul _)
    ((integrable_dot_mulVec a U hH).const_mul _) fun x => by
      have := (a.elliptic x (H x)).1
      simp only
      linarith

/-- **Existence of the maximizer of (2.1) from a Poincaré inequality**, on a bounded set `U` of
positive measure. -/
theorem exists_isDualMaximizer_of_poincare (a : CoefficientField d Λ) {U : Set (Vec d)}
    (hUb : Bornology.IsBounded U) (hU0 : volume U ≠ 0)
    (hP : ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : Vec d → ℝ) (g : Vec d → Vec d), H1 U u g →
      ∫ x in U, (u x - ⨍ y in U, u y ∂volume) ^ 2 ≤ C * ∫ x in U, euclideanSq (g x))
    (q : Vec d) : ∃ (u : Vec d → ℝ) (g : Vec d → Vec d), IsDualMaximizer a U q u g := by
  obtain ⟨C, hC0, hP⟩ := hP
  have hUt : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have hV : 0 < volume.real U := ENNReal.toReal_pos hU0 hUt
  have hfin : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUt
  set μ := dualEnergy a U q with hμ
  have hle : ∀ {u' : Vec d → ℝ} {g' : Vec d → Vec d}, H1 U u' g' → dualTrialEnergy a U q g' ≤ μ :=
    fun h' => dualTrialEnergy_le_dualEnergy a hU0 hUt q h'
  have hav : ∀ {f : Vec d → ℝ}, ⨍ x in U, f x ∂volume = (volume.real U)⁻¹ * ∫ x in U, f x := by
    intro f
    rw [setAverage_eq, smul_eq_mul]
  -- near-maximizers
  have hex : ∀ n : ℕ, ∃ (u : Vec d → ℝ) (g : Vec d → Vec d), H1 U u g ∧
      μ - 1 / ((n : ℝ) + 1) < dualTrialEnergy a U q g := by
    intro n
    obtain ⟨_, ⟨u, g, hH, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup
      (s := {E : ℝ | ∃ (u : Vec d → ℝ) (g : Vec d → Vec d), H1 U u g ∧
        E = dualTrialEnergy a U q g})
      ⟨_, fun _ => 0, fun _ => 0, H1_zero U, rfl⟩
      (sub_lt_self μ (Nat.one_div_pos_of_nat (n := n)))
    exact ⟨u, g, hH, hlt⟩
  choose u g hH hlt using hex
  have hdg : ∀ n, MemLp (g n) 2 (volume.restrict U) := fun n => (hH n).2.1
  -- the gradients form a Cauchy sequence
  have hgrad : ∀ n k, ∫ x in U, euclideanSq (g n x - g k x) ≤
      volume.real U * (4 / ((n : ℝ) + 1) + 4 / ((k : ℝ) + 1)) := by
    intro n k
    have hD : MemLp (fun x => g n x - g k x) 2 (volume.restrict U) := (hdg n).sub (hdg k)
    have hm := (hH k).add_smul ((hH n).sub (hH k)) (1 / 2)
    have e1 := dualTrialEnergy_add_smul_aux a hUt q (hdg k) hD (1 / 2)
    have e2 := dualTrialEnergy_add_smul_aux a hUt q (hdg k) hD 1
    have hgn : (fun x => g k x + (1 : ℝ) • (g n x - g k x)) = g n := by
      funext x
      rw [one_smul, add_sub_cancel]
    rw [hgn] at e2
    have hmle := hle hm
    have hn := hlt n
    have hk := hlt k
    have hQ := integral_half_sq_le_aux a hD
    set Qi := ∫ x in U, (1 / 2 : ℝ) * dot (g n x - g k x) ((a x).mulVec (g n x - g k x))
    have hQa : ⨍ x in U, (1 / 2 : ℝ) * dot (g n x - g k x) ((a x).mulVec (g n x - g k x)) =
        (volume.real U)⁻¹ * Qi := hav
    rw [hQa] at e1 e2
    have h1 : (volume.real U)⁻¹ * Qi ≤ 2 * (1 / ((n : ℝ) + 1)) + 2 * (1 / ((k : ℝ) + 1)) := by
      linarith
    have hQi : Qi ≤ volume.real U * (2 * (1 / ((n : ℝ) + 1)) + 2 * (1 / ((k : ℝ) + 1))) :=
      (inv_mul_le_iff₀ hV).mp h1
    have e5 : volume.real U * (4 / ((n : ℝ) + 1) + 4 / ((k : ℝ) + 1)) =
        2 * (volume.real U * (2 * (1 / ((n : ℝ) + 1)) + 2 * (1 / ((k : ℝ) + 1)))) := by ring
    rw [e5]
    linarith
  set b : ℕ → ℝ := fun N => volume.real U * (8 / ((N : ℝ) + 1)) with hb_def
  have hb : ∀ n k N, N ≤ n → N ≤ k → ∫ x in U, euclideanSq (g n x - g k x) ≤ b N := by
    intro n k N hn hk
    refine (hgrad n k).trans (mul_le_mul_of_nonneg_left ?_ hV.le)
    have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have h1 : 4 / ((n : ℝ) + 1) ≤ 4 / ((N : ℝ) + 1) :=
      div_le_div_of_nonneg_left (by norm_num) hN (by exact_mod_cast Nat.add_le_add_right hn 1)
    have h2 : 4 / ((k : ℝ) + 1) ≤ 4 / ((N : ℝ) + 1) :=
      div_le_div_of_nonneg_left (by norm_num) hN (by exact_mod_cast Nat.add_le_add_right hk 1)
    have : (8 : ℝ) / ((N : ℝ) + 1) = 4 / ((N : ℝ) + 1) + 4 / ((N : ℝ) + 1) := by ring
    linarith
  have hb0 : Tendsto b atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (volume.real U * 8)
    rw [mul_zero] at h
    exact h.congr fun N => by simp only [hb_def]; ring
  -- the coordinates of the gradients converge
  have hcoord : ∀ i : Fin d, ∃ f : Vec d → ℝ, MemLp f 2 (volume.restrict U) ∧
      Tendsto (fun n => ∫ x in U, (g n x i - f x) ^ 2) atTop (𝓝 0) := by
    intro i
    refine exists_memLp_tendsto_integral_sq_sub (F := fun n x => g n x i)
      (fun n => MemLp.eval (hdg n) i) b (fun n k N hn hk => ?_) hb0
    refine le_trans (integral_mono ((MemLp.eval ((hdg n).sub (hdg k)) i).integrable_sq)
      (integrable_euclideanSq_of_memLp ((hdg n).sub (hdg k))) fun x => ?_) (hb n k N hn hk)
    exact sq_apply_le_euclideanSq (g n x - g k x) i
  choose G hG hGlim using hcoord
  set g₀ : Vec d → Vec d := fun x i => G i x with hg₀_def
  have hg2 : MemLp g₀ 2 (volume.restrict U) := memLp_pi_iff.mpr fun i => hG i
  have hglim : Tendsto (fun n => ∫ x in U, euclideanSq (g n x - g₀ x)) atTop (𝓝 0) := by
    have hsum : ∀ n, ∫ x in U, euclideanSq (g n x - g₀ x) =
        ∑ i, ∫ x in U, (g n x i - G i x) ^ 2 := by
      intro n
      have hI : ∀ i ∈ (Finset.univ : Finset (Fin d)),
          Integrable (fun x => (g n x i - G i x) ^ 2) (volume.restrict U) :=
        fun i _ => (MemLp.eval ((hdg n).sub hg2) i).integrable_sq
      rw [← integral_finsetSum _ hI]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp [euclideanSq, dot, g₀, pow_two]
    simp_rw [hsum]
    simpa using tendsto_finsetSum (Finset.univ : Finset (Fin d)) fun i _ => hGlim i
  -- the functions, with their averages subtracted, converge by the Poincaré inequality
  set avg : ℕ → ℝ := fun n => ⨍ x in U, u n x ∂volume with havg_def
  have hT : ∀ n, H1 U (fun x => u n x - avg n) (g n) := fun n => (hH n).sub_const hUt (avg n)
  have havg_sub : ∀ n k, ⨍ x in U, (u n x - u k x) ∂volume = avg n - avg k := by
    intro n k
    simp only [havg_def, hav]
    rw [integral_sub ((hH n).1.integrable one_le_two) ((hH k).1.integrable one_le_two),
      mul_sub]
  have hu : ∃ f : Vec d → ℝ, MemLp f 2 (volume.restrict U) ∧
      Tendsto (fun n => ∫ x in U, (u n x - avg n - f x) ^ 2) atTop (𝓝 0) := by
    refine exists_memLp_tendsto_integral_sq_sub (F := fun n x => u n x - avg n)
      (fun n => (hT n).1) (fun N => C * b N) (fun n k N hn hk => ?_) ?_
    · have h := hP _ _ ((hH n).sub (hH k))
      rw [havg_sub] at h
      have e : ∀ x, (u n x - avg n - (u k x - avg k)) ^ 2 =
          (u n x - u k x - (avg n - avg k)) ^ 2 := fun x => by ring
      simp only [e]
      exact h.trans (mul_le_mul_of_nonneg_left (hb n k N hn hk) hC0)
    · simpa using hb0.const_mul C
  obtain ⟨u₀, hu2, hulim⟩ := hu
  -- the limit is an `H¹(U)` function with weak gradient `g₀`
  have hH0 : H1 U u₀ g₀ := by
    refine ⟨hu2, hg2, fun i => ⟨?_, ?_, fun φ hφ => ?_⟩⟩
    · exact (show IntegrableOn u₀ U volume from hu2.integrable one_le_two).locallyIntegrableOn
    · exact (show IntegrableOn (fun x => g₀ x i) U volume from
        (MemLp.eval hg2 i).integrable one_le_two).locallyIntegrableOn
    · have hdφ : MemLp (fun x => coordinateDerivative i φ x) 2 (volume.restrict U) :=
        MemLp.eval (hφ.memLp_gradient (volume.restrict U)) i
      have t1 := tendsto_integral_mul_of_tendsto_integral_sq_sub hu2 hdφ (fun n => (hT n).1) hulim
      have hgi : Tendsto (fun n => ∫ x in U, (g n x i - g₀ x i) ^ 2) atTop (𝓝 0) := by
        refine squeeze_zero (fun n => integral_nonneg fun x => sq_nonneg _) (fun n => ?_) hglim
        exact integral_mono (MemLp.eval ((hdg n).sub hg2) i).integrable_sq
          (integrable_euclideanSq_of_memLp ((hdg n).sub hg2)) fun x =>
            sq_apply_le_euclideanSq (g n x - g₀ x) i
      have t2 := tendsto_integral_mul_of_tendsto_integral_sq_sub (MemLp.eval hg2 i)
        (hφ.memLp_two _) (fun n => MemLp.eval (hdg n) i) hgi
      have t3 := t1.congr fun n => (((hT n).2.2 i).2.2 φ hφ)
      exact tendsto_nhds_unique t3 t2.neg
  -- the first variation at `g₀` along `g n - g₀` tends to `0`
  have hlin : ∀ F : Vec d → Vec d, MemLp F 2 (volume.restrict U) →
      Tendsto (fun n => ∫ x in U, dot (F x) (g n x - g₀ x)) atTop (𝓝 0) := by
    intro F hF
    have hTi : ∀ i : Fin d, Tendsto (fun n => ∫ x in U, F x i * (g n x i - g₀ x i)) atTop
        (𝓝 0) := by
      intro i
      have h0 := tendsto_integral_mul_of_tendsto_integral_sq_sub (f := fun _ => (0 : ℝ))
        (h := fun x => F x i) (F := fun n x => g n x i - g₀ x i)
        (memLp_const 0) (MemLp.eval hF i) (fun n => MemLp.eval ((hdg n).sub hg2) i)
        (by simpa using (hGlim i))
      simpa [mul_comm] using h0
    have hsum : ∀ n, ∫ x in U, dot (F x) (g n x - g₀ x) =
        ∑ i, ∫ x in U, F x i * (g n x i - g₀ x i) := by
      intro n
      simp only [dot, Pi.sub_apply]
      exact integral_finsetSum _ fun i _ =>
        (MemLp.eval hF i).integrable_mul (MemLp.eval ((hdg n).sub hg2) i)
    simp_rw [hsum]
    simpa using tendsto_finsetSum (Finset.univ : Finset (Fin d)) fun i _ => hTi i
  have hag : MemLp (fun x => (a x).mulVec (g₀ x)) 2 (volume.restrict U) :=
    memLp_pi_iff.mpr fun i => memLp_coefficient_mulVec_apply a hg2 i
  set B : ℕ → ℝ := fun n =>
    ⨍ x in U, (-dot (g n x - g₀ x) ((a x).mulVec (g₀ x)) + dot q (g n x - g₀ x)) with hB_def
  have hB : Tendsto B atTop (𝓝 0) := by
    have hBn : ∀ n, B n = (volume.real U)⁻¹ * (-(∫ x in U, dot ((a x).mulVec (g₀ x))
        (g n x - g₀ x)) + ∫ x in U, dot q (g n x - g₀ x)) := by
      intro n
      have hD : MemLp (fun x => g n x - g₀ x) 2 (volume.restrict U) := (hdg n).sub hg2
      have i1 : Integrable (fun x => -dot (g n x - g₀ x) ((a x).mulVec (g₀ x)))
          (volume.restrict U) := (integrable_dot_of_memLp_two hD hag).neg
      have i2 : Integrable (fun x => dot q (g n x - g₀ x)) (volume.restrict U) :=
        integrable_dot_of_memLp_two (memLp_const q) hD
      simp only [hB_def, hav]
      rw [integral_add i1 i2, integral_neg]
      simp only [dot_comm' (g n _ - g₀ _)]
    have h := ((hlin _ hag).neg.add (hlin _ (memLp_const q))).const_mul (volume.real U)⁻¹
    rw [neg_zero, zero_add, mul_zero] at h
    exact h.congr fun n => (hBn n).symm
  -- concavity: `F(g n) ≤ F(g₀) + B n`, and `F(g n) → μ*(U, q)`
  have hup : ∀ n, dualTrialEnergy a U q (g n) ≤ dualTrialEnergy a U q g₀ + B n := by
    intro n
    have hD : MemLp (fun x => g n x - g₀ x) 2 (volume.restrict U) := (hdg n).sub hg2
    have e := dualTrialEnergy_add_smul_aux a hUt q hg2 hD 1
    have hgn : (fun x => g₀ x + (1 : ℝ) • (g n x - g₀ x)) = g n := by
      funext x
      rw [one_smul, add_sub_cancel]
    rw [hgn, one_mul, one_pow, one_mul] at e
    have hQ : 0 ≤ ⨍ x in U, (1 / 2 : ℝ) * dot (g n x - g₀ x) ((a x).mulVec (g n x - g₀ x)) :=
      setAverage_nonneg_of_nonneg fun x => by
        have h1 := (a.elliptic x (g n x - g₀ x)).1
        have h2 := euclideanSq_nonneg (g n x - g₀ x)
        linarith
    rw [e]
    linarith
  have hEn : Tendsto (fun n => dualTrialEnergy a U q (g n)) atTop (𝓝 μ) := by
    have h' : Tendsto (fun n : ℕ => μ - 1 / ((n : ℝ) + 1)) atTop (𝓝 μ) := by
      simpa using (tendsto_const_nhds (x := μ)).sub tendsto_one_div_add_atTop_nhds_zero_nat
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h' tendsto_const_nhds
      (fun n => (hlt n).le) fun n => hle (hH n)
  have hge : μ ≤ dualTrialEnergy a U q g₀ := by
    have h := le_of_tendsto_of_tendsto' hEn (tendsto_const_nhds.add hB) hup
    rwa [add_zero] at h
  exact ⟨u₀, g₀, hH0, le_antisymm (hle hH0) hge⟩

/-- **Existence of the maximizer of (2.1) on a bounded Lipschitz domain** (p. 38). For
`d ≥ 2` by `exists_isDualMaximizer_of_poincare` and the Poincaré inequality of Proposition B.11;
for `d ≤ 1` a Lipschitz domain is convex and `exists_isDualMaximizer` applies. -/
theorem exists_isDualMaximizer_of_isLipschitzDomain (a : CoefficientField d Λ) {U : Set (Vec d)}
    (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U) (q : Vec d) :
    ∃ (u : Vec d → ℝ) (g : Vec d → Vec d), IsDualMaximizer a U q u g := by
  rcases Nat.lt_or_ge d 2 with hd | hd
  · have hUc : Convex ℝ U := by
      obtain _ | _ | d := d
      · exact (Set.subsingleton_of_subsingleton).convex
      · exact convex_of_isPreconnected_vec_one hU.2.1.isPreconnected
      · omega
    exact exists_isDualMaximizer a hU.1 hUb hUc hU.2.1.nonempty q
  · obtain ⟨C, hC, hP⟩ := exists_poincare_sq_of_isLipschitzDomain hd hU hUb
    exact exists_isDualMaximizer_of_poincare a hUb (hU.1.measure_pos volume hU.2.1.nonempty).ne'
      ⟨C, hC, hP⟩ q

end QSH
