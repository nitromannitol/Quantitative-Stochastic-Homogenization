import QuantitativeStochasticHomogenization.Ch11.Sec02.Subadditivity
import QuantitativeStochasticHomogenization.Ch11.Sec01.LagrangianBasic

/-!
# The minimizer `v(·, U, p)` of `μ(U, p)`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 11.2, Lemma 11.2 and Steps 1 and 2 of its proof, (11.23) and (11.25).

* `Lagrangian.exists_isMinimizer`: for a bounded set `U` of positive measure, the infimum (11.16)
  is attained. A minimizing sequence of competitors has gradients that are Cauchy in `L²(U)`, by
  the lower bound in (11.10) applied to the midpoints of two competitors; the functions are Cauchy
  by the Poincaré inequality in `H¹₀(U)`; the limit lies in `H¹₀(U)` since the approximating tests
  of the competitors can be chosen along a diagonal; and the energy of the limit is `μ(U, p)`, by
  the lower first-order bound for `L`.
* `Lagrangian.IsMinimizer.integral_dot_flux_eq_zero`: the first variation (11.23), obtained from
  the upper first-order bound for `L` along `∇v + t ∇φ`.
* `Lagrangian.IsMinimizer.quadraticResponse`: the quadratic response (11.25), obtained by
  integrating the two first-order bounds for `L` at `∇v` and using the first variation.
-/

open MeasureTheory Filter Set
open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ} {Λ K : ℝ}

/-! ## Elementary lemmas -/

private theorem integrable_dot_aux {μ : Measure (Vec d)} {F G : Vec d → Vec d}
    (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) : Integrable (fun x => dot (F x) (G x)) μ := by
  simp only [dot]
  exact integrable_finsetSum _ fun i _ => (MemLp.eval hF i).integrable_mul (MemLp.eval hG i)

private theorem euclideanSq_add_le_aux (x y : Vec d) :
    euclideanSq (x + y) ≤ 2 * euclideanSq x + 2 * euclideanSq y := by
  simp only [euclideanSq, dot, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (x i - y i)]

private theorem dot_smul_right_aux (t : ℝ) (x y : Vec d) : dot x (t • y) = t * dot x y := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem euclideanSq_smul_aux (t : ℝ) (x : Vec d) :
    euclideanSq (t • x) = t ^ 2 * euclideanSq x := by
  simp only [euclideanSq, dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem dot_comm_aux (x y : Vec d) : dot x y = dot y x := by
  simp only [dot]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- `H¹₀(U)` is closed under limits in `L²(U)` of the function and of its weak gradient: the
approximating tests are chosen along a diagonal. -/
private theorem H01_of_tendsto_aux {U : Set (Vec d)} (hU : volume U ≠ ⊤) {u : ℕ → Vec d → ℝ}
    {g : ℕ → Vec d → Vec d} (hH : ∀ n, H01 U (u n) (g n)) {u₀ : Vec d → ℝ} {g₀ : Vec d → Vec d}
    (hu₀ : MemLp u₀ 2 (volume.restrict U)) (hg₀ : MemLp g₀ 2 (volume.restrict U))
    (hu : Tendsto (fun n => ∫ x in U, (u n x - u₀ x) ^ 2) atTop (𝓝 0))
    (hg : Tendsto (fun n => ∫ x in U, euclideanSq (g n x - g₀ x)) atTop (𝓝 0)) :
    H01 U u₀ g₀ := by
  have hfin : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hU
  choose v hv hvu hvg using fun n => (hH n).2.2.2
  have hex : ∀ n : ℕ, ∃ k, (∫ x in U, (v n k x - u n x) ^ 2) < 1 / ((n : ℝ) + 1) ∧
      ∫ x in U, euclideanSq (gradient (v n k) x - g n x) < 1 / ((n : ℝ) + 1) := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact (((hvu n).eventually (gt_mem_nhds hpos)).and
      ((hvg n).eventually (gt_mem_nhds hpos))).exists
  choose k hk1 hk2 using hex
  have hw2 : ∀ n, MemLp (v n (k n)) 2 (volume.restrict U) := fun n => (hv n (k n)).memLp_two _
  have hdw : ∀ n, MemLp (gradient (v n (k n))) 2 (volume.restrict U) := fun n =>
    (hv n (k n)).memLp_gradient _
  have h1n : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have wu : Tendsto (fun n => ∫ x in U, (v n (k n) x - u₀ x) ^ 2) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ => 2 * (1 / ((n : ℝ) + 1)) +
        2 * ∫ x in U, (u n x - u₀ x) ^ 2) atTop (𝓝 0) := by
      simpa using (h1n.const_mul 2).add (hu.const_mul 2)
    refine squeeze_zero (fun n => integral_nonneg fun x => sq_nonneg _) (fun n => ?_) hlim
    have j1 : Integrable (fun x => (v n (k n) x - u n x) ^ 2) (volume.restrict U) :=
      ((hw2 n).sub (hH n).1).integrable_sq
    have j2 : Integrable (fun x => (u n x - u₀ x) ^ 2) (volume.restrict U) :=
      ((hH n).1.sub hu₀).integrable_sq
    calc ∫ x in U, (v n (k n) x - u₀ x) ^ 2
        ≤ ∫ x in U, (2 * (v n (k n) x - u n x) ^ 2 + 2 * (u n x - u₀ x) ^ 2) :=
          integral_mono ((hw2 n).sub hu₀).integrable_sq ((j1.const_mul 2).add (j2.const_mul 2))
            fun x => by nlinarith [sq_nonneg (v n (k n) x - u n x - (u n x - u₀ x))]
      _ = 2 * (∫ x in U, (v n (k n) x - u n x) ^ 2) + 2 * ∫ x in U, (u n x - u₀ x) ^ 2 := by
          rw [integral_add (j1.const_mul 2) (j2.const_mul 2), integral_const_mul,
            integral_const_mul]
      _ ≤ _ := by linarith [hk1 n]
  have wg : Tendsto (fun n => ∫ x in U, euclideanSq (gradient (v n (k n)) x - g₀ x)) atTop
      (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ => 2 * (1 / ((n : ℝ) + 1)) +
        2 * ∫ x in U, euclideanSq (g n x - g₀ x)) atTop (𝓝 0) := by
      simpa using (h1n.const_mul 2).add (hg.const_mul 2)
    refine squeeze_zero (fun n => integral_nonneg fun x => euclideanSq_nonneg _) (fun n => ?_)
      hlim
    have j1 : Integrable (fun x => euclideanSq (gradient (v n (k n)) x - g n x))
        (volume.restrict U) := integrable_euclideanSq_of_memLp ((hdw n).sub (hH n).2.1)
    have j2 : Integrable (fun x => euclideanSq (g n x - g₀ x)) (volume.restrict U) :=
      integrable_euclideanSq_of_memLp ((hH n).2.1.sub hg₀)
    calc ∫ x in U, euclideanSq (gradient (v n (k n)) x - g₀ x)
        ≤ ∫ x in U, (2 * euclideanSq (gradient (v n (k n)) x - g n x) +
            2 * euclideanSq (g n x - g₀ x)) :=
          integral_mono (integrable_euclideanSq_of_memLp ((hdw n).sub hg₀))
            ((j1.const_mul 2).add (j2.const_mul 2)) fun x => by
              have := euclideanSq_add_le_aux (gradient (v n (k n)) x - g n x)
                (g n x - g₀ x)
              rwa [sub_add_sub_cancel] at this
      _ = 2 * (∫ x in U, euclideanSq (gradient (v n (k n)) x - g n x)) +
            2 * ∫ x in U, euclideanSq (g n x - g₀ x) := by
          rw [integral_add (j1.const_mul 2) (j2.const_mul 2), integral_const_mul,
            integral_const_mul]
      _ ≤ _ := by linarith [hk2 n]
  refine ⟨hu₀, hg₀, fun i => ⟨?_, ?_, fun φ hφ => ?_⟩, fun n => v n (k n),
    fun n => hv n (k n), wu, wg⟩
  · exact (show IntegrableOn u₀ U volume from hu₀.integrable one_le_two).locallyIntegrableOn
  · exact (show IntegrableOn (fun x => g₀ x i) U volume from
      (MemLp.eval hg₀ i).integrable one_le_two).locallyIntegrableOn
  · have hdφ : MemLp (fun x => coordinateDerivative i φ x) 2 (volume.restrict U) :=
      MemLp.eval (hφ.memLp_gradient (volume.restrict U)) i
    have t1 := tendsto_integral_mul_of_tendsto_integral_sq_sub hu₀ hdφ (fun n => (hH n).1) hu
    have hgi : Tendsto (fun n => ∫ x in U, (g n x i - g₀ x i) ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero (fun n => integral_nonneg fun x => sq_nonneg _) (fun n => ?_) hg
      exact integral_mono (MemLp.eval ((hH n).2.1.sub hg₀) i).integrable_sq
        (integrable_euclideanSq_of_memLp ((hH n).2.1.sub hg₀)) fun x =>
          sq_apply_le_euclideanSq (g n x - g₀ x) i
    have t2 := tendsto_integral_mul_of_tendsto_integral_sq_sub (MemLp.eval hg₀ i)
      (hφ.memLp_two _) (fun n => MemLp.eval (hH n).2.1 i) hgi
    have t3 := t1.congr fun n => ((hH n).2.2.1 i).2.2 φ hφ
    exact tendsto_nhds_unique t3 t2.neg

/-! ## Integrated first-order bounds -/

namespace Lagrangian

/-- The first-order bounds of `L`, integrated over `U` along two `L²` fields `G` and `G'`. -/
private theorem integral_tangent_aux (L : Lagrangian d Λ K) {U : Set (Vec d)}
    (hU : volume U ≠ ⊤) {G G' : Vec d → Vec d} (hG : MemLp G 2 (volume.restrict U))
    (hG' : MemLp G' 2 (volume.restrict U)) :
    ((∫ x in U, L.toFun (G x) x) + (∫ x in U, dot (L.flux (G x) x) (G' x - G x)) +
        (1 / 2 : ℝ) * ∫ x in U, euclideanSq (G' x - G x) ≤ ∫ x in U, L.toFun (G' x) x) ∧
      (∫ x in U, L.toFun (G' x) x ≤ (∫ x in U, L.toFun (G x) x) +
        (∫ x in U, dot (L.flux (G x) x) (G' x - G x)) +
        Λ / 2 * ∫ x in U, euclideanSq (G' x - G x)) := by
  have hf := L.memLp_flux_comp hU hG
  have i1 := L.integrable_toFun_comp hU hG
  have i2 := L.integrable_toFun_comp hU hG'
  have i3 : Integrable (fun x => dot (L.flux (G x) x) (G' x - G x)) (volume.restrict U) :=
    integrable_dot_aux hf (hG'.sub hG)
  have i4 : Integrable (fun x => euclideanSq (G' x - G x)) (volume.restrict U) :=
    integrable_euclideanSq_of_memLp (hG'.sub hG)
  have i13 : Integrable (fun x => L.toFun (G x) x + dot (L.flux (G x) x) (G' x - G x))
      (volume.restrict U) := i1.add i3
  have iA : Integrable (fun x => L.toFun (G x) x + dot (L.flux (G x) x) (G' x - G x) +
      (1 / 2 : ℝ) * euclideanSq (G' x - G x)) (volume.restrict U) := i13.add (i4.const_mul _)
  have iB : Integrable (fun x => L.toFun (G x) x + dot (L.flux (G x) x) (G' x - G x) +
      Λ / 2 * euclideanSq (G' x - G x)) (volume.restrict U) := i13.add (i4.const_mul _)
  constructor
  · have h := integral_mono iA i2 fun x => L.add_dot_flux_add_le (G x) (G' x) x
    rwa [integral_add i13 (i4.const_mul _), integral_add i1 i3, integral_const_mul] at h
  · have h := integral_mono i2 iB fun x => L.le_add_dot_flux_add (G x) (G' x) x
    rwa [integral_add i13 (i4.const_mul _), integral_add i1 i3, integral_const_mul] at h

/-- `|U| μ(U, p) ≤ ∫_U L(p + ∇u, ·)` for every `u ∈ H¹₀(U)` of weak gradient `g`. -/
private theorem mul_mu_le_integral_aux (L : Lagrangian d Λ K) {U : Set (Vec d)}
    (hU : volume U ≠ ⊤) (hV : 0 < volume.real U) {u : Vec d → ℝ} {g : Vec d → Vec d}
    (h : H01 U u g) (p : Vec d) :
    volume.real U * L.mu U p ≤ ∫ x in U, L.toFun (p + g x) x := by
  have := L.mu_le_of_H01 hU h p
  rw [setAverage_eq, smul_eq_mul, inv_mul_eq_div, le_div_iff₀ hV] at this
  linarith

private theorem IsMinimizer.integral_eq_aux {L : Lagrangian d Λ K} {U : Set (Vec d)}
    (hV : 0 < volume.real U) {p : Vec d} {v : Vec d → ℝ} {g : Vec d → Vec d}
    (hv : L.IsMinimizer U p v g) :
    ∫ x in U, L.toFun (g x) x = volume.real U * L.mu U p := by
  have h := hv.2
  rw [setAverage_eq, smul_eq_mul] at h
  rw [← h, ← mul_assoc, mul_inv_cancel₀ hV.ne', one_mul]

private theorem memLp_of_sub_const_aux {U : Set (Vec d)} (hU : volume U ≠ ⊤) {p : Vec d}
    {g : Vec d → Vec d} (h : MemLp (fun x => g x - p) 2 (volume.restrict U)) :
    MemLp g 2 (volume.restrict U) := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hU
  have e : g = (fun x => g x - p) + fun _ => p := by
    funext x
    simp
  rw [e]
  exact h.add (memLp_const p)

/-- **Existence of the minimizer `v(·, U, p)` of (11.16).** -/
theorem exists_isMinimizer (L : Lagrangian d Λ K) {U : Set (Vec d)}
    (hUb : Bornology.IsBounded U) (hU0 : volume U ≠ 0) (p : Vec d) :
    ∃ (v : Vec d → ℝ) (g : Vec d → Vec d), L.IsMinimizer U p v g := by
  have hUt : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have hV : 0 < volume.real U := ENNReal.toReal_pos hU0 hUt
  have hfin : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUt
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨fun x => dot p x, fun _ => p, ?_, ?_⟩
    · exact (H01_zero U).congr (fun x => (sub_self _).symm) (fun x => Subsingleton.elim _ _)
    · have hset : {E : ℝ | ∃ (u : Vec 0 → ℝ) (g : Vec 0 → Vec 0), H01 U u g ∧
          E = ⨍ x in U, L.toFun (p + g x) x ∂volume} = {⨍ x in U, L.toFun p x ∂volume} := by
        ext E
        constructor
        · rintro ⟨u, g, -, rfl⟩
          have : ∀ x, p + g x = p := fun x => by rw [Subsingleton.elim (g x) 0, add_zero]
          simp only [this, Set.mem_singleton_iff]
        · rintro rfl
          exact ⟨_, _, H01_zero U, by simp only [add_zero]⟩
      change _ = sInf _
      rw [hset, csInf_singleton]
  have : NeZero d := ⟨hd.ne'⟩
  obtain ⟨R, hR, hUR⟩ := exists_subset_cube_of_isBounded hUb
  choose u g hH hlt using fun n : ℕ =>
    L.exists_H01_average_lt_mu U p (ε := 1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  have hdg : ∀ n, MemLp (g n) 2 (volume.restrict U) := fun n => (hH n).2.1
  have hGn : ∀ n, MemLp (fun x => p + g n x) 2 (volume.restrict U) := fun n =>
    (memLp_const p).add (hdg n)
  have hI_lo : ∀ n, (volume.real U) * L.mu U p ≤ ∫ x in U, L.toFun (p + g n x) x := fun n =>
    mul_mu_le_integral_aux L hUt hV (hH n) p
  have hI_hi : ∀ n, ∫ x in U, L.toFun (p + g n x) x < (volume.real U) * (L.mu U p + 1 / ((n : ℝ) + 1)) := by
    intro n
    have h := hlt n
    rw [setAverage_eq, smul_eq_mul, inv_mul_lt_iff₀ hV] at h
    exact h
  -- the gradients form a Cauchy sequence
  have hgrad : ∀ n k, ∫ x in U, euclideanSq (g n x - g k x) ≤
      (volume.real U) * (4 / ((n : ℝ) + 1) + 4 / ((k : ℝ) + 1)) := by
    intro n k
    have hm := (hH n).midpoint (hH k)
    have hmle := mul_mu_le_integral_aux L hUt hV hm p
    have hmem : MemLp (fun x => p + (1 / 2 : ℝ) • (g n x + g k x)) 2 (volume.restrict U) :=
      (memLp_const p).add hm.2.1
    have in_ := L.integrable_toFun_comp hUt (hGn n)
    have ik := L.integrable_toFun_comp hUt (hGn k)
    have imid := L.integrable_toFun_comp hUt hmem
    have i4 := integrable_euclideanSq_of_memLp ((hdg n).sub (hdg k))
    have hpt : ∀ x, (1 / 4 : ℝ) * euclideanSq (g n x - g k x) ≤
        L.toFun (p + g n x) x + L.toFun (p + g k x) x -
          2 * L.toFun (p + (1 / 2 : ℝ) • (g n x + g k x)) x := by
      intro x
      have h := L.quarter_le_midpoint (p + g n x) (p + g k x) x
      have e1 : p + g n x - (p + g k x) = g n x - g k x := by abel
      have e2 : (1 / 2 : ℝ) • (p + g n x + (p + g k x)) =
          p + (1 / 2 : ℝ) • (g n x + g k x) := by module
      rwa [e1, e2] at h
    have iS : Integrable (fun x => L.toFun (p + g n x) x + L.toFun (p + g k x) x)
        (volume.restrict U) := in_.add ik
    have iT : Integrable (fun x => 2 * L.toFun (p + (1 / 2 : ℝ) • (g n x + g k x)) x)
        (volume.restrict U) := imid.const_mul 2
    have hint : ∫ x in U, (1 / 4 : ℝ) * euclideanSq (g n x - g k x) ≤
        ∫ x in U, (L.toFun (p + g n x) x + L.toFun (p + g k x) x -
          2 * L.toFun (p + (1 / 2 : ℝ) • (g n x + g k x)) x) :=
      integral_mono (i4.const_mul _) (iS.sub iT) hpt
    rw [integral_sub iS iT, integral_add in_ ik, integral_const_mul, integral_const_mul] at hint
    have hn := hI_hi n
    have hk := hI_hi k
    have e3 : (4 : ℝ) / ((n : ℝ) + 1) = 4 * (1 / ((n : ℝ) + 1)) := by ring
    have e4 : (4 : ℝ) / ((k : ℝ) + 1) = 4 * (1 / ((k : ℝ) + 1)) := by ring
    rw [e3, e4]
    nlinarith
  set b : ℕ → ℝ := fun N => (volume.real U) * (8 / ((N : ℝ) + 1)) with hb_def
  have hb : ∀ n k N, N ≤ n → N ≤ k →
      ∫ x in U, euclideanSq (g n x - g k x) ≤ b N := by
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
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul ((volume.real U) * 8)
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
  -- the functions converge by the Poincaré inequality
  have hu : ∃ f : Vec d → ℝ, MemLp f 2 (volume.restrict U) ∧
      Tendsto (fun n => ∫ x in U, (u n x - f x) ^ 2) atTop (𝓝 0) := by
    refine exists_memLp_tendsto_integral_sq_sub (fun n => (hH n).1)
      (fun N => testPoincareConstant d * R ^ 2 * b N) (fun n k N hn hk => ?_) ?_
    · exact (setIntegral_sq_le_of_H01 0 hR hUR ((hH n).sub (hH k))).trans
        (mul_le_mul_of_nonneg_left (hb n k N hn hk)
          (mul_nonneg (testPoincareConstant_nonneg d) (sq_nonneg R)))
    · simpa using hb0.const_mul (testPoincareConstant d * R ^ 2)
  obtain ⟨u₀, hu2, hulim⟩ := hu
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
  have hH01 : H01 U u₀ g₀ := H01_of_tendsto_aux hUt hH hu2 hg2 hulim hglim
  have hG0 : MemLp (fun x => p + g₀ x) 2 (volume.restrict U) := (memLp_const p).add hg2
  refine ⟨fun x => dot p x + u₀ x, fun x => p + g₀ x,
    hH01.congr (fun x => by simp) (fun x => by simp), ?_⟩
  have hge := mul_mu_le_integral_aux L hUt hV hH01 p
  have hle : ∫ x in U, L.toFun (p + g₀ x) x ≤ (volume.real U) * L.mu U p := by
    -- the energies converge to `|U| μ(U, p)`
    have hEn : Tendsto (fun n => ∫ x in U, L.toFun (p + g n x) x) atTop
        (𝓝 ((volume.real U) * L.mu U p)) := by
      have h := ((tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (volume.real U)).const_add
        ((volume.real U) * L.mu U p)
      rw [mul_zero, add_zero] at h
      have h' : Tendsto (fun n : ℕ => (volume.real U) * (L.mu U p + 1 / ((n : ℝ) + 1))) atTop
          (𝓝 ((volume.real U) * L.mu U p)) := h.congr fun n => by ring
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h' hI_lo
        fun n => (hI_hi n).le
    -- the linear term of the first-order bound at the limit vanishes
    have hF : MemLp (fun x => L.flux (p + g₀ x) x) 2 (volume.restrict U) :=
      L.memLp_flux_comp hUt hG0
    have hT : Tendsto (fun n => ∫ x in U, dot (L.flux (p + g₀ x) x) (g n x - g₀ x)) atTop
        (𝓝 0) := by
      have hTi : ∀ i : Fin d, Tendsto (fun n => ∫ x in U,
          L.flux (p + g₀ x) x i * (g n x i - g₀ x i)) atTop (𝓝 0) := by
        intro i
        have h0 := tendsto_integral_mul_of_tendsto_integral_sq_sub (f := fun _ => (0 : ℝ))
          (h := fun x => L.flux (p + g₀ x) x i) (F := fun n x => g n x i - g₀ x i)
          (memLp_const 0) (MemLp.eval hF i) (fun n => MemLp.eval ((hdg n).sub hg2) i)
          (by simpa using (hGlim i))
        simpa [mul_comm] using h0
      have hsum : ∀ n, ∫ x in U, dot (L.flux (p + g₀ x) x) (g n x - g₀ x) =
          ∑ i, ∫ x in U, L.flux (p + g₀ x) x i * (g n x i - g₀ x i) := by
        intro n
        simp only [dot, Pi.sub_apply]
        exact integral_finsetSum _ fun i _ =>
          (MemLp.eval hF i).integrable_mul (MemLp.eval ((hdg n).sub hg2) i)
      simp_rw [hsum]
      simpa using tendsto_finsetSum (Finset.univ : Finset (Fin d)) fun i _ => hTi i
    have hlim : Tendsto (fun n => (∫ x in U, L.toFun (p + g n x) x) -
        ∫ x in U, dot (L.flux (p + g₀ x) x) (g n x - g₀ x)) atTop (𝓝 ((volume.real U) * L.mu U p - 0)) :=
      hEn.sub hT
    rw [sub_zero] at hlim
    refine le_of_tendsto_of_tendsto' tendsto_const_nhds hlim fun n => ?_
    have h := (L.integral_tangent_aux hUt hG0 (hGn n)).1
    have hS : 0 ≤ ∫ x in U, euclideanSq (p + g n x - (p + g₀ x)) :=
      integral_nonneg fun x => euclideanSq_nonneg _
    simp only [add_sub_add_left_eq_sub] at h hS
    linarith
  have hinv : 0 ≤ (volume.real U)⁻¹ := inv_nonneg.mpr hV.le
  change ⨍ x in U, L.toFun (p + g₀ x) x ∂volume = L.mu U p
  rw [setAverage_eq, smul_eq_mul, le_antisymm hle hge, ← mul_assoc, inv_mul_cancel₀ hV.ne',
    one_mul]

/-- **The first variation (11.23)**: `∫_U ∇φ · D_pL(∇v, ·) = 0` for every `φ ∈ H¹₀(U)`. -/
theorem IsMinimizer.integral_dot_flux_eq_zero {L : Lagrangian d Λ K} {U : Set (Vec d)}
    (hUb : Bornology.IsBounded U) (hU0 : volume U ≠ 0) {p : Vec d} {v : Vec d → ℝ}
    {g : Vec d → Vec d} (hv : L.IsMinimizer U p v g) {w : Vec d → ℝ} {h : Vec d → Vec d}
    (hw : H01 U w h) : ∫ x in U, dot (h x) (L.flux (g x) x) = 0 := by
  have hUt : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have hV : 0 < volume.real U := ENNReal.toReal_pos hU0 hUt
  have hfin : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUt
  have hg : MemLp g 2 (volume.restrict U) := memLp_of_sub_const_aux hUt hv.1.2.1
  have hh : MemLp h 2 (volume.restrict U) := hw.2.1
  have hcomm : (fun x => dot (h x) (L.flux (g x) x)) =
      fun x => dot (L.flux (g x) x) (h x) := funext fun x => dot_comm_aux _ _
  rw [hcomm]
  set B := ∫ x in U, dot (L.flux (g x) x) (h x) with hB
  set A := ∫ x in U, euclideanSq (h x) with hA
  have hq : ∀ t : ℝ, 0 ≤ (Λ / 2 * A) * (t * t) + B * t + 0 := by
    intro t
    have hH := hv.1.add_smul hw t
    have hle := mul_mu_le_integral_aux L hUt hV hH p
    have e : ∀ x, p + (g x - p + t • h x) = g x + t • h x := fun x => by abel
    simp only [e] at hle
    have hth : MemLp (fun x => g x + t • h x) 2 (volume.restrict U) :=
      hg.add (hh.const_smul t)
    have hup := (L.integral_tangent_aux hUt hg hth).2
    simp only [add_sub_cancel_left, dot_smul_right_aux, euclideanSq_smul_aux] at hup
    rw [integral_const_mul, integral_const_mul, ← hB, ← hA] at hup
    have h0 := hv.integral_eq_aux hV
    nlinarith
  have hd := discrim_le_zero hq
  simp only [discrim] at hd
  have hB2 : B ^ 2 ≤ 0 := by nlinarith
  exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm hB2 (sq_nonneg B))

/-- **The quadratic response (11.25)**. -/
theorem IsMinimizer.quadraticResponse {L : Lagrangian d Λ K} {U : Set (Vec d)}
    (hUb : Bornology.IsBounded U) (hU0 : volume U ≠ 0) {p : Vec d} {v : Vec d → ℝ}
    {g : Vec d → Vec d} (hv : L.IsMinimizer U p v g) {w : Vec d → ℝ} {h : Vec d → Vec d}
    (hw : H01 U (fun x => w x - dot p x) (fun x => h x - p)) :
    (1 / 2 : ℝ) * ⨍ x in U, euclideanSq (h x - g x) ∂volume ≤
        ⨍ x in U, L.toFun (h x) x ∂volume - L.mu U p ∧
      ⨍ x in U, L.toFun (h x) x ∂volume - L.mu U p ≤
        Λ / 2 * ⨍ x in U, euclideanSq (h x - g x) ∂volume := by
  have hUt : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have hV : 0 < volume.real U := ENNReal.toReal_pos hU0 hUt
  have hfin : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUt
  have hg : MemLp g 2 (volume.restrict U) := memLp_of_sub_const_aux hUt hv.1.2.1
  have hh : MemLp h 2 (volume.restrict U) := memLp_of_sub_const_aux hUt hw.2.1
  have hD := hw.sub hv.1
  have fv := hv.integral_dot_flux_eq_zero hUb hU0 hD
  simp only [sub_sub_sub_cancel_right] at fv
  have hcomm : (fun x => dot (L.flux (g x) x) (h x - g x)) =
      fun x => dot (h x - g x) (L.flux (g x) x) := funext fun x => dot_comm_aux _ _
  obtain ⟨hlow, hup⟩ := L.integral_tangent_aux hUt hg hh
  rw [hcomm, fv] at hlow hup
  have h0 := hv.integral_eq_aux hV
  have hVi : 0 ≤ (volume.real U)⁻¹ := inv_nonneg.mpr hV.le
  have hmu : L.mu U p = (volume.real U)⁻¹ * ∫ x in U, L.toFun (g x) x := by
    rw [h0, ← mul_assoc, inv_mul_cancel₀ hV.ne', one_mul]
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, hmu]
  constructor
  · have := mul_le_mul_of_nonneg_left hlow hVi
    nlinarith
  · have := mul_le_mul_of_nonneg_left hup hVi
    nlinarith

end Lagrangian

end QSH
