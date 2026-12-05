import QuantitativeStochasticHomogenization.Ch11.Sec02.MinimizerSolution

/-!
# Existence for the Dirichlet problem

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 11, Proposition 11.14 (existence for the nonlinear Dirichlet problem, by the direct
method).

* `Lagrangian.exists_dirichlet_solution`: for a bounded set `U` and boundary data `f ∈ H¹(U)`
  with gradient `F`, there is `u ∈ f + H¹₀(U)` solving `-∇·D_pL(∇u, ·) = 0` weakly in `U`. It
  minimizes `w ↦ ∫_U L(∇w, ·)` over `f + H¹₀(U)`. A minimizing sequence of gradients is Cauchy in
  `L²(U)` by the lower bound in (11.10) applied to midpoints; the limit lies in `H¹₀(U)` since
  the approximating tests can be chosen along a diagonal, and it is a minimizer by the lower
  first-order bound for `L`. The weak equation is the first variation along the elements of
  `H¹₀(U)`, obtained from the upper first-order bound for `L`.
-/

open MeasureTheory Filter Set
open scoped Topology

noncomputable section

namespace QSH

section Aux

variable {d : ℕ} {Λ K : ℝ}

private theorem integrable_dot_dir {μ : Measure (Vec d)} {F G : Vec d → Vec d}
    (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) : Integrable (fun x => dot (F x) (G x)) μ := by
  simp only [dot]
  exact integrable_finsetSum _ fun i _ => (MemLp.eval hF i).integrable_mul (MemLp.eval hG i)

private theorem euclideanSq_add_le_dir (x y : Vec d) :
    euclideanSq (x + y) ≤ 2 * euclideanSq x + 2 * euclideanSq y := by
  simp only [euclideanSq, dot, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (x i - y i)]

private theorem dot_smul_right_dir (t : ℝ) (x y : Vec d) : dot x (t • y) = t * dot x y := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem euclideanSq_smul_dir (t : ℝ) (x : Vec d) :
    euclideanSq (t • x) = t ^ 2 * euclideanSq x := by
  simp only [euclideanSq, dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- `H¹₀(U)` is closed under limits in `L²(U)` of the function and of its weak gradient: the
approximating tests are chosen along a diagonal. -/
private theorem H01_of_tendsto_dir {U : Set (Vec d)} (hU : volume U ≠ ⊤) {u : ℕ → Vec d → ℝ}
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
              have := euclideanSq_add_le_dir (gradient (v n (k n)) x - g n x)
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

namespace Lagrangian

/-- The first-order bounds of `L`, integrated over `U` along two `L²` fields `G` and `G'`. -/
private theorem integral_tangent_dir (L : Lagrangian d Λ K) {U : Set (Vec d)}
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
    integrable_dot_dir hf (hG'.sub hG)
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

/-- **Existence of a minimizer in `H¹₀(U)`**: the functional `g ↦ ∫_U L(F + g, ·)` attains its
infimum over the weak gradients of `H¹₀(U)`. -/
private theorem exists_H01_minimizer_dir (L : Lagrangian d Λ K) {U : Set (Vec d)}
    (hUb : Bornology.IsBounded U) {F : Vec d → Vec d} (hF : MemLp F 2 (volume.restrict U)) :
    ∃ (u₀ : Vec d → ℝ) (g₀ : Vec d → Vec d), H01 U u₀ g₀ ∧
      ∀ (w : Vec d → ℝ) (h : Vec d → Vec d), H01 U w h →
        ∫ x in U, L.toFun (F x + g₀ x) x ≤ ∫ x in U, L.toFun (F x + h x) x := by
  have hUt : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have hfin : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUt
  have hint : ∀ {g : Vec d → Vec d}, MemLp g 2 (volume.restrict U) →
      Integrable (fun x => L.toFun (F x + g x) x) (volume.restrict U) := fun hg =>
    L.integrable_toFun_comp hUt (hF.add hg)
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨fun _ => 0, fun _ => 0, H01_zero U, fun w h _ => le_of_eq ?_⟩
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Subsingleton.elim (h x) 0]
  have : NeZero d := ⟨hd.ne'⟩
  obtain ⟨R, hR, hUR⟩ := exists_subset_cube_of_isBounded hUb
  set S : Set ℝ := {E : ℝ | ∃ (u : Vec d → ℝ) (g : Vec d → Vec d), H01 U u g ∧
    E = ∫ x in U, L.toFun (F x + g x) x} with hS
  have hne : S.Nonempty := ⟨_, _, _, H01_zero U, rfl⟩
  have hbdd : BddBelow S := by
    refine ⟨-(K ^ 2) / 2 * volume.real U, ?_⟩
    rintro E ⟨u, g, hH, rfl⟩
    have h := integral_mono (integrable_const (-(K ^ 2) / 2)) (hint hH.2.1)
      fun x => L.neg_sq_div_two_le_toFun _ x
    rwa [setIntegral_const, smul_eq_mul, mul_comm] at h
  set m : ℝ := sInf S with hm_def
  have hex : ∀ n : ℕ, ∃ (u : Vec d → ℝ) (g : Vec d → Vec d), H01 U u g ∧
      ∫ x in U, L.toFun (F x + g x) x < m + 1 / ((n : ℝ) + 1) := by
    intro n
    obtain ⟨E, ⟨u, g, hH, rfl⟩, hE⟩ := exists_lt_of_csInf_lt hne
      (lt_add_of_pos_right m (Nat.one_div_pos_of_nat (n := n)))
    exact ⟨u, g, hH, hE⟩
  choose u g hH hlt using hex
  have hdg : ∀ n, MemLp (g n) 2 (volume.restrict U) := fun n => (hH n).2.1
  have hGn : ∀ n, MemLp (fun x => F x + g n x) 2 (volume.restrict U) := fun n => hF.add (hdg n)
  have hI_lo : ∀ n, m ≤ ∫ x in U, L.toFun (F x + g n x) x := fun n =>
    csInf_le hbdd ⟨u n, g n, hH n, rfl⟩
  have hgrad : ∀ n k, ∫ x in U, euclideanSq (g n x - g k x) ≤
      4 / ((n : ℝ) + 1) + 4 / ((k : ℝ) + 1) := by
    intro n k
    have hm := (hH n).midpoint (hH k)
    have hmle : m ≤ ∫ x in U, L.toFun (F x + (1 / 2 : ℝ) • (g n x + g k x)) x :=
      csInf_le hbdd ⟨_, _, hm, rfl⟩
    have in_ := hint (hdg n)
    have ik := hint (hdg k)
    have imid := hint hm.2.1
    have i4 := integrable_euclideanSq_of_memLp ((hdg n).sub (hdg k))
    have hpt : ∀ x, (1 / 4 : ℝ) * euclideanSq (g n x - g k x) ≤
        L.toFun (F x + g n x) x + L.toFun (F x + g k x) x -
          2 * L.toFun (F x + (1 / 2 : ℝ) • (g n x + g k x)) x := by
      intro x
      have h := L.quarter_le_midpoint (F x + g n x) (F x + g k x) x
      have e1 : F x + g n x - (F x + g k x) = g n x - g k x := by abel
      have e2 : (1 / 2 : ℝ) • (F x + g n x + (F x + g k x)) =
          F x + (1 / 2 : ℝ) • (g n x + g k x) := by module
      rwa [e1, e2] at h
    have iS : Integrable (fun x => L.toFun (F x + g n x) x + L.toFun (F x + g k x) x)
        (volume.restrict U) := in_.add ik
    have iT : Integrable (fun x => 2 * L.toFun (F x + (1 / 2 : ℝ) • (g n x + g k x)) x)
        (volume.restrict U) := imid.const_mul 2
    have hint' : ∫ x in U, (1 / 4 : ℝ) * euclideanSq (g n x - g k x) ≤
        ∫ x in U, (L.toFun (F x + g n x) x + L.toFun (F x + g k x) x -
          2 * L.toFun (F x + (1 / 2 : ℝ) • (g n x + g k x)) x) :=
      integral_mono (i4.const_mul _) (iS.sub iT) hpt
    rw [integral_sub iS iT, integral_add in_ ik, integral_const_mul, integral_const_mul] at hint'
    have hn := hlt n
    have hk := hlt k
    have e3 : (4 : ℝ) / ((n : ℝ) + 1) = 4 * (1 / ((n : ℝ) + 1)) := by ring
    have e4 : (4 : ℝ) / ((k : ℝ) + 1) = 4 * (1 / ((k : ℝ) + 1)) := by ring
    rw [e3, e4]
    linarith
  set b : ℕ → ℝ := fun N => 8 / ((N : ℝ) + 1) with hb_def
  have hb : ∀ n k N, N ≤ n → N ≤ k →
      ∫ x in U, euclideanSq (g n x - g k x) ≤ b N := by
    intro n k N hn hk
    refine (hgrad n k).trans ?_
    have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have h1 : 4 / ((n : ℝ) + 1) ≤ 4 / ((N : ℝ) + 1) :=
      div_le_div_of_nonneg_left (by norm_num) hN (by exact_mod_cast Nat.add_le_add_right hn 1)
    have h2 : 4 / ((k : ℝ) + 1) ≤ 4 / ((N : ℝ) + 1) :=
      div_le_div_of_nonneg_left (by norm_num) hN (by exact_mod_cast Nat.add_le_add_right hk 1)
    have : (8 : ℝ) / ((N : ℝ) + 1) = 4 / ((N : ℝ) + 1) + 4 / ((N : ℝ) + 1) := by ring
    simp only [hb_def]
    linarith
  have hb0 : Tendsto b atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (8 : ℝ)
    rw [mul_zero] at h
    exact h.congr fun N => by simp only [hb_def]; ring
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
  have hH01 : H01 U u₀ g₀ := H01_of_tendsto_dir hUt hH hu2 hg2 hulim hglim
  have hG0 : MemLp (fun x => F x + g₀ x) 2 (volume.restrict U) := hF.add hg2
  refine ⟨u₀, g₀, hH01, fun w h hwh => ?_⟩
  refine le_trans ?_ (csInf_le hbdd ⟨w, h, hwh, rfl⟩)
  have hEn : Tendsto (fun n => ∫ x in U, L.toFun (F x + g n x) x) atTop (𝓝 m) := by
    have h := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add m)
    rw [add_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h hI_lo
      fun n => (hlt n).le
  have hfl : MemLp (fun x => L.flux (F x + g₀ x) x) 2 (volume.restrict U) :=
    L.memLp_flux_comp hUt hG0
  have hT : Tendsto (fun n => ∫ x in U, dot (L.flux (F x + g₀ x) x) (g n x - g₀ x)) atTop
      (𝓝 0) := by
    have hTi : ∀ i : Fin d, Tendsto (fun n => ∫ x in U,
        L.flux (F x + g₀ x) x i * (g n x i - g₀ x i)) atTop (𝓝 0) := by
      intro i
      have h0 := tendsto_integral_mul_of_tendsto_integral_sq_sub (f := fun _ => (0 : ℝ))
        (h := fun x => L.flux (F x + g₀ x) x i) (F := fun n x => g n x i - g₀ x i)
        (memLp_const 0) (MemLp.eval hfl i) (fun n => MemLp.eval ((hdg n).sub hg2) i)
        (by simpa using (hGlim i))
      simpa [mul_comm] using h0
    have hsum : ∀ n, ∫ x in U, dot (L.flux (F x + g₀ x) x) (g n x - g₀ x) =
        ∑ i, ∫ x in U, L.flux (F x + g₀ x) x i * (g n x i - g₀ x i) := by
      intro n
      simp only [dot, Pi.sub_apply]
      exact integral_finsetSum _ fun i _ =>
        (MemLp.eval hfl i).integrable_mul (MemLp.eval ((hdg n).sub hg2) i)
    simp_rw [hsum]
    simpa using tendsto_finsetSum (Finset.univ : Finset (Fin d)) fun i _ => hTi i
  have hlim : Tendsto (fun n => (∫ x in U, L.toFun (F x + g n x) x) -
      ∫ x in U, dot (L.flux (F x + g₀ x) x) (g n x - g₀ x)) atTop (𝓝 (m - 0)) := hEn.sub hT
  rw [sub_zero] at hlim
  refine le_of_tendsto_of_tendsto' tendsto_const_nhds hlim fun n => ?_
  have h := (L.integral_tangent_dir hUt hG0 (hGn n)).1
  have hS : 0 ≤ ∫ x in U, euclideanSq (F x + g n x - (F x + g₀ x)) :=
    integral_nonneg fun x => euclideanSq_nonneg _
  simp only [add_sub_add_left_eq_sub] at h hS
  linarith

/-- **The first variation**: at a minimizer `g₀` of `g ↦ ∫_U L(F + g, ·)` over the weak gradients
of `H¹₀(U)`, `∫_U ∇φ · D_pL(F + g₀, ·) = 0` for every `φ ∈ H¹₀(U)`. -/
private theorem integral_dot_flux_eq_zero_dir (L : Lagrangian d Λ K) {U : Set (Vec d)}
    (hUt : volume U ≠ ⊤) {F : Vec d → Vec d} (hF : MemLp F 2 (volume.restrict U))
    {u₀ : Vec d → ℝ} {g₀ : Vec d → Vec d} (h₀ : H01 U u₀ g₀)
    (hmin : ∀ (w : Vec d → ℝ) (h : Vec d → Vec d), H01 U w h →
      ∫ x in U, L.toFun (F x + g₀ x) x ≤ ∫ x in U, L.toFun (F x + h x) x)
    {w : Vec d → ℝ} {h : Vec d → Vec d} (hw : H01 U w h) :
    ∫ x in U, dot (h x) (L.flux (F x + g₀ x) x) = 0 := by
  have hfin : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUt
  have hg : MemLp (fun x => F x + g₀ x) 2 (volume.restrict U) := hF.add h₀.2.1
  have hh : MemLp h 2 (volume.restrict U) := hw.2.1
  have hcomm : (fun x => dot (h x) (L.flux (F x + g₀ x) x)) =
      fun x => dot (L.flux (F x + g₀ x) x) (h x) := funext fun x => dot_comm' _ _
  rw [hcomm]
  set B := ∫ x in U, dot (L.flux (F x + g₀ x) x) (h x) with hB
  set A := ∫ x in U, euclideanSq (h x) with hA
  have hq : ∀ t : ℝ, 0 ≤ (Λ / 2 * A) * (t * t) + B * t + 0 := by
    intro t
    have hle := hmin _ _ (h₀.add_smul hw t)
    have e : ∀ x, F x + (g₀ x + t • h x) = F x + g₀ x + t • h x := fun x => (add_assoc _ _ _).symm
    simp only [e] at hle
    have hth : MemLp (fun x => F x + g₀ x + t • h x) 2 (volume.restrict U) :=
      hg.add (hh.const_smul t)
    have hup := (L.integral_tangent_dir hUt hg hth).2
    simp only [add_sub_cancel_left, dot_smul_right_dir, euclideanSq_smul_dir] at hup
    rw [integral_const_mul, integral_const_mul, ← hB, ← hA] at hup
    nlinarith
  have hd := discrim_le_zero hq
  simp only [discrim] at hd
  have hB2 : B ^ 2 ≤ 0 := by nlinarith
  exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm hB2 (sq_nonneg B))

end Lagrangian

end Aux

/-- **Existence for the Dirichlet problem**: for a bounded set `U` and boundary data `f ∈ H¹(U)`
with gradient `F`, there is `u ∈ f + H¹₀(U)` solving `-∇·D_pL(∇u, ·) = 0` weakly in `U`; it
minimizes `w ↦ ∫_U L(∇w, x)` over `f + H¹₀(U)`. -/
theorem Lagrangian.exists_dirichlet_solution {d : ℕ} {Λ K : ℝ} (L : Lagrangian d Λ K)
    {U : Set (Vec d)} (hUb : Bornology.IsBounded U)
    {f : Vec d → ℝ} {F : Vec d → Vec d} (hf : H1 U f F) :
    ∃ (u : Vec d → ℝ) (g : Vec d → Vec d),
      H01 U (fun x => u x - f x) (fun x => g x - F x) ∧ L.IsSolution U u g := by
  have hUt : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have hfin : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUt
  obtain ⟨u₀, g₀, hH0, hmin⟩ := exists_H01_minimizer_dir L hUb hf.2.1
  have hH : H1 U (fun x => f x + u₀ x) (fun x => F x + g₀ x) := hf.add hH0.h1
  refine ⟨fun x => f x + u₀ x, fun x => F x + g₀ x,
    hH0.congr (fun x => by simp) (fun x => by simp), ?_⟩
  have hfl : MemLp (fun x => L.flux (F x + g₀ x) x) 2 (volume.restrict U) :=
    L.memLp_flux_comp hUt hH.2.1
  refine ⟨⟨hH.2.2, fun V _ hVU => ⟨hH.1.mono_measure (Measure.restrict_mono hVU le_rfl),
    hH.2.1.mono_measure (Measure.restrict_mono hVU le_rfl)⟩⟩, fun i => ?_,
    locallyIntegrableOn_const (0 : ℝ), fun φ hφ => ?_⟩
  · exact (show IntegrableOn (fun x => L.flux (F x + g₀ x) x i) U volume from
      (MemLp.eval hfl i).integrable one_le_two).locallyIntegrableOn
  · have := integral_dot_flux_eq_zero_dir L hUt hf.2.1 hH0 hmin hφ.h01
    simp only [zero_mul, integral_zero, neg_zero]
    rw [← this]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => dot_comm' _ _)

end QSH
