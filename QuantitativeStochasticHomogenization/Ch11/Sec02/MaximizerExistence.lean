import QuantitativeStochasticHomogenization.Ch11.Sec02.Maximizer
import QuantitativeStochasticHomogenization.Ch01.Sec04.DivCurlIdentity
import QuantitativeStochasticHomogenization.Ch01.Sec04.DivCurlBounds
import PDEFoundation.Sobolev.Inequalities.ConvexPoincareL2

/-!
# Existence and uniqueness of the maximizer `u(·, U, q)`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 11.2, Lemma 11.2 and (11.17): the supremum `μ*(U, q)` is attained, by a function that is
unique up to an additive constant. The book takes `U` a bounded Lipschitz domain; here `U` is a
bounded open convex nonempty set, for which the Poincaré inequality of the elliptic regularity
library gives the Poincaré inequality for `H¹(U)` used below.

* `H1.exists_ae_eq_const_of_ae_eq_zero`: an `H¹(U)` function with vanishing weak gradient is
  constant.
* `Lagrangian.exists_isMaximizer`: a maximizing sequence of competitors has gradients that are
  Cauchy in `L²(U)`, by the lower bound in (11.10) applied to the midpoints of two competitors,
  and functions, with their averages subtracted, that are Cauchy in `L²(U)`, by the Poincaré
  inequality; the limit is a competitor, and attains the supremum by the lower first-order bound
  for `L`.
* `Lagrangian.IsMaximizer.exists_ae_eq_add_const`: two maximizers have the same gradient, by the
  quadratic response (11.24), hence differ by a constant.
-/

open MeasureTheory Filter Set
open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ} {Λ K : ℝ}

/-! ## The Poincaré inequality in `H¹(U)` -/

/-- The Poincaré inequality for `H¹(U)` on a bounded open convex nonempty set `U`, with a constant
depending only on `U`. -/
private theorem exists_poincare_aux {U : Set (Vec d)} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (hUc : Convex ℝ U) (hne : U.Nonempty) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : Vec d → ℝ} {g : Vec d → Vec d}, H1 U u g →
      ∫ x in U, (u x - ⨍ y in U, u y ∂volume) ^ 2 ≤ C * ∫ x in U, euclideanSq (g x) := by
  obtain ⟨R, hR⟩ := hUb.subset_closedBall 0
  have hR' : ∀ x ∈ U, ∀ i, |x i| ≤ max R 1 := fun x hx i => by
    have hx' : ‖x‖ ≤ R := by simpa using hR hx
    exact ((norm_le_pi_norm x i).trans hx').trans (le_max_left _ _)
  have hbd : PDE.IsBoundedDomain U :=
    ⟨max R 1, lt_of_lt_of_le one_pos (le_max_right _ _), hR'⟩
  have hdiam : PDE.HasEuclideanDiameterLE U (Real.sqrt d * (2 * max R 1)) := by
    intro x hx y hy
    have hnorm : ‖x - y‖ ≤ 2 * max R 1 := by
      apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
      intro i
      simpa only [Pi.sub_apply, Real.norm_eq_abs, two_mul] using
        (abs_sub (x i) (y i)).trans (add_le_add (hR' x hx i) (hR' y hy i))
    exact (PDE.vecEuclideanNorm_le_sqrt_natCast_mul_norm (x - y)).trans
      (mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg _))
  have hD : 0 ≤ Real.sqrt d * (2 * max R 1) := by positivity
  refine ⟨((2 : ℝ) ^ d * (Real.sqrt d * (2 * max R 1))) ^ 2, sq_nonneg _, fun {u g} hu => ?_⟩
  have hp := PDE.centeredPoincare_sq_on_boundedConvexDomain ⟨hUo, hbd, hUc⟩ hdiam hD hne
    hu.toPDEH1Function
  simpa only [H1.toPDEH1Function, PDE.integralAverage, PDE.vecNormSq, PDE.vecDot, euclideanSq,
    dot, setAverage_eq, measureReal_def, smul_eq_mul] using hp

private theorem euclideanSq_eq_zero_aux {x : Vec d} (h : euclideanSq x = 0) : x = 0 := by
  simp only [euclideanSq, dot] at h
  funext i
  exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg (x j)).mp
    h i (Finset.mem_univ i))

/-- On a bounded open convex set, an `H¹` function with a.e. vanishing weak gradient is a.e.
constant. -/
theorem H1.exists_ae_eq_const_of_ae_eq_zero {U : Set (Vec d)} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (hUc : Convex ℝ U) (hne : U.Nonempty) {u : Vec d → ℝ}
    {g : Vec d → Vec d} (hu : H1 U u g) (hg : ∀ᵐ x ∂(volume.restrict U), g x = 0) :
    ∃ c : ℝ, ∀ᵐ x ∂(volume.restrict U), u x = c := by
  have hfin : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.mpr hUb.measure_lt_top.ne
  obtain ⟨C, -, hP⟩ := exists_poincare_aux hUo hUb hUc hne
  have h0 : ∫ x in U, euclideanSq (g x) = 0 := by
    rw [integral_congr_ae (g := fun _ => (0 : ℝ))
      (hg.mono fun x hx => by simp only [hx, euclideanSq, dot, Pi.zero_apply, mul_zero,
        Finset.sum_const_zero])]
    simp
  have h1 := hP hu
  rw [h0, mul_zero] at h1
  have h2 : ∫ x in U, (u x - ⨍ y in U, u y ∂volume) ^ 2 = 0 :=
    le_antisymm h1 (integral_nonneg fun x => sq_nonneg _)
  have h3 := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _)
    ((hu.1.sub (memLp_const _)).integrable_sq)).mp h2
  refine ⟨⨍ y in U, u y ∂volume, h3.mono fun x hx => ?_⟩
  have := pow_eq_zero_iff (two_ne_zero) |>.mp hx
  simpa [sub_eq_zero] using this

/-! ## Elementary lemmas -/

private theorem euclideanSq_add_le_aux (x y : Vec d) :
    euclideanSq (x + y) ≤ 2 * euclideanSq x + 2 * euclideanSq y := by
  simp only [euclideanSq, dot, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (x i - y i)]

private theorem dot_smul_right_aux (t : ℝ) (x y : Vec d) : dot x (t • y) = t * dot x y := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

namespace Lagrangian

/-- The first-order lower bound of `L`, integrated over `U` along two `L²` fields `G` and `G'`. -/
private theorem integral_tangent_lower_aux (L : Lagrangian d Λ K) {U : Set (Vec d)}
    (hU : volume U ≠ ⊤) {G G' : Vec d → Vec d} (hG : MemLp G 2 (volume.restrict U))
    (hG' : MemLp G' 2 (volume.restrict U)) :
    (∫ x in U, L.toFun (G x) x) + (∫ x in U, dot (L.flux (G x) x) (G' x - G x)) ≤
      ∫ x in U, L.toFun (G' x) x := by
  have hf := L.memLp_flux_comp hU hG
  have i1 := L.integrable_toFun_comp hU hG
  have i2 := L.integrable_toFun_comp hU hG'
  have i3 : Integrable (fun x => dot (L.flux (G x) x) (G' x - G x)) (volume.restrict U) := by
    simp only [dot]
    exact integrable_finsetSum _ fun i _ => (MemLp.eval hf i).integrable_mul
      (MemLp.eval (hG'.sub hG) i)
  have i4 : Integrable (fun x => euclideanSq (G' x - G x)) (volume.restrict U) :=
    integrable_euclideanSq_of_memLp (hG'.sub hG)
  have i13 : Integrable (fun x => L.toFun (G x) x + dot (L.flux (G x) x) (G' x - G x))
      (volume.restrict U) := i1.add i3
  have iA : Integrable (fun x => L.toFun (G x) x + dot (L.flux (G x) x) (G' x - G x) +
      (1 / 2 : ℝ) * euclideanSq (G' x - G x)) (volume.restrict U) := i13.add (i4.const_mul _)
  have h := integral_mono iA i2 fun x => L.add_dot_flux_add_le (G x) (G' x) x
  rw [integral_add i13 (i4.const_mul _), integral_add i1 i3, integral_const_mul] at h
  have hS : 0 ≤ ∫ x in U, euclideanSq (G' x - G x) :=
    integral_nonneg fun x => euclideanSq_nonneg _
  linarith

/-- The functional `∫_U (-L(G, ·) + q·G)` splits as `-∫_U L(G, ·) + ∫_U q·G`. -/
private theorem integral_functional_aux (L : Lagrangian d Λ K) {U : Set (Vec d)}
    (hU : volume U ≠ ⊤) (q : Vec d) {G : Vec d → Vec d} (hG : MemLp G 2 (volume.restrict U)) :
    ∫ x in U, (-L.toFun (G x) x + dot q (G x)) =
      -(∫ x in U, L.toFun (G x) x) + ∫ x in U, dot q (G x) := by
  have h := integral_add (L.integrable_toFun_comp hU hG).neg (integrable_dot_comp hU q hG)
  simp only [Pi.neg_apply, integral_neg] at h
  exact h

/-- **Existence of the maximizer `u(·, U, q)` of (11.17)** on a bounded open convex set. -/
theorem exists_isMaximizer (L : Lagrangian d Λ K) {U : Set (Vec d)} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (hUc : Convex ℝ U) (hne : U.Nonempty) (q : Vec d) :
    ∃ (u : Vec d → ℝ) (g : Vec d → Vec d), L.IsMaximizer U q u g := by
  have hUt : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have hU0 : volume U ≠ 0 := (hUo.measure_pos volume hne).ne'
  have hV : 0 < volume.real U := ENNReal.toReal_pos hU0 hUt
  have hfin : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUt
  obtain ⟨C, hC0, hP⟩ := exists_poincare_aux hUo hUb hUc hne
  -- near-maximizers
  have hex : ∀ n : ℕ, ∃ (u : Vec d → ℝ) (g : Vec d → Vec d), H1 U u g ∧
      L.muStar U q - 1 / ((n : ℝ) + 1) <
        ⨍ x in U, (-L.toFun (g x) x + dot q (g x)) ∂volume := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
    obtain ⟨_, ⟨u, g, hH, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup
      (s := {E : ℝ | ∃ (u : Vec d → ℝ) (g : Vec d → Vec d), H1 U u g ∧
        E = ⨍ x in U, (-L.toFun (g x) x + dot q (g x)) ∂volume})
      ⟨_, fun _ => 0, fun _ => 0, H1_zero U, rfl⟩ (sub_lt_self (L.muStar U q) hpos)
    exact ⟨u, g, hH, hlt⟩
  choose u g hH hlt using hex
  have hdg : ∀ n, MemLp (g n) 2 (volume.restrict U) := fun n => (hH n).2.1
  have iF : ∀ {G : Vec d → Vec d}, MemLp G 2 (volume.restrict U) →
      Integrable (fun x => -L.toFun (G x) x + dot q (G x)) (volume.restrict U) := fun hG =>
    (L.integrable_toFun_comp hUt hG).neg.add (integrable_dot_comp hUt q hG)
  have hav : ∀ {f : Vec d → ℝ},
      ⨍ x in U, f x ∂volume = (volume.real U)⁻¹ * ∫ x in U, f x := by
    intro f
    rw [setAverage_eq, smul_eq_mul]
  -- the energies approach `|U| μ*`
  have hE_hi : ∀ {u' : Vec d → ℝ} {g' : Vec d → Vec d}, H1 U u' g' →
      ∫ x in U, (-L.toFun (g' x) x + dot q (g' x)) ≤ volume.real U * L.muStar U q := by
    intro u' g' h'
    have := L.le_muStar_of_H1 hUt h' q
    rw [hav] at this
    exact (inv_mul_le_iff₀ hV).mp this
  have hE_lo : ∀ n : ℕ, volume.real U * (L.muStar U q - 1 / ((n : ℝ) + 1)) <
      ∫ x in U, (-L.toFun (g n x) x + dot q (g n x)) := by
    intro n
    have := hlt n
    rw [hav] at this
    exact (lt_inv_mul_iff₀ hV).mp this
  -- the gradients form a Cauchy sequence
  have hgrad : ∀ n k, ∫ x in U, euclideanSq (g n x - g k x) ≤
      (volume.real U) * (4 / ((n : ℝ) + 1) + 4 / ((k : ℝ) + 1)) := by
    intro n k
    have hm := (hH n).linearCombination (hH k) (1 / 2) (1 / 2)
    have hmle := hE_hi hm
    have hmem := hm.2.1
    have i4 := integrable_euclideanSq_of_memLp ((hdg n).sub (hdg k))
    have hpt : ∀ x, (1 / 4 : ℝ) * euclideanSq (g n x - g k x) ≤
        2 * (-L.toFun ((1 / 2 : ℝ) • g n x + (1 / 2 : ℝ) • g k x) x +
          dot q ((1 / 2 : ℝ) • g n x + (1 / 2 : ℝ) • g k x)) -
        (-L.toFun (g n x) x + dot q (g n x)) - (-L.toFun (g k x) x + dot q (g k x)) := by
      intro x
      have h := L.quarter_le_midpoint (g n x) (g k x) x
      have e : (1 / 2 : ℝ) • (g n x + g k x) =
          (1 / 2 : ℝ) • g n x + (1 / 2 : ℝ) • g k x := smul_add _ _ _
      rw [e] at h
      have e2 : dot q ((1 / 2 : ℝ) • g n x + (1 / 2 : ℝ) • g k x) =
          (1 / 2 : ℝ) * dot q (g n x) + (1 / 2 : ℝ) * dot q (g k x) := by
        simp only [dot_add_right_eq, dot_smul_right_aux]
      rw [e2]
      linarith
    have iM : Integrable (fun x => 2 *
        (-L.toFun ((1 / 2 : ℝ) • g n x + (1 / 2 : ℝ) • g k x) x +
        dot q ((1 / 2 : ℝ) • g n x + (1 / 2 : ℝ) • g k x))) (volume.restrict U) :=
      (iF hmem).const_mul 2
    have iMN : Integrable (fun x => 2 *
        (-L.toFun ((1 / 2 : ℝ) • g n x + (1 / 2 : ℝ) • g k x) x +
        dot q ((1 / 2 : ℝ) • g n x + (1 / 2 : ℝ) • g k x)) -
        (-L.toFun (g n x) x + dot q (g n x))) (volume.restrict U) := iM.sub (iF (hdg n))
    have hint : ∫ x in U, (1 / 4 : ℝ) * euclideanSq (g n x - g k x) ≤
        ∫ x in U, (2 * (-L.toFun ((1 / 2 : ℝ) • g n x + (1 / 2 : ℝ) • g k x) x +
          dot q ((1 / 2 : ℝ) • g n x + (1 / 2 : ℝ) • g k x)) -
          (-L.toFun (g n x) x + dot q (g n x)) - (-L.toFun (g k x) x + dot q (g k x))) :=
      integral_mono (i4.const_mul (1 / 4 : ℝ)) (iMN.sub (iF (hdg k))) hpt
    rw [integral_sub iMN (iF (hdg k)), integral_sub iM (iF (hdg n)), integral_const_mul,
      integral_const_mul] at hint
    have hn := hE_lo n
    have hk := hE_lo k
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
    · have h := hP ((hH n).sub (hH k))
      rw [havg_sub] at h
      have e : ∀ x, (u n x - avg n - (u k x - avg k)) ^ 2 =
          (u n x - u k x - (avg n - avg k)) ^ 2 := fun x => by ring
      simp only [e]
      exact h.trans (by
        calc C * ∫ x in U, euclideanSq (g n x - g k x) ≤ C * b N :=
              mul_le_mul_of_nonneg_left (hb n k N hn hk) hC0)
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
  -- the energy of the limit
  have hlin : ∀ H : Vec d → Vec d, MemLp H 2 (volume.restrict U) →
      Tendsto (fun n => ∫ x in U, dot (H x) (g n x - g₀ x)) atTop (𝓝 0) := by
    intro H hH'
    have hTi : ∀ i : Fin d, Tendsto (fun n => ∫ x in U, H x i * (g n x i - g₀ x i)) atTop
        (𝓝 0) := by
      intro i
      have h0 := tendsto_integral_mul_of_tendsto_integral_sq_sub (f := fun _ => (0 : ℝ))
        (h := fun x => H x i) (F := fun n x => g n x i - g₀ x i)
        (memLp_const 0) (MemLp.eval hH' i) (fun n => MemLp.eval ((hdg n).sub hg2) i)
        (by simpa using (hGlim i))
      simpa [mul_comm] using h0
    have hsum : ∀ n, ∫ x in U, dot (H x) (g n x - g₀ x) =
        ∑ i, ∫ x in U, H x i * (g n x i - g₀ x i) := by
      intro n
      simp only [dot, Pi.sub_apply]
      exact integral_finsetSum _ fun i _ =>
        (MemLp.eval hH' i).integrable_mul (MemLp.eval ((hdg n).sub hg2) i)
    simp_rw [hsum]
    simpa using tendsto_finsetSum (Finset.univ : Finset (Fin d)) fun i _ => hTi i
  have hF0 : MemLp (fun x => L.flux (g₀ x) x) 2 (volume.restrict U) := L.memLp_flux_comp hUt hg2
  have hT1 := hlin _ hF0
  have hT2 := hlin (fun _ => q) (memLp_const q)
  have hEn : Tendsto (fun n => ∫ x in U, (-L.toFun (g n x) x + dot q (g n x))) atTop
      (𝓝 (volume.real U * L.muStar U q)) := by
    have h := ((tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (volume.real U)).const_add
      (volume.real U * L.muStar U q)
    rw [mul_zero, add_zero] at h
    have h' : Tendsto (fun n : ℕ => volume.real U * (L.muStar U q - 1 / ((n : ℝ) + 1)))
        atTop (𝓝 (volume.real U * L.muStar U q)) := by
      have := (tendsto_const_nhds (x := volume.real U * L.muStar U q)).sub
        ((tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (volume.real U))
      rw [mul_zero, sub_zero] at this
      exact this.congr fun n => by ring
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h' tendsto_const_nhds
      (fun n => (hE_lo n).le) fun n => hE_hi (hH n)
  have hlim : Tendsto (fun n => (∫ x in U, (-L.toFun (g n x) x + dot q (g n x))) +
      ((∫ x in U, dot (L.flux (g₀ x) x) (g n x - g₀ x)) -
        ∫ x in U, dot q (g n x - g₀ x))) atTop
      (𝓝 (volume.real U * L.muStar U q)) := by
    simpa using hEn.add (hT1.sub hT2)
  have hge : volume.real U * L.muStar U q ≤
      ∫ x in U, (-L.toFun (g₀ x) x + dot q (g₀ x)) := by
    refine le_of_tendsto_of_tendsto' hlim tendsto_const_nhds fun n => ?_
    have h := L.integral_tangent_lower_aux hUt hg2 (hdg n)
    have hdq : ∫ x in U, dot q (g n x - g₀ x) =
        (∫ x in U, dot q (g n x)) - ∫ x in U, dot q (g₀ x) := by
      simp only [dot_sub_right_eq]
      exact integral_sub (integrable_dot_comp hUt q (hdg n)) (integrable_dot_comp hUt q hg2)
    have e1 := L.integral_functional_aux hUt q (hdg n)
    have e0 := L.integral_functional_aux hUt q hg2
    rw [hdq, e1, e0]
    linarith
  refine ⟨u₀, g₀, hH0, le_antisymm (L.le_muStar_of_H1 hUt hH0 q) ?_⟩
  rw [hav]
  have := mul_le_mul_of_nonneg_left hge (inv_nonneg.mpr hV.le)
  rw [← mul_assoc, inv_mul_cancel₀ hV.ne', one_mul] at this
  exact this

/-- **Uniqueness of the maximizer up to an additive constant.** -/
theorem IsMaximizer.exists_ae_eq_add_const {L : Lagrangian d Λ K} {U : Set (Vec d)}
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U) (hUc : Convex ℝ U) (hne : U.Nonempty)
    {q : Vec d} {u₁ u₂ : Vec d → ℝ} {g₁ g₂ : Vec d → Vec d} (h₁ : L.IsMaximizer U q u₁ g₁)
    (h₂ : L.IsMaximizer U q u₂ g₂) :
    ∃ c : ℝ, ∀ᵐ x ∂(volume.restrict U), u₁ x = u₂ x + c := by
  have hUt : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have hU0 : volume U ≠ 0 := (hUo.measure_pos volume hne).ne'
  have hV : 0 < volume.real U := ENNReal.toReal_pos hU0 hUt
  have hfin : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUt
  have hq := (h₁.quadraticResponse hUb hU0 h₂.1).1
  rw [h₂.2, sub_self] at hq
  have hav : ⨍ x in U, euclideanSq (g₂ x - g₁ x) ∂volume = 0 :=
    le_antisymm (by linarith) (setAverage_nonneg_of_nonneg fun x => euclideanSq_nonneg _)
  rw [setAverage_eq, smul_eq_mul] at hav
  have hint : ∫ x in U, euclideanSq (g₂ x - g₁ x) = 0 :=
    (mul_eq_zero.mp hav).resolve_left (inv_ne_zero hV.ne')
  have hz := (integral_eq_zero_iff_of_nonneg (fun x => euclideanSq_nonneg _)
    (integrable_euclideanSq_of_memLp (h₂.1.2.1.sub h₁.1.2.1))).mp hint
  obtain ⟨c, hc⟩ := H1.exists_ae_eq_const_of_ae_eq_zero hUo hUb hUc hne (h₁.1.sub h₂.1)
    (hz.mono fun x hx => by
      have h' : g₂ x - g₁ x = 0 := euclideanSq_eq_zero_aux hx
      show g₁ x - g₂ x = 0
      rw [← neg_sub, h', neg_zero])
  exact ⟨c, hc.mono fun x hx => by linarith⟩

end Lagrangian

end QSH
