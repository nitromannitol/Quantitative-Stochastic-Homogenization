import QuantitativeStochasticHomogenization.Ch02.Sec01.LipschitzDualMaximizer

/-!
# Lemma 2.1: the variational formula for `J`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 2.1, Lemma 2.1: for every `p, q ∈ ℝ^d`,
`J(U, p, q) = sup_{w ∈ A(U)} ⨍_U (-½ ∇w·a∇w - p·a∇w + q·∇w)` (2.9), and the maximizer
`v(·, U, p, q)` is the difference between the maximizer of `μ*(U, q)` in (2.1) and the minimizer
`v(·, U, p) = ℓ_p + u` of `μ(U, p)` in (1.7) (`lemma_2_1`).

As in the book, `U` is a bounded Lipschitz domain. The existence of the maximizer of (2.1), which
the book calls routine, is `exists_isDualMaximizer_of_isLipschitzDomain` (the direct method with
the Poincaré inequality of Proposition B.11). The statement for bounded open convex nonempty sets
is `lemma_2_1_convex`. The suprema (2.3) and (2.9) are over `A(U) ∩ H¹(U)` (`IsAHarmonic`), where
the integrals are defined.

The proof follows the printed proof:
* the maximizer of (2.1) lies in `A(U)`, so the supremum (2.1) may be restricted to `A(U)`: (2.3)
  (`equation_2_3`);
* with `v ∈ ℓ_p + H¹₀(U)` the minimizer of `μ(U, p)` fixed, for every `u ∈ A(U)` the identity
  (2.10) and the facts `⨍_U ∇v = p`, `⨍_U ∇u·a∇v = ⨍_U ∇u·ap` (`u ∈ A(U)`) and, for `u = v`,
  `⨍_U ∇v·a∇v = ⨍_U ∇v·ap` turn the left side of (2.10) into the functional of (2.9) at `u - v`
  (`equation_2_10`);
* comparing with (2.3), (2.6) and (2.9): the supremum over `u ∈ A(U)` of (2.10), transported by
  the bijection `u ↦ u - v` of `A(U)` (`v ∈ A(U)`, `IsDirichletMinimizer.isAHarmonic`), is (2.9);
  at `u = u_*`, the maximizer of (2.1), the value is `J(U, p, q)`, so `u_* - v` is the maximizer.

`bddAbove_defectSet` records that the supremum in (2.9) is that of a set bounded above (the
supremum of a set of reals).
-/

open MeasureTheory Filter Set
open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

open BaseExponent

/-! ## `A(U) ∩ H¹(U)` is a vector space -/

theorem IsAHarmonic.of_H1 {a : CoefficientField d Λ} {U : Set (Vec d)} (hU : volume U ≠ ⊤)
    {u : Vec d → ℝ} {g : Vec d → Vec d} (hH : H1 U u g)
    (h0 : ∀ (w : Vec d → ℝ) (h : Vec d → Vec d), H01 U w h →
      ∫ x in U, dot (h x) ((a x).mulVec (g x)) = 0) : IsAHarmonic a U u g :=
  ⟨hH, hasWeakDivergence_of_setIntegral_dot_eq_zero a hU hH.2.1 h0⟩

theorem dot_mulVec_linearCombination (A : Mat d) (h g₁ g₂ : Vec d) (c₁ c₂ : ℝ) :
    dot h (A.mulVec (c₁ • g₁ + c₂ • g₂)) = c₁ * dot h (A.mulVec g₁) + c₂ * dot h (A.mulVec g₂) := by
  simp only [dot_eq_dotProduct, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add,
    dotProduct_smul, smul_eq_mul]

theorem IsAHarmonic.linearCombination {a : CoefficientField d Λ} {U : Set (Vec d)}
    (hU : volume U ≠ ⊤) {u w : Vec d → ℝ} {g h : Vec d → Vec d} (hu : IsAHarmonic a U u g)
    (hw : IsAHarmonic a U w h) (c₁ c₂ : ℝ) :
    IsAHarmonic a U (fun x => c₁ * u x + c₂ * w x) (fun x => c₁ • g x + c₂ • h x) := by
  refine IsAHarmonic.of_H1 hU (hu.1.linearCombination hw.1 c₁ c₂) fun w' h' hw' => ?_
  have i1 := integrable_dot_mulVec_of_memLp a hw'.2.1 hu.1.2.1
  have i2 := integrable_dot_mulVec_of_memLp a hw'.2.1 hw.1.2.1
  simp only [dot_mulVec_linearCombination]
  rw [integral_add (i1.const_mul c₁) (i2.const_mul c₂), integral_const_mul, integral_const_mul,
    hu.setIntegral_dot_eq_zero hw', hw.setIntegral_dot_eq_zero hw']
  ring

theorem IsAHarmonic.add_smul {a : CoefficientField d Λ} {U : Set (Vec d)} (hU : volume U ≠ ⊤)
    {u w : Vec d → ℝ} {g h : Vec d → Vec d} (hu : IsAHarmonic a U u g)
    (hw : IsAHarmonic a U w h) (t : ℝ) :
    IsAHarmonic a U (fun x => u x + t * w x) (fun x => g x + t • h x) := by
  simpa only [one_mul, one_smul] using hu.linearCombination hU hw 1 t

theorem IsAHarmonic.sub {a : CoefficientField d Λ} {U : Set (Vec d)} (hU : volume U ≠ ⊤)
    {u w : Vec d → ℝ} {g h : Vec d → Vec d} (hu : IsAHarmonic a U u g)
    (hw : IsAHarmonic a U w h) : IsAHarmonic a U (fun x => u x - w x) (fun x => g x - h x) := by
  simpa only [neg_one_mul, neg_one_smul, ← sub_eq_add_neg] using hu.add_smul hU hw (-1)

/-- The minimizer `v = ℓ_p + u` of `μ(U, p)` is `a`-harmonic: `v ∈ A(U)`. -/
theorem IsDirichletMinimizer.isAHarmonic {a : CoefficientField d Λ} {U : Set (Vec d)}
    (hUb : Bornology.IsBounded U) {p : Vec d} {u : Vec d → ℝ} {g : Vec d → Vec d}
    (hD : IsDirichletMinimizer a U p u g) :
    IsAHarmonic a U (fun x => dot p x + u x) (fun x => p + g x) :=
  IsAHarmonic.of_H1 hUb.measure_lt_top.ne ((H1.linear hUb p).add hD.1.h1) fun _ _ hw =>
    hD.integral_dot_eq_zero hUb.measure_lt_top.ne hw

theorem IsAHarmonic.add {a : CoefficientField d Λ} {U : Set (Vec d)} (hU : volume U ≠ ⊤)
    {u w : Vec d → ℝ} {g h : Vec d → Vec d} (hu : IsAHarmonic a U u g)
    (hw : IsAHarmonic a U w h) : IsAHarmonic a U (fun x => u x + w x) (fun x => g x + h x) := by
  simpa only [one_mul, one_smul] using hu.add_smul hU hw 1

/-- **(2.3)**: the maximizer of (2.1) lies in `A(U)`, so
`μ*(U, q) = sup_{u ∈ A(U)} ⨍_U (-½ ∇u·a∇u + q·∇u)`, the supremum of a set bounded above. -/
theorem equation_2_3 [NeZero d] (a : CoefficientField d Λ) {U : Set (Vec d)}
    (hUL : IsLipschitzDomain U) (hUb : Bornology.IsBounded U) (q : Vec d) :
    dualEnergy a U q = sSup {E : ℝ | ∃ (u : Vec d → ℝ) (g : Vec d → Vec d),
        IsAHarmonic a U u g ∧ E = dualTrialEnergy a U q g} ∧
      BddAbove {E : ℝ | ∃ (u : Vec d → ℝ) (g : Vec d → Vec d),
        IsAHarmonic a U u g ∧ E = dualTrialEnergy a U q g} := by
  have hU0 : volume U ≠ 0 := (hUL.1.measure_pos volume hUL.2.1.nonempty).ne'
  have hU : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have hle : ∀ E ∈ {E : ℝ | ∃ (u : Vec d → ℝ) (g : Vec d → Vec d),
      IsAHarmonic a U u g ∧ E = dualTrialEnergy a U q g}, E ≤ dualEnergy a U q := by
    rintro E ⟨u, g, hu, rfl⟩
    exact dualTrialEnergy_le_dualEnergy a hU0 hU q hu.1
  have hbdd : BddAbove {E : ℝ | ∃ (u : Vec d → ℝ) (g : Vec d → Vec d),
      IsAHarmonic a U u g ∧ E = dualTrialEnergy a U q g} := ⟨_, hle⟩
  obtain ⟨uN, gN, hN⟩ := exists_isDualMaximizer_of_isLipschitzDomain a hUL hUb q
  refine ⟨le_antisymm ?_ (csSup_le ⟨_, uN, gN, hN.isAHarmonic hU0 hU, rfl⟩ hle), hbdd⟩
  rw [← hN.2]
  exact le_csSup hbdd ⟨uN, gN, hN.isAHarmonic hU0 hU, rfl⟩

/-- **The identity (2.10) and its rewriting.** Let `v = ℓ_p + u_D ∈ ℓ_p + H¹₀(U)`, of gradient
`p + g`, be the minimizer of `μ(U, p)`. For every `u ∈ A(U) ∩ H¹(U)` of gradient `G`,
`μ(U, p) + ⨍_U (-½ ∇u·a∇u + q·∇u) - p·q = ⨍_U (½ ∇v·a∇v - ½ ∇u·a∇u + q·∇u) - p·q`, and, since
`⨍_U ∇v = p`, `⨍_U ∇u·a∇v = ⨍_U ∇u·ap` (`u ∈ A(U)`) and `⨍_U ∇v·a∇v = ⨍_U ∇v·ap` (the same
identity for `u = v`), this equals
`⨍_U (-½ (∇u - ∇v)·a(∇u - ∇v) - p·a(∇u - ∇v) + q·(∇u - ∇v))`. -/
theorem equation_2_10 {a : CoefficientField d Λ} {U : Set (Vec d)} (hUb : Bornology.IsBounded U)
    (hU0 : volume U ≠ 0) {p q : Vec d} {uD : Vec d → ℝ} {g : Vec d → Vec d}
    (hD : IsDirichletMinimizer a U p uD g) {u : Vec d → ℝ} {G : Vec d → Vec d}
    (hu : IsAHarmonic a U u G) :
    dirichletEnergy a U p + dualTrialEnergy a U q G - dot p q =
      defectTrialEnergy a U p q (fun x => G x - (p + g x)) := by
  have hU : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have := isFiniteMeasure_restrict.mpr hU
  have hV : 0 < volume.real U := ENNReal.toReal_pos hU0 hU
  have hG := hu.1.2.1
  have hg := hD.1.2.1
  have hpg : MemLp (fun x => p + g x) 2 (volume.restrict U) := (memLp_const p).add hg
  -- `μ(U, p) = ⨍_U ½ ∇v·a∇v`
  rw [← hD.2]
  -- `⨍_U ∇v = p`
  have s1 : ∫ x in U, dot q (g x) = 0 := setIntegral_dot_eq_zero_of_H01 hU hD.1 q
  -- `⨍_U ∇u·a∇v = ⨍_U ∇u·ap`, since `u ∈ A(U)`
  have s2 : ∫ x in U, dot (g x) ((a x).mulVec (G x)) = 0 := hu.setIntegral_dot_eq_zero hD.1
  -- the same identity for `u = v`: `⨍_U ∇v·a∇v = ⨍_U ∇v·ap`
  have s3 : ∫ x in U, dot (g x) ((a x).mulVec (p + g x)) = 0 :=
    hD.integral_dot_eq_zero hU hD.1
  have hpt : ∀ x, -(1 / 2 : ℝ) * dot (G x - (p + g x)) ((a x).mulVec (G x - (p + g x))) -
      dot p ((a x).mulVec (G x - (p + g x))) + dot q (G x - (p + g x)) =
      (-(1 / 2 : ℝ) * dot (G x) ((a x).mulVec (G x)) + dot q (G x)) +
        (1 / 2 : ℝ) * dot (p + g x) ((a x).mulVec (p + g x)) +
        dot (g x) ((a x).mulVec (G x)) - dot (g x) ((a x).mulVec (p + g x)) -
        dot q (g x) - dot q p := by
    intro x
    have hs := a.symmetric x
    have e1 : dot (G x - (p + g x)) ((a x).mulVec (G x - (p + g x))) =
        dot (G x) ((a x).mulVec (G x)) - 2 * dot (p + g x) ((a x).mulVec (G x)) +
          dot (p + g x) ((a x).mulVec (p + g x)) := by
      have := dot_add_mulVec_add_eq hs (G x) (-(p + g x))
      rw [← sub_eq_add_neg] at this
      rw [this, Matrix.mulVec_neg]
      simp only [dot_eq_dotProduct, neg_dotProduct, dotProduct_neg]
      ring
    have e2 : dot (p + g x) ((a x).mulVec (G x)) =
        dot p ((a x).mulVec (G x)) + dot (g x) ((a x).mulVec (G x)) := by
      simp only [dot_eq_dotProduct, add_dotProduct]
    have e3 : dot p ((a x).mulVec (G x - (p + g x))) =
        dot p ((a x).mulVec (G x)) - dot (p + g x) ((a x).mulVec (p + g x)) +
          dot (g x) ((a x).mulVec (p + g x)) := by
      rw [Matrix.mulVec_sub, dot_sub_right_eq]
      simp only [dot_eq_dotProduct, add_dotProduct]
      ring
    rw [e1, e2, e3, dot_sub_right_eq, dot_add_right_eq]
    ring
  have iF : Integrable (fun x => -(1 / 2 : ℝ) * dot (G x) ((a x).mulVec (G x)) + dot q (G x))
      (volume.restrict U) :=
    ((integrable_dot_mulVec_of_memLp a hG hG).const_mul _).add
      (integrable_dot_left_of_memLp hU hG q)
  have iE := integrable_energyDensity a hU p hg
  have i1 := integrable_dot_mulVec_of_memLp a hg hG
  have i2 := integrable_dot_mulVec_of_memLp a hg hpg
  have iq := integrable_dot_left_of_memLp hU hg q
  simp only [dualTrialEnergy, defectTrialEnergy, trialEnergy_eq, setAverage_eq, smul_eq_mul]
  have j := integral_sub ((((iF.add iE).add i1).sub i2).sub iq) (integrable_const (dot q p))
  have j1 := integral_sub (((iF.add iE).add i1).sub i2) iq
  have j2 := integral_sub ((iF.add iE).add i1) i2
  have j3 := integral_add (iF.add iE) i1
  have j4 := integral_add iF iE
  simp only [Pi.add_apply, Pi.sub_apply] at j j1 j2 j3 j4
  rw [integral_congr_ae (Eventually.of_forall hpt), j, j1, j2, j3, j4, s1, s2, s3,
    setIntegral_const, smul_eq_mul, dot_comm' q p]
  field_simp
  ring

/-- **The maximizer of (2.9)** (the last sentence of Lemma 2.1), by (2.10) at `u = u_*`: for the
maximizer `(u_*, g_*)` of (2.1) and the minimizer `v = ℓ_p + u` of `μ(U, p)` in (1.7), of gradient
`p + g`, the difference `u_* - v ∈ A(U)` attains `J(U, p, q)` in (2.9). -/
theorem IsDualMaximizer.isDefectMaximizer_sub_of_equation_2_10 {a : CoefficientField d Λ}
    {U : Set (Vec d)} (hUb : Bornology.IsBounded U) (hU0 : volume U ≠ 0) {p q : Vec d}
    {uN : Vec d → ℝ} {gN : Vec d → Vec d} (hN : IsDualMaximizer a U q uN gN) {u : Vec d → ℝ}
    {g : Vec d → Vec d} (hD : IsDirichletMinimizer a U p u g) :
    IsDefectMaximizer a U p q (fun x => uN x - (dot p x + u x)) (fun x => gN x - (p + g x)) := by
  have hU : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have hNA := hN.isAHarmonic hU0 hU
  refine ⟨hNA.sub hU (hD.isAHarmonic hUb), ?_⟩
  rw [← equation_2_10 hUb hU0 hD hNA, hN.2]
  rfl

theorem bddAbove_defectSet (a : CoefficientField d Λ) {U : Set (Vec d)}
    (hUb : Bornology.IsBounded U) (hU0 : volume U ≠ 0) (p q : Vec d) :
    BddAbove {E : ℝ | ∃ (w : Vec d → ℝ) (h : Vec d → Vec d), IsAHarmonic a U w h ∧
      E = defectTrialEnergy a U p q h} :=
  ⟨dualityDefect a U p q, by
    rintro E ⟨w, h, hw, rfl⟩
    exact defectTrialEnergy_le_dualityDefect a hUb hU0 hw p q⟩

/-- **Existence of the maximizer `v(·, U, p, q)` of (2.9)**: the maximizer of (2.1) minus the
minimizer of (1.7) (`IsDualMaximizer.isDefectMaximizer_sub_of_equation_2_10`). -/
theorem exists_isDefectMaximizer [NeZero d] (a : CoefficientField d Λ) {U : Set (Vec d)}
    (hUL : IsLipschitzDomain U) (hUb : Bornology.IsBounded U)
    (p q : Vec d) : ∃ (v : Vec d → ℝ) (g : Vec d → Vec d), IsDefectMaximizer a U p q v g := by
  have hU0 : volume U ≠ 0 := (hUL.1.measure_pos volume hUL.2.1.nonempty).ne'
  obtain ⟨uN, gN, hN⟩ := exists_isDualMaximizer_of_isLipschitzDomain a hUL hUb q
  obtain ⟨u, g, hD⟩ := exists_isDirichletMinimizer a hUb hU0 p
  exact ⟨_, _, hN.isDefectMaximizer_sub_of_equation_2_10 hUb hU0 hD⟩

/-- **Lemma 2.1.** For a bounded Lipschitz domain `U ⊆ ℝ^d` and `p, q ∈ ℝ^d`:

* (2.9): `J(U, p, q) = sup_{w ∈ A(U)} ⨍_U (-½ ∇w·a∇w - p·a∇w + q·∇w)`, a supremum of a set
  bounded above;
* the maximizer of `μ*(U, q)` in (2.1) exists, and for every such maximizer `(u_*, g_*)` and every
  minimizer `v(·, U, p) = ℓ_p + u` of `μ(U, p)` in (1.7) (of gradient `p + g`), the difference
  `u_* - ℓ_p - u` is a maximizer of (2.9). -/
theorem lemma_2_1 [NeZero d] (a : CoefficientField d Λ) {U : Set (Vec d)}
    (hUL : IsLipschitzDomain U) (hUb : Bornology.IsBounded U) (p q : Vec d) :
    (dualityDefect a U p q = sSup {E : ℝ | ∃ (w : Vec d → ℝ) (h : Vec d → Vec d),
        IsAHarmonic a U w h ∧ E = defectTrialEnergy a U p q h} ∧
      BddAbove {E : ℝ | ∃ (w : Vec d → ℝ) (h : Vec d → Vec d), IsAHarmonic a U w h ∧
        E = defectTrialEnergy a U p q h}) ∧
    (∃ (u : Vec d → ℝ) (g : Vec d → Vec d), IsDualMaximizer a U q u g) ∧
    ∀ (uN : Vec d → ℝ) (gN : Vec d → Vec d) (u : Vec d → ℝ) (g : Vec d → Vec d),
      IsDualMaximizer a U q uN gN → IsDirichletMinimizer a U p u g →
      IsDefectMaximizer a U p q (fun x => uN x - (dot p x + u x)) (fun x => gN x - (p + g x)) := by
  have hU0 : volume U ≠ 0 := (hUL.1.measure_pos volume hUL.2.1.nonempty).ne'
  have hU : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  -- the minimizer `v = ℓ_p + u_D` of `μ(U, p)`, fixed; `v ∈ A(U)`
  obtain ⟨uD, gD, hD⟩ := exists_isDirichletMinimizer a hUb hU0 p
  have hvA := hD.isAHarmonic hUb
  -- (2.3)
  obtain ⟨h23, hbdd3⟩ := equation_2_3 a hUL hUb q
  obtain ⟨uN, gN, hN⟩ := exists_isDualMaximizer_of_isLipschitzDomain a hUL hUb q
  set S := {E : ℝ | ∃ (w : Vec d → ℝ) (h : Vec d → Vec d), IsAHarmonic a U w h ∧
    E = defectTrialEnergy a U p q h} with hS
  -- every value of (2.9) at `w ∈ A(U)` is (2.10) at `u = w + v ∈ A(U)`, at most `J` by (2.3)
  have hleJ : ∀ E ∈ S, E ≤ dualityDefect a U p q := by
    rintro E ⟨w, h, hw, rfl⟩
    have hu := hw.add hU hvA
    have e := equation_2_10 hUb hU0 hD hu (q := q)
    have hc : (fun x => h x + (p + gD x) - (p + gD x)) = h :=
      funext fun x => add_sub_cancel_right _ _
    rw [hc] at e
    have hle : dualTrialEnergy a U q (fun x => h x + (p + gD x)) ≤ dualEnergy a U q := by
      rw [h23]; exact le_csSup hbdd3 ⟨_, _, hu, rfl⟩
    unfold dualityDefect
    linarith
  have hbdd : BddAbove S := ⟨_, hleJ⟩
  -- the supremum over `u ∈ A(U)` of (2.10), with `u - v ∈ A(U)`
  have hJle : dualityDefect a U p q ≤ sSup S := by
    have h1 : dualEnergy a U q ≤ sSup S - dirichletEnergy a U p + dot p q := by
      rw [h23]
      refine csSup_le ⟨_, uN, gN, hN.isAHarmonic hU0 hU, rfl⟩ ?_
      rintro E ⟨u, G, hu, rfl⟩
      have e := equation_2_10 hUb hU0 hD hu (q := q)
      have hmem : defectTrialEnergy a U p q (fun x => G x - (p + gD x)) ∈ S :=
        ⟨_, _, hu.sub hU hvA, rfl⟩
      have := le_csSup hbdd hmem
      linarith
    unfold dualityDefect
    linarith
  obtain ⟨v, g, hM⟩ := exists_isDefectMaximizer a hUL hUb p q
  refine ⟨⟨le_antisymm hJle (csSup_le ⟨_, v, g, hM.1, rfl⟩ hleJ), hbdd⟩,
    ⟨uN, gN, hN⟩, fun uN' gN' u g hN' hD' =>
      hN'.isDefectMaximizer_sub_of_equation_2_10 hUb hU0 hD'⟩

/-! ## Bounded open convex nonempty sets

The statements of this file for bounded open convex nonempty sets, which are bounded Lipschitz
domains (`isLipschitzDomain_of_convex`). -/

section Convex

variable [NeZero d] (a : CoefficientField d Λ) {U : Set (Vec d)} (hUo : IsOpen U)
  (hUb : Bornology.IsBounded U) (hUc : Convex ℝ U) (hne : U.Nonempty)
include hUo hUb hUc hne

theorem exists_isDefectMaximizer_convex (p q : Vec d) :
    ∃ (v : Vec d → ℝ) (g : Vec d → Vec d), IsDefectMaximizer a U p q v g :=
  exists_isDefectMaximizer a (isLipschitzDomain_of_convex hUo hne hUc hUb) hUb p q

/-- **Lemma 2.1** for a bounded open convex nonempty set `U` (the statement of `lemma_2_1`
for convex `U`). -/
theorem lemma_2_1_convex (p q : Vec d) :
    (dualityDefect a U p q = sSup {E : ℝ | ∃ (w : Vec d → ℝ) (h : Vec d → Vec d),
        IsAHarmonic a U w h ∧ E = defectTrialEnergy a U p q h} ∧
      BddAbove {E : ℝ | ∃ (w : Vec d → ℝ) (h : Vec d → Vec d), IsAHarmonic a U w h ∧
        E = defectTrialEnergy a U p q h}) ∧
    (∃ (u : Vec d → ℝ) (g : Vec d → Vec d), IsDualMaximizer a U q u g) ∧
    ∀ (uN : Vec d → ℝ) (gN : Vec d → Vec d) (u : Vec d → ℝ) (g : Vec d → Vec d),
      IsDualMaximizer a U q uN gN → IsDirichletMinimizer a U p u g →
      IsDefectMaximizer a U p q (fun x => uN x - (dot p x + u x)) (fun x => gN x - (p + g x)) :=
  lemma_2_1 a (isLipschitzDomain_of_convex hUo hne hUc hUb) hUb p q

end Convex

end QSH
