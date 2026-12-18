import QuantitativeStochasticHomogenization.Ch10.Sec03.Theorem1011
import QuantitativeStochasticHomogenization.Ch10.Sec03.CubeBounds
import QuantitativeStochasticHomogenization.Ch10.Sec02.Lemma107
import QuantitativeStochasticHomogenization.Ch10.Sec02.Lemma105
import QuantitativeStochasticHomogenization.Ch10.Sec02.DirichletProblem
import QuantitativeStochasticHomogenization.Ch10.Sec01.Proposition103
import QuantitativeStochasticHomogenization.Ch10.Sec01.VariationalRepresentation

/-!
# Section 10.3: Lemma 10.17, the effective matrix is a variational representative

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 10, Section 10.3, Lemma 10.17: the quadratic form `(p, q) ↦ ½ (p, q)·Ā (p, q)` is a variational
representative (Definition 10.2) of `p ↦ a p` for a matrix `a` with `|ξ|² ≤ ξ·aξ` and `|aξ| ≤ C|ξ|`.

## Route

* For a field of `Ω`, every `(V, h) ∈ (p, q) + L²_pot,0(U) × L²_sol,0(U)` has `⨍_U V·h = p·q`, and the
  pointwise inequality `A(G, g, ·) ≥ g·G + (η / max(Λ, 1)) ((1 - η/2)|G|² - G·g)` (from `|a G - g|² ≤
  2 max(Λ, 1) (A - g·G)`, `G·aG ≥ |G|²` and Cauchy–Schwarz) gives `μ(U, p, q) ≥ p·q` and the energy
  bound `μ(U, p, q) ≥ p·q + (η / max(Λ, 1)) ((1 - η/2)|p|² - p·q)` (`doubleMu_ge_dot`,
  `doubleMu_ge_dot_add`), the extra energy step needed for the lower bound `|ξ|² ≤ ξ·aξ` of (10.55).
* For `μ*(U, q*, p*)`, take the solution `u ∈ p* + H¹₀(U)` of `-∇·(a∇u) = 0` of the Dirichlet problem
  with affine data (`exists_affineDirichlet_solution`). Then `(∇u, a∇u)` is admissible in (10.16), the
  pointwise integrand `A(∇u, a∇u, ·) - a∇u·∇u` vanishes (Proposition 10.3), `∇u - p* ∈ L²_pot,0(U)` and
  `a∇u ∈ L²_sol(U)`, so that the value is `q*·p*`: `μ*(U, q*, p*) ≥ q*·p*` (`dot_le_doubleMuStar`).
  With `μ*(U, q*, p*) = ½ X*·A*(U)⁻¹X*` this is the bound used in Step 1 of the printed proof
  (`two_mul_dot_le_coarseStarInv`).
* By Theorem 10.11 (with `X = 0`) `E[J(□_n, 0, X*)] = ½ X*·E[A*(□_n)⁻¹]X*` converges to
  `J(0, X*) = ½ X*·Ā⁻¹X*` (`tendsto_quad_expectedCoarseStarInv`), which gives (10.60) for `Ā`
  (`effective_inv_two_mul_dot_le`): `2 q*·p* ≤ X*·Ā⁻¹X*`. With `X* = ĀX` this is
  `2 (ĀX)₁·(ĀX)₂ ≤ X·ĀX` (`effective_dual_le`).
* Linear algebra on `Ā` (`exists_matrix_of_blockQuad`): `½ X·ĀX - p·q = ½ (0, q - a p)·Ā (0, q - a p)`
  with `a = Ā₂₂⁻¹ (1 - Ā₂₁)`; this gives the convexity, (10.57) and the characterization of equality.
-/

open MeasureTheory Filter
open scoped Topology ENNReal

noncomputable section

namespace QSH

open _root_.Homogenization.Book.Ch02 (blockMatInv)
open _root_.Homogenization (BlockVec BlockMat BlockCoord toFullBlockMat blockVecDot blockMatVecMul
  IsSymmetricBlockMat blockMatVecMul_add blockMatVecMul_smul blockVecDot_add_left
  blockVecDot_add_right blockVecDot_sub_right blockVecDot_smul_left blockVecDot_smul_right
  blockVecDot_nonneg)

/-- **Lemma 10.17**: there is `C(d, Λ) < ∞` such that for every law satisfying (0.10)-(0.11) there
is a matrix `a` with `|ξ|² ≤ ξ·aξ` and `|aξ| ≤ C|ξ|` (10.55; printed `|aξ| ≤ Λ|ξ|`, proved with
`C(d, Λ)`: erratum E-10.17, see `lemma_10_17_holds`) such that
`(p, q) ↦ ½ (p, q)·Ā (p, q)` (10.56) is a variational representative of `p ↦ a p`
(Definition 10.2). -/
def lemma_10_17_statement (d : ℕ) (Λ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (GeneralCoefficientField d Λ), GeneralLawHypotheses P →
    ∃ a : Mat d, (∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (a.mulVec ξ)) ∧
      (∀ ξ : Vec d, euclideanNorm (a.mulVec ξ) ≤ C * euclideanNorm ξ) ∧
      VariationallyRepresents
        (fun p q : Vec d => (1 / 2 : ℝ) * _root_.Homogenization.blockVecDot (p, q)
          (_root_.Homogenization.blockMatVecMul (effectiveBlockMatrix P) (p, q)))
        (fun p => a.mulVec p)

variable {d : ℕ} {Λ : ℝ}

/-! ## Elementary facts on `dot` -/

theorem dot_eq_dotProduct_vec (x y : Vec d) : dot x y = dotProduct x y := rfl

theorem dot_comm_vec (x y : Vec d) : dot x y = dot y x := dotProduct_comm x y

theorem dot_zero_left_vec (y : Vec d) : dot 0 y = 0 := by
  simp only [dot_eq_dotProduct_vec, zero_dotProduct]

theorem dot_add_add_vec (p f q g : Vec d) :
    dot (p + f) (q + g) = dot p q + dot p g + dot f q + dot f g := by
  simp only [dot_eq_dotProduct_vec, add_dotProduct, dotProduct_add]
  ring

theorem dot_sub_right_vec (x u v : Vec d) : dot x (u - v) = dot x u - dot x v := by
  simp only [dot_eq_dotProduct_vec, dotProduct_sub]

theorem dot_smul_smul_vec (t : ℝ) (u v : Vec d) : dot (t • u) (t • v) = t ^ 2 * dot u v := by
  simp only [dot_eq_dotProduct_vec, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

theorem euclideanSq_add_ge (p f : Vec d) : euclideanSq p + 2 * dot p f ≤ euclideanSq (p + f) := by
  have h := dot_add_add_vec p f p f
  have h1 := euclideanSq_nonneg f
  have h2 := dot_comm_vec f p
  unfold euclideanSq at h1 ⊢
  linarith

theorem integral_dot_const_eq_zero {μ : Measure (Vec d)} [IsFiniteMeasure μ] (c : Vec d)
    {T : Vec d → Vec d} (hT : MemLp T 2 μ) (h0 : ∀ i, ∫ x, T x i ∂μ = 0) :
    ∫ x, dot c (T x) ∂μ = 0 := by
  unfold dot
  rw [integral_finsetSum _ fun i _ => ((hT.eval i).integrable (by norm_num)).const_mul (c i)]
  simp [integral_const_mul, h0]

/-! ## The pointwise inequality -/

/-- The scalar core of the pointwise bound: `δ ≥ w²/(2m)`, `t ≤ G·w` and Cauchy–Schwarz give
`δ ≥ (η/m)(t - (η/2) s)`. -/
theorem scalar_defect_lower {m s t w2 δ η : ℝ} (hm : 1 ≤ m) (hs : 0 ≤ s) (hη : 0 < η)
    (hw : 0 ≤ w2) (hδ : (2 * m)⁻¹ * w2 ≤ δ) (hts : 0 ≤ t → t ^ 2 ≤ s * w2) :
    η / m * (t - η / 2 * s) ≤ δ := by
  have hm0 : 0 < m := by linarith
  have hmne : m ≠ 0 := hm0.ne'
  by_cases ht : t ≤ 0
  · have h1 : 0 ≤ δ := le_trans (mul_nonneg (inv_nonneg.2 (by linarith)) hw) hδ
    have h2 : η / m * (t - η / 2 * s) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (div_nonneg hη.le hm0.le) (by nlinarith [mul_nonneg hη.le hs])
    linarith
  · replace ht := not_le.1 ht
    have h1 := hts ht.le
    have hspos : 0 < s := by
      rcases hs.lt_or_eq with h | h
      · exact h
      · rw [← h] at h1
        nlinarith [pow_pos ht 2]
    have key : 2 * η * t - η ^ 2 * s ≤ w2 := by
      by_contra hcon
      replace hcon := not_le.1 hcon
      nlinarith [sq_nonneg (t - η * s), mul_pos hspos (sub_pos.2 hcon)]
    have e : η / m * (t - η / 2 * s) = (2 * m)⁻¹ * (2 * η * t - η ^ 2 * s) := by
      field_simp
    rw [e]
    exact le_trans (mul_le_mul_of_nonneg_left key (inv_nonneg.2 (by linarith))) hδ

namespace GeneralCoefficientField

variable (a : GeneralCoefficientField d Λ)

/-- **The pointwise lower bound** `A(G, g, x) ≥ g·G + (η / max(Λ, 1)) ((1 - η/2)|G|² - G·g)`, for
every `η > 0`. -/
theorem le_linearRepresentative_of_pair (x G g : Vec d) {η : ℝ} (hη : 0 < η) :
    dot g G + η / max Λ 1 * ((1 - η / 2) * euclideanSq G - dot G g) ≤
      linearRepresentative (a x) G g := by
  have hm : (1 : ℝ) ≤ max Λ 1 := le_max_right _ _
  have h1 := a.euclideanSq_le_linearRepresentative_sub_dot x G g
  have hell := (a.elliptic x G).1
  obtain ⟨w, hw⟩ : ∃ w : Vec d, w = (a x).mulVec G - g := ⟨_, rfl⟩
  rw [← hw] at h1
  have hdw : dot G w = dot G ((a x).mulVec G) - dot G g := by
    rw [hw]
    exact dot_sub_right_vec _ _ _
  have hts : 0 ≤ euclideanSq G - dot G g →
      (euclideanSq G - dot G g) ^ 2 ≤ euclideanSq G * euclideanSq w := by
    intro ht0
    have hcs := dot_le_euclideanNorm_mul G w
    have hle : euclideanSq G - dot G g ≤ euclideanNorm G * euclideanNorm w := by linarith
    calc (euclideanSq G - dot G g) ^ 2
        = (euclideanSq G - dot G g) * (euclideanSq G - dot G g) := by ring
      _ ≤ (euclideanNorm G * euclideanNorm w) * (euclideanNorm G * euclideanNorm w) :=
          mul_self_le_mul_self ht0 hle
      _ = euclideanSq G * euclideanSq w := by
          rw [← euclideanNorm_mul_self G, ← euclideanNorm_mul_self w]
          ring
  have key := scalar_defect_lower (m := max Λ 1) (s := euclideanSq G)
    (t := euclideanSq G - dot G g) (w2 := euclideanSq w)
    (δ := linearRepresentative (a x) G g - dot g G) (η := η) hm (euclideanSq_nonneg G) hη
    (euclideanSq_nonneg w) h1 hts
  have e : (1 - η / 2) * euclideanSq G - dot G g =
      (euclideanSq G - dot G g) - η / 2 * euclideanSq G := by ring
  rw [e]
  linarith

/-! ## The average of `A` over a pair with zero-mean perturbations -/

/-- For `V = p + f` and `h = q + g` with `f, g ∈ L²(U)` of zero mean and `∫_U f·g = 0`:
`⨍_U A(V, h, ·) ≥ p·q` and `⨍_U A(V, h, ·) ≥ p·q + (η / max(Λ, 1)) ((1 - η/2)|p|² - p·q)`. -/
theorem average_linearRepresentative_ge {U : Set (Vec d)} [IsFiniteMeasure (volume.restrict U)]
    (hvol : 0 < volume.real U) {p q : Vec d} {f g : Vec d → Vec d}
    (hf : MemLp f 2 (volume.restrict U)) (hg : MemLp g 2 (volume.restrict U))
    (hfc : ∀ i, ∫ x in U, f x i = 0) (hgc : ∀ i, ∫ x in U, g x i = 0)
    (horth : ∫ x in U, dot (f x) (g x) = 0) {η : ℝ} (hη0 : 0 < η) (hη2 : η ≤ 2) :
    dot p q ≤ ⨍ x in U, linearRepresentative (a x) (p + f x) (q + g x) ∧
      dot p q + η / max Λ 1 * ((1 - η / 2) * euclideanSq p - dot p q) ≤
        ⨍ x in U, linearRepresentative (a x) (p + f x) (q + g x) := by
  have hVm : MemLp (fun x => p + f x) 2 (volume.restrict U) := (memLp_const p).add hf
  have hhm : MemLp (fun x => q + g x) 2 (volume.restrict U) := (memLp_const q).add hg
  have hIpg := integral_dot_const_eq_zero p hg hgc
  have hIqf := integral_dot_const_eq_zero q hf hfc
  have hIpf := integral_dot_const_eq_zero p hf hfc
  have i1 : Integrable (fun _ : Vec d => dot p q) (volume.restrict U) := integrable_const _
  have i2 : Integrable (fun x => dot p (g x)) (volume.restrict U) :=
    integrable_dot_of_memLp_two (memLp_const p) hg
  have i3 : Integrable (fun x => dot q (f x)) (volume.restrict U) :=
    integrable_dot_of_memLp_two (memLp_const q) hf
  have i4 : Integrable (fun x => dot (f x) (g x)) (volume.restrict U) :=
    integrable_dot_of_memLp_two hf hg
  have j1 : Integrable (fun x => dot p q + dot p (g x)) (volume.restrict U) := i1.add i2
  have j2 : Integrable (fun x => dot p q + dot p (g x) + dot q (f x)) (volume.restrict U) :=
    j1.add i3
  have hVh : ∫ x in U, dot (p + f x) (q + g x) = volume.real U * dot p q := by
    have e : ∀ x, dot (p + f x) (q + g x) =
        dot p q + dot p (g x) + dot q (f x) + dot (f x) (g x) := fun x => by
      rw [dot_add_add_vec, dot_comm_vec (f x) q]
    simp only [e]
    rw [integral_add j2 i4, integral_add j1 i3, integral_add i1 i2, hIpg, hIqf, horth,
      setIntegral_const, smul_eq_mul]
    ring
  have hVh' : ∫ x in U, dot (q + g x) (p + f x) = volume.real U * dot p q :=
    (integral_congr_ae (Eventually.of_forall fun x => dot_comm_vec _ _)).trans hVh
  have k1 : Integrable (fun x => dot (q + g x) (p + f x)) (volume.restrict U) :=
    integrable_dot_of_memLp_two hhm hVm
  have k2 : Integrable (fun x => euclideanSq (p + f x)) (volume.restrict U) :=
    integrable_euclideanSq_of_memLp hVm
  have k3 : Integrable (fun x => dot (p + f x) (q + g x)) (volume.restrict U) :=
    integrable_dot_of_memLp_two hVm hhm
  have hsq : volume.real U * euclideanSq p ≤ ∫ x in U, euclideanSq (p + f x) := by
    have l1 : Integrable (fun _ : Vec d => euclideanSq p) (volume.restrict U) := integrable_const _
    have l2 : Integrable (fun x => 2 * dot p (f x)) (volume.restrict U) :=
      (integrable_dot_of_memLp_two (memLp_const p) hf).const_mul 2
    have l3 : Integrable (fun x => euclideanSq p + 2 * dot p (f x)) (volume.restrict U) :=
      l1.add l2
    have h := integral_mono l3 k2 (fun x => euclideanSq_add_ge p (f x))
    rw [integral_add l1 l2, integral_const_mul, hIpf, setIntegral_const, smul_eq_mul] at h
    linarith
  have hA : Integrable (fun x => linearRepresentative (a x) (p + f x) (q + g x))
      (volume.restrict U) := by
    have h1 := a.integrable_linearRepresentative_sub_dot hVm hhm
    have h2 := integrable_dot_of_memLp_two hhm hVm
    refine (h1.add h2).congr (Eventually.of_forall fun x => ?_)
    simp
  have hpt1 : ∀ x, dot (q + g x) (p + f x) ≤ linearRepresentative (a x) (p + f x) (q + g x) :=
    fun x => by
      have := a.linearRepresentative_sub_dot_nonneg x (p + f x) (q + g x)
      linarith
  have hP' : volume.real U * dot p q ≤
      ∫ x in U, linearRepresentative (a x) (p + f x) (q + g x) :=
    calc volume.real U * dot p q = ∫ x in U, dot (q + g x) (p + f x) := hVh'.symm
      _ ≤ _ := integral_mono k1 hA hpt1
  have hκ : 0 ≤ η / max Λ 1 := div_nonneg hη0.le (le_trans zero_le_one (le_max_right _ _))
  have hpt2 : ∀ x, dot (q + g x) (p + f x) + η / max Λ 1 *
      ((1 - η / 2) * euclideanSq (p + f x) - dot (p + f x) (q + g x)) ≤
        linearRepresentative (a x) (p + f x) (q + g x) :=
    fun x => a.le_linearRepresentative_of_pair x (p + f x) (q + g x) hη0
  have k4 : Integrable (fun x => (1 - η / 2) * euclideanSq (p + f x) - dot (p + f x) (q + g x))
      (volume.restrict U) := (k2.const_mul (1 - η / 2)).sub k3
  have k5 : Integrable (fun x => dot (q + g x) (p + f x) + η / max Λ 1 *
      ((1 - η / 2) * euclideanSq (p + f x) - dot (p + f x) (q + g x))) (volume.restrict U) :=
    k1.add (k4.const_mul (η / max Λ 1))
  have hR : ∫ x in U, (dot (q + g x) (p + f x) + η / max Λ 1 *
      ((1 - η / 2) * euclideanSq (p + f x) - dot (p + f x) (q + g x))) =
      volume.real U * dot p q + η / max Λ 1 *
        ((1 - η / 2) * (∫ x in U, euclideanSq (p + f x)) - volume.real U * dot p q) := by
    rw [integral_add k1 (k4.const_mul (η / max Λ 1)), integral_const_mul,
      integral_sub (k2.const_mul (1 - η / 2)) k3, integral_const_mul, hVh', hVh]
  have hL' := integral_mono k5 hA hpt2
  rw [hR] at hL'
  have hc : 0 ≤ η / max Λ 1 * (1 - η / 2) := mul_nonneg hκ (by linarith)
  have hmain : volume.real U * (dot p q + η / max Λ 1 * ((1 - η / 2) * euclideanSq p - dot p q)) ≤
      ∫ x in U, linearRepresentative (a x) (p + f x) (q + g x) := by
    have := mul_le_mul_of_nonneg_left hsq hc
    nlinarith [this, hL']
  have hvne : volume.real U ≠ 0 := hvol.ne'
  have hvinv : 0 ≤ (volume.real U)⁻¹ := inv_nonneg.2 hvol.le
  rw [setAverage_eq, smul_eq_mul]
  refine ⟨?_, ?_⟩
  · calc dot p q = (volume.real U)⁻¹ * (volume.real U * dot p q) := by
          rw [← mul_assoc, inv_mul_cancel₀ hvne, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hP' hvinv
  · calc dot p q + η / max Λ 1 * ((1 - η / 2) * euclideanSq p - dot p q)
        = (volume.real U)⁻¹ * (volume.real U *
            (dot p q + η / max Λ 1 * ((1 - η / 2) * euclideanSq p - dot p q))) := by
          rw [← mul_assoc, inv_mul_cancel₀ hvne, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hmain hvinv

/-- The average bounds for a domain `D` and an element of `(p, q) + L²_pot,0(D) × L²_sol,0(D)`. -/
theorem average_ge_of_domain (D : _root_.Homogenization.Book.Ch02.Domain d) {p q : Vec d}
    {V h : Vec d → Vec d} (hV : IsL2Pot0On (D : Set (Vec d)) (fun x => V x - p))
    (hh : IsL2Sol0On (D : Set (Vec d)) (fun x => h x - q)) {η : ℝ} (hη0 : 0 < η)
    (hη2 : η ≤ 2) :
    dot p q ≤ ⨍ x in (D : Set (Vec d)), linearRepresentative (a x) (V x) (h x) ∧
      dot p q + η / max Λ 1 * ((1 - η / 2) * euclideanSq p - dot p q) ≤
        ⨍ x in (D : Set (Vec d)), linearRepresentative (a x) (V x) (h x) := by
  have : IsFiniteMeasure (volume.restrict (D : Set (Vec d))) :=
    D.isDomain.isFiniteMeasure_restrict_volume
  have hvol : 0 < volume.real (D : Set (Vec d)) := by
    rw [measureReal_def]
    exact _root_.Homogenization.Internal.Ch02.BookCh02.domain_volume_pos D
  have horth : ∫ x in (D : Set (Vec d)), dot (V x - p) (h x - q) = 0 := by
    obtain ⟨u, hu⟩ := hV.2
    have h0 := hh.2 u.toH1Function
    calc ∫ x in (D : Set (Vec d)), dot (V x - p) (h x - q)
        = ∫ x in (D : Set (Vec d)),
            _root_.Homogenization.vecDot (h x - q) (u.toH1Function.grad x) := by
          refine integral_congr_ae ?_
          filter_upwards [hu] with x hx
          rw [hx]
          exact dot_comm_vec _ _
      _ = 0 := h0
  have := a.average_linearRepresentative_ge hvol hV.1 hh.1
    (fun i => integral_coord_eq_zero_of_isL2Pot0On D hV i)
    (fun i => integral_coord_eq_zero_of_isL2Sol0On D hh i) horth (p := p) (q := q) hη0 hη2
  have e1 : ∀ x, p + (V x - p) = V x := fun x => by abel
  have e2 : ∀ x, q + (h x - q) = h x := fun x => by abel
  simpa only [e1, e2] using this

/-- `μ(D, p, q)` is bounded below by every lower bound of the energies of the admissible pairs. -/
theorem le_doubleMu_of_forall (D : _root_.Homogenization.Book.Ch02.Domain d) (p q : Vec d)
    {c : ℝ} (hc : ∀ V h : Vec d → Vec d, IsL2Pot0On (D : Set (Vec d)) (fun x => V x - p) →
      IsL2Sol0On (D : Set (Vec d)) (fun x => h x - q) →
        c ≤ ⨍ x in (D : Set (Vec d)), linearRepresentative (a x) (V x) (h x)) :
    c ≤ a.doubleMu (D : Set (Vec d)) p q := by
  obtain ⟨X, hX⟩ := (_root_.Homogenization.Book.Ch02.doubledMuTheory D
    (a.toCGCoeffOn D)).minimizer_exists (p, q)
  unfold doubleMu
  refine le_csInf ⟨_, X.potential, X.flux, hX.1.1, hX.1.2, rfl⟩ ?_
  rintro E ⟨V, h, hV, hh, rfl⟩
  exact hc V h hV hh

/-- **`μ(D, p, q) ≥ p·q`.** -/
theorem doubleMu_ge_dot (D : _root_.Homogenization.Book.Ch02.Domain d) (p q : Vec d) :
    dot p q ≤ a.doubleMu (D : Set (Vec d)) p q :=
  a.le_doubleMu_of_forall D p q fun _ _ hV hh =>
    (a.average_ge_of_domain D hV hh one_pos (by norm_num)).1

/-- **The energy bound** `μ(D, p, q) ≥ p·q + (η / max(Λ, 1)) ((1 - η/2)|p|² - p·q)`, `0 < η ≤ 2`. -/
theorem doubleMu_ge_dot_add (D : _root_.Homogenization.Book.Ch02.Domain d) (p q : Vec d)
    {η : ℝ} (hη0 : 0 < η) (hη2 : η ≤ 2) :
    dot p q + η / max Λ 1 * ((1 - η / 2) * euclideanSq p - dot p q) ≤
      a.doubleMu (D : Set (Vec d)) p q :=
  a.le_doubleMu_of_forall D p q fun _ _ hV hh => (a.average_ge_of_domain D hV hh hη0 hη2).2

/-- `X·A(D)X ≥ 2 p·q` for `X = (p, q)`. -/
theorem two_mul_dot_le_coarseMatrix (D : _root_.Homogenization.Book.Ch02.Domain d)
    (p q : Vec d) :
    2 * dot p q ≤ blockVecDot (p, q) (blockMatVecMul (a.coarseMatrix D) (p, q)) := by
  have h := a.doubleMu_ge_dot D p q
  rw [a.doubleMu_eq_half_coarseMatrix D p q] at h
  linarith

/-- The energy bound for `X·A(D)X`. -/
theorem two_mul_dot_add_le_coarseMatrix (D : _root_.Homogenization.Book.Ch02.Domain d)
    (p q : Vec d) {η : ℝ} (hη0 : 0 < η) (hη2 : η ≤ 2) :
    2 * (dot p q + η / max Λ 1 * ((1 - η / 2) * euclideanSq p - dot p q)) ≤
      blockVecDot (p, q) (blockMatVecMul (a.coarseMatrix D) (p, q)) := by
  have h := a.doubleMu_ge_dot_add D p q hη0 hη2
  rw [a.doubleMu_eq_half_coarseMatrix D p q] at h
  linarith

/-- **`μ*(D, q*, p*) ≥ q*·p*`** (Step 1 of the printed proof): the solution `u ∈ p* + H¹₀(D)` of
`-∇·(a∇u) = 0` gives the admissible pair `(∇u, a∇u)` in (10.16), whose value is `q*·p*`. -/
theorem dot_le_doubleMuStar (D : _root_.Homogenization.Book.Ch02.Domain d) (qs ps : Vec d) :
    dot qs ps ≤ a.doubleMuStar D qs ps := by
  have hU : volume (D : Set (Vec d)) ≠ ⊤ := volume_ne_top_of_domain D
  have : IsFiniteMeasure (volume.restrict (D : Set (Vec d))) := isFiniteMeasure_restrict.mpr hU
  have hvol : 0 < volume.real (D : Set (Vec d)) := by
    rw [measureReal_def]
    exact _root_.Homogenization.Internal.Ch02.BookCh02.domain_volume_pos D
  obtain ⟨u, G, hw, hu, hsol⟩ := a.exists_affineDirichlet_solution D ps
  have hTm : MemLp (fun x => G x - ps) 2 (volume.restrict (D : Set (Vec d))) := hw.2.1
  have hT0 : IsL2Pot0On (D : Set (Vec d)) (fun x => G x - ps) := hw.isL2Pot0On
  have hgm : MemLp (fun x => (a x).mulVec (G x)) 2 (volume.restrict (D : Set (Vec d))) :=
    a.memLp_mulVec hu.2.1
  have hgsol : IsL2SolOn (D : Set (Vec d)) (fun x => (a x).mulVec (G x)) := by
    refine isL2SolOn_of_forall hU hgm fun w Gw hw' => ?_
    have h : ∫ x in (D : Set (Vec d)), dot (Gw x) ((a x).mulVec (G x)) = 0 := hsol w Gw hw'
    exact (integral_congr_ae (Eventually.of_forall fun x => dot_comm_vec _ _)).trans h
  have hqT : ∫ x in (D : Set (Vec d)), dot qs (G x - ps) = 0 :=
    integral_dot_const_eq_zero qs hTm fun i => integral_coord_eq_zero_of_isL2Pot0On D hT0 i
  have hgT : ∫ x in (D : Set (Vec d)), dot ((a x).mulVec (G x)) (G x - ps) = 0 :=
    setIntegral_dot_eq_zero_of_isL2SolOn hgsol hw
  have i1 : Integrable (fun _ : Vec d => dot qs ps) (volume.restrict (D : Set (Vec d))) :=
    integrable_const _
  have i2 : Integrable (fun x => dot qs (G x - ps)) (volume.restrict (D : Set (Vec d))) :=
    integrable_dot_of_memLp_two (memLp_const qs) hTm
  have i3 : Integrable (fun x => dot ((a x).mulVec (G x)) (G x - ps))
      (volume.restrict (D : Set (Vec d))) := integrable_dot_of_memLp_two hgm hTm
  have hpt : ∀ x, dot qs (G x) + dot ps ((a x).mulVec (G x)) -
      linearRepresentative (a x) (G x) ((a x).mulVec (G x)) =
        dot qs ps + dot qs (G x - ps) - dot ((a x).mulVec (G x)) (G x - ps) := fun x => by
    have h1 := a.linearRepresentative_mulVec_sub_dot x (G x)
    have h2 := dot_sub_right_vec qs (G x) ps
    have h3 := dot_sub_right_vec ((a x).mulVec (G x)) (G x) ps
    have h4 := dot_comm_vec ps ((a x).mulVec (G x))
    linarith
  have hint : ∫ x in (D : Set (Vec d)), (dot qs (G x) + dot ps ((a x).mulVec (G x)) -
      linearRepresentative (a x) (G x) ((a x).mulVec (G x))) =
        volume.real (D : Set (Vec d)) * dot qs ps := by
    have hc : ∫ x in (D : Set (Vec d)), (dot qs (G x) + dot ps ((a x).mulVec (G x)) -
        linearRepresentative (a x) (G x) ((a x).mulVec (G x))) =
          ∫ x in (D : Set (Vec d)),
            (dot qs ps + dot qs (G x - ps) - dot ((a x).mulVec (G x)) (G x - ps)) :=
      integral_congr_ae (Eventually.of_forall hpt)
    have j : Integrable (fun x => dot qs ps + dot qs (G x - ps))
        (volume.restrict (D : Set (Vec d))) := i1.add i2
    rw [hc, integral_sub j i3, integral_add i1 i2, hqT, hgT, setIntegral_const,
      smul_eq_mul]
    ring
  have havg : ⨍ x in (D : Set (Vec d)), (dot qs (G x) + dot ps ((a x).mulVec (G x)) -
      linearRepresentative (a x) (G x) ((a x).mulVec (G x))) = dot qs ps := by
    rw [setAverage_eq, smul_eq_mul, hint, ← mul_assoc, inv_mul_cancel₀ hvol.ne', one_mul]
  have hbdd : BddAbove {E : ℝ | ∃ V g : Vec d → Vec d, IsL2PotOn (D : Set (Vec d)) V ∧
      IsL2SolOn (D : Set (Vec d)) g ∧ E = ⨍ x in (D : Set (Vec d)),
        (dot qs (V x) + dot ps (g x) - linearRepresentative (a x) (V x) (g x))} := by
    obtain ⟨S₁, S₂, hmax⟩ := a.exists_isResponseMaximizer D 0 0 qs ps
    refine ⟨a.responseValue D 0 0 qs ps S₁ S₂, ?_⟩
    rintro _ ⟨V, g, hV, hg, rfl⟩
    obtain ⟨T₁, T₂, hT₁, hT₂, hS⟩ := a.exists_isResponseField_add D V g hV hg
    exact (a.average_le_responseValue D qs ps hT₁ hT₂ hS).trans (hmax.2 _ _ hS)
  exact le_csSup hbdd ⟨G, fun x => (a x).mulVec (G x), hu.isL2PotOn, hgsol, havg.symm⟩

/-- **(10.60) for one field**: `X*·A*(D)⁻¹X* ≥ 2 q*·p*`, from `μ*(D, q*, p*) ≥ q*·p*` and
`μ*(D, q*, p*) = ½ X*·A*(D)⁻¹X*`. -/
theorem two_mul_dot_le_coarseStarInv (D : _root_.Homogenization.Book.Ch02.Domain d)
    (Y : BlockVec d) :
    2 * dot Y.1 Y.2 ≤ blockVecDot Y (blockMatVecMul (a.coarseStarInv D) Y) := by
  obtain ⟨y1, y2⟩ := Y
  show 2 * dot y1 y2 ≤ blockVecDot (y1, y2) (blockMatVecMul (a.coarseStarInv D) (y1, y2))
  have h := a.dot_le_doubleMuStar D y1 y2
  rw [a.doubleMuStar_eq_half_coarseStarInv D y1 y2] at h
  linarith

end GeneralCoefficientField

/-! ## The expected matrices and `Ā` -/

section Expected

variable {P : Measure (GeneralCoefficientField d Λ)}

theorem expectedCoarseMatrix_two_mul_dot_le [IsProbabilityMeasure P] (n : ℕ) (p q : Vec d) :
    2 * dot p q ≤ blockVecDot (p, q) (blockMatVecMul (expectedCoarseMatrix P n) (p, q)) :=
  (blockVecDot_expectedBlockMat_mem_Icc (P := P)
    (M := fun a : GeneralCoefficientField d Λ => a.coarseMatrix (triadicCubeDomain d n))
    (integrable_blockMatEntry_coarseMatrix _) (p, q) (c := 2 * dot p q)
    (C := blockBoundConst Λ * blockVecDot (p, q) (p, q))
    fun a => ⟨a.two_mul_dot_le_coarseMatrix _ p q, (a.coarseMatrix_quad_bounds _ (p, q)).2⟩).1

theorem expectedCoarseMatrix_two_mul_dot_add_le [IsProbabilityMeasure P] (n : ℕ) (p q : Vec d)
    {η : ℝ} (hη0 : 0 < η) (hη2 : η ≤ 2) :
    2 * (dot p q + η / max Λ 1 * ((1 - η / 2) * euclideanSq p - dot p q)) ≤
      blockVecDot (p, q) (blockMatVecMul (expectedCoarseMatrix P n) (p, q)) :=
  (blockVecDot_expectedBlockMat_mem_Icc (P := P)
    (M := fun a : GeneralCoefficientField d Λ => a.coarseMatrix (triadicCubeDomain d n))
    (integrable_blockMatEntry_coarseMatrix _) (p, q)
    (c := 2 * (dot p q + η / max Λ 1 * ((1 - η / 2) * euclideanSq p - dot p q)))
    (C := blockBoundConst Λ * blockVecDot (p, q) (p, q))
    fun a => ⟨a.two_mul_dot_add_le_coarseMatrix _ p q hη0 hη2,
      (a.coarseMatrix_quad_bounds _ (p, q)).2⟩).1

/-- **(10.60)**: `X*·E[A*(□_n)⁻¹]X* ≥ 2 q*·p*`. -/
theorem expectedCoarseStarInv_two_mul_dot_le [IsProbabilityMeasure P] (n : ℕ) (Y : BlockVec d) :
    2 * dot Y.1 Y.2 ≤ blockVecDot Y (blockMatVecMul (expectedCoarseStarInv P n) Y) :=
  (blockVecDot_expectedBlockMat_mem_Icc (P := P)
    (M := fun a : GeneralCoefficientField d Λ => a.coarseStarInv (triadicCubeDomain d n))
    (integrable_blockMatEntry_coarseStarInv _) Y (c := 2 * dot Y.1 Y.2)
    (C := blockBoundConst Λ * blockVecDot Y Y)
    fun a => ⟨a.two_mul_dot_le_coarseStarInv _ Y, (a.coarseStarInv_quad_bounds _ Y).2⟩).1

/-- **(10.57)** for `Ā`: `X·ĀX ≥ 2 p·q`. -/
theorem effective_two_mul_dot_le (hP : GeneralLawHypotheses P) (X : BlockVec d) :
    2 * dot X.1 X.2 ≤ blockVecDot X (blockMatVecMul (effectiveBlockMatrix P) X) := by
  have : IsProbabilityMeasure P := hP.1
  obtain ⟨p, q⟩ := X
  exact ge_of_tendsto (effective_quad_tendsto hP (p, q))
    (Eventually.of_forall fun n => expectedCoarseMatrix_two_mul_dot_le n p q)

/-- The energy bound for `Ā`. -/
theorem effective_two_mul_dot_add_le (hP : GeneralLawHypotheses P) (p q : Vec d) {η : ℝ}
    (hη0 : 0 < η) (hη2 : η ≤ 2) :
    2 * (dot p q + η / max Λ 1 * ((1 - η / 2) * euclideanSq p - dot p q)) ≤
      blockVecDot (p, q) (blockMatVecMul (effectiveBlockMatrix P) (p, q)) := by
  have : IsProbabilityMeasure P := hP.1
  exact ge_of_tendsto (effective_quad_tendsto hP (p, q))
    (Eventually.of_forall fun n => expectedCoarseMatrix_two_mul_dot_add_le n p q hη0 hη2)

theorem tendsto_rpow_decay {α : ℝ} (hα : 0 < α) :
    Tendsto (fun n : ℕ => (3 : ℝ) ^ (-((n : ℝ) * α))) atTop (𝓝 0) := by
  have h : (fun n : ℕ => (3 : ℝ) ^ (-((n : ℝ) * α))) = fun n : ℕ => ((3 : ℝ) ^ (-α)) ^ n := by
    funext n
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    congr 1
    ring
  rw [h]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg (by norm_num) _)
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))

/-- The mean of the positive part: if `|f - J| - c ≤ O_1(θ)` then `|E f - J| ≤ c + 2θ`. -/
theorem abs_integral_sub_le_of_osBound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} {J c θ : ℝ} (hf : Integrable f μ)
    (h : OsBound μ (fun ω => |f ω - J| - c) 1 θ) :
    |∫ ω, f ω ∂μ - J| ≤ c + 2 * θ := by
  have hg : OsBound μ (fun ω => max (|f ω - J| - c) 0) 1 θ := by
    obtain ⟨hm, h1, hθ, hint⟩ := h
    refine ⟨hm.max measurable_const, h1, hθ, ?_⟩
    simpa only [max_assoc, max_self] using hint
  obtain ⟨hgi, hgI⟩ := hg.integrable_and_integral_le le_rfl fun ω => le_max_right _ _
  have e : ∫ ω, (f ω - J) ∂μ = ∫ ω, f ω ∂μ - J := by
    rw [integral_sub hf (integrable_const J), integral_const]
    simp only [probReal_univ, one_smul]
  have h1 : |∫ ω, f ω ∂μ - J| ≤ ∫ ω, |f ω - J| ∂μ := by
    have := norm_integral_le_integral_norm (μ := μ) (fun ω => f ω - J)
    rw [e] at this
    simpa only [Real.norm_eq_abs] using this
  have h2 : ∫ ω, |f ω - J| ∂μ ≤ ∫ ω, (c + max (|f ω - J| - c) 0) ∂μ :=
    integral_mono (hf.sub (integrable_const J)).abs ((integrable_const c).add hgi) fun ω => by
      have := le_max_left (|f ω - J| - c) 0
      linarith
  rw [integral_add (integrable_const c) hgi, integral_const] at h2
  simp only [probReal_univ, one_smul] at h2
  linarith

/-- **`E J(□_n, 0, Y) → J(0, Y)`**, from Theorem 10.11 with `X = 0`, `s = d / 2`: the difference has
mean at most `C 3^{-nα(d-s)} + 2 C 3^{-ns}`. -/
theorem tendsto_integral_blockJ_zero_left (h10 : theorem_10_11_statement d Λ) (hd : 0 < d)
    (hP : GeneralLawHypotheses P) {Y : BlockVec d} (hY : Y ∈ blockUnitBall d) :
    Tendsto (fun n : ℕ => ∫ a, a.blockJ (triadicCube d n) 0 Y ∂P) atTop
      (𝓝 (effectiveBlockJ P 0 Y)) := by
  have : IsProbabilityMeasure P := hP.1
  obtain ⟨α, hα, -, hall⟩ := h10
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
  obtain ⟨C, hC, hmain⟩ := hall ((d : ℝ) / 2) (half_pos hd') (half_lt_self hd')
  have h0 : (0 : BlockVec d) ∈ blockUnitBall d :=
    mem_blockUnitBall_iff.2 (by rw [blockVecDot_zero_left]; exact one_pos)
  have hbound : ∀ n : ℕ, ‖(∫ a, a.blockJ (triadicCube d n) 0 Y ∂P) - effectiveBlockJ P 0 Y‖ ≤
      C * (3 : ℝ) ^ (-((n : ℝ) * α * ((d : ℝ) - (d : ℝ) / 2))) +
        2 * (C * (3 : ℝ) ^ (-((n : ℝ) * ((d : ℝ) / 2)))) := fun n => by
    rw [Real.norm_eq_abs]
    exact abs_integral_sub_le_of_osBound (integrable_blockJ (triadicCubeDomain d n) 0 Y)
      (hmain P hP n 0 h0 Y hY)
  have hη : 0 < α * ((d : ℝ) - (d : ℝ) / 2) := mul_pos hα (by linarith)
  have hlim : Tendsto (fun n : ℕ => C * (3 : ℝ) ^ (-((n : ℝ) * α * ((d : ℝ) - (d : ℝ) / 2))) +
      2 * (C * (3 : ℝ) ^ (-((n : ℝ) * ((d : ℝ) / 2))))) atTop (𝓝 0) := by
    have h1 : ∀ n : ℕ, (3 : ℝ) ^ (-((n : ℝ) * α * ((d : ℝ) - (d : ℝ) / 2))) =
        (3 : ℝ) ^ (-((n : ℝ) * (α * ((d : ℝ) - (d : ℝ) / 2)))) := fun n => by rw [mul_assoc]
    simp only [h1]
    have a1 := (tendsto_rpow_decay hη).const_mul C
    have a2 := ((tendsto_rpow_decay (half_pos hd')).const_mul C).const_mul 2
    have := a1.add a2
    rwa [mul_zero, mul_zero, add_zero] at this
  exact tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm hbound hlim)

/-- **`X*·E[A*(□_n)⁻¹]X* → X*·Ā⁻¹X*` on the unit ball**: `2 E J(□_n, 0, X*) = X*·E[A*(□_n)⁻¹]X*` and
`2 J(0, X*) = X*·Ā⁻¹X*`. -/
theorem tendsto_quad_expectedCoarseStarInv (h10 : theorem_10_11_statement d Λ)
    (hP : GeneralLawHypotheses P) {Y : BlockVec d} (hY : Y ∈ blockUnitBall d) :
    Tendsto (fun n : ℕ => blockVecDot Y (blockMatVecMul (expectedCoarseStarInv P n) Y)) atTop
      (𝓝 (blockVecDot Y (blockMatVecMul (blockMatInv (effectiveBlockMatrix P)) Y))) := by
  have : IsProbabilityMeasure P := hP.1
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · obtain rfl : Y = 0 := Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
    simp only [blockVecDot_zero_left]
    exact tendsto_const_nhds
  · have h := (tendsto_integral_blockJ_zero_left h10 hd hP hY).const_mul 2
    have e : ∀ n : ℕ, 2 * ∫ a, a.blockJ (triadicCube d n) 0 Y ∂P =
        blockVecDot Y (blockMatVecMul (expectedCoarseStarInv P n) Y) := fun n => by
      rw [integral_blockJ_triadicCube_zero_left]
      ring
    have e2 : 2 * effectiveBlockJ P 0 Y =
        blockVecDot Y (blockMatVecMul (blockMatInv (effectiveBlockMatrix P)) Y) := by
      unfold effectiveBlockJ
      simp only [blockVecDot_zero_left]
      ring
    simpa only [e, e2] using h

/-- **(10.60) for `Ā`, on the unit ball**: `2 q*·p* ≤ X*·Ā⁻¹X*`, the limit of the bound for
`E[A*(□_n)⁻¹]`. -/
theorem effective_inv_two_mul_dot_le_of_mem_ball (h10 : theorem_10_11_statement d Λ)
    (hP : GeneralLawHypotheses P) {Y : BlockVec d} (hY : Y ∈ blockUnitBall d) :
    2 * dot Y.1 Y.2 ≤ blockVecDot Y (blockMatVecMul (blockMatInv (effectiveBlockMatrix P)) Y) := by
  have : IsProbabilityMeasure P := hP.1
  exact ge_of_tendsto (tendsto_quad_expectedCoarseStarInv h10 hP hY)
    (Eventually.of_forall fun n => expectedCoarseStarInv_two_mul_dot_le n Y)

/-- **(10.60) for `Ā`**: `2 q*·p* ≤ X*·Ā⁻¹X*` for every `X*`, by scaling into `B₁`. -/
theorem effective_inv_two_mul_dot_le (h10 : theorem_10_11_statement d Λ)
    (hP : GeneralLawHypotheses P) (Y : BlockVec d) :
    2 * dot Y.1 Y.2 ≤ blockVecDot Y (blockMatVecMul (blockMatInv (effectiveBlockMatrix P)) Y) := by
  have hs0 : 0 ≤ blockVecDot Y Y := blockVecDot_nonneg Y
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (blockVecDot Y Y + 1)⁻¹ := ⟨_, rfl⟩
  have h1 : 0 < blockVecDot Y Y + 1 := by linarith
  have ht0 : 0 < t := by
    rw [ht]
    exact inv_pos.2 h1
  have htY : t • Y ∈ blockUnitBall d := by
    rw [mem_blockUnitBall_iff, blockNormSq_smul, ht, inv_pow, inv_mul_lt_iff₀ (by positivity)]
    nlinarith
  have h := effective_inv_two_mul_dot_le_of_mem_ball h10 hP htY
  rw [Prod.smul_fst, Prod.smul_snd, dot_smul_smul_vec, blockMatVecMul_smul, blockVecDot_smul_left,
    blockVecDot_smul_right] at h
  refine le_of_mul_le_mul_left (a := t ^ 2) ?_ (pow_pos ht0 2)
  nlinarith [h]

/-- `Ā` is invertible. -/
theorem isUnit_det_effective (hP : GeneralLawHypotheses P) :
    IsUnit (toFullBlockMat (effectiveBlockMatrix P)).det := by
  obtain ⟨K, hK1, hKP⟩ := effectiveBlockMatrix_holds d Λ
  obtain ⟨-, hsym, hbd⟩ := hKP P hP
  exact (blockMatInv_quad_bounds_of_inv_le hsym hK1 fun X => by
    rw [blockVecDot_self_eq_euclideanSq]
    exact hbd X).1

/-- **(10.58), dual form**: `2 (ĀX)₁·(ĀX)₂ ≤ X·ĀX`, which is (10.60) at `X* = ĀX`
(`X*·Ā⁻¹X* = ĀX·X`). -/
theorem effective_dual_le (h10 : theorem_10_11_statement d Λ)
    (hP : GeneralLawHypotheses P) (X : BlockVec d) :
    2 * dot (blockMatVecMul (effectiveBlockMatrix P) X).1
        (blockMatVecMul (effectiveBlockMatrix P) X).2 ≤
      blockVecDot X (blockMatVecMul (effectiveBlockMatrix P) X) := by
  have h := effective_inv_two_mul_dot_le h10 hP (blockMatVecMul (effectiveBlockMatrix P) X)
  rw [blockMatVecMul_blockMatVecMul_blockMatInv (isUnit_det_effective hP) X,
    _root_.Homogenization.blockVecDot_comm] at h
  exact h

end Expected

/-! ## Linear algebra on `Ā` -/

theorem blockQuad_zero_left_ge {A : BlockMat d} {K : ℝ}
    (hlow : ∀ X : BlockVec d, K⁻¹ * blockVecDot X X ≤ blockVecDot X (blockMatVecMul A X))
    (v : Vec d) :
    K⁻¹ * euclideanSq v ≤ blockVecDot ((0 : Vec d), v) (blockMatVecMul A (0, v)) := by
  have e : blockVecDot ((0 : Vec d), v) (0, v) = euclideanSq v := by
    rw [blockVecDot_self_eq_euclideanSq]
    simp [euclideanSq, dot]
  have h := hlow (0, v)
  rwa [e] at h

/-- **Step 2 of the proof of Lemma 10.17**: a symmetric block matrix with `K⁻¹|X|² ≤ X·AX`,
`2 p·q ≤ X·AX` and `2 (AX)₁·(AX)₂ ≤ X·AX` satisfies
`X·AX - 2 p·q = (0, q - a p)·A (0, q - a p)` for `a = A₂₂⁻¹ (1 - A₂₁)`. -/
theorem exists_matrix_of_blockQuad {A : BlockMat d} (hA : IsSymmetricBlockMat A) {K : ℝ}
    (hK : 0 < K)
    (hlow : ∀ X : BlockVec d, K⁻¹ * blockVecDot X X ≤ blockVecDot X (blockMatVecMul A X))
    (hP : ∀ X : BlockVec d, 2 * dot X.1 X.2 ≤ blockVecDot X (blockMatVecMul A X))
    (hD : ∀ X : BlockVec d, 2 * dot (blockMatVecMul A X).1 (blockMatVecMul A X).2 ≤
      blockVecDot X (blockMatVecMul A X)) :
    ∃ a : Mat d, ∀ p q : Vec d, blockVecDot (p, q) (blockMatVecMul A (p, q)) - 2 * dot p q =
      blockVecDot (0, q - a.mulVec p) (blockMatVecMul A (0, q - a.mulVec p)) := by
  have hT : IsUnit A.lowerRight.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨v, hv, hTv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have h1 := blockQuad_zero_left_ge hlow v
    have h2 : blockVecDot ((0 : Vec d), v) (blockMatVecMul A (0, v)) = 0 := by
      have h3 : (blockMatVecMul A ((0 : Vec d), v)).2 = 0 := by
        show _root_.Homogenization.matVecMul A.lowerLeft 0 + A.lowerRight.mulVec v = 0
        rw [_root_.Homogenization.matVecMul_zero, hTv, add_zero]
      show _root_.Homogenization.vecDot 0 (blockMatVecMul A (0, v)).1 +
        _root_.Homogenization.vecDot v (blockMatVecMul A (0, v)).2 = 0
      rw [h3, _root_.Homogenization.vecDot_zero_left, _root_.Homogenization.vecDot_zero_right,
        add_zero]
    rw [h2] at h1
    have h5 : 0 < K⁻¹ * euclideanSq v := mul_pos (inv_pos.2 hK) (euclideanSq_pos_of_ne_zero hv)
    linarith
  obtain ⟨a, ha⟩ : ∃ a : Mat d, a = A.lowerRight⁻¹ * (1 - A.lowerLeft) := ⟨_, rfl⟩
  refine ⟨a, fun p q => ?_⟩
  have hq0 : A.lowerRight.mulVec (a.mulVec p) = p - A.lowerLeft.mulVec p := by
    rw [ha, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hT,
      Matrix.one_mul, Matrix.sub_mulVec, Matrix.one_mulVec]
  have hY2 : (blockMatVecMul A (p, a.mulVec p)).2 = p := by
    show A.lowerLeft.mulVec p + A.lowerRight.mulVec (a.mulVec p) = p
    rw [hq0]
    abel
  generalize a.mulVec p = q0 at hY2 ⊢
  have hQ0 : blockVecDot (p, q0) (blockMatVecMul A (p, q0)) =
      dot p (blockMatVecMul A (p, q0)).1 + dot q0 p := by
    have : blockVecDot (p, q0) (blockMatVecMul A (p, q0)) =
        dot p (blockMatVecMul A (p, q0)).1 + dot q0 (blockMatVecMul A (p, q0)).2 := rfl
    rw [this, hY2]
  have hP0 : 2 * dot p q0 ≤ blockVecDot (p, q0) (blockMatVecMul A (p, q0)) := hP (p, q0)
  have hD0 : 2 * dot (blockMatVecMul A (p, q0)).1 p ≤
      blockVecDot (p, q0) (blockMatVecMul A (p, q0)) := by
    have h := hD (p, q0)
    rwa [hY2] at h
  have hc1 := dot_comm_vec q0 p
  have hc2 := dot_comm_vec (blockMatVecMul A (p, q0)).1 p
  have hd1 : dot p (blockMatVecMul A (p, q0)).1 = dot p q0 := by
    rw [hQ0] at hP0 hD0
    linarith
  have hsplit : ((p, q) : BlockVec d) = (p, q0) + ((0 : Vec d), q - q0) :=
    Prod.ext (by simp) (by simp)
  have hsym := _root_.Homogenization.blockVecDot_blockMatVecMul_comm_of_isSymmetricBlockMat hA
    (p, q0) ((0 : Vec d), q - q0)
  have hexp : blockVecDot (p, q) (blockMatVecMul A (p, q)) =
      blockVecDot (p, q0) (blockMatVecMul A (p, q0)) +
        2 * blockVecDot ((0 : Vec d), q - q0) (blockMatVecMul A (p, q0)) +
          blockVecDot ((0 : Vec d), q - q0) (blockMatVecMul A ((0 : Vec d), q - q0)) := by
    rw [hsplit, blockMatVecMul_add, blockVecDot_add_left, blockVecDot_add_right,
      blockVecDot_add_right, hsym]
    ring
  have hWY : blockVecDot ((0 : Vec d), q - q0) (blockMatVecMul A (p, q0)) = dot (q - q0) p := by
    have : blockVecDot ((0 : Vec d), q - q0) (blockMatVecMul A (p, q0)) =
        dot 0 (blockMatVecMul A (p, q0)).1 + dot (q - q0) (blockMatVecMul A (p, q0)).2 := rfl
    rw [this, hY2, dot_zero_left_vec, zero_add]
  have hdot : dot (q - q0) p = dot p q - dot p q0 := by
    rw [dot_comm_vec (q - q0) p, dot_sub_right_vec]
  linarith [hexp, hQ0, hd1, hc1, hWY, hdot]

/-- The quadratic form of a symmetric nonnegative block matrix is convex. -/
theorem convexOn_blockQuad {A : BlockMat d} (hA : IsSymmetricBlockMat A)
    (hpos : ∀ X : BlockVec d, 0 ≤ blockVecDot X (blockMatVecMul A X)) :
    ConvexOn ℝ Set.univ
      (fun z : BlockVec d => (1 / 2 : ℝ) * blockVecDot z (blockMatVecMul A z)) := by
  refine ⟨convex_univ, fun x _ y _ s t hs ht hst => ?_⟩
  have hxy := _root_.Homogenization.blockVecDot_blockMatVecMul_comm_of_isSymmetricBlockMat hA x y
  have h := hpos (x - y)
  rw [blockMatVecMul_sub_blockVec, blockVecDot_sub_left_blockVec, blockVecDot_sub_right,
    blockVecDot_sub_right] at h
  simp only [blockMatVecMul_add, blockMatVecMul_smul, blockVecDot_add_left, blockVecDot_add_right,
    blockVecDot_smul_left, blockVecDot_smul_right, smul_eq_mul]
  obtain rfl : t = 1 - s := by linarith
  nlinarith [mul_nonneg (mul_nonneg hs ht) h, hxy]

/-! ## Lemma 10.17 -/

/-- Departure from the printed proof (erratum E-10.17): the printed step "The bounds (10.55) follow from (10.48)"
(p. 411), with (10.55) read as `|ξ|² ⩽ ξ·aξ` and `|aξ| ⩽ Λ|ξ|` (p. 410), fails: (10.48),
`C⁻¹I ⩽ Ā ⩽ CI` with `C(d, Λ)`, gives neither bound. For `a = sI` (`s > 0`) the representative is
`Ā = diag(sI, s⁻¹I)`, which satisfies (10.48) with `C = max(s, s⁻¹)`; for `s < 1` it has
`ξ·aξ = s|ξ|² < |ξ|²`, and for `s > Λ` it has `|aξ| > Λ|ξ|`. Replacement:
* upper bound: printed `Λ`, proved `C(d, Λ)`: `|aξ| ⩽ 2K|ξ|` from (10.48), the printed step, with the
  constant `C(d, Λ)` of the statement (p. 410);
* lower bound: the printed constant `1`, by the energy form of (10.10),
  `μ(□_n, p, q) ⩾ p·q + (η / max(Λ, 1)) ((1 − η/2)|p|² − p·q)` for `0 < η ⩽ 2`
  (`doubleMu_ge_dot_add`), passed to `Ā` by (10.47) (`effective_two_mul_dot_add_le`), then
  `q = aξ` and `η → 0`.
The bound `|aξ| ⩽ Λ|ξ|` is not attempted: for the two-phase laminate in `d = 2` with phases
`I ± tJ` (`J` the rotation by `π/2`) in equal proportion, `Λ = (1 + t²)^{1/2}` and the laminate
formula gives `ā = diag(1, 1 + t²)`, so `|āe₂| = Λ² > Λ|e₂|` for `t ≠ 0`. That laminate has no unit
range of dependence in the transverse direction, so it is outside the hypotheses here, but nothing
in the book proves the bound with `Λ` (the general bound for nonsymmetric fields is `Λ²|ξ|`).

**Lemma 10.17**: the effective matrix `Ā` is a variational representative of a matrix `a`,
(10.55)-(10.56). -/
theorem lemma_10_17_holds (d : ℕ) (Λ : ℝ) : lemma_10_17_statement d Λ := by
  obtain ⟨K, hK1, hKP⟩ := effectiveBlockMatrix_holds d Λ
  have h10 : theorem_10_11_statement d Λ := theorem_10_11 d Λ
  have hK0 : 0 < K := lt_of_lt_of_le one_pos hK1
  refine ⟨2 * K, by positivity, fun P hP => ?_⟩
  obtain ⟨-, hsym, hbd⟩ := hKP P hP
  have hlow : ∀ X : BlockVec d, K⁻¹ * blockVecDot X X ≤
      blockVecDot X (blockMatVecMul (effectiveBlockMatrix P) X) := fun X => by
    rw [blockVecDot_self_eq_euclideanSq]
    exact (hbd X).1
  have hpos : ∀ X : BlockVec d, 0 ≤ blockVecDot X (blockMatVecMul (effectiveBlockMatrix P) X) :=
    fun X => (mul_nonneg (inv_nonneg.2 hK0.le) (blockVecDot_nonneg X)).trans (hlow X)
  obtain ⟨a, ha⟩ := exists_matrix_of_blockQuad hsym hK0 hlow (effective_two_mul_dot_le hP)
    (effective_dual_le h10 hP)
  have hQ0 : ∀ ξ : Vec d, blockVecDot (ξ, a.mulVec ξ)
      (blockMatVecMul (effectiveBlockMatrix P) (ξ, a.mulVec ξ)) = 2 * dot ξ (a.mulVec ξ) :=
    fun ξ => by
      have h := ha ξ (a.mulVec ξ)
      rw [sub_self] at h
      have h0 : blockVecDot ((0 : Vec d), (0 : Vec d))
          (blockMatVecMul (effectiveBlockMatrix P) (0, 0)) = 0 := blockVecDot_zero_left _
      rw [h0] at h
      linarith
  refine ⟨a, fun ξ => ?_, fun ξ => ?_, ?_⟩
  · -- the lower bound `|ξ|² ≤ ξ·aξ`, by the energy bound
    by_contra hlt
    replace hlt := not_le.1 hlt
    obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = euclideanSq ξ - dot ξ (a.mulVec ξ) := ⟨_, rfl⟩
    have hε0 : 0 < ε := by
      rw [hε]
      linarith
    have hs0 := euclideanSq_nonneg ξ
    obtain ⟨η, hη⟩ : ∃ η : ℝ, η = min 1 (ε / (euclideanSq ξ + 1)) := ⟨_, rfl⟩
    have hη0 : 0 < η := by
      rw [hη]
      exact lt_min one_pos (div_pos hε0 (by linarith))
    have hη2 : η ≤ 2 := by
      rw [hη]
      exact (min_le_left _ _).trans (by norm_num)
    have hη3 : η * (euclideanSq ξ + 1) ≤ ε := by
      have h1 : η ≤ ε / (euclideanSq ξ + 1) := by
        rw [hη]
        exact min_le_right _ _
      rwa [le_div_iff₀ (by linarith)] at h1
    have hL := effective_two_mul_dot_add_le hP ξ (a.mulVec ξ) hη0 hη2
    rw [hQ0 ξ] at hL
    have hκ : 0 < η / max Λ 1 := div_pos hη0 (lt_of_lt_of_le one_pos (le_max_right _ _))
    have hpos' : 0 < (1 - η / 2) * euclideanSq ξ - dot ξ (a.mulVec ξ) := by
      nlinarith [hη3, hη0, hε0]
    have := mul_pos hκ hpos'
    linarith
  · -- the upper bound `|aξ| ≤ 2K|ξ|`
    have h1 := hlow (ξ, a.mulVec ξ)
    rw [blockVecDot_self_eq_euclideanSq, hQ0 ξ] at h1
    dsimp only at h1
    have hcs := dot_le_euclideanNorm_mul ξ (a.mulVec ξ)
    have hu := euclideanNorm_mul_self ξ
    have hw := euclideanNorm_mul_self (a.mulVec ξ)
    have hu0 := euclideanNorm_nonneg ξ
    have hw0 := euclideanNorm_nonneg (a.mulVec ξ)
    have h2 : euclideanSq ξ + euclideanSq (a.mulVec ξ) ≤ K * (2 * dot ξ (a.mulVec ξ)) := by
      have := mul_le_mul_of_nonneg_left h1 hK0.le
      rwa [← mul_assoc, mul_inv_cancel₀ hK0.ne', one_mul] at this
    by_contra hcon
    replace hcon := not_le.1 hcon
    have hwpos : 0 < euclideanNorm (a.mulVec ξ) :=
      lt_of_le_of_lt (mul_nonneg (mul_nonneg (by norm_num) hK0.le) hu0) hcon
    have h3 := mul_le_mul_of_nonneg_left hcs hK0.le
    nlinarith [mul_pos hwpos (sub_pos.2 hcon), mul_self_nonneg (euclideanNorm ξ)]
  · -- the variational representative
    refine ⟨?_, fun p q => ?_, fun p q => ?_⟩
    · exact convexOn_blockQuad hsym hpos
    · show dot p q ≤ (1 / 2 : ℝ) *
        blockVecDot (p, q) (blockMatVecMul (effectiveBlockMatrix P) (p, q))
      have h := ha p q
      have h2 := hpos (0, q - a.mulVec p)
      linarith
    · show (1 / 2 : ℝ) * blockVecDot (p, q) (blockMatVecMul (effectiveBlockMatrix P) (p, q)) =
        dot p q ↔ q = a.mulVec p
      constructor
      · intro h
        have h1 := ha p q
        have h2 := blockQuad_zero_left_ge hlow (q - a.mulVec p)
        have h3 : euclideanSq (q - a.mulVec p) ≤ 0 := by
          have h5 : K⁻¹ * euclideanSq (q - a.mulVec p) ≤ 0 := by linarith
          have h4 := mul_le_mul_of_nonneg_left h5 hK0.le
          rwa [← mul_assoc, mul_inv_cancel₀ hK0.ne', one_mul, mul_zero] at h4
        by_contra hne
        exact absurd (euclideanSq_pos_of_ne_zero (sub_ne_zero.2 hne)) (not_lt.2 h3)
      · rintro rfl
        rw [hQ0 p]
        ring

end QSH
