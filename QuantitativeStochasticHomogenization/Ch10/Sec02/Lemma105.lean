import QuantitativeStochasticHomogenization.Ch10.Sec02.Lemma109
import QuantitativeStochasticHomogenization.Ch01.Sec02.DirichletMinimizer
import QuantitativeStochasticHomogenization.Ch01.Sec02.DirichletMinimizerExt
import QuantitativeStochasticHomogenization.Ch02.Sec01.DefectTrials
import QuantitativeStochasticHomogenization.Ch02.Sec01.Lemma22
import QuantitativeStochasticHomogenization.Ch10.Sec02.Lemma105Neumann
import QuantitativeStochasticHomogenization.Ch10.Sec02.Lemma105Dirichlet
import Homogenization.Sobolev.Foundations.Hodge

/-!
# Lemma 10.5: the double-variable quantities for a symmetric coefficient field

Armstrong–Kuusi–Mourrat, Chapter 10, Section 10.2, Lemma 10.5: if `a(x) = aᵗ(x)` for a.e. `x ∈ U`,
then for every `p, q ∈ ℝ^d`,
`μ(U, p, q) = μ(U, p) + μ*(U, q) = μ*(U, q, p)` (10.17),
where `μ(U, p, q)` and `μ*(U, q, p)` are the quantities (10.15) and (10.16)
(`GeneralCoefficientField.doubleMu`, `GeneralCoefficientField.doubleMuStar`) and `μ(U, p)`,
`μ*(U, q)` are those of (1.7) and (2.1) (`dirichletEnergy`, `dualEnergy`).

The single-variable quantities are defined for fields of `Ω` of (0.6) (symmetric fields,
`CoefficientField`), and the double-variable ones for the fields of (10.2) (`GeneralCoefficientField`).
Symmetry of `a` almost everywhere on the domain `D` is expressed through a symmetric field `b` with
`a = b` a.e. in `D`.

The proof follows the printed one (pp. 398–399). For a symmetric matrix `M` the quadratic
form (10.7) splits as `A(p, q) = A(p, 0) + A(0, q)` with `A(p, 0) = ½ p·M p` and
`A(0, q) = ½ q·M⁻¹ q`, so (10.15) splits into a Dirichlet part, which is `μ(U, p)`, and the Neumann
part `inf_{h ∈ q + L²_sol,0(U)} ⨍_U ½ h·a⁻¹h` (10.18). The minimizer `h(·, U, q)` of the Neumann
part (`exists_neumannPart_minimizer_of_isBounded`, `Lemma105Neumann.lean`) has the first
variation `∫_U g·a⁻¹h = 0` for `g ∈ L²_sol,0(U)`; by `L²_sol,0(U)^⊥ = ∇(H¹(U))`
(`IsL2HodgeSet.isL2PotOn_of_orthogonal`), `h = a∇u` with `u ∈ H¹(U)`; since
`h ∈ q + L²_sol,0(U)`, `u` solves the Neumann problem (2.2), satisfies (2.16) at `p = 0` and is the
maximizer of `μ*(U, q)` (`isDualMaximizer_of_setIntegral_dot_eq`, the calculation of Step 1 of
the proof of Lemma 2.2); (2.19) gives `μ*(U, q) = ⨍_U ½ ∇u·a∇u`, the value of the Neumann part
(`doubleMu_eq_of_isL2HodgeSet`).

The second equality (Exercise 10.6; the book: "The proof of the second equality is similar",
p. 399) follows the mirror of the printed proof (`doubleMuStar_eq_of_isL2HodgeSet`).
For a symmetric field, (10.16) splits into the Neumann part
`sup_{∇u ∈ L²_pot(U)} ⨍_U (q·∇u - A(∇u, 0))`, which is `μ*(U, q)` by the definition (2.1)
(`average_dot_sub_linearRepresentative_le_dualEnergy`,
`exists_dual_attained_of_isL2HodgeSet`), and the Dirichlet part
`sup_{g ∈ L²_sol(U)} ⨍_U (p·g - ½ g·a⁻¹g)`. Let `g` be its maximizer
(`exists_dirichletPart_maximizer_of_isBounded`, `Lemma105Dirichlet.lean`). Its first
variation is `∫_U T·(a⁻¹g - p) = 0` for `T ∈ L²_sol(U)`, so `a⁻¹g - p ∈ L²_sol(U)^⊥ = ∇(H¹₀(U))`
(`isL2Pot0On_of_forall_isL2SolOn_of_isBounded`) and `g = a(p + ∇v)` with `v ∈ H¹₀(U)`. Since
`g ∈ L²_sol(U)`, `v` solves the Dirichlet problem (1.12), so it is the minimizer of `μ(U, p)`
(`isDirichletMinimizer_iff_solvesDirichletProblem`), and its first variation gives
`⨍_U (p·g - ½ g·a⁻¹g) = μ(U, p)` (`average_dirichletPart_eq_of_isDirichletMinimizer`).

The proofs are written on a set `U` with `IsL2HodgeSet U` (bounded, open, nonempty,
`L²_sol,0(U)^⊥ ⊆ L²_pot(U)`; `HodgeSet.lean`), ending in `lemma_10_5_of_isL2HodgeSet`. The
statements on a domain `D` of the coarse-graining library (`lemma_10_5`, `doubleMu_eq_of_neZero`,
`doubleMuStar_eq_of_neZero`) are these, through `isL2HodgeSet_of_domain`.
-/

open MeasureTheory
open scoped Matrix

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-! ## The Dirichlet minimizer in every dimension -/

/-- **Existence of the minimizer of (1.7)** on a bounded set of positive measure, in every
dimension (`exists_isDirichletMinimizer` assumes `d ≠ 0`; for `d = 0` all dot products vanish). -/
theorem exists_isDirichletMinimizer_of_isBounded (b : CoefficientField d Λ) {U : Set (Vec d)}
    (hU : Bornology.IsBounded U) (hU0 : volume U ≠ 0) (e : Vec d) :
    ∃ (u : Vec d → ℝ) (g : Vec d → Vec d), IsDirichletMinimizer b U e u g := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h0 : trialEnergy b U e (fun _ => 0) = 0 := by simp [trialEnergy, dot]
    refine ⟨fun _ => 0, fun _ => 0, H01_zero U, le_antisymm ?_ ?_⟩
    · rw [h0]
      exact dirichletEnergy_nonneg b U e
    · exact dirichletEnergy_le_of_H01 b e (H01_zero U)
  · have : NeZero d := ⟨hd.ne'⟩
    exact exists_isDirichletMinimizer b hU hU0 e

/-! ## The four spaces of fields in terms of `H¹` and `H¹₀` -/

section Spaces

variable {U : Set (Vec d)}

/-- A field of `L²_pot,0(U)` is a.e. the gradient of a function of `H¹₀(U)`. -/
theorem exists_h01_of_isL2Pot0On (hU : volume U ≠ ⊤) {F : Vec d → Vec d} (hF : IsL2Pot0On U F) :
    ∃ (w : Vec d → ℝ) (g : Vec d → Vec d), H01 U w g ∧ F =ᵐ[volume.restrict U] g := by
  obtain ⟨-, φ, hφ⟩ := hF
  exact ⟨_, _, H01.ofCGH10Function hU φ, hφ⟩

/-- The gradient of a function of `H¹₀(U)` is in `L²_pot,0(U)`. -/
theorem H01.isL2Pot0On {w : Vec d → ℝ} {g : Vec d → Vec d} (h : H01 U w g) : IsL2Pot0On U g :=
  ⟨h.2.1, h.toCGH10Function, Filter.EventuallyEq.rfl⟩

/-- A field of `L²_pot(U)` is a.e. the gradient of a function of `H¹(U)`. -/
theorem exists_h1_of_isL2PotOn (hU : volume U ≠ ⊤) {F : Vec d → Vec d} (hF : IsL2PotOn U F) :
    ∃ (u : Vec d → ℝ) (G : Vec d → Vec d), H1 U u G ∧ F =ᵐ[volume.restrict U] G := by
  obtain ⟨-, φ, hφ⟩ := hF
  exact ⟨_, _, H1.ofH1Function hU φ, hφ⟩

/-- The gradient of a function of `H¹(U)` is in `L²_pot(U)`. -/
theorem H1.isL2PotOn {u : Vec d → ℝ} {G : Vec d → Vec d} (h : H1 U u G) : IsL2PotOn U G :=
  ⟨h.2.1, h.toH1Function', Filter.EventuallyEq.rfl⟩

/-- A field of `L²_sol,0(U)` is orthogonal to the gradients of the functions of `H¹(U)`. -/
theorem setIntegral_dot_eq_zero_of_isL2Sol0On {h : Vec d → Vec d} (hh : IsL2Sol0On U h)
    {u : Vec d → ℝ} {G : Vec d → Vec d} (hu : H1 U u G) : ∫ x in U, dot (h x) (G x) = 0 :=
  hh.2 hu.toH1Function'

/-- A field of `L²` orthogonal to the gradients of the functions of `H¹(U)` is in `L²_sol,0(U)`. -/
theorem isL2Sol0On_of_forall (hU : volume U ≠ ⊤) {h : Vec d → Vec d}
    (hh : MemLp h 2 (volume.restrict U))
    (H : ∀ (u : Vec d → ℝ) (G : Vec d → Vec d), H1 U u G → ∫ x in U, dot (h x) (G x) = 0) :
    IsL2Sol0On U h :=
  ⟨hh, fun φ => H _ _ (H1.ofH1Function hU φ)⟩

/-- A field of `L²_sol(U)` is orthogonal to the gradients of the functions of `H¹₀(U)`. -/
theorem setIntegral_dot_eq_zero_of_isL2SolOn {g : Vec d → Vec d} (hg : IsL2SolOn U g)
    {w : Vec d → ℝ} {G : Vec d → Vec d} (hw : H01 U w G) : ∫ x in U, dot (g x) (G x) = 0 :=
  hg.2 hw.toCGH10Function

/-- A field of `L²` orthogonal to the gradients of the functions of `H¹₀(U)` is in `L²_sol(U)`. -/
theorem isL2SolOn_of_forall (hU : volume U ≠ ⊤) {g : Vec d → Vec d}
    (hg : MemLp g 2 (volume.restrict U))
    (H : ∀ (w : Vec d → ℝ) (G : Vec d → Vec d), H01 U w G → ∫ x in U, dot (g x) (G x) = 0) :
    IsL2SolOn U g :=
  ⟨hg, fun φ => H _ _ (H01.ofCGH10Function hU φ)⟩

end Spaces

/-! ## Averages -/

private theorem setAverage_eq_inv_mul (U : Set (Vec d)) (f : Vec d → ℝ) :
    ⨍ x in U, f x = (volume.real U)⁻¹ * ∫ x in U, f x := by
  rw [setAverage_eq, smul_eq_mul]

private theorem setAverage_add_of_integrable {U : Set (Vec d)} {f g : Vec d → ℝ}
    (hf : Integrable f (volume.restrict U)) (hg : Integrable g (volume.restrict U)) :
    ⨍ x in U, (f x + g x) = (⨍ x in U, f x) + ⨍ x in U, g x := by
  simp only [setAverage_eq_inv_mul]
  rw [integral_add hf hg, mul_add]

private theorem setAverage_sub_of_integrable {U : Set (Vec d)} {f g : Vec d → ℝ}
    (hf : Integrable f (volume.restrict U)) (hg : Integrable g (volume.restrict U)) :
    ⨍ x in U, (f x - g x) = (⨍ x in U, f x) - ⨍ x in U, g x := by
  simp only [setAverage_eq_inv_mul]
  rw [integral_sub hf hg, mul_sub]

theorem setAverage_mono_of_ae {U : Set (Vec d)} {f g : Vec d → ℝ}
    (hf : Integrable f (volume.restrict U)) (hg : Integrable g (volume.restrict U))
    (h : ∀ᵐ x ∂(volume.restrict U), f x ≤ g x) : ⨍ x in U, f x ≤ ⨍ x in U, g x := by
  simp only [setAverage_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (integral_mono_ae hf hg h) (inv_nonneg.2 measureReal_nonneg)

private theorem setAverage_const_mul' {U : Set (Vec d)} (c : ℝ) (f : Vec d → ℝ) :
    ⨍ x in U, c * f x = c * ⨍ x in U, f x := by
  simp only [setAverage_eq_inv_mul]
  rw [integral_const_mul]
  ring

/-! ## The quadratic form (10.7) for a symmetric matrix -/

theorem symmetricPart_of_transpose_eq {M : Mat d} (hM : M.transpose = M) : symmetricPart M = M := by
  unfold symmetricPart
  rw [hM, ← two_smul ℝ M, smul_smul]
  norm_num

theorem antisymmetricPart_of_transpose_eq {M : Mat d} (hM : M.transpose = M) :
    antisymmetricPart M = 0 := by
  unfold antisymmetricPart
  rw [hM, sub_self, smul_zero]

/-- For a symmetric matrix, `A(p, 0) = ½ p·M p`. -/
theorem linearRepresentative_zero_right_of_transpose_eq {M : Mat d} (hM : M.transpose = M)
    (p : Vec d) : linearRepresentative M p 0 = (1 / 2 : ℝ) * dot p (M.mulVec p) := by
  unfold linearRepresentative
  rw [symmetricPart_of_transpose_eq hM, antisymmetricPart_of_transpose_eq hM]
  simp [dot]

/-- For a symmetric matrix, `A(p, q) = A(p, 0) + A(0, q)`: the quadratic form (10.7) splits. -/
theorem linearRepresentative_split_of_transpose_eq {M : Mat d} (hM : M.transpose = M)
    (p q : Vec d) :
    linearRepresentative M p q = linearRepresentative M p 0 + linearRepresentative M 0 q := by
  unfold linearRepresentative
  rw [symmetricPart_of_transpose_eq hM, antisymmetricPart_of_transpose_eq hM]
  simp [dot]

/-- For a symmetric matrix `M`, `x·M⁻¹y = y·M⁻¹x`. -/
theorem dot_inv_mulVec_comm_of_transpose_eq {M : Mat d} (hM : M.transpose = M) (x y : Vec d) :
    dot x (M⁻¹.mulVec y) = dot y (M⁻¹.mulVec x) := by
  have hNt : (M⁻¹).transpose = M⁻¹ := by rw [Matrix.transpose_nonsing_inv, hM]
  change x ⬝ᵥ (M⁻¹ *ᵥ y) = y ⬝ᵥ (M⁻¹ *ᵥ x)
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hNt, dotProduct_comm]

/-- For a symmetric matrix, `representativePairing M 0 T S₁ S₂ = T·M⁻¹S₂`: the block form tested
against `(0, T)` is `T·a⁻¹S₂`. -/
theorem representativePairing_zero_left_of_transpose_eq {M : Mat d} (hM : M.transpose = M)
    (T S₁ S₂ : Vec d) : representativePairing M 0 T S₁ S₂ = dot T (M⁻¹.mulVec S₂) := by
  unfold representativePairing
  rw [symmetricPart_of_transpose_eq hM, antisymmetricPart_of_transpose_eq hM]
  simp [dot]

/-- For a symmetric matrix, `A(0, k) = A(0, h) + (k - h)·M⁻¹h + A(0, k - h)`. -/
theorem linearRepresentative_zero_left_expand {M : Mat d} (hM : M.transpose = M) (h k : Vec d) :
    linearRepresentative M 0 k = linearRepresentative M 0 h + dot (k - h) (M⁻¹.mulVec h) +
      linearRepresentative M 0 (k - h) := by
  have hs := dot_inv_mulVec_comm_of_transpose_eq hM h k
  unfold linearRepresentative
  rw [symmetricPart_of_transpose_eq hM, antisymmetricPart_of_transpose_eq hM]
  change h ⬝ᵥ (M⁻¹ *ᵥ k) = k ⬝ᵥ (M⁻¹ *ᵥ h) at hs
  change (1 / 2 : ℝ) * ((0 : Vec d) ⬝ᵥ (M *ᵥ 0)) + (1 / 2 : ℝ) * ((k - (0 : Mat d) *ᵥ 0) ⬝ᵥ
      (M⁻¹ *ᵥ (k - (0 : Mat d) *ᵥ 0))) =
    ((1 / 2 : ℝ) * ((0 : Vec d) ⬝ᵥ (M *ᵥ 0)) + (1 / 2 : ℝ) * ((h - (0 : Mat d) *ᵥ 0) ⬝ᵥ
      (M⁻¹ *ᵥ (h - (0 : Mat d) *ᵥ 0)))) + (k - h) ⬝ᵥ (M⁻¹ *ᵥ h) +
    ((1 / 2 : ℝ) * ((0 : Vec d) ⬝ᵥ (M *ᵥ 0)) + (1 / 2 : ℝ) * ((k - h - (0 : Mat d) *ᵥ 0) ⬝ᵥ
      (M⁻¹ *ᵥ (k - h - (0 : Mat d) *ᵥ 0))))
  simp only [Matrix.mulVec_zero, sub_zero, zero_dotProduct, mul_zero,
    zero_add, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct]
  linarith

/-! ## The two halves of the splitting, for a field that is symmetric a.e. -/

section Splitting

variable (a : GeneralCoefficientField d Λ) (b : CoefficientField d Λ) {U : Set (Vec d)}

/-- `A(G, g)` is integrable for `G, g ∈ L²(U)`. -/
theorem GeneralCoefficientField.integrable_linearRepresentative {G g : Vec d → Vec d}
    (hG : MemLp G 2 (volume.restrict U)) (hg : MemLp g 2 (volume.restrict U)) :
    Integrable (fun x => linearRepresentative (a x) (G x) (g x)) (volume.restrict U) := by
  have h := (a.integrable_linearRepresentative_sub_dot hG hg).add (integrable_dot_of_memLp hg hG)
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  simp

theorem ae_transpose_eq_of_ae_eq (hab : ∀ᵐ x ∂(volume.restrict U), a x = b x) :
    ∀ᵐ x ∂(volume.restrict U), (a x).transpose = a x :=
  hab.mono fun x hx => by rw [hx]; exact b.symmetric x

theorem memLp_of_sub_const {μ : Measure (Vec d)} [IsFiniteMeasure μ] {h : Vec d → Vec d}
    {q : Vec d} (hh : MemLp (fun x => h x - q) 2 μ) : MemLp h 2 μ := by
  have e : h = (fun x => h x - q) + fun _ => q := by
    funext x
    simp
  rw [e]
  exact hh.add (memLp_const q)

theorem memLp_of_add_const {μ : Measure (Vec d)} [IsFiniteMeasure μ] {h : Vec d → Vec d}
    {q : Vec d} (hh : MemLp (fun x => h x + q) 2 μ) : MemLp h 2 μ := by
  have e : h = (fun x => h x + q) + fun _ => -q := by
    funext x
    simp
  rw [e]
  exact hh.add (memLp_const (-q))

private theorem dot_add_left_eq (u v w : Vec d) : dot (u + v) w = dot u w + dot v w := by
  simp [dot, add_mul, Finset.sum_add_distrib]

private theorem dot_sub_left_eq (u v w : Vec d) : dot (u - v) w = dot u w - dot v w := by
  simp [dot, sub_mul, Finset.sum_sub_distrib]

/-- **Lower bound for the Dirichlet part**: `μ(U, p) ≤ ⨍_U A(V, 0)` for `V ∈ p + L²_pot,0(U)`. -/
theorem GeneralCoefficientField.dirichletEnergy_le_average_linearRepresentative
    (hU : volume U ≠ ⊤) (hab : ∀ᵐ x ∂(volume.restrict U), a x = b x) {p : Vec d}
    {V : Vec d → Vec d} (hV : IsL2Pot0On U (fun x => V x - p)) :
    dirichletEnergy b U p ≤ ⨍ x in U, linearRepresentative (a x) (V x) 0 := by
  obtain ⟨w, g, hw, hae⟩ := exists_h01_of_isL2Pot0On hU hV
  refine (dirichletEnergy_le_of_H01 b p hw).trans_eq ?_
  unfold trialEnergy
  refine average_congr ?_
  filter_upwards [hab, ae_transpose_eq_of_ae_eq a b hab, hae] with x hx hs hg
  have hV' : V x = p + g x := by
    have h1 : V x - p = g x := hg
    rw [← h1]
    abel
  rw [linearRepresentative_zero_right_of_transpose_eq hs, hx, hV']

/-- **Upper bound for the Neumann part**: `⨍_U (q·V - A(V, 0)) ≤ μ*(U, q)` for `V ∈ L²_pot(U)`. -/
theorem GeneralCoefficientField.average_dot_sub_linearRepresentative_le_dualEnergy
    (hU : volume U ≠ ⊤) (hU0 : volume U ≠ 0) (hab : ∀ᵐ x ∂(volume.restrict U), a x = b x)
    {q : Vec d} {V : Vec d → Vec d} (hV : IsL2PotOn U V) :
    ⨍ x in U, (dot q (V x) - linearRepresentative (a x) (V x) 0) ≤ dualEnergy b U q := by
  obtain ⟨u, G, hG, hae⟩ := exists_h1_of_isL2PotOn hU hV
  refine le_trans (le_of_eq ?_) (dualTrialEnergy_le_dualEnergy b hU0 hU q hG)
  unfold dualTrialEnergy
  refine average_congr ?_
  filter_upwards [hab, ae_transpose_eq_of_ae_eq a b hab, hae] with x hx hs hg
  rw [linearRepresentative_zero_right_of_transpose_eq hs, hx, hg]
  ring

/-- Splitting of the average of `A(V, h)` for fields that are symmetric a.e. -/
theorem GeneralCoefficientField.average_linearRepresentative_eq_add
    (hab : ∀ᵐ x ∂(volume.restrict U), a x = b x) {V h : Vec d → Vec d}
    (hV : MemLp V 2 (volume.restrict U)) (hh : MemLp h 2 (volume.restrict U)) :
    ⨍ x in U, linearRepresentative (a x) (V x) (h x) =
      (⨍ x in U, linearRepresentative (a x) (V x) 0) +
        ⨍ x in U, linearRepresentative (a x) 0 (h x) := by
  have i1 : Integrable (fun x => linearRepresentative (a x) (V x) 0) (volume.restrict U) :=
    a.integrable_linearRepresentative hV MemLp.zero
  have i2 : Integrable (fun x => linearRepresentative (a x) 0 (h x)) (volume.restrict U) :=
    a.integrable_linearRepresentative MemLp.zero hh
  rw [← setAverage_add_of_integrable i1 i2]
  refine average_congr ?_
  filter_upwards [ae_transpose_eq_of_ae_eq a b hab] with x hs
  exact linearRepresentative_split_of_transpose_eq hs _ _

/-- Splitting of the average of the integrand of (10.16) for fields that are symmetric a.e. -/
theorem GeneralCoefficientField.average_dual_integrand_eq_add
    (hU : volume U ≠ ⊤) (hab : ∀ᵐ x ∂(volume.restrict U), a x = b x) {V g : Vec d → Vec d}
    (hV : MemLp V 2 (volume.restrict U)) (hg : MemLp g 2 (volume.restrict U)) (q p : Vec d) :
    ⨍ x in U, (dot q (V x) + dot p (g x) - linearRepresentative (a x) (V x) (g x)) =
      (⨍ x in U, (dot q (V x) - linearRepresentative (a x) (V x) 0)) +
        ⨍ x in U, (dot p (g x) - linearRepresentative (a x) 0 (g x)) := by
  have i1 : Integrable (fun x => dot q (V x) - linearRepresentative (a x) (V x) 0)
      (volume.restrict U) :=
    (integrable_dot_left_of_memLp hU hV q).sub (a.integrable_linearRepresentative hV MemLp.zero)
  have i2 : Integrable (fun x => dot p (g x) - linearRepresentative (a x) 0 (g x))
      (volume.restrict U) :=
    (integrable_dot_left_of_memLp hU hg p).sub (a.integrable_linearRepresentative MemLp.zero hg)
  rw [← setAverage_add_of_integrable i1 i2]
  refine average_congr ?_
  filter_upwards [ae_transpose_eq_of_ae_eq a b hab] with x hs
  rw [linearRepresentative_split_of_transpose_eq hs (V x) (g x)]
  ring

/-- **The value of the Dirichlet part at `g = a(p + ∇v)`** for the minimizer `v` of (1.7), by its
first variation (1.12): `⨍_U (p·g - A(0, g)) = μ(U, p)`. -/
theorem GeneralCoefficientField.average_dirichletPart_eq_of_isDirichletMinimizer
    (hU : volume U ≠ ⊤) (hab : ∀ᵐ x ∂(volume.restrict U), a x = b x) {p : Vec d}
    {wD : Vec d → ℝ} {gD : Vec d → Vec d} (hD : IsDirichletMinimizer b U p wD gD) :
    ⨍ x in U, (dot p ((a x).mulVec (p + gD x)) -
      linearRepresentative (a x) 0 ((a x).mulVec (p + gD x))) = dirichletEnergy b U p := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hU
  have hgD : MemLp gD 2 (volume.restrict U) := hD.1.2.1
  have hpg : MemLp (fun x => p + gD x) 2 (volume.restrict U) := (memLp_const p).add hgD
  have hfv : ∫ x in U, dot (gD x) ((b x).mulVec (p + gD x)) = 0 :=
    hD.integral_dot_eq_zero hU hD.1
  have i3 : Integrable (fun x => (1 / 2 : ℝ) * dot (p + gD x) ((b x).mulVec (p + gD x)))
      (volume.restrict U) :=
    integrable_energyDensity b hU p hgD
  have i4 : Integrable (fun x => dot (gD x) ((b x).mulVec (p + gD x))) (volume.restrict U) :=
    integrable_dot_mulVec_of_memLp b hgD hpg
  have hz : ⨍ x in U, dot (gD x) ((b x).mulVec (p + gD x)) = 0 := by
    rw [setAverage_eq_inv_mul, hfv, mul_zero]
  calc _ = ⨍ x in U, ((1 / 2 : ℝ) * dot (p + gD x) ((b x).mulVec (p + gD x)) -
        dot (gD x) ((b x).mulVec (p + gD x))) := by
        refine average_congr ?_
        filter_upwards [hab, ae_transpose_eq_of_ae_eq a b hab] with x hx hs
        have hw := a.linearRepresentative_mulVec_sub_dot x (p + gD x)
        have hsplit := linearRepresentative_split_of_transpose_eq hs (p + gD x)
          ((a x).mulVec (p + gD x))
        have hz := linearRepresentative_zero_right_of_transpose_eq hs (p + gD x)
        have hz' : (1 / 2 : ℝ) * dot (p + gD x) ((a x).mulVec (p + gD x)) =
            (1 / 2 : ℝ) * dot (p + gD x) ((b x).mulVec (p + gD x)) := by rw [hx]
        have hc : dot ((a x).mulVec (p + gD x)) (p + gD x) =
            dot (p + gD x) ((a x).mulVec (p + gD x)) := dot_comm' _ _
        have hdp : dot ((a x).mulVec (p + gD x)) (p + gD x) =
            dot p ((a x).mulVec (p + gD x)) + dot (gD x) ((a x).mulVec (p + gD x)) := by
          rw [dot_comm' _ (p + gD x), dot_add_left_eq]
        have hx2 : dot (gD x) ((a x).mulVec (p + gD x)) =
            dot (gD x) ((b x).mulVec (p + gD x)) := by rw [hx]
        linarith
    _ = _ := by
        rw [setAverage_sub_of_integrable i3 i4, hz, sub_zero]
        exact hD.2

/-- **Attainment in the Dirichlet part**: the minimizer of (1.7) gives the field `V = p + ∇v`
of `p + L²_pot,0(U)` with `⨍_U A(V, 0) = μ(U, p)` and the field `g = a V` of `L²_sol(U)` with
`⨍_U (p·g - A(0, g)) = μ(U, p)`. -/
theorem GeneralCoefficientField.exists_dirichlet_attained
    (hUb : Bornology.IsBounded U) (hU0 : volume U ≠ 0)
    (hab : ∀ᵐ x ∂(volume.restrict U), a x = b x) (p : Vec d) :
    ∃ gD : Vec d → Vec d, IsL2Pot0On U (fun x => (p + gD x) - p) ∧ MemLp gD 2 (volume.restrict U) ∧
      IsL2SolOn U (fun x => (a x).mulVec (p + gD x)) ∧
      ⨍ x in U, linearRepresentative (a x) (p + gD x) 0 = dirichletEnergy b U p ∧
      ⨍ x in U, (dot p ((a x).mulVec (p + gD x)) -
        linearRepresentative (a x) 0 ((a x).mulVec (p + gD x))) = dirichletEnergy b U p := by
  have hU : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hU
  obtain ⟨wD, gD, hD⟩ := exists_isDirichletMinimizer_of_isBounded b hUb hU0 p
  have hgD : MemLp gD 2 (volume.restrict U) := hD.1.2.1
  have hpg : MemLp (fun x => p + gD x) 2 (volume.restrict U) := (memLp_const p).add hgD
  refine ⟨gD, ?_, hgD, ?_, ?_, ?_⟩
  · simpa using hD.1.isL2Pot0On
  · refine isL2SolOn_of_forall hU (a.memLp_mulVec hpg) fun w G hw => ?_
    rw [← hD.integral_dot_eq_zero hU hw]
    refine integral_congr_ae ?_
    filter_upwards [hab] with x hx
    rw [hx, dot_comm']
  · rw [← hD.2]
    unfold trialEnergy
    refine average_congr ?_
    filter_upwards [hab, ae_transpose_eq_of_ae_eq a b hab] with x hx hs
    rw [linearRepresentative_zero_right_of_transpose_eq hs, hx]
  · exact a.average_dirichletPart_eq_of_isDirichletMinimizer b hU hab hD

/-- The value of the first part of (10.16) at the gradient `G` of a maximizer of (2.1):
`⨍_U (q·G - A(G, 0)) = μ*(U, q)`. -/
theorem GeneralCoefficientField.average_dot_sub_linearRepresentative_eq_of_isDualMaximizer
    (hab : ∀ᵐ x ∂(volume.restrict U), a x = b x) {q : Vec d} {u : Vec d → ℝ}
    {G : Vec d → Vec d} (hmax : IsDualMaximizer b U q u G) :
    ⨍ x in U, (dot q (G x) - linearRepresentative (a x) (G x) 0) = dualEnergy b U q := by
  rw [← hmax.2]
  unfold dualTrialEnergy
  refine average_congr ?_
  filter_upwards [hab, ae_transpose_eq_of_ae_eq a b hab] with x hx hs
  rw [linearRepresentative_zero_right_of_transpose_eq hs, hx]
  ring

/-- **Attainment in the first part of (10.16)**: the maximizer of (2.1) gives the field `G = ∇u` of
`L²_pot(U)` with `⨍_U (q·G - A(G, 0)) = μ*(U, q)`. -/
theorem GeneralCoefficientField.exists_dual_attained
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U) (hUc : Convex ℝ U) (hne : U.Nonempty)
    (hab : ∀ᵐ x ∂(volume.restrict U), a x = b x) (q : Vec d) :
    ∃ G : Vec d → Vec d, IsL2PotOn U G ∧
      ⨍ x in U, (dot q (G x) - linearRepresentative (a x) (G x) 0) = dualEnergy b U q := by
  obtain ⟨u, G, hmax⟩ := exists_isDualMaximizer b hUo hUb hUc hne q
  exact ⟨G, hmax.1.isL2PotOn,
    a.average_dot_sub_linearRepresentative_eq_of_isDualMaximizer b hab hmax⟩

end Splitting

/-! ## Lemma 10.5 -/

namespace GeneralCoefficientField

variable (a : GeneralCoefficientField d Λ) (b : CoefficientField d Λ) {U : Set (Vec d)}

/-- The Neumann step of the proof of Lemma 10.5 (pp. 398–399) on a set `U` with
`IsL2HodgeSet U`. The minimizer `h = h(·, U, q)` of the Neumann part of (10.18)
(`exists_neumannPart_minimizer_of_isBounded`) has the first variation `∫_U g·a⁻¹h = 0` for
`g ∈ L²_sol,0(U)`, so `a⁻¹h ∈ L²_sol,0(U)^⊥ = ∇(H¹(U))` (`IsL2HodgeSet.isL2PotOn_of_orthogonal`)
and `h = a∇u` with `u ∈ H¹(U)`; since `h ∈ q + L²_sol,0(U)`, `u` solves the Neumann problem (2.2). -/
private theorem exists_neumann_of_isL2HodgeSet [NeZero d] (hUH : IsL2HodgeSet U)
    (hab : ∀ᵐ x ∂(volume.restrict U), a x = b x) (q : Vec d) :
    ∃ (h : Vec d → Vec d) (u : Vec d → ℝ) (G : Vec d → Vec d),
      IsL2Sol0On U (fun x => h x - q) ∧ H1 U u G ∧
      (∀ T : Vec d → Vec d, IsL2Sol0On U T →
        ∫ x in U, dot (T x) ((a x)⁻¹.mulVec (h x)) = 0) ∧
      (∀ᵐ x ∂(volume.restrict U), h x = (b x).mulVec (G x)) ∧
      ∀ (w : Vec d → ℝ) (G' : Vec d → Vec d), H1 U w G' →
        ∫ x in U, dot (G' x) ((b x).mulVec (G x)) = ∫ x in U, dot q (G' x) := by
  have hU : volume U ≠ ⊤ := hUH.isBounded.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hU
  have hsym := ae_transpose_eq_of_ae_eq a b hab
  -- the minimizer `h(·, U, q)` of the Neumann part of (10.18)
  obtain ⟨T₁, T₂, -, hT₂, hfv0⟩ :=
    a.exists_neumannPart_minimizer_of_isBounded hUH.isOpen hUH.isBounded hUH.nonempty q
  set h : Vec d → Vec d := fun x => q + T₂ x with hhdef
  have hhq : IsL2Sol0On U (fun x => h x - q) := by
    have e : (fun x => h x - q) = T₂ := funext fun x => by simp [hhdef]
    rw [e]
    exact hT₂
  have hh2 : MemLp h 2 (volume.restrict U) := (memLp_const q).add hT₂.1
  -- its first variation: `∫_U g·a⁻¹h = 0` for every `g ∈ L²_sol,0(U)`
  have hfv : ∀ T : Vec d → Vec d, IsL2Sol0On U T →
      ∫ x in U, dot (T x) ((a x)⁻¹.mulVec (h x)) = 0 := by
    intro T hT
    rw [← hfv0 T hT]
    refine integral_congr_ae ?_
    filter_upwards [hsym] with x hx
    exact (representativePairing_zero_left_of_transpose_eq hx _ _ _).symm
  -- `a⁻¹h ∈ L²_sol,0(U)^⊥ = ∇(H¹(U))`, so `h = a∇u` with `u ∈ H¹(U)`
  have hf2 : MemLp (fun x => (a x)⁻¹.mulVec (h x)) 2 (volume.restrict U) := by
    refine (a.memLp_inv_symmetricPart_mulVec hh2).ae_eq ?_
    filter_upwards [hsym] with x hx
    simp only [symmetricPart_of_transpose_eq hx]
  obtain ⟨u, G, hu, hfG⟩ := exists_h1_of_isL2PotOn hU (hUH.isL2PotOn_of_orthogonal _ hf2 hfv)
  have hhG : ∀ᵐ x ∂(volume.restrict U), h x = (b x).mulVec (G x) := by
    filter_upwards [hsym, hab, hfG] with x hx hxb hxG
    have hdet : IsUnit (a x).det := by
      have := a.isUnit_det_symmetricPart' x
      rwa [symmetricPart_of_transpose_eq hx] at this
    rw [← hxb, ← hxG]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  -- `h ∈ q + L²_sol,0(U)`: `u` solves the Neumann problem (2.2)
  have hneu : ∀ (w : Vec d → ℝ) (G' : Vec d → Vec d), H1 U w G' →
      ∫ x in U, dot (G' x) ((b x).mulVec (G x)) = ∫ x in U, dot q (G' x) := by
    intro w G' hw
    have hG'2 : MemLp G' 2 (volume.restrict U) := hw.2.1
    have h0 := setIntegral_dot_eq_zero_of_isL2Sol0On hhq hw
    have e1 : ∫ x in U, dot (G' x) ((b x).mulVec (G x)) = ∫ x in U, dot (h x) (G' x) := by
      refine integral_congr_ae ?_
      filter_upwards [hhG] with x hx
      rw [hx, dot_comm']
    have e2 : (fun x => dot (h x - q) (G' x)) = fun x => dot (h x) (G' x) - dot q (G' x) :=
      funext fun x => dot_sub_left_eq _ _ _
    rw [e2, integral_sub (integrable_dot_of_memLp hh2 hG'2)
      (integrable_dot_left_of_memLp hU hG'2 q)] at h0
    rw [e1]
    linarith
  exact ⟨h, u, G, hhq, hu, hfv, hhG, hneu⟩

/-- **Attainment in the first part of (10.16)** on a set `U` with `IsL2HodgeSet U`: the solution
`u` of the Neumann problem (2.2) of `exists_neumann_of_isL2HodgeSet` is a maximizer of (2.1)
(`isDualMaximizer_of_setIntegral_dot_eq`), and its gradient `G ∈ L²_pot(U)` gives
`⨍_U (q·G - A(G, 0)) = μ*(U, q)`. -/
theorem exists_dual_attained_of_isL2HodgeSet [NeZero d] (hUH : IsL2HodgeSet U)
    (hab : ∀ᵐ x ∂(volume.restrict U), a x = b x) (q : Vec d) :
    ∃ G : Vec d → Vec d, IsL2PotOn U G ∧
      ⨍ x in U, (dot q (G x) - linearRepresentative (a x) (G x) 0) = dualEnergy b U q := by
  have hU : volume U ≠ ⊤ := hUH.isBounded.measure_lt_top.ne
  have hU0 : volume U ≠ 0 := (hUH.isOpen.measure_pos volume hUH.nonempty).ne'
  obtain ⟨-, u, G, -, hu, -, -, hneu⟩ := a.exists_neumann_of_isL2HodgeSet b hUH hab q
  have hmax := isDualMaximizer_of_setIntegral_dot_eq (a := b) hU0 hU hu hneu
  exact ⟨G, hmax.1.isL2PotOn,
    a.average_dot_sub_linearRepresentative_eq_of_isDualMaximizer b hab hmax⟩

/-- **The first equality of (10.17)** in positive dimension, on a set `U` with `IsL2HodgeSet U`, by
the printed proof (pp. 398–399): (10.18) splits `μ(U, p, q)` into a Dirichlet part, which is
`μ(U, p)`, and the Neumann part `inf_{h ∈ q + L²_sol,0(U)} ⨍_U ½ h·a⁻¹h`. Let `h = h(·, U, q)` be
its minimizer. Its first variation and `L²_sol,0(U)^⊥ = ∇(H¹(U))` give `h = a∇u` with `u ∈ H¹(U)`
solving the Neumann problem (2.2) (`exists_neumann_of_isL2HodgeSet`). So `u` satisfies (2.16) at
`p = 0`: it is the maximizer of `μ*(U, q) = J(U, 0, q)` (`isDualMaximizer_of_setIntegral_dot_eq`),
and (2.19) gives `μ*(U, q) = ⨍_U ½ ∇u·a∇u`, the value of the Neumann part at `h`. -/
theorem doubleMu_eq_of_isL2HodgeSet [NeZero d] (hUH : IsL2HodgeSet U)
    (hab : ∀ᵐ x ∂(volume.restrict U), a x = b x) (p q : Vec d) :
    a.doubleMu U p q = dirichletEnergy b U p + dualEnergy b U q := by
  have hUb : Bornology.IsBounded U := hUH.isBounded
  have hU : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have hU0 : volume U ≠ 0 := (hUH.isOpen.measure_pos volume hUH.nonempty).ne'
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hU
  have hsym := ae_transpose_eq_of_ae_eq a b hab
  -- the minimizer `h = h(·, U, q)` of the Neumann part of (10.18), its first variation
  -- `∫_U g·a⁻¹h = 0` for `g ∈ L²_sol,0(U)`, and `h = a∇u` with `u` solving (2.2)
  obtain ⟨h, u, G, hhq, hu, hfv, hhG, hneu⟩ := a.exists_neumann_of_isL2HodgeSet b hUH hab q
  have hh2 : MemLp h 2 (volume.restrict U) := memLp_of_sub_const hhq.1
  -- `h` achieves the infimum of the Neumann part
  have hmin : ∀ h' : Vec d → Vec d, IsL2Sol0On U (fun x => h' x - q) →
      ⨍ x in U, linearRepresentative (a x) 0 (h x) ≤
        ⨍ x in U, linearRepresentative (a x) 0 (h' x) := by
    intro h' hh'
    have hh'2 : MemLp h' 2 (volume.restrict U) := memLp_of_sub_const hh'.1
    have hk : IsL2Sol0On U (fun x => h' x - h x) := by
      refine isL2Sol0On_of_forall hU (hh'2.sub hh2) fun u G hu => ?_
      have hG2 : MemLp G 2 (volume.restrict U) := hu.2.1
      have e : (fun x => dot (h' x - h x) (G x)) =
          fun x => dot (h' x - q) (G x) - dot (h x - q) (G x) := by
        funext x
        rw [← dot_sub_left_eq]
        congr 1
        abel
      rw [e, integral_sub (integrable_dot_of_memLp hh'.1 hG2) (integrable_dot_of_memLp hhq.1 hG2),
        setIntegral_dot_eq_zero_of_isL2Sol0On hh' hu, setIntegral_dot_eq_zero_of_isL2Sol0On hhq hu,
        sub_zero]
    have i1 : Integrable (fun x => linearRepresentative (a x) 0 (h x)) (volume.restrict U) :=
      a.integrable_linearRepresentative MemLp.zero hh2
    have i2 : Integrable (fun x => linearRepresentative (a x) 0 (h' x)) (volume.restrict U) :=
      a.integrable_linearRepresentative MemLp.zero hh'2
    have i3 : Integrable (fun x => linearRepresentative (a x) 0 (h' x - h x)) (volume.restrict U) :=
      a.integrable_linearRepresentative MemLp.zero (hh'2.sub hh2)
    have hexp : ∀ᵐ x ∂(volume.restrict U), linearRepresentative (a x) 0 (h' x) =
        linearRepresentative (a x) 0 (h x) + dot (h' x - h x) ((a x)⁻¹.mulVec (h x)) +
          linearRepresentative (a x) 0 (h' x - h x) := by
      filter_upwards [hsym] with x hx
      exact linearRepresentative_zero_left_expand hx (h x) (h' x)
    have i4 : Integrable (fun x => dot (h' x - h x) ((a x)⁻¹.mulVec (h x))) (volume.restrict U) := by
      refine ((i2.sub i1).sub i3).congr ?_
      filter_upwards [hexp] with x hx
      simp only [Pi.sub_apply]
      linarith
    have i14 : Integrable (fun x => linearRepresentative (a x) 0 (h x) +
        dot (h' x - h x) ((a x)⁻¹.mulVec (h x))) (volume.restrict U) := i1.add i4
    have hI : ∫ x in U, linearRepresentative (a x) 0 (h' x) =
        (∫ x in U, linearRepresentative (a x) 0 (h x)) +
          (∫ x in U, dot (h' x - h x) ((a x)⁻¹.mulVec (h x))) +
            ∫ x in U, linearRepresentative (a x) 0 (h' x - h x) := by
      rw [integral_congr_ae hexp, integral_add i14 i3, integral_add i1 i4]
    have hnn : 0 ≤ ∫ x in U, linearRepresentative (a x) 0 (h' x - h x) :=
      integral_nonneg fun x => by
        have := a.linearRepresentative_sub_dot_nonneg x 0 (h' x - h x)
        simpa [dot] using this
    rw [setAverage_eq_inv_mul, setAverage_eq_inv_mul, hI, hfv _ hk, add_zero]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hnn) (inv_nonneg.2 measureReal_nonneg)
  have hG2 : MemLp G 2 (volume.restrict U) := hu.2.1
  have hA : IsAHarmonic b U u G :=
    ⟨hu, hasWeakDivergence_of_setIntegral_dot_eq_zero b hU hG2 fun w g' hw => by
      rw [hneu w g' hw.h1, setIntegral_dot_eq_zero_of_H01 hU hw q]⟩
  -- (2.16) at `p = 0`: `u` is the maximizer of `μ*(U, q) = J(U, 0, q)` (Step 1 of the proof of
  -- Lemma 2.2: `isDualMaximizer_of_setIntegral_dot_eq`)
  have hΛ : 0 ≤ Λ := zero_le_one.trans (one_le_of_coefficientField b)
  have hmax : IsDefectMaximizer b U 0 q u G := by
    refine ⟨hA, ?_⟩
    rw [defectTrialEnergy_zero_left, (isDualMaximizer_of_setIntegral_dot_eq (a := b) hU0 hU hu
      hneu).2, dualityDefect_zero_left b hU0 hU hΛ q]
  -- (2.19): `μ*(U, q) = ⨍_U ½ ∇u·a∇u`
  have hval : dualEnergy b U q = ⨍ x in U, (1 / 2 : ℝ) * dot (G x) ((b x).mulVec (G x)) := by
    rw [← dualityDefect_zero_left b hU0 hU hΛ q, hmax.dualityDefect_eq hUb hU0]
  -- this is the value of the Neumann part at `h`
  have hNval : ⨍ x in U, linearRepresentative (a x) 0 (h x) = dualEnergy b U q := by
    rw [hval]
    refine average_congr ?_
    filter_upwards [hab, hsym, hhG] with x hx hs hxG
    rw [hxG, ← hx]
    have hw := a.linearRepresentative_mulVec_sub_dot x (G x)
    have hsplit := linearRepresentative_split_of_transpose_eq hs (G x) ((a x).mulVec (G x))
    have hz := linearRepresentative_zero_right_of_transpose_eq hs (G x)
    have hc : dot ((a x).mulVec (G x)) (G x) = dot (G x) ((a x).mulVec (G x)) := dot_comm' _ _
    linarith
  -- (10.18): the infimum is the sum of the two infima
  unfold doubleMu
  have hlow : ∀ E ∈ {E : ℝ | ∃ V h : Vec d → Vec d, IsL2Pot0On U (fun x => V x - p) ∧
      IsL2Sol0On U (fun x => h x - q) ∧
        E = ⨍ x in U, linearRepresentative (a x) (V x) (h x)},
      dirichletEnergy b U p + dualEnergy b U q ≤ E := by
    rintro E ⟨V, h', hV, hh', rfl⟩
    rw [a.average_linearRepresentative_eq_add b hab (memLp_of_sub_const hV.1)
      (memLp_of_sub_const hh'.1), ← hNval]
    exact add_le_add (a.dirichletEnergy_le_average_linearRepresentative b hU hab hV) (hmin h' hh')
  obtain ⟨gD, hgDpot, hgD2, -, hgD1, -⟩ := a.exists_dirichlet_attained b hUb hU0 hab p
  have hpg : MemLp (fun x => p + gD x) 2 (volume.restrict U) := (memLp_const p).add hgD2
  have hmem : dirichletEnergy b U p + dualEnergy b U q ∈
      {E : ℝ | ∃ V h : Vec d → Vec d, IsL2Pot0On U (fun x => V x - p) ∧
        IsL2Sol0On U (fun x => h x - q) ∧
          E = ⨍ x in U, linearRepresentative (a x) (V x) (h x)} := by
    refine ⟨fun x => p + gD x, h, hgDpot, hhq, ?_⟩
    rw [a.average_linearRepresentative_eq_add b hab hpg hh2, hgD1, hNval]
  exact le_antisymm (csInf_le ⟨_, hlow⟩ hmem) (le_csInf ⟨_, hmem⟩ hlow)

/-- **The first equality of (10.17)** in positive dimension on a domain `D` of the coarse-graining
library: `doubleMu_eq_of_isL2HodgeSet` at `isL2HodgeSet_of_domain D`. -/
theorem doubleMu_eq_of_neZero [NeZero d] (D : _root_.Homogenization.Book.Ch02.Domain d)
    (hab : ∀ᵐ x ∂(volume.restrict (D : Set (Vec d))), a x = b x) (p q : Vec d) :
    a.doubleMu D p q = dirichletEnergy b D p + dualEnergy b D q :=
  a.doubleMu_eq_of_isL2HodgeSet b (isL2HodgeSet_of_domain D) hab p q

/-- **(10.17) in dimension `0`**: all the quantities vanish. -/
theorem doubleMu_eq_of_dim_zero (a : GeneralCoefficientField 0 Λ) (b : CoefficientField 0 Λ)
    (U : Set (Vec 0)) (p q : Vec 0) :
    a.doubleMu U p q = dirichletEnergy b U p + dualEnergy b U q := by
  have hz : ∀ x y : Vec 0, dot x y = 0 := fun x y => by simp [dot]
  have hlr : ∀ (M : Mat 0) (x y : Vec 0), linearRepresentative M x y = 0 := fun M x y => by
    simp [linearRepresentative, hz]
  have e0 : ∀ f : Vec 0 → Vec 0, f = fun _ => 0 := fun f => Subsingleton.elim _ _
  have h1 : dirichletEnergy b U p = 0 := by
    unfold dirichletEnergy
    simp only [hz, mul_zero, MeasureTheory.average_zero]
    exact le_antisymm (csInf_le ⟨0, by rintro E ⟨-, -, -, rfl⟩; exact le_rfl⟩ ⟨_, _, H01_zero U, rfl⟩)
      (le_csInf ⟨_, _, _, H01_zero U, rfl⟩ (by rintro E ⟨-, -, -, rfl⟩; exact le_rfl))
  have h2 : dualEnergy b U q = 0 := by
    unfold dualEnergy dualTrialEnergy
    simp only [hz, mul_zero, add_zero, MeasureTheory.average_zero]
    exact le_antisymm (csSup_le ⟨_, _, _, H1_zero U, rfl⟩ (by rintro E ⟨-, -, -, rfl⟩; exact le_rfl))
      (le_csSup ⟨0, by rintro E ⟨-, -, -, rfl⟩; exact le_rfl⟩ ⟨_, _, H1_zero U, rfl⟩)
  have h3 : a.doubleMu U p q = 0 := by
    unfold doubleMu
    simp only [hlr, MeasureTheory.average_zero]
    have hP : IsL2Pot0On U (fun x => (fun _ => p) x - p) := by
      rw [e0 (fun x => (fun _ => p) x - p)]
      exact (H01_zero U).isL2Pot0On
    have hS : IsL2Sol0On U (fun x => (fun _ => q) x - q) := by
      rw [e0 (fun x => (fun _ => q) x - q)]
      exact ⟨MemLp.zero, fun φ => by simp [_root_.Homogenization.vecDot]⟩
    exact le_antisymm (csInf_le ⟨0, by rintro E ⟨-, -, -, -, rfl⟩; exact le_rfl⟩ ⟨_, _, hP, hS, rfl⟩)
      (le_csInf ⟨_, _, _, hP, hS, rfl⟩ (by rintro E ⟨-, -, -, -, rfl⟩; exact le_rfl))
  rw [h1, h2, h3, add_zero]

/-- **The first equality of (10.17)** on a set `U` with `IsL2HodgeSet U`, in every dimension. -/
theorem doubleMu_eq_add_of_isL2HodgeSet (hUH : IsL2HodgeSet U)
    (hab : ∀ᵐ x ∂(volume.restrict U), a x = b x) (p q : Vec d) :
    a.doubleMu U p q = dirichletEnergy b U p + dualEnergy b U q := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact doubleMu_eq_of_dim_zero a b U p q
  · have : NeZero d := ⟨hd.ne'⟩
    exact a.doubleMu_eq_of_isL2HodgeSet b hUH hab p q

/-- **The first equality of (10.17)**: if `a = b` a.e. in `D` for a symmetric field `b`, then
`μ(D, p, q) = μ(D, p) + μ*(D, q)`. -/
theorem doubleMu_eq_add_of_ae_eq (D : _root_.Homogenization.Book.Ch02.Domain d)
    (hab : ∀ᵐ x ∂(volume.restrict (D : Set (Vec d))), a x = b x) (p q : Vec d) :
    a.doubleMu D p q = dirichletEnergy b D p + dualEnergy b D q := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact doubleMu_eq_of_dim_zero a b _ p q
  · have : NeZero d := ⟨hd.ne'⟩
    exact a.doubleMu_eq_of_neZero b D hab p q

/-- **The second equality of (10.17)** in positive dimension (Exercise 10.6), on a set `U` with
`IsL2HodgeSet U`, by the mirror of the printed proof of the first equality (pp. 398–399). For
symmetric `a`, (10.16) splits into the Neumann part, which is `μ*(U, q)` by (2.1)
(`exists_dual_attained_of_isL2HodgeSet`), and the Dirichlet part
`sup_{g ∈ L²_sol(U)} ⨍_U (p·g - ½ g·a⁻¹g)`. Let `g` be its maximizer
(`exists_dirichletPart_maximizer_of_isBounded`). Its first variation is `∫_U T·(a⁻¹g - p) = 0` for
`T ∈ L²_sol(U)`, so `a⁻¹g - p ∈ L²_sol(U)^⊥ = ∇(H¹₀(U))`
(`isL2Pot0On_of_forall_isL2SolOn_of_isBounded`) and `g = a(p + ∇v)` with `v ∈ H¹₀(U)`. Since
`g ∈ L²_sol(U)`, `v` solves the Dirichlet problem (1.12), so it is the minimizer of `μ(U, p)`
(`isDirichletMinimizer_iff_solvesDirichletProblem`), and the first variation (1.12) gives
`⨍_U (p·g - ½ g·a⁻¹g) = μ(U, p)` (`average_dirichletPart_eq_of_isDirichletMinimizer`), the value
of the Dirichlet part at `g`. -/
theorem doubleMuStar_eq_of_isL2HodgeSet [NeZero d] (hUH : IsL2HodgeSet U)
    (hab : ∀ᵐ x ∂(volume.restrict U), a x = b x) (p q : Vec d) :
    a.doubleMuStar U q p = dirichletEnergy b U p + dualEnergy b U q := by
  have hUo : IsOpen U := hUH.isOpen
  have hUb : Bornology.IsBounded U := hUH.isBounded
  have hne : U.Nonempty := hUH.nonempty
  have hU : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have hU0 : volume U ≠ 0 := (hUo.measure_pos volume hne).ne'
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hU
  have hsym := ae_transpose_eq_of_ae_eq a b hab
  have hdet : ∀ᵐ x ∂(volume.restrict U), IsUnit (a x).det := by
    filter_upwards [hsym] with x hx
    have := a.isUnit_det_symmetricPart' x
    rwa [symmetricPart_of_transpose_eq hx] at this
  -- the maximizer `g` of the Dirichlet part of (10.16)
  obtain ⟨g, hg, hfv0⟩ := a.exists_dirichletPart_maximizer_of_isBounded hUo hUb hne p
  have hg2 : MemLp g 2 (volume.restrict U) := hg.1
  have hf2 : MemLp (fun x => (a x)⁻¹.mulVec (g x) - p) 2 (volume.restrict U) := by
    refine ((a.memLp_inv_symmetricPart_mulVec hg2).ae_eq ?_).sub (memLp_const p)
    filter_upwards [hsym] with x hx
    simp only [symmetricPart_of_transpose_eq hx]
  -- its first variation: `∫_U T·(a⁻¹g - p) = 0` for every `T ∈ L²_sol(U)`
  have hfv : ∀ T : Vec d → Vec d, IsL2SolOn U T →
      ∫ x in U, dot (T x) ((a x)⁻¹.mulVec (g x) - p) = 0 := by
    intro T hT
    rw [← hfv0 T hT]
    refine integral_congr_ae ?_
    filter_upwards [hsym, hdet] with x hx hd
    rw [representativePairing_zero_left_of_transpose_eq hx, Matrix.mulVec_sub,
      Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hd, Matrix.one_mulVec]
  -- `g` achieves the supremum of the Dirichlet part
  have hmax : ∀ g' : Vec d → Vec d, IsL2SolOn U g' →
      ⨍ x in U, (dot p (g' x) - linearRepresentative (a x) 0 (g' x)) ≤
        ⨍ x in U, (dot p (g x) - linearRepresentative (a x) 0 (g x)) := by
    intro g' hg'
    have hg'2 : MemLp g' 2 (volume.restrict U) := hg'.1
    have hk : IsL2SolOn U (fun x => g' x - g x) := by
      refine isL2SolOn_of_forall hU (hg'2.sub hg2) fun w G hw => ?_
      have hG2 : MemLp G 2 (volume.restrict U) := hw.2.1
      have e : (fun x => dot (g' x - g x) (G x)) =
          fun x => dot (g' x) (G x) - dot (g x) (G x) :=
        funext fun x => dot_sub_left_eq _ _ _
      rw [e, integral_sub (integrable_dot_of_memLp hg'2 hG2) (integrable_dot_of_memLp hg2 hG2),
        setIntegral_dot_eq_zero_of_isL2SolOn hg' hw, setIntegral_dot_eq_zero_of_isL2SolOn hg hw,
        sub_zero]
    have i1 : Integrable (fun x => dot p (g' x) - linearRepresentative (a x) 0 (g' x))
        (volume.restrict U) :=
      (integrable_dot_left_of_memLp hU hg'2 p).sub
        (a.integrable_linearRepresentative MemLp.zero hg'2)
    have i2 : Integrable (fun x => dot p (g x) - linearRepresentative (a x) 0 (g x))
        (volume.restrict U) :=
      (integrable_dot_left_of_memLp hU hg2 p).sub
        (a.integrable_linearRepresentative MemLp.zero hg2)
    have i3 : Integrable (fun x => dot (g' x - g x) ((a x)⁻¹.mulVec (g x) - p))
        (volume.restrict U) :=
      integrable_dot_of_memLp (hg'2.sub hg2) hf2
    have i4 : Integrable (fun x => linearRepresentative (a x) 0 (g' x - g x))
        (volume.restrict U) :=
      a.integrable_linearRepresentative MemLp.zero (hg'2.sub hg2)
    have hexp : ∀ᵐ x ∂(volume.restrict U),
        dot p (g' x) - linearRepresentative (a x) 0 (g' x) =
          dot p (g x) - linearRepresentative (a x) 0 (g x) -
            dot (g' x - g x) ((a x)⁻¹.mulVec (g x) - p) -
              linearRepresentative (a x) 0 (g' x - g x) := by
      filter_upwards [hsym] with x hx
      have h1 := linearRepresentative_zero_left_expand hx (g x) (g' x)
      have h2 : dot (g' x - g x) ((a x)⁻¹.mulVec (g x) - p) =
          dot (g' x - g x) ((a x)⁻¹.mulVec (g x)) - dot (g' x - g x) p := by
        unfold dot
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Pi.sub_apply]
        ring
      have h3 : dot (g' x - g x) p = dot p (g' x) - dot p (g x) := by
        unfold dot
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Pi.sub_apply]
        ring
      linarith
    have hI : ∫ x in U, (dot p (g' x) - linearRepresentative (a x) 0 (g' x)) =
        (∫ x in U, (dot p (g x) - linearRepresentative (a x) 0 (g x))) -
          (∫ x in U, dot (g' x - g x) ((a x)⁻¹.mulVec (g x) - p)) -
            ∫ x in U, linearRepresentative (a x) 0 (g' x - g x) := by
      have e1 := integral_sub (i2.sub i3) i4
      have e2 := integral_sub i2 i3
      simp only [Pi.sub_apply] at e1 e2
      rw [integral_congr_ae hexp, e1, e2]
    have hnn : 0 ≤ ∫ x in U, linearRepresentative (a x) 0 (g' x - g x) :=
      integral_nonneg fun x => by
        have := a.linearRepresentative_sub_dot_nonneg x 0 (g' x - g x)
        simpa [dot] using this
    rw [setAverage_eq_inv_mul, setAverage_eq_inv_mul, hI, hfv _ hk, sub_zero]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ hnn) (inv_nonneg.2 measureReal_nonneg)
  -- `a⁻¹g - p ∈ L²_sol(U)^⊥ = ∇(H¹₀(U))`, so `g = a(p + ∇v)` with `v ∈ H¹₀(U)`
  have hpot : IsL2Pot0On U (fun x => (a x)⁻¹.mulVec (g x) - p) :=
    isL2Pot0On_of_forall_isL2SolOn_of_isBounded hUb hf2 hfv
  obtain ⟨v, G, hv, hfG⟩ := exists_h01_of_isL2Pot0On hU hpot
  have hgG : ∀ᵐ x ∂(volume.restrict U), g x = (b x).mulVec (p + G x) := by
    filter_upwards [hab, hdet, hfG] with x hxb hd hxG
    have hxG' : (a x)⁻¹.mulVec (g x) - p = G x := hxG
    have hinv : (a x)⁻¹.mulVec (g x) = p + G x := by
      rw [← hxG']
      abel
    rw [← hxb, ← hinv, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hd, Matrix.one_mulVec]
  -- `g ∈ L²_sol(U)`: `v` solves the Dirichlet problem (1.12), so it is the minimizer of `μ(U, p)`
  have hsolve : SolvesDirichletProblem b U p v G := by
    refine ⟨hv, fun w h hw => ?_⟩
    rw [← setIntegral_dot_eq_zero_of_isL2SolOn hg hw]
    refine integral_congr_ae ?_
    filter_upwards [hgG] with x hx
    rw [hx, dot_comm']
  have hD : IsDirichletMinimizer b U p v G :=
    (isDirichletMinimizer_iff_solvesDirichletProblem b hU p v G).2 hsolve
  -- (1.12): the value of the Dirichlet part at `g` is `μ(U, p)`
  have hval : ⨍ x in U, (dot p (g x) - linearRepresentative (a x) 0 (g x)) =
      dirichletEnergy b U p := by
    rw [← a.average_dirichletPart_eq_of_isDirichletMinimizer b hU hab hD]
    refine average_congr ?_
    filter_upwards [hgG, hab] with x hx hxb
    rw [hx, hxb]
  -- the Neumann part is `μ*(U, q)` by (2.1)
  obtain ⟨Gd, hGpot, hGN⟩ := a.exists_dual_attained_of_isL2HodgeSet b hUH hab q
  -- (10.16): the supremum is the sum of the two suprema
  unfold doubleMuStar
  have hup : ∀ E ∈ {E : ℝ | ∃ V g : Vec d → Vec d, IsL2PotOn U V ∧ IsL2SolOn U g ∧
      E = ⨍ x in U, (dot q (V x) + dot p (g x) - linearRepresentative (a x) (V x) (g x))},
      E ≤ dirichletEnergy b U p + dualEnergy b U q := by
    rintro E ⟨V, g', hV, hg', rfl⟩
    rw [a.average_dual_integrand_eq_add b hU hab hV.1 hg'.1 q p, add_comm, ← hval]
    exact add_le_add (hmax g' hg')
      (a.average_dot_sub_linearRepresentative_le_dualEnergy b hU hU0 hab hV)
  have hmem : dirichletEnergy b U p + dualEnergy b U q ∈
      {E : ℝ | ∃ V g : Vec d → Vec d, IsL2PotOn U V ∧ IsL2SolOn U g ∧
        E = ⨍ x in U, (dot q (V x) + dot p (g x) - linearRepresentative (a x) (V x) (g x))} := by
    refine ⟨Gd, g, hGpot, hg, ?_⟩
    rw [a.average_dual_integrand_eq_add b hU hab hGpot.1 hg2 q p, hGN, hval]
    ring
  exact le_antisymm (csSup_le ⟨_, hmem⟩ hup) (le_csSup ⟨_, hup⟩ hmem)

/-- **The second equality of (10.17)** in positive dimension (Exercise 10.6) on a domain `D` of the
coarse-graining library: `doubleMuStar_eq_of_isL2HodgeSet` at `isL2HodgeSet_of_domain D`. -/
theorem doubleMuStar_eq_of_neZero [NeZero d] (D : _root_.Homogenization.Book.Ch02.Domain d)
    (hab : ∀ᵐ x ∂(volume.restrict (D : Set (Vec d))), a x = b x) (p q : Vec d) :
    a.doubleMuStar D q p = dirichletEnergy b D p + dualEnergy b D q :=
  a.doubleMuStar_eq_of_isL2HodgeSet b (isL2HodgeSet_of_domain D) hab p q

/-- **The second equality of (10.17) in dimension `0`**: all the quantities vanish. -/
theorem doubleMuStar_eq_of_dim_zero (a : GeneralCoefficientField 0 Λ) (b : CoefficientField 0 Λ)
    (U : Set (Vec 0)) (p q : Vec 0) :
    a.doubleMuStar U q p = dirichletEnergy b U p + dualEnergy b U q := by
  have hz : ∀ x y : Vec 0, dot x y = 0 := fun x y => by simp [dot]
  have hlr : ∀ (M : Mat 0) (x y : Vec 0), linearRepresentative M x y = 0 := fun M x y => by
    simp [linearRepresentative, hz]
  rw [← doubleMu_eq_of_dim_zero a b U p q]
  have hP : IsL2PotOn U (fun _ => (0 : Vec 0)) := (H1_zero U).isL2PotOn
  have hS : IsL2SolOn U (fun _ => (0 : Vec 0)) :=
    ⟨MemLp.zero, fun φ => by simp [_root_.Homogenization.vecDot]⟩
  have hP0 : IsL2Pot0On U (fun x => (fun _ => p) x - p) := by
    rw [show (fun x => (fun _ => p) x - p) = fun _ => (0 : Vec 0) from Subsingleton.elim _ _]
    exact (H01_zero U).isL2Pot0On
  have hS0 : IsL2Sol0On U (fun x => (fun _ => q) x - q) := by
    rw [show (fun x => (fun _ => q) x - q) = fun _ => (0 : Vec 0) from Subsingleton.elim _ _]
    exact ⟨MemLp.zero, fun φ => by simp [_root_.Homogenization.vecDot]⟩
  unfold doubleMuStar doubleMu
  simp only [hz, hlr, add_zero, sub_zero, MeasureTheory.average_zero]
  have h1 : sSup {E : ℝ | ∃ V g : Vec 0 → Vec 0, IsL2PotOn U V ∧ IsL2SolOn U g ∧ E = 0} = 0 :=
    le_antisymm (csSup_le ⟨_, _, _, hP, hS, rfl⟩ (by rintro E ⟨-, -, -, -, rfl⟩; exact le_rfl))
      (le_csSup ⟨0, by rintro E ⟨-, -, -, -, rfl⟩; exact le_rfl⟩ ⟨_, _, hP, hS, rfl⟩)
  have h2 : sInf {E : ℝ | ∃ V h : Vec 0 → Vec 0, IsL2Pot0On U (fun x => V x - p) ∧
      IsL2Sol0On U (fun x => h x - q) ∧ E = 0} = 0 :=
    le_antisymm (csInf_le ⟨0, by rintro E ⟨-, -, -, -, rfl⟩; exact le_rfl⟩ ⟨_, _, hP0, hS0, rfl⟩)
      (le_csInf ⟨_, _, _, hP0, hS0, rfl⟩ (by rintro E ⟨-, -, -, -, rfl⟩; exact le_rfl))
  rw [h1, h2]

/-- **The second equality of (10.17)** (Exercise 10.6) on a set `U` with `IsL2HodgeSet U`, in every
dimension. -/
theorem doubleMuStar_eq_add_of_isL2HodgeSet (hUH : IsL2HodgeSet U)
    (hab : ∀ᵐ x ∂(volume.restrict U), a x = b x) (p q : Vec d) :
    a.doubleMuStar U q p = dirichletEnergy b U p + dualEnergy b U q := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact doubleMuStar_eq_of_dim_zero a b U p q
  · have : NeZero d := ⟨hd.ne'⟩
    exact a.doubleMuStar_eq_of_isL2HodgeSet b hUH hab p q

/-- **The second equality of (10.17)** (Exercise 10.6): if `a = b` a.e. in `D` for a symmetric
field `b`, then `μ*(D, q, p) = μ(D, p) + μ*(D, q)`. -/
theorem doubleMuStar_eq_add_of_ae_eq (D : _root_.Homogenization.Book.Ch02.Domain d)
    (hab : ∀ᵐ x ∂(volume.restrict (D : Set (Vec d))), a x = b x) (p q : Vec d) :
    a.doubleMuStar D q p = dirichletEnergy b D p + dualEnergy b D q := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact doubleMuStar_eq_of_dim_zero a b _ p q
  · have : NeZero d := ⟨hd.ne'⟩
    exact a.doubleMuStar_eq_of_neZero b D hab p q

end GeneralCoefficientField

/-- **Lemma 10.5** (AKM) on a set `U` with `IsL2HodgeSet U` (bounded, open, nonempty,
`L²_sol,0(U)^⊥ ⊆ L²_pot(U)`): `μ(U, p, q) = μ(U, p) + μ*(U, q) = μ*(U, q, p)`, (10.17), for a field
`a` of (10.2) equal a.e. in `U` to a symmetric field `b` of `Ω`. The first equality is (10.17) for
`μ(U, p, q)` of (10.15) and the second one is Exercise 10.6, for `μ*(U, q, p)` of (10.16). -/
theorem lemma_10_5_of_isL2HodgeSet (a : GeneralCoefficientField d Λ) (b : CoefficientField d Λ)
    {U : Set (Vec d)} (hU : IsL2HodgeSet U)
    (hab : ∀ᵐ x ∂(volume.restrict U), a x = b x) (p q : Vec d) :
    a.doubleMu U p q = dirichletEnergy b U p + dualEnergy b U q ∧
      a.doubleMuStar U q p = dirichletEnergy b U p + dualEnergy b U q :=
  ⟨a.doubleMu_eq_add_of_isL2HodgeSet b hU hab p q,
    a.doubleMuStar_eq_add_of_isL2HodgeSet b hU hab p q⟩

/-- **Lemma 10.5** (AKM): `μ(U, p, q) = μ(U, p) + μ*(U, q) = μ*(U, q, p)`, (10.17), on a domain
`D` of the coarse-graining library (a nonempty bounded open convex set), for a field `a` of (10.2)
which is symmetric a.e. in `D`. The single-variable quantities `μ(D, p)` (1.7) and `μ*(D, q)` (2.1)
are defined for symmetric fields only, so the symmetry of `a` a.e. in `D` is expressed through a
symmetric field `b` of `Ω` with `a = b` a.e. in `D`. The first equality is (10.17) for
`μ(D, p, q)` of (10.15) and the second one is Exercise 10.6, for `μ*(D, q, p)` of (10.16). -/
theorem lemma_10_5 (a : GeneralCoefficientField d Λ) (b : CoefficientField d Λ)
    (D : _root_.Homogenization.Book.Ch02.Domain d)
    (hab : ∀ᵐ x ∂(volume.restrict (D : Set (Vec d))), a x = b x) (p q : Vec d) :
    a.doubleMu D p q = dirichletEnergy b D p + dualEnergy b D q ∧
      a.doubleMuStar D q p = dirichletEnergy b D p + dualEnergy b D q :=
  ⟨a.doubleMu_eq_add_of_ae_eq b D hab p q,
    a.doubleMuStar_eq_add_of_ae_eq b D hab p q⟩

end QSH
