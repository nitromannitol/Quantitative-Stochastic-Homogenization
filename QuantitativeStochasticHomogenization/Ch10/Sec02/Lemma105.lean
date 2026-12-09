import QuantitativeStochasticHomogenization.Ch10.Sec02.Lemma109
import QuantitativeStochasticHomogenization.Ch01.Sec02.DirichletMinimizer
import QuantitativeStochasticHomogenization.Ch02.Sec01.DefectTrials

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

The proof follows the printed one. For a symmetric matrix `M`, the quadratic form (10.7) splits as
`A(p, q) = A(p, 0) + A(0, q)` with `A(p, 0) = ½ p·M p` and `A(0, q) = ½ q·M⁻¹ q`, so that both
(10.15) and (10.16) split into a Dirichlet part and a Neumann part. The Dirichlet part
(`inf_{v ∈ ℓ_p + H¹₀} ⨍ ½ ∇v·a∇v` in (10.15), `sup_g ⨍ p·g - ½ g·a⁻¹g` in (10.16)) is `μ(U, p)` and
the Neumann part is `μ*(U, q)`. Both identifications use the first variations of the minimizer
of (1.7) and of the maximizer of (2.1) and the pointwise inequality `A(G, g) ≥ g·G`
(Young's inequality (10.10)): a solenoidal field `g ∈ q + L²_sol,0` is tested against gradients of
`H¹(U)` functions, a solenoidal field of `L²_sol` against gradients of `H¹₀(U)` functions, and the
fields `a∇u` (for the maximizer `u` of (2.1)) and `a(p + ∇v)` (for the minimizer `v` of (1.7)) are
admissible and attain equality in `A(G, g) ≥ g·G`. This replaces the orthogonal decomposition
`L²_sol,0(U)^⊥ = ∇(H¹(U))` of the book.
-/

open MeasureTheory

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

/-- **Lower bound for the Neumann part**: `μ*(U, q) ≤ ⨍_U A(0, h)` for `h ∈ q + L²_sol,0(U)`. -/
theorem GeneralCoefficientField.dualEnergy_le_average_linearRepresentative_zero
    (hU : volume U ≠ ⊤) (hab : ∀ᵐ x ∂(volume.restrict U), a x = b x) {q : Vec d}
    {h : Vec d → Vec d} (hh : IsL2Sol0On U (fun x => h x - q)) :
    dualEnergy b U q ≤ ⨍ x in U, linearRepresentative (a x) 0 (h x) := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hU
  have hh1 : MemLp (fun x => h x - q) 2 (volume.restrict U) := hh.1
  have hh2 : MemLp h 2 (volume.restrict U) := memLp_of_sub_const hh1
  refine csSup_le ⟨_, _, _, H1_zero U, rfl⟩ ?_
  rintro E ⟨u, G, hG, rfl⟩
  have hG2 : MemLp G 2 (volume.restrict U) := hG.2.1
  have i1 : Integrable (fun x => linearRepresentative (a x) 0 (h x)) (volume.restrict U) :=
    a.integrable_linearRepresentative MemLp.zero hh2
  have i2 : Integrable (fun x => dot (h x - q) (G x)) (volume.restrict U) :=
    integrable_dot_of_memLp hh1 hG2
  have i3 : Integrable (fun x => -(1 / 2 : ℝ) * dot (G x) ((b x).mulVec (G x)) + dot q (G x))
      (volume.restrict U) :=
    ((integrable_dot_mulVec_of_memLp b hG2 hG2).const_mul _).add
      (integrable_dot_left_of_memLp hU hG2 q)
  have hzero : ⨍ x in U, dot (h x - q) (G x) = 0 := by
    rw [setAverage_eq_inv_mul, setIntegral_dot_eq_zero_of_isL2Sol0On hh hG, mul_zero]
  unfold dualTrialEnergy
  calc _ ≤ ⨍ x in U, (linearRepresentative (a x) 0 (h x) - dot (h x - q) (G x)) := by
        refine setAverage_mono_of_ae i3 (i1.sub i2) ?_
        filter_upwards [hab, ae_transpose_eq_of_ae_eq a b hab] with x hx hs
        have hw := a.linearRepresentative_sub_dot_nonneg x (G x) (h x)
        have hsplit := linearRepresentative_split_of_transpose_eq hs (G x) (h x)
        have hz := linearRepresentative_zero_right_of_transpose_eq hs (G x)
        have hz' : (1 / 2 : ℝ) * dot (G x) ((a x).mulVec (G x)) =
            (1 / 2 : ℝ) * dot (G x) ((b x).mulVec (G x)) := by rw [hx]
        have hdq := dot_sub_left_eq (h x) q (G x)
        linarith
    _ = ⨍ x in U, linearRepresentative (a x) 0 (h x) := by
        rw [setAverage_sub_of_integrable i1 i2, hzero, sub_zero]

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

/-- **Upper bound for the Dirichlet part**: `⨍_U (p·g - A(0, g)) ≤ μ(U, p)` for `g ∈ L²_sol(U)`. -/
theorem GeneralCoefficientField.average_dot_sub_linearRepresentative_zero_le_dirichletEnergy
    (hU : volume U ≠ ⊤) (hab : ∀ᵐ x ∂(volume.restrict U), a x = b x) {p : Vec d}
    {g : Vec d → Vec d} (hg : IsL2SolOn U g) :
    ⨍ x in U, (dot p (g x) - linearRepresentative (a x) 0 (g x)) ≤ dirichletEnergy b U p := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hU
  have hg2 : MemLp g 2 (volume.restrict U) := hg.1
  refine le_csInf ⟨_, _, _, H01_zero U, rfl⟩ ?_
  rintro E ⟨w, gw, hw, rfl⟩
  have hgw : MemLp gw 2 (volume.restrict U) := hw.2.1
  have i1 : Integrable (fun x => dot p (g x)) (volume.restrict U) :=
    integrable_dot_left_of_memLp hU hg2 p
  have i2 : Integrable (fun x => linearRepresentative (a x) 0 (g x)) (volume.restrict U) :=
    a.integrable_linearRepresentative MemLp.zero hg2
  have i3 : Integrable (fun x => (1 / 2 : ℝ) * dot (p + gw x) ((b x).mulVec (p + gw x)))
      (volume.restrict U) :=
    integrable_energyDensity b hU p hgw
  have i4 : Integrable (fun x => dot (g x) (gw x)) (volume.restrict U) :=
    integrable_dot_of_memLp hg2 hgw
  have hz : ⨍ x in U, dot (g x) (gw x) = 0 := by
    rw [setAverage_eq_inv_mul, setIntegral_dot_eq_zero_of_isL2SolOn hg hw, mul_zero]
  calc _ ≤ ⨍ x in U, ((1 / 2 : ℝ) * dot (p + gw x) ((b x).mulVec (p + gw x)) - dot (g x) (gw x)) := by
        refine setAverage_mono_of_ae (i1.sub i2) (i3.sub i4) ?_
        filter_upwards [hab, ae_transpose_eq_of_ae_eq a b hab] with x hx hs
        have hw1 := a.linearRepresentative_sub_dot_nonneg x (p + gw x) (g x)
        have hsplit := linearRepresentative_split_of_transpose_eq hs (p + gw x) (g x)
        have hz := linearRepresentative_zero_right_of_transpose_eq hs (p + gw x)
        have hz' : (1 / 2 : ℝ) * dot (p + gw x) ((a x).mulVec (p + gw x)) =
            (1 / 2 : ℝ) * dot (p + gw x) ((b x).mulVec (p + gw x)) := by rw [hx]
        have hdp : dot (g x) (p + gw x) = dot p (g x) + dot (g x) (gw x) := by
          rw [dot_add_right_eq, dot_comm' (g x) p]
        linarith
    _ = _ := by rw [setAverage_sub_of_integrable i3 i4, hz, sub_zero]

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
  have hfv : ∫ x in U, dot (gD x) ((b x).mulVec (p + gD x)) = 0 :=
    hD.integral_dot_eq_zero hU hD.1
  have i3 : Integrable (fun x => (1 / 2 : ℝ) * dot (p + gD x) ((b x).mulVec (p + gD x)))
      (volume.restrict U) :=
    integrable_energyDensity b hU p hgD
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
  · have i4 : Integrable (fun x => dot (gD x) ((b x).mulVec (p + gD x))) (volume.restrict U) :=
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

/-- **Attainment in the Neumann part**: the maximizer of (2.1) gives the field `G = ∇u` of
`L²_pot(U)` with `⨍_U (q·G - A(G, 0)) = μ*(U, q)` and the field `h = a G` of `q + L²_sol,0(U)`
with `⨍_U A(0, h) = μ*(U, q)`. -/
theorem GeneralCoefficientField.exists_dual_attained
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U) (hUc : Convex ℝ U) (hne : U.Nonempty)
    (hab : ∀ᵐ x ∂(volume.restrict U), a x = b x) (q : Vec d) :
    ∃ G : Vec d → Vec d, IsL2PotOn U G ∧
      IsL2Sol0On U (fun x => (a x).mulVec (G x) - q) ∧
      ⨍ x in U, (dot q (G x) - linearRepresentative (a x) (G x) 0) = dualEnergy b U q ∧
      ⨍ x in U, linearRepresentative (a x) 0 ((a x).mulVec (G x)) = dualEnergy b U q := by
  have hU : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have hU0 : volume U ≠ 0 := (hUo.measure_pos volume hne).ne'
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hU
  obtain ⟨u, G, hmax⟩ := exists_isDualMaximizer b hUo hUb hUc hne q
  have hG2 : MemLp G 2 (volume.restrict U) := hmax.1.2.1
  have hfv : ∀ (w : Vec d → ℝ) (h' : Vec d → Vec d), H1 U w h' →
      ∫ x in U, dot (h' x) ((b x).mulVec (G x)) = ∫ x in U, dot q (h' x) :=
    fun w h' hw => hmax.setIntegral_dot_eq hU0 hU hw
  refine ⟨G, hmax.1.isL2PotOn, ?_, ?_, ?_⟩
  · refine isL2Sol0On_of_forall hU ((a.memLp_mulVec hG2).sub (memLp_const q)) fun w h' hw => ?_
    have hh2 : MemLp h' 2 (volume.restrict U) := hw.2.1
    have i1 : Integrable (fun x => dot ((a x).mulVec (G x)) (h' x)) (volume.restrict U) :=
      integrable_dot_of_memLp (a.memLp_mulVec hG2) hh2
    have i2 : Integrable (fun x => dot q (h' x)) (volume.restrict U) :=
      integrable_dot_left_of_memLp hU hh2 q
    have e1 : ∫ x in U, dot ((a x).mulVec (G x)) (h' x) = ∫ x in U, dot q (h' x) := by
      rw [← hfv w h' hw]
      refine integral_congr_ae ?_
      filter_upwards [hab] with x hx
      rw [hx, dot_comm']
    have e2 : (fun x => dot ((a x).mulVec (G x) - q) (h' x)) =
        fun x => dot ((a x).mulVec (G x)) (h' x) - dot q (h' x) := by
      funext x
      exact dot_sub_left_eq _ _ _
    rw [e2, integral_sub i1 i2, e1, sub_self]
  · rw [← hmax.2]
    unfold dualTrialEnergy
    refine average_congr ?_
    filter_upwards [hab, ae_transpose_eq_of_ae_eq a b hab] with x hx hs
    rw [linearRepresentative_zero_right_of_transpose_eq hs, hx]
    ring
  · have j1 : Integrable (fun x => dot (G x) ((b x).mulVec (G x))) (volume.restrict U) :=
      integrable_dot_mulVec_of_memLp b hG2 hG2
    have j2 : Integrable (fun x => dot q (G x)) (volume.restrict U) :=
      integrable_dot_left_of_memLp hU hG2 q
    have hq : ⨍ x in U, dot q (G x) = ⨍ x in U, dot (G x) ((b x).mulVec (G x)) := by
      simp only [setAverage_eq_inv_mul]
      rw [hfv u G hmax.1]
    have hdual : dualEnergy b U q = -(1 / 2 : ℝ) * (⨍ x in U, dot (G x) ((b x).mulVec (G x))) +
        ⨍ x in U, dot q (G x) := by
      rw [← hmax.2]
      unfold dualTrialEnergy
      rw [setAverage_add_of_integrable (j1.const_mul _) j2, setAverage_const_mul']
    have hflux : ⨍ x in U, linearRepresentative (a x) 0 ((a x).mulVec (G x)) =
        ⨍ x in U, (1 / 2 : ℝ) * dot (G x) ((b x).mulVec (G x)) := by
      refine average_congr ?_
      filter_upwards [hab, ae_transpose_eq_of_ae_eq a b hab] with x hx hs
      have hw := a.linearRepresentative_mulVec_sub_dot x (G x)
      have hsplit := linearRepresentative_split_of_transpose_eq hs (G x) ((a x).mulVec (G x))
      have hz := linearRepresentative_zero_right_of_transpose_eq hs (G x)
      have hz' : (1 / 2 : ℝ) * dot (G x) ((a x).mulVec (G x)) =
          (1 / 2 : ℝ) * dot (G x) ((b x).mulVec (G x)) := by rw [hx]
      have hc : dot ((a x).mulVec (G x)) (G x) = dot (G x) ((a x).mulVec (G x)) :=
        dot_comm' _ _
      have hx2 : dot (G x) ((a x).mulVec (G x)) = dot (G x) ((b x).mulVec (G x)) := by rw [hx]
      linarith
    rw [hflux, setAverage_const_mul', hdual, hq]
    ring

end Splitting

/-! ## Lemma 10.5 -/

namespace GeneralCoefficientField

variable (a : GeneralCoefficientField d Λ) (b : CoefficientField d Λ) {U : Set (Vec d)}

/-- **The first equality of (10.17)** on a bounded open convex nonempty set: if `a = b` a.e. in `U`
for a symmetric field `b`, then `μ(U, p, q) = μ(U, p) + μ*(U, q)`. -/
theorem doubleMu_eq_of_isOpen (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    (hUc : Convex ℝ U) (hne : U.Nonempty) (hab : ∀ᵐ x ∂(volume.restrict U), a x = b x)
    (p q : Vec d) : a.doubleMu U p q = dirichletEnergy b U p + dualEnergy b U q := by
  have hU : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have hU0 : volume U ≠ 0 := (hUo.measure_pos volume hne).ne'
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hU
  unfold doubleMu
  have hlow : ∀ E ∈ {E : ℝ | ∃ V h : Vec d → Vec d, IsL2Pot0On U (fun x => V x - p) ∧
      IsL2Sol0On U (fun x => h x - q) ∧
        E = ⨍ x in U, linearRepresentative (a x) (V x) (h x)},
      dirichletEnergy b U p + dualEnergy b U q ≤ E := by
    rintro E ⟨V, h, hV, hh, rfl⟩
    have hV1 : MemLp (fun x => V x - p) 2 (volume.restrict U) := hV.1
    have hh1 : MemLp (fun x => h x - q) 2 (volume.restrict U) := hh.1
    rw [a.average_linearRepresentative_eq_add b hab (memLp_of_sub_const hV1)
      (memLp_of_sub_const hh1)]
    exact add_le_add (a.dirichletEnergy_le_average_linearRepresentative b hU hab hV)
      (a.dualEnergy_le_average_linearRepresentative_zero b hU hab hh)
  obtain ⟨gD, hgDpot, hgD2, -, hgD1, -⟩ := a.exists_dirichlet_attained b hUb hU0 hab p
  obtain ⟨G, hGpot, hGsol0, -, hG2⟩ := a.exists_dual_attained b hUo hUb hUc hne hab q
  have hGm : MemLp G 2 (volume.restrict U) := hGpot.1
  have hpg : MemLp (fun x => p + gD x) 2 (volume.restrict U) := (memLp_const p).add hgD2
  have hmem : dirichletEnergy b U p + dualEnergy b U q ∈
      {E : ℝ | ∃ V h : Vec d → Vec d, IsL2Pot0On U (fun x => V x - p) ∧
        IsL2Sol0On U (fun x => h x - q) ∧
          E = ⨍ x in U, linearRepresentative (a x) (V x) (h x)} := by
    refine ⟨fun x => p + gD x, fun x => (a x).mulVec (G x), hgDpot, hGsol0, ?_⟩
    rw [a.average_linearRepresentative_eq_add b hab hpg (a.memLp_mulVec hGm), hgD1, hG2]
  exact le_antisymm (csInf_le ⟨_, hlow⟩ hmem) (le_csInf ⟨_, hmem⟩ hlow)

/-- **The second equality of (10.17)** on a bounded open convex nonempty set (Exercise 10.6): if
`a = b` a.e. in `U` for a symmetric field `b`, then `μ*(U, q, p) = μ(U, p) + μ*(U, q)`. -/
theorem doubleMuStar_eq_of_isOpen (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    (hUc : Convex ℝ U) (hne : U.Nonempty) (hab : ∀ᵐ x ∂(volume.restrict U), a x = b x)
    (p q : Vec d) : a.doubleMuStar U q p = dirichletEnergy b U p + dualEnergy b U q := by
  have hU : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have hU0 : volume U ≠ 0 := (hUo.measure_pos volume hne).ne'
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hU
  unfold doubleMuStar
  have hup : ∀ E ∈ {E : ℝ | ∃ V g : Vec d → Vec d, IsL2PotOn U V ∧ IsL2SolOn U g ∧
      E = ⨍ x in U, (dot q (V x) + dot p (g x) - linearRepresentative (a x) (V x) (g x))},
      E ≤ dirichletEnergy b U p + dualEnergy b U q := by
    rintro E ⟨V, g, hV, hg, rfl⟩
    have hV2 : MemLp V 2 (volume.restrict U) := hV.1
    have hg2 : MemLp g 2 (volume.restrict U) := hg.1
    rw [a.average_dual_integrand_eq_add b hU hab hV2 hg2 q p, add_comm]
    exact add_le_add
      (a.average_dot_sub_linearRepresentative_zero_le_dirichletEnergy b hU hab hg)
      (a.average_dot_sub_linearRepresentative_le_dualEnergy b hU hU0 hab hV)
  obtain ⟨gD, hgDpot, hgD2, hgDsol, -, hgD1⟩ := a.exists_dirichlet_attained b hUb hU0 hab p
  obtain ⟨G, hGpot, -, hGN, -⟩ := a.exists_dual_attained b hUo hUb hUc hne hab q
  have hGm : MemLp G 2 (volume.restrict U) := hGpot.1
  have hpg : MemLp (fun x => p + gD x) 2 (volume.restrict U) := (memLp_const p).add hgD2
  have hmem : dirichletEnergy b U p + dualEnergy b U q ∈
      {E : ℝ | ∃ V g : Vec d → Vec d, IsL2PotOn U V ∧ IsL2SolOn U g ∧
        E = ⨍ x in U, (dot q (V x) + dot p (g x) - linearRepresentative (a x) (V x) (g x))} := by
    refine ⟨G, fun x => (a x).mulVec (p + gD x), hGpot, hgDsol, ?_⟩
    rw [a.average_dual_integrand_eq_add b hU hab hGm (a.memLp_mulVec hpg) q p, hgD1, hGN]
    ring
  exact le_antisymm (csSup_le ⟨_, hmem⟩ hup) (le_csSup ⟨_, hup⟩ hmem)

end GeneralCoefficientField

/-- ROUTE DEVIATION (rework pending, lc-coord 2026-12-08T20:37Z): the minimizer `h` of the Neumann part over `q + L²_sol,0(U)`, `L²_sol,0(U)^⊥ = ∇H¹(U)`, the Neumann problem (2.2), (2.16) at `p = 0` and (2.19) (AKM 24625-24645) replaced by the maximizer of (2.1) and its first variation, with a lower bound by Young's inequality (10.10); the printed step is correct.

**Lemma 10.5** (AKM): `μ(U, p, q) = μ(U, p) + μ*(U, q) = μ*(U, q, p)`, (10.17), on a domain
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
  ⟨a.doubleMu_eq_of_isOpen b D.isDomain.1 D.isBoundedDomain.isBounded
      D.isDomain.2.2 D.nonempty hab p q,
    a.doubleMuStar_eq_of_isOpen b D.isDomain.1 D.isBoundedDomain.isBounded
      D.isDomain.2.2 D.nonempty hab p q⟩

end QSH
