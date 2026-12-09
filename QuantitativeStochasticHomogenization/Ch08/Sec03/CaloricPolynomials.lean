import QuantitativeStochasticHomogenization.Ch08.Sec03.Lemma89
import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricAffinePolynomial

/-!
# The caloric polynomials `Ā_k(Q_∞)` and the statements of Lemma 8.11 for every `k`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 8.3, (8.30)–(8.35) and Lemma 8.11. The space `Ā_k(Q_∞)` of the book is, by (8.31), the
space of `ā`-caloric polynomials of parabolic degree at most `k`. It is defined here as that space
of polynomials, `caloricPolys A k`:

* a space-time polynomial is an element `P` of `MvPolynomial (Option (Fin d)) ℝ`, the variable
  `none` being time (as in `affineCaloricPolynomial`); its parabolic degree is the total degree of
  `P(t², x)`, that is of the image of `P` under the substitution `t ↦ t²` (`parabolicDegree`);
* it is `A`-caloric when `∂ₜ p - ∑ᵢⱼ Aᵢⱼ ∂ᵢⱼ p = 0` pointwise on `ℝ^d × ℝ` (`caloricResidual`); for a
  polynomial this is the weak equation on every cylinder (`caloricPolys_weakSolution_statement`).

`caloricFlatness A k u r` is `inf_{p ∈ Ā_k} ‖u - p‖_{L̲²(Q_r)}`, the quantity of (8.35).

Proved here: the basic facts (`const_mem_caloricPolys`, `caloricPolys_mono`, the flatness bounds),
the closure of `Ā_k` under linear combinations (`const_mul_add_mem_caloricPolys` and its cases) with
the smoothness of polynomials (`contDiff_evalSpaceTime`), and the case `k = 1`: the caloric
polynomials of parabolic degree at most one are the spatially affine functions
(`caloricPolys_one_eq_affine`; the time variable has parabolic degree two), so the flatness is
`caloricAffineFlatness` (`caloricFlatness_one`) and Lemma 8.11 for `k = 1` is `lemma_8_11_one`
(`lemma_8_11_statement_one`).

Recorded as `Prop`s, proved later:

* `caloricPolyApproximation_statement`: (8.33) for every `k`, for a constant symmetric `A`, as
  printed (`s ∈ (0, r/2]`); `caloricPolyApproximation_small_statement`: the same at small ratios
  `s ≤ θ₀ r`, the form used by Lemma 8.11 (`exists_affine_ae_caloric_const_estimate` is the case
  `k = 1`);
* `lemma_8_11_statement` (every `k`, `α > 0`, the form of `lemma_8_11_one`) and
  `lemma_8_11_zero_statement` (`α = 0`, `K ≥ 1`, as printed);
* `caloricPolys_weakSolution_statement` and `caloricPolys_heatSpan_statement` (8.32).
-/

open MeasureTheory Set

noncomputable section

namespace QSH

variable {d : ℕ}

section CaloricPolynomials

/-- The substitution `t ↦ t²` on the variables of a space-time polynomial (`none` is time). -/
def parabolicSubstitution (d : ℕ) : Option (Fin d) → MvPolynomial (Option (Fin d)) ℝ
  | none => MvPolynomial.X none ^ 2
  | some i => MvPolynomial.X (some i)

/-- The parabolic degree of a space-time polynomial: the total degree of `(t, x) ↦ P(t², x)`. -/
def parabolicDegree (P : MvPolynomial (Option (Fin d)) ℝ) : ℕ :=
  (MvPolynomial.bind₁ (parabolicSubstitution d) P).totalDegree

/-- The function `(x, t) ↦ P(t, x)` of a space-time polynomial. -/
def evalSpaceTime (P : MvPolynomial (Option (Fin d)) ℝ) (z : Vec d × ℝ) : ℝ :=
  MvPolynomial.eval (fun i => i.elim z.2 z.1) P

/-- The pointwise caloric residual `∂ₜ p - ∑ᵢⱼ Aᵢⱼ ∂ᵢⱼ p` of a space-time function. -/
def caloricResidual (A : Mat d) (p : Vec d × ℝ → ℝ) (z : Vec d × ℝ) : ℝ :=
  PDE.parTimeDeriv p z -
    ∑ i, ∑ j, A i j * PDE.euclideanCoordSecondDeriv i j (fun y => p (y, z.2)) z.1

/-- **The space `Ā_k(Q_∞)` of (8.31)**: the `A`-caloric polynomials of parabolic degree at most
`k`, as functions on `ℝ^d × ℝ`. -/
def caloricPolys (A : Mat d) (k : ℕ) : Set (Vec d × ℝ → ℝ) :=
  {p | (∃ P : MvPolynomial (Option (Fin d)) ℝ, parabolicDegree P ≤ k ∧
      ∀ z, p z = evalSpaceTime P z) ∧ ∀ z, caloricResidual A p z = 0}

theorem const_mem_caloricPolys (A : Mat d) (k : ℕ) (c : ℝ) :
    (fun _ : Vec d × ℝ => c) ∈ caloricPolys A k := by
  refine ⟨⟨MvPolynomial.C c, ?_, fun z => ?_⟩, fun z => ?_⟩
  · simp [parabolicDegree]
  · simp [evalSpaceTime]
  · have h : ∀ i : Fin d, PDE.euclideanCoordDeriv i (fun _ : Vec d => c) = fun _ => 0 :=
      fun i => by
        funext y
        show fderiv ℝ (fun _ : Vec d => c) y (PDE.basisVec i) = 0
        simp
    simp [caloricResidual, PDE.parTimeDeriv, PDE.euclideanCoordSecondDeriv, h]

theorem zero_mem_caloricPolys (A : Mat d) (k : ℕ) :
    (fun _ : Vec d × ℝ => (0 : ℝ)) ∈ caloricPolys A k :=
  const_mem_caloricPolys A k 0

/-- The spaces `Ā_k` increase with `k`. -/
theorem caloricPolys_mono (A : Mat d) {k l : ℕ} (h : k ≤ l) :
    caloricPolys A k ⊆ caloricPolys A l := by
  rintro p ⟨⟨P, hP, hPe⟩, hc⟩
  exact ⟨⟨P, hP.trans h, hPe⟩, hc⟩


/-! ### Smoothness and closure under linear combinations -/

/-- A space-time polynomial is a smooth function. -/
theorem contDiff_evalSpaceTime (P : MvPolynomial (Option (Fin d)) ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (evalSpaceTime P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have h : evalSpaceTime (MvPolynomial.C a : MvPolynomial (Option (Fin d)) ℝ) = fun _ => a :=
      funext fun z => by simp [evalSpaceTime]
    rw [h]
    exact contDiff_const
  | add P Q hP hQ =>
    have h : evalSpaceTime (P + Q) = fun z => evalSpaceTime P z + evalSpaceTime Q z :=
      funext fun z => by simp [evalSpaceTime]
    rw [h]
    exact hP.add hQ
  | mul_X P i hP =>
    have h : evalSpaceTime (P * MvPolynomial.X i) =
        fun z => evalSpaceTime P z * i.elim z.2 z.1 :=
      funext fun z => by simp [evalSpaceTime]
    rw [h]
    refine hP.mul ?_
    cases i with
    | none => exact contDiff_snd
    | some j => exact (contDiff_apply ℝ ℝ j).comp contDiff_fst

private theorem fderiv_const_mul_add_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G : E → ℝ} {x : E} (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) (c : ℝ)
    (v : E) : fderiv ℝ (fun y => c * F y + G y) x v = c * fderiv ℝ F x v + fderiv ℝ G x v := by
  rw [show (fun y => c * F y + G y) = (fun y => c * F y) + G from rfl,
    ((hF.hasFDerivAt.const_mul c).add hG.hasFDerivAt).fderiv]
  simp

/-- The caloric residual is linear on `C²` functions. -/
theorem caloricResidual_const_mul_add (A : Mat d) {f g : Vec d × ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 2 g) (c : ℝ) (z : Vec d × ℝ) :
    caloricResidual A (fun w => c * f w + g w) z =
      c * caloricResidual A f z + caloricResidual A g z := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hg1 : Differentiable ℝ g := hg.differentiable (by norm_num)
  have htime : PDE.parTimeDeriv (fun w => c * f w + g w) z =
      c * PDE.parTimeDeriv f z + PDE.parTimeDeriv g z :=
    fderiv_const_mul_add_apply (hf1 z) (hg1 z) c _
  have hsl : ContDiff ℝ 2 (fun y : Vec d => (y, z.2)) := contDiff_id.prodMk contDiff_const
  have hfs : ContDiff ℝ 2 (fun y => f (y, z.2)) := hf.comp hsl
  have hgs : ContDiff ℝ 2 (fun y => g (y, z.2)) := hg.comp hsl
  have hfs1 : Differentiable ℝ (fun y => f (y, z.2)) := hfs.differentiable (by norm_num)
  have hgs1 : Differentiable ℝ (fun y => g (y, z.2)) := hgs.differentiable (by norm_num)
  have hd1 : ∀ i, PDE.euclideanCoordDeriv i (fun y => c * f (y, z.2) + g (y, z.2)) =
      fun y => c * PDE.euclideanCoordDeriv i (fun y => f (y, z.2)) y +
        PDE.euclideanCoordDeriv i (fun y => g (y, z.2)) y := fun i => funext fun y =>
    fderiv_const_mul_add_apply (hfs1 y) (hgs1 y) c _
  have hD : ∀ (u : Vec d → ℝ), ContDiff ℝ 2 u → ∀ i,
      Differentiable ℝ (PDE.euclideanCoordDeriv i u) := fun u hu i =>
    ((hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable
      (by norm_num)
  have hsec : ∀ i j, PDE.euclideanCoordSecondDeriv i j (fun y => c * f (y, z.2) + g (y, z.2)) z.1 =
      c * PDE.euclideanCoordSecondDeriv i j (fun y => f (y, z.2)) z.1 +
        PDE.euclideanCoordSecondDeriv i j (fun y => g (y, z.2)) z.1 := fun i j => by
    unfold PDE.euclideanCoordSecondDeriv
    rw [hd1 i]
    exact fderiv_const_mul_add_apply (hD _ hfs i z.1) (hD _ hgs i z.1) c _
  have hsum : ∑ i, ∑ j, A i j *
      PDE.euclideanCoordSecondDeriv i j (fun y => c * f (y, z.2) + g (y, z.2)) z.1 =
      c * ∑ i, ∑ j, A i j * PDE.euclideanCoordSecondDeriv i j (fun y => f (y, z.2)) z.1 +
        ∑ i, ∑ j, A i j * PDE.euclideanCoordSecondDeriv i j (fun y => g (y, z.2)) z.1 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hsec i j]
    ring
  unfold caloricResidual
  beta_reduce
  rw [htime, hsum]
  ring

/-- **`Ā_k` is closed under linear combinations**: `c p + q ∈ Ā_k` for `p, q ∈ Ā_k`. -/
theorem const_mul_add_mem_caloricPolys {A : Mat d} {k : ℕ} {p q : Vec d × ℝ → ℝ}
    (hp : p ∈ caloricPolys A k) (hq : q ∈ caloricPolys A k) (c : ℝ) :
    (fun z => c * p z + q z) ∈ caloricPolys A k := by
  obtain ⟨⟨P, hP, hPe⟩, hpc⟩ := hp
  obtain ⟨⟨Q, hQ, hQe⟩, hqc⟩ := hq
  refine ⟨⟨MvPolynomial.C c * P + Q, ?_, fun z => ?_⟩, fun z => ?_⟩
  · unfold parabolicDegree
    rw [map_add, map_mul, MvPolynomial.bind₁_C_right]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ hQ)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact hP
  · show c * p z + q z = evalSpaceTime _ z
    rw [hPe z, hQe z]
    simp [evalSpaceTime]
  · have hpe : p = evalSpaceTime P := funext hPe
    have hqe : q = evalSpaceTime Q := funext hQe
    have h := caloricResidual_const_mul_add A (contDiff_evalSpaceTime P)
      (contDiff_evalSpaceTime Q) c z
    rw [← hpe, ← hqe] at h
    rw [h, hpc z, hqc z]
    ring

theorem add_mem_caloricPolys {A : Mat d} {k : ℕ} {p q : Vec d × ℝ → ℝ}
    (hp : p ∈ caloricPolys A k) (hq : q ∈ caloricPolys A k) :
    (fun z => p z + q z) ∈ caloricPolys A k := by
  convert const_mul_add_mem_caloricPolys hp hq 1 using 1
  funext z
  show p z + q z = 1 * p z + q z
  ring

theorem const_mul_mem_caloricPolys {A : Mat d} {k : ℕ} {p : Vec d × ℝ → ℝ}
    (hp : p ∈ caloricPolys A k) (c : ℝ) : (fun z => c * p z) ∈ caloricPolys A k := by
  convert const_mul_add_mem_caloricPolys hp (zero_mem_caloricPolys A k) c using 1
  funext z
  show c * p z = c * p z + 0
  ring

theorem sub_mem_caloricPolys {A : Mat d} {k : ℕ} {p q : Vec d × ℝ → ℝ}
    (hp : p ∈ caloricPolys A k) (hq : q ∈ caloricPolys A k) :
    (fun z => p z - q z) ∈ caloricPolys A k := by
  convert const_mul_add_mem_caloricPolys hq hp (-1) using 1
  funext z
  show p z - q z = -1 * q z + p z
  ring

theorem neg_mem_caloricPolys {A : Mat d} {k : ℕ} {p : Vec d × ℝ → ℝ}
    (hp : p ∈ caloricPolys A k) : (fun z => -p z) ∈ caloricPolys A k := by
  convert const_mul_mem_caloricPolys hp (-1) using 1
  funext z
  show -p z = -1 * p z
  ring

end CaloricPolynomials

section Flatness

/-- `inf_{p ∈ Ā_k} ‖u - p‖_{L̲²(Q_r)}`, the distance of `u` to the `A`-caloric polynomials of
parabolic degree at most `k` on the cylinder `Q_r`. -/
def caloricFlatness (A : Mat d) (k : ℕ) (u : Vec d × ℝ → ℝ) (r : ℝ) : ℝ :=
  ⨅ p : caloricPolys A k,
    scalarRms volume (parabolicCylinder d r) (fun z => u z - (p : Vec d × ℝ → ℝ) z)

theorem bddBelow_caloricFlatness (A : Mat d) (k : ℕ) (u : Vec d × ℝ → ℝ) (r : ℝ) :
    BddBelow (range fun p : caloricPolys A k =>
      scalarRms volume (parabolicCylinder d r) (fun z => u z - (p : Vec d × ℝ → ℝ) z)) :=
  ⟨0, by rintro _ ⟨p, rfl⟩; exact Real.sqrt_nonneg _⟩

theorem caloricFlatness_le {A : Mat d} {k : ℕ} (u : Vec d × ℝ → ℝ) (r : ℝ)
    {p : Vec d × ℝ → ℝ} (hp : p ∈ caloricPolys A k) :
    caloricFlatness A k u r ≤ scalarRms volume (parabolicCylinder d r) (fun z => u z - p z) :=
  ciInf_le (bddBelow_caloricFlatness A k u r) (⟨p, hp⟩ : caloricPolys A k)

theorem caloricFlatness_nonneg (A : Mat d) (k : ℕ) (u : Vec d × ℝ → ℝ) (r : ℝ) :
    0 ≤ caloricFlatness A k u r := by
  have : Nonempty (caloricPolys A k) := ⟨⟨_, zero_mem_caloricPolys A k⟩⟩
  exact le_ciInf fun _ => Real.sqrt_nonneg _

/-- The normalized oscillation `‖u - (u)_{Q_r}‖_{L̲²(Q_r)}`. -/
def cylinderOscillation (u : Vec d × ℝ → ℝ) (r : ℝ) : ℝ :=
  scalarRms volume (parabolicCylinder d r) (fun p => u p - ⨍ y in parabolicCylinder d r, u y)

/-- The hypothesis (8.34) of Lemma 8.11: for every `r ∈ [X, R]` some weak solution `w` of
`∂ₜ w - ∇·(A∇w) = 0` in `Q_{r/2}` satisfies `‖u - w‖_{L̲²(Q_{r/2})} ≤ K r^{-α} ‖u - (u)_{Q_r}‖_{L̲²(Q_r)}`. -/
def CaloricApproximationHyp (A : Mat d) (u : Vec d × ℝ → ℝ) (α K X R : ℝ) : Prop :=
  ∀ r : ℝ, X ≤ r → r ≤ R →
    ∃ w : PDE.ParH1Function (ball (0 : Vec d) (r / 2)) (Ioc (-((r / 2) ^ 2)) 0),
      PDE.IsParabolicWeakSolution (fun _ => A) (ball (0 : Vec d) (r / 2))
        (Ioc (-((r / 2) ^ 2)) 0) w ∧
      scalarRms volume (parabolicCylinder d (r / 2)) (fun p => u p - w.toFun p) ≤
        K * r ^ (-α) * cylinderOscillation u r

end Flatness

section Statements

/-- **The caloric polynomials of degree at most one are the spatially affine functions** (the time
variable has parabolic degree two), for every matrix `A`. -/
def caloricPolys_one_eq_affine_statement (d : ℕ) : Prop :=
  ∀ A : Mat d, caloricPolys A 1 = {p | ∃ (c : ℝ) (q : Vec d), ∀ z : Vec d × ℝ, p z = c + dot q z.1}

/-- **The flatness for `k = 1` is the affine flatness of `lemma_8_11_one`.** -/
def caloricFlatness_one_statement (d : ℕ) : Prop :=
  ∀ (A : Mat d) (u : Vec d × ℝ → ℝ) (r : ℝ), caloricFlatness A 1 u r = caloricAffineFlatness u r

/-- **A caloric polynomial is a weak solution on every cylinder**: it is the trace of an element of
`H¹_par(Q_ρ)` solving `∂ₜ w - ∇·(A∇w) = 0` weakly in `Q_ρ`. -/
def caloricPolys_weakSolution_statement (d : ℕ) : Prop :=
  ∀ (A : Mat d) (k : ℕ) (p : Vec d × ℝ → ℝ), p ∈ caloricPolys A k →
    ∀ ρ : ℝ, 0 < ρ →
      ∃ w : PDE.ParH1Function (ball (0 : Vec d) ρ) (Ioc (-(ρ ^ 2)) 0),
        (∀ z, w.toFun z = p z) ∧
        PDE.IsParabolicWeakSolution (fun _ => A) (ball (0 : Vec d) ρ) (Ioc (-(ρ ^ 2)) 0) w

/-- The one-dimensional heat polynomial `v_n(t, s) = ∑_{m ≤ n/2} s^{n-2m} t^m / ((n-2m)! m!)` of
(8.32), which satisfies `∂ₜ v_n = ∂ₛ² v_n`. -/
def heatPolynomialOneDim (n : ℕ) (t s : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (n / 2 + 1),
    s ^ (n - 2 * m) * t ^ m / (((n - 2 * m).factorial : ℝ) * (m.factorial : ℝ))

/-- The product `∏ⱼ v_{βⱼ}(t, xⱼ)` of one-dimensional heat polynomials. -/
def heatPolynomialProduct (β : Fin d → ℕ) (z : Vec d × ℝ) : ℝ :=
  ∏ j, heatPolynomialOneDim (β j) z.2 (z.1 j)

/-- **(8.32)**: the heat polynomials of parabolic degree at most `k` are the span of the products
`∏ⱼ v_{βⱼ}(t, xⱼ)` with `β₁ + … + β_d ≤ k`. -/
def caloricPolys_heatSpan_statement (d : ℕ) (k : ℕ) : Prop :=
  caloricPolys (1 : Mat d) k =
    ((Submodule.span ℝ {f : Vec d × ℝ → ℝ | ∃ β : Fin d → ℕ, ∑ j, β j ≤ k ∧
      f = heatPolynomialProduct β}) : Set (Vec d × ℝ → ℝ))

/-- **(8.33) at small ratios** (library lemma, not the printed range; the printed (8.33) is
`caloricPolyApproximation_statement`): there are `C` and
`θ₀ ≤ 1/2`, depending on `k`, `d` and `Λ`, such that every weak `A`-caloric `w` in `Q_r` is
approximated, on every `Q_s` with `s ≤ θ₀ r`, by one element `p ∈ Ā_k` up to
`C (s/r)^{k+1} ‖w‖_{L̲²(Q_r)}`, almost everywhere on `Q_s`. For `k = 1` this is
`exists_affine_ae_caloric_const_estimate`. -/
def caloricPolyApproximation_small_statement (d : ℕ) (Λ : ℝ) (k : ℕ) : Prop :=
  ∃ C θ₀ : ℝ, 0 < C ∧ 0 < θ₀ ∧ θ₀ ≤ 1 / 2 ∧
    ∀ A : Mat d, A.transpose = A → HomogenizedMatrixBounds A Λ →
    ∀ r : ℝ, 0 < r →
    ∀ w : PDE.ParH1Function (ball (0 : Vec d) r) (Ioc (-(r ^ 2)) 0),
    PDE.IsParabolicWeakSolution (fun _ => A) (ball (0 : Vec d) r) (Ioc (-(r ^ 2)) 0) w →
    ∃ p ∈ caloricPolys A k, ∀ s : ℝ, 0 < s → s ≤ θ₀ * r →
      ∀ᵐ z ∂(volume.restrict (parabolicCylinder d s)),
        |w.toFun z - p z| ≤
          C * (s / r) ^ (k + 1) * scalarRms volume (parabolicCylinder d r) w.toFun

/-- **(8.33) for every `k`, for a constant symmetric matrix**, as printed: there is `C`, depending
on `k`, `d` and `Λ`, such that every weak `A`-caloric `w` in `Q_r` is approximated, on every `Q_s`
with `s ∈ (0, r/2]`, by one element `p ∈ Ā_k` up to `C (s/r)^{k+1} ‖w‖_{L̲²(Q_r)}`, almost
everywhere on `Q_s`. It follows from `caloricPolyApproximation_small_statement` by (8.30) and the
equivalence of norms on the polynomials of parabolic degree at most `k` (for `s ∈ (θ₀r, r/2]`). -/
def caloricPolyApproximation_statement (d : ℕ) (Λ : ℝ) (k : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ A : Mat d, A.transpose = A → HomogenizedMatrixBounds A Λ →
    ∀ r : ℝ, 0 < r →
    ∀ w : PDE.ParH1Function (ball (0 : Vec d) r) (Ioc (-(r ^ 2)) 0),
    PDE.IsParabolicWeakSolution (fun _ => A) (ball (0 : Vec d) r) (Ioc (-(r ^ 2)) 0) w →
    ∃ p ∈ caloricPolys A k, ∀ s : ℝ, 0 < s → s ≤ r / 2 →
      ∀ᵐ z ∂(volume.restrict (parabolicCylinder d s)),
        |w.toFun z - p z| ≤
          C * (s / r) ^ (k + 1) * scalarRms volume (parabolicCylinder d r) w.toFun

/-- **Lemma 8.11 for every `k` (every `α > 0`)**, in the form of `lemma_8_11_one`: there are
`θ(α, k, d, Λ) ∈ (0, ½)` and `C(α, k, d, Λ)` such that, if for every `r ∈ [X, R]` some weak solution
`w_r` of `∂ₜ w - ∇·(ā∇w) = 0` in `Q_{r/2}` satisfies (8.34), then for every `r ∈ [X, R]`
`inf_{p ∈ Ā_k} ‖u - p‖_{L̲²(Q_{θr})} ≤ ¼ θ^{k+1-α/2} inf_{p ∈ Ā_k} ‖u - p‖_{L̲²(Q_r)}
+ C K r^{-α} ‖u - (u)_{Q_r}‖_{L̲²(Q_r)}`, which is (8.35).

The hypothesis `0 < α` is part of the statement: for `α = 0` (and `K` small) it fails. With
`A = 1`, a parabolically `(k+1)`-homogeneous caloric polynomial `u` of parabolic degree `k + 1` and
`w = u`, (8.34) holds with `K = 0`, while `inf_{p ∈ Ā_k} ‖u - p‖_{L̲²(Q_{θr})} = θ^{k+1}
inf_{p ∈ Ā_k} ‖u - p‖_{L̲²(Q_r)} > 0` by scaling; the case `α = 0` is
`lemma_8_11_zero_statement`, with `K ≥ 1`. -/
def lemma_8_11_statement (d : ℕ) (Λ α : ℝ) (k : ℕ) : Prop :=
  0 < α → ∃ θ C : ℝ, 0 < θ ∧ θ < 1 / 2 ∧ 0 ≤ C ∧
    ∀ A : Mat d, A.transpose = A → HomogenizedMatrixBounds A Λ →
    ∀ K X R : ℝ, 1 ≤ X → ∀ u : Vec d × ℝ → ℝ,
    MemLp u 2 (volume.restrict (parabolicCylinder d R)) →
    CaloricApproximationHyp A u α K X R →
    ∀ r : ℝ, X ≤ r → r ≤ R →
      caloricFlatness A k u (θ * r) ≤
        1 / 4 * θ ^ ((k : ℝ) + 1 - α / 2) * caloricFlatness A k u r +
          C * K * r ^ (-α) * cylinderOscillation u r

/-- **Lemma 8.11 for `α = 0`**, as printed (`K ≥ 1`): then `r^{-α} = 1` and the estimate holds
with any `θ` because the constant `(u)_{Q_r}` belongs to `Ā_k`. -/
def lemma_8_11_zero_statement (d : ℕ) (Λ : ℝ) (k : ℕ) : Prop :=
  ∃ θ C : ℝ, 0 < θ ∧ θ < 1 / 2 ∧ 0 ≤ C ∧
    ∀ A : Mat d, A.transpose = A → HomogenizedMatrixBounds A Λ →
    ∀ K X R : ℝ, 1 ≤ K → 1 ≤ X → ∀ u : Vec d × ℝ → ℝ,
    MemLp u 2 (volume.restrict (parabolicCylinder d R)) →
    CaloricApproximationHyp A u 0 K X R →
    ∀ r : ℝ, X ≤ r → r ≤ R →
      caloricFlatness A k u (θ * r) ≤
        1 / 4 * θ ^ ((k : ℝ) + 1) * caloricFlatness A k u r + C * K * cylinderOscillation u r

end Statements

/-! ## The case `k = 1` -/

section DegreeOne

/-- The exponent of the image of the monomial `tᵃ xᵝ` under `t ↦ t²`: the time exponent doubled. -/
private def doubleTimeExponent (m : Option (Fin d) →₀ ℕ) : Option (Fin d) →₀ ℕ :=
  m + Finsupp.single none (m none)

private theorem doubleTimeExponent_apply_none (m : Option (Fin d) →₀ ℕ) :
    doubleTimeExponent m none = m none + m none := by
  simp [doubleTimeExponent]

private theorem doubleTimeExponent_apply_some (m : Option (Fin d) →₀ ℕ) (j : Fin d) :
    doubleTimeExponent m (some j) = m (some j) := by
  simp [doubleTimeExponent]

private theorem doubleTimeExponent_injective :
    Function.Injective (doubleTimeExponent (d := d)) := by
  intro m n h
  have hn : m none = n none := by
    have h' := congrArg (fun e => e none) h
    simp only [doubleTimeExponent_apply_none] at h'
    omega
  ext i
  cases i with
  | none => exact hn
  | some j =>
    have h' := congrArg (fun e => e (some j)) h
    simpa only [doubleTimeExponent_apply_some] using h'

private theorem doubleTimeExponent_add (m n : Option (Fin d) →₀ ℕ) :
    doubleTimeExponent (m + n) = doubleTimeExponent m + doubleTimeExponent n := by
  ext i
  rcases i with _ | j
  · simp only [Finsupp.add_apply, doubleTimeExponent_apply_none]
    omega
  · simp only [Finsupp.add_apply, doubleTimeExponent_apply_some]

private theorem bind₁_parabolicSubstitution_monomial (m : Option (Fin d) →₀ ℕ) (c : ℝ) :
    MvPolynomial.bind₁ (parabolicSubstitution d) (MvPolynomial.monomial m c) =
      MvPolynomial.monomial (doubleTimeExponent m) c := by
  induction m using Finsupp.induction generalizing c with
  | zero =>
    have h0 : doubleTimeExponent (0 : Option (Fin d) →₀ ℕ) = 0 := by
      ext i
      cases i <;> simp [doubleTimeExponent_apply_none, doubleTimeExponent_apply_some]
    rw [h0, ← MvPolynomial.C_apply, MvPolynomial.bind₁_C_right]
  | single_add a b f _ _ ih =>
    have hsplit : MvPolynomial.monomial (Finsupp.single a b + f) c =
        MvPolynomial.X a ^ b * MvPolynomial.monomial f c := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
    have hsingle : parabolicSubstitution d a ^ b =
        MvPolynomial.monomial (doubleTimeExponent (Finsupp.single a b)) (1 : ℝ) := by
      cases a with
      | none =>
        have he : doubleTimeExponent (Finsupp.single (none : Option (Fin d)) b) =
            Finsupp.single none (2 * b) := by
          ext i
          rcases i with _ | j
          · rw [doubleTimeExponent_apply_none]
            simp only [Finsupp.single_eq_same]
            omega
          · rw [doubleTimeExponent_apply_some]
            simp
        rw [show parabolicSubstitution d none = MvPolynomial.X none ^ 2 from rfl, ← pow_mul,
          MvPolynomial.X_pow_eq_monomial, he]
      | some j =>
        have he : doubleTimeExponent (Finsupp.single (some j) b) = Finsupp.single (some j) b := by
          ext i
          rcases i with _ | l
          · rw [doubleTimeExponent_apply_none]
            simp
          · rw [doubleTimeExponent_apply_some]
        rw [show parabolicSubstitution d (some j) = MvPolynomial.X (some j) from rfl,
          MvPolynomial.X_pow_eq_monomial, he]
    rw [hsplit, map_mul, map_pow, MvPolynomial.bind₁_X_right, ih, doubleTimeExponent_add,
      hsingle, MvPolynomial.monomial_mul_monomial, one_mul]

private theorem coeff_bind₁_parabolicSubstitution (P : MvPolynomial (Option (Fin d)) ℝ)
    (m : Option (Fin d) →₀ ℕ) :
    (MvPolynomial.bind₁ (parabolicSubstitution d) P).coeff (doubleTimeExponent m) =
      P.coeff m := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum, MvPolynomial.coeff_sum]
  simp_rw [bind₁_parabolicSubstitution_monomial, MvPolynomial.coeff_monomial,
    doubleTimeExponent_injective.eq_iff]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (MvPolynomial.notMem_support_iff.mp h).symm

/-- A monomial `tᵃ xᵝ` of a polynomial has `|β| + 2a ≤` its parabolic degree. -/
private theorem sum_add_le_parabolicDegree {P : MvPolynomial (Option (Fin d)) ℝ}
    {m : Option (Fin d) →₀ ℕ} (hm : m ∈ P.support) :
    (m.sum fun _ e => e) + m none ≤ parabolicDegree P := by
  have hmem : doubleTimeExponent m ∈ (MvPolynomial.bind₁ (parabolicSubstitution d) P).support := by
    rw [MvPolynomial.mem_support_iff, coeff_bind₁_parabolicSubstitution]
    exact MvPolynomial.mem_support_iff.mp hm
  have hs : ((doubleTimeExponent m).sum fun _ e => e) = (m.sum fun _ e => e) + m none := by
    unfold doubleTimeExponent
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
  rw [← hs]
  exact MvPolynomial.le_totalDegree hmem

/-- An exponent with `|β| + 2a ≤ 1` is `0` or a single spatial variable. -/
private theorem eq_zero_or_single_of_sum_add_le_one {m : Option (Fin d) →₀ ℕ}
    (h : (m.sum fun _ e => e) + m none ≤ 1) :
    m = 0 ∨ ∃ j, m = Finsupp.single (some j) 1 := by
  by_cases hm : m = 0
  · exact Or.inl hm
  right
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hm
  have hle : ∀ l ∈ m.support, m l ≤ m.sum fun _ e => e := fun l hl =>
    Finset.single_le_sum (f := fun l => m l) (fun _ _ => Nat.zero_le _) hl
  have hi0 := Finsupp.mem_support_iff.mp hi
  have hi1 := hle i hi
  cases i with
  | none => omega
  | some j =>
    refine ⟨j, ?_⟩
    ext l
    by_cases hl : l = some j
    · subst hl
      simp only [Finsupp.single_eq_same]
      omega
    · rw [Finsupp.single_apply, ite_eq_right (Ne.symm hl)]
      by_contra hne
      have hl' : l ∈ m.support := Finsupp.mem_support_iff.mpr hne
      have hpair : m (some j) + m l ≤ m.sum fun _ e => e := by
        have h2 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun l => m l)
          (Finset.insert_subset_iff.mpr ⟨hi, Finset.singleton_subset_iff.mpr hl'⟩)
          (fun _ _ _ => Nat.zero_le _)
        rw [Finset.sum_pair (Ne.symm hl)] at h2
        exact h2
      omega

/-- The spatially affine polynomial `c + ∑ⱼ qⱼ xⱼ`. -/
private def spaceAffinePoly (c : ℝ) (q : Vec d) : MvPolynomial (Option (Fin d)) ℝ :=
  MvPolynomial.C c + ∑ j, MvPolynomial.C (q j) * MvPolynomial.X (some j)

private theorem evalSpaceTime_spaceAffinePoly (c : ℝ) (q : Vec d) (z : Vec d × ℝ) :
    evalSpaceTime (spaceAffinePoly c q) z = c + dot q z.1 := by
  simp [evalSpaceTime, spaceAffinePoly, dot]

private theorem coeff_spaceAffinePoly (c : ℝ) (q : Vec d) (m : Option (Fin d) →₀ ℕ) :
    (spaceAffinePoly c q).coeff m =
      (if 0 = m then c else 0) +
        ∑ j, q j * (if Finsupp.single (some j) 1 = m then 1 else 0) := by
  classical
  rw [spaceAffinePoly, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  simp only [MvPolynomial.coeff_C, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul,
    MvPolynomial.coeff_X]

/-- **The spatially affine functions are caloric polynomials of parabolic degree at most one**,
for every matrix `A`. -/
theorem affine_mem_caloricPolys (A : Mat d) (c : ℝ) (q : Vec d) :
    (fun z : Vec d × ℝ => c + dot q z.1) ∈ caloricPolys A 1 := by
  set L : Vec d →L[ℝ] ℝ := ∑ j, q j • (ContinuousLinearMap.proj j : Vec d →L[ℝ] ℝ) with hL
  have hLx : ∀ x : Vec d, L x = dot q x := fun x => by
    simp only [hL, sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul, dot]
  have heq : (fun z : Vec d × ℝ => c + dot q z.1) =
      fun z => MvPolynomial.eval (fun i => i.elim z.2 z.1) (affineCaloricPolynomial c L) := by
    funext z
    rw [affineCaloricPolynomial_eval, hLx]
  refine ⟨⟨affineCaloricPolynomial c L, ?_, fun z => congrFun heq z⟩, fun z => ?_⟩
  · have h := affineCaloricPolynomial_parabolic_degree_le c L
    have hf : (fun i : Option (Fin d) => i.elim (MvPolynomial.X none ^ 2)
        (fun i => MvPolynomial.X (some i))) = parabolicSubstitution d := by
      funext i
      cases i <;> rfl
    rw [hf] at h
    exact h
  · rw [heq]
    exact affineCaloricPolynomial_caloric c L A z

/-- **The caloric polynomials of parabolic degree at most one are the spatially affine functions**
(`caloricPolys_one_eq_affine_statement`): a monomial `tᵃ xᵝ` has parabolic degree `2a + |β|`, so
`t` does not occur. -/
theorem caloricPolys_one_eq_affine (d : ℕ) : caloricPolys_one_eq_affine_statement d := by
  intro A
  ext p
  constructor
  · rintro ⟨⟨P, hP, hPe⟩, -⟩
    set c : ℝ := P.coeff 0 with hc
    set q : Vec d := fun j => P.coeff (Finsupp.single (some j) 1) with hq
    have hsupp : ∀ m ∈ P.support, m = 0 ∨ ∃ j, m = Finsupp.single (some j) 1 := fun m hm =>
      eq_zero_or_single_of_sum_add_le_one ((sum_add_le_parabolicDegree hm).trans hP)
    have hPeq : P = spaceAffinePoly c q := by
      classical
      ext m
      rw [coeff_spaceAffinePoly]
      by_cases h0 : m = 0
      · subst h0
        rw [ite_eq_left rfl, Finset.sum_eq_zero fun j _ => by
          rw [ite_eq_right (Finsupp.single_ne_zero.mpr one_ne_zero), mul_zero], add_zero]
      · rw [ite_eq_right (Ne.symm h0), zero_add]
        by_cases h1 : ∃ j, m = Finsupp.single (some j) 1
        · obtain ⟨j, rfl⟩ := h1
          rw [Finset.sum_eq_single j (fun b _ hb => by
              rw [ite_eq_right fun h => hb (Option.some_injective _
                (Finsupp.single_left_injective one_ne_zero h)), mul_zero])
            (fun hj => absurd (Finset.mem_univ j) hj), ite_eq_left rfl, mul_one]
        · have hm : P.coeff m = 0 := by
            by_contra hne
            rcases hsupp m (MvPolynomial.mem_support_iff.mpr hne) with h | h
            · exact h0 h
            · exact h1 h
          rw [hm, Finset.sum_eq_zero fun j _ => by
            rw [ite_eq_right fun h => h1 ⟨j, h.symm⟩, mul_zero]]
    exact ⟨c, q, fun z => by rw [hPe z, hPeq, evalSpaceTime_spaceAffinePoly]⟩
  · rintro ⟨c, q, hp⟩
    have h : p = fun z => c + dot q z.1 := funext hp
    rw [h]
    exact affine_mem_caloricPolys A c q

/-- **The flatness for `k = 1` is the affine flatness of `lemma_8_11_one`**
(`caloricFlatness_one_statement`). -/
theorem caloricFlatness_one (d : ℕ) : caloricFlatness_one_statement d := by
  intro A u r
  unfold caloricFlatness caloricAffineFlatness
  have hrange : (range fun p : caloricPolys A 1 =>
      scalarRms volume (parabolicCylinder d r) (fun z => u z - (p : Vec d × ℝ → ℝ) z)) =
      range fun p : ℝ × Vec d =>
        scalarRms volume (parabolicCylinder d r) (fun z => u z - (p.1 + dot p.2 z.1)) := by
    ext y
    constructor
    · rintro ⟨⟨p, hp⟩, rfl⟩
      have hp' : p ∈ {p : Vec d × ℝ → ℝ | ∃ (c : ℝ) (q : Vec d), ∀ z, p z = c + dot q z.1} := by
        rw [← caloricPolys_one_eq_affine d A]
        exact hp
      obtain ⟨c, q, hpq⟩ := hp'
      refine ⟨(c, q), ?_⟩
      show scalarRms volume (parabolicCylinder d r) (fun z => u z - (c + dot q z.1)) =
        scalarRms volume (parabolicCylinder d r) (fun z => u z - p z)
      congr 1
      funext z
      rw [hpq z]
    · rintro ⟨⟨c, q⟩, rfl⟩
      exact ⟨⟨fun z => c + dot q z.1, affine_mem_caloricPolys A c q⟩, rfl⟩
  show sInf (range _) = sInf (range _)
  rw [hrange]

/-- **Lemma 8.11 for `k = 1`** in the form `lemma_8_11_statement`: it is `lemma_8_11_one`, by
`caloricFlatness_one` and `θ^{1+1-α/2} = θ^{2-α/2}`. -/
theorem lemma_8_11_statement_one {Λ : ℝ} (hΛ : 1 ≤ Λ) (α : ℝ) : lemma_8_11_statement d Λ α 1 := by
  intro hα
  obtain ⟨θ, C, hθ, hθ2, hC, h⟩ := lemma_8_11_one (d := d) hΛ hα
  refine ⟨θ, C, hθ, hθ2, hC, fun A hA hAb K X R hX u hu hhyp r hXr hrR => ?_⟩
  rw [caloricFlatness_one d A u, caloricFlatness_one d A u]
  have he : ((1 : ℕ) : ℝ) + 1 - α / 2 = 2 - α / 2 := by norm_num
  rw [he]
  exact h A hA hAb K X R hX u hu hhyp r hXr hrR

end DegreeOne

end QSH
