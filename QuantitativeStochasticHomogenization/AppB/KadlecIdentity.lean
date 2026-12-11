import Mathlib

/-!
# Appendix B, Proposition B.18 on convex domains: the identity of Kadlec on a convex chart

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Appendix B, Proposition B.18 (AKM 28572-28586), cited from Grisvard 3.1.2.1 for convex domains.
Plan row K2 (`qsh-appB-18-14-plan.md`, "B.18 on convex domains"); route approved in the ruling on
B.18/B.14: approximation by smooth convex domains and Kadlec's inequality, with flat-chart integrals
in place of surface measure.

Filled gap: the book cites Grisvard and gives no proof. On one chart
`Ω_γ = {(y, t) ∈ ℝⁿ × ℝ : t > γ(y)}` with `γ ∈ C²` and `u` smooth up to the boundary, `u = 0` on the
graph of `γ`, the identity is

`∫_{Ω_γ} ζ ((Δu)² - |∇²u|²) = ∫_{ℝⁿ} ζ(y, γ(y)) (∂ₜu)² tr(P ∇²γ) dy - ∫_{Ω_γ} ∇ζ · V`,

with `V = ∇u Δu - ∇²u ∇u`, `P = (1 + |∇γ|²) I - ∇γ ⊗ ∇γ`; for a convex `γ`, `tr(P ∇²γ) ≥ 0`. The
steps:

* `(Δu)² - |∇²u|² = ∇·V` for `u ∈ C³` (the symmetry of the third derivatives);
* the divergence theorem on `Ω_γ` in flat coordinates: after the shear `(y, s) ↦ (y, s + γ(y))`
  (Jacobian `1`), Fubini and the fundamental theorem of calculus give
  `∫_{Ω_γ} ∇·W = ∫_{ℝⁿ} (∇γ · W' - Wₜ)(y, γ(y)) dy` for `W ∈ C¹_c` (no surface measure);
* on the graph, `u = 0` gives `∇'u = -∂ₜu ∇γ` and, differentiating once more,
  `∂ᵢⱼu + ∂ⱼγ ∂ₜᵢu + ∂ᵢγ ∂ₜⱼu + ∂ᵢγ ∂ⱼγ ∂ₜₜu + ∂ᵢⱼγ ∂ₜu = 0`; with these,
  `∇γ · V' - Vₜ = (∂ₜu)² tr(P ∇²γ)` (`kadlec_boundary_algebra`);
* `tr(P H) = tr H + ½ ∑ᵢⱼ q(gᵢ eⱼ - gⱼ eᵢ) ≥ 0` for a positive semidefinite `H` with quadratic form
  `q` (`trace_P_mul_nonneg`).

This file contains the coordinates, the derivative rules, the boundary algebra, the sign, the
flat divergence theorem and the identity on one chart (`kadlec_identity_chart`).
-/

open MeasureTheory Filter Topology Set Finset

noncomputable section

namespace QSH

/-! ## Coordinates on `ℝⁿ × ℝ` -/

/-- The coordinate directions of `ℝⁿ × ℝ`: `some i` is `(eᵢ, 0)`, `none` is `(0, 1)`. -/
def kadlecDir {n : ℕ} : Option (Fin n) → (Fin n → ℝ) × ℝ
  | none => (0, 1)
  | some i => (Pi.single i 1, 0)

/-- The partial derivative `∂_a f(x)` in the coordinate direction `a`. -/
def kadlecPartial {n : ℕ} (f : (Fin n → ℝ) × ℝ → ℝ) (a : Option (Fin n))
    (x : (Fin n → ℝ) × ℝ) : ℝ :=
  fderiv ℝ f x (kadlecDir a)

/-- The partial derivative `∂ᵢγ(y)` of a function on `ℝⁿ`. -/
def kadlecPartial' {n : ℕ} (γ : (Fin n → ℝ) → ℝ) (i : Fin n) (y : Fin n → ℝ) : ℝ :=
  fderiv ℝ γ y (Pi.single i 1)

/-- The second partial derivative `∂_a ∂_b f = ∂_a (∂_b f)`. -/
abbrev kadlecHess {n : ℕ} (f : (Fin n → ℝ) × ℝ → ℝ) (a b : Option (Fin n))
    (x : (Fin n → ℝ) × ℝ) : ℝ :=
  kadlecPartial (kadlecPartial f b) a x

/-- The Laplacian `Δf = ∑_a ∂_a ∂_a f`. -/
def kadlecLaplacian {n : ℕ} (f : (Fin n → ℝ) × ℝ → ℝ) (x : (Fin n → ℝ) × ℝ) : ℝ :=
  ∑ a, kadlecHess f a a x

/-- `|∇²f|² = ∑_{a,b} (∂_a ∂_b f)²`. -/
def kadlecHessNormSq {n : ℕ} (f : (Fin n → ℝ) × ℝ → ℝ) (x : (Fin n → ℝ) × ℝ) : ℝ :=
  ∑ a, ∑ b, kadlecHess f a b x ^ 2

/-- The field `V_a = ∂_a u Δu - ∑_b ∂_b u ∂_a ∂_b u` with `∇·V = (Δu)² - |∇²u|²`. -/
def kadlecField {n : ℕ} (u : (Fin n → ℝ) × ℝ → ℝ) (a : Option (Fin n))
    (x : (Fin n → ℝ) × ℝ) : ℝ :=
  kadlecPartial u a x * kadlecLaplacian u x -
    ∑ b, kadlecPartial u b x * kadlecHess u a b x

/-! ## Derivative rules -/

/-- The partial derivatives of a `C^{m+1}` function are `C^m`. -/
theorem contDiff_kadlecPartial {n : ℕ} {m k : WithTop ℕ∞} {f : (Fin n → ℝ) × ℝ → ℝ}
    (hf : ContDiff ℝ k f) (hmk : m + 1 ≤ k) (a : Option (Fin n)) :
    ContDiff ℝ m (kadlecPartial f a) := by
  unfold kadlecPartial
  exact (hf.fderiv_right hmk).clm_apply contDiff_const

/-- The product rule `∂_a (f g) = ∂_a f g + f ∂_a g`. -/
theorem kadlecPartial_mul {n : ℕ} {f g : (Fin n → ℝ) × ℝ → ℝ} {x : (Fin n → ℝ) × ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (a : Option (Fin n)) :
    kadlecPartial (fun y => f y * g y) a x =
      kadlecPartial f a x * g x + f x * kadlecPartial g a x := by
  unfold kadlecPartial
  rw [fderiv_fun_mul hf hg]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

/-- The rule `∂_a (f - g) = ∂_a f - ∂_a g`. -/
theorem kadlecPartial_sub {n : ℕ} {f g : (Fin n → ℝ) × ℝ → ℝ} {x : (Fin n → ℝ) × ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (a : Option (Fin n)) :
    kadlecPartial (fun y => f y - g y) a x = kadlecPartial f a x - kadlecPartial g a x := by
  unfold kadlecPartial
  rw [fderiv_fun_sub hf hg]
  exact _root_.sub_apply _ _ _

/-- The rule `∂_a ∑_b f_b = ∑_b ∂_a f_b`. -/
theorem kadlecPartial_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → (Fin n → ℝ) × ℝ → ℝ} {x : (Fin n → ℝ) × ℝ}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) (a : Option (Fin n)) :
    kadlecPartial (fun y => ∑ i ∈ s, f i y) a x = ∑ i ∈ s, kadlecPartial (f i) a x := by
  unfold kadlecPartial
  rw [fderiv_fun_sum hf]
  simp only [FunLike.coe_sum, Finset.sum_apply]

/-- The second partial derivatives as the second derivative:
`∂_a ∂_b f(x) = D²f(x)(e_a, e_b)`. -/
theorem kadlecHess_eq_fderiv_fderiv {n : ℕ} {f : (Fin n → ℝ) × ℝ → ℝ} {x : (Fin n → ℝ) × ℝ}
    (hf : DifferentiableAt ℝ (fderiv ℝ f) x) (a b : Option (Fin n)) :
    kadlecHess f a b x = fderiv ℝ (fderiv ℝ f) x (kadlecDir a) (kadlecDir b) := by
  unfold kadlecHess kadlecPartial
  rw [(hf.hasFDerivAt.clm_apply (hasFDerivAt_const (kadlecDir b) x)).fderiv]
  simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]

/-- The symmetry `∂_a ∂_b f = ∂_b ∂_a f` for `f ∈ C²`. -/
theorem kadlecHess_comm {n : ℕ} {f : (Fin n → ℝ) × ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (x : (Fin n → ℝ) × ℝ) (a b : Option (Fin n)) :
    kadlecHess f a b x = kadlecHess f b a x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) x
  rw [kadlecHess_eq_fderiv_fderiv hd, kadlecHess_eq_fderiv_fderiv hd]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)) _ _

/-- The partial derivatives commute as functions: `∂_a (∂_b f) = ∂_b (∂_a f)` for `f ∈ C²`. -/
theorem kadlecPartial_comm_fun {n : ℕ} {f : (Fin n → ℝ) × ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (a b : Option (Fin n)) :
    kadlecPartial (kadlecPartial f b) a = kadlecPartial (kadlecPartial f a) b :=
  funext fun x => kadlecHess_comm hf x a b

/-! ## The divergence of `V` -/

/-- **`∇·V = (Δu)² - |∇²u|²`** for `u ∈ C³`, `V = kadlecField u`. The third-order terms
`∑_{a,b} (∂_a u ∂_a ∂_b ∂_b u - ∂_b u ∂_a ∂_a ∂_b u)` cancel by the symmetry of the third
derivatives. -/
theorem sum_kadlecPartial_kadlecField {n : ℕ} {u : (Fin n → ℝ) × ℝ → ℝ} (hu : ContDiff ℝ 3 u)
    (x : (Fin n → ℝ) × ℝ) :
    ∑ a, kadlecPartial (kadlecField u a) a x =
      kadlecLaplacian u x ^ 2 - kadlecHessNormSq u x := by
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have h1 : ∀ b, ContDiff ℝ 2 (kadlecPartial u b) := fun b =>
    contDiff_kadlecPartial hu (by norm_num) b
  have h2 : ∀ a b, ContDiff ℝ 1 (kadlecPartial (kadlecPartial u b) a) := fun a b =>
    contDiff_kadlecPartial (h1 b) (by norm_num) a
  have d1 : ∀ b, Differentiable ℝ (kadlecPartial u b) := fun b =>
    (h1 b).differentiable (by norm_num)
  have d2 : ∀ a b, Differentiable ℝ (kadlecPartial (kadlecPartial u b) a) := fun a b =>
    (h2 a b).differentiable (by norm_num)
  have dL : Differentiable ℝ (kadlecLaplacian u) := by
    intro y
    unfold kadlecLaplacian kadlecHess
    exact DifferentiableAt.fun_sum fun b _ => d2 b b y
  -- the derivative of `V_a`
  have hV : ∀ a, kadlecPartial (kadlecField u a) a x =
      kadlecHess u a a x * kadlecLaplacian u x +
        kadlecPartial u a x * kadlecPartial (kadlecLaplacian u) a x -
        ∑ b, (kadlecHess u a b x * kadlecHess u a b x +
          kadlecPartial u b x * kadlecPartial (kadlecPartial (kadlecPartial u b) a) a x) := by
    intro a
    have e : kadlecField u a = fun y => kadlecPartial u a y * kadlecLaplacian u y -
        ∑ b, kadlecPartial u b y * kadlecHess u a b y := rfl
    rw [e, kadlecPartial_sub ((d1 a x).fun_mul (dL x))
      (DifferentiableAt.fun_sum fun b _ => (d1 b x).fun_mul (d2 a b x)),
      kadlecPartial_mul (d1 a x) (dL x),
      kadlecPartial_sum _ fun b _ => (d1 b x).fun_mul (d2 a b x)]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [kadlecPartial_mul (d1 b x) (d2 a b x)]
  -- the derivative of the Laplacian
  have hL : ∀ a, kadlecPartial (kadlecLaplacian u) a x =
      ∑ b, kadlecPartial (kadlecPartial (kadlecPartial u b) b) a x := by
    intro a
    have e : kadlecLaplacian u = fun y => ∑ b, kadlecPartial (kadlecPartial u b) b y := rfl
    rw [e, kadlecPartial_sum _ fun b _ => d2 b b x]
  -- the third derivatives: `∂_a ∂_b ∂_b u = ∂_b ∂_b ∂_a u`
  have hT : ∀ a b, kadlecPartial (kadlecPartial (kadlecPartial u b) b) a x =
      kadlecPartial (kadlecPartial (kadlecPartial u a) b) b x := by
    intro a b
    rw [kadlecPartial_comm_fun (h1 b) a b, kadlecPartial_comm_fun hu2 a b]
  have hswap : ∑ a, ∑ b, kadlecPartial u a x *
        kadlecPartial (kadlecPartial (kadlecPartial u a) b) b x =
      ∑ a, ∑ b, kadlecPartial u b x *
        kadlecPartial (kadlecPartial (kadlecPartial u b) a) a x := Finset.sum_comm
  have hLL : ∑ a, kadlecHess u a a x * kadlecLaplacian u x = kadlecLaplacian u x ^ 2 := by
    rw [← Finset.sum_mul]
    unfold kadlecLaplacian
    ring
  have hHH : ∑ a, ∑ b, kadlecHess u a b x * kadlecHess u a b x = kadlecHessNormSq u x := by
    unfold kadlecHessNormSq
    simp only [sq]
  simp only [hV, hL, hT]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp only [Finset.mul_sum, Finset.sum_add_distrib]
  rw [hswap, hLL, hHH]
  ring

/-! ## The boundary algebra -/

/-- **The boundary term of Kadlec's identity**, algebraically. At a point of the graph, with
`g = ∇γ`, `Hγ = ∇²γ`, `a = ∂ₜu`, `p = ∇'u`, `Hs = ∇'²u`, `Hst = ∂ₜ∇'u`, `Htt = ∂ₜₜu`, the relations
`p = -a g` and `Hsᵢⱼ = -gⱼ Hstᵢ - gᵢ Hstⱼ - gᵢ gⱼ Htt - Hγᵢⱼ a` (from `u = 0` on the graph) give
`∑ᵢ gᵢ Vᵢ - Vₜ = a² ((1 + |g|²) tr Hγ - g · Hγ g)`, where
`Vᵢ = pᵢ Δ - ∑ⱼ pⱼ Hsᵢⱼ - a Hstᵢ`, `Vₜ = a Δ - ∑ⱼ pⱼ Hstⱼ - a Htt`, `Δ = ∑ⱼ Hsⱼⱼ + Htt`. -/
theorem kadlec_boundary_algebra {n : ℕ} (g : Fin n → ℝ) (Hγ : Fin n → Fin n → ℝ) (a : ℝ)
    (p : Fin n → ℝ) (Hs : Fin n → Fin n → ℝ) (Hst : Fin n → ℝ) (Htt : ℝ)
    (hp : ∀ i, p i = -(a * g i))
    (hH : ∀ i j, Hs i j = -(g j * Hst i) - g i * Hst j - g i * g j * Htt - Hγ i j * a) :
    (∑ i, g i * (p i * (∑ j, Hs j j + Htt) - ∑ j, p j * Hs i j - a * Hst i)) -
        (a * (∑ j, Hs j j + Htt) - ∑ j, p j * Hst j - a * Htt) =
      a ^ 2 * ((1 + ∑ k, g k ^ 2) * ∑ k, Hγ k k - ∑ i, ∑ j, g i * g j * Hγ i j) := by
  set G2 := ∑ k, g k ^ 2 with hG2
  set S := ∑ k, g k * Hst k with hS
  set T := ∑ k, Hγ k k with hT
  set Q := ∑ i, ∑ j, g i * g j * Hγ i j with hQ
  have eΔ : ∑ j, Hs j j = -(2 * S) - G2 * Htt - a * T := by
    have r : -(2 * S) - G2 * Htt - a * T =
        ∑ j, (-(2 * (g j * Hst j)) - g j ^ 2 * Htt - a * Hγ j j) := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [r]
    exact Finset.sum_congr rfl fun j _ => by rw [hH]; ring
  have egp : ∑ i, g i * p i = -(a * G2) := by
    rw [hG2, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [hp]; ring
  have epst : ∑ j, p j * Hst j = -(a * S) := by
    rw [hS, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [hp]; ring
  have f1 : ∑ i, ∑ j, g i * g j ^ 2 * Hst i = G2 * S := by
    rw [mul_comm G2 S, hS, hG2, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have f2 : ∑ i, ∑ j, g i ^ 2 * g j * Hst j = G2 * S := by
    rw [hS, hG2, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have f3 : ∑ i, ∑ j, g i ^ 2 * g j ^ 2 * Htt = G2 ^ 2 * Htt := by
    rw [hG2, sq (∑ k, g k ^ 2), Finset.sum_mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]
  have eggH : ∑ i, g i * ∑ j, p j * Hs i j =
      a * (G2 * S + G2 * S + G2 ^ 2 * Htt + a * Q) := by
    have e : ∑ i, g i * ∑ j, p j * Hs i j = ∑ i, ∑ j, (a * (g i * g j ^ 2 * Hst i) +
        a * (g i ^ 2 * g j * Hst j) + a * (g i ^ 2 * g j ^ 2 * Htt) +
        a * (a * (g i * g j * Hγ i j))) :=
      Finset.sum_congr rfl fun i _ => by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [hp, hH]; ring
    rw [e]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [f1, f2, f3, hQ]
    ring
  have egH : ∑ i, g i * (p i * (∑ j, Hs j j + Htt) - ∑ j, p j * Hs i j - a * Hst i) =
      (∑ i, g i * p i) * (∑ j, Hs j j + Htt) - ∑ i, g i * ∑ j, p j * Hs i j - a * S := by
    rw [hS, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [egH, egp, eggH, epst, eΔ]
  ring

/-! ## The sign of `tr(P ∇²γ)` -/

/-- The bilinear form `B(v, w) = ∑ₖₗ vₖ wₗ Hₖₗ`. -/
def kadlecBilin {n : ℕ} (H : Fin n → Fin n → ℝ) (v w : Fin n → ℝ) : ℝ :=
  ∑ k, ∑ l, v k * w l * H k l

theorem kadlecBilin_single {n : ℕ} (H : Fin n → Fin n → ℝ) (i j : Fin n) :
    kadlecBilin H (Pi.single i 1) (Pi.single j 1) = H i j := by
  unfold kadlecBilin
  simp [Pi.single_apply]

/-- `B(c e_j - c' e_i, c e_j - c' e_i) = c² H_jj - c c' H_ji - c' c H_ij + c'² H_ii`. -/
theorem kadlecBilin_pair {n : ℕ} (H : Fin n → Fin n → ℝ) (i j : Fin n) (c c' : ℝ) :
    kadlecBilin H (c • Pi.single j 1 - c' • Pi.single i 1)
        (c • Pi.single j 1 - c' • Pi.single i 1) =
      c ^ 2 * H j j - c * c' * H j i - c' * c * H i j + c' ^ 2 * H i i := by
  have hexp : ∀ v w v' w' : Fin n → ℝ, kadlecBilin H (v - w) (v' - w') =
      kadlecBilin H v v' - kadlecBilin H v w' - kadlecBilin H w v' + kadlecBilin H w w' := by
    intro v w v' w'
    unfold kadlecBilin
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
      simp only [Pi.sub_apply]; ring
  have hsmul : ∀ (s s' : ℝ) (v w : Fin n → ℝ), kadlecBilin H (s • v) (s' • w) =
      s * s' * kadlecBilin H v w := by
    intro s s' v w
    unfold kadlecBilin
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hexp, hsmul, hsmul, hsmul, hsmul, kadlecBilin_single, kadlecBilin_single,
    kadlecBilin_single, kadlecBilin_single]
  ring

/-- **The sign of the boundary term.** For a positive semidefinite `H` (`B(v, v) ≥ 0`) and every
`g`: `(1 + |g|²) tr H - g · H g ≥ 0`. It is `tr H + ½ ∑ᵢⱼ B(gᵢ eⱼ - gⱼ eᵢ, gᵢ eⱼ - gⱼ eᵢ)`. -/
theorem trace_P_mul_nonneg {n : ℕ} (g : Fin n → ℝ) (H : Fin n → Fin n → ℝ)
    (hH : ∀ v, 0 ≤ kadlecBilin H v v) :
    0 ≤ (1 + ∑ k, g k ^ 2) * ∑ k, H k k - ∑ i, ∑ j, g i * g j * H i j := by
  have hT : 0 ≤ ∑ k, H k k := Finset.sum_nonneg fun k _ => by
    have := hH (Pi.single k 1)
    rwa [kadlecBilin_single] at this
  have hpair : 0 ≤ ∑ i, ∑ j, (g i ^ 2 * H j j - g i * g j * H j i - g j * g i * H i j +
      g j ^ 2 * H i i) := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
    have := hH (g i • Pi.single j 1 - g j • Pi.single i 1)
    rwa [kadlecBilin_pair] at this
  have e1 : ∑ i, ∑ j, g i ^ 2 * H j j = (∑ k, g k ^ 2) * ∑ k, H k k := by
    rw [Finset.sum_mul_sum]
  have e2 : ∑ i, ∑ j, g j ^ 2 * H i i = (∑ k, g k ^ 2) * ∑ k, H k k := by
    rw [Finset.sum_comm, Finset.sum_mul_sum]
  have e3 : ∑ i, ∑ j, g i * g j * H j i = ∑ i, ∑ j, g i * g j * H i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have e4 : ∑ i, ∑ j, g j * g i * H i j = ∑ i, ∑ j, g i * g j * H i j :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hpair
  rw [e1, e2, e3, e4] at hpair
  linarith

/-! ## The relations on the graph of `γ` -/

/-- The second partial derivatives `∂ᵢ ∂ⱼ γ = ∂ᵢ (∂ⱼ γ)` of a function on `ℝⁿ`. -/
def kadlecHess' {n : ℕ} (γ : (Fin n → ℝ) → ℝ) (i j : Fin n) (y : Fin n → ℝ) : ℝ :=
  fderiv ℝ (kadlecPartial' γ j) y (Pi.single i 1)

/-- The derivative of `y ↦ f(y, γ(y))`. -/
theorem kadlec_graph_hasFDerivAt {n : ℕ} {f : (Fin n → ℝ) × ℝ → ℝ} {γ : (Fin n → ℝ) → ℝ}
    {y : Fin n → ℝ} (hf : DifferentiableAt ℝ f (y, γ y)) (hγ : DifferentiableAt ℝ γ y) :
    HasFDerivAt (fun y => f (y, γ y))
      ((fderiv ℝ f (y, γ y)).comp
        ((ContinuousLinearMap.id ℝ (Fin n → ℝ)).prod (fderiv ℝ γ y))) y :=
  hf.hasFDerivAt.comp y ((hasFDerivAt_id y).prodMk hγ.hasFDerivAt)

/-- The chain rule on the graph: `∂ᵢ [f(y, γ(y))] = ∂ᵢ f + ∂ᵢ γ ∂ₜ f` at `(y, γ(y))`. -/
theorem kadlec_graph_partial {n : ℕ} {f : (Fin n → ℝ) × ℝ → ℝ} {γ : (Fin n → ℝ) → ℝ}
    {y : Fin n → ℝ} (hf : DifferentiableAt ℝ f (y, γ y)) (hγ : DifferentiableAt ℝ γ y)
    (i : Fin n) :
    fderiv ℝ (fun y => f (y, γ y)) y (Pi.single i 1) =
      kadlecPartial f (some i) (y, γ y) +
        kadlecPartial' γ i y * kadlecPartial f none (y, γ y) := by
  rw [(kadlec_graph_hasFDerivAt hf hγ).fderiv]
  have hsplit : ((Pi.single i 1, fderiv ℝ γ y (Pi.single i 1)) : (Fin n → ℝ) × ℝ) =
      kadlecDir (some i) + fderiv ℝ γ y (Pi.single i 1) • kadlecDir none := by
    simp [kadlecDir]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply]
  rw [hsplit, map_add, map_smul, smul_eq_mul]
  rfl

/-- The partial derivatives `∂ᵢ γ` of a `C²` function are `C¹`. -/
theorem contDiff_kadlecPartial' {n : ℕ} {γ : (Fin n → ℝ) → ℝ} (hγ : ContDiff ℝ 2 γ)
    (i : Fin n) : ContDiff ℝ 1 (kadlecPartial' γ i) := by
  unfold kadlecPartial'
  exact (hγ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

/-- **The first relation on the graph.** If `u(y, γ(y)) = 0` for every `y`, then
`∂ᵢ u = -∂ₜ u ∂ᵢ γ` on the graph. -/
theorem kadlec_graph_rel_one {n : ℕ} {u : (Fin n → ℝ) × ℝ → ℝ} {γ : (Fin n → ℝ) → ℝ}
    (hu : Differentiable ℝ u) (hγ : Differentiable ℝ γ) (h0 : ∀ y, u (y, γ y) = 0)
    (y : Fin n → ℝ) (i : Fin n) :
    kadlecPartial u (some i) (y, γ y) =
      -(kadlecPartial u none (y, γ y) * kadlecPartial' γ i y) := by
  have hz : (fun y => u (y, γ y)) = fun _ => (0 : ℝ) := funext h0
  have h := kadlec_graph_partial (hu (y, γ y)) (hγ y) i
  rw [hz, (hasFDerivAt_const (0 : ℝ) y).fderiv, _root_.zero_apply] at h
  linarith

/-- **The second relation on the graph.** If `u ∈ C³` and `γ ∈ C²` with `u(y, γ(y)) = 0`, then on
the graph `∂ᵢⱼu = -∂ⱼγ ∂ₜᵢu - ∂ᵢγ ∂ₜⱼu - ∂ᵢγ ∂ⱼγ ∂ₜₜu - ∂ⱼᵢγ ∂ₜu`. -/
theorem kadlec_graph_rel_two {n : ℕ} {u : (Fin n → ℝ) × ℝ → ℝ} {γ : (Fin n → ℝ) → ℝ}
    (hu : ContDiff ℝ 3 u) (hγ : ContDiff ℝ 2 γ) (h0 : ∀ y, u (y, γ y) = 0)
    (y : Fin n → ℝ) (i j : Fin n) :
    kadlecHess u (some i) (some j) (y, γ y) =
      -(kadlecPartial' γ j y * kadlecHess u none (some i) (y, γ y)) -
        kadlecPartial' γ i y * kadlecHess u none (some j) (y, γ y) -
        kadlecPartial' γ i y * kadlecPartial' γ j y * kadlecHess u none none (y, γ y) -
        kadlecHess' γ j i y * kadlecPartial u none (y, γ y) := by
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have hud : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hγd : Differentiable ℝ γ := hγ.differentiable (by norm_num)
  have hP : ∀ b, Differentiable ℝ (kadlecPartial u b) := fun b =>
    (contDiff_kadlecPartial hu (m := 2) (by norm_num) b).differentiable (by norm_num)
  have hγ' : Differentiable ℝ (kadlecPartial' γ i) :=
    (contDiff_kadlecPartial' hγ i).differentiable (by norm_num)
  -- `R(y) = ∂ᵢu + ∂ᵢγ ∂ₜu` vanishes on the graph
  have hR : (fun y => kadlecPartial u (some i) (y, γ y) +
      kadlecPartial' γ i y * kadlecPartial u none (y, γ y)) = fun _ => (0 : ℝ) := by
    funext y'
    rw [kadlec_graph_rel_one hud hγd h0 y' i]
    ring
  have hA : DifferentiableAt ℝ (fun y => kadlecPartial u (some i) (y, γ y)) y :=
    (kadlec_graph_hasFDerivAt (hP (some i) (y, γ y)) (hγd y)).differentiableAt
  have hC : DifferentiableAt ℝ (fun y => kadlecPartial u none (y, γ y)) y :=
    (kadlec_graph_hasFDerivAt (hP none (y, γ y)) (hγd y)).differentiableAt
  have hD := congrArg (fun F => fderiv ℝ F y (Pi.single j 1)) hR
  rw [(hasFDerivAt_const (0 : ℝ) y).fderiv, _root_.zero_apply, fderiv_fun_add hA
    ((hγ' y).fun_mul hC), fderiv_fun_mul (hγ' y) hC] at hD
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul] at hD
  rw [kadlec_graph_partial (hP (some i) (y, γ y)) (hγd y) j,
    kadlec_graph_partial (hP none (y, γ y)) (hγd y) j] at hD
  have e1 : kadlecPartial (kadlecPartial u (some i)) (some j) (y, γ y) =
      kadlecHess u (some i) (some j) (y, γ y) := kadlecHess_comm hu2 _ _ _
  have e2 : kadlecPartial (kadlecPartial u (some i)) none (y, γ y) =
      kadlecHess u none (some i) (y, γ y) := rfl
  have e3 : kadlecPartial (kadlecPartial u none) (some j) (y, γ y) =
      kadlecHess u none (some j) (y, γ y) := kadlecHess_comm hu2 _ _ _
  have e4 : kadlecPartial (kadlecPartial u none) none (y, γ y) =
      kadlecHess u none none (y, γ y) := rfl
  have e5 : fderiv ℝ (kadlecPartial' γ i) y (Pi.single j 1) = kadlecHess' γ j i y := rfl
  rw [e1, e2, e3, e4, e5] at hD
  linarith

/-- **The boundary term on the graph.** For `u ∈ C³`, `γ ∈ C²` with `u(y, γ(y)) = 0`:
`∑ᵢ ∂ᵢγ Vᵢ - Vₜ = (∂ₜu)² ((1 + |∇γ|²) tr ∇²γ - ∇γ · ∇²γ ∇γ)` at `(y, γ(y))`,
`V = kadlecField u`. -/
theorem kadlec_boundary_term {n : ℕ} {u : (Fin n → ℝ) × ℝ → ℝ} {γ : (Fin n → ℝ) → ℝ}
    (hu : ContDiff ℝ 3 u) (hγ : ContDiff ℝ 2 γ) (h0 : ∀ y, u (y, γ y) = 0)
    (y : Fin n → ℝ) :
    (∑ i, kadlecPartial' γ i y * kadlecField u (some i) (y, γ y)) -
        kadlecField u none (y, γ y) =
      kadlecPartial u none (y, γ y) ^ 2 *
        ((1 + ∑ k, kadlecPartial' γ k y ^ 2) * ∑ k, kadlecHess' γ k k y -
          ∑ i, ∑ j, kadlecPartial' γ i y * kadlecPartial' γ j y * kadlecHess' γ j i y) := by
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have hud : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hγd : Differentiable ℝ γ := hγ.differentiable (by norm_num)
  have hΔ : kadlecLaplacian u (y, γ y) =
      ∑ j, kadlecHess u (some j) (some j) (y, γ y) + kadlecHess u none none (y, γ y) := by
    unfold kadlecLaplacian
    rw [Fintype.sum_option]
    ring
  have eFi : ∀ i, kadlecField u (some i) (y, γ y) =
      kadlecPartial u (some i) (y, γ y) *
          (∑ j, kadlecHess u (some j) (some j) (y, γ y) + kadlecHess u none none (y, γ y)) -
        ∑ j, kadlecPartial u (some j) (y, γ y) * kadlecHess u (some i) (some j) (y, γ y) -
        kadlecPartial u none (y, γ y) * kadlecHess u none (some i) (y, γ y) := by
    intro i
    unfold kadlecField
    rw [hΔ, Fintype.sum_option, kadlecHess_comm hu2 _ (some i) none]
    ring
  have eFt : kadlecField u none (y, γ y) =
      kadlecPartial u none (y, γ y) *
          (∑ j, kadlecHess u (some j) (some j) (y, γ y) + kadlecHess u none none (y, γ y)) -
        ∑ j, kadlecPartial u (some j) (y, γ y) * kadlecHess u none (some j) (y, γ y) -
        kadlecPartial u none (y, γ y) * kadlecHess u none none (y, γ y) := by
    unfold kadlecField
    rw [hΔ, Fintype.sum_option]
    ring
  simp only [eFi]
  rw [eFt]
  exact kadlec_boundary_algebra (fun i => kadlecPartial' γ i y) (fun i j => kadlecHess' γ j i y)
    (kadlecPartial u none (y, γ y)) (fun i => kadlecPartial u (some i) (y, γ y))
    (fun i j => kadlecHess u (some i) (some j) (y, γ y))
    (fun i => kadlecHess u none (some i) (y, γ y)) (kadlecHess u none none (y, γ y))
    (fun i => by rw [kadlec_graph_rel_one hud hγd h0 y i])
    (fun i j => kadlec_graph_rel_two hu hγ h0 y i j)

/-! ## Convexity and the sign of the Hessian -/

/-- The second partial derivatives as the second derivative: `∂ᵢ ∂ⱼ γ = D²γ(eᵢ, eⱼ)`. -/
theorem kadlecHess'_eq {n : ℕ} {γ : (Fin n → ℝ) → ℝ} {y : Fin n → ℝ}
    (hγ : DifferentiableAt ℝ (fderiv ℝ γ) y) (i j : Fin n) :
    kadlecHess' γ i j y = fderiv ℝ (fderiv ℝ γ) y (Pi.single i 1) (Pi.single j 1) := by
  unfold kadlecHess' kadlecPartial'
  rw [(hγ.hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single j (1 : ℝ)) y)).fderiv]
  simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]

/-- The quadratic form of the coordinate Hessian is the second derivative:
`∑ₖₗ vₖ vₗ ∂ₗ∂ₖγ = D²γ(v, v)`. -/
theorem kadlecBilin_hess_eq {n : ℕ} {γ : (Fin n → ℝ) → ℝ} {y : Fin n → ℝ}
    (hγ : DifferentiableAt ℝ (fderiv ℝ γ) y) (v : Fin n → ℝ) :
    kadlecBilin (fun i j => kadlecHess' γ j i y) v v = fderiv ℝ (fderiv ℝ γ) y v v := by
  set D := fderiv ℝ (fderiv ℝ γ) y
  have hv : v = ∑ k, v k • (Pi.single k 1 : Fin n → ℝ) := by
    ext m
    simp [Finset.sum_apply, Pi.single_apply]
  unfold kadlecBilin
  simp only [kadlecHess'_eq hγ]
  conv_rhs => rw [hv]
  simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

/-- **The Hessian of a convex `C²` function is positive semidefinite**: `D²γ(y)(v, v) ≥ 0`. On the
line `s ↦ y + s v`, `φ = γ(y + s v)` is convex, so `φ'` is monotone and `φ''(0) ≥ 0`. -/
theorem fderiv_fderiv_nonneg_of_convexOn {n : ℕ} {γ : (Fin n → ℝ) → ℝ} (hγ : ContDiff ℝ 2 γ)
    (hc : ConvexOn ℝ univ γ) (y v : Fin n → ℝ) : 0 ≤ fderiv ℝ (fderiv ℝ γ) y v v := by
  have hγd : Differentiable ℝ γ := hγ.differentiable (by norm_num)
  have hγ2 : Differentiable ℝ (fderiv ℝ γ) :=
    (hγ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  set ℓ : ℝ → (Fin n → ℝ) := fun s => y + s • v with hℓ
  have hℓd : ∀ s, HasDerivAt ℓ v s := fun s => by
    simpa [hℓ] using ((hasDerivAt_id s).smul_const v).const_add y
  -- `φ = γ ∘ ℓ` is convex on `ℝ`
  have hφc : ConvexOn ℝ univ (γ ∘ ℓ) := by
    have h := hc.comp_affineMap (AffineMap.lineMap y (y + v))
    have e : (γ ∘ ⇑(AffineMap.lineMap y (y + v) : ℝ →ᵃ[ℝ] (Fin n → ℝ))) = γ ∘ ℓ := by
      funext s
      simp [hℓ, AffineMap.lineMap_apply_module', add_comm]
    rw [Set.preimage_univ, e] at h
    exact h
  -- `φ' (s) = Dγ(ℓ s) v`
  have hφd : ∀ s, HasDerivAt (γ ∘ ℓ) (fderiv ℝ γ (ℓ s) v) s := fun s =>
    (hγd (ℓ s)).hasFDerivAt.comp_hasDerivAt s (hℓd s)
  have hderiv : deriv (γ ∘ ℓ) = fun s => fderiv ℝ γ (ℓ s) v := funext fun s => (hφd s).deriv
  have hmono : MonotoneOn (deriv (γ ∘ ℓ)) univ :=
    hφc.monotoneOn_deriv fun s _ => (hφd s).differentiableAt
  rw [hderiv] at hmono
  -- `φ'' (0) = D²γ(y)(v, v)`
  have hφ2 : HasDerivAt (fun s => fderiv ℝ γ (ℓ s) v) (fderiv ℝ (fderiv ℝ γ) y v v) 0 := by
    have h1 : HasDerivAt (fun s => fderiv ℝ γ (ℓ s)) (fderiv ℝ (fderiv ℝ γ) (ℓ 0) v) 0 :=
      (hγ2 (ℓ 0)).hasFDerivAt.comp_hasDerivAt 0 (hℓd 0)
    have hℓ0 : ℓ 0 = y := by simp [hℓ]
    rw [hℓ0] at h1
    simpa using h1.clm_apply (hasDerivAt_const 0 v)
  have hlim := hφ2.tendsto_slope_zero_right
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  have hle := hmono (mem_univ 0) (mem_univ s) hs.le
  simp only [zero_add, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.2 hs.le) (sub_nonneg.2 (by simpa using hle))

/-- **The sign of Kadlec's boundary term on a convex chart**: for a convex `C²` function `γ`,
`(1 + |∇γ|²) tr ∇²γ - ∇γ · ∇²γ ∇γ ≥ 0`. -/
theorem kadlec_boundary_sign {n : ℕ} {γ : (Fin n → ℝ) → ℝ} (hγ : ContDiff ℝ 2 γ)
    (hc : ConvexOn ℝ univ γ) (y : Fin n → ℝ) :
    0 ≤ (1 + ∑ k, kadlecPartial' γ k y ^ 2) * ∑ k, kadlecHess' γ k k y -
      ∑ i, ∑ j, kadlecPartial' γ i y * kadlecPartial' γ j y * kadlecHess' γ j i y := by
  have hγ2 : DifferentiableAt ℝ (fderiv ℝ γ) y :=
    ((hγ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) y
  exact trace_P_mul_nonneg (fun k => kadlecPartial' γ k y) (fun i j => kadlecHess' γ j i y)
    fun v => by
      rw [kadlecBilin_hess_eq hγ2]
      exact fderiv_fderiv_nonneg_of_convexOn hγ hc y v

/-! ## The divergence theorem on the supergraph `{t > γ(y)}` in flat coordinates

Filled gap (AKM 28572-28586; the book cites Grisvard). For `W ∈ C¹_c` and `γ ∈ C¹`,
`∫_{t > γ(y)} ∇·W = ∫_{ℝⁿ} (∇γ · W' - Wₜ)(y, γ(y)) dy`. After the shear
`(y, s) ↦ (y, s + γ(y))`, the region is the half space `{s > 0}`. The `t`-derivatives integrate in
`s` by the fundamental theorem of calculus. The `yᵢ`-derivatives of the sheared field integrate to
`0` over the half space, since `{s > 0}` is invariant in the direction `(eᵢ, 0)`. -/

/-- The slice `s ↦ F(y, s + c)` of a compactly supported `F` has compact support. -/
theorem hasCompactSupport_slice_kad {n : ℕ} {F : (Fin n → ℝ) × ℝ → ℝ} (hF : HasCompactSupport F)
    (y : Fin n → ℝ) (c : ℝ) : HasCompactSupport (fun s : ℝ => F (y, s + c)) :=
  HasCompactSupport.intro
    (hF.isCompact.image (f := fun z : (Fin n → ℝ) × ℝ => z.2 - c)
      (continuous_snd.sub continuous_const))
    fun s hs => image_eq_zero_of_notMem_tsupport fun h => hs ⟨_, h, by simp⟩

/-- The sheared function `z ↦ F(z.1, z.2 + γ(z.1))` of a compactly supported `F` has compact
support. -/
theorem hasCompactSupport_shear_kad {n : ℕ} {γ : (Fin n → ℝ) → ℝ} (hγ : Continuous γ)
    {F : (Fin n → ℝ) × ℝ → ℝ} (hF : HasCompactSupport F) :
    HasCompactSupport (fun z : (Fin n → ℝ) × ℝ => F (z.1, z.2 + γ z.1)) :=
  HasCompactSupport.intro
    (hF.isCompact.image (continuous_fst.prodMk (continuous_snd.sub (hγ.comp continuous_fst))))
    fun z hz => image_eq_zero_of_notMem_tsupport fun h => hz ⟨_, h, by simp⟩

/-- The trace `y ↦ F(y, γ(y))` of a compactly supported `F` has compact support. -/
theorem hasCompactSupport_graph_kad {n : ℕ} {γ : (Fin n → ℝ) → ℝ} {F : (Fin n → ℝ) × ℝ → ℝ}
    (hF : HasCompactSupport F) : HasCompactSupport (fun y => F (y, γ y)) :=
  HasCompactSupport.intro (hF.isCompact.image continuous_fst)
    fun _ hy => image_eq_zero_of_notMem_tsupport fun h => hy ⟨_, h, rfl⟩

/-- The fundamental theorem of calculus in `t` on a half line:
`∫_0^∞ ∂ₜG(y, s + c) ds = -G(y, c)` for `G ∈ C¹_c`. -/
theorem kadlec_integral_Ioi_partial_none {n : ℕ} {G : (Fin n → ℝ) × ℝ → ℝ} (hG : ContDiff ℝ 1 G)
    (hGc : HasCompactSupport G) (y : Fin n → ℝ) (c : ℝ) :
    ∫ s in Ioi (0 : ℝ), kadlecPartial G none (y, s + c) = -G (y, c) := by
  have hd : ∀ s ∈ Ici (0 : ℝ),
      HasDerivAt (fun s => G (y, s + c)) (kadlecPartial G none (y, s + c)) s := fun s _ =>
    (hG.differentiable (by norm_num) (y, s + c)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_const s y).prodMk ((hasDerivAt_id s).add_const c))
  have hcont : Continuous (fun s => kadlecPartial G none (y, s + c)) :=
    (contDiff_kadlecPartial hG (m := 0) (by simp) none).continuous.comp
      (continuous_const.prodMk (continuous_id.add continuous_const))
  have hint : IntegrableOn (fun s => kadlecPartial G none (y, s + c)) (Ioi 0) :=
    (hcont.integrable_of_hasCompactSupport
      (hasCompactSupport_slice_kad (hGc.fderiv_apply ℝ (kadlecDir none)) y c)).integrableOn
  have htend : Tendsto (fun s => G (y, s + c)) atTop (𝓝 0) := by
    have h := hasCompactSupport_slice_kad hGc y c
    rw [hasCompactSupport_iff_eventuallyEq, Filter.coclosedCompact_eq_cocompact] at h
    exact h.filter_mono _root_.atTop_le_cocompact |>.tendsto
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd hint htend]
  simp

/-- The chain rule for the shear: `∂ᵢ[G(z.1, z.2 + γ(z.1))] = ∂ᵢG + ∂ᵢγ ∂ₜG` at the sheared
point. -/
theorem kadlec_shear_partial_some {n : ℕ} {G : (Fin n → ℝ) × ℝ → ℝ} {γ : (Fin n → ℝ) → ℝ}
    {z : (Fin n → ℝ) × ℝ} (hG : DifferentiableAt ℝ G (z.1, z.2 + γ z.1))
    (hγ : DifferentiableAt ℝ γ z.1) (i : Fin n) :
    kadlecPartial (fun z : (Fin n → ℝ) × ℝ => G (z.1, z.2 + γ z.1)) (some i) z =
      kadlecPartial G (some i) (z.1, z.2 + γ z.1) +
        kadlecPartial' γ i z.1 * kadlecPartial G none (z.1, z.2 + γ z.1) := by
  obtain ⟨L, hL⟩ : ∃ L : ((Fin n → ℝ) × ℝ) →L[ℝ] ((Fin n → ℝ) × ℝ),
      L = (ContinuousLinearMap.fst ℝ (Fin n → ℝ) ℝ).prod
        (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ℝ +
          (fderiv ℝ γ z.1).comp (ContinuousLinearMap.fst ℝ (Fin n → ℝ) ℝ)) := ⟨_, rfl⟩
  have hS : HasFDerivAt (fun z : (Fin n → ℝ) × ℝ => (z.1, z.2 + γ z.1)) L z := by
    rw [hL]
    exact hasFDerivAt_fst.prodMk (hasFDerivAt_snd.add (hγ.hasFDerivAt.comp z hasFDerivAt_fst))
  have hc : HasFDerivAt (fun z : (Fin n → ℝ) × ℝ => G (z.1, z.2 + γ z.1))
      ((fderiv ℝ G (z.1, z.2 + γ z.1)).comp L) z := hG.hasFDerivAt.comp z hS
  have hv : L (kadlecDir (some i)) =
      kadlecDir (some i) + fderiv ℝ γ z.1 (Pi.single i 1) • kadlecDir none := by
    rw [hL]
    simp [kadlecDir]
  unfold kadlecPartial
  rw [hc.fderiv, ContinuousLinearMap.comp_apply, hv, map_add, map_smul, smul_eq_mul]
  rfl

/-- **The shear.** For continuous `γ` and continuous compactly supported `F`:
`∫_{t > γ(y)} F = ∫_{s > 0} F(y, s + γ(y))` (Fubini and the translation invariance in `t`). -/
theorem kadlec_integral_supergraph_shear {n : ℕ} {γ : (Fin n → ℝ) → ℝ} (hγ : Continuous γ)
    {F : (Fin n → ℝ) × ℝ → ℝ} (hF : Continuous F) (hFc : HasCompactSupport F) :
    ∫ z in {z : (Fin n → ℝ) × ℝ | γ z.1 < z.2}, F z =
      ∫ z in {z : (Fin n → ℝ) × ℝ | 0 < z.2}, F (z.1, z.2 + γ z.1) := by
  have hΩ : MeasurableSet {z : (Fin n → ℝ) × ℝ | γ z.1 < z.2} :=
    measurableSet_lt (hγ.measurable.comp measurable_fst) measurable_snd
  have hH : MeasurableSet {z : (Fin n → ℝ) × ℝ | 0 < z.2} :=
    measurableSet_lt measurable_const measurable_snd
  have hFi : Integrable F := hF.integrable_of_hasCompactSupport hFc
  have hSi : Integrable (fun z : (Fin n → ℝ) × ℝ => F (z.1, z.2 + γ z.1)) :=
    (hF.comp (continuous_fst.prodMk (continuous_snd.add (hγ.comp continuous_fst)))
      ).integrable_of_hasCompactSupport (hasCompactSupport_shear_kad hγ hFc)
  have h1 : Integrable ({z : (Fin n → ℝ) × ℝ | γ z.1 < z.2}.indicator F)
      ((volume : Measure (Fin n → ℝ)).prod (volume : Measure ℝ)) := hFi.indicator hΩ
  have h2 : Integrable ({z : (Fin n → ℝ) × ℝ | 0 < z.2}.indicator
      fun z : (Fin n → ℝ) × ℝ => F (z.1, z.2 + γ z.1))
      ((volume : Measure (Fin n → ℝ)).prod (volume : Measure ℝ)) := hSi.indicator hH
  rw [← integral_indicator hΩ, ← integral_indicator hH, Measure.volume_eq_prod,
    integral_prod _ h1, integral_prod _ h2]
  congr 1
  funext y
  have e : ∀ s : ℝ, {z : (Fin n → ℝ) × ℝ | 0 < z.2}.indicator
      (fun z : (Fin n → ℝ) × ℝ => F (z.1, z.2 + γ z.1)) (y, s) =
      {z : (Fin n → ℝ) × ℝ | γ z.1 < z.2}.indicator F (y, s + γ y) := by
    intro s
    by_cases hs : 0 < s
    · rw [Set.indicator_of_mem (show (y, s) ∈ {z : (Fin n → ℝ) × ℝ | 0 < z.2} from hs),
        Set.indicator_of_mem (show (y, s + γ y) ∈ {z : (Fin n → ℝ) × ℝ | γ z.1 < z.2} from
          show γ y < s + γ y by linarith)]
    · rw [Set.indicator_of_notMem (show (y, s) ∉ {z : (Fin n → ℝ) × ℝ | 0 < z.2} from hs),
        Set.indicator_of_notMem (show (y, s + γ y) ∉ {z : (Fin n → ℝ) × ℝ | γ z.1 < z.2} from
          fun h => hs (by have h' : γ y < s + γ y := h; linarith))]
  simp only [e]
  exact (integral_add_right_eq_self
    (fun t => {z : (Fin n → ℝ) × ℝ | γ z.1 < z.2}.indicator F (y, t)) (γ y)).symm

/-- The `t`-derivative on the half space: for continuous `φ` and `G ∈ C¹_c`,
`∫_{s > 0} φ(y) ∂ₜG(y, s + γ(y)) = -∫ φ(y) G(y, γ(y)) dy`. -/
theorem kadlec_integral_half_shear {n : ℕ} {γ : (Fin n → ℝ) → ℝ} (hγ : Continuous γ)
    {φ : (Fin n → ℝ) → ℝ} (hφ : Continuous φ) {G : (Fin n → ℝ) × ℝ → ℝ} (hG : ContDiff ℝ 1 G)
    (hGc : HasCompactSupport G) :
    ∫ z in {z : (Fin n → ℝ) × ℝ | 0 < z.2}, φ z.1 * kadlecPartial G none (z.1, z.2 + γ z.1) =
      -∫ y, φ y * G (y, γ y) := by
  have hH : MeasurableSet {z : (Fin n → ℝ) × ℝ | 0 < z.2} :=
    measurableSet_lt measurable_const measurable_snd
  have hPt : Continuous (kadlecPartial G none) :=
    (contDiff_kadlecPartial hG (m := 0) (by simp) none).continuous
  have hc : Continuous
      (fun z : (Fin n → ℝ) × ℝ => φ z.1 * kadlecPartial G none (z.1, z.2 + γ z.1)) := by
    fun_prop
  have hs : HasCompactSupport
      (fun z : (Fin n → ℝ) × ℝ => φ z.1 * kadlecPartial G none (z.1, z.2 + γ z.1)) :=
    (hasCompactSupport_shear_kad hγ (hGc.fderiv_apply ℝ (kadlecDir none))).mono
      fun _ hz => right_ne_zero_of_mul hz
  have hfi : Integrable
      (fun z : (Fin n → ℝ) × ℝ => φ z.1 * kadlecPartial G none (z.1, z.2 + γ z.1)) :=
    hc.integrable_of_hasCompactSupport hs
  have h1 : Integrable ({z : (Fin n → ℝ) × ℝ | 0 < z.2}.indicator
      fun z : (Fin n → ℝ) × ℝ => φ z.1 * kadlecPartial G none (z.1, z.2 + γ z.1))
      ((volume : Measure (Fin n → ℝ)).prod (volume : Measure ℝ)) := hfi.indicator hH
  rw [← integral_indicator hH, Measure.volume_eq_prod, integral_prod _ h1, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  have e : ∀ s : ℝ, {z : (Fin n → ℝ) × ℝ | 0 < z.2}.indicator
      (fun z : (Fin n → ℝ) × ℝ => φ z.1 * kadlecPartial G none (z.1, z.2 + γ z.1)) (y, s) =
      (Ioi (0 : ℝ)).indicator (fun s => φ y * kadlecPartial G none (y, s + γ y)) s := by
    intro s
    by_cases hs : 0 < s
    · rw [Set.indicator_of_mem (show (y, s) ∈ {z : (Fin n → ℝ) × ℝ | 0 < z.2} from hs),
        Set.indicator_of_mem (show s ∈ Ioi (0 : ℝ) from hs)]
    · rw [Set.indicator_of_notMem (show (y, s) ∉ {z : (Fin n → ℝ) × ℝ | 0 < z.2} from hs),
        Set.indicator_of_notMem (show s ∉ Ioi (0 : ℝ) from hs)]
  simp only [e]
  rw [integral_indicator measurableSet_Ioi, integral_const_mul,
    kadlec_integral_Ioi_partial_none hG hGc y (γ y), mul_neg]

/-- The `yᵢ`-derivative on the half space: `∫_{s > 0} ∂ᵢG = 0` for `G ∈ C¹_c`. The indicator of
`{s > 0}` has the line derivative `0` in the direction `(eᵢ, 0)`, and integration by parts
applies. -/
theorem kadlec_integral_half_partial_some {n : ℕ} {G : (Fin n → ℝ) × ℝ → ℝ}
    (hG : ContDiff ℝ 1 G) (hGc : HasCompactSupport G) (i : Fin n) :
    ∫ z in {z : (Fin n → ℝ) × ℝ | 0 < z.2}, kadlecPartial G (some i) z = 0 := by
  set H : Set ((Fin n → ℝ) × ℝ) := {z | 0 < z.2} with hHdef
  have hH : MeasurableSet H := measurableSet_lt measurable_const measurable_snd
  rw [Measure.volume_eq_prod]
  set f : (Fin n → ℝ) × ℝ → ℝ := H.indicator fun _ => 1 with hf
  have hGi : Integrable G := hG.continuous.integrable_of_hasCompactSupport hGc
  have hG'c : Continuous (kadlecPartial G (some i)) :=
    (contDiff_kadlecPartial hG (m := 0) (by simp) (some i)).continuous
  have hG'i : Integrable (kadlecPartial G (some i)) :=
    hG'c.integrable_of_hasCompactSupport (hGc.fderiv_apply ℝ (kadlecDir (some i)))
  have hline : ∀ x, HasLineDerivAt ℝ f 0 x (kadlecDir (some i)) := by
    intro x
    have e : (fun t : ℝ => f (x + t • kadlecDir (some i))) = fun _ => f x := by
      funext t
      simp [hf, hHdef, Set.indicator_apply, kadlecDir]
    show HasDerivAt (fun t : ℝ => f (x + t • kadlecDir (some i))) 0 0
    rw [e]
    exact hasDerivAt_const 0 (f x)
  have e1 : (fun x => ContinuousLinearMap.mul ℝ ℝ (f x) (kadlecPartial G (some i) x)) =
      H.indicator (kadlecPartial G (some i)) := by
    funext x
    by_cases hx : x ∈ H <;> simp [hf, hx]
  have e2 : (fun x => ContinuousLinearMap.mul ℝ ℝ (f x) (G x)) = H.indicator G := by
    funext x
    by_cases hx : x ∈ H <;> simp [hf, hx]
  have e3 : (fun x => ContinuousLinearMap.mul ℝ ℝ (0 : ℝ) (G x)) = fun _ => (0 : ℝ) := by
    funext x
    simp
  have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := (volume : Measure (Fin n → ℝ)).prod (volume : Measure ℝ))
    (B := ContinuousLinearMap.mul ℝ ℝ) (f := f) (f' := fun _ => (0 : ℝ)) (g := G)
    (g' := kadlecPartial G (some i)) (v := kadlecDir (some i))
    (by rw [e3]; exact integrable_zero _ _ _) (by rw [e1]; exact hG'i.indicator hH)
    (by rw [e2]; exact hGi.indicator hH) (fun x _ => hline x)
    (fun x _ => (hG.differentiable (by norm_num) x).hasFDerivAt.hasLineDerivAt _)
  calc _ = ∫ x, ContinuousLinearMap.mul ℝ ℝ (f x) (kadlecPartial G (some i) x)
          ∂((volume : Measure (Fin n → ℝ)).prod (volume : Measure ℝ)) := by
        rw [e1, integral_indicator hH]
    _ = -∫ x, ContinuousLinearMap.mul ℝ ℝ (0 : ℝ) (G x)
          ∂((volume : Measure (Fin n → ℝ)).prod (volume : Measure ℝ)) := h
    _ = 0 := by rw [e3, integral_zero, neg_zero]

/-- The `yᵢ`-derivatives after the shear:
`∫_{s > 0} ∂ᵢG(y, s + γ(y)) = ∫ ∂ᵢγ(y) G(y, γ(y)) dy` for `G ∈ C¹_c`, `γ ∈ C¹`. -/
theorem kadlec_integral_half_some {n : ℕ} {γ : (Fin n → ℝ) → ℝ} (hγ : ContDiff ℝ 1 γ)
    {G : (Fin n → ℝ) × ℝ → ℝ} (hG : ContDiff ℝ 1 G) (hGc : HasCompactSupport G) (i : Fin n) :
    ∫ z in {z : (Fin n → ℝ) × ℝ | 0 < z.2}, kadlecPartial G (some i) (z.1, z.2 + γ z.1) =
      ∫ y, kadlecPartial' γ i y * G (y, γ y) := by
  have hγc : Continuous γ := hγ.continuous
  have hSc : ContDiff ℝ 1 (fun z : (Fin n → ℝ) × ℝ => (z.1, z.2 + γ z.1)) :=
    contDiff_fst.prodMk (contDiff_snd.add (hγ.comp contDiff_fst))
  have hG' : ContDiff ℝ 1 (fun z : (Fin n → ℝ) × ℝ => G (z.1, z.2 + γ z.1)) := hG.comp hSc
  have hG'c := hasCompactSupport_shear_kad hγc hGc
  have hγ' : Continuous (kadlecPartial' γ i) :=
    (hγ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have e : ∀ z : (Fin n → ℝ) × ℝ, kadlecPartial G (some i) (z.1, z.2 + γ z.1) =
      kadlecPartial (fun z : (Fin n → ℝ) × ℝ => G (z.1, z.2 + γ z.1)) (some i) z -
        kadlecPartial' γ i z.1 * kadlecPartial G none (z.1, z.2 + γ z.1) := fun z => by
    rw [kadlec_shear_partial_some (hG.differentiable (by norm_num) _)
      (hγ.differentiable (by norm_num) _) i]
    ring
  have hc1 : Continuous
      (kadlecPartial (fun z : (Fin n → ℝ) × ℝ => G (z.1, z.2 + γ z.1)) (some i)) :=
    (contDiff_kadlecPartial hG' (m := 0) (by simp) (some i)).continuous
  have hi1 : Integrable
      (kadlecPartial (fun z : (Fin n → ℝ) × ℝ => G (z.1, z.2 + γ z.1)) (some i)) :=
    hc1.integrable_of_hasCompactSupport (hG'c.fderiv_apply ℝ (kadlecDir (some i)))
  have hPt : Continuous (kadlecPartial G none) :=
    (contDiff_kadlecPartial hG (m := 0) (by simp) none).continuous
  have hi2 : Integrable (fun z : (Fin n → ℝ) × ℝ =>
      kadlecPartial' γ i z.1 * kadlecPartial G none (z.1, z.2 + γ z.1)) :=
    ((hγ'.comp continuous_fst).mul (hPt.comp hSc.continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_left (f := fun z : (Fin n → ℝ) × ℝ => kadlecPartial' γ i z.1)
        (hasCompactSupport_shear_kad hγc (hGc.fderiv_apply ℝ (kadlecDir none))))
  simp only [e]
  rw [integral_sub hi1.integrableOn hi2.integrableOn,
    kadlec_integral_half_partial_some hG' hG'c i, kadlec_integral_half_shear hγc hγ' hG hGc,
    zero_sub, neg_neg]

/-- **The divergence theorem on the supergraph in flat coordinates.** For `γ ∈ C¹` and a field
`W = (W_a)` with `W_a ∈ C¹_c`:
`∫_{t > γ(y)} ∑_a ∂_a W_a = ∫ (∑ᵢ ∂ᵢγ(y) Wᵢ(y, γ(y)) - Wₜ(y, γ(y))) dy`.
Filled gap (AKM 28572-28586): flat-chart integrals in place of the surface measure. -/
theorem kadlec_flat_divergence {n : ℕ} {γ : (Fin n → ℝ) → ℝ} (hγ : ContDiff ℝ 1 γ)
    {W : Option (Fin n) → (Fin n → ℝ) × ℝ → ℝ} (hW : ∀ a, ContDiff ℝ 1 (W a))
    (hWc : ∀ a, HasCompactSupport (W a)) :
    ∫ z in {z : (Fin n → ℝ) × ℝ | γ z.1 < z.2}, ∑ a, kadlecPartial (W a) a z =
      ∫ y, ((∑ i, kadlecPartial' γ i y * W (some i) (y, γ y)) - W none (y, γ y)) := by
  have hγc : Continuous γ := hγ.continuous
  have hP : ∀ a b, Continuous (kadlecPartial (W a) b) := fun a b =>
    (contDiff_kadlecPartial (hW a) (m := 0) (by simp) b).continuous
  have hPc : ∀ a b, HasCompactSupport (kadlecPartial (W a) b) := fun a b =>
    (hWc a).fderiv_apply ℝ (kadlecDir b)
  have hγ' : ∀ i, Continuous (kadlecPartial' γ i) := fun i =>
    (hγ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hg : ∀ a, Continuous fun y => W a (y, γ y) := fun a =>
    (hW a).continuous.comp (continuous_id.prodMk hγc)
  have hgi : ∀ i, Integrable fun y => kadlecPartial' γ i y * W (some i) (y, γ y) := fun i =>
    ((hγ' i).mul (hg (some i))).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_left (f := kadlecPartial' γ i)
        (hasCompactSupport_graph_kad (γ := γ) (hWc (some i))))
  have hni : Integrable fun y => W none (y, γ y) :=
    (hg none).integrable_of_hasCompactSupport (hasCompactSupport_graph_kad (hWc none))
  have h1 := kadlec_integral_half_shear hγc (φ := fun _ => (1 : ℝ)) continuous_const (hW none)
    (hWc none)
  simp only [one_mul] at h1
  have hPi : ∀ a, Integrable (kadlecPartial (W a) a) := fun a =>
    (hP a a).integrable_of_hasCompactSupport (hPc a a)
  rw [integral_finsetSum _ fun a _ => (hPi a).integrableOn,
    Finset.sum_congr rfl fun a _ => kadlec_integral_supergraph_shear hγc (hP a a) (hPc a a),
    Fintype.sum_option, h1,
    Finset.sum_congr rfl fun i _ => kadlec_integral_half_some hγ (hW (some i)) (hWc (some i)) i,
    integral_sub (integrable_finsetSum _ fun i _ => hgi i) hni,
    integral_finsetSum _ fun i _ => hgi i]
  ring

/-! ## Kadlec's identity on one chart -/

/-- The Kadlec field of a `C³` function is `C¹`. -/
theorem contDiff_kadlecField {n : ℕ} {u : (Fin n → ℝ) × ℝ → ℝ} (hu : ContDiff ℝ 3 u)
    (a : Option (Fin n)) : ContDiff ℝ 1 (kadlecField u a) := by
  have h1 : ∀ b, ContDiff ℝ 2 (kadlecPartial u b) := fun b =>
    contDiff_kadlecPartial hu (by norm_num) b
  have h2 : ∀ a b, ContDiff ℝ 1 (kadlecPartial (kadlecPartial u b) a) := fun a b =>
    contDiff_kadlecPartial (h1 b) (by norm_num) a
  have hL : ContDiff ℝ 1 (kadlecLaplacian u) := by
    unfold kadlecLaplacian kadlecHess
    exact ContDiff.sum fun b _ => h2 b b
  unfold kadlecField
  exact (((h1 a).of_le (by norm_num)).mul hL).sub
    (ContDiff.sum fun b _ => ((h1 b).of_le (by norm_num)).mul (h2 a b))

/-- **Kadlec's identity on a chart.** Let `u ∈ C³` vanish on the graph of `γ ∈ C²`, and let
`ζ ∈ C¹_c`. On `Ω_γ = {t > γ(y)}`, with `V = kadlecField u`,
`∫_{Ω_γ} ζ ((Δu)² - |∇²u|²) + ∇ζ · V = ∫_{ℝⁿ} ζ(y, γ y) (∂ₜu)² tr(P ∇²γ) dy`,
`tr(P ∇²γ) = (1 + |∇γ|²) tr ∇²γ - ∇γ · ∇²γ ∇γ`. The divergence theorem
`kadlec_flat_divergence` is applied to `W = ζ V`; the interior term is
`sum_kadlecPartial_kadlecField` and the boundary term is `kadlec_boundary_term`. -/
theorem kadlec_identity_chart {n : ℕ} {u : (Fin n → ℝ) × ℝ → ℝ} {γ : (Fin n → ℝ) → ℝ}
    {ζ : (Fin n → ℝ) × ℝ → ℝ} (hu : ContDiff ℝ 3 u) (hγ : ContDiff ℝ 2 γ)
    (h0 : ∀ y, u (y, γ y) = 0) (hζ : ContDiff ℝ 1 ζ) (hζc : HasCompactSupport ζ) :
    ∫ z in {z : (Fin n → ℝ) × ℝ | γ z.1 < z.2},
        (ζ z * (kadlecLaplacian u z ^ 2 - kadlecHessNormSq u z) +
          ∑ a, kadlecPartial ζ a z * kadlecField u a z) =
      ∫ y, ζ (y, γ y) * (kadlecPartial u none (y, γ y) ^ 2 *
        ((1 + ∑ k, kadlecPartial' γ k y ^ 2) * ∑ k, kadlecHess' γ k k y -
          ∑ i, ∑ j, kadlecPartial' γ i y * kadlecPartial' γ j y * kadlecHess' γ j i y)) := by
  have hV := contDiff_kadlecField hu
  have hWd : ∀ a, ContDiff ℝ 1 (fun z => ζ z * kadlecField u a z) := fun a => hζ.mul (hV a)
  have hWc : ∀ a, HasCompactSupport (fun z => ζ z * kadlecField u a z) := fun a =>
    HasCompactSupport.mul_right (f' := kadlecField u a) hζc
  have hdiv := kadlec_flat_divergence (hγ.of_le (by norm_num)) hWd hWc
  have hpt : ∀ z, ∑ a, kadlecPartial (fun z => ζ z * kadlecField u a z) a z =
      ζ z * (kadlecLaplacian u z ^ 2 - kadlecHessNormSq u z) +
        ∑ a, kadlecPartial ζ a z * kadlecField u a z := by
    intro z
    rw [Finset.sum_congr rfl fun a _ => kadlecPartial_mul (hζ.differentiable one_ne_zero z)
      ((hV a).differentiable one_ne_zero z) a, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_kadlecPartial_kadlecField hu z]
    ring
  simp only [hpt] at hdiv
  rw [hdiv]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  beta_reduce
  rw [← kadlec_boundary_term hu hγ h0 y, mul_sub, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **The sign in Kadlec's identity on a convex chart**: for a convex `γ` and `ζ ≥ 0`,
`∫_{Ω_γ} ζ ((Δu)² - |∇²u|²) + ∇ζ · V ≥ 0`. -/
theorem kadlec_identity_chart_nonneg {n : ℕ} {u : (Fin n → ℝ) × ℝ → ℝ}
    {γ : (Fin n → ℝ) → ℝ} {ζ : (Fin n → ℝ) × ℝ → ℝ} (hu : ContDiff ℝ 3 u)
    (hγ : ContDiff ℝ 2 γ) (hc : ConvexOn ℝ univ γ) (h0 : ∀ y, u (y, γ y) = 0)
    (hζ : ContDiff ℝ 1 ζ) (hζc : HasCompactSupport ζ) (hζ0 : ∀ z, 0 ≤ ζ z) :
    0 ≤ ∫ z in {z : (Fin n → ℝ) × ℝ | γ z.1 < z.2},
        (ζ z * (kadlecLaplacian u z ^ 2 - kadlecHessNormSq u z) +
          ∑ a, kadlecPartial ζ a z * kadlecField u a z) := by
  rw [kadlec_identity_chart hu hγ h0 hζ hζc]
  exact integral_nonneg fun y =>
    mul_nonneg (hζ0 _) (mul_nonneg (sq_nonneg _) (kadlec_boundary_sign hγ hc y))

end QSH
