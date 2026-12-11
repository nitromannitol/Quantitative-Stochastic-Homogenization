import QuantitativeStochasticHomogenization.Ch03.Sec05.Lemma331HalfSpace
import QuantitativeStochasticHomogenization.Ch03.Sec05.Lemma337

/-!
# The estimates (3.50) and (3.51) on half balls

Armstrong–Kuusi–Mourrat, Section 3.5, Exercise 3.39 (AKM 7962-7966: "Having Lemmas 3.31 and 3.37
in hand, the proof of Theorem 3.38 follows closely that of Theorem 3.8"), plan row H7: the analogue
on `E_r = B_r ∩ H_e` of (3.50)-(3.51) (AKM 6028-6047, "Proposition 3.2 and Lemma 3.6 yield the
existence of `θ(s, k, d, Λ) ∈ (0, 1)` such that, for every `r ⩾ r₀`, `u ∈ A(B_r)`, `k ∈ ℕ`,
`E_k(θr) ⩽ ¼ θ^{1−δ/2} E_k(r) + C_{s,k} r^{−(k+δ)} ‖u‖_{L̲²(B_r)}` (3.50)"), and the same
with `k + 1` (3.51). The library model is `equation_3_50` (Ch03/Sec03/Equation350.lean): Proposition
3.2 at every radius above the random scale gives the harmonic approximations of Lemma 3.6, which
concludes. Here Lemma 3.31 at `U = H_e` (`lemma_3_31_half_space`) gives the hypothesis (3.145) of
Lemma 3.37 at every radius `r ∈ [X, R]`, and Lemma 3.37 (`lemma337_of_le`) concludes, with
`K = max(C_{3.31}, 1)` and the exponent `δ ⩽ min(α(d − s), 1)`.

Filled gaps (the print leaves Exercise 3.39 to the reader):
* G1 (plan): Lemma 3.31 at `H_e` is stated for the coefficients `a(·/ε)` in `B_{εR}`; at the radius
  `t` it is applied with `ε = ½`, `R = t` to the dilation `u_t(y) = ½ u(2y)`,
  `g_t(y) = ½ g(π_e(2y))`
  (`H_e` is invariant under `x ↦ 2x`), and `w_t(x) = 2 ū(x/2)` is the harmonic approximation of
  (3.145) on `E_{t/2}`; every term of (3.136) is multiplied by `½` under the dilation.
* G2 (plan): Lemma 3.31 bounds the data by `sup |∇g|`, Lemma 3.37 by the tangential
  `sup |∇_{e⊥} g|`; Lemma 3.31 is applied to the data `g ∘ π_e` (equal to `g` on `∂H_e`,
  `vanishesOnFrontierWithin_comp_proj`), whose full gradient on `∂H_e` is the tangential gradient
  of `g` (`iSup_gradient_comp_proj`).

(3.51) is the case `m = k + 1` of `equation_3_50_halfSpace` (approximation by `Ā_m`, `m ⩾ k`, data
`C^{k,γ}`): with `k + 1` for `g ∈ C^{k+1,γ}`, and with `k` for the mixed-degree form of Exercise
3.39 (Q6, `lemma337_of_le` at `m = k + 1`).
-/

open MeasureTheory Filter Set
open scoped ENNReal NNReal

noncomputable section

namespace QSH

namespace HalfSpace350

open HalfSpaceL331

variable {d : ℕ}

/-- Filled gap (G2): the tangential gradient is bounded by the full gradient,
`‖∇_{e⊥} g‖_{L^∞(S)} ⩽ ‖∇g‖_{L^∞(S)}`. -/
theorem tangentialGradientSup_le {e : Vec d} (he : euclideanNorm e = 1) (S : Set (Vec d))
    (g : Vec d → ℝ) :
    tangentialGradientSup e S g ≤ ⨆ x ∈ S, ENNReal.ofReal (euclideanNorm (gradient g x)) :=
  iSup₂_mono fun x _ => ENNReal.ofReal_le_ofReal (euclideanNorm_proj_le he (gradient g x))

/-- Filled gap (G2): on `∂H_e` the full gradient of `g ∘ π_e` is the tangential gradient of `g`, so
`sup_{B_t ∩ ∂H_e} |∇(g ∘ π_e)| = ‖∇_{e⊥} g‖_{L^∞(B_t ∩ ∂H_e)}`. -/
theorem iSup_gradient_comp_proj {e : Vec d} (he : euclideanNorm e = 1) {g : Vec d → ℝ}
    (hg : ContDiff ℝ 1 g) (t : ℝ) :
    (⨆ x ∈ ball (0 : Vec d) t ∩ frontier (halfSpace e),
        ENNReal.ofReal (euclideanNorm (gradient (fun y => g (proj e y)) x))) =
      tangentialGradientSup e (ball 0 t ∩ frontier (halfSpace e)) g := by
  unfold tangentialGradientSup
  refine iSup_congr fun x => iSup_congr fun hx => ?_
  have hx0 : dot x e = 0 := by
    have h := hx.2
    rw [frontier_halfSpace he] at h
    exact h
  rw [gradient_comp_proj e hg, proj_eq_self hx0]
  rfl

private theorem ball_subset_ball_of_le {t R : ℝ} (h : t ≤ R) : ball (0 : Vec d) t ⊆ ball 0 R :=
  fun _ hx => lt_of_lt_of_le hx h

private theorem halfBall_subset_of_le {e : Vec d} {t R : ℝ} (h : t ≤ R) :
    ball (0 : Vec d) t ∩ halfSpace e ⊆ ball 0 R ∩ halfSpace e :=
  inter_subset_inter_left _ (ball_subset_ball_of_le h)

/-- The conclusion of `lemma_3_31_half_space` for one coefficient field `a` (for every `ε`, `R`
above the random scale, data `g`, solution `u`). -/
def HalfSpaceApprox {Λ : ℝ} (P : Measure (CoefficientField d Λ)) (e : Vec d) (α s C X : ℝ)
    (a : CoefficientField d Λ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ R : ℝ, X ≤ R →
  ∀ g : Vec d → ℝ, ContDiff ℝ 1 g →
  ∀ (u : Vec d → ℝ) (G : Vec d → Vec d),
    H1 (ball 0 (ε * R) ∩ halfSpace e) u G →
    HasWeakDivergence (ball 0 (ε * R) ∩ halfSpace e)
      (fun x => (a.field (ε⁻¹ • x)).mulVec (G x)) (fun _ => 0) →
    VanishesOnFrontierWithin (ball 0 (ε * R)) (halfSpace e) (fun x => u x - g x)
      (fun x => G x - gradient g x) →
    ∃ (ubar : Vec d → ℝ) (Gbar : Vec d → Vec d),
      H1 (ball 0 (ε * R / 2) ∩ halfSpace e) ubar Gbar ∧
      HasWeakDivergence (ball 0 (ε * R / 2) ∩ halfSpace e)
        (fun x => (homogenizedMatrix P).mulVec (Gbar x)) (fun _ => 0) ∧
      VanishesOnFrontierWithin (ball 0 (ε * R / 2)) (halfSpace e) (fun x => ubar x - u x)
        (fun x => Gbar x - G x) ∧
      ENNReal.ofReal
          (scalarRms volume (ball 0 (ε * R / 2) ∩ halfSpace e) (fun x => u x - ubar x)) ≤
        ENNReal.ofReal (C * R ^ (-(α * (d - s)))) *
          (ENNReal.ofReal
              (scalarRms volume (ball 0 (ε * R) ∩ halfSpace e) (fun x => u x - g 0)) +
            ENNReal.ofReal (ε * R) *
              ⨆ x ∈ ball (0 : Vec d) (ε * R) ∩ frontier (halfSpace e),
                ENNReal.ofReal (euclideanNorm (gradient g x)))

/-- **The hypothesis (3.145) of Lemma 3.37 from Lemma 3.31 at `H_e`** at one radius `t ⩾ X`
(Filled gap G1, G2; module docstring.) For an `a`-harmonic `u ∈ H¹(E_t)` with `u = g` on
`B_t ∩ ∂H_e` there is an `ā`-harmonic `w ∈ H¹(E_{t/2})`, `w = g` on `B_{t/2} ∩ ∂H_e`, with
`‖u − w‖_{L̲²(E_{t/2})} ⩽ C t^{−α(d−s)} (‖u − g(0)‖_{L̲²(E_t)} +
t ‖∇_{e⊥} g‖_{L^∞(B_t ∩ ∂H_e)})`. -/
theorem exists_approx (hd : 0 < d) {Λ : ℝ} {P : Measure (CoefficientField d Λ)} {e : Vec d}
    (he : euclideanNorm e = 1) {α s C X : ℝ} {a : CoefficientField d Λ}
    (ha : HalfSpaceApprox P e α s C X a) {t : ℝ} (ht : X ≤ t) (ht0 : 0 < t)
    {g : Vec d → ℝ} (hg : ContDiff ℝ 1 g) {u : Vec d → ℝ} {G : Vec d → Vec d}
    (hH1 : H1 (ball 0 t ∩ halfSpace e) u G)
    (hdiv : HasWeakDivergence (ball 0 t ∩ halfSpace e) (fun x => (a x).mulVec (G x))
      (fun _ => 0))
    (hvan : VanishesOnFrontierWithin (ball 0 t) (halfSpace e) (fun x => u x - g x)
      (fun x => G x - gradient g x)) :
    ∃ (w : Vec d → ℝ) (W : Vec d → Vec d),
      H1 (ball 0 (t / 2) ∩ halfSpace e) w W ∧
      HasWeakDivergence (ball 0 (t / 2) ∩ halfSpace e)
        (fun x => (homogenizedMatrix P).mulVec (W x)) (fun _ => 0) ∧
      VanishesOnFrontierWithin (ball 0 (t / 2)) (halfSpace e) (fun x => w x - g x)
        (fun x => W x - gradient g x) ∧
      ENNReal.ofReal (scalarRms volume (ball 0 (t / 2) ∩ halfSpace e) (fun x => u x - w x)) ≤
        ENNReal.ofReal (C * t ^ (-(α * (d - s)))) *
          (ENNReal.ofReal (scalarRms volume (ball 0 t ∩ halfSpace e) (fun x => u x - g 0)) +
            ENNReal.ofReal t * tangentialGradientSup e (ball 0 t ∩ frontier (halfSpace e)) g) := by
  have hc0 : (0 : ℝ) < 2 := two_pos
  have hr1 : (2 : ℝ) * (2⁻¹ * t) = t := by ring
  have hr2 : (2 : ℝ)⁻¹ * (t / 2) = 2⁻¹ * t / 2 := by ring
  have hr3 : (2 : ℝ) * (2⁻¹ * t / 2) = t / 2 := by ring
  -- G2: the data `g ∘ π_e`
  set gπ : Vec d → ℝ := fun y => g (proj e y) with hgπdef
  have hgπ : ContDiff ℝ 1 gπ := hg.comp (contDiff_proj e)
  have hvanπ := vanishesOnFrontierWithin_comp_proj he hg hvan
  -- G1: the dilation by `2`
  set g' : Vec d → ℝ := fun y => 2⁻¹ * gπ ((2 : ℝ) • y) with hg'def
  have hg' : ContDiff ℝ 1 g' := contDiff_const.mul (hgπ.comp (contDiff_const_smul 2))
  have hgrad : ∀ y, gradient g' y = gradient gπ ((2 : ℝ) • y) :=
    gradient_smul_comp two_ne_zero (hgπ.differentiable one_ne_zero)
  have hH1' := H1_smul hc0 hr1 hH1
  have hdiv' : HasWeakDivergence (ball 0 (2⁻¹ * t) ∩ halfSpace e)
      (fun y => (a.field ((2 : ℝ)⁻¹⁻¹ • y)).mulVec (G ((2 : ℝ) • y))) (fun _ => 0) := by
    rw [inv_inv]
    exact divergence_smul hc0 hr1 hdiv
  have hvan' : VanishesOnFrontierWithin (ball 0 (2⁻¹ * t)) (halfSpace e)
      (fun y => 2⁻¹ * u ((2 : ℝ) • y) - g' y) (fun y => G ((2 : ℝ) • y) - gradient g' y) := by
    have h := vanishes_smul hd hc0 hr1 hvanπ
    have e1 : (fun y => (2 : ℝ)⁻¹ * (u ((2 : ℝ) • y) - gπ ((2 : ℝ) • y))) =
        fun y => 2⁻¹ * u ((2 : ℝ) • y) - g' y := funext fun y => by rw [hg'def]; ring
    have e2 : (fun y => G ((2 : ℝ) • y) - gradient gπ ((2 : ℝ) • y)) =
        fun y => G ((2 : ℝ) • y) - gradient g' y := funext fun y => by rw [hgrad]
    rw [← e1, ← e2]
    exact h
  obtain ⟨ub, Gb, h1, h2, h3, h4⟩ :=
    ha 2⁻¹ (by norm_num) (by norm_num) t ht g' hg' _ _ hH1' hdiv' hvan'
  -- back to the original scale: `w(x) = 2 ū(x/2)`
  have hwvan : VanishesOnFrontierWithin (ball 0 (t / 2)) (halfSpace e)
      (fun x => 2 * ub ((2 : ℝ)⁻¹ • x) - u x) (fun x => Gb ((2 : ℝ)⁻¹ • x) - G x) := by
    have h := vanishes_smul hd (inv_pos.2 hc0) hr2 h3
    have e1 : (fun x => (2 : ℝ)⁻¹⁻¹ * (ub ((2 : ℝ)⁻¹ • x) - 2⁻¹ * u ((2 : ℝ) • (2 : ℝ)⁻¹ • x))) =
        fun x => 2 * ub ((2 : ℝ)⁻¹ • x) - u x := funext fun x => by
      rw [smul_inv_smul₀ two_ne_zero, inv_inv]; ring
    have e2 : (fun x => Gb ((2 : ℝ)⁻¹ • x) - G ((2 : ℝ) • (2 : ℝ)⁻¹ • x)) =
        fun x => Gb ((2 : ℝ)⁻¹ • x) - G x := funext fun x => by rw [smul_inv_smul₀ two_ne_zero]
    rw [← e1, ← e2]
    exact h
  refine ⟨fun x => 2 * ub ((2 : ℝ)⁻¹ • x), fun x => Gb ((2 : ℝ)⁻¹ • x), ?_, ?_, ?_, ?_⟩
  · have h := H1_smul (inv_pos.2 hc0) hr2 h1
    simpa only [inv_inv] using h
  · exact divergence_smul (inv_pos.2 hc0) hr2 h2
  · have h := hasWeakGradient_add hwvan
      (HasWeakGradient.mono (ball_subset_ball_of_le (by linarith)) hvan)
    have e1 : (fun y => (halfSpace e).indicator (fun x => 2 * ub ((2 : ℝ)⁻¹ • x) - u x) y +
        (halfSpace e).indicator (fun x => u x - g x) y) =
        (halfSpace e).indicator (fun y => 2 * ub ((2 : ℝ)⁻¹ • y) - g y) := by
      funext y
      by_cases hy : y ∈ halfSpace e
      · simp only [indicator_of_mem hy]; ring
      · simp only [indicator_of_notMem hy, add_zero]
    have e2 : (fun y => (halfSpace e).indicator (fun x => Gb ((2 : ℝ)⁻¹ • x) - G x) y +
        (halfSpace e).indicator (fun x => G x - gradient g x) y) =
        (halfSpace e).indicator (fun y => Gb ((2 : ℝ)⁻¹ • y) - gradient g y) := by
      funext y
      by_cases hy : y ∈ halfSpace e
      · simp only [indicator_of_mem hy]; abel
      · simp only [indicator_of_notMem hy, add_zero]
    unfold VanishesOnFrontierWithin
    rwa [e1, e2] at h
  -- the estimate: every term of (3.136) is multiplied by `½`
  have hL : scalarRms volume (ball 0 (2⁻¹ * t / 2) ∩ halfSpace e)
      (fun x => 2⁻¹ * u ((2 : ℝ) • x) - ub x) = 2⁻¹ * scalarRms volume
        (ball 0 (t / 2) ∩ halfSpace e) (fun x => u x - 2 * ub ((2 : ℝ)⁻¹ • x)) := by
    rw [← scalarRms_smul hc0 hr3 (fun x => u x - 2 * ub ((2 : ℝ)⁻¹ • x))]
    congr 1
    funext y
    rw [inv_smul_smul₀ two_ne_zero]
    ring
  have hRr : scalarRms volume (ball 0 (2⁻¹ * t) ∩ halfSpace e)
      (fun x => 2⁻¹ * u ((2 : ℝ) • x) - g' 0) = 2⁻¹ * scalarRms volume
        (ball 0 t ∩ halfSpace e) (fun x => u x - g 0) := by
    rw [← scalarRms_smul hc0 hr1 (fun x => u x - g 0)]
    congr 1
    funext y
    rw [hg'def, hgπdef]
    simp only [smul_zero, proj_zero]
    ring
  rw [hL, hRr, hg'def, iSup_gradient_smul he hc0 hr1 (hgπ.differentiable one_ne_zero), hgπdef,
    iSup_gradient_comp_proj he hg, ENNReal.ofReal_mul (inv_nonneg.2 hc0.le),
    ENNReal.ofReal_mul (inv_nonneg.2 hc0.le), ENNReal.ofReal_mul (inv_nonneg.2 hc0.le)] at h4
  have hc' : ENNReal.ofReal (2 : ℝ)⁻¹ ≠ 0 := (ENNReal.ofReal_pos.2 (inv_pos.2 hc0)).ne'
  refine (ENNReal.mul_le_mul_iff_right hc' ENNReal.ofReal_ne_top).1 (h4.trans (le_of_eq ?_))
  ring

/-- **(3.50) and (3.51) on half balls above the random scale** (Exercise 3.39, plan row H7):
for `d ⩾ 2`, `Λ > 1`, `s ∈ (0, d)` and every exponent `δ ∈ (0, δ₀]`, `δ₀ = min(α(d − s), 1)`
(`α` of Lemma 3.31; the book's δ (3.44), `α(d − s) ∧ ½`, is an admissible δ), there
are `θ(δ, k, m, d, Λ) ∈ (0, ½)` and `C(s, δ, k, m, d, Λ)` such that,
for every unit `e`, above the random scale `X` of `lemma_3_31_half_space` (`X ⩽ O_s(C)`), for
a.e. `a`, every `1 ⩽ k ⩽ m`, `γ ∈ (0, 1]`, `R ⩾ 2X`, `g ∈ C^k`, every `a`-harmonic `u ∈ H¹(E_R)`
with `u = g` on `B_R ∩ ∂H_e` and every `r ∈ [X, R]`, (3.146) holds with `Ā_m`:
`inf_{Ā_m} ‖u − p‖_{L̲²(E_{θr})} ⩽ ¼ θ^{m+1−δ/2} inf_{Ā_m} ‖u − p‖_{L̲²(E_r)}
 + C r^{k+γ} [∇^k g]_{C^{0,γ}(B_r ∩ ∂H_e)} + C r^{−δ} (‖u − g(0)‖_{L̲²(E_r)} + r ‖∇_{e⊥} g‖_{L^∞})`.
`m = k` is the analogue of (3.50) (multiplied by `(θr)^k`, as `equation_3_50`), `m = k + 1` of
(3.51) (with data in `C^{k+1,γ}` at `k + 1`, or the mixed-degree form of Q6 at `k`).

Proof as `equation_3_50`: Lemma 3.31 at `H_e` at every radius `t ∈ [X, R]` gives the hypothesis
(3.145) of Lemma 3.37 with `K = max(C_{3.31}, 1)` (`exists_approx`; filled gaps G1, G2, module
docstring), and Lemma 3.37 (`lemma337_of_le`, `α = δ`) concludes. -/
theorem equation_3_50_halfSpace (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) {s : ℝ} (hs : 0 < s)
    (hsd : s < d) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
    ∃ (θ C : ℕ → ℕ → ℝ) (CX : ℝ), 0 < CX ∧
      (∀ k m, 0 < θ k m ∧ θ k m < 1 / 2 ∧ 0 ≤ C k m) ∧
    ∀ e : Vec d, euclideanNorm e = 1 →
    ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
    ∃ X : CoefficientField d Λ → ℝ, OsBound P X s CX ∧ (∀ a, 1 ≤ X a) ∧ ∀ᵐ a ∂P,
      ∀ k m : ℕ, 1 ≤ k → k ≤ m → ∀ γ : ℝ, 0 < γ → γ ≤ 1 →
      ∀ R : ℝ, 2 * X a ≤ R → ∀ g : Vec d → ℝ, ContDiff ℝ k g →
      ∀ (u : Vec d → ℝ) (G : Vec d → Vec d),
        H1 (ball 0 R ∩ halfSpace e) u G →
        HasWeakDivergence (ball 0 R ∩ halfSpace e) (fun x => (a x).mulVec (G x))
          (fun _ => 0) →
        VanishesOnFrontierWithin (ball 0 R) (halfSpace e) (fun x => u x - g x)
          (fun x => G x - gradient g x) →
      ∀ r : ℝ, X a ≤ r → r ≤ R →
        ENNReal.ofReal (⨅ p : harmonicPolys (homogenizedMatrix P) m,
            scalarRms volume (ball 0 (θ k m * r) ∩ halfSpace e)
              (fun x => u x - (p : Vec d → ℝ) x)) ≤
          ENNReal.ofReal (1 / 4 * θ k m ^ ((m : ℝ) + 1 - δ / 2) *
            ⨅ p : harmonicPolys (homogenizedMatrix P) m,
              scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => u x - (p : Vec d → ℝ) x)) +
          ENNReal.ofReal (C k m * r ^ ((k : ℝ) + γ)) *
            iteratedHolderSeminorm k γ (ball 0 r ∩ frontier (halfSpace e)) g +
          ENNReal.ofReal (C k m * r ^ (-δ)) *
            (ENNReal.ofReal (scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => u x - g 0)) +
              ENNReal.ofReal r *
                tangentialGradientSup e (ball 0 r ∩ frontier (halfSpace e)) g) := by
  have hd0 : 0 < d := by omega
  obtain ⟨α, hα, h31⟩ := lemma_3_31_half_space d Λ hd hΛ
  obtain ⟨C31, hC31, h31s⟩ := h31 s hs hsd
  have hds : 0 < (d : ℝ) - s := by linarith
  refine ⟨min (α * ((d : ℝ) - s)) 1, lt_min (mul_pos hα hds) one_pos, min_le_right _ _,
    fun δ hδ0 hδδ₀ => ?_⟩
  have hδα : δ ≤ α * ((d : ℝ) - s) := hδδ₀.trans (min_le_left _ _)
  have hδ1 : δ ≤ 1 := hδδ₀.trans (min_le_right _ _)
  choose θ C37 hθ0 hθ1 hC37 h37 using fun k m : ℕ =>
    lemma337_of_le hd hΛ.le δ hδ0.le hδ1 (max k 1) (max m (max k 1)) (le_max_right _ _)
      (le_max_right _ _)
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = max C31 1 := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := by rw [hK]; exact le_max_right _ _
  refine ⟨θ, fun k m => C37 k m * K, C31, hC31,
    fun k m => ⟨hθ0 k m, hθ1 k m, mul_nonneg (hC37 k m) (by linarith)⟩, fun e he P hP => ?_⟩
  obtain ⟨X, hXos, hX1, hae⟩ := h31s e he P hP
  refine ⟨X, hXos, hX1, ?_⟩
  filter_upwards [hae] with a ha
  intro k m hk hkm γ hγ hγ1 R hR g hg u G hH1 hdiv hvan r hXr hrR
  have hΛ0 : (0 : ℝ) ≤ Λ := by linarith
  have hbd : HomogenizedMatrixBounds (homogenizedMatrix P) Λ := fun ξ =>
    ⟨euclideanSq_le_dot_homogenizedMatrix hP hΛ0 ξ, (homogenizedMatrix_dot_bounds hP hΛ0 ξ).2⟩
  have hk' : max k 1 = k := max_eq_left hk
  have hm' : max m k = m := max_eq_left hkm
  have h := h37 k m
  rw [hk', hm'] at h
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by exact_mod_cast hk)
  have hr0 : 0 < r := lt_of_lt_of_le one_pos ((hX1 a).trans hXr)
  have h' := h K (X a) hK1 (hX1 a) (homogenizedMatrix P) hbd e he γ hγ hγ1 R hR g hg u hH1.1
    (fun t hXt htR => by
      have ht1 : 1 ≤ t := (hX1 a).trans hXt
      have ht0 : 0 < t := lt_of_lt_of_le one_pos ht1
      obtain ⟨w, W, hw1, hw2, hw3, hw4⟩ := exists_approx hd0 he ha hXt ht0 hg1
        (hH1.mono (halfBall_subset_of_le htR))
        (hdiv.mono' (halfBall_subset_of_le htR))
        (HasWeakGradient.mono (ball_subset_ball_of_le htR) hvan)
      refine ⟨w, W, hw1, hw2, hw3, hw4.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)⟩
      rw [hK]
      exact mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_exponent_le ht1 (by linarith))
        (Real.rpow_nonneg ht0.le _) (by positivity))
    r hXr hrR
  refine h'.trans (add_le_add (add_le_add le_rfl
    (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)) le_rfl)
  rw [mul_right_comm]
  exact le_mul_of_one_le_right (mul_nonneg (hC37 k m) (Real.rpow_nonneg hr0.le _)) hK1

end HalfSpace350

end QSH
