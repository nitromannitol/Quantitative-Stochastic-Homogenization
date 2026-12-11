import QuantitativeStochasticHomogenization.Ch03.Sec05.Equation350HalfSpace
import QuantitativeStochasticHomogenization.Ch03.Sec03.Theorem38IIIPrimeOne

/-!
# Theorem 3.38 for `k = 0`: (ii)₀ and (iii')₀ on half balls

Armstrong–Kuusi–Mourrat, Section 3.5, Exercise 3.39 (AKM 7962-7966: "the proof of Theorem 3.38
follows closely that of Theorem 3.8"), plan row H9, the base case of the induction. The print's
base case of Theorem 3.8 (AKM 6016-6027) is Theorem 3.3; on `H_e` the half-space Theorem 3.26 is
not in the library for unbounded `U` (E-3.26-bounded). Filled gap (G8: the print uses Theorem 3.3;
the half-space Theorem 3.26 needs U bounded, E-3.26-bounded): the base case is obtained from
Lemma 3.35 at `k = 0` and Lemma 3.31 at `H_e`, by the proof of Lemma 3.37 with the class of
approximations `{0}` (zero data), as follows.

* `scalarRms_zeroTrace_le`: an `ā`-harmonic `w ∈ H¹(E_r)` with `w = 0` on `B_r ∩ ∂H_e` has
  `‖w‖_{L̲²(E_s)} ⩽ C (s/r) ‖w‖_{L̲²(E_r)}` for `s ∈ (0, r]`. Lemma 3.35 at `k = 0` with zero data
  (`lemma335_real` at `k = 1`, `m = 0`, as the private `lemma_3_35_zero`) gives a constant `p`
  with `‖w − p‖_{L̲²(E_s)} ⩽ C (s/r) ‖w‖_{L̲²(E_r)}`; the trace bound of the erratum E-3.35-q
  (`traceBound` with `q = −p`) gives `|p| ⩽ C ‖w − p‖_{L̲²(E_s)}`, since `w` vanishes on the flat
  part.
* `halfSpaceHarmonicSpace_zero`: every `p ∈ Ā_0(H_e)` with trace `c` agrees with `c` on `H_e`
  (Liouville for `ā`, by the previous item as `r → ∞`); hence (ii)₀ with `u = c`
  (`statementII_zero`).
* `statementIIIPrime_zero`: (iii')₀ with constant data `c`, above a random scale: for every
  exponent `δ ⩽ δ₁`, `‖u − c‖_{L̲²(E_r)} ⩽ C (r/R)^{1−δ/2} ‖u − c‖_{L̲²(E_R)}` for `r ∈ [X, R]`.
  One step at the radius `ρ`: Lemma 3.31 at `H_e` (`exists_approx`, data `c`) gives `w` on
  `E_{ρ/2}`, `ā`-harmonic with `w = c` on the flat part, and the previous decay of `w − c`
  gives `‖u − c‖_{L̲²(E_{θρ})} ⩽ θ^{1−δ/2} ‖u − c‖_{L̲²(E_ρ)}` with
  `θ = (2^{d/2+2} C)^{−2/δ}` (as the printed `θ` of Lemma 3.37) once `ρ` is above a deterministic
  scale `H(δ, d, Λ, s)`; the iteration over `θ^j R` concludes.

(i)₀ (`A_0(H_e)` = constants) needs the decay with the exponent `1` exactly (the growth of
`u ∈ A_0(H_e)` is `o(r)`), as the print's base case gets it from Theorem 3.3: it is proved in
`Theorem326HalfSpace.lean` from Theorem 3.26 at `U = H_e` (`halfSpaceGrowthSpace_zero`,
`statementI_zero`).
-/

open MeasureTheory Filter Set MvPolynomial
open scoped ENNReal NNReal Topology

noncomputable section

namespace QSH

namespace HalfSpace338

open HalfSpace335

variable {n : ℕ}

/-- The gradient of a constant is `0`. -/
theorem gradient_const_eq_zero {d : ℕ} (c : ℝ) (x : Vec d) :
    gradient (fun _ : Vec d => c) x = 0 := by
  funext i
  simp [gradient, coordinateDerivative]

/-- The Taylor polynomial of `0` has degree `0`. -/
theorem totalDegree_taylorPoly_zero (k : ℕ) :
    (PDE.taylorPoly (fun _ : Vec (n + 1) => (0 : ℝ)) k).totalDegree ≤ 0 := by
  have h : PDE.taylorPoly (fun _ : Vec (n + 1) => (0 : ℝ)) k = 0 := by
    refine MvPolynomial.funext fun x => ?_
    rw [PDE.eval_taylorPoly, map_zero]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp
  rw [h, totalDegree_zero]

private theorem polyDivGrad_C (S : Mat (n + 1)) (c : ℝ) :
    polyDivGrad S (C c : MvPolynomial (Fin (n + 1)) ℝ) = 0 := by
  simp [polyDivGrad]

private theorem polyWeightedL1_C {σ : Type*} (r c : ℝ) :
    polyWeightedL1 r (C c : MvPolynomial σ ℝ) = |c| := by
  rw [← monomial_zero', polyWeightedL1_monomial]
  simp

/-- `‖c‖_{L̲²(V)} = |c|` for `0 < |V| < ∞`. -/
theorem scalarRms_const_of {d : ℕ} {V : Set (Vec d)} (h0 : volume V ≠ 0)
    (ht : volume V ≠ ⊤) (c : ℝ) : scalarRms volume V (fun _ => c) = |c| := by
  show Real.sqrt (⨍ _ in V, c ^ 2 ∂volume) = |c|
  rw [setAverage_const h0 ht]
  exact Real.sqrt_sq_eq_abs c

/-- A constant polynomial in `Ā_0`: `p = p(0)` everywhere. -/
theorem eq_const_of_mem_harmonicPolys_zero {d : ℕ} {A : Mat d} {p : Vec d → ℝ}
    (hp : p ∈ harmonicPolys A 0) : ∃ c : ℝ, ∀ x, p x = c := by
  obtain ⟨⟨P, hP, hPe⟩, -⟩ := hp
  refine ⟨P.coeff 0, fun x => ?_⟩
  rw [hPe x, totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 hP), eval_C]
  simp

/-- **Lemma 3.35 at `k = 0` with zero data, identified** (filled gap G8, module docstring): an
`ā`-harmonic `w ∈ H¹(E_r)` vanishing on `B_r ∩ ∂H_e` has
`‖w‖_{L̲²(E_s)} ⩽ C (s/r) ‖w‖_{L̲²(E_r)}` for every `s ∈ (0, r]`, `C = C(d, Λ)`. -/
theorem scalarRms_zeroTrace_le (hd : 2 ≤ n + 1) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ A : Mat (n + 1), HomogenizedMatrixBounds A Λ →
      ∀ e : Vec (n + 1), euclideanNorm e = 1 → ∀ r : ℝ, 0 < r →
      ∀ (w : Vec (n + 1) → ℝ) (W : Vec (n + 1) → Vec (n + 1)),
        H1 (ball 0 r ∩ halfSpace e) w W →
        HasWeakDivergence (ball 0 r ∩ halfSpace e) (fun x => A.mulVec (W x)) (fun _ => 0) →
        VanishesOnFrontierWithin (ball 0 r) (halfSpace e) w W →
        ∀ s : ℝ, 0 < s → s ≤ r →
          scalarRms volume (ball 0 s ∩ halfSpace e) w ≤
            C * (s / r) * scalarRms volume (ball 0 r ∩ halfSpace e) w := by
  obtain ⟨K, hK, hreal⟩ := lemma335_real hd hΛ 1 0 le_rfl
  have hT := traceBoundConst_nonneg (n := n) (k := 0) (by linarith : (0 : ℝ) ≤ Λ)
  refine ⟨(1 + traceBoundConst n 0 Λ) * K, by nlinarith, ?_⟩
  intro A hA e he r hr w W hw hdiv hvan s hs hsr
  -- Lemma 3.35 at `k = 0` with zero data
  have hvan0 : VanishesOnFrontierWithin (ball 0 r) (halfSpace e)
      (fun x => w x - ((fun _ => (0 : ℝ)) x - eval x (0 : MvPolynomial (Fin (n + 1)) ℝ)))
      (fun x => W x - gradient (fun y => (fun _ => (0 : ℝ)) y -
        eval y (0 : MvPolynomial (Fin (n + 1)) ℝ)) x) := by
    simp only [map_zero, sub_zero, gradient_const_eq_zero]
    exact hvan
  obtain ⟨p, hp, hps⟩ := hreal A hA e he 1 one_pos r hr (fun _ => 0) contDiff_const
    (totalDegree_taylorPoly_zero 1) 0 le_rfl (fun x _ y _ => by
      rw [iteratedFDeriv_const_of_ne one_ne_zero]; simp) 0 (by simp) w W hw hdiv hvan0
  obtain ⟨c, hc⟩ := eq_const_of_mem_harmonicPolys_zero hp
  have hps' := hps s hs hsr
  simp only [hc, mul_zero, add_zero, zero_add, pow_one] at hps'
  -- the trace bound at the radius `s` with `q = −c`
  have hsub : ball (0 : Vec (n + 1)) s ∩ halfSpace e ⊆ ball 0 r ∩ halfSpace e :=
    fun x hx => ⟨lt_of_lt_of_le hx.1 hsr, hx.2⟩
  have hbsub : ball (0 : Vec (n + 1)) s ⊆ ball 0 r := fun x hx => lt_of_lt_of_le hx hsr
  have hws := hw.mono hsub
  have hSb : HomogenizedMatrixBounds (symmetricPart A) Λ := fun ξ => by
    rw [dot_symmetricPart_mulVec]; exact hA ξ
  have hdivS := (hasWeakDivergence_mulVec_iff_symmetricPart hws.2.2 A).1 (hdiv.mono' hsub)
  have hL := traceBound (k := 0) hΛ (symmetricPart_transpose A) hSb he hs
    (τ := MvPolynomial.C (-c)) (by rw [totalDegree_C]) (q := MvPolynomial.C (-c))
    (polyDivGrad_C _ _)
    (fun y => by simp) hws.1 hws.2.1 (HasWeakGradient.mono hbsub hvan) hdivS
  rw [polyWeightedL1_C, abs_neg] at hL
  simp only [eval_C] at hL
  have e1 : (fun x => -c + w x) = fun x => w x - c := funext fun x => by ring
  rw [e1] at hL
  -- the triangle inequality
  have hEt : volume (ball (0 : Vec (n + 1)) s ∩ halfSpace e) ≠ ⊤ :=
    ((isBounded_ball 0 s).subset inter_subset_left).measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (ball (0 : Vec (n + 1)) s ∩ halfSpace e)) :=
    isFiniteMeasure_restrict.2 hEt
  have hadd := scalarRms_add_le (f := fun x => w x - c) (g := fun _ => c)
    (hws.1.sub (memLp_const c)) (memLp_const c)
  have hE0 : volume (ball (0 : Vec (n + 1)) s ∩ halfSpace e) ≠ 0 := fun h0 => by
    have := measureReal_halfBall_dir_pos he hs
    rw [measureReal_def, h0, ENNReal.toReal_zero] at this
    exact lt_irrefl 0 this
  rw [scalarRms_const_of hE0 hEt] at hadd
  have e2 : (fun x => w x - c + c) = w := funext fun x => by ring
  rw [e2] at hadd
  have hx0 := scalarRms_nonneg (ball (0 : Vec (n + 1)) s ∩ halfSpace e) (fun x => w x - c)
  calc scalarRms volume (ball 0 s ∩ halfSpace e) w
      ≤ (1 + traceBoundConst n 0 Λ) * scalarRms volume (ball 0 s ∩ halfSpace e)
          (fun x => w x - c) := by rw [add_mul, one_mul]; linarith
    _ ≤ (1 + traceBoundConst n 0 Λ) * (K * (s / r) * scalarRms volume (ball 0 r ∩ halfSpace e) w) :=
        mul_le_mul_of_nonneg_left hps' (by linarith)
    _ = _ := by ring

/-- Subtracting a constant keeps the weak gradient. -/
theorem hasWeakGradient_sub_const {d : ℕ} {U : Set (Vec d)} {f : Vec d → ℝ}
    {G : Vec d → Vec d} (h : HasWeakGradient U f G) (c : ℝ) :
    HasWeakGradient U (fun x => f x - c) G := by
  have h2 := hasWeakGradient_add h
    (hasWeakGradient_mono (subset_univ U) (hasWeakGradient_const (-c)))
  simpa [sub_eq_add_neg] using h2

/-- A constant has zero tangential gradient. -/
theorem tangentialGradientSup_const {d : ℕ} (e : Vec d) (S : Set (Vec d)) (c : ℝ) :
    tangentialGradientSup e S (fun _ => c) = 0 := by
  simp [tangentialGradientSup, gradient_const_eq_zero, dot, euclideanNorm, euclideanSq]

/-- **Liouville for `Ā_0(H_e)`** (filled gap G8): an element of `Ā_0(H_e)` with trace `c` agrees
with `c` on every `E_R`, by `scalarRms_zeroTrace_le` as `r → ∞` (the growth is `o(r)`). -/
theorem halfSpaceHarmonicSpace_zero (hd : 2 ≤ n + 1) {Λ : ℝ} (hΛ : 1 ≤ Λ) {A : Mat (n + 1)}
    (hA : HomogenizedMatrixBounds A Λ) {e : Vec (n + 1)} (he : euclideanNorm e = 1)
    {p : Vec (n + 1) → ℝ} (hp : p ∈ halfSpaceHarmonicSpace A e 0) :
    ∃ c : ℝ, ∀ R : ℝ, 0 < R →
      scalarRms volume (ball 0 R ∩ halfSpace e) (fun x => p x - c) = 0 := by
  obtain ⟨K, hK, hdec⟩ := scalarRms_zeroTrace_le hd hΛ
  obtain ⟨⟨P, hP, hPR⟩, hgrow⟩ := hp
  have hPC : P = MvPolynomial.C (P.coeff 0) := totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 hP)
  have hPc : ∀ y, eval y P = P.coeff 0 := fun y => by nth_rewrite 1 [hPC]; exact eval_C _
  refine ⟨P.coeff 0, fun R hR => ?_⟩
  set c := P.coeff 0 with hcdef
  have hbound : ∀ r : ℝ, R ≤ r →
      scalarRms volume (ball 0 R ∩ halfSpace e) (fun x => p x - c) ≤
        K * R * ((r ^ (0 + 1))⁻¹ * scalarRms volume (ball 0 r ∩ halfSpace e) p) +
          K * R * |c| * r⁻¹ := by
    intro r hRr
    have hr : 0 < r := lt_of_lt_of_le hR hRr
    obtain ⟨G, hG1, hGdiv, hGvan⟩ := hPR r hr
    simp only [hPc, gradient_const_eq_zero, sub_zero] at hGvan
    have hEt : volume (ball (0 : Vec (n + 1)) r ∩ halfSpace e) ≠ ⊤ :=
      ((isBounded_ball 0 r).subset inter_subset_left).measure_lt_top.ne
    have : IsFiniteMeasure (volume.restrict (ball (0 : Vec (n + 1)) r ∩ halfSpace e)) :=
      isFiniteMeasure_restrict.2 hEt
    have h1 := hdec A hA e he r hr (fun x => p x - c) G
      ⟨hG1.1.sub (memLp_const c), hG1.2.1, hasWeakGradient_sub_const hG1.2.2 c⟩ hGdiv hGvan
      R hR hRr
    have hE0 : volume (ball (0 : Vec (n + 1)) r ∩ halfSpace e) ≠ 0 := fun h0 => by
      have := measureReal_halfBall_dir_pos he hr
      rw [measureReal_def, h0, ENNReal.toReal_zero] at this
      exact lt_irrefl 0 this
    have h2 := scalarRms_sub_le (f := p) (g := fun _ => c) hG1.1 (memLp_const c)
    rw [scalarRms_const_of hE0 hEt] at h2
    have hKR : 0 ≤ K * (R / r) := by positivity
    calc _ ≤ K * (R / r) * scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => p x - c) := h1
      _ ≤ K * (R / r) * (scalarRms volume (ball 0 r ∩ halfSpace e) p + |c|) :=
          mul_le_mul_of_nonneg_left h2 hKR
      _ = _ := by rw [zero_add, pow_one]; field_simp
  have hlim : Tendsto (fun r : ℝ => K * R * ((r ^ (0 + 1))⁻¹ *
      scalarRms volume (ball 0 r ∩ halfSpace e) p) + K * R * |c| * r⁻¹) atTop (𝓝 0) := by
    have h1 := hgrow.const_mul (K * R)
    have h2 := tendsto_inv_atTop_zero.const_mul (K * R * |c|)
    simpa using h1.add h2
  exact le_antisymm (ge_of_tendsto hlim (eventually_ge_atTop R |>.mono hbound))
    (scalarRms_nonneg _ _)

/-- A constant belongs to `A_k(H_e)`. -/
theorem const_mem_halfSpaceGrowthSpace {Λ : ℝ} (a : CoefficientField (n + 1) Λ)
    {e : Vec (n + 1)} (he : euclideanNorm e = 1) (k : ℕ) (c : ℝ) :
    (fun _ => c) ∈ halfSpaceGrowthSpace a e k := by
  refine ⟨⟨MvPolynomial.C c, by rw [totalDegree_C]; exact Nat.zero_le k, fun R _ => ?_⟩, ?_⟩
  · have hEt : volume (ball (0 : Vec (n + 1)) R ∩ halfSpace e) ≠ ⊤ :=
      ((isBounded_ball 0 R).subset inter_subset_left).measure_lt_top.ne
    have : IsFiniteMeasure (volume.restrict (ball (0 : Vec (n + 1)) R ∩ halfSpace e)) :=
      isFiniteMeasure_restrict.2 hEt
    refine ⟨fun _ => 0, ⟨memLp_const c, MemLp.zero,
      hasWeakGradient_mono (subset_univ _) (hasWeakGradient_const c)⟩, ?_, ?_⟩
    · simpa only [Matrix.mulVec_zero] using
        (hasWeakDivergence_const_field (0 : Vec (n + 1))).mono' (subset_univ _)
    · simp only [eval_C, sub_self, gradient_const_eq_zero]
      simpa [VanishesOnFrontierWithin, Set.indicator] using
        hasWeakGradient_mono (subset_univ (ball (0 : Vec (n + 1)) R))
          (hasWeakGradient_const (0 : ℝ))
  · have h : Tendsto (fun r : ℝ => (r ^ (k + 1))⁻¹ * |c|) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (n := k + 1)
        (by omega))).mul_const |c|
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    have hEt : volume (ball (0 : Vec (n + 1)) r ∩ halfSpace e) ≠ ⊤ :=
      ((isBounded_ball 0 r).subset inter_subset_left).measure_lt_top.ne
    have hE0 : volume (ball (0 : Vec (n + 1)) r ∩ halfSpace e) ≠ 0 := fun h0 => by
      have := measureReal_halfBall_dir_pos he hr
      rw [measureReal_def, h0, ENNReal.toReal_zero] at this
      exact lt_irrefl 0 this
    rw [scalarRms_const_of hE0 hEt]

/-- **(ii)₀ on half balls** (filled gap G8): for every coefficient field `a`, every
`p ∈ Ā_0(H_e)` agrees on every `E_R` with a constant `u ∈ A_0(H_e)` (its trace), so (ii)₀ holds
with any exponent and constant. -/
theorem statementII_zero (hd : 2 ≤ n + 1) {Λ : ℝ} (hΛ : 1 ≤ Λ) {A : Mat (n + 1)}
    (hA : HomogenizedMatrixBounds A Λ) (a : CoefficientField (n + 1) Λ) {e : Vec (n + 1)}
    (he : euclideanNorm e = 1) {p : Vec (n + 1) → ℝ} (hp : p ∈ halfSpaceHarmonicSpace A e 0) :
    ∃ u ∈ halfSpaceGrowthSpace a e 0, ∀ R : ℝ, 0 < R →
      scalarRms volume (ball 0 R ∩ halfSpace e) (fun x => u x - p x) = 0 := by
  obtain ⟨c, hc⟩ := halfSpaceHarmonicSpace_zero hd hΛ hA he hp
  refine ⟨fun _ => c, const_mem_halfSpaceGrowthSpace a he 0 c, fun R hR => ?_⟩
  have h := scalarRms_const_mul (U := ball (0 : Vec (n + 1)) R ∩ halfSpace e)
    (f := fun x => p x - c) (-1)
  rw [hc R hR, mul_zero] at h
  rw [← h]
  congr 1
  funext x
  ring

/-- The iteration of one step of decay: if `F(θρ) ⩽ θ^γ F(ρ)` for `ρ ∈ [X, R]` and
`F(r) ⩽ (ρ/r)^D F(ρ)` for `0 < r ⩽ ρ ⩽ R`, then `F(r) ⩽ θ^{−D−1} (r/R)^γ F(R)` for `r ∈ [X, R]`
(radii `θ^j R`, as `scalarRms_main_term_le`). -/
private theorem decay_of_step {F : ℝ → ℝ} {θ γ D X R : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hD : 0 ≤ D) (hX : 0 < X) (hF0 : ∀ ρ, 0 ≤ F ρ)
    (hcomp : ∀ r ρ, 0 < r → r ≤ ρ → ρ ≤ R → F r ≤ (ρ / r) ^ D * F ρ)
    (hstep : ∀ ρ, X ≤ ρ → ρ ≤ R → F (θ * ρ) ≤ θ ^ γ * F ρ) {r : ℝ} (hXr : X ≤ r)
    (hrR : r ≤ R) : F r ≤ (1 / θ) ^ D * (1 / θ) * (r / R) ^ γ * F R := by
  have hr : 0 < r := lt_of_lt_of_le hX hXr
  have hR : 0 < R := lt_of_lt_of_le hr hrR
  have hθj1 : ∀ j : ℕ, θ ^ j ≤ 1 := fun j => pow_le_one₀ hθ0.le hθ1.le
  have hiter : ∀ j : ℕ, X ≤ θ ^ j * R → F (θ ^ j * R) ≤ (θ ^ γ) ^ j * F R := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hθj := pow_pos hθ0 j
      have hle : θ ^ (j + 1) * R ≤ θ ^ j * R := by
        have h := mul_le_mul_of_nonneg_left hθ1.le (mul_pos hθj hR).le
        rw [pow_succ]; nlinarith [h]
      have hj' : X ≤ θ ^ j * R := hj.trans hle
      have h1 := hstep _ hj' (by nlinarith [hθj1 j])
      rw [show θ * (θ ^ j * R) = θ ^ (j + 1) * R by ring] at h1
      calc F (θ ^ (j + 1) * R) ≤ θ ^ γ * F (θ ^ j * R) := h1
        _ ≤ θ ^ γ * ((θ ^ γ) ^ j * F R) :=
            mul_le_mul_of_nonneg_left (ih hj') (Real.rpow_nonneg hθ0.le _)
        _ = (θ ^ γ) ^ (j + 1) * F R := by ring
  classical
  have hex : ∃ j : ℕ, θ ^ (j + 1) * R < r := by
    obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (div_pos hr hR) hθ1
    refine ⟨j, ?_⟩
    have : θ ^ (j + 1) ≤ θ ^ j := pow_le_pow_of_le_one hθ0.le hθ1.le (Nat.le_succ j)
    rw [lt_div_iff₀ hR] at hj
    nlinarith
  obtain ⟨j, hjdef⟩ : ∃ j, j = Nat.find hex := ⟨_, rfl⟩
  have hj1 : θ ^ (j + 1) * R < r := by rw [hjdef]; exact Nat.find_spec hex
  have hj2 : r ≤ θ ^ j * R := by
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · rw [h0, pow_zero, one_mul]; exact hrR
    · obtain ⟨i, hi⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have := Nat.find_min hex (show i < Nat.find hex by omega)
      rw [hi]; exact not_lt.1 this
  have hθj := pow_pos hθ0 j
  have hFj := hiter j (hXr.trans hj2)
  have hc := hcomp r (θ ^ j * R) hr hj2 (by nlinarith [hθj1 j])
  rw [pow_succ] at hj1
  have hq : θ ^ j * R / r ≤ 1 / θ := by
    rw [div_le_div_iff₀ hr hθ0]; nlinarith
  have hθjr : θ ^ j ≤ r / (θ * R) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have e1 : (θ ^ γ) ^ j = (θ ^ j) ^ γ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hθ0.le, ← Real.rpow_natCast θ j,
      ← Real.rpow_mul hθ0.le, mul_comm]
  have hθ1' : 1 ≤ 1 / θ := by rw [le_div_iff₀ hθ0]; linarith
  have hpow : (θ ^ γ) ^ j ≤ 1 / θ * (r / R) ^ γ := by
    rw [e1]
    calc (θ ^ j) ^ γ ≤ (r / (θ * R)) ^ γ := Real.rpow_le_rpow hθj.le hθjr hγ0
      _ = (1 / θ) ^ γ * (r / R) ^ γ := by
          rw [← Real.mul_rpow (by positivity) (by positivity)]
          congr 1
          field_simp
      _ ≤ 1 / θ * (r / R) ^ γ := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          calc (1 / θ) ^ γ ≤ (1 / θ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hθ1' hγ1
            _ = 1 / θ := Real.rpow_one _
  calc F r ≤ (θ ^ j * R / r) ^ D * F (θ ^ j * R) := hc
    _ ≤ (1 / θ) ^ D * ((θ ^ γ) ^ j * F R) :=
        mul_le_mul (Real.rpow_le_rpow (by positivity) hq hD) hFj (hF0 _) (by positivity)
    _ ≤ (1 / θ) ^ D * (1 / θ * (r / R) ^ γ * F R) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow (hF0 _)) (by positivity)
    _ = _ := by ring

/-- **(iii')₀ on half balls with constant data, above a random scale** (filled gap G8, module
docstring): for `d ⩾ 2`, `Λ > 1`, `s ∈ (0, d)` there is `δ₁ ∈ (0, ½]` such that for every
`δ ∈ (0, δ₁]` there are `C(s, δ, d, Λ)` and `CX`, and for every unit `e` a random scale
`X ⩽ O_s(CX)` with: for a.e. `a`, every `R ⩾ X`, every `a`-harmonic `u ∈ H¹(E_R)` with `u = c`
on `B_R ∩ ∂H_e` and every `r ∈ [X, R]`,
`‖u − c‖_{L̲²(E_r)} ⩽ C (r/R)^{1−δ/2} ‖u − c‖_{L̲²(E_R)}`.
The step: Lemma 3.31 at `H_e` (`exists_approx` with the data `c`) and `scalarRms_zeroTrace_le`
for `w − c`, with `θ = (4 C₀ 2^{d/2})^{−2/δ}` (the printed `θ` of Lemma 3.37) above the
deterministic scale `H` where `C r^{−δ} ⩽ ½ θ^{1−δ/2}`; then `decay_of_step`. -/
theorem statementIIIPrime_zero {d : ℕ} (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) {s : ℝ} (hs : 0 < s)
    (hsd : s < d) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ δ₁ ≤ 1 / 2 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₁ → ∃ C CX : ℝ, 0 ≤ C ∧ 0 < CX ∧
    ∀ e : Vec d, euclideanNorm e = 1 →
    ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
    ∃ X : CoefficientField d Λ → ℝ, OsBound P X s CX ∧ (∀ a, 1 ≤ X a) ∧ ∀ᵐ a ∂P,
      ∀ R : ℝ, X a ≤ R → ∀ (c : ℝ) (u : Vec d → ℝ) (G : Vec d → Vec d),
        H1 (ball 0 R ∩ halfSpace e) u G →
        HasWeakDivergence (ball 0 R ∩ halfSpace e) (fun x => (a x).mulVec (G x))
          (fun _ => 0) →
        VanishesOnFrontierWithin (ball 0 R) (halfSpace e) (fun x => u x - c) G →
        ∀ r : ℝ, X a ≤ r → r ≤ R →
          scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => u x - c) ≤
            C * (r / R) ^ (1 - δ / 2) *
              scalarRms volume (ball 0 R ∩ halfSpace e) (fun x => u x - c) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have hd0 : 0 < n + 1 := by omega
  obtain ⟨α, hα, h31⟩ := lemma_3_31_half_space (n + 1) Λ hd hΛ
  obtain ⟨C31, hC31, h31s⟩ := h31 s hs hsd
  obtain ⟨K0, hK0, hdec⟩ := scalarRms_zeroTrace_le hd hΛ.le
  have hds : 0 < ((n + 1 : ℕ) : ℝ) - s := by linarith
  refine ⟨min (α * (((n + 1 : ℕ) : ℝ) - s)) (1 / 2), lt_min (mul_pos hα hds) (by norm_num),
    min_le_right _ _, fun δ hδ0 hδ1 => ?_⟩
  have hδα : δ ≤ α * (((n + 1 : ℕ) : ℝ) - s) := hδ1.trans (min_le_left _ _)
  have hδh : δ ≤ 1 / 2 := hδ1.trans (min_le_right _ _)
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D = ((n + 1 : ℕ) : ℝ) / 2 := ⟨_, rfl⟩
  have hD : 0 ≤ D := by rw [hDdef]; positivity
  have h2D : 1 ≤ (2 : ℝ) ^ D := Real.one_le_rpow one_le_two hD
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = 4 * K0 * 2 ^ D := ⟨_, rfl⟩
  have hB : 4 ≤ B := by rw [hBdef]; nlinarith
  obtain ⟨θ, hθdef⟩ : ∃ θ : ℝ, θ = B ^ (-(2 / δ)) := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by rw [hθdef]; exact Real.rpow_pos_of_pos (by linarith) _
  have hθB : θ ^ (δ / 2) = B⁻¹ := by
    rw [hθdef, ← Real.rpow_mul (by linarith), show -(2 / δ) * (δ / 2) = -1 by field_simp]
    exact Real.rpow_neg_one B
  have hθ14 : θ ≤ 1 / 4 := by
    have h1 : B ^ (-(2 / δ)) ≤ B ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith)
      (by rw [neg_le_neg_iff, le_div_iff₀ hδ0]; linarith)
    rw [Real.rpow_neg_one] at h1
    rw [hθdef]
    refine h1.trans ?_
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hkey : 2 * K0 * θ * 2 ^ D = 1 / 2 * θ ^ (1 - δ / 2) := by
    have h1 : θ = θ ^ (δ / 2) * θ ^ (1 - δ / 2) := by
      rw [← Real.rpow_add hθ0, show δ / 2 + (1 - δ / 2) = 1 by ring, Real.rpow_one]
    conv_lhs => rw [h1]
    rw [hθB, hBdef]
    field_simp
    ring
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = (1 / (2 * θ)) ^ D + 2 * K0 * θ := ⟨_, rfl⟩
  have hM : 0 ≤ M := by rw [hMdef]; positivity
  obtain ⟨H, hH1, hH⟩ := exists_scale_rpow_le (M * C31)
    (by positivity : (0 : ℝ) < 1 / 2 * θ ^ (1 - δ / 2)) hδ0
  refine ⟨(1 / θ) ^ D * (1 / θ), (2 : ℝ) ^ s⁻¹ * max C31 (H / Real.log 2 ^ s⁻¹),
    by positivity, by positivity, fun e he P hP => ?_⟩
  have : IsProbabilityMeasure P := hP.1
  obtain ⟨X, hXos, hX1, hae⟩ := h31s e he P hP
  have hHos : OsBound P (fun _ => H) s (H / Real.log 2 ^ s⁻¹) :=
    osBound_of_le_const measurable_const hs (by linarith) (Eventually.of_forall fun _ => le_rfl)
  refine ⟨fun a => max (X a) H, osBound_max hXos hHos, fun a => le_max_of_le_right hH1, ?_⟩
  filter_upwards [hae] with a ha
  intro R hR c u G hu hdiv hvan r hr hrR
  have hX0 : 0 < max (X a) H := lt_of_lt_of_le one_pos (le_max_of_le_right hH1)
  have hΛ0 : (0 : ℝ) ≤ Λ := by linarith
  have hbd : HomogenizedMatrixBounds (homogenizedMatrix P) Λ := fun ξ =>
    ⟨euclideanSq_le_dot_homogenizedMatrix hP hΛ0 ξ, (homogenizedMatrix_dot_bounds hP hΛ0 ξ).2⟩
  have hsub : ∀ {t T : ℝ}, t ≤ T →
      ball (0 : Vec (n + 1)) t ∩ halfSpace e ⊆ ball 0 T ∩ halfSpace e :=
    fun h x hx => ⟨lt_of_lt_of_le hx.1 h, hx.2⟩
  have hfin : ∀ t : ℝ, IsFiniteMeasure (volume.restrict (ball (0 : Vec (n + 1)) t ∩ halfSpace e)) :=
    fun t => isFiniteMeasure_restrict.2
      ((isBounded_ball 0 t).subset inter_subset_left).measure_lt_top.ne
  have hvL2 : ∀ t : ℝ, t ≤ R →
      MemLp (fun x => u x - c) 2 (volume.restrict (ball 0 t ∩ halfSpace e)) := fun t ht => by
    have := hfin t
    exact (hu.1.mono_measure (Measure.restrict_mono (hsub ht) le_rfl)).sub (memLp_const c)
  have hcomp : ∀ t ρ, 0 < t → t ≤ ρ → ρ ≤ R →
      scalarRms volume (ball 0 t ∩ halfSpace e) (fun x => u x - c) ≤
        (ρ / t) ^ D * scalarRms volume (ball 0 ρ ∩ halfSpace e) (fun x => u x - c) :=
    fun t ρ ht htρ hρR => by
      rw [hDdef]; exact scalarRms_halfBall_dir_le he ht htρ (hvL2 ρ hρR).integrable_sq
  have hstep : ∀ ρ, max (X a) H ≤ ρ → ρ ≤ R →
      scalarRms volume (ball 0 (θ * ρ) ∩ halfSpace e) (fun x => u x - c) ≤
        θ ^ (1 - δ / 2) * scalarRms volume (ball 0 ρ ∩ halfSpace e) (fun x => u x - c) := by
    intro ρ hρ hρR
    have hρ1 : 1 ≤ ρ := (le_max_of_le_right hH1).trans hρ
    have hρ0 : 0 < ρ := by linarith
    have hbρ : ball (0 : Vec (n + 1)) ρ ⊆ ball 0 R := fun x hx => lt_of_lt_of_le hx hρR
    have hvanρ : VanishesOnFrontierWithin (ball 0 ρ) (halfSpace e)
        (fun x => u x - (fun _ => c) x) (fun x => G x - gradient (fun _ => c) x) := by
      simp only [gradient_const_eq_zero, sub_zero]
      exact HasWeakGradient.mono hbρ hvan
    -- Lemma 3.31 at `H_e` at the radius `ρ`, data `c`
    obtain ⟨w, W, hw1, hw2, hw3, hw4⟩ := HalfSpace350.exists_approx hd0 he ha
      ((le_max_left _ _).trans hρ) hρ0 (contDiff_const (c := c)) (hu.mono (hsub hρR))
      (hdiv.mono' (hsub hρR)) hvanρ
    simp only [gradient_const_eq_zero, sub_zero] at hw3
    have hC0 : 0 ≤ C31 * ρ ^ (-(α * (((n + 1 : ℕ) : ℝ) - s))) :=
      mul_nonneg hC31.le (Real.rpow_nonneg hρ0.le _)
    rw [tangentialGradientSup_const, mul_zero, add_zero, ← ENNReal.ofReal_mul hC0,
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC0 (scalarRms_nonneg _ _))] at hw4
    have hFρ := scalarRms_nonneg (ball (0 : Vec (n + 1)) ρ ∩ halfSpace e) (fun x => u x - c)
    have ha0 : scalarRms volume (ball 0 (ρ / 2) ∩ halfSpace e) (fun x => u x - w x) ≤
        C31 * ρ ^ (-δ) * scalarRms volume (ball 0 ρ ∩ halfSpace e) (fun x => u x - c) :=
      hw4.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hρ1 (neg_le_neg hδα)) hC31.le) hFρ)
    have ha00 := scalarRms_nonneg (ball (0 : Vec (n + 1)) (ρ / 2) ∩ halfSpace e)
      (fun x => u x - w x)
    -- the decay of the `ā`-harmonic `w − c`
    have hρ2 : 0 < ρ / 2 := by positivity
    have hθρ : 0 < θ * ρ := by positivity
    have hθρ2 : θ * ρ ≤ ρ / 2 := by nlinarith
    have := hfin (ρ / 2)
    have hw1' : H1 (ball 0 (ρ / 2) ∩ halfSpace e) (fun x => w x - c) W :=
      ⟨hw1.1.sub (memLp_const c), hw1.2.1, hasWeakGradient_sub_const hw1.2.2 c⟩
    have hwdec := hdec (homogenizedMatrix P) hbd e he (ρ / 2) hρ2 (fun x => w x - c) W hw1' hw2
      hw3 (θ * ρ) hθρ hθρ2
    rw [show θ * ρ / (ρ / 2) = 2 * θ by rw [div_eq_iff hρ2.ne']; ring] at hwdec
    have hu2 : MemLp u 2 (volume.restrict (ball 0 (ρ / 2) ∩ halfSpace e)) :=
      hu.1.mono_measure (Measure.restrict_mono (hsub (by linarith)) le_rfl)
    have huw := hu2.sub hw1.1
    have h1 := scalarRms_halfBall_dir_le he hθρ hθρ2 huw.integrable_sq
    rw [← hDdef, show ρ / 2 / (θ * ρ) = 1 / (2 * θ) by field_simp] at h1
    have h2 := scalarRms_sub_le (f := fun x => u x - c) (g := fun x => u x - w x)
      (hvL2 (ρ / 2) (by linarith)) huw
    rw [show (fun x => u x - c - (u x - w x)) = fun x => w x - c from
      funext fun x => by ring] at h2
    have h3 := hcomp (ρ / 2) ρ hρ2 (by linarith) hρR
    rw [show ρ / (ρ / 2) = 2 by field_simp] at h3
    have hθsub := hsub hθρ2
    have hadd := scalarRms_add_le (f := fun x => u x - w x) (g := fun x => w x - c)
      (huw.mono_measure (Measure.restrict_mono hθsub le_rfl))
      (hw1'.1.mono_measure (Measure.restrict_mono hθsub le_rfl))
    rw [show (fun x => u x - w x + (w x - c)) = fun x => u x - c from
      funext fun x => by ring] at hadd
    have hMa : M * scalarRms volume (ball 0 (ρ / 2) ∩ halfSpace e) (fun x => u x - w x) ≤
        1 / 2 * θ ^ (1 - δ / 2) * scalarRms volume (ball 0 ρ ∩ halfSpace e)
          (fun x => u x - c) := by
      refine (mul_le_mul_of_nonneg_left ha0 hM).trans ?_
      rw [← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hH ρ ((le_max_right _ _).trans hρ)) hFρ
    have hK0θ : 0 ≤ K0 * (2 * θ) := by positivity
    calc _ ≤ _ := hadd
      _ ≤ (1 / (2 * θ)) ^ D * scalarRms volume (ball 0 (ρ / 2) ∩ halfSpace e)
            (fun x => u x - w x) +
          K0 * (2 * θ) * (2 ^ D * scalarRms volume (ball 0 ρ ∩ halfSpace e) (fun x => u x - c) +
            scalarRms volume (ball 0 (ρ / 2) ∩ halfSpace e) (fun x => u x - w x)) :=
          add_le_add h1 (hwdec.trans (mul_le_mul_of_nonneg_left (h2.trans
            (add_le_add h3 le_rfl)) hK0θ))
      _ = 2 * K0 * θ * 2 ^ D * scalarRms volume (ball 0 ρ ∩ halfSpace e) (fun x => u x - c) +
          M * scalarRms volume (ball 0 (ρ / 2) ∩ halfSpace e) (fun x => u x - w x) := by
          rw [hMdef]; ring
      _ ≤ 1 / 2 * θ ^ (1 - δ / 2) *
            scalarRms volume (ball 0 ρ ∩ halfSpace e) (fun x => u x - c) +
          1 / 2 * θ ^ (1 - δ / 2) *
            scalarRms volume (ball 0 ρ ∩ halfSpace e) (fun x => u x - c) := by
          rw [hkey]; exact add_le_add le_rfl hMa
      _ = _ := by ring
  exact decay_of_step hθ0 (by linarith) (by linarith) (by linarith) hD hX0
    (fun ρ => scalarRms_nonneg _ _) hcomp hstep hr hrR

end HalfSpace338

end QSH
