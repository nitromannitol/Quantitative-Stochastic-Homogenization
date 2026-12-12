import QuantitativeStochasticHomogenization.Ch03.Sec03.GrowthIterationHigher

/-!
# Steps 1–2 of the proof of (3.47) on a family of sets, for the half balls (plan row H11a1)

Armstrong–Kuusi–Mourrat, proof of Theorem 3.38 (AKM 7962-7963: it "follows closely that of
Theorem 3.8"), Steps 1–2 of the proof of (3.47) (AKM 6157-6230, (3.54)–(3.60)) and (3.61)–(3.64)
(AKM 6231-6262), for the half balls `E_r = B_r ∩ H_e`. The library model is the first half of
Ch03/Sec03/GrowthIterationHigher.lean (`exists_eq_harmonicFlatness`, `step_356`,
`step_2_increment`, `steps_354_358`, `step_361`, `step_363_364`, `steps_12_347`), which uses the
balls `B_r` only through three facts; here they are the fields of `Family347 E D`:
polynomials are in `L²(E_r)`, `‖Q_m‖_{L̲²(E_r)} = r^m ‖Q_m‖_{L̲²(E_1)}` for the homogeneous
components (`scalarRms_ball_homogeneousComponent`), and `‖f‖_{L̲²(E_r)} ⩽ (t/r)^D ‖f‖_{L̲²(E_t)}`
for `r ⩽ t` (`scalarRms_ball_le`, `D = d/2`). The real-sequence lemmas of GrowthIteration.lean
(`iteration_356_360`, `radius_rpow`) are used as they are. The proofs are those of the library,
step by step, generalized to such a family (the library keeps its own proofs).

* `familyFlatness A m E u r = inf_{p ∈ Ā_m} ‖u − p‖_{L̲²(E_r)}` (the `E_m(r)` of the print on
  `E_r`); `exists_eq_familyFlatness`: the minimizer.
* `step_356`, `step_2_increment`, `steps_354_358`, `step_361`, `step_363_364`, `data_term_sum`,
  `steps_12_347`.

Filled gap (G9: the data term of (3.146)): on half balls the hypothesis (3.51) of Step 1 is
(3.146) at `m = k + 1` (`HalfSpace350.equation_3_50_halfSpace`), whose right side has the data
term `C r^{−δ} (‖u − P(0)‖_{L̲²(E_r)} + r ‖∇_{e⊥} P‖_{L^∞})` for the trace `P` of `u ∈ A_k(H_e)`
(and `r^{k+γ} [∇^k P]_{C^{0,γ}} = 0`, since `P` has degree `⩽ k`). The print does not say how
Steps 1–2 absorb it. For `r ⩾ 1` it is at most `C r^{−δ} ‖u‖_{L̲²(E_r)} + C₆ r^{k−δ}`
(`|P(0)| ⩽ |P(0)| r^k`, `r |∇P| ⩽ C_P r^k` on `B_r`; this bound and the half balls as a
`Family347` are the next item of plan row H11a1, not in this file). The first part is the term
of (3.51). The second, `C₆ r^{k−δ}`, is the extra term of the hypothesis `H50` here, carried
through (3.56) as `c r_{j+1}^{−(1+δ)}` (summable). So (3.64) holds with the extra term
`C₁ (1 − θ^{1+δ})^{−1} r_m^{−δ}`, i.e. `‖u − π_k p_m‖ ⩽ … + C r_m^{k−δ}`, the order of the
conclusion `‖u − q‖_{L̲²(E_r)} ⩽ M r^{k−δ}` of Step 3. The threshold `r₀` (the smallness `hS1`,
`hS2`) depends on `C₆` through `c = (C₅ + C₆) θ^{−(k+1)}`, hence on the trace of `u`; this is
harmless because Steps 1–3 are qualitative (AKM 6460-6517).
-/

open MeasureTheory Filter Set Topology MvPolynomial

noncomputable section

namespace QSH

namespace HalfSpace347

variable {d : ℕ}

/-- The facts on a family of sets `E_r` used by Steps 1–2 of the library proof of (3.47):
polynomials are in `L²(E_r)`, `‖Q_m‖_{L̲²(E_r)} = r^m ‖Q_m‖_{L̲²(E_1)}` for the homogeneous
components `Q_m`, and `‖f‖_{L̲²(E_r)} ⩽ (t/r)^D ‖f‖_{L̲²(E_t)}` for `0 < r ⩽ t`. -/
structure Family347 (E : ℝ → Set (Vec d)) (D : ℝ) : Prop where
  memLp : ∀ (Q : MvPolynomial (Fin d) ℝ) (r : ℝ),
    MemLp (fun x => eval x Q) 2 (volume.restrict (E r))
  hom : ∀ (m : ℕ) (Q : MvPolynomial (Fin d) ℝ) (r : ℝ), 0 < r →
    scalarRms volume (E r) (fun x => eval x (homogeneousComponent m Q)) =
      r ^ m * scalarRms volume (E 1) (fun x => eval x (homogeneousComponent m Q))
  ratio : ∀ r t : ℝ, 0 < r → r ≤ t → ∀ f : Vec d → ℝ, MemLp f 2 (volume.restrict (E t)) →
    scalarRms volume (E r) f ≤ (t / r) ^ D * scalarRms volume (E t) f

/-- `E_m(r)` on the family: `inf_{p ∈ Ā_m} ‖u − p‖_{L̲²(E_r)}`. -/
def familyFlatness (A : Mat d) (m : ℕ) (E : ℝ → Set (Vec d)) (u : Vec d → ℝ) (r : ℝ) : ℝ :=
  ⨅ p : harmonicPolys A m, scalarRms volume (E r) (fun x => u x - (p : Vec d → ℝ) x)

theorem familyFlatness_le {A : Mat d} {m : ℕ} (E : ℝ → Set (Vec d)) (u : Vec d → ℝ) (r : ℝ)
    {p : Vec d → ℝ} (hp : p ∈ harmonicPolys A m) :
    familyFlatness A m E u r ≤ scalarRms volume (E r) (fun x => u x - p x) :=
  ciInf_le ⟨0, by rintro _ ⟨p, rfl⟩; exact scalarRms_nonneg _ _⟩ (⟨p, hp⟩ : harmonicPolys A m)

theorem familyFlatness_nonneg (A : Mat d) (m : ℕ) (E : ℝ → Set (Vec d)) (u : Vec d → ℝ)
    (r : ℝ) : 0 ≤ familyFlatness A m E u r := by
  have : Nonempty (harmonicPolys A m) := ⟨⟨_, zero_mem_harmonicPolys A m⟩⟩
  exact le_ciInf fun _ => scalarRms_nonneg _ _

variable {E : ℝ → Set (Vec d)} {D : ℝ}

/-- **The minimizer in `E_k(r)`** (as `exists_eq_harmonicFlatness`): the infimum
`familyFlatness A k E u r` over `Ā_k` is attained (orthogonal projection in `L²(E_r)` onto the
finite-dimensional `Ā_k`). -/
theorem exists_eq_familyFlatness (hE : Family347 E D) (A : Mat d) (k : ℕ) {u : Vec d → ℝ}
    {r : ℝ} (hu : MemLp u 2 (volume.restrict (E r))) :
    ∃ p ∈ harmonicPolys A k,
      scalarRms volume (E r) (fun x => u x - p x) = familyFlatness A k E u r := by
  classical
  set V := harmonicPolysSubmodule A k
  have := finiteDimensional_harmonicPolysSubmodule A k
  set μ := volume.restrict (E r) with hμ
  have hmemV : ∀ f : V, MemLp (f : Vec d → ℝ) 2 μ := fun f => by
    obtain ⟨⟨P, -, hPe⟩, -⟩ := f.2
    rw [funext hPe]; exact hE.memLp P r
  let T : V →ₗ[ℝ] Lp ℝ 2 μ :=
    { toFun := fun f => (hmemV f).toLp _
      map_add' := fun f g => by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (Eventually.of_forall fun x => rfl)
      map_smul' := fun c f => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (Eventually.of_forall fun x => rfl) }
  have hTf : ∀ f, T f = (hmemV f).toLp _ := fun f => rfl
  set K := LinearMap.range T
  have hK : IsComplete (K : Set (Lp ℝ 2 μ)) := Submodule.complete_of_finiteDimensional K
  obtain ⟨v, hvK, hv⟩ := K.exists_norm_eq_iInf_of_complete_subspace hK (hu.toLp u)
  obtain ⟨f, rfl⟩ := LinearMap.mem_range.1 hvK
  refine ⟨f, f.2, le_antisymm ?_ (familyFlatness_le E u r f.2)⟩
  have hN : ∀ g : V, scalarRms volume (E r) (fun x => u x - (g : Vec d → ℝ) x) =
      Real.sqrt (volume.real (E r))⁻¹ * ‖hu.toLp u - T g‖ := fun g => by
    have h := scalarRms_eq_mul_norm_toLp (U := E r)
      (g := fun x => u x - (g : Vec d → ℝ) x) (hu.sub (hmemV g))
    rw [h, hTf, ← MemLp.toLp_sub]
    rfl
  have : Nonempty (harmonicPolys A k) := ⟨⟨_, zero_mem_harmonicPolys A k⟩⟩
  refine le_ciInf fun p => ?_
  have hp := hN ⟨p, p.2⟩
  rw [hN f]
  refine le_of_le_of_eq (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)) hp.symm
  rw [hv]
  exact ciInf_le ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩
    (⟨T ⟨p, p.2⟩, LinearMap.mem_range_self T _⟩ : (K : Set (Lp ℝ 2 μ)))

/-- `‖π_k Q‖_{L̲²(E_r)} ⩽ Σ_{h ⩽ k} ‖Q_h‖_{L̲²(E_r)}` (as `scalarRms_truncPoly_le_sum`). -/
theorem scalarRms_truncPoly_le_sum (hE : Family347 E D) (k : ℕ) (Q : MvPolynomial (Fin d) ℝ)
    (r : ℝ) :
    scalarRms volume (E r) (fun x => eval x (truncPoly k Q)) ≤
      ∑ h ∈ Finset.range (k + 1), scalarRms volume (E r)
        (fun x => eval x (homogeneousComponent h Q)) := by
  have h := scalarRms_finset_sum_le (Finset.range (k + 1)) (U := E r)
    (f := fun i x => eval x (homogeneousComponent i Q)) (fun i => hE.memLp _ r) (fun _ => 1)
  simp only [one_mul, abs_one] at h
  refine le_of_eq_of_le ?_ h
  congr 1
  funext x
  rw [eval_truncPoly]

/-- **(3.56)** on the family (as `step_356`), with the data term of (3.146): along
`r_j = r₀ θ^{-j}`, with `p_j = P_j` the minimizers in `E_{k+1}(r_j)`, (3.51) at `r_{j+1}` with the
extra term `C₆ r^{k−δ}` (`H50`), the triangle inequality
`r_j^{-(k+1)} ‖u‖ ≤ E_{k+1}(r_j) + r_j^{-(k+1)} ‖p_j‖` and (3.55) (`c r₀^{-δ} ≤ ¼`) give
`E_{k+1}(r_j) ≤ ½ E_{k+1}(r_{j+1}) + c (r_{j+1}^{-(k+1+δ)} ‖p_{j+1}‖_{L̲²(E_{r_{j+1}})}
+ r_{j+1}^{-(1+δ)})`. Filled gap (G9: the data term of (3.146), module docstring). -/
theorem step_356 (hE : Family347 E D) {A : Mat d} {θ C₅ C₆ δ X r₀ c : ℝ} {k : ℕ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hC₅ : 0 ≤ C₅) (hC₆ : 0 ≤ C₆) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hX1 : 1 ≤ X) (hXr : X ≤ r₀) (hc : c = (C₅ + C₆) * θ ^ (-((k : ℝ) + 1)))
    (hS1 : c * r₀ ^ (-δ) ≤ 1 / 4)
    {u : Vec d → ℝ}
    (H50 : ∀ r : ℝ, X ≤ r → familyFlatness A (k + 1) E u (θ * r) ≤
      1 / 4 * θ ^ (((k + 1 : ℕ) : ℝ) + 1 - δ / 2) * familyFlatness A (k + 1) E u r +
        C₅ * r ^ (-δ) * scalarRms volume (E r) u + C₆ * r ^ ((k : ℝ) - δ))
    (hmemu : ∀ R : ℝ, 0 < R → MemLp u 2 (volume.restrict (E R)))
    {P : ℕ → MvPolynomial (Fin d) ℝ}
    (hPmin : ∀ j, scalarRms volume (E (r₀ / θ ^ j))
      (fun x => u x - eval x (P j)) = familyFlatness A (k + 1) E u (r₀ / θ ^ j)) :
    ∀ j, (r₀ / θ ^ j) ^ (-((k : ℝ) + 1)) * familyFlatness A (k + 1) E u (r₀ / θ ^ j) ≤
      1 / 2 * ((r₀ / θ ^ (j + 1)) ^ (-((k : ℝ) + 1)) *
        familyFlatness A (k + 1) E u (r₀ / θ ^ (j + 1))) +
      c * ((r₀ / θ ^ (j + 1)) ^ (-((k : ℝ) + 1 + δ)) * scalarRms volume
        (E (r₀ / θ ^ (j + 1))) (fun x => eval x (P (j + 1))) +
          (r₀ / θ ^ (j + 1)) ^ (-(1 + δ))) := by
  have hr₀ : 0 < r₀ := by linarith
  set R : ℕ → ℝ := fun j => r₀ / θ ^ j with hRdef
  have hR : ∀ j, 0 < R j := fun j => div_pos hr₀ (pow_pos hθ0 j)
  have hRr : ∀ j, r₀ ≤ R j := fun j => by
    simp only [hRdef]
    rw [le_div_iff₀ (pow_pos hθ0 j)]
    have : θ ^ j ≤ 1 := pow_le_one₀ hθ0.le hθ1.le
    nlinarith
  have hsucc : ∀ j, θ * R (j + 1) = R j := fun j => by
    simp only [hRdef]; rw [pow_succ]; field_simp
  have hθn : 0 ≤ θ ^ (-((k : ℝ) + 1)) := Real.rpow_nonneg hθ0.le _
  set c₅ := C₅ * θ ^ (-((k : ℝ) + 1)) with hc₅
  set c₆ := C₆ * θ ^ (-((k : ℝ) + 1)) with hc₆
  have hc₅0 : 0 ≤ c₅ := mul_nonneg hC₅ hθn
  have hc₆0 : 0 ≤ c₆ := mul_nonneg hC₆ hθn
  have hcs : c = c₅ + c₆ := by rw [hc]; ring
  have hc0 : 0 ≤ c := by rw [hcs]; positivity
  set F : ℕ → ℝ := fun j => familyFlatness A (k + 1) E u (R j) with hF
  set U : ℕ → ℝ := fun j => scalarRms volume (E (R j)) u with hU
  set nP : ℕ → ℝ := fun j => scalarRms volume (E (R j)) (fun x => eval x (P j)) with hnP
  set Φ : ℕ → ℝ := fun j => R j ^ (-((k : ℝ) + 1)) * F j with hΦ
  have hF0 : ∀ j, 0 ≤ F j := fun j => familyFlatness_nonneg _ _ _ _ _
  have hUnP : ∀ j, U j ≤ F j + nP j := fun j => by
    have h := scalarRms_add_le (U := E (R j))
      (f := fun x => u x - eval x (P j)) (g := fun x => eval x (P j))
      ((hmemu _ (hR j)).sub (hE.memLp _ _)) (hE.memLp _ _)
    have e : (fun x => u x - eval x (P j) + eval x (P j)) = u := funext fun x => by ring
    rw [e, hPmin j] at h
    exact h
  have hwR : ∀ (s : ℝ) j, 0 ≤ R j ^ s := fun s j => Real.rpow_nonneg (hR j).le s
  have hΦ0 : ∀ j, 0 ≤ Φ j := fun j => mul_nonneg (hwR _ j) (hF0 j)
  set a' : ℕ → ℝ := fun j => R j ^ (-((k : ℝ) + 1 + δ)) * nP j with ha'
  have hRkd : ∀ j, R j ^ (-((k : ℝ) + 1)) * R j ^ (-δ) = R j ^ (-((k : ℝ) + 1 + δ)) := fun j => by
    rw [← Real.rpow_add (hR j)]; congr 1; ring
  have hRkδ : ∀ j, R j ^ (-((k : ℝ) + 1)) * R j ^ ((k : ℝ) - δ) = R j ^ (-(1 + δ)) := fun j => by
    rw [← Real.rpow_add (hR j)]; congr 1; ring
  intro j
  have h1 := H50 (R (j + 1)) (hXr.trans (hRr _))
  rw [hsucc j] at h1
  have eθ : θ ^ (-((k : ℝ) + 1)) * θ ^ (((k + 1 : ℕ) : ℝ) + 1 - δ / 2) = θ ^ (1 - δ / 2) := by
    rw [← Real.rpow_add hθ0]; congr 1; push_cast; ring
  have hθl : θ ^ (1 - δ / 2) ≤ 1 := Real.rpow_le_one hθ0.le hθ1.le (by linarith)
  have eE : Φ j = θ ^ (-((k : ℝ) + 1)) * R (j + 1) ^ (-((k : ℝ) + 1)) * F j := by
    simp only [hΦ]; rw [← hsucc j, Real.mul_rpow hθ0.le (hR _).le]
  have hw := mul_nonneg hθn (hwR (-((k : ℝ) + 1)) (j + 1))
  have h2 := mul_le_mul_of_nonneg_left h1 hw
  have e2 : θ ^ (-((k : ℝ) + 1)) * R (j + 1) ^ (-((k : ℝ) + 1)) *
      (1 / 4 * θ ^ (((k + 1 : ℕ) : ℝ) + 1 - δ / 2) * familyFlatness A (k + 1) E u (R (j + 1)) +
        C₅ * R (j + 1) ^ (-δ) * scalarRms volume (E (R (j + 1))) u +
          C₆ * R (j + 1) ^ ((k : ℝ) - δ)) =
      1 / 4 * (θ ^ (-((k : ℝ) + 1)) * θ ^ (((k + 1 : ℕ) : ℝ) + 1 - δ / 2)) * Φ (j + 1) +
        c₅ * (R (j + 1) ^ (-((k : ℝ) + 1)) * R (j + 1) ^ (-δ) * U (j + 1)) +
          c₆ * (R (j + 1) ^ (-((k : ℝ) + 1)) * R (j + 1) ^ ((k : ℝ) - δ)) := by
    simp only [hΦ, hU, hF, hc₅, hc₆]; ring
  rw [e2, eθ, hRkδ] at h2
  have hUa : R (j + 1) ^ (-((k : ℝ) + 1)) * R (j + 1) ^ (-δ) * U (j + 1) ≤
      R (j + 1) ^ (-δ) * Φ (j + 1) + a' (j + 1) := by
    have h := mul_le_mul_of_nonneg_left (hUnP (j + 1))
      (mul_nonneg (hwR (-((k : ℝ) + 1)) (j + 1)) (hwR (-δ) (j + 1)))
    refine h.trans (le_of_eq ?_)
    simp only [hΦ, ha']
    rw [← hRkd]
    ring
  have ht : R (j + 1) ^ (-δ) ≤ r₀ ^ (-δ) :=
    Real.rpow_le_rpow_of_nonpos hr₀ (hRr _) (by linarith)
  have hA : 1 / 4 * θ ^ (1 - δ / 2) * Φ (j + 1) ≤ 1 / 4 * Φ (j + 1) := by
    have := mul_le_mul_of_nonneg_right hθl (hΦ0 (j + 1))
    linarith
  have hB : c₅ * (R (j + 1) ^ (-δ) * Φ (j + 1)) ≤ 1 / 4 * Φ (j + 1) := by
    have h3 : c₅ * R (j + 1) ^ (-δ) ≤ 1 / 4 :=
      ((mul_le_mul_of_nonneg_left ht hc₅0).trans
        (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hr₀.le _))).trans hS1
    have := mul_le_mul_of_nonneg_right h3 (hΦ0 (j + 1))
    linarith
  have h4 := mul_le_mul_of_nonneg_left hUa hc₅0
  have ha'0 : 0 ≤ a' (j + 1) := mul_nonneg (hwR _ _) (scalarRms_nonneg _ _)
  have h5 : c₅ * a' (j + 1) + c₆ * R (j + 1) ^ (-(1 + δ)) ≤
      c * (a' (j + 1) + R (j + 1) ^ (-(1 + δ))) := by
    rw [hcs]
    nlinarith [hwR (-(1 + δ)) (j + 1)]
  change Φ j ≤ 1 / 2 * Φ (j + 1) + c * (a' (j + 1) + R (j + 1) ^ (-(1 + δ)))
  rw [eE]
  linarith

/-- **Step 2 of the proof of (3.47), the increments**: along `r_j = r₀ θ^{-j}`, the parts of degree
`k + 1` of the minimizers `p_j` of `E_{k+1}(r_j)` satisfy, by (3.25) (`h27`) and the triangle
inequality, `|∇^{k+1} p_j - ∇^{k+1} p_{j+1}| ≤ C (E_{k+1}(r_j) + E_{k+1}(r_{j+1}))`, measured by
`‖·‖_{L̲²(E_1)}` of the homogeneous parts. -/
theorem step_2_increment (hE : Family347 E D) {A : Mat d} {θ r₀ C27 C : ℝ} {k : ℕ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hr₀ : 0 < r₀) (hC27 : 0 ≤ C27)
    (h27 : ∀ Q : MvPolynomial (Fin d) ℝ, Q.totalDegree ≤ k + 1 → ∀ r : ℝ, 0 < r →
      ∑ m ∈ Finset.range (k + 1 + 1), scalarRms volume (E r)
          (fun x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent m Q)) ≤
        C27 * scalarRms volume (E r) (fun x => MvPolynomial.eval x Q))
    (hC : C = C27 * (1 + (θ⁻¹) ^ D * θ ^ (-((k : ℝ) + 1))))
    {u : Vec d → ℝ}
    (hmemu : ∀ R : ℝ, 0 < R → MemLp u 2 (volume.restrict (E R)))
    {P : ℕ → MvPolynomial (Fin d) ℝ} (hPdeg : ∀ j, (P j).totalDegree ≤ k + 1)
    (hPmin : ∀ j, scalarRms volume (E (r₀ / θ ^ j))
      (fun x => u x - MvPolynomial.eval x (P j)) = familyFlatness A (k + 1) E u (r₀ / θ ^ j)) :
    ∀ j, |scalarRms volume (E 1)
        (fun x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent (k + 1) (P j))) -
      scalarRms volume (E 1)
        (fun x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent (k + 1) (P (j + 1))))| ≤
      C * ((r₀ / θ ^ j) ^ (-((k : ℝ) + 1)) * familyFlatness A (k + 1) E u (r₀ / θ ^ j) +
        (r₀ / θ ^ (j + 1)) ^ (-((k : ℝ) + 1)) *
          familyFlatness A (k + 1) E u (r₀ / θ ^ (j + 1))) := by
  set R : ℕ → ℝ := fun j => r₀ / θ ^ j with hRdef
  have hR : ∀ j, 0 < R j := fun j => div_pos hr₀ (pow_pos hθ0 j)
  have hsucc : ∀ j, θ * R (j + 1) = R j := fun j => by
    simp only [hRdef]; rw [pow_succ]; field_simp
  set κ := (θ⁻¹) ^ D with hκ
  have hκ0 : 0 ≤ κ := Real.rpow_nonneg (inv_nonneg.2 hθ0.le) _
  have hθn : 0 ≤ θ ^ (-((k : ℝ) + 1)) := Real.rpow_nonneg hθ0.le _
  have hmemu : ∀ j, MemLp u 2 (volume.restrict (E (R j))) := fun j =>
    hmemu _ (hR j)
  set F : ℕ → ℝ := fun j => familyFlatness A (k + 1) E u (R j) with hF
  set Φ : ℕ → ℝ := fun j => R j ^ (-((k : ℝ) + 1)) * F j with hΦ
  set aq : ℕ → ℝ := fun j => scalarRms volume (E 1)
    (fun x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent (k + 1) (P j))) with haq
  have hF0 : ∀ j, 0 ≤ F j := fun j => familyFlatness_nonneg _ _ _ _ _
  have hwR : ∀ (s : ℝ) j, 0 ≤ R j ^ s := fun s j => Real.rpow_nonneg (hR j).le s
  have hΦ0 : ∀ j, 0 ≤ Φ j := fun j => mul_nonneg (hwR _ j) (hF0 j)
  have hRk1 : ∀ j, R j ^ (-((k : ℝ) + 1)) * R j ^ (k + 1) = 1 := fun j => by
    rw [← Real.rpow_natCast, ← Real.rpow_add (hR j)]; push_cast; simp
  -- the increments of the parts of degree `k + 1` (Step 2)
  have hratio : ∀ j, R (j + 1) / R j = θ⁻¹ := fun j => by
    simp only [hRdef]; rw [pow_succ]; field_simp
  have hrmono : ∀ j, R j ≤ R (j + 1) := fun j => by
    rw [← hsucc j]; nlinarith [hR (j + 1)]
  have hmemP : ∀ j (r : ℝ), MemLp (fun x => MvPolynomial.eval x (P j)) 2
      (volume.restrict (E r)) := fun j r => hE.memLp (P j) r
  have hdiff : ∀ j, scalarRms volume (E (R j))
      (fun x => MvPolynomial.eval x (P j) - MvPolynomial.eval x (P (j + 1))) ≤
        F j + κ * F (j + 1) := by
    intro j
    have h1 : scalarRms volume (E (R j)) (fun x => u x - MvPolynomial.eval x (P (j + 1))) ≤
        κ * scalarRms volume (E (R (j + 1)))
          (fun x => u x - MvPolynomial.eval x (P (j + 1))) := by
      have h := hE.ratio _ _ (hR j) (hrmono j) (fun x => u x - MvPolynomial.eval x (P (j + 1)))
        ((hmemu (j + 1)).sub (hmemP (j + 1) _))
      rwa [hratio j, ← hκ] at h
    have h2 : scalarRms volume (E (R j))
        (fun x => MvPolynomial.eval x (P j) - MvPolynomial.eval x (P (j + 1))) ≤
        scalarRms volume (E (R j)) (fun x => u x - MvPolynomial.eval x (P (j + 1))) +
        scalarRms volume (E (R j)) (fun x => u x - MvPolynomial.eval x (P j)) := by
      calc _ = scalarRms volume (E (R j))
            (fun x => (u x - MvPolynomial.eval x (P (j + 1))) -
              (u x - MvPolynomial.eval x (P j))) := by
            congr 1; funext x; ring
        _ ≤ _ := scalarRms_sub_le ((hmemu j).sub (hmemP (j + 1) _)) ((hmemu j).sub (hmemP j _))
    rw [hPmin (j + 1)] at h1
    rw [hPmin j] at h2
    simp only [hF]
    linarith
  have hinc : ∀ j, |aq j - aq (j + 1)| ≤ C * (Φ j + Φ (j + 1)) := by
    intro j
    have hD : (P j - P (j + 1)).totalDegree ≤ k + 1 :=
      (MvPolynomial.totalDegree_sub _ _).trans (max_le (hPdeg j) (hPdeg (j + 1)))
    have h2 := h27 (P j - P (j + 1)) hD _ (hR j)
    have hsingle := Finset.single_le_sum (f := fun m => scalarRms volume (E (R j))
      (fun x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent m (P j - P (j + 1)))))
      (fun i _ => scalarRms_nonneg _ _) (by simp : k + 1 ∈ Finset.range (k + 1 + 1))
    beta_reduce at hsingle
    rw [hE.hom (k + 1) _ _ (hR j)] at hsingle
    have e1 : (fun x => MvPolynomial.eval x
        (MvPolynomial.homogeneousComponent (k + 1) (P j - P (j + 1)))) =
        fun x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent (k + 1) (P j)) -
          MvPolynomial.eval x (MvPolynomial.homogeneousComponent (k + 1) (P (j + 1))) := by
      funext x; rw [map_sub, map_sub]
    have e2 : (fun x => MvPolynomial.eval x (P j - P (j + 1))) =
        fun x => MvPolynomial.eval x (P j) - MvPolynomial.eval x (P (j + 1)) := by
      funext x; rw [map_sub]
    rw [e1] at hsingle
    rw [e2] at h2
    have habs := abs_scalarRms_sub_le (U := E 1)
      (hE.memLp (MvPolynomial.homogeneousComponent (k + 1) (P j)) 1)
      (hE.memLp (MvPolynomial.homogeneousComponent (k + 1) (P (j + 1))) 1)
    have h3 : R j ^ (k + 1) * |aq j - aq (j + 1)| ≤ C27 * (F j + κ * F (j + 1)) :=
      (mul_le_mul_of_nonneg_left habs (pow_nonneg (hR j).le _)).trans
        (hsingle.trans (h2.trans (mul_le_mul_of_nonneg_left (hdiff j) hC27)))
    have h4 := mul_le_mul_of_nonneg_left h3 (hwR (-((k : ℝ) + 1)) j)
    rw [← mul_assoc, hRk1, one_mul] at h4
    have eA : R j ^ (-((k : ℝ) + 1)) = θ ^ (-((k : ℝ) + 1)) * R (j + 1) ^ (-((k : ℝ) + 1)) := by
      rw [← hsucc j, Real.mul_rpow hθ0.le (hR _).le]
    have e3 : R j ^ (-((k : ℝ) + 1)) * (C27 * (F j + κ * F (j + 1))) =
        C27 * (Φ j + κ * θ ^ (-((k : ℝ) + 1)) * Φ (j + 1)) := by
      simp only [hΦ]; rw [eA]; ring
    rw [e3] at h4
    have h5 : C27 * (Φ j + κ * θ ^ (-((k : ℝ) + 1)) * Φ (j + 1)) ≤ C * (Φ j + Φ (j + 1)) := by
      rw [hC]
      have hx := mul_nonneg hκ0 hθn
      have := mul_nonneg hx (hΦ0 j)
      have := hΦ0 (j + 1)
      have h6 : Φ j + κ * θ ^ (-((k : ℝ) + 1)) * Φ (j + 1) ≤
          (1 + κ * θ ^ (-((k : ℝ) + 1))) * (Φ j + Φ (j + 1)) := by linarith
      calc _ ≤ C27 * ((1 + κ * θ ^ (-((k : ℝ) + 1))) * (Φ j + Φ (j + 1))) :=
            mul_le_mul_of_nonneg_left h6 hC27
        _ = _ := by ring
    exact h4.trans h5
  exact hinc

/-- **(3.54) along the radii, and (3.58)**: along `r_j = r₀ θ^{-j}`, `u ∈ A_k` (`hu2`) gives a bound
`r_j^{-(k+1)} ‖u‖_{L̲²(E_{r_j})} ≤ B₀`, hence by (3.25) (`h27`) the bound
`‖(π_h - π_{h-1}) p_j‖_{L̲²(E_{r_j})} ≤ 2 C B₀ r_j^{k+1}` of the homogeneous parts of the minimizers
`p_j` of `E_{k+1}(r_j)`, and (3.58): `|∇^{k+1} p_j| → 0`. -/
theorem steps_354_358 (hE : Family347 E D) {A : Mat d} {θ r₀ C27 : ℝ} {k : ℕ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hr₀ : 0 < r₀) (hC27 : 0 ≤ C27)
    (h27 : ∀ Q : MvPolynomial (Fin d) ℝ, Q.totalDegree ≤ k + 1 → ∀ r : ℝ, 0 < r →
      ∑ m ∈ Finset.range (k + 1 + 1), scalarRms volume (E r)
          (fun x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent m Q)) ≤
        C27 * scalarRms volume (E r) (fun x => MvPolynomial.eval x Q))
    {u : Vec d → ℝ}
    (hmemu : ∀ R : ℝ, 0 < R → MemLp u 2 (volume.restrict (E R)))
    (hu2 : Tendsto (fun r : ℝ => (r ^ (k + 1))⁻¹ * scalarRms volume (E r) u) atTop (𝓝 0))
    {P : ℕ → MvPolynomial (Fin d) ℝ} (hPdeg : ∀ j, (P j).totalDegree ≤ k + 1)
    (hPmin : ∀ j, scalarRms volume (E (r₀ / θ ^ j))
      (fun x => u x - MvPolynomial.eval x (P j)) = familyFlatness A (k + 1) E u (r₀ / θ ^ j)) :
    ∃ B0 : ℝ, 0 ≤ B0 ∧
      (∀ j, (r₀ / θ ^ j) ^ (-((k : ℝ) + 1)) * scalarRms volume (E (r₀ / θ ^ j)) u ≤ B0) ∧
      Tendsto (fun j => scalarRms volume (E 1)
        (fun x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent (k + 1) (P j))))
          atTop (𝓝 0) ∧
      ∀ h j, scalarRms volume (E (r₀ / θ ^ j))
        (fun x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent h (P j))) ≤
          2 * C27 * B0 * (r₀ / θ ^ j) ^ ((k : ℝ) + 1) := by
  set R : ℕ → ℝ := fun j => r₀ / θ ^ j with hRdef
  have hR : ∀ j, 0 < R j := fun j => div_pos hr₀ (pow_pos hθ0 j)
  have hRtend : Tendsto R atTop atTop := by
    have h := (tendsto_pow_atTop_atTop_of_one_lt ((one_lt_inv₀ hθ0).2 hθ1)).const_mul_atTop hr₀
    refine h.congr fun j => ?_
    simp only [hRdef]; rw [inv_pow, div_eq_mul_inv]
  have hmemu : ∀ j, MemLp u 2 (volume.restrict (E (R j))) := fun j =>
    hmemu _ (hR j)
  -- the quantities
  set F : ℕ → ℝ := fun j => familyFlatness A (k + 1) E u (R j) with hF
  set U : ℕ → ℝ := fun j => scalarRms volume (E (R j)) u with hU
  set nP : ℕ → ℝ := fun j => scalarRms volume (E (R j)) (fun x => MvPolynomial.eval x (P j))
    with hnP
  set aq : ℕ → ℝ := fun j => scalarRms volume (E 1)
    (fun x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent (k + 1) (P j))) with haq
  have hF0 : ∀ j, 0 ≤ F j := fun j => familyFlatness_nonneg _ _ _ _ _
  have hFU : ∀ j, F j ≤ U j := fun j => by
    have := familyFlatness_le (A := A) (m := k + 1) E u (R j) (zero_mem_harmonicPolys A (k + 1))
    simpa using this
  have hnPU : ∀ j, nP j ≤ U j + F j := fun j => by
    have h := scalarRms_le_add_of_sub (hmemu j) (hE.memLp (P j) (R j))
    simp only [hF, hnP, hU] at h ⊢
    rw [← hPmin j]; exact h
  have hwR : ∀ (s : ℝ) j, 0 ≤ R j ^ s := fun s j => Real.rpow_nonneg (hR j).le s
  -- (3.54) along the radii, and the bound `B₀`
  have hUlim : Tendsto (fun j => R j ^ (-((k : ℝ) + 1)) * U j) atTop (𝓝 0) := by
    refine (hu2.comp hRtend).congr fun j => ?_
    simp only [Function.comp_apply, hU]
    rw [Real.rpow_neg (hR j).le, show ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  obtain ⟨B0, hB0⟩ := hUlim.bddAbove_range
  have hB0j : ∀ j, R j ^ (-((k : ℝ) + 1)) * U j ≤ B0 := fun j => hB0 ⟨j, rfl⟩
  have hnP2 : ∀ j, R j ^ (-((k : ℝ) + 1)) * nP j ≤ 2 * (R j ^ (-((k : ℝ) + 1)) * U j) := fun j => by
    have h1 := mul_le_mul_of_nonneg_left (hnPU j) (hwR (-((k : ℝ) + 1)) j)
    have h2 := mul_le_mul_of_nonneg_left (hFU j) (hwR (-((k : ℝ) + 1)) j)
    rw [mul_add] at h1
    linarith
  -- the part of degree `k + 1`, by (3.25)
  have htopR : ∀ j, scalarRms volume (E (R j))
      (fun x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent (k + 1) (P j))) =
        R j ^ (k + 1) * aq j := fun j => hE.hom (k + 1) _ _ (hR j)
  have h25 : ∀ j, ∀ h ∈ Finset.range (k + 1 + 1), scalarRms volume (E (R j))
      (fun x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent h (P j))) ≤ C27 * nP j :=
    fun j h hh => (Finset.single_le_sum (f := fun m => scalarRms volume (E (R j))
      (fun x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent m (P j))))
      (fun i _ => scalarRms_nonneg _ _) hh).trans (h27 (P j) (hPdeg j) _ (hR j))
  have hRk1 : ∀ j, R j ^ (-((k : ℝ) + 1)) * R j ^ (k + 1) = 1 := fun j => by
    rw [← Real.rpow_natCast, ← Real.rpow_add (hR j)]; push_cast; simp
  have haqle : ∀ j, aq j ≤ C27 * (R j ^ (-((k : ℝ) + 1)) * nP j) := fun j => by
    have h := h25 j (k + 1) (by simp)
    rw [htopR] at h
    have := mul_le_mul_of_nonneg_left h (hwR (-((k : ℝ) + 1)) j)
    rw [← mul_assoc, hRk1, one_mul] at this
    linarith
  have haq0 : ∀ j, 0 ≤ aq j := fun j => scalarRms_nonneg _ _
  -- (3.58)
  have h358 : Tendsto aq atTop (𝓝 0) := by
    have hup : ∀ j, aq j ≤ 2 * C27 * (R j ^ (-((k : ℝ) + 1)) * U j) := fun j => by
      have h1 := haqle j
      have h4 := mul_le_mul_of_nonneg_left (hnP2 j) hC27
      linarith
    have hlim : Tendsto (fun j => 2 * C27 * (R j ^ (-((k : ℝ) + 1)) * U j)) atTop (𝓝 0) := by
      simpa using hUlim.const_mul (2 * C27)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim haq0 hup
  have hB00 : 0 ≤ B0 := (mul_nonneg (hwR _ 0) (scalarRms_nonneg _ _)).trans (hB0j 0)
  have hUB : ∀ j, U j ≤ R j ^ ((k : ℝ) + 1) * B0 := fun j => by
    have h := hB0j j
    rwa [Real.rpow_neg (hR j).le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos (hR j) _)] at h
  have hxB : ∀ h j, scalarRms volume (E (r₀ / θ ^ j))
      (fun x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent h (P j))) ≤
        2 * C27 * B0 * (r₀ / θ ^ j) ^ ((k : ℝ) + 1) := by
    intro h j
    by_cases hh : h < k + 1 + 1
    · have h1 := h25 j h (Finset.mem_range.2 hh)
      have h2 : nP j ≤ 2 * (R j ^ ((k : ℝ) + 1) * B0) := by
        linarith [hnPU j, hFU j, hUB j]
      have h3 := mul_le_mul_of_nonneg_left h2 hC27
      change _ ≤ 2 * C27 * B0 * R j ^ ((k : ℝ) + 1)
      linarith
    · rw [MvPolynomial.homogeneousComponent_eq_zero _ _ (by have := hPdeg j; omega)]
      have e : (fun x => MvPolynomial.eval x (0 : MvPolynomial (Fin d) ℝ)) = fun _ => (0 : ℝ) :=
        funext fun x => map_zero _
      rw [e]
      have : scalarRms volume (E (r₀ / θ ^ j)) (fun _ => (0 : ℝ)) = 0 := by
        unfold scalarRms; simp
      rw [this]
      exact mul_nonneg (by positivity) (hwR _ j)
  exact ⟨B0, hB00, hB0j, h358, hxB⟩

/-- **(3.61), first inequality** (as `step_361`): for a minimizer `p` of `E_{k+1}(r)` of degree
`≤ k + 1`, `‖u - π_k p‖_{L̲²(E_r)} ≤ ‖u - p‖_{L̲²(E_r)} + r^{k+1} |∇^{k+1} p|`, the last
factor measured by `‖·‖_{L̲²(E_1)}` of the homogeneous part of degree `k + 1`. -/
theorem step_361 (hE : Family347 E D) {A : Mat d} {k : ℕ} {u : Vec d → ℝ}
    {Q : MvPolynomial (Fin d) ℝ} {r : ℝ}
    (hu : MemLp u 2 (volume.restrict (E r))) (hQ : Q.totalDegree ≤ k + 1)
    (hQmin : scalarRms volume (E r) (fun x => u x - MvPolynomial.eval x Q) =
      familyFlatness A (k + 1) E u r) (hr : 0 < r) :
    scalarRms volume (E r) (fun x => u x - MvPolynomial.eval x (truncPoly k Q)) ≤
      familyFlatness A (k + 1) E u r + r ^ (k + 1) * scalarRms volume (E 1)
        (fun x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent (k + 1) Q)) := by
  have e : (fun x => u x - MvPolynomial.eval x (truncPoly k Q)) = fun x =>
      (u x - MvPolynomial.eval x Q) +
        MvPolynomial.eval x (MvPolynomial.homogeneousComponent (k + 1) Q) :=
    funext fun x => by rw [eval_eq_truncPoly_add hQ x]; ring
  have h := scalarRms_add_le (U := E r)
    (f := fun x => u x - MvPolynomial.eval x Q)
    (g := fun x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent (k + 1) Q))
    (hu.sub (hE.memLp Q r))
    (hE.memLp (MvPolynomial.homogeneousComponent (k + 1) Q) r)
  rw [hE.hom (k + 1) _ _ hr, hQmin, ← e] at h
  exact h

/-- **(3.63)–(3.64)** (as `step_363_364`): along `r_j = r₀ θ^{-j}`, with
`x_h(j) = ‖(π_h - π_{h-1}) p_j‖_{L̲²(E_{r_j})} ≤ B r_j^{k+1}` and
`b_j = r_j^{-(k+1+δ)} ‖π_k p_j‖_{L̲²(E_{r_j})}` summable,
`r_m C₁ Σ_{j ≥ m} b_j ≤ C₁ r_m^{-(k+δ)} Σ_{h ≤ k} Σ_{i ≥ 0} θ^{(k+1+δ)i} x_h(m+i)`. -/
theorem step_363_364 (hE : Family347 E D) {θ δ r₀ C1 B : ℝ} {k : ℕ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hδ0 : 0 < δ) (hr₀ : 0 < r₀) (hC10 : 0 ≤ C1) {P : ℕ → MvPolynomial (Fin d) ℝ}
    (hxB : ∀ h j, scalarRms volume (E (r₀ / θ ^ j))
      (fun x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent h (P j))) ≤
        B * (r₀ / θ ^ j) ^ ((k : ℝ) + 1))
    (hsb' : Summable fun j => (r₀ / θ ^ j) ^ (-((k : ℝ) + 1 + δ)) *
      scalarRms volume (E (r₀ / θ ^ j)) (fun x => MvPolynomial.eval x (truncPoly k (P j))))
    (m : ℕ) :
    r₀ / θ ^ m * (C1 * ∑' j, (r₀ / θ ^ (m + j)) ^ (-((k : ℝ) + 1 + δ)) *
      scalarRms volume (E (r₀ / θ ^ (m + j)))
        (fun x => MvPolynomial.eval x (truncPoly k (P (m + j))))) ≤
      C1 * (r₀ / θ ^ m) ^ (-((k : ℝ) + δ)) * ∑ h ∈ Finset.range (k + 1), ∑' i,
        (θ ^ ((k : ℝ) + 1 + δ)) ^ i * scalarRms volume (E (r₀ / θ ^ (m + i)))
          (fun x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent h (P (m + i)))) := by
  set R : ℕ → ℝ := fun j => r₀ / θ ^ j with hRdef
  have hR : ∀ j, 0 < R j := fun j => div_pos hr₀ (pow_pos hθ0 j)
  have hRadd : ∀ m i, R (m + i) = R m / θ ^ i := fun m i => by
    simp only [hRdef]; rw [pow_add, div_div]
  have hRs : ∀ (s : ℝ) m i, R (m + i) ^ s = R m ^ s * (θ ^ (-s)) ^ i := fun s m i => by
    rw [hRadd]; exact radius_rpow hθ0 (hR m) s i
  have hwR : ∀ (s : ℝ) j, 0 ≤ R j ^ s := fun s j => Real.rpow_nonneg (hR j).le s
  set τ := θ ^ δ with hτ
  have hτ0 : 0 < τ := Real.rpow_pos_of_pos hθ0 _
  have hτ1 : τ < 1 := Real.rpow_lt_one hθ0.le hθ1 hδ0
  set nT : ℕ → ℝ := fun j => scalarRms volume (E (R j))
    (fun x => MvPolynomial.eval x (truncPoly k (P j))) with hnT
  set b : ℕ → ℝ := fun j => R j ^ (-((k : ℝ) + 1 + δ)) * nT j with hb
  have hsb : Summable b := hsb'
  -- (3.63): `Σ_{j ≥ m} b_j ≤ r_m^{-(k+1+δ)} Σ_h Σ_i θ^{(k+1+δ)i} ‖(π_h - π_{h-1}) p_{m+i}‖`
  set γ := θ ^ ((k : ℝ) + 1 + δ) with hγ
  have hγ0 : 0 ≤ γ := Real.rpow_nonneg hθ0.le _
  set x : ℕ → ℕ → ℝ := fun h j => scalarRms volume (E (r₀ / θ ^ j))
    (fun x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent h (P j))) with hx
  have hx0 : ∀ h j, 0 ≤ x h j := fun h j => scalarRms_nonneg _ _
  have hγθ : ∀ i : ℕ, γ ^ i * (θ ^ (-((k : ℝ) + 1))) ^ i = τ ^ i := fun i => by
    rw [← mul_pow, hγ, ← Real.rpow_add hθ0]; congr 2; ring
  have hxs : ∀ h, Summable fun i => γ ^ i * x h (m + i) := fun h => by
    refine Summable.of_nonneg_of_le (fun i => mul_nonneg (pow_nonneg hγ0 i) (hx0 _ _))
      (fun i => mul_le_mul_of_nonneg_left (hxB h (m + i)) (pow_nonneg hγ0 i))
      (((summable_geometric_of_lt_one hτ0.le hτ1).mul_left
        (B * R m ^ ((k : ℝ) + 1))).congr fun i => ?_)
    change _ = γ ^ i * (B * R (m + i) ^ ((k : ℝ) + 1))
    rw [hRs, ← hγθ]; ring
  have hbm : ∀ i, b (m + i) ≤ R m ^ (-((k : ℝ) + 1 + δ)) *
      ∑ h ∈ Finset.range (k + 1), γ ^ i * x h (m + i) := fun i => by
    have h1 := scalarRms_truncPoly_le_sum hE k (P (m + i)) (R (m + i))
    have e : R (m + i) ^ (-((k : ℝ) + 1 + δ)) = R m ^ (-((k : ℝ) + 1 + δ)) * γ ^ i := by
      rw [hRs, neg_neg]
    simp only [hb]
    rw [e, ← Finset.mul_sum, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (pow_nonneg hγ0 i))
      (hwR _ m)
  have hsum : ∑' j, b (m + j) ≤ R m ^ (-((k : ℝ) + 1 + δ)) *
      ∑ h ∈ Finset.range (k + 1), ∑' i, γ ^ i * x h (m + i) := by
    rw [← Summable.tsum_finsetSum fun h _ => hxs h, ← tsum_mul_left]
    refine Summable.tsum_le_tsum hbm
      (((summable_nat_add_iff m).2 hsb).congr fun j => by rw [add_comm])
      (Summable.mul_left _ (summable_sum fun h _ => hxs h))
  -- (3.64)
  have hfin : R m * (C1 * ∑' j, b (m + j)) ≤ C1 * R m ^ (-((k : ℝ) + δ)) *
      ∑ h ∈ Finset.range (k + 1), ∑' i, γ ^ i * x h (m + i) := by
    have e : R m ^ (-((k : ℝ) + δ)) = R m * R m ^ (-((k : ℝ) + 1 + δ)) := by
      rw [show -((k : ℝ) + δ) = 1 + -((k : ℝ) + 1 + δ) by ring, Real.rpow_add (hR m),
        Real.rpow_one]
    rw [e]
    have := mul_le_mul_of_nonneg_left hsum (mul_nonneg (hR m).le hC10)
    linarith
  exact hfin

/-- The data term in (3.64): along `r_j = r₀ θ^{-j}`, `r_j^{-(1+δ)} ⩽ r₀^{-1} r_j^{-δ}`, and the
geometric sum `r_m C₁ Σ_{j ⩾ 0} r_{m+j}^{-(1+δ)} = C₁ (1 − θ^{1+δ})^{-1} r_m^{-δ}`. -/
theorem data_term_sum {θ δ r₀ C1 : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hδ0 : 0 < δ) (hr₀ : 0 < r₀) :
    (∀ j : ℕ, (r₀ / θ ^ j) ^ (-(1 + δ)) ≤ (r₀ / θ ^ j) ^ (-δ) * r₀⁻¹) ∧
    ∀ m : ℕ, r₀ / θ ^ m * (C1 * ∑' j, (r₀ / θ ^ (m + j)) ^ (-(1 + δ))) =
      C1 / (1 - θ ^ (1 + δ)) * (r₀ / θ ^ m) ^ (-δ) := by
  have hR : ∀ j, 0 < r₀ / θ ^ j := fun j => div_pos hr₀ (pow_pos hθ0 j)
  refine ⟨fun j => ?_, fun m => ?_⟩
  · have hRr : r₀ ≤ r₀ / θ ^ j := by
      rw [le_div_iff₀ (pow_pos hθ0 j)]
      have : θ ^ j ≤ 1 := pow_le_one₀ hθ0.le hθ1.le
      nlinarith
    rw [show -(1 + δ) = -δ + -1 by ring, Real.rpow_add (hR j), Real.rpow_neg_one]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hr₀ hRr) (Real.rpow_nonneg (hR j).le _)
  have hρ0 : 0 < θ ^ (1 + δ) := Real.rpow_pos_of_pos hθ0 _
  have hρ1 : θ ^ (1 + δ) < 1 := Real.rpow_lt_one hθ0.le hθ1 (by linarith)
  have e : ∀ j, (r₀ / θ ^ (m + j)) ^ (-(1 + δ)) =
      (r₀ / θ ^ m) ^ (-(1 + δ)) * (θ ^ (1 + δ)) ^ j := fun j => by
    have h := radius_rpow hθ0 (hR m) (-(1 + δ)) j
    rw [neg_neg] at h
    rw [pow_add, ← div_div]
    exact h
  rw [tsum_congr e, tsum_mul_left, tsum_geometric_of_lt_one hρ0.le hρ1,
    show -(1 + δ) = -δ + -1 by ring, Real.rpow_add (hR m), Real.rpow_neg_one]
  have hRm := (hR m).ne'
  have hρ := (sub_pos.2 hρ1).ne'
  field_simp

/-- **Steps 1–2 of the proof of (3.47), and (3.61), (3.63), (3.64)**, on the family, with the data
term of (3.146) (as `steps_12_347`). Along `r_j = r₀ θ^{-j}`, with `p_j = P_j` the minimizers in
`E_{k+1}(r_j)`: (3.56) with the extra term `c r_{j+1}^{-(1+δ)}` (`step_356`); (3.57)–(3.60) by
`iteration_356_360`, with `a_j = r_j^{-(k+1+δ)} ‖p_j‖ + r_j^{-(1+δ)}`,
`b_j = r_j^{-(k+1+δ)} ‖π_k p_j‖ + r_j^{-(1+δ)}`, (3.58) from `u ∈ A_k` (`hu2`, (3.54)) and the
smallness (3.59) (`8cC Σ_j r_j^{-δ} ≤ 1`) (`step_2_increment`, `steps_354_358`). Then (3.61)
`Ẽ_k(r_m) ≤ r_m E_{k+1}(r_m) + r_m |∇^{k+1} p_m| ≤ C₁ r_m Σ_{j ≥ m} b_j` (`step_361`), and by (3.63)
(`step_363_364`) and the geometric sum of `r_j^{-(1+δ)}`, (3.64) with the extra term:
`Ẽ_k(r_m) ≤ C₁ r_m^{-(k+δ)} ω(m) + C₁ (1 − θ^{1+δ})^{-1} r_m^{-δ}`.
Filled gap (G9: the data term of (3.146), module docstring). -/
theorem steps_12_347 (hE : Family347 E D) {A : Mat d} {θ C₅ C₆ δ X r₀ C27 c C C1 : ℝ}
    {k : ℕ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hC₅ : 0 ≤ C₅) (hC₆ : 0 ≤ C₆) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) (hX1 : 1 ≤ X) (hXr : X ≤ r₀) (hC27 : 0 ≤ C27)
    (h27 : ∀ Q : MvPolynomial (Fin d) ℝ, Q.totalDegree ≤ k + 1 → ∀ r : ℝ, 0 < r →
      ∑ m ∈ Finset.range (k + 1 + 1), scalarRms volume (E r)
          (fun x => eval x (homogeneousComponent m Q)) ≤
        C27 * scalarRms volume (E r) (fun x => eval x Q))
    (hc : c = (C₅ + C₆) * θ ^ (-((k : ℝ) + 1)))
    (hC : C = C27 * (1 + (θ⁻¹) ^ D * θ ^ (-((k : ℝ) + 1))))
    (hC1 : C1 = 4 * c + 8 * c * C)
    (hS1 : c * r₀ ^ (-δ) ≤ 1 / 4) (hS2 : 8 * c * C * (r₀ ^ (-δ) / (1 - θ ^ δ)) ≤ 1)
    {u : Vec d → ℝ}
    (H50 : ∀ r : ℝ, X ≤ r → familyFlatness A (k + 1) E u (θ * r) ≤
      1 / 4 * θ ^ (((k + 1 : ℕ) : ℝ) + 1 - δ / 2) * familyFlatness A (k + 1) E u r +
        C₅ * r ^ (-δ) * scalarRms volume (E r) u + C₆ * r ^ ((k : ℝ) - δ))
    (hmemu : ∀ R : ℝ, 0 < R → MemLp u 2 (volume.restrict (E R)))
    (hu2 : Tendsto (fun r : ℝ => (r ^ (k + 1))⁻¹ * scalarRms volume (E r) u) atTop (𝓝 0))
    {P : ℕ → MvPolynomial (Fin d) ℝ} (hPdeg : ∀ j, (P j).totalDegree ≤ k + 1)
    (hPmin : ∀ j, scalarRms volume (E (r₀ / θ ^ j))
      (fun x => u x - eval x (P j)) = familyFlatness A (k + 1) E u (r₀ / θ ^ j)) :
    ∃ B : ℝ, (∀ h j, scalarRms volume (E (r₀ / θ ^ j))
        (fun x => eval x (homogeneousComponent h (P j))) ≤ B * (r₀ / θ ^ j) ^ ((k : ℝ) + 1)) ∧
      ∀ m, (r₀ / θ ^ m) ^ (-(k : ℝ)) * scalarRms volume (E (r₀ / θ ^ m))
        (fun x => u x - eval x (truncPoly k (P m))) ≤
      C1 * (r₀ / θ ^ m) ^ (-((k : ℝ) + δ)) * ∑ h ∈ Finset.range (k + 1), ∑' i,
        (θ ^ ((k : ℝ) + 1 + δ)) ^ i * scalarRms volume (E (r₀ / θ ^ (m + i)))
          (fun x => eval x (homogeneousComponent h (P (m + i)))) +
        C1 / (1 - θ ^ (1 + δ)) * (r₀ / θ ^ m) ^ (-δ) := by
  have hr₀ : 0 < r₀ := by linarith
  set R : ℕ → ℝ := fun j => r₀ / θ ^ j with hRdef
  have hR : ∀ j, 0 < R j := fun j => div_pos hr₀ (pow_pos hθ0 j)
  set τ := θ ^ δ with hτ
  have hτ0 : 0 < τ := Real.rpow_pos_of_pos hθ0 _
  have hτ1 : τ < 1 := Real.rpow_lt_one hθ0.le hθ1 hδ0
  set κ := (θ⁻¹) ^ D with hκ
  have hκ0 : 0 ≤ κ := Real.rpow_nonneg (inv_nonneg.2 hθ0.le) _
  have hθn : 0 ≤ θ ^ (-((k : ℝ) + 1)) := Real.rpow_nonneg hθ0.le _
  have hc0 : 0 ≤ c := by rw [hc]; exact mul_nonneg (by linarith) hθn
  have hC0 : 0 ≤ C := by
    rw [hC]; exact mul_nonneg hC27 (by have := mul_nonneg hκ0 hθn; linarith)
  -- the quantities
  set F : ℕ → ℝ := fun j => familyFlatness A (k + 1) E u (R j) with hF
  set U : ℕ → ℝ := fun j => scalarRms volume (E (R j)) u with hU
  set nP : ℕ → ℝ := fun j => scalarRms volume (E (R j)) (fun x => eval x (P j)) with hnP
  set Φ : ℕ → ℝ := fun j => R j ^ (-((k : ℝ) + 1)) * F j with hΦ
  set aq : ℕ → ℝ := fun j => scalarRms volume (E 1)
    (fun x => eval x (homogeneousComponent (k + 1) (P j))) with haq
  have hF0 : ∀ j, 0 ≤ F j := fun j => familyFlatness_nonneg _ _ _ _ _
  have hFU : ∀ j, F j ≤ U j := fun j => by
    have := familyFlatness_le (A := A) (m := k + 1) E u (R j) (zero_mem_harmonicPolys A (k + 1))
    simpa using this
  have hnPU : ∀ j, nP j ≤ U j + F j := fun j => by
    have h := scalarRms_le_add_of_sub (hmemu _ (hR j)) (hE.memLp (P j) (R j))
    simp only [hF, hnP, hU] at h ⊢
    rw [← hPmin j]; exact h
  have hwR : ∀ (s : ℝ) j, 0 ≤ R j ^ s := fun s j => Real.rpow_nonneg (hR j).le s
  -- (3.54) along the radii, (3.58), and the bound on the homogeneous parts
  obtain ⟨B0, hB00, hB0j', h358', hxB⟩ :=
    steps_354_358 hE hθ0 hθ1 hr₀ hC27 h27 hmemu hu2 hPdeg hPmin
  have hB0j : ∀ j, R j ^ (-((k : ℝ) + 1)) * U j ≤ B0 := hB0j'
  have h358 : Tendsto aq atTop (𝓝 0) := h358'
  have hΦU : ∀ j, Φ j ≤ R j ^ (-((k : ℝ) + 1)) * U j := fun j =>
    mul_le_mul_of_nonneg_left (hFU j) (hwR _ j)
  have hΦ0 : ∀ j, 0 ≤ Φ j := fun j => mul_nonneg (hwR _ j) (hF0 j)
  have hnP2 : ∀ j, R j ^ (-((k : ℝ) + 1)) * nP j ≤ 2 * (R j ^ (-((k : ℝ) + 1)) * U j) :=
    fun j => by
    have h1 := mul_le_mul_of_nonneg_left (hnPU j) (hwR (-((k : ℝ) + 1)) j)
    have h2 := mul_le_mul_of_nonneg_left (hFU j) (hwR (-((k : ℝ) + 1)) j)
    rw [mul_add] at h1
    linarith
  -- the part of degree `k + 1`, by (3.25)
  have htopR : ∀ j, scalarRms volume (E (R j))
      (fun x => eval x (homogeneousComponent (k + 1) (P j))) = R j ^ (k + 1) * aq j :=
    fun j => hE.hom (k + 1) _ _ (hR j)
  have h25 : ∀ j, ∀ h ∈ Finset.range (k + 1 + 1), scalarRms volume (E (R j))
      (fun x => eval x (homogeneousComponent h (P j))) ≤ C27 * nP j :=
    fun j h hh => (Finset.single_le_sum (f := fun m => scalarRms volume (E (R j))
      (fun x => eval x (homogeneousComponent m (P j))))
      (fun i _ => scalarRms_nonneg _ _) hh).trans (h27 (P j) (hPdeg j) _ (hR j))
  have hRk1 : ∀ j, R j ^ (-((k : ℝ) + 1)) * R j ^ (k + 1) = 1 := fun j => by
    rw [← Real.rpow_natCast, ← Real.rpow_add (hR j)]; push_cast; simp
  have haq0 : ∀ j, 0 ≤ aq j := fun j => scalarRms_nonneg _ _
  -- (3.56), with the data term
  set s₁ : ℕ → ℝ := fun j => R j ^ (-(1 + δ)) with hs₁
  have hs₁0 : ∀ j, 0 ≤ s₁ j := fun j => hwR _ j
  set a' : ℕ → ℝ := fun j => R j ^ (-((k : ℝ) + 1 + δ)) * nP j + s₁ j with ha'
  have hRkd : ∀ j, R j ^ (-((k : ℝ) + 1)) * R j ^ (-δ) = R j ^ (-((k : ℝ) + 1 + δ)) := fun j => by
    rw [← Real.rpow_add (hR j)]; congr 1; ring
  have h356 : ∀ j, Φ j ≤ 1 / 2 * Φ (j + 1) + c * a' (j + 1) :=
    step_356 hE hθ0 hθ1 hC₅ hC₆ hδ0 hδ1 hX1 hXr hc hS1 H50 hmemu hPmin
  -- the increments of the parts of degree `k + 1` (Step 2)
  have hinc : ∀ j, |aq j - aq (j + 1)| ≤ C * (Φ j + Φ (j + 1)) :=
    step_2_increment hE hθ0 hθ1 hr₀ hC27 h27 hC hmemu hPdeg hPmin
  -- the data of (3.57)–(3.60)
  have hΦB : ∀ j, Φ j ≤ B0 := fun j => (hΦU j).trans (hB0j j)
  set t : ℕ → ℝ := fun j => R j ^ (-δ) with ht
  have ht0 : ∀ j, 0 ≤ t j := fun j => hwR _ j
  have htj : ∀ j, t j = r₀ ^ (-δ) * τ ^ j := fun j => by
    have h := radius_rpow hθ0 hr₀ (-δ) j
    rw [neg_neg] at h
    exact h
  have hst : Summable t :=
    ((summable_geometric_of_lt_one hτ0.le hτ1).mul_left (r₀ ^ (-δ))).congr fun j => (htj j).symm
  have hT : ∑' j, t j ≤ r₀ ^ (-δ) / (1 - τ) := le_of_eq (by
    rw [tsum_congr htj, tsum_mul_left, tsum_geometric_of_lt_one hτ0.le hτ1]; ring)
  have hnP0 : ∀ j, 0 ≤ nP j := fun j => scalarRms_nonneg _ _
  have ha'0 : ∀ j, 0 ≤ a' j := fun j => add_nonneg (mul_nonneg (hwR _ j) (hnP0 j)) (hs₁0 j)
  obtain ⟨hs₁t', hgeo'⟩ := data_term_sum (C1 := C1) hθ0 hθ1 hδ0 hr₀
  have hs₁t : ∀ j, s₁ j ≤ t j * r₀⁻¹ := hs₁t'
  have ha'le : ∀ j, a' j ≤ t j * (2 * B0 + r₀⁻¹) := fun j => by
    have e : R j ^ (-((k : ℝ) + 1 + δ)) * nP j = t j * (R j ^ (-((k : ℝ) + 1)) * nP j) := by
      simp only [ht]; rw [← hRkd]; ring
    have h1 : t j * (R j ^ (-((k : ℝ) + 1)) * nP j) ≤ t j * (2 * B0) :=
      mul_le_mul_of_nonneg_left ((hnP2 j).trans (by linarith [hB0j j])) (ht0 j)
    have h2 := hs₁t j
    show R j ^ (-((k : ℝ) + 1 + δ)) * nP j + s₁ j ≤ _
    rw [e]
    linarith
  have hsa : Summable a' := Summable.of_nonneg_of_le ha'0 ha'le (hst.mul_right _)
  set nT : ℕ → ℝ := fun j => scalarRms volume (E (R j)) (fun x => eval x (truncPoly k (P j)))
    with hnT
  set b₁ : ℕ → ℝ := fun j => R j ^ (-((k : ℝ) + 1 + δ)) * nT j with hb₁
  set b : ℕ → ℝ := fun j => b₁ j + s₁ j with hb
  have hb₁0 : ∀ j, 0 ≤ b₁ j := fun j => mul_nonneg (hwR _ j) (scalarRms_nonneg _ _)
  have hb0 : ∀ j, 0 ≤ b j := fun j => add_nonneg (hb₁0 j) (hs₁0 j)
  have hsplitP : ∀ j, nP j ≤ nT j + R j ^ (k + 1) * aq j := fun j => by
    have e : (fun x => eval x (P j)) = fun x =>
        eval x (truncPoly k (P j)) + eval x (homogeneousComponent (k + 1) (P j)) :=
      funext fun x => eval_eq_truncPoly_add (hPdeg j) x
    have h := scalarRms_add_le (U := E (R j)) (hE.memLp (truncPoly k (P j)) (R j))
      (hE.memLp (homogeneousComponent (k + 1) (P j)) (R j))
    rw [htopR, ← e] at h
    exact h
  have hRd : ∀ j, R j ^ (-((k : ℝ) + 1 + δ)) * R j ^ (k + 1) = t j := fun j => by
    rw [← hRkd, mul_comm (R j ^ (-((k : ℝ) + 1))), mul_assoc, hRk1, mul_one]
  have hsplit : ∀ j, a' j ≤ b j + t j * aq j := fun j => by
    have h := mul_le_mul_of_nonneg_left (hsplitP j) (hwR (-((k : ℝ) + 1 + δ)) j)
    rw [mul_add, ← mul_assoc, hRd] at h
    simp only [ha', hb, hb₁]
    linarith
  have hnTle : ∀ j, nT j ≤ ((k : ℝ) + 1) * C27 * nP j := fun j =>
    (scalarRms_truncPoly_le_sum hE k (P j) (R j)).trans
      ((Finset.sum_le_sum fun h hh => h25 j h (by
        have := Finset.mem_range.1 hh; exact Finset.mem_range.2 (by omega))).trans
      (le_of_eq (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring)))
  have hb₁le : ∀ j, b₁ j ≤ ((k : ℝ) + 1) * C27 * a' j := fun j => by
    have h := mul_le_mul_of_nonneg_left (hnTle j) (hwR (-((k : ℝ) + 1 + δ)) j)
    have h2 : 0 ≤ ((k : ℝ) + 1) * C27 * s₁ j := mul_nonneg (by positivity) (hs₁0 j)
    simp only [ha', hb₁]
    nlinarith
  have hsb₁ : Summable b₁ := Summable.of_nonneg_of_le hb₁0 hb₁le (hsa.mul_left _)
  have hss₁ : Summable s₁ := Summable.of_nonneg_of_le hs₁0 hs₁t (hst.mul_right _)
  have hsb : Summable b := hsb₁.add hss₁
  have h359 : 4 * c * C * (r₀ ^ (-δ) / (1 - τ)) ≤ 1 / 2 := by linarith
  have key := fun m => iteration_356_360 (E := Φ) (a := a') (b := b) (aq := aq) (t := t)
    hΦ0 hΦB ha'0 hb0 haq0 ht0 hc0 hC0 hsa hsb hst hT h356 hsplit hinc h358 h359 m
  refine ⟨2 * C27 * B0, hxB, fun m => ?_⟩
  obtain ⟨hsE, haqm, hEm⟩ := key m
  -- (3.61): `Ẽ_k(r_m) ≤ r_m E_{k+1}(r_m) + r_m |∇^{k+1} p_m| ≤ C₁ r_m Σ_{j ≥ m} b_j`
  have hEt1 : scalarRms volume (E (R m))
      (fun x => u x - eval x (truncPoly k (P m))) ≤ F m + R m ^ (k + 1) * aq m :=
    step_361 hE (hmemu _ (hR m)) (hPdeg m) (hPmin m) (hR m)
  have hRk : R m ^ (-(k : ℝ)) = R m * R m ^ (-((k : ℝ) + 1)) := by
    rw [show -(k : ℝ) = 1 + -((k : ℝ) + 1) by ring, Real.rpow_add (hR m), Real.rpow_one]
  have hEm1 : Φ m ≤ ∑' j, Φ (m + j) := by
    have hsEm : Summable fun j => Φ (m + j) :=
      ((summable_nat_add_iff m).2 hsE).congr fun j => by rw [add_comm]
    have h := hsEm.le_tsum 0 (fun j _ => hΦ0 _)
    rwa [add_zero] at h
  have hEt2 : R m ^ (-(k : ℝ)) * scalarRms volume (E (R m))
      (fun x => u x - eval x (truncPoly k (P m))) ≤ R m * (C1 * ∑' j, b (m + j)) := by
    have h := mul_le_mul_of_nonneg_left hEt1 (hwR (-(k : ℝ)) m)
    have e : R m ^ (-(k : ℝ)) * (F m + R m ^ (k + 1) * aq m) = R m * (Φ m + aq m) := by
      rw [hRk]; simp only [hΦ]
      rw [show R m * R m ^ (-((k : ℝ) + 1)) * (F m + R m ^ (k + 1) * aq m) =
        R m * (R m ^ (-((k : ℝ) + 1)) * F m + (R m ^ (-((k : ℝ) + 1)) * R m ^ (k + 1)) * aq m)
        by ring, hRk1, one_mul]
    rw [e] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (hR m).le)
    rw [hC1]
    linarith
  -- (3.63)–(3.64), and the geometric sum of the data term
  have hC10 : 0 ≤ C1 := by rw [hC1]; positivity
  have hsm : ∀ f : ℕ → ℝ, Summable f → Summable fun j => f (m + j) := fun f hf =>
    ((summable_nat_add_iff m).2 hf).congr fun j => by rw [add_comm]
  have hsum : ∑' j, b (m + j) = ∑' j, b₁ (m + j) + ∑' j, s₁ (m + j) :=
    (hsm b₁ hsb₁).tsum_add (hsm s₁ hss₁)
  have hgeo : R m * (C1 * ∑' j, s₁ (m + j)) = C1 / (1 - θ ^ (1 + δ)) * R m ^ (-δ) := hgeo' m
  have h63 := step_363_364 hE hθ0 hθ1 hδ0 hr₀ hC10 hxB hsb₁ m
  rw [hsum, mul_add, mul_add, hgeo] at hEt2
  exact hEt2.trans (add_le_add h63 le_rfl)

end HalfSpace347

end QSH
