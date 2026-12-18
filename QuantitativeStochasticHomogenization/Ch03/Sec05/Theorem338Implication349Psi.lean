import QuantitativeStochasticHomogenization.Ch03.Sec05.Theorem338Implication349Replacement

/-!
# Theorem 3.38, (iii)_k with boundary data: `(iii')_{k+1}` with the data

Armstrong–Kuusi–Mourrat, proof of Theorem 3.38 (Exercise 3.39, p. 117), the step (3.49) of
the proof of Theorem 3.8 (pp. 93–94) on the half balls `E_r = B_r ∩ H_e`, with boundary data:
`exists_psi_data`, the zero-data `(iii')_{k+1}` applied to `v = u − φ_q − z`, with `φ_q` the
`(ii)_k` corrector of the polynomial `q` (`exists_tracePoly_control`) and `z` the replacement
(`exists_fieldReplacement`).

Filled gap: Theorem 3.38 is left as Exercise 3.39
(p. 117); its template, (3.49) (pp. 93–94), has no boundary data. On H_e, (iii)_k with
data g ∈ C^{k,γ} (k ⩾ 1) is reduced to zero data as follows:
- subtract φ_q, where q ∈ Ā_k has trace T_k g and
  ‖q‖_{L̲²(E_R)} ⩽ C(‖u‖_{L̲²(E_R)} + R^{k+γ}[∇^k g]) (Lemma 3.31 at scale R and the trace bound of
  E-3.35-q);
- replace by the a-harmonic v with zero trace on E_R, whose error is bounded at every r ∈ [X, R]
  by C R^{k+γ}[∇^k g], using the step of (3.146)⁰ at degree 0 with the data (g − T_k g)∘π_e;
- apply the zero-data (iii')_{k+1};
- run (3.49) as printed, (3.75) with the data term. The top part of q_ψ vanishes on ∂H_e by the
  Step 4 trace lemma.
A single replacement controls the error only in L̲²(E_R): the factor (r/s)^{d/2} of (3.144) is not
in (3.149).
-/

open MeasureTheory Filter Set Topology MvPolynomial

noncomputable section

namespace QSH

namespace HalfSpace349

open HalfSpace335 HalfSpace346 HalfSpace348 HalfSpace350

variable {n : ℕ}

/-! ## `(iii')_{k+1}` with the data -/

/-- The arithmetic of the last step of `exists_psi_data`. -/
private lemma arith_psi {C₂ C₃ C₁ cz CF ρ U B S₁ S₂ X : ℝ} (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (hC₁ : 0 ≤ C₁) (hcz : 0 ≤ cz) (hCF : 0 ≤ CF) (hρ : 0 ≤ ρ) (hU : 0 ≤ U) (hB : 0 ≤ B)
    (hX : X ≤ S₁ + S₂) (h1 : S₁ ≤ C₃ * ρ * ((1 + C₂) * (1 + C₁ + cz) * (U + B)))
    (h2 : S₂ ≤ CF * (cz + 1) * B) :
    X ≤ (1 + C₂) * (1 + C₃) * (1 + C₁ + cz + CF * (cz + 1)) * (ρ * (U + B) + B) := by
  have hK1 : 1 + C₁ + cz ≤ 1 + C₁ + cz + CF * (cz + 1) := by
    have : 0 ≤ CF * (cz + 1) := by positivity
    linarith
  have hK2 : CF * (cz + 1) ≤ 1 + C₁ + cz + CF * (cz + 1) := by linarith
  have hD1 : C₃ * (1 + C₂) ≤ (1 + C₂) * (1 + C₃) := by nlinarith
  have hD2 : 1 ≤ (1 + C₂) * (1 + C₃) := by nlinarith
  have ha : C₃ * ρ * ((1 + C₂) * (1 + C₁ + cz) * (U + B)) ≤
      (1 + C₂) * (1 + C₃) * (1 + C₁ + cz + CF * (cz + 1)) * (ρ * (U + B)) :=
    calc C₃ * ρ * ((1 + C₂) * (1 + C₁ + cz) * (U + B))
        = C₃ * (1 + C₂) * (1 + C₁ + cz) * (ρ * (U + B)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul hD1 hK1 (by positivity) (by positivity)) (by positivity)
  have hb : CF * (cz + 1) * B ≤
      (1 + C₂) * (1 + C₃) * (1 + C₁ + cz + CF * (cz + 1)) * B :=
    mul_le_mul_of_nonneg_right (hK2.trans (le_mul_of_one_le_left (by positivity) hD2)) hB
  rw [mul_add]
  linarith

/-- **`(3.74)` with the data term** (filled gap). Above `r₀ ⩾ X_A ∨ H₃`, with `(ii)_k` in the
form `HalfStatementII` (constant `C₂`, exponent `δ`) and the zero-data `(iii')_{k+1}` (constant `C₃`, exponent
`η`), every `a`-harmonic `u ∈ H¹(E_R)` with `u = g` on `B_R ∩ ∂H_e`, `R ⩾ r₀`, has some
`ψ ∈ A_{k+1}(H_e)` whose trace is a polynomial of degree at most `k` (`T_k g` on `∂H_e`) with
`‖u − ψ‖_{L̲²(E_r)} ⩽ (1 + C₂)(1 + C₃) C₀ ((r/R)^η (‖u‖_{L̲²(E_R)} + R^{k+γ} H) + R^{k+γ} H)`
for `r ∈ [r₀, R]`. Proof: `p_R` (`exists_tracePoly_control`), `φ_q` from `(ii)_k`, `z`
(`exists_fieldReplacement`), `v = u − φ_q − z` with zero trace, `φ` from `(iii')_{k+1}` for `v`,
`ψ = φ_q + φ`, and `u − ψ = (v − φ) + z` with `scalarRms_le_of_ext_trace` for `z`. -/
theorem exists_psi_data (hd : 2 ≤ n + 1) {Λ : ℝ} (hΛ : 1 ≤ Λ) (k : ℕ) (hk : 1 ≤ k) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ Ca α s : ℝ, 0 ≤ Ca → 0 < α * (((n + 1 : ℕ) : ℝ) - s) →
    ∃ H₃ : ℝ, 1 ≤ H₃ ∧
    ∀ P : Measure (CoefficientField (n + 1) Λ), HomogenizedMatrixBounds (homogenizedMatrix P) Λ →
    ∀ e : Vec (n + 1), euclideanNorm e = 1 → ∀ (Xa : ℝ) (a : CoefficientField (n + 1) Λ),
      HalfSpaceApprox P e α s Ca Xa a →
    ∀ r₀ δ C₂ C₃ η : ℝ, Xa ≤ r₀ → H₃ ≤ r₀ → 0 ≤ δ → 0 ≤ C₂ → 0 ≤ C₃ →
    (∀ p ∈ harmonicPolys (homogenizedMatrix P) k, ∃ φ ∈ halfSpaceGrowthSpace a e k,
      (∀ R' : ℝ, 0 < R' → IsSolutionHalfBall a e R' p φ) ∧ ∀ R' : ℝ, r₀ ≤ R' →
        scalarRms volume (ball 0 R' ∩ halfSpace e) (fun x => φ x - p x) ≤
          C₂ * R' ^ (-δ) * scalarRms volume (ball 0 R' ∩ halfSpace e) p) →
    (∀ R' : ℝ, r₀ ≤ R' → ∀ w, IsSolutionHalfBall a e R' (fun _ => 0) w →
      ∃ φ ∈ halfSpaceGrowthSpace a e (k + 1),
        (∀ R'' : ℝ, 0 < R'' → IsSolutionHalfBall a e R'' (fun _ => 0) φ) ∧
        ∀ r : ℝ, r₀ ≤ r → r ≤ R' →
          scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => w x - φ x) ≤
            C₃ * (r / R') ^ η * scalarRms volume (ball 0 R' ∩ halfSpace e) w) →
    ∀ γ : ℝ, 0 < γ → ∀ R : ℝ, r₀ ≤ R → ∀ g : Vec (n + 1) → ℝ, ContDiff ℝ k g →
    ∀ H : ℝ, 0 ≤ H →
    (∀ x ∈ ball 0 R ∩ frontier (halfSpace e), ∀ y ∈ ball 0 R ∩ frontier (halfSpace e),
      Real.sqrt (∑ ι : Fin k → Fin (n + 1),
        (iteratedFDeriv ℝ k g x (fun l => Pi.single (ι l) 1) -
          iteratedFDeriv ℝ k g y (fun l => Pi.single (ι l) 1)) ^ 2) ≤
        H * euclideanNorm (x - y) ^ γ) →
    ∀ (u : Vec (n + 1) → ℝ) (G : Vec (n + 1) → Vec (n + 1)),
      H1 (ball 0 R ∩ halfSpace e) u G →
      HasWeakDivergence (ball 0 R ∩ halfSpace e) (fun x => (a x).mulVec (G x)) (fun _ => 0) →
      VanishesOnFrontierWithin (ball 0 R) (halfSpace e) (fun x => u x - g x)
        (fun x => G x - gradient g x) →
      ∃ ψ ∈ halfSpaceGrowthSpace a e (k + 1), ∃ Pp : MvPolynomial (Fin (n + 1)) ℝ,
        Pp.totalDegree ≤ k ∧ (∀ R' : ℝ, 0 < R' → IsSolutionHalfBall a e R' (fun x => eval x Pp) ψ) ∧
        ∀ r : ℝ, r₀ ≤ r → r ≤ R →
          scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => u x - ψ x) ≤
            (1 + C₂) * (1 + C₃) * C₀ * ((r / R) ^ η *
              (scalarRms volume (ball 0 R ∩ halfSpace e) u + R ^ ((k : ℝ) + γ) * H) +
                R ^ ((k : ℝ) + γ) * H) := by
  obtain ⟨C₁, hC₁, hF1⟩ := exists_tracePoly_control hd hΛ k hk
  obtain ⟨CF, hCF, hF3⟩ := scalarRms_le_of_ext_trace hd hΛ k hk
  set cz := 1 + 2 * Λ * Real.sqrt (testPoincareConstant (n + 1)) with hcz
  have hΛ0 : 0 ≤ Λ := by linarith
  have hcz0 : 0 ≤ cz := by positivity
  refine ⟨1 + C₁ + cz + CF * (cz + 1), by positivity, fun Ca α s hCa hβ => ?_⟩
  obtain ⟨H₁, hH₁1, hH₁⟩ := hF1 Ca α s hCa hβ
  obtain ⟨H₂, hH₂1, hH₂⟩ := hF3 Ca α s hCa hβ
  refine ⟨max H₁ H₂, hH₁1.trans (le_max_left _ _), ?_⟩
  intro P hA e he Xa a ha r₀ δ C₂ C₃ η hXr hHr hδ hC₂ hC₃ hII hIII γ hγ R hR g hg H hH0 hH
    u G hu hdiv hvan
  have hr₀1 : 1 ≤ r₀ := hH₁1.trans ((le_max_left _ _).trans hHr)
  have hR0 : 0 < R := by linarith
  set B := R ^ ((k : ℝ) + γ) * H with hB
  have hB0 : 0 ≤ B := mul_nonneg (Real.rpow_nonneg hR0.le _) hH0
  set E := fun t : ℝ => ball (0 : Vec (n + 1)) t ∩ halfSpace e with hE
  obtain ⟨p, hp, hptr, hpb⟩ := hH₁ P hA e he Xa a ha γ hγ R (hXr.trans hR)
    (((le_max_left _ _).trans hHr).trans hR) g hg H hH0 hH u G hu hdiv hvan
  -- `φ_q` from `(ii)_k`
  obtain ⟨φq, hφq, hφqtr, hφqb⟩ := hII p hp
  obtain ⟨⟨Pp, hPp, hPpe⟩, -⟩ := hp
  have hpfun : p = fun x => eval x Pp := funext hPpe
  have hφqR : scalarRms volume (E R) φq ≤ (1 + C₂) * scalarRms volume (E R) p := by
    have h1 := hφqb R hR
    have hp2 : MemLp p 2 (volume.restrict (E R)) := by
      rw [hpfun]; exact (memLp_eval_halfBall Pp e R).1
    have h2 := scalarRms_add_le ((memLp_of_mem_halfSpaceGrowthSpace hφq hR0).sub hp2) hp2
    rw [show (fun x => (φq - p) x + p x) = φq from funext fun x => by simp] at h2
    have hRδ : R ^ (-δ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    have hp0 : 0 ≤ scalarRms volume (E R) p := scalarRms_nonneg _ _
    have h1' : scalarRms volume (E R) (φq - p) ≤ C₂ * R ^ (-δ) * scalarRms volume (E R) p := h1
    have h3 : C₂ * R ^ (-δ) * scalarRms volume (E R) p ≤ C₂ * scalarRms volume (E R) p :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC₂ hRδ) hp0
    linarith
  -- `u − φ_q` has the trace `ĝ`
  have huS : IsSolutionHalfBall a e R g u := ⟨G, hu, hdiv, hvan⟩
  have hφqS' : ∀ R' : ℝ, 0 < R' → IsSolutionHalfBall a e R' (fun x => eval x Pp) φq :=
    fun R' hR' => by have h := hφqtr R' hR'; rwa [hpfun] at h
  have hφqS := hφqS' R hR0
  have hu' := isSolutionHalfBall_sub_ext he hk hg (fun x hx => by rw [← hPpe, hptr x hx])
    huS hφqS
  -- the replacement `z` with the trace `ĝ`
  have hfk : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hfk1 : (1 : ℝ) ≤ ((k - 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hnorm : ∀ {x : Vec (n + 1)}, x ∈ E R → euclideanNorm x < R := fun {x} hx => by
    have h : euclideanNorm (x - 0) < R := hx.1
    rwa [sub_zero] at h
  obtain ⟨z, hz, hzb⟩ := exists_fieldReplacement hΛ a he hR0 (contDiff_extData e hk hg)
    (fun x hx => abs_ext_le hk hg he hγ.le hH0 hH (hnorm hx))
    (fun x hx => euclideanNorm_gradient_ext_le hk hg he hγ hH0 hH (hnorm hx))
  have hpow : R * R ^ ((k : ℝ) - 1 + γ) = R ^ ((k : ℝ) + γ) := by
    conv_rhs => rw [show (k : ℝ) + γ = 1 + ((k : ℝ) - 1 + γ) by ring, Real.rpow_add hR0,
      Real.rpow_one]
  have hzR : scalarRms volume (E R) z ≤ cz * B := by
    refine hzb.trans ?_
    have hHR : 0 ≤ H * R ^ ((k : ℝ) + γ) := mul_nonneg hH0 (Real.rpow_nonneg hR0.le _)
    have h1 : H * R ^ ((k : ℝ) + γ) / (k.factorial : ℝ) ≤ B :=
      calc H * R ^ ((k : ℝ) + γ) / (k.factorial : ℝ) ≤ H * R ^ ((k : ℝ) + γ) :=
            div_le_self hHR hfk
        _ = B := by rw [hB]; ring
    have h2 : R * (H * R ^ ((k : ℝ) - 1 + γ) / ((k - 1).factorial : ℝ)) ≤ B :=
      calc R * (H * R ^ ((k : ℝ) - 1 + γ) / ((k - 1).factorial : ℝ))
            = H * R ^ ((k : ℝ) + γ) / ((k - 1).factorial : ℝ) := by rw [← hpow]; ring
        _ ≤ H * R ^ ((k : ℝ) + γ) := div_le_self hHR hfk1
        _ = B := by rw [hB]; ring
    have hc : 0 ≤ 2 * Λ * Real.sqrt (testPoincareConstant (n + 1)) := by positivity
    have := mul_le_mul_of_nonneg_left h2 hc
    rw [hcz]; nlinarith
  -- `v = u − φ_q − z` has zero trace
  have hgh1 := contDiff_extData e hk hg
  have hv : IsSolutionHalfBall a e R (fun _ => 0) (fun x => (u x - φq x) - z x) := by
    have hu'' : IsSolutionHalfBall a e R (extData e k g) (fun x => u x - φq x) := hu'
    have h := hu''.sub (hgh1.differentiable one_ne_zero) (hgh1.differentiable one_ne_zero) hz
    simpa only [sub_self] using h
  -- `(iii')_{k+1}` for `v`
  obtain ⟨φ, hφ, hφtr, hφb⟩ := hIII R hR _ hv
  refine ⟨fun x => φq x + φ x, add_mem_halfSpaceGrowthSpace (halfSpaceGrowthSpace_succ hφq) hφ,
    Pp, hPp, fun R' hR' => ?_, fun r hr hrR => ?_⟩
  · have h := (hφqS' R' hR').add (contDiff_eval_mvPolynomial Pp (n := 1) |>.differentiable
      one_ne_zero) (differentiable_const 0) (hφtr R' hR')
    simpa only [add_zero] using h
  have hr0 : 0 < r := by linarith
  set U := scalarRms volume (E R) u with hU
  have hU0 : 0 ≤ U := scalarRms_nonneg _ _
  set v := fun x => (u x - φq x) - z x with hvdef
  have hvR : MemLp v 2 (volume.restrict (E R)) := memLp_of_isSolutionHalfBall hv
  have hzR2 : MemLp z 2 (volume.restrict (E R)) := memLp_of_isSolutionHalfBall hz
  have hφqR2 := memLp_of_mem_halfSpaceGrowthSpace hφq hR0
  -- `‖v‖_{L̲²(E_R)}`
  have hvRb : scalarRms volume (E R) v ≤ (1 + C₂) * (1 + C₁ + cz) * (U + B) := by
    have h1 := scalarRms_sub_le (hu.1.sub hφqR2) hzR2
    have h2 := scalarRms_sub_le hu.1 hφqR2
    have h3 : scalarRms volume (E R) φq ≤ (1 + C₂) * (C₁ * (U + B)) :=
      hφqR.trans (mul_le_mul_of_nonneg_left hpb (by linarith))
    change scalarRms volume (E R) v ≤ scalarRms volume (E R) (fun x => u x - φq x) +
      scalarRms volume (E R) z at h1
    have : 0 ≤ C₂ * (U + B) := by positivity
    have : 0 ≤ C₂ * cz * B := by positivity
    nlinarith
  -- the splitting `u − ψ = (v − φ) + z` on `E_r`
  have hvφ : MemLp (fun x => v x - φ x) 2 (volume.restrict (E r)) :=
    (memLp_halfBall_mono hvR hrR).sub (memLp_of_mem_halfSpaceGrowthSpace hφ hr0)
  have hzr := memLp_halfBall_mono hzR2 hrR
  have hsplit := scalarRms_add_le hvφ hzr
  rw [show (fun x => (v x - φ x) + z x) = fun x => u x - (φq x + φ x) from
    funext fun x => by rw [hvdef]; ring] at hsplit
  have h1 : scalarRms volume (E r) (fun x => v x - φ x) ≤
      C₃ * (r / R) ^ η * ((1 + C₂) * (1 + C₁ + cz) * (U + B)) :=
    (hφb r hr hrR).trans (mul_le_mul_of_nonneg_left hvRb (by positivity))
  have h2 : scalarRms volume (E r) z ≤ CF * (cz + 1) * B := by
    refine (hH₂ P hA e he Xa a ha γ hγ g hg H hH0 R hH z hz r (hXr.trans hr)
      (((le_max_right _ _).trans hHr).trans hr) hrR).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) hCF
  have hρ : 0 ≤ (r / R) ^ η := Real.rpow_nonneg (div_pos hr0 hR0).le _
  exact arith_psi hC₂ hC₃ hC₁ hcz0 hCF hρ hU0 hB0 hsplit h1 h2

end HalfSpace349

end QSH
