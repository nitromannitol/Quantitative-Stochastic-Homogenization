import QuantitativeStochasticHomogenization.Ch08.Sec04.Implication347

/-!
# The implication (3.49) for Theorem 8.12, by the print

Armstrong–Kuusi–Mourrat, Section 8.4, Theorem 8.12, whose proof is that of Theorem 3.8 with balls
replaced by parabolic cylinders (AKM.txt 19812-19815): the proof of (3.49), "(i)_{k+1}, (ii)_{k+1}
and (iii')_{k+1} imply (iii)_k" (AKM.txt 6624-6680), for one coefficient field `a`, following the
print. The printed theorem is `caloric_implication_349`.

* `ψ ∈ A_{k+1}(Q_∞)` from `(iii')_{k+1}` (3.74);
* `p_ψ ∈ Ā_{k+1}` from `(i)_{k+1}`;
* `ψ̃ ∈ A_{k+1}(Q_∞)` from `(ii)_{k+1}` for `(π_{k+1} - π_k) p_ψ`, the part of parabolic weight
  `k + 1` of `p_ψ`;
* the growth (3.75) of `ψ̃`, by the homogeneity of `(π_{k+1} - π_k) p_ψ` and (3.27);
* `φ := ψ - ψ̃ ∈ A_k(Q_∞)`, from `‖φ‖ ≤ ‖ψ - p_ψ‖ + ‖ψ̃ - (π_{k+1} - π_k) p_ψ‖ + ‖π_k p_ψ‖`;
* the estimate, by (3.74), (3.75) and the triangle inequality.

Differences of form: in (3.75) the factor `2` of the print (from `C r^{-δ} ≤ 1`) is `1 + C₂`
(from `r^{-δ} ≤ 1`, `r ≥ r₀ ≥ 1`); `‖p_ψ‖_{L̲²(Q_R)} ≤ C ‖u‖_{L̲²(Q_R)}` is (3.74) at `r = R`
with `(i)_{k+1}` and the smallness `C₁ r₀^{-δ} ≤ 1/2` (the choice of `H` in (3.43), AKM 6082).
-/

open MeasureTheory Filter Set Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-- `‖P‖_{L̲²(Q_r)} ≤ r^n ∑_{m ≤ n} ‖P_m‖_{L̲²(Q_1)}` for `P` of parabolic degree at most `n` and
`r ≥ 1`. -/
theorem scalarRms_le_pow_mul_sum_parabolicParts {P : MvPolynomial (Option (Fin d)) ℝ} {n : ℕ}
    (hP : parabolicDegree P ≤ n) {r : ℝ} (hr : 1 ≤ r) :
    scalarRms volume (parabolicCylinder d r) (evalSpaceTime P) ≤
      r ^ n * ∑ m ∈ Finset.range (n + 1),
        scalarRms volume (parabolicCylinder d 1) (parabolicPart P m) := by
  refine (scalarRms_le_sum_parabolicParts hP (by linarith)).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hr (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm))) (Real.sqrt_nonneg _)

/-- **The implication (3.49) for Theorem 8.12, by the print** (AKM 6624-6680, with cylinders):
for one coefficient field `a`, `(iii')_{k+1}`, `(i)_{k+1}` and `(ii)_{k+1}` above the scale
`r₀ ≥ 1`, with `C₁ r₀^{-δ} ≤ 1/2` for the constant of `(i)_{k+1}`, give `(iii)_k`: every
`u ∈ A(Q_R)`, `R ≥ r₀`, has some `φ ∈ A_k(Q_∞)` with
`‖u - φ‖_{L̲²(Q_r)} ≤ C (r/R)^{k+1} ‖u‖_{L̲²(Q_R)}` for every `r ∈ [r₀, R]`. The constant is
`C₃ + 2 (1 + C₂) C₂₇ (1 + C₃)`, `C₂₇` that of (3.27) at the degree `k + 1`. -/
theorem caloric_implication_349 (d : ℕ) {Λ' : ℝ} (hΛ' : 1 ≤ Λ') (k : ℕ) :
    ∃ C₂₇ : ℝ, 0 ≤ C₂₇ ∧ ∀ {Λ : ℝ} (a : CoefficientField d Λ) (A : Mat d), A.transpose = A →
      HomogenizedMatrixBounds A Λ' → ∀ (r₀ δ C₁ C₂ C₃ : ℝ), 1 ≤ r₀ → 0 < δ → δ ≤ 2 →
      0 ≤ C₁ → 0 ≤ C₂ → 0 ≤ C₃ → C₁ * r₀ ^ (-δ) ≤ 1 / 2 →
      (∀ R : ℝ, r₀ ≤ R → ∀ v, IsCaloricCylinder a R v → ∃ ψ ∈ caloricGrowthSpace a (k + 1),
        ∀ r : ℝ, r₀ ≤ r → r ≤ R →
          scalarRms volume (parabolicCylinder d r) (fun z => v z - ψ z) ≤
            C₃ * (r / R) ^ (((k + 1 : ℕ) : ℝ) + 1 - δ / 2) *
              scalarRms volume (parabolicCylinder d R) v) →
      (∀ ψ ∈ caloricGrowthSpace a (k + 1), ∃ p ∈ caloricPolys A (k + 1), ∀ s : ℝ, r₀ ≤ s →
        scalarRms volume (parabolicCylinder d s) (fun z => ψ z - p z) ≤
          C₁ * s ^ (-δ) * scalarRms volume (parabolicCylinder d s) p) →
      (∀ p ∈ caloricPolys A (k + 1), ∃ ψ ∈ caloricGrowthSpace a (k + 1), ∀ s : ℝ, r₀ ≤ s →
        scalarRms volume (parabolicCylinder d s) (fun z => ψ z - p z) ≤
          C₂ * s ^ (-δ) * scalarRms volume (parabolicCylinder d s) p) →
      ∀ R : ℝ, r₀ ≤ R → ∀ u, IsCaloricCylinder a R u → ∃ φ ∈ caloricGrowthSpace a k,
        ∀ r : ℝ, r₀ ≤ r → r ≤ R →
          scalarRms volume (parabolicCylinder d r) (fun z => u z - φ z) ≤
            (C₃ + 2 * (1 + C₂) * C₂₇ * (1 + C₃)) * (r / R) ^ (k + 1) *
              scalarRms volume (parabolicCylinder d R) u := by
  obtain ⟨C₂₇, hC₂₇, h27⟩ := caloric_equation_3_27 d hΛ' (k + 1)
  refine ⟨C₂₇, hC₂₇, ?_⟩
  intro Λ a A hAs hbA r₀ δ C₁ C₂ C₃ hr₀ hδ hδ2 hC₁ hC₂ hC₃ hsmall Hiii Hi Hii R hR u hu
  have hr₀0 : 0 < r₀ := by linarith
  have hR0 : 0 < R := by linarith
  -- (3.74), `(i)_{k+1}` and `(ii)_{k+1}`
  obtain ⟨ψ, hψ, hψb⟩ := Hiii R hR u hu
  obtain ⟨p, hp, hpb⟩ := Hi ψ hψ
  obtain ⟨⟨Pp, hPp, hpP⟩, -⟩ := id hp
  have hpe : p = evalSpaceTime Pp := funext hpP
  have hpA : evalSpaceTime Pp ∈ caloricPolys A (k + 1) := by rw [← hpe]; exact hp
  obtain ⟨q, hqdef⟩ : ∃ q : Vec d × ℝ → ℝ, q = parabolicPart Pp (k + 1) := ⟨_, rfl⟩
  have hqA : q ∈ caloricPolys A (k + 1) := by
    rw [hqdef]; exact parabolicPart_mem_caloricPolys hPp hpA le_rfl
  have hq : ∀ (l : ℝ) (z : Vec d × ℝ), q (l • z.1, l ^ 2 * z.2) = l ^ (k + 1) * q z := by
    rw [hqdef]; exact parabolicPart_dilate Pp (k + 1)
  obtain ⟨ψt, hψt, hψtb⟩ := Hii q hqA
  have hmemψ : ∀ r : ℝ, 0 < r → MemLp ψ 2 (volume.restrict (parabolicCylinder d r)) :=
    fun r hr => (hψ.1 r hr).memLp
  have hmemψt : ∀ r : ℝ, 0 < r → MemLp ψt 2 (volume.restrict (parabolicCylinder d r)) :=
    fun r hr => (hψt.1 r hr).memLp
  have hmemp : ∀ r : ℝ, MemLp p 2 (volume.restrict (parabolicCylinder d r)) := fun r => by
    rw [hpe]; exact memLp_parabolicCylinder_evalSpaceTime _ r
  have hmemq : ∀ r : ℝ, MemLp q 2 (volume.restrict (parabolicCylinder d r)) := fun r => by
    rw [hqdef]; exact memLp_parabolicPart _ _ r
  -- the sizes at the scale `R`
  have hψR : scalarRms volume (parabolicCylinder d R) ψ ≤
      (1 + C₃) * scalarRms volume (parabolicCylinder d R) u := by
    have h := hψb R hR le_rfl
    rw [div_self hR0.ne', Real.one_rpow, mul_one] at h
    have h2 := scalarRms_le_add_of_sub_gen hu.memLp (hmemψ R hR0)
    linarith
  have hpR : scalarRms volume (parabolicCylinder d R) p ≤
      2 * scalarRms volume (parabolicCylinder d R) ψ := by
    have h := hpb R hR
    have hs : C₁ * R ^ (-δ) ≤ 1 / 2 :=
      le_trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hr₀0 hR (by linarith)) hC₁) hsmall
    have h2 := scalarRms_le_add_of_sub_gen (hmemψ R hR0) (hmemp R)
    have hn : 0 ≤ scalarRms volume (parabolicCylinder d R) p := Real.sqrt_nonneg _
    have h3 := mul_le_mul_of_nonneg_right hs hn
    linarith
  have hqR : scalarRms volume (parabolicCylinder d R) q ≤
      C₂₇ * scalarRms volume (parabolicCylinder d R) p := by
    have h := (h27 A hAs hbA Pp hPp hpA R hR0).2
    rw [← hpe] at h
    refine le_trans ?_ h
    rw [hqdef]
    exact Finset.single_le_sum (f := fun m => scalarRms volume (parabolicCylinder d R)
      (parabolicPart Pp m)) (fun m _ => Real.sqrt_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_self (k + 1)))
  have hq1 : ∀ r : ℝ, 0 < r → scalarRms volume (parabolicCylinder d r) q =
      r ^ (k + 1) * scalarRms volume (parabolicCylinder d 1) q := fun r hr =>
    scalarRms_parabolicCylinder_homogeneous hq hr
  have hqr : ∀ r : ℝ, 0 < r → scalarRms volume (parabolicCylinder d r) q =
      (r / R) ^ (k + 1) * scalarRms volume (parabolicCylinder d R) q := fun r hr => by
    rw [hq1 r hr, hq1 R hR0, div_pow]
    have := (pow_pos hR0 (k + 1)).ne'
    field_simp
  -- (3.75): `‖ψ̃‖_{L̲²(Q_r)} ≤ (1 + C₂) ‖(π_{k+1} - π_k) p_ψ‖_{L̲²(Q_r)}`
  have hψtr : ∀ r : ℝ, r₀ ≤ r → scalarRms volume (parabolicCylinder d r) ψt ≤
      (1 + C₂) * scalarRms volume (parabolicCylinder d r) q := fun r hr => by
    have hr0 : 0 < r := by linarith
    have h := hψtb r hr
    have hpow : r ^ (-δ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (hr₀.trans hr) (by linarith)
    have h2 := abs_scalarRms_sub_le_gen (hmemψt r hr0) (hmemq r)
    have hn : 0 ≤ scalarRms volume (parabolicCylinder d r) q := Real.sqrt_nonneg _
    have h3 : C₂ * r ^ (-δ) * scalarRms volume (parabolicCylinder d r) q ≤
        C₂ * scalarRms volume (parabolicCylinder d r) q := by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hC₂
      calc r ^ (-δ) * scalarRms volume (parabolicCylinder d r) q
          ≤ 1 * scalarRms volume (parabolicCylinder d r) q := mul_le_mul_of_nonneg_right hpow hn
        _ = _ := one_mul _
    have h4 := (abs_le.1 h2).2
    linarith
  refine ⟨fun z => ψ z - ψt z, ⟨fun R' hR' => (hψ.1 R' hR').sub (hψt.1 R' hR'), ?_⟩,
    fun r hr hrR => ?_⟩
  · -- `φ = ψ - ψ̃ ∈ A_k(Q_∞)`
    obtain ⟨Pk, hPk⟩ : ∃ Pk : MvPolynomial (Option (Fin d)) ℝ, Pk = parabolicTruncPoly Pp k :=
      ⟨_, rfl⟩
    have hPkdeg : parabolicDegree Pk ≤ k := by
      rw [hPk]; exact parabolicDegree_parabolicTruncPoly_le Pp k
    have hpq : (fun z => p z - q z) = evalSpaceTime Pk := funext fun z => by
      rw [hPk, evalSpaceTime_parabolicTruncPoly, hpe, hqdef,
        evalSpaceTime_eq_sum_parabolicPart hPp z, Finset.sum_range_succ]
      ring
    obtain ⟨n1, hn1⟩ : ∃ n1, n1 = ∑ m ∈ Finset.range (k + 1 + 1),
        scalarRms volume (parabolicCylinder d 1) (parabolicPart Pp m) := ⟨_, rfl⟩
    obtain ⟨n2, hn2⟩ : ∃ n2, n2 = scalarRms volume (parabolicCylinder d 1) q := ⟨_, rfl⟩
    obtain ⟨n3, hn3⟩ : ∃ n3, n3 = ∑ m ∈ Finset.range (k + 1),
        scalarRms volume (parabolicCylinder d 1) (parabolicPart Pk m) := ⟨_, rfl⟩
    have hlim : Tendsto (fun r : ℝ => C₁ * n1 * r ^ (-δ) + C₂ * n2 * r ^ (-δ) +
        n3 * r ^ (-(1 : ℝ))) atTop (𝓝 0) := by
      have := (((tendsto_rpow_neg_atTop hδ).const_mul (C₁ * n1)).add
        ((tendsto_rpow_neg_atTop hδ).const_mul (C₂ * n2))).add
        ((tendsto_rpow_neg_atTop one_pos).const_mul n3)
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with r hr
      exact mul_nonneg (inv_nonneg.2 (pow_pos hr _).le) (Real.sqrt_nonneg _)
    · filter_upwards [eventually_ge_atTop r₀] with r hr
      have hr1 : 1 ≤ r := hr₀.trans hr
      have hr0 : 0 < r := by linarith
      have hrk : 0 < r ^ (k + 1) := pow_pos hr0 _
      have hb1 : scalarRms volume (parabolicCylinder d r) (fun z => ψ z - p z) ≤
          C₁ * n1 * r ^ (-δ) * r ^ (k + 1) := by
        have h := scalarRms_le_pow_mul_sum_parabolicParts hPp hr1
        rw [← hpe, ← hn1] at h
        calc _ ≤ C₁ * r ^ (-δ) * scalarRms volume (parabolicCylinder d r) p := hpb r hr
          _ ≤ C₁ * r ^ (-δ) * (r ^ (k + 1) * n1) :=
              mul_le_mul_of_nonneg_left h (mul_nonneg hC₁ (Real.rpow_nonneg hr0.le _))
          _ = _ := by ring
      have hb2 : scalarRms volume (parabolicCylinder d r) (fun z => ψt z - q z) ≤
          C₂ * n2 * r ^ (-δ) * r ^ (k + 1) := by
        calc _ ≤ C₂ * r ^ (-δ) * scalarRms volume (parabolicCylinder d r) q := hψtb r hr
          _ = _ := by rw [hq1 r hr0, ← hn2]; ring
      have hb3 : scalarRms volume (parabolicCylinder d r) (fun z => p z - q z) ≤
          n3 * r ^ (-(1 : ℝ)) * r ^ (k + 1) := by
        rw [hpq]
        have h := scalarRms_le_pow_mul_sum_parabolicParts hPkdeg hr1
        rw [← hn3] at h
        have e2 : r ^ (-(1 : ℝ)) * r ^ (k + 1) = r ^ k := by
          rw [Real.rpow_neg_one, pow_succ]
          field_simp
        calc _ ≤ r ^ k * n3 := h
          _ = n3 * (r ^ (-(1 : ℝ)) * r ^ (k + 1)) := by rw [e2]; ring
          _ = _ := by ring
      have m1 : MemLp (fun z => ψ z - p z) 2 (volume.restrict (parabolicCylinder d r)) :=
        (hmemψ r hr0).sub (hmemp r)
      have m2 : MemLp (fun z => ψt z - q z) 2 (volume.restrict (parabolicCylinder d r)) :=
        (hmemψt r hr0).sub (hmemq r)
      have m3 : MemLp (fun z => p z - q z) 2 (volume.restrict (parabolicCylinder d r)) :=
        (hmemp r).sub (hmemq r)
      have hsplit : scalarRms volume (parabolicCylinder d r) (fun z => ψ z - ψt z) ≤
          scalarRms volume (parabolicCylinder d r) (fun z => ψ z - p z) +
            scalarRms volume (parabolicCylinder d r) (fun z => ψt z - q z) +
            scalarRms volume (parabolicCylinder d r) (fun z => p z - q z) := by
        calc _ = scalarRms volume (parabolicCylinder d r)
              (fun z => ((ψ z - p z) - (ψt z - q z)) + (p z - q z)) := by
              congr 1
              funext z
              ring
          _ ≤ scalarRms volume (parabolicCylinder d r) (fun z => (ψ z - p z) - (ψt z - q z)) +
              scalarRms volume (parabolicCylinder d r) (fun z => p z - q z) :=
              scalarRms_add_le_of_memLp (f := fun z => (ψ z - p z) - (ψt z - q z))
                (g := fun z => p z - q z) (m1.sub m2) m3
          _ ≤ _ := by
              have := scalarRms_sub_le_of_memLp (f := fun z => ψ z - p z)
                (g := fun z => ψt z - q z) m1 m2
              linarith
      calc (r ^ (k + 1))⁻¹ * scalarRms volume (parabolicCylinder d r) (fun z => ψ z - ψt z)
          ≤ (r ^ (k + 1))⁻¹ * ((C₁ * n1 * r ^ (-δ) + C₂ * n2 * r ^ (-δ) +
              n3 * r ^ (-(1 : ℝ))) * r ^ (k + 1)) := by
            refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hrk.le)
            have := add_le_add (add_le_add hb1 hb2) hb3
            linarith
        _ = _ := by field_simp
  · -- the estimate, by (3.74), (3.75) and the triangle inequality
    have hr0 : 0 < r := by linarith
    have hx0 : 0 < r / R := div_pos hr0 hR0
    have hx1 : r / R ≤ 1 := (div_le_one hR0).2 hrR
    have hexp : (r / R) ^ (((k + 1 : ℕ) : ℝ) + 1 - δ / 2) ≤ (r / R) ^ (k + 1) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (by push_cast; linarith)
    have hu0 : 0 ≤ scalarRms volume (parabolicCylinder d R) u := Real.sqrt_nonneg _
    have hxk : 0 ≤ (r / R) ^ (k + 1) := pow_nonneg hx0.le _
    have h1 : scalarRms volume (parabolicCylinder d r) (fun z => u z - ψ z) ≤
        C₃ * (r / R) ^ (k + 1) * scalarRms volume (parabolicCylinder d R) u :=
      (hψb r hr hrR).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hC₃) hu0)
    have h2 : scalarRms volume (parabolicCylinder d r) ψt ≤
        2 * (1 + C₂) * C₂₇ * (1 + C₃) * (r / R) ^ (k + 1) *
          scalarRms volume (parabolicCylinder d R) u := by
      calc scalarRms volume (parabolicCylinder d r) ψt
          ≤ (1 + C₂) * scalarRms volume (parabolicCylinder d r) q := hψtr r hr
        _ = (1 + C₂) * ((r / R) ^ (k + 1) * scalarRms volume (parabolicCylinder d R) q) := by
            rw [hqr r hr0]
        _ ≤ (1 + C₂) * ((r / R) ^ (k + 1) * (C₂₇ * (2 * ((1 + C₃) *
              scalarRms volume (parabolicCylinder d R) u)))) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hxk) (by linarith)
            exact hqR.trans (mul_le_mul_of_nonneg_left (hpR.trans
              (mul_le_mul_of_nonneg_left hψR (by norm_num))) hC₂₇)
        _ = _ := by ring
    have h3 : scalarRms volume (parabolicCylinder d r) (fun z => u z - (ψ z - ψt z)) ≤
        scalarRms volume (parabolicCylinder d r) (fun z => u z - ψ z) +
          scalarRms volume (parabolicCylinder d r) ψt := by
      calc _ = scalarRms volume (parabolicCylinder d r) (fun z => (u z - ψ z) + ψt z) := by
            congr 1
            funext z
            ring
        _ ≤ _ := scalarRms_add_le_of_memLp (f := fun z => u z - ψ z) (g := ψt)
            ((hu.mono hr0.le hrR).memLp.sub (hmemψ r hr0)) (hmemψt r hr0)
    calc _ ≤ _ := h3
      _ ≤ C₃ * (r / R) ^ (k + 1) * scalarRms volume (parabolicCylinder d R) u +
          2 * (1 + C₂) * C₂₇ * (1 + C₃) * (r / R) ^ (k + 1) *
            scalarRms volume (parabolicCylinder d R) u := add_le_add h1 h2
      _ = _ := by ring

end QSH
