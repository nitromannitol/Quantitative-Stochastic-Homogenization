import QuantitativeStochasticHomogenization.Ch08.Sec04.CaloricPartsBound
import QuantitativeStochasticHomogenization.Ch08.Sec04.Implication348Tools
import QuantitativeStochasticHomogenization.Ch08.Sec04.Dimension

/-!
# Steps 1–2 of the proof of (3.47) for Theorem 8.12, by the print

Armstrong–Kuusi–Mourrat, Section 8.4, Theorem 8.12, whose proof is that of Theorem 3.8 with balls
replaced by parabolic cylinders (AKM.txt 19812-19815): the proof of (3.47), Steps 1–2
(AKM.txt 6157-6287), for one coefficient field `a`, following the print. The printed
theorem is `caloric_equation_3_60`.

Along the radii `r_j = θ^{-j} r₀`, with
`E_{k+1}(r) = r^{-(k+1)} inf_{p ∈ Ā_{k+1}} ‖u - p‖_{L̲²(Q_r)}`:
* `p_j ∈ Ā_{k+1}` is the minimizer in `E_{k+1}(r_j)` (`exists_caloricFlatness_eq`);
* (3.56) from the parabolic (3.51) (the hypothesis `H50`, at the degree `k + 1`), the triangle
  inequality and (3.55);
* (3.57) by summing (3.56), with `E_{k+1}(r_j) → 0` from (3.54), and reabsorbing;
* (3.58) from (3.54) and (3.25);
* Step 2: `|∇^{k+1}(p_j - p_{j+1})| ≤ C (E_{k+1}(r_j) + E_{k+1}(r_{j+1}))`, the sum with (3.58) and
  (3.57), the split `p_j = π_k p_j + (p_j - π_k p_j)`, the supremum over `j ≥ m`, (3.59), and
  (3.60) after reabsorption.

Parabolic reading: `∇^{k+1} p` is the part of parabolic weight `k + 1`
of `p`, measured by `‖·‖_{L̲²(Q_1)}` (`|∇^{k+1} p| ≃ r^{-(k+1)} ‖(π_{k+1} - π_k) p‖_{L̲²(Q_r)}`, by
homogeneity), and `π_k p` is the sum of the parts of weight at most `k`. (3.25) is the bound on the
parts in the parabolic (3.27) (`scalarRms_parabolicPart_le_of_caloric`).

This replaces the earlier version of this file (commit `8736f3c3`: `caloric_flatness_le_of_growth`
and `caloric_growth_core`, which followed the library's elliptic `growth_core_k`), which no longer
exists.
-/

open MeasureTheory Filter Set Topology

noncomputable section

namespace QSH

variable {d : ℕ}

open CaloricDimension

/-- **The minimizer in `E_k(r)`** (AKM 6173, "the unique minimizer appearing in `E_{k+1}(r_j)`"):
for `u ∈ L²(Q_r)` the infimum over `Ā_k` is attained, since `Ā_k` is finite-dimensional and its
image in `L²(Q_r)` is closed. -/
theorem exists_caloricFlatness_eq (A : Mat d) (k : ℕ) {r : ℝ} {u : Vec d × ℝ → ℝ}
    (hu : MemLp u 2 (volume.restrict (parabolicCylinder d r))) :
    ∃ p ∈ caloricPolys A k,
      scalarRms volume (parabolicCylinder d r) (fun z => u z - p z) = caloricFlatness A k u r := by
  classical
  set W : Submodule ℝ (Vec d × ℝ → ℝ) := (caloricSubmodule A k).map (evalSpaceTimeLinear d)
    with hW
  have hWc : (W : Set (Vec d × ℝ → ℝ)) = caloricPolys A k := (caloricPolys_eq_map A k).symm
  have hmemW : ∀ f ∈ W, f ∈ caloricPolys A k := fun f hf => by rw [← hWc]; exact hf
  have hfin : FiniteDimensional ℝ W := by
    have hspan : Submodule.span ℝ (caloricPolys A k) = W := by rw [← hWc, Submodule.span_eq]
    have hpos : 0 < Module.finrank ℝ (Submodule.span ℝ (caloricPolys A k)) := by
      rw [finrank_span_caloricPolys]
      exact Nat.choose_pos (Nat.le_add_right d k)
    rw [hspan] at hpos
    exact Module.finite_of_finrank_pos hpos
  have hmemL : ∀ f : W, MemLp (f : Vec d × ℝ → ℝ) 2 (volume.restrict (parabolicCylinder d r)) :=
    fun f => memLp_parabolicCylinder_of_mem_caloricPolys (hmemW _ f.2) r
  let T : W →ₗ[ℝ] Lp ℝ 2 (volume.restrict (parabolicCylinder d r)) :=
    { toFun := fun f => (hmemL f).toLp _
      map_add' := fun f g => by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (Eventually.of_forall fun x => rfl)
      map_smul' := fun c f => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (Eventually.of_forall fun x => rfl) }
  have hN : ∀ g : W, scalarRms volume (parabolicCylinder d r)
      (fun z => u z - (g : Vec d × ℝ → ℝ) z) =
        Real.sqrt (volume.real (parabolicCylinder d r))⁻¹ * ‖hu.toLp u - T g‖ := fun g => by
    have hm : MemLp (fun z => u z - (g : Vec d × ℝ → ℝ) z) 2
        (volume.restrict (parabolicCylinder d r)) := hu.sub (hmemL g)
    rw [scalarRms_eq_mul_norm_toLp_of_memLp hm]
    congr 2
  have hK := Submodule.complete_of_finiteDimensional (LinearMap.range T)
  obtain ⟨v, hvK, hv⟩ := (LinearMap.range T).exists_norm_eq_iInf_of_complete_subspace hK
    (hu.toLp u)
  obtain ⟨f, rfl⟩ := LinearMap.mem_range.1 hvK
  have : Nonempty (caloricPolys A k) := ⟨⟨0, zero_mem_caloricPolys A k⟩⟩
  refine ⟨f, hmemW _ f.2, le_antisymm (le_ciInf fun q => ?_)
    (ciInf_le (bddBelow_caloricFlatness A k u r) ⟨f, hmemW _ f.2⟩)⟩
  let g : W := ⟨q, by rw [← SetLike.mem_coe, hWc]; exact q.2⟩
  have hq : ‖hu.toLp u - T f‖ ≤ ‖hu.toLp u - T g‖ := by
    have hbdd : BddBelow (range fun w : ((LinearMap.range T : Submodule ℝ _) :
        Set (Lp ℝ 2 (volume.restrict (parabolicCylinder d r)))) => ‖hu.toLp u - w‖) :=
      ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩
    rw [hv]
    exact ciInf_le hbdd ⟨T g, LinearMap.mem_range_self T g⟩
  exact (hN f).le.trans ((mul_le_mul_of_nonneg_left hq (Real.sqrt_nonneg _)).trans (hN g).ge)

theorem rpow_neg_natSucc_add {ρ : ℝ} (hρ : 0 < ρ) (k : ℕ) (δ : ℝ) :
    ρ ^ (-((k : ℝ) + 1 + δ)) = (ρ ^ (k + 1))⁻¹ * ρ ^ (-δ) := by
  rw [show -((k : ℝ) + 1 + δ) = -((k + 1 : ℕ) : ℝ) + -δ by push_cast; ring,
    Real.rpow_add hρ, Real.rpow_neg hρ.le, Real.rpow_natCast]

/-- The tails of a nonnegative summable sequence decrease. -/
theorem tsum_nat_add_add_le {f : ℕ → ℝ} (hf0 : ∀ n, 0 ≤ f n) (hf : Summable f) (n i : ℕ) :
    ∑' j, f (j + (n + i)) ≤ ∑' j, f (j + n) :=
  Summable.tsum_le_tsum_of_inj (fun j => j + i) (add_left_injective i) (fun c _ => hf0 _)
    (fun j => le_of_eq (by show f (j + (n + i)) = f (j + i + n); rw [add_right_comm, add_assoc]))
    ((summable_nat_add_iff _).2 hf) ((summable_nat_add_iff _).2 hf)

/-- The constant `K` of Step 2 of the proof of (3.47), (3.60) holding with `2 K`:
`K = 4 C₅₆ C'`, with `C₅₆ = C₅ θ^{-(k+1)}` the constant of (3.56) and
`C' = C_p (1 + θ^{-(d+2)/2} θ^{-(k+1)})` that of `|∇^{k+1}(p_j - p_{j+1})| ≤ C' (E_j + E_{j+1})`,
`C_p` the constant of (3.25). -/
def caloric360Constant (d k : ℕ) (Cp θ C₅ : ℝ) : ℝ :=
  4 * (C₅ * (θ ^ (k + 1))⁻¹) * (Cp * (1 + Real.sqrt ((1 / θ) ^ (d + 2)) * (θ ^ (k + 1))⁻¹))

/-- **Steps 1–2 of the proof of (3.47) for Theorem 8.12, by the print** (AKM 6157-6287, with
cylinders). For `u` caloric in `Q_∞` with (3.54) along `r_j = r₀ / θ^j`, the parabolic (3.51) above
`r₀` (`H50`), and `r₀` large ((3.55) and (3.59)), the minimizers `p_j = evalSpaceTime (P j)` in
`E_{k+1}(r_j)` satisfy (3.56), (3.57), (3.58) and (3.60), where
`E_{k+1}(r_j) = r_j^{-(k+1)} caloricFlatness A (k+1) u r_j`, `|∇^{k+1} p_j|` is
`‖(π_{k+1} - π_k) p_j‖_{L̲²(Q_1)}`, and `π_k p_j` is the sum of the parts of weight at most `k`.

The norm in the middle term of Step 2 is read on `Q_{r_j}` (the printed `B_{r_{j+1}}`,
AKM 6221-6223, is a misprint: with it the second inequality would need `‖u - p_j‖` outside
`B_{r_j}`). -/
theorem caloric_equation_3_60 (d : ℕ) {Λ' : ℝ} (hΛ' : 1 ≤ Λ') (k : ℕ) :
    ∃ Cp : ℝ, 0 ≤ Cp ∧ ∀ {Λ : ℝ} (a : CoefficientField d Λ) (A : Mat d), A.transpose = A →
      HomogenizedMatrixBounds A Λ' → ∀ (θ C₅ δ r₀ : ℝ), 0 < θ → θ < 1 → 0 ≤ C₅ → 0 < δ →
      δ ≤ 1 → 0 < r₀ →
      (∀ r : ℝ, r₀ ≤ r → ∀ v, IsCaloricCylinder a r v →
        caloricFlatness A (k + 1) v (θ * r) ≤
          1 / 4 * θ ^ (((k + 1 : ℕ) : ℝ) + 1 - δ / 2) * caloricFlatness A (k + 1) v r +
            C₅ * r ^ (-δ) * scalarRms volume (parabolicCylinder d r) v) →
      C₅ * (θ ^ (k + 1))⁻¹ * r₀ ^ (-δ) ≤ 1 / 4 →
      caloric360Constant d k Cp θ C₅ * (r₀ ^ (-δ) / (1 - θ ^ δ)) ≤ 1 / 2 →
      ∀ u : Vec d × ℝ → ℝ, (∀ R : ℝ, 0 < R → IsCaloricCylinder a R u) →
      Tendsto (fun j : ℕ => ((r₀ / θ ^ j) ^ (k + 1))⁻¹ *
        scalarRms volume (parabolicCylinder d (r₀ / θ ^ j)) u) atTop (𝓝 0) →
      ∃ P : ℕ → MvPolynomial (Option (Fin d)) ℝ,
        (∀ j, parabolicDegree (P j) ≤ k + 1 ∧ evalSpaceTime (P j) ∈ caloricPolys A (k + 1) ∧
          scalarRms volume (parabolicCylinder d (r₀ / θ ^ j))
              (fun z => u z - evalSpaceTime (P j) z) =
            caloricFlatness A (k + 1) u (r₀ / θ ^ j)) ∧
        (Summable (fun j => ((r₀ / θ ^ j) ^ (k + 1))⁻¹ *
            caloricFlatness A (k + 1) u (r₀ / θ ^ j)) ∧
          Summable (fun j => (r₀ / θ ^ j) ^ (-((k : ℝ) + 1 + δ)) *
            scalarRms volume (parabolicCylinder d (r₀ / θ ^ j)) (evalSpaceTime (P j))) ∧
          Summable (fun j => (r₀ / θ ^ j) ^ (-((k : ℝ) + 1 + δ)) *
            scalarRms volume (parabolicCylinder d (r₀ / θ ^ j))
              (fun z => ∑ l ∈ Finset.range (k + 1), parabolicPart (P j) l z))) ∧
        (∀ j, ((r₀ / θ ^ j) ^ (k + 1))⁻¹ * caloricFlatness A (k + 1) u (r₀ / θ ^ j) ≤
          1 / 2 * (((r₀ / θ ^ (j + 1)) ^ (k + 1))⁻¹ *
            caloricFlatness A (k + 1) u (r₀ / θ ^ (j + 1))) +
          C₅ * (θ ^ (k + 1))⁻¹ * ((r₀ / θ ^ (j + 1)) ^ (-((k : ℝ) + 1 + δ)) *
            scalarRms volume (parabolicCylinder d (r₀ / θ ^ (j + 1)))
              (evalSpaceTime (P (j + 1))))) ∧
        (∀ m, ∑' i, ((r₀ / θ ^ (i + m)) ^ (k + 1))⁻¹ *
            caloricFlatness A (k + 1) u (r₀ / θ ^ (i + m)) ≤
          2 * (C₅ * (θ ^ (k + 1))⁻¹) * ∑' i, (r₀ / θ ^ (i + (m + 1))) ^ (-((k : ℝ) + 1 + δ)) *
            scalarRms volume (parabolicCylinder d (r₀ / θ ^ (i + (m + 1))))
              (evalSpaceTime (P (i + (m + 1))))) ∧
        Tendsto (fun j => scalarRms volume (parabolicCylinder d 1) (parabolicPart (P j) (k + 1)))
          atTop (𝓝 0) ∧
        (∀ m, scalarRms volume (parabolicCylinder d 1) (parabolicPart (P m) (k + 1)) ≤
          2 * caloric360Constant d k Cp θ C₅ * ∑' i, (r₀ / θ ^ (i + m)) ^ (-((k : ℝ) + 1 + δ)) *
            scalarRms volume (parabolicCylinder d (r₀ / θ ^ (i + m)))
              (fun z => ∑ l ∈ Finset.range (k + 1), parabolicPart (P (i + m)) l z)) := by
  obtain ⟨Cp, hCp0, hCp⟩ := scalarRms_parabolicPart_le_of_caloric d hΛ' (k + 1)
  refine ⟨Cp, hCp0, ?_⟩
  intro Λ a A hAs hbA θ C₅ δ r₀ hθ0 hθ1 hC₅ hδ0 hδ1 hr₀ H50 hs55 hs59 u hsol hu54
  -- the radii `r_j = θ^{-j} r₀`
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℕ → ℝ, ρ = fun j => r₀ / θ ^ j := ⟨_, rfl⟩
  have hρj : ∀ j, ρ j = r₀ / θ ^ j := fun j => by rw [hρ]
  have hρ0 : ∀ j, 0 < ρ j := fun j => by rw [hρj]; exact div_pos hr₀ (pow_pos hθ0 j)
  have hρr₀ : ∀ j, r₀ ≤ ρ j := fun j => by
    rw [hρj]; exact le_div_self hr₀.le (pow_pos hθ0 j) (pow_le_one₀ hθ0.le hθ1.le)
  have hρθ : ∀ j, ρ j = θ * ρ (j + 1) := fun j => by
    rw [hρj, hρj, pow_succ, mul_div_assoc', mul_comm θ r₀, mul_div_mul_right _ _ hθ0.ne']
  have hρmono : ∀ j, ρ j ≤ ρ (j + 1) := fun j => by
    rw [hρθ j]; exact mul_le_of_le_one_left (hρ0 _).le hθ1.le
  have hratio : ∀ j, ρ (j + 1) / ρ j = 1 / θ := fun j => by
    have := (hρ0 (j + 1)).ne'
    rw [hρθ j]; field_simp
  have hpw : ∀ j, ρ j ^ (k + 1) = θ ^ (k + 1) * ρ (j + 1) ^ (k + 1) := fun j => by
    rw [hρθ j, mul_pow]
  have hT : 0 < θ ^ (k + 1) := pow_pos hθ0 _
  have hq0 : 0 ≤ θ ^ δ := Real.rpow_nonneg hθ0.le _
  have hq1 : θ ^ δ < 1 := Real.rpow_lt_one hθ0.le hθ1 hδ0
  have hρδ : ∀ j, ρ j ^ (-δ) = r₀ ^ (-δ) * (θ ^ δ) ^ j := fun j => by
    rw [hρj, Real.div_rpow hr₀.le (pow_pos hθ0 j).le, Real.rpow_neg (pow_pos hθ0 j).le,
      div_inv_eq_mul, ← Real.rpow_natCast θ j, ← Real.rpow_mul hθ0.le, mul_comm (j : ℝ) δ,
      Real.rpow_mul hθ0.le, Real.rpow_natCast]
  have hρδ0 : ∀ j, 0 ≤ ρ j ^ (-δ) := fun j => Real.rpow_nonneg (hρ0 j).le _
  have hgeo : Summable (fun j => ρ j ^ (-δ)) := by
    rw [show (fun j => ρ j ^ (-δ)) = fun j => r₀ ^ (-δ) * (θ ^ δ) ^ j from funext hρδ]
    exact (summable_geometric_of_lt_one hq0 hq1).mul_left _
  have hmemu : ∀ j, MemLp u 2 (volume.restrict (parabolicCylinder d (ρ j))) := fun j =>
    (hsol _ (hρ0 j)).memLp
  -- (3.54)
  have hg : Tendsto (fun j => (ρ j ^ (k + 1))⁻¹ * scalarRms volume (parabolicCylinder d (ρ j)) u)
      atTop (𝓝 0) := by rw [hρ]; exact hu54
  obtain ⟨B, hB⟩ := hg.bddAbove_range
  have hgB : ∀ j, (ρ j ^ (k + 1))⁻¹ * scalarRms volume (parabolicCylinder d (ρ j)) u ≤ B :=
    fun j => hB ⟨j, rfl⟩
  -- the minimizers `p_j`
  have hmin : ∀ j, ∃ Q : MvPolynomial (Option (Fin d)) ℝ, parabolicDegree Q ≤ k + 1 ∧
      evalSpaceTime Q ∈ caloricPolys A (k + 1) ∧
      scalarRms volume (parabolicCylinder d (ρ j)) (fun z => u z - evalSpaceTime Q z) =
        caloricFlatness A (k + 1) u (ρ j) := fun j => by
    obtain ⟨p, hp, hpe⟩ := exists_caloricFlatness_eq A (k + 1) (hmemu j)
    obtain ⟨Q, hQ, hQe⟩ := hp.1
    have e : p = evalSpaceTime Q := funext hQe
    subst e
    exact ⟨Q, hQ, hp, hpe⟩
  choose P hPdeg hPmem hPmin using hmin
  have hmemp : ∀ j t, MemLp (evalSpaceTime (P j)) 2 (volume.restrict (parabolicCylinder d t)) :=
    fun j t => memLp_parabolicCylinder_evalSpaceTime _ _
  have hFnn : ∀ j, 0 ≤ caloricFlatness A (k + 1) u (ρ j) := fun j => by
    rw [← hPmin j]; exact Real.sqrt_nonneg _
  have hFu : ∀ j, caloricFlatness A (k + 1) u (ρ j) ≤
      scalarRms volume (parabolicCylinder d (ρ j)) u := fun j => by
    refine (ciInf_le (bddBelow_caloricFlatness A (k + 1) u (ρ j))
      (⟨0, zero_mem_caloricPolys A (k + 1)⟩ : caloricPolys A (k + 1))).trans (le_of_eq ?_)
    show scalarRms volume _ (fun z => u z - (0 : Vec d × ℝ → ℝ) z) = _
    simp only [Pi.zero_apply, sub_zero]
  have hpu : ∀ j, scalarRms volume (parabolicCylinder d (ρ j)) (evalSpaceTime (P j)) ≤
      scalarRms volume (parabolicCylinder d (ρ j)) u +
        caloricFlatness A (k + 1) u (ρ j) := fun j => by
    rw [← hPmin j]; exact scalarRms_le_add_of_sub_gen (hmemu j) (hmemp j _)
  have hup : ∀ j, scalarRms volume (parabolicCylinder d (ρ j)) u ≤
      caloricFlatness A (k + 1) u (ρ j) +
        scalarRms volume (parabolicCylinder d (ρ j)) (evalSpaceTime (P j)) := fun j => by
    have h := scalarRms_add_le_of_memLp (f := fun z => u z - evalSpaceTime (P j) z)
      (g := evalSpaceTime (P j)) ((hmemu j).sub (hmemp j _)) (hmemp j (ρ j))
    rw [show (fun z => u z - evalSpaceTime (P j) z + evalSpaceTime (P j) z) = u from
      funext fun z => by ring, hPmin j] at h
    exact h
  -- the quantities of the print
  obtain ⟨E, hEdef⟩ : ∃ E : ℕ → ℝ,
      E = fun j => (ρ j ^ (k + 1))⁻¹ * caloricFlatness A (k + 1) u (ρ j) := ⟨_, rfl⟩
  have hE : ∀ j, E j = (ρ j ^ (k + 1))⁻¹ * caloricFlatness A (k + 1) u (ρ j) := fun j => by
    rw [hEdef]
  obtain ⟨a', hadef⟩ : ∃ a' : ℕ → ℝ, a' = fun j => ρ j ^ (-((k : ℝ) + 1 + δ)) *
      scalarRms volume (parabolicCylinder d (ρ j)) (evalSpaceTime (P j)) := ⟨_, rfl⟩
  have ha : ∀ j, a' j = (ρ j ^ (k + 1))⁻¹ * ρ j ^ (-δ) *
      scalarRms volume (parabolicCylinder d (ρ j)) (evalSpaceTime (P j)) := fun j => by
    simp only [hadef]
    rw [rpow_neg_natSucc_add (hρ0 j)]
  have hE0 : ∀ j, 0 ≤ E j := fun j => by
    rw [hE]; exact mul_nonneg (inv_nonneg.2 (pow_pos (hρ0 j) _).le) (hFnn j)
  have ha0 : ∀ j, 0 ≤ a' j := fun j => by
    rw [ha]
    exact mul_nonneg (mul_nonneg (inv_nonneg.2 (pow_pos (hρ0 j) _).le) (hρδ0 j))
      (Real.sqrt_nonneg _)
  have hEg : ∀ j, E j ≤ (ρ j ^ (k + 1))⁻¹ * scalarRms volume (parabolicCylinder d (ρ j)) u :=
    fun j => by
      rw [hE]; exact mul_le_mul_of_nonneg_left (hFu j) (inv_nonneg.2 (pow_pos (hρ0 j) _).le)
  have hEt : Tendsto E atTop (𝓝 0) := squeeze_zero hE0 hEg hg
  have hasum : Summable a' := by
    refine Summable.of_nonneg_of_le ha0 (fun j => ?_) (hgeo.mul_left (2 * B))
    have h1 : scalarRms volume (parabolicCylinder d (ρ j)) (evalSpaceTime (P j)) ≤
        2 * scalarRms volume (parabolicCylinder d (ρ j)) u := by linarith [hpu j, hFu j]
    rw [ha]
    calc (ρ j ^ (k + 1))⁻¹ * ρ j ^ (-δ) *
          scalarRms volume (parabolicCylinder d (ρ j)) (evalSpaceTime (P j))
        ≤ (ρ j ^ (k + 1))⁻¹ * ρ j ^ (-δ) * (2 * scalarRms volume (parabolicCylinder d (ρ j)) u) :=
          mul_le_mul_of_nonneg_left h1
            (mul_nonneg (inv_nonneg.2 (pow_pos (hρ0 j) _).le) (hρδ0 j))
      _ = 2 * ρ j ^ (-δ) * ((ρ j ^ (k + 1))⁻¹ * scalarRms volume (parabolicCylinder d (ρ j)) u) :=
          by ring
      _ ≤ 2 * ρ j ^ (-δ) * B := mul_le_mul_of_nonneg_left (hgB j) (by linarith [hρδ0 j])
      _ = 2 * B * ρ j ^ (-δ) := by ring
  -- (3.56)
  have h356 : ∀ j, E j ≤ 1 / 2 * E (j + 1) + C₅ * (θ ^ (k + 1))⁻¹ * a' (j + 1) := fun j => by
    have hH := H50 (ρ (j + 1)) (hρr₀ _) u (hsol _ (hρ0 _))
    rw [← hρθ j] at hH
    have hexp : θ ^ (((k + 1 : ℕ) : ℝ) + 1 - δ / 2) ≤ θ ^ (k + 1) := by
      rw [show ((k + 1 : ℕ) : ℝ) + 1 - δ / 2 = ((k + 1 : ℕ) : ℝ) + (1 - δ / 2) by ring,
        Real.rpow_add hθ0, Real.rpow_natCast]
      exact mul_le_of_le_one_right hT.le (Real.rpow_le_one hθ0.le hθ1.le (by linarith))
    have hsmall : C₅ * ρ (j + 1) ^ (-δ) ≤ 1 / 4 * θ ^ (k + 1) := by
      have h1 : ρ (j + 1) ^ (-δ) ≤ r₀ ^ (-δ) :=
        Real.rpow_le_rpow_of_nonpos hr₀ (hρr₀ _) (by linarith)
      have h2 : C₅ * r₀ ^ (-δ) ≤ 1 / 4 * θ ^ (k + 1) := by
        have := mul_le_mul_of_nonneg_right hs55 hT.le
        rwa [show C₅ * (θ ^ (k + 1))⁻¹ * r₀ ^ (-δ) * θ ^ (k + 1) = C₅ * r₀ ^ (-δ) by
          field_simp] at this
      exact (mul_le_mul_of_nonneg_left h1 hC₅).trans h2
    have hF1 := hFnn (j + 1)
    have t1 : 1 / 4 * θ ^ (((k + 1 : ℕ) : ℝ) + 1 - δ / 2) * caloricFlatness A (k + 1) u (ρ (j + 1))
        ≤ 1 / 4 * θ ^ (k + 1) * caloricFlatness A (k + 1) u (ρ (j + 1)) :=
      mul_le_mul_of_nonneg_right (by linarith) hF1
    have t2 := mul_le_mul_of_nonneg_left (hup (j + 1)) (mul_nonneg hC₅ (hρδ0 (j + 1)))
    have t3 := mul_le_mul_of_nonneg_right hsmall hF1
    have key : caloricFlatness A (k + 1) u (ρ j) ≤
        θ ^ (k + 1) * (1 / 2 * caloricFlatness A (k + 1) u (ρ (j + 1))) +
          C₅ * ρ (j + 1) ^ (-δ) *
            scalarRms volume (parabolicCylinder d (ρ (j + 1))) (evalSpaceTime (P (j + 1))) := by
      nlinarith
    have hS := (pow_pos (hρ0 (j + 1)) (k + 1)).ne'
    rw [hE j, hE (j + 1), ha (j + 1), hpw j]
    calc (θ ^ (k + 1) * ρ (j + 1) ^ (k + 1))⁻¹ * caloricFlatness A (k + 1) u (ρ j)
        ≤ (θ ^ (k + 1) * ρ (j + 1) ^ (k + 1))⁻¹ *
            (θ ^ (k + 1) * (1 / 2 * caloricFlatness A (k + 1) u (ρ (j + 1))) +
              C₅ * ρ (j + 1) ^ (-δ) *
                scalarRms volume (parabolicCylinder d (ρ (j + 1))) (evalSpaceTime (P (j + 1)))) :=
          mul_le_mul_of_nonneg_left key (inv_nonneg.2 (mul_pos hT (pow_pos (hρ0 _) _)).le)
      _ = _ := by field_simp
  -- (3.57)
  have hpart : ∀ m n, ∑ i ∈ Finset.range n, E (i + m) ≤
      E (n + m) + 2 * (C₅ * (θ ^ (k + 1))⁻¹) * ∑' i, a' (i + (m + 1)) := by
    intro m n
    have hA := (summable_nat_add_iff (m + 1)).2 hasum
    have h1 : ∑ i ∈ Finset.range n, E (i + m) ≤ ∑ i ∈ Finset.range n,
        (1 / 2 * E (i + m + 1) + C₅ * (θ ^ (k + 1))⁻¹ * a' (i + m + 1)) :=
      Finset.sum_le_sum fun i _ => h356 (i + m)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1
    have h2 : ∑ i ∈ Finset.range n, E (i + m + 1) ≤
        ∑ i ∈ Finset.range n, E (i + m) + E (n + m) := by
      have e1 := Finset.sum_range_succ' (fun i => E (i + m)) n
      have e2 := Finset.sum_range_succ (fun i => E (i + m)) n
      have e3 : ∑ i ∈ Finset.range n, E (i + m + 1) = ∑ i ∈ Finset.range n, E (i + 1 + m) :=
        Finset.sum_congr rfl fun i _ => by rw [add_right_comm]
      have := hE0 (0 + m)
      linarith
    have h3 : ∑ i ∈ Finset.range n, a' (i + m + 1) ≤ ∑' i, a' (i + (m + 1)) := by
      rw [Finset.sum_congr rfl fun i _ => by rw [add_assoc]]
      exact hA.sum_le_tsum _ (fun i _ => ha0 _)
    have hc : 0 ≤ C₅ * (θ ^ (k + 1))⁻¹ := mul_nonneg hC₅ (inv_nonneg.2 hT.le)
    linarith [mul_le_mul_of_nonneg_left h3 hc]
  have hEs : Summable E := by
    have h := summable_of_sum_range_le (f := fun i => E (i + 0)) (c := B +
      2 * (C₅ * (θ ^ (k + 1))⁻¹) * ∑' i, a' (i + (0 + 1))) (fun n => hE0 _)
      (fun n => (hpart 0 n).trans (by linarith [(hEg (n + 0)).trans (hgB (n + 0))]))
    simpa only [add_zero] using h
  have h357 : ∀ m, ∑' i, E (i + m) ≤ 2 * (C₅ * (θ ^ (k + 1))⁻¹) * ∑' i, a' (i + (m + 1)) := by
    intro m
    have ht : Tendsto (fun n => E (n + m) + 2 * (C₅ * (θ ^ (k + 1))⁻¹) * ∑' i, a' (i + (m + 1)))
        atTop (𝓝 (0 + 2 * (C₅ * (θ ^ (k + 1))⁻¹) * ∑' i, a' (i + (m + 1)))) :=
      (hEt.comp (tendsto_add_atTop_nat m)).add tendsto_const_nhds
    rw [zero_add] at ht
    exact le_of_tendsto_of_tendsto' ((summable_nat_add_iff m).2 hEs).hasSum.tendsto_sum_nat ht
      (hpart m)
  -- (3.58): `|∇^{k+1} p_j| ≤ C r_j^{-(k+1)} ‖p_j‖ → 0`
  obtain ⟨D, hDdef⟩ : ∃ D : ℕ → ℝ,
      D = fun j => scalarRms volume (parabolicCylinder d 1) (parabolicPart (P j) (k + 1)) :=
    ⟨_, rfl⟩
  have hD : ∀ j, D j = scalarRms volume (parabolicCylinder d 1) (parabolicPart (P j) (k + 1)) :=
    fun j => by rw [hDdef]
  have hD0 : ∀ j, 0 ≤ D j := fun j => by rw [hD]; exact Real.sqrt_nonneg _
  have hhom : ∀ (Q : MvPolynomial (Option (Fin d)) ℝ) (t : ℝ), 0 < t →
      scalarRms volume (parabolicCylinder d t) (parabolicPart Q (k + 1)) =
        t ^ (k + 1) * scalarRms volume (parabolicCylinder d 1) (parabolicPart Q (k + 1)) :=
    fun Q t ht => scalarRms_parabolicCylinder_homogeneous
      (fun l z => parabolicPart_dilate Q (k + 1) l z) ht
  have hDp : ∀ j, D j ≤ (ρ j ^ (k + 1))⁻¹ *
      (Cp * scalarRms volume (parabolicCylinder d (ρ j)) (evalSpaceTime (P j))) := fun j => by
    have h := hCp A hAs hbA (k + 1) (P j) (hPmem j) (ρ j) (hρ0 j)
    rw [hhom _ _ (hρ0 j), ← hD] at h
    rw [le_inv_mul_iff₀ (pow_pos (hρ0 j) _)]
    exact h
  have hDt : Tendsto D atTop (𝓝 0) := by
    have h := hg.const_mul (2 * Cp)
    rw [mul_zero] at h
    refine squeeze_zero hD0 (fun j => (hDp j).trans ?_) h
    have h1 : scalarRms volume (parabolicCylinder d (ρ j)) (evalSpaceTime (P j)) ≤
        2 * scalarRms volume (parabolicCylinder d (ρ j)) u := by linarith [hpu j, hFu j]
    calc (ρ j ^ (k + 1))⁻¹ *
          (Cp * scalarRms volume (parabolicCylinder d (ρ j)) (evalSpaceTime (P j)))
        ≤ (ρ j ^ (k + 1))⁻¹ * (Cp * (2 * scalarRms volume (parabolicCylinder d (ρ j)) u)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hCp0)
            (inv_nonneg.2 (pow_pos (hρ0 j) _).le)
      _ = 2 * Cp * ((ρ j ^ (k + 1))⁻¹ * scalarRms volume (parabolicCylinder d (ρ j)) u) := by ring
  obtain ⟨BD, hBD⟩ := hDt.bddAbove_range
  -- Step 2: `|∇^{k+1}(p_j - p_{j+1})| ≤ C' (E_j + E_{j+1})`
  obtain ⟨C', hC'⟩ : ∃ C' : ℝ,
      C' = Cp * (1 + Real.sqrt ((1 / θ) ^ (d + 2)) * (θ ^ (k + 1))⁻¹) := ⟨_, rfl⟩
  have hc1 : 0 ≤ Real.sqrt ((1 / θ) ^ (d + 2)) * (θ ^ (k + 1))⁻¹ :=
    mul_nonneg (Real.sqrt_nonneg _) (inv_nonneg.2 hT.le)
  have hC'0 : 0 ≤ C' := by rw [hC']; positivity
  have hmempart : ∀ j l t, MemLp (parabolicPart (P j) l) 2
      (volume.restrict (parabolicCylinder d t)) := fun j l t => memLp_parabolicPart _ _ _
  have hdiff : ∀ j, scalarRms volume (parabolicCylinder d 1)
      (fun z => parabolicPart (P j) (k + 1) z - parabolicPart (P (j + 1)) (k + 1) z) ≤
        C' * (E j + E (j + 1)) := fun j => by
    have hsub : parabolicPart (P j - P (j + 1)) (k + 1) =
        fun z => parabolicPart (P j) (k + 1) z - parabolicPart (P (j + 1)) (k + 1) z :=
      funext fun z => parabolicPart_sub (hPdeg j) (hPdeg (j + 1)) le_rfl z
    have he : evalSpaceTime (P j - P (j + 1)) =
        fun z => evalSpaceTime (P j) z - evalSpaceTime (P (j + 1)) z :=
      funext fun z => by simp only [evalSpaceTime, map_sub]
    have hmemsub : evalSpaceTime (P j - P (j + 1)) ∈ caloricPolys A (k + 1) := by
      rw [he]; exact sub_mem_caloricPolys (hPmem j) (hPmem (j + 1))
    have h := hCp A hAs hbA (k + 1) _ hmemsub (ρ j) (hρ0 j)
    rw [hhom _ _ (hρ0 j), hsub, he] at h
    -- `‖p_j - p_{j+1}‖_{Q_{r_j}} ≤ ‖u - p_{j+1}‖_{Q_{r_j}} + ‖u - p_j‖_{Q_{r_j}}`
    have h2 : scalarRms volume (parabolicCylinder d (ρ j))
        (fun z => evalSpaceTime (P j) z - evalSpaceTime (P (j + 1)) z) ≤
          Real.sqrt ((1 / θ) ^ (d + 2)) * caloricFlatness A (k + 1) u (ρ (j + 1)) +
            caloricFlatness A (k + 1) u (ρ j) := by
      have e : (fun z => evalSpaceTime (P j) z - evalSpaceTime (P (j + 1)) z) =
          fun z => (u z - evalSpaceTime (P (j + 1)) z) - (u z - evalSpaceTime (P j) z) :=
        funext fun z => by ring
      rw [e]
      refine (scalarRms_sub_le_of_memLp ((hmemu j).sub (hmemp _ _))
        ((hmemu j).sub (hmemp _ _))).trans (add_le_add ?_ (le_of_eq (hPmin j)))
      have hv := scalarRms_parabolicCylinder_le (f := fun z => u z - evalSpaceTime (P (j + 1)) z)
        (hρ0 j) (hρmono j) ((hmemu (j + 1)).sub (hmemp (j + 1) (ρ (j + 1))))
      rwa [hratio, hPmin] at hv
    have hDd : scalarRms volume (parabolicCylinder d 1)
        (fun z => parabolicPart (P j) (k + 1) z - parabolicPart (P (j + 1)) (k + 1) z) ≤
          (ρ j ^ (k + 1))⁻¹ * (Cp * (Real.sqrt ((1 / θ) ^ (d + 2)) *
            caloricFlatness A (k + 1) u (ρ (j + 1)) + caloricFlatness A (k + 1) u (ρ j))) := by
      rw [le_inv_mul_iff₀ (pow_pos (hρ0 j) _)]
      exact h.trans (mul_le_mul_of_nonneg_left h2 hCp0)
    have hS := (pow_pos (hρ0 (j + 1)) (k + 1)).ne'
    have e : (ρ j ^ (k + 1))⁻¹ * (Cp * (Real.sqrt ((1 / θ) ^ (d + 2)) *
        caloricFlatness A (k + 1) u (ρ (j + 1)) + caloricFlatness A (k + 1) u (ρ j))) =
          Cp * (E j + Real.sqrt ((1 / θ) ^ (d + 2)) * (θ ^ (k + 1))⁻¹ * E (j + 1)) := by
      rw [hE j, hE (j + 1), hpw j]
      field_simp
      ring
    rw [e] at hDd
    refine hDd.trans ?_
    rw [hC']
    nlinarith [mul_nonneg hCp0 (mul_nonneg hc1 (hE0 j)), mul_nonneg hCp0 (hE0 (j + 1))]
  -- the sum: `|∇^{k+1} p_m| ≤ ∑_{j ≥ m} |∇^{k+1}(p_j - p_{j+1})|`, with (3.58)
  have htri : ∀ j, D j ≤ scalarRms volume (parabolicCylinder d 1)
      (fun z => parabolicPart (P j) (k + 1) z - parabolicPart (P (j + 1)) (k + 1) z) +
        D (j + 1) := fun j => by
    have h := scalarRms_add_le_of_memLp
      (f := fun z => parabolicPart (P j) (k + 1) z - parabolicPart (P (j + 1)) (k + 1) z)
      (g := parabolicPart (P (j + 1)) (k + 1)) ((hmempart _ _ _).sub (hmempart _ _ _))
      (hmempart (j + 1) (k + 1) 1)
    rw [show (fun z => parabolicPart (P j) (k + 1) z - parabolicPart (P (j + 1)) (k + 1) z +
      parabolicPart (P (j + 1)) (k + 1) z) = parabolicPart (P j) (k + 1) from
        funext fun z => by ring] at h
    rw [hD, hD]
    exact h
  have hDsum : ∀ m, D m ≤ 2 * C' * ∑' i, E (i + m) := by
    intro m
    have hsm := (summable_nat_add_iff m).2 hEs
    have hb : ∀ n, D m ≤ 2 * C' * ∑' i, E (i + m) + D (n + m) := by
      intro n
      have htel : D m ≤ ∑ i ∈ Finset.range n, C' * (E (i + m) + E (i + m + 1)) + D (n + m) := by
        induction n with
        | zero => rw [Finset.sum_range_zero, zero_add, zero_add]
        | succ n ih =>
          rw [Finset.sum_range_succ, show n + 1 + m = n + m + 1 by ring]
          linarith [htri (n + m), hdiff (n + m)]
      have h1 : ∑ i ∈ Finset.range n, E (i + m) ≤ ∑' i, E (i + m) :=
        hsm.sum_le_tsum _ (fun i _ => hE0 _)
      have h2 : ∑ i ∈ Finset.range n, E (i + m + 1) ≤ ∑' i, E (i + m) := by
        have e1 := Finset.sum_range_succ' (fun i => E (i + m)) n
        have e3 : ∑ i ∈ Finset.range n, E (i + m + 1) = ∑ i ∈ Finset.range n, E (i + 1 + m) :=
          Finset.sum_congr rfl fun i _ => by rw [add_right_comm]
        have := hE0 (0 + m)
        have h4 : ∑ i ∈ Finset.range (n + 1), E (i + m) ≤ ∑' i, E (i + m) :=
          hsm.sum_le_tsum _ (fun i _ => hE0 _)
        linarith
      rw [← Finset.mul_sum, Finset.sum_add_distrib] at htel
      nlinarith [mul_le_mul_of_nonneg_left (add_le_add h1 h2) hC'0]
    have ht : Tendsto (fun n => 2 * C' * ∑' i, E (i + m) + D (n + m)) atTop
        (𝓝 (2 * C' * ∑' i, E (i + m) + 0)) :=
      tendsto_const_nhds.add (hDt.comp (tendsto_add_atTop_nat m))
    rw [add_zero] at ht
    exact ge_of_tendsto' ht hb
  -- `|∇^{k+1} p_m| ≤ K ∑_{j > m} r_j^{-(k+1+δ)} ‖p_j‖`, with (3.57)
  set K := caloric360Constant d k Cp θ C₅ with hKdef
  have hK0 : 0 ≤ K := by
    rw [hKdef, caloric360Constant, ← hC']
    exact mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg hC₅ (inv_nonneg.2 hT.le))) hC'0
  have hDa : ∀ m, D m ≤ K * ∑' i, a' (i + (m + 1)) := fun m => by
    refine (hDsum m).trans ?_
    calc 2 * C' * ∑' i, E (i + m)
        ≤ 2 * C' * (2 * (C₅ * (θ ^ (k + 1))⁻¹) * ∑' i, a' (i + (m + 1))) :=
          mul_le_mul_of_nonneg_left (h357 m) (by linarith)
      _ = K * ∑' i, a' (i + (m + 1)) := by rw [hKdef, caloric360Constant, ← hC']; ring
  -- `p_j = π_k p_j + (p_j - π_k p_j)`
  obtain ⟨b, hbdef⟩ : ∃ b : ℕ → ℝ, b = fun j => ρ j ^ (-((k : ℝ) + 1 + δ)) *
      scalarRms volume (parabolicCylinder d (ρ j))
        (fun z => ∑ l ∈ Finset.range (k + 1), parabolicPart (P j) l z) := ⟨_, rfl⟩
  have hb : ∀ j, b j = (ρ j ^ (k + 1))⁻¹ * ρ j ^ (-δ) * scalarRms volume
      (parabolicCylinder d (ρ j)) (fun z => ∑ l ∈ Finset.range (k + 1), parabolicPart (P j) l z) :=
    fun j => by simp only [hbdef]; rw [rpow_neg_natSucc_add (hρ0 j)]
  have hπ : ∀ j, (fun z => ∑ l ∈ Finset.range (k + 1), parabolicPart (P j) l z) =
      fun z => evalSpaceTime (P j) z - parabolicPart (P j) (k + 1) z := fun j => funext fun z => by
    rw [evalSpaceTime_eq_sum_parabolicPart (hPdeg j) z, Finset.sum_range_succ _ (k + 1)]
    ring
  have hb0 : ∀ j, 0 ≤ b j := fun j => by
    rw [hb]
    exact mul_nonneg (mul_nonneg (inv_nonneg.2 (pow_pos (hρ0 j) _).le) (hρδ0 j))
      (Real.sqrt_nonneg _)
  have hpartρ : ∀ j, (ρ j ^ (k + 1))⁻¹ * ρ j ^ (-δ) *
      scalarRms volume (parabolicCylinder d (ρ j)) (parabolicPart (P j) (k + 1)) =
        ρ j ^ (-δ) * D j := fun j => by
    have := (pow_pos (hρ0 j) (k + 1)).ne'
    rw [hhom _ _ (hρ0 j), ← hD]
    field_simp
  have hab : ∀ j, a' j ≤ b j + ρ j ^ (-δ) * D j := fun j => by
    have h := scalarRms_add_le_of_memLp
      (f := fun z => ∑ l ∈ Finset.range (k + 1), parabolicPart (P j) l z)
      (g := parabolicPart (P j) (k + 1)) (by rw [hπ]; exact (hmemp _ _).sub (hmempart _ _ _))
      (hmempart j (k + 1) (ρ j))
    rw [show (fun z => ∑ l ∈ Finset.range (k + 1), parabolicPart (P j) l z +
      parabolicPart (P j) (k + 1) z) = evalSpaceTime (P j) from funext fun z => by
        rw [evalSpaceTime_eq_sum_parabolicPart (hPdeg j) z, Finset.sum_range_succ _ (k + 1)]] at h
    rw [ha, hb, ← hpartρ, ← mul_add]
    exact mul_le_mul_of_nonneg_left h
      (mul_nonneg (inv_nonneg.2 (pow_pos (hρ0 j) _).le) (hρδ0 j))
  have hba : ∀ j, b j ≤ a' j + ρ j ^ (-δ) * D j := fun j => by
    have h := scalarRms_sub_le_of_memLp (hmemp j (ρ j)) (hmempart j (k + 1) (ρ j))
    rw [ha, hb, ← hpartρ, hπ, ← mul_add]
    exact mul_le_mul_of_nonneg_left h
      (mul_nonneg (inv_nonneg.2 (pow_pos (hρ0 j) _).le) (hρδ0 j))
  have hρD : Summable (fun j => ρ j ^ (-δ) * D j) :=
    Summable.of_nonneg_of_le (fun j => mul_nonneg (hρδ0 j) (hD0 j))
      (fun j => mul_le_mul_of_nonneg_left (hBD ⟨j, rfl⟩) (hρδ0 j)) (hgeo.mul_right BD)
  have hbsum : Summable b :=
    Summable.of_nonneg_of_le hb0 hba (hasum.add hρD)
  -- (3.59)
  have h359 : ∀ (n : ℕ) (S : ℝ), (∀ i, D (i + n) ≤ S) →
      ∑' i, ρ (i + n) ^ (-δ) * D (i + n) ≤ S * (r₀ ^ (-δ) / (1 - θ ^ δ)) := by
    intro n S hS
    have hS0 : 0 ≤ S := (hD0 _).trans (hS 0)
    have hg' : Summable (fun i => S * r₀ ^ (-δ) * (θ ^ δ) ^ i) :=
      (summable_geometric_of_lt_one hq0 hq1).mul_left _
    refine (Summable.tsum_le_tsum (fun i => ?_) ((summable_nat_add_iff n).2 hρD) hg').trans
      (le_of_eq ?_)
    · rw [hρδ, mul_comm (r₀ ^ (-δ) * _), mul_assoc]
      refine mul_le_mul (hS i) (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hq0 hq1.le (Nat.le_add_right i n)) (Real.rpow_nonneg hr₀.le _))
        (mul_nonneg (Real.rpow_nonneg hr₀.le _) (pow_nonneg hq0 _)) hS0
    · rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1, div_eq_mul_inv]
      ring
  -- (3.60), by the supremum over `j ≥ m` and reabsorption
  have h360 : ∀ m, D m ≤ 2 * K * ∑' i, b (i + m) := by
    intro m
    have hSb : BddAbove (range fun i => D (i + m)) :=
      ⟨BD, by rintro _ ⟨i, rfl⟩; exact hBD ⟨i + m, rfl⟩⟩
    set S := ⨆ i, D (i + m) with hS
    have hDS : ∀ n, m ≤ n → D n ≤ S := fun n hn => by
      have h : D (n - m + m) ≤ S := le_ciSup hSb (n - m)
      rwa [Nat.sub_add_cancel hn] at h
    have hBt : ∀ i, ∑' j, b (j + (i + m + 1)) ≤ ∑' j, b (j + (m + 1)) := fun i => by
      rw [show i + m + 1 = m + 1 + i by ring]
      exact tsum_nat_add_add_le hb0 hbsum (m + 1) i
    have hstep : ∀ i, D (i + m) ≤ K * ∑' j, b (j + (m + 1)) + 1 / 2 * S := fun i => by
      have hA : ∑' j, a' (j + (i + m + 1)) ≤
          ∑' j, b (j + (i + m + 1)) + S * (r₀ ^ (-δ) / (1 - θ ^ δ)) := by
        refine (Summable.tsum_le_tsum (fun j => hab _) ((summable_nat_add_iff _).2 hasum)
          (((summable_nat_add_iff _).2 hbsum).add ((summable_nat_add_iff _).2 hρD))).trans ?_
        rw [Summable.tsum_add ((summable_nat_add_iff _).2 hbsum)
          ((summable_nat_add_iff _).2 hρD)]
        exact add_le_add le_rfl (h359 _ S fun j => hDS _ (by omega))
      have h1 := (hDa (i + m)).trans (mul_le_mul_of_nonneg_left hA hK0)
      have h2 := mul_le_mul_of_nonneg_left (hBt i) hK0
      have hS0 : 0 ≤ S := (hD0 _).trans (hDS m le_rfl)
      have h3 : K * (S * (r₀ ^ (-δ) / (1 - θ ^ δ))) ≤ 1 / 2 * S := by
        rw [mul_comm S, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hs59 hS0
      linarith [mul_add K (∑' j, b (j + (i + m + 1))) (S * (r₀ ^ (-δ) / (1 - θ ^ δ)))]
    have hSle : S ≤ K * ∑' j, b (j + (m + 1)) + 1 / 2 * S := ciSup_le hstep
    have hDm : D m ≤ S := hDS m le_rfl
    have hmono := tsum_nat_add_add_le hb0 hbsum m 1
    linarith [mul_le_mul_of_nonneg_left hmono hK0]
  -- the conclusions, in the notation of the statement
  refine ⟨P, fun j => ⟨hPdeg j, hPmem j, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [← hρj]; exact hPmin j
  · rw [hρ] at hEdef; rw [← hEdef]; exact hEs
  · rw [hρ] at hadef; rw [← hadef]; exact hasum
  · rw [hρ] at hbdef; rw [← hbdef]; exact hbsum
  · intro j
    have h := h356 j
    rw [hE, hE, hadef, hρ] at h
    exact h
  · intro m
    have h := h357 m
    rw [hEdef, hadef, hρ] at h
    exact h
  · rw [hDdef] at hDt; exact hDt
  · intro m
    have h := h360 m
    rw [hD, hbdef, hρ] at h
    exact h

end QSH
