import QuantitativeStochasticHomogenization.Ch03.Sec05.GrowthIterationHalfBall

/-!
# Step 3 of the proof of (3.47) on a family of sets, for the half balls (plan row H11a2)

Armstrong–Kuusi–Mourrat, proof of Theorem 3.38 (AKM 7962-7963: it "follows closely that of
Theorem 3.8"), Step 3 of the proof of (3.47) (AKM 6263-6459, (3.61)–(3.71)) on a `Family347`,
for the half balls `E_r = B_r ∩ H_e` (`family347_halfBall`). The library model is the second
half of Ch03/Sec03/GrowthIterationHigher.lean (`exists_limit_homogeneousHarmonic`,
`increment_362`, `step_371`, `exists_homogeneous_growth`), step by step, with the three facts of
`Family347` in place of the ball lemmas; the ω(m) iteration `iteration_361_369`
(GrowthIteration.lean) is used as it is.

* `exists_limit_homogeneousHarmonic_family`: the Cauchy limit (3.70) for `‖·‖_{L̲²(E_1)}`; the
  coordinates are injective by G10 (`eq_zero_of_mem_harmonicPolys_of_ae_restrict`), since `E_1`
  contains a nonempty open set.
* `increment_362`, `step_371`, `exists_homogeneous_growth` on the family;
  `iteration_361_369_data`: the ω(m) iteration with the extra term of the data (below).
* `halfBall_open_vol`: the half balls satisfy the two extra hypotheses of
  `exists_homogeneous_growth` (`E_1` open and nonempty, `|E_1| > 0`).

Filled gap (G9: the data term of (3.146), GrowthIterationHalfSpace.lean): Steps 1–2
(`steps_12_347`) give (3.64) with the extra term `C₁ (1 − θ^{1+δ})^{−1} r_m^{−δ}`. In Step 3 it is
put into the input of `iteration_361_369` as an extra growth `y_j = r_j^k` of the degree-`k`
part: with `x'_k(j) = x_k(j) + r_j^k`, `Σ_i θ^{(k+1+δ)i} r_{j+i}^k = r_j^k (1 − θ^{1+δ})^{−1}`
turns the extra term into the form (3.64) of the library, (3.65) still holds
(`θ^k r_{j+1}^k = r_j^k`), and the bound `x'_h ⩽ B' r_j^{k+1}` holds with `B' = B + 1`; the
conclusions (3.69) for `Ẽ_k` and for `h < k` are those for `x`.
-/

open MeasureTheory Filter Set Topology MvPolynomial

noncomputable section

namespace QSH

namespace HalfSpace347

open HalfSpace338 (eq_zero_of_mem_harmonicPolys_of_ae_restrict)

variable {d : ℕ} {E : ℝ → Set (Vec d)} {D : ℝ}

theorem memLp_of_mem_homogeneousHarmonic_family (hE : Family347 E D) {A : Mat d} {k : ℕ}
    {f : Vec d → ℝ} (hf : f ∈ homogeneousHarmonic A k) (r : ℝ) :
    MemLp f 2 (volume.restrict (E r)) := by
  obtain ⟨-, P, -, hfP⟩ := hf
  rw [funext hfP]
  exact hE.memLp P r

/-- **Limits in `homogeneousHarmonic A k` for `‖·‖_{L̲²(E_1)}`** (as
`exists_limit_homogeneousHarmonic`): if `E_1` contains a nonempty open set and `|E_1| > 0`, a
geometric Cauchy sequence converges, with the tail bound. -/
theorem exists_limit_homogeneousHarmonic_family (hE : Family347 E D)
    (hE1 : ∃ U, IsOpen U ∧ U.Nonempty ∧ U ⊆ E 1) (hvol : 0 < volume.real (E 1))
    (A : Mat d) (k : ℕ) {q : ℕ → Vec d → ℝ}
    (hq : ∀ m, q m ∈ homogeneousHarmonic A k) {B ρ : ℝ} (hρ1 : ρ < 1)
    (hinc : ∀ m, scalarRms volume (E 1) (fun x => q m x - q (m + 1) x) ≤ B * ρ ^ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ Q ∈ homogeneousHarmonic A k, ∀ m,
      scalarRms volume (E 1) (fun x => q m x - Q x) ≤ C * (B * ρ ^ m / (1 - ρ)) := by
  classical
  have := finiteDimensional_homogeneousHarmonic A k
  set V := homogeneousHarmonic A k with hV
  set b := Module.finBasis ℝ V
  set μ := volume.restrict (E 1) with hμ
  let L : (Fin (Module.finrank ℝ V) → ℝ) →ₗ[ℝ] (Vec d → ℝ) :=
    V.subtype.comp b.equivFun.symm.toLinearMap
  have hLV : ∀ c, L c ∈ V := fun c => Submodule.coe_mem _
  have hmemL : ∀ c, MemLp (L c) 2 μ := fun c =>
    memLp_of_mem_homogeneousHarmonic_family hE (hLV c) 1
  let T : (Fin (Module.finrank ℝ V) → ℝ) →ₗ[ℝ] Lp ℝ 2 μ :=
    { toFun := fun c => (hmemL c).toLp _
      map_add' := fun c c' => by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (Eventually.of_forall fun x => by rw [map_add])
      map_smul' := fun a c => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (Eventually.of_forall fun x => by rw [map_smul]) }
  have hTc : ∀ c, T c = (hmemL c).toLp _ := fun c => rfl
  obtain ⟨U, hU, hUne, hUE⟩ := hE1
  have hker : LinearMap.ker T = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    have hae : ∀ᵐ x ∂μ, L c x = 0 := by
      have h1 := MemLp.coeFn_toLp (hmemL c)
      rw [← hTc, hc] at h1
      filter_upwards [h1.symm.trans (Lp.coeFn_zero _ _ _)] with x hx
      exact hx
    have hae' : L c =ᵐ[volume.restrict U] 0 := ae_restrict_of_ae_restrict_of_subset hUE hae
    have h0 := eq_zero_of_mem_harmonicPolys_of_ae_restrict (hLV c).1 hU hUne hae'
    have h1 : b.equivFun.symm c = 0 := Subtype.ext h0
    have h2 := congrArg b.equivFun h1
    rwa [LinearEquiv.apply_symm_apply, map_zero] at h2
  obtain ⟨K, hK0, hK⟩ := T.exists_antilipschitzWith hker
  let T' := LinearMap.toContinuousLinearMap T
  set sv := Real.sqrt (volume.real (E 1))⁻¹ with hsv
  have hsv0 : 0 < sv := Real.sqrt_pos.2 (inv_pos.2 hvol)
  have hN : ∀ c, scalarRms volume (E 1) (L c) = sv * ‖T c‖ := fun c => by
    rw [hTc]; exact scalarRms_eq_mul_norm_toLp (hmemL c)
  have hlow : ∀ c, ‖c‖ ≤ K / sv * scalarRms volume (E 1) (L c) := fun c => by
    have h := hK.le_mul_dist c 0
    rw [map_zero, dist_zero_right, dist_zero_right] at h
    rw [hN]
    calc ‖c‖ ≤ K * ‖T c‖ := h
      _ = K / sv * (sv * ‖T c‖) := by field_simp
  have hupp : ∀ c, scalarRms volume (E 1) (L c) ≤ sv * ‖T'‖ * ‖c‖ := fun c => by
    rw [hN, mul_assoc]
    exact mul_le_mul_of_nonneg_left (T'.le_opNorm c) hsv0.le
  set cq : ℕ → (Fin (Module.finrank ℝ V) → ℝ) := fun m => b.equivFun ⟨q m, hq m⟩
  have hqL : ∀ m, L (cq m) = q m := fun m => by
    show ((b.equivFun.symm (b.equivFun ⟨q m, hq m⟩) : V) : Vec d → ℝ) = q m
    rw [LinearEquiv.symm_apply_apply]
  have hdist : ∀ m, dist (cq m) (cq (m + 1)) ≤ (K / sv * B) * ρ ^ m := fun m => by
    rw [dist_eq_norm]
    have e : L (cq m - cq (m + 1)) = q m - q (m + 1) := by
      rw [map_sub, hqL, hqL]
    calc ‖cq m - cq (m + 1)‖ ≤ K / sv * scalarRms volume (E 1) (L (cq m - cq (m + 1))) :=
          hlow _
      _ ≤ K / sv * (B * ρ ^ m) := by
          rw [e]
          exact mul_le_mul_of_nonneg_left (hinc m) (div_nonneg (NNReal.coe_nonneg K) hsv0.le)
      _ = _ := by ring
  obtain ⟨cl, hcl⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ hρ1 hdist)
  refine ⟨sv * ‖T'‖ * (K / sv), mul_nonneg (mul_nonneg hsv0.le (norm_nonneg _))
    (div_nonneg (NNReal.coe_nonneg K) hsv0.le), L cl, hLV _, fun m => ?_⟩
  have h := dist_le_of_le_geometric_of_tendsto _ _ hρ1 hdist hcl m
  rw [dist_eq_norm] at h
  have e : L (cq m - cl) = q m - L cl := by
    rw [map_sub, hqL]
  calc scalarRms volume (E 1) (fun x => q m x - L cl x)
      = scalarRms volume (E 1) (L (cq m - cl)) := congrArg (scalarRms volume (E 1)) e.symm
    _ ≤ sv * ‖T'‖ * ‖cq m - cl‖ := hupp _
    _ ≤ sv * ‖T'‖ * (K / sv * B * ρ ^ m / (1 - ρ)) :=
        mul_le_mul_of_nonneg_left h (mul_nonneg hsv0.le (norm_nonneg _))
    _ = _ := by ring

/-- **(3.62)** on the family (as `increment_362`): along `r_j = r₁ θ^{-j}`, with
`Ẽ_k(r_j) = r_j^{-k} ‖u - π_k p_j‖_{L̲²(E_{r_j})}`, the increment
`‖π_k(p_j - p_{j+1})‖_{L̲²(E_{r_j})} ≤ r_j^k (Ẽ_k(r_j) + θ^{-k} κ Ẽ_k(r_{j+1}))`, `κ = (θ⁻¹)^D`
(triangle inequality), and by (3.27) (`h27`) the same bound, with `C₂ = C (1 + κ θ^{-k})`, for
every homogeneous part of degree `h ≤ k`. -/
theorem increment_362 (hE : Family347 E D) {θ r₁ C27 : ℝ} {k : ℕ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hr₁ : 0 < r₁) (hC27 : 0 ≤ C27)
    (h27 : ∀ Q : MvPolynomial (Fin d) ℝ, Q.totalDegree ≤ k + 1 → ∀ r : ℝ, 0 < r →
      ∑ m ∈ Finset.range (k + 1 + 1), scalarRms volume (E r)
          (fun x => eval x (homogeneousComponent m Q)) ≤
        C27 * scalarRms volume (E r) (fun x => eval x Q))
    {u : Vec d → ℝ} (hmemu : ∀ R : ℝ, 0 < R → MemLp u 2 (volume.restrict (E R)))
    {P : ℕ → MvPolynomial (Fin d) ℝ} :
    ∀ h ≤ k, ∀ j, scalarRms volume (E (r₁ / θ ^ j)) (fun x =>
      eval x (homogeneousComponent h (P j)) - eval x (homogeneousComponent h (P (j + 1)))) ≤
      C27 * (1 + (θ⁻¹) ^ D * θ ^ (-(k : ℝ))) * (r₁ / θ ^ j) ^ (k : ℝ) *
        ((r₁ / θ ^ j) ^ (-(k : ℝ)) * scalarRms volume (E (r₁ / θ ^ j))
            (fun x => u x - eval x (truncPoly k (P j))) +
          (r₁ / θ ^ (j + 1)) ^ (-(k : ℝ)) * scalarRms volume (E (r₁ / θ ^ (j + 1)))
            (fun x => u x - eval x (truncPoly k (P (j + 1))))) := by
  set κ := (θ⁻¹) ^ D with hκ
  have hκ0 : 0 ≤ κ := Real.rpow_nonneg (inv_nonneg.2 hθ0.le) _
  set C2 := C27 * (1 + κ * θ ^ (-(k : ℝ))) with hC2
  have hθn : ∀ s : ℝ, 0 ≤ θ ^ s := fun s => Real.rpow_nonneg hθ0.le s
  set R : ℕ → ℝ := fun j => r₁ / θ ^ j with hRdef
  have hR : ∀ j, 0 < R j := fun j => div_pos hr₁ (pow_pos hθ0 j)
  have hwR : ∀ (s : ℝ) j, 0 ≤ R j ^ s := fun s j => Real.rpow_nonneg (hR j).le s
  have hsucc : ∀ j, θ * R (j + 1) = R j := fun j => by
    simp only [hRdef]; rw [pow_succ]; field_simp
  have hrmono : ∀ j, R j ≤ R (j + 1) := fun j => by
    rw [← hsucc j]; nlinarith [hR (j + 1)]
  have hratio : ∀ j, R (j + 1) / R j = θ⁻¹ := fun j => by
    simp only [hRdef]; rw [pow_succ]; field_simp
  have hRk1 : ∀ j, R (j + 1) ^ (k : ℝ) = R j ^ (k : ℝ) * θ ^ (-(k : ℝ)) := fun j => by
    have h := radius_rpow hθ0 (hR j) (k : ℝ) 1
    rw [pow_one, pow_one] at h
    rw [← h]; congr 1; simp only [hRdef]; rw [pow_succ, div_div]
  have hRkk : ∀ j, R j ^ (k : ℝ) * R j ^ (-(k : ℝ)) = 1 := fun j => by
    rw [← Real.rpow_add (hR j)]; simp
  set Et : ℕ → ℝ := fun j => R j ^ (-(k : ℝ)) * scalarRms volume (E (R j))
    (fun x => u x - eval x (truncPoly k (P j))) with hEt
  have hEt0 : ∀ j, 0 ≤ Et j := fun j => mul_nonneg (hwR _ j) (scalarRms_nonneg _ _)
  have hEtR : ∀ j, scalarRms volume (E (R j))
      (fun x => u x - eval x (truncPoly k (P j))) = R j ^ (k : ℝ) * Et j := fun j => by
    simp only [hEt]; rw [← mul_assoc, hRkk, one_mul]
  have hmemu' : ∀ j, MemLp u 2 (volume.restrict (E (R j))) := fun j => hmemu _ (hR j)
  -- the increments of `π_k p_j`
  have hD : ∀ j, scalarRms volume (E (R j)) (fun x =>
      eval x (truncPoly k (P j) - truncPoly k (P (j + 1)))) ≤
        (1 + κ * θ ^ (-(k : ℝ))) * R j ^ (k : ℝ) * (Et j + Et (j + 1)) := by
    intro j
    have h1 : scalarRms volume (E (R j))
        (fun x => u x - eval x (truncPoly k (P (j + 1)))) ≤
        κ * scalarRms volume (E (R (j + 1)))
          (fun x => u x - eval x (truncPoly k (P (j + 1)))) := by
      have h := hE.ratio (R j) (R (j + 1)) (hR j) (hrmono j)
        (fun x => u x - eval x (truncPoly k (P (j + 1))))
        ((hmemu' (j + 1)).sub (hE.memLp _ _))
      rwa [hratio j, ← hκ] at h
    have h2 : scalarRms volume (E (R j)) (fun x =>
        eval x (truncPoly k (P j) - truncPoly k (P (j + 1)))) ≤
        scalarRms volume (E (R j)) (fun x => u x - eval x (truncPoly k (P (j + 1)))) +
        scalarRms volume (E (R j)) (fun x => u x - eval x (truncPoly k (P j))) := by
      calc _ = scalarRms volume (E (R j)) (fun x =>
            (u x - eval x (truncPoly k (P (j + 1)))) - (u x - eval x (truncPoly k (P j)))) := by
            congr 1; funext x; rw [map_sub]; ring
        _ ≤ _ := scalarRms_sub_le ((hmemu' j).sub (hE.memLp _ _))
            ((hmemu' j).sub (hE.memLp _ _))
    rw [hEtR (j + 1), hRk1 j] at h1
    rw [hEtR j] at h2
    have hp := mul_nonneg (mul_nonneg hκ0 (hθn (-(k : ℝ)))) (mul_nonneg (hwR (k : ℝ) j) (hEt0 j))
    have hq := mul_nonneg (hwR (k : ℝ) j) (hEt0 (j + 1))
    have e : (1 + κ * θ ^ (-(k : ℝ))) * R j ^ (k : ℝ) * (Et j + Et (j + 1)) =
        κ * (R j ^ (k : ℝ) * θ ^ (-(k : ℝ)) * Et (j + 1)) + R j ^ (k : ℝ) * Et j +
          (κ * θ ^ (-(k : ℝ)) * (R j ^ (k : ℝ) * Et j) + R j ^ (k : ℝ) * Et (j + 1)) := by ring
    rw [e]
    linarith
  intro h hh j
  set Dp := truncPoly k (P j) - truncPoly k (P (j + 1))
  have hDdeg : Dp.totalDegree ≤ k + 1 :=
    ((totalDegree_sub _ _).trans
      (max_le (totalDegree_truncPoly k _) (totalDegree_truncPoly k _))).trans (Nat.le_succ k)
  have hsingle := Finset.single_le_sum (f := fun m => scalarRms volume (E (R j))
    (fun x => eval x (homogeneousComponent m Dp)))
    (fun i _ => scalarRms_nonneg _ _) (Finset.mem_range.2 (by omega : h < k + 1 + 1))
  have e : (fun x => eval x (homogeneousComponent h Dp)) = fun x =>
      eval x (homogeneousComponent h (P j)) - eval x (homogeneousComponent h (P (j + 1))) := by
    funext x
    simp only [Dp, map_sub, homogeneousComponent_truncPoly hh]
  beta_reduce at hsingle
  rw [e] at hsingle
  refine (hsingle.trans (h27 Dp hDdeg _ (hR j))).trans ?_
  refine (mul_le_mul_of_nonneg_left (hD j) hC27).trans (le_of_eq ?_)
  simp only [hC2]; ring

/-- **(3.71)** on the family (as `step_371`): with `q ∈ Ā_k` homogeneous of degree `k`, the
bounds (3.69) `Ẽ_k(r_m) ≤ K r_m^{-δ}`, `‖(π_h - π_{h-1}) p_m‖ ≤ K r_m^{k-δ}` (`h < k`) and the
Cauchy tail `‖π_k p_m - π_{k-1} p_m - q‖_{L̲²(E_1)} ≤ C_l L r₁^{-δ} θ^{δm} / (1 - θ^δ)` of (3.70),
splitting `u - q = (u - π_k p_m) + π_{k-1} p_m + ((π_k - π_{k-1}) p_m - q)` gives
`‖u - q‖_{L̲²(E_{r_m})} ≤ M r_m^{k-δ}` along `r_m = r₁ θ^{-m}`. -/
theorem step_371 (hE : Family347 E D) {A : Mat d} {θ δ r₁ K Cl L : ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hδ0 : 0 < δ) (hr₁ : 0 < r₁)
    {u : Vec d → ℝ} (hmemu : ∀ R : ℝ, 0 < R → MemLp u 2 (volume.restrict (E R)))
    {P : ℕ → MvPolynomial (Fin d) ℝ}
    {q : Vec d → ℝ} (hq : q ∈ homogeneousHarmonic A k)
    (hKb' : ∀ m, (r₁ / θ ^ m) ^ (-(k : ℝ)) * scalarRms volume (E (r₁ / θ ^ m))
        (fun x => u x - eval x (truncPoly k (P m))) ≤ K * (r₁ / θ ^ m) ^ (-δ) ∧
      ∀ h < k, scalarRms volume (E (r₁ / θ ^ m))
        (fun x => eval x (homogeneousComponent h (P m))) ≤ K * (r₁ / θ ^ m) ^ ((k : ℝ) - δ))
    (hql : ∀ m, scalarRms volume (E 1) (fun x =>
        eval x (homogeneousComponent k (P m)) - q x) ≤
      Cl * (L * r₁ ^ (-δ) * (θ ^ δ) ^ m / (1 - θ ^ δ))) (m : ℕ) :
    scalarRms volume (E (r₁ / θ ^ m)) (fun x => u x - q x) ≤
      (K + k * K + Cl * (L / (1 - θ ^ δ))) * (r₁ / θ ^ m) ^ ((k : ℝ) - δ) := by
  set R : ℕ → ℝ := fun j => r₁ / θ ^ j with hRdef
  have hR : ∀ j, 0 < R j := fun j => div_pos hr₁ (pow_pos hθ0 j)
  have hwR : ∀ (s : ℝ) j, 0 ≤ R j ^ s := fun s j => Real.rpow_nonneg (hR j).le s
  set τ := θ ^ δ with hτ
  have hτ1 : τ < 1 := Real.rpow_lt_one hθ0.le hθ1 hδ0
  have hRkk : ∀ j, R j ^ (k : ℝ) * R j ^ (-(k : ℝ)) = 1 := fun j => by
    rw [← Real.rpow_add (hR j)]; simp
  have hRδ : ∀ j, R j ^ (-δ) = r₁ ^ (-δ) * τ ^ j := fun j => by
    have h := radius_rpow hθ0 hr₁ (-δ) j
    rw [neg_neg] at h
    exact h
  set Et : ℕ → ℝ := fun j => R j ^ (-(k : ℝ)) * scalarRms volume (E (R j))
    (fun x => u x - eval x (truncPoly k (P j))) with hEt
  have hEtR : ∀ j, scalarRms volume (E (R j))
      (fun x => u x - eval x (truncPoly k (P j))) = R j ^ (k : ℝ) * Et j := fun j => by
    simp only [hEt]; rw [← mul_assoc, hRkk, one_mul]
  have hKb : ∀ m, Et m ≤ K * R m ^ (-δ) ∧ ∀ h < k, scalarRms volume (E (R m))
      (fun x => eval x (homogeneousComponent h (P m))) ≤ K * R m ^ ((k : ℝ) - δ) := hKb'
  have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hk
  have esplit : (fun x => u x - q x) = fun x =>
      ((u x - eval x (truncPoly k (P m))) + eval x (truncPoly (k - 1) (P m))) +
      (eval x (homogeneousComponent k (P m)) - q x) := by
    funext x
    rw [eval_truncPoly, eval_truncPoly, hk1, Finset.sum_range_succ]
    ring
  obtain ⟨-, Qq, hQq, hqe⟩ := hq
  have hmq : MemLp q 2 (volume.restrict (E (R m))) := by
    rw [funext hqe]; exact hE.memLp Qq _
  have hT1 := scalarRms_add_le (U := E (R m))
    (f := fun x => u x - eval x (truncPoly k (P m)))
    (g := fun x => eval x (truncPoly (k - 1) (P m)))
    ((hmemu _ (hR m)).sub (hE.memLp _ _)) (hE.memLp _ _)
  have hT2 := scalarRms_add_le (U := E (R m))
    (f := fun x => (u x - eval x (truncPoly k (P m))) + eval x (truncPoly (k - 1) (P m)))
    (g := fun x => eval x (homogeneousComponent k (P m)) - q x)
    (((hmemu _ (hR m)).sub (hE.memLp _ _)).add (hE.memLp _ _))
    ((hE.memLp _ _).sub hmq)
  have hRkδ : R m ^ (k : ℝ) * R m ^ (-δ) = R m ^ ((k : ℝ) - δ) := by
    rw [← Real.rpow_add (hR m)]; ring_nf
  -- the three terms
  have hA1 : scalarRms volume (E (R m))
      (fun x => u x - eval x (truncPoly k (P m))) ≤ K * R m ^ ((k : ℝ) - δ) := by
    rw [hEtR m, ← hRkδ]
    have := mul_le_mul_of_nonneg_left (hKb m).1 (hwR (k : ℝ) m)
    linarith
  have hA2 : scalarRms volume (E (R m))
      (fun x => eval x (truncPoly (k - 1) (P m))) ≤ k * K * R m ^ ((k : ℝ) - δ) := by
    refine (scalarRms_truncPoly_le_sum hE (k - 1) (P m) (R m)).trans ?_
    rw [hk1]
    refine (Finset.sum_le_sum fun h hh => (hKb m).2 h (Finset.mem_range.1 hh)).trans
      (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hA3 : scalarRms volume (E (R m))
      (fun x => eval x (homogeneousComponent k (P m)) - q x) ≤
      Cl * (L / (1 - τ)) * R m ^ ((k : ℝ) - δ) := by
    have ehom : (fun x => eval x (homogeneousComponent k (P m)) - q x) =
        fun x => eval x (homogeneousComponent k (homogeneousComponent k (P m) - Qq)) := by
      funext x
      rw [map_sub, homogeneousComponent_of_mem (homogeneousComponent_mem k (P m)),
        homogeneousComponent_of_mem hQq]
      simp only [↓reduceIte, map_sub, hqe x]
    have hsc := hE.hom k (homogeneousComponent k (P m) - Qq) (R m) (hR m)
    rw [← ehom] at hsc
    rw [hsc, ← Real.rpow_natCast, ← hRkδ, hRδ m]
    have h := mul_le_mul_of_nonneg_left (hql m) (hwR (k : ℝ) m)
    have h1τ : 0 < 1 - τ := by linarith
    refine h.trans (le_of_eq ?_)
    field_simp
  change scalarRms volume (E (R m)) _ ≤ _ * R m ^ ((k : ℝ) - δ)
  rw [esplit]
  have := hT2.trans (add_le_add hT1 le_rfl)
  linarith

/-- **The ω(m) iteration (3.65)–(3.69) with the extra term of the data** (filled gap G9, module
docstring): `iteration_361_369` with (3.64) carrying the extra term
`C₁ (1 − θ^{1+δ})^{−1} r_j^{−δ}`, by the augmentation `x'_k(j) = x_k(j) + r_j^k` (which turns
it into the form (3.64) of `iteration_361_369`, keeps (3.65), and keeps `x' ⩽ (B + 1) r_j^{k+1}`
for `r₀ ⩾ 1`). -/
theorem iteration_361_369_data {k : ℕ} (hk : 1 ≤ k) {θ δ r₀ C1 C2 B : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hr₀1 : 1 ≤ r₀) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2)
    {x : ℕ → ℕ → ℝ} {Et : ℕ → ℝ} (hx0 : ∀ h j, 0 ≤ x h j)
    (hxB : ∀ h j, x h j ≤ B * (r₀ / θ ^ j) ^ ((k : ℝ) + 1)) (hEt0 : ∀ j, 0 ≤ Et j)
    (h364 : ∀ j, Et j ≤ C1 * (r₀ / θ ^ j) ^ (-((k : ℝ) + δ)) *
      ∑ h ∈ Finset.range (k + 1), ∑' i, (θ ^ ((k : ℝ) + 1 + δ)) ^ i * x h (j + i) +
        C1 / (1 - θ ^ (1 + δ)) * (r₀ / θ ^ j) ^ (-δ))
    (hw : ∀ h ∈ Finset.range (k + 1), ∀ j, θ ^ h * x h (j + 1) ≤
      x h j + C2 * (r₀ / θ ^ j) ^ (k : ℝ) * (Et j + Et (j + 1)))
    (hsmall : ((k : ℝ) + 1) * (θ ^ (-(k : ℝ)) * C1 * C2 * (1 + θ⁻¹) / (1 - θ ^ δ)) *
      r₀ ^ (-δ) ≤ 1) :
    ∃ K, 0 ≤ K ∧ ∀ m, Et m ≤ K * (r₀ / θ ^ m) ^ (-δ) ∧
      ∀ h < k, x h m ≤ K * (r₀ / θ ^ m) ^ ((k : ℝ) - δ) := by
  classical
  have hr₀ : 0 < r₀ := by linarith
  have hθn : ∀ s : ℝ, 0 ≤ θ ^ s := fun s => Real.rpow_nonneg hθ0.le s
  set R : ℕ → ℝ := fun j => r₀ / θ ^ j with hRdef
  have hR : ∀ j, 0 < R j := fun j => div_pos hr₀ (pow_pos hθ0 j)
  have hR1 : ∀ j, 1 ≤ R j := fun j =>
    hr₀1.trans (le_div_self hr₀.le (pow_pos hθ0 j) (pow_le_one₀ hθ0.le hθ1.le))
  have hsucc : ∀ j, θ * R (j + 1) = R j := fun j => by
    simp only [hRdef]; rw [pow_succ]; field_simp

  set ρ := θ ^ (1 + δ) with hρ
  have hρ0 : 0 ≤ ρ := hθn _
  have hρ1 : ρ < 1 := Real.rpow_lt_one hθ0.le hθ1 (by linarith)
  set γ := θ ^ ((k : ℝ) + 1 + δ) with hγ
  set y : ℕ → ℝ := fun j => R j ^ (k : ℝ) with hy
  have hy0 : ∀ j, 0 ≤ y j := fun j => Real.rpow_nonneg (hR j).le _
  set x' : ℕ → ℕ → ℝ := fun h j => x h j + if h = k then y j else 0 with hx'
  have hx0' : ∀ h j, 0 ≤ x' h j := fun h j => by
    simp only [hx']; split_ifs
    · exact add_nonneg (hx0 h j) (hy0 j)
    · simpa using hx0 h j
  have hxB' : ∀ h j, x' h j ≤ (B + 1) * (r₀ / θ ^ j) ^ ((k : ℝ) + 1) := fun h j => by
    have hyR : y j ≤ R j ^ ((k : ℝ) + 1) :=
      Real.rpow_le_rpow_of_exponent_le (hR1 j) (by linarith)
    have hite : (if h = k then y j else 0) ≤ y j := by split_ifs; exacts [le_rfl, hy0 j]
    have := hxB h j
    change x h j + _ ≤ (B + 1) * R j ^ ((k : ℝ) + 1)
    change x h j ≤ B * R j ^ ((k : ℝ) + 1) at this
    linarith
  have hgeo : ∀ j i, γ ^ i * y (j + i) = y j * ρ ^ i := fun j i => by
    simp only [hy, hRdef]
    rw [radius_rpow hθ0 hr₀, radius_rpow hθ0 hr₀, pow_add, hγ, hρ]
    have e : θ ^ ((k : ℝ) + 1 + δ) * θ ^ (-(k : ℝ)) = θ ^ (1 + δ) := by
      rw [← Real.rpow_add hθ0]; ring_nf
    rw [← e, mul_pow]; ring
  have hysum : ∀ j, Summable (fun i => γ ^ i * y (j + i)) ∧
      ∑' i, γ ^ i * y (j + i) = y j / (1 - ρ) := fun j => by
    simp only [hgeo j]
    refine ⟨(summable_geometric_of_lt_one hρ0 hρ1).mul_left _, ?_⟩
    rw [tsum_mul_left, tsum_geometric_of_lt_one hρ0 hρ1, div_eq_mul_inv]
  have hSx := (iteration_365 hθ0 hθ1 hδ0 hr₀ hx0 hxB).1
  have hsum' : ∀ j, ∑ h ∈ Finset.range (k + 1), ∑' i, γ ^ i * x' h (j + i) =
      ∑ h ∈ Finset.range (k + 1), ∑' i, γ ^ i * x h (j + i) + y j / (1 - ρ) := fun j => by
    have e : ∀ h, ∑' i, γ ^ i * x' h (j + i) =
        ∑' i, γ ^ i * x h (j + i) + if h = k then y j / (1 - ρ) else 0 := fun h => by
      simp only [hx']
      split_ifs
      · simp only [mul_add]
        rw [(hSx h j).tsum_add (hysum j).1, (hysum j).2]
      · simp only [add_zero]
    rw [Finset.sum_congr rfl fun h _ => e h, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.self_mem_range_succ, ↓reduceIte]
  have h364' : ∀ j, Et j ≤ C1 * (r₀ / θ ^ j) ^ (-((k : ℝ) + δ)) *
      ∑ h ∈ Finset.range (k + 1), ∑' i, (θ ^ ((k : ℝ) + 1 + δ)) ^ i * x' h (j + i) := fun j => by
    rw [hsum' j, mul_add]
    refine (h364 j).trans (add_le_add le_rfl (le_of_eq ?_))
    have e : R j ^ (-((k : ℝ) + δ)) * R j ^ (k : ℝ) = R j ^ (-δ) := by
      rw [← Real.rpow_add (hR j)]; ring_nf
    change C1 / (1 - ρ) * R j ^ (-δ) = C1 * R j ^ (-((k : ℝ) + δ)) * (R j ^ (k : ℝ) / (1 - ρ))
    rw [← e]; ring
  have hw' : ∀ h ∈ Finset.range (k + 1), ∀ j, θ ^ h * x' h (j + 1) ≤
      x' h j + C2 * (r₀ / θ ^ j) ^ (k : ℝ) * (Et j + Et (j + 1)) := by
    intro h hh j
    have h1 := hw h hh j
    simp only [hx']
    split_ifs with hhk
    · have hyy : θ ^ h * y (j + 1) = y j := by
        rw [hhk]
        simp only [hy]
        rw [← Real.rpow_natCast, ← Real.mul_rpow hθ0.le (hR _).le, hsucc]
      rw [mul_add, hyy]; linarith
    · simpa only [add_zero] using h1
  obtain ⟨K, hK, hKb'⟩ := iteration_361_369 (x := x') (Et := Et) hk hθ0 hθ1 hδ0 hδ1 hr₀ hC1
    hC2 hx0' hxB' hEt0 h364' hw' hsmall
  refine ⟨K, hK, fun m => ⟨(hKb' m).1, fun h hh => ?_⟩⟩
  have := (hKb' m).2 h hh
  simp only [hx', hh.ne, ↓reduceIte, add_zero] at this
  exact this

/-- **Steps 1–3 of the proof of (3.47) on the family** (as `exists_homogeneous_growth`): for `u`
with the hypothesis `H50` (with the data term `C₆ r^{k−δ}`, filled gap G9), `k ≥ 1`, there are
`q ∈ Ā_k` homogeneous of degree `k`, a radius `r₁ ≥ r₀` and `M` with
`‖u - q‖_{L̲²(E_{r_j})} ≤ M r_j^{k-δ}` along `r_j = r₁ θ^{-j}`. With the minimizers `p_j` of
`E_{k+1}(r_j)` (`exists_eq_familyFlatness`), Steps 1–2 are `steps_12_347`; (3.62) is
`increment_362`; the ω(m) iteration (3.65)–(3.69) is `iteration_361_369`, applied to the degree-`k`
parts augmented by `r_j^k` (filled gap G9, module docstring); (3.70)–(3.71) are the Cauchy limit
of the parts of degree `k` (`exists_limit_homogeneousHarmonic_family`, `step_371`). -/
theorem exists_homogeneous_growth (hE : Family347 E D)
    (hE1 : ∃ U, IsOpen U ∧ U.Nonempty ∧ U ⊆ E 1) (hvol : 0 < volume.real (E 1))
    {A : Mat d} {θ C₅ C₆ δ X r₀ C27 : ℝ} {k : ℕ} (hk : 1 ≤ k) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hC₅ : 0 ≤ C₅) (hC₆ : 0 ≤ C₆) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hX1 : 1 ≤ X) (hXr : X ≤ r₀)
    (hC27 : 0 ≤ C27)
    (h27 : ∀ Q : MvPolynomial (Fin d) ℝ, Q.totalDegree ≤ k + 1 → ∀ r : ℝ, 0 < r →
      ∑ m ∈ Finset.range (k + 1 + 1), scalarRms volume (E r)
          (fun x => eval x (homogeneousComponent m Q)) ≤
        C27 * scalarRms volume (E r) (fun x => eval x Q))
    {u : Vec d → ℝ}
    (H50 : ∀ r : ℝ, X ≤ r → familyFlatness A (k + 1) E u (θ * r) ≤
      1 / 4 * θ ^ (((k + 1 : ℕ) : ℝ) + 1 - δ / 2) * familyFlatness A (k + 1) E u r +
        C₅ * r ^ (-δ) * scalarRms volume (E r) u + C₆ * r ^ ((k : ℝ) - δ))
    (hmemu : ∀ R : ℝ, 0 < R → MemLp u 2 (volume.restrict (E R)))
    (hu2 : Tendsto (fun r : ℝ => (r ^ (k + 1))⁻¹ * scalarRms volume (E r) u) atTop (𝓝 0)) :
    ∃ q ∈ homogeneousHarmonic A k, ∃ r₁ : ℝ, r₀ ≤ r₁ ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ j : ℕ,
      scalarRms volume (E (r₁ / θ ^ j)) (fun x => u x - q x) ≤
        M * (r₁ / θ ^ j) ^ ((k : ℝ) - δ) := by
  classical
  set κ := (θ⁻¹) ^ D with hκ
  have hκ0 : 0 ≤ κ := Real.rpow_nonneg (inv_nonneg.2 hθ0.le) _
  set τ := θ ^ δ with hτ
  have hτ1 : τ < 1 := Real.rpow_lt_one hθ0.le hθ1 hδ0
  set c := (C₅ + C₆) * θ ^ (-((k : ℝ) + 1)) with hc
  set C := C27 * (1 + κ * θ ^ (-((k : ℝ) + 1))) with hC
  set C1 := 4 * c + 8 * c * C with hC1
  set C2 := C27 * (1 + κ * θ ^ (-(k : ℝ))) with hC2
  have hθn : ∀ s : ℝ, 0 ≤ θ ^ s := fun s => Real.rpow_nonneg hθ0.le s
  have hc0 : 0 ≤ c := mul_nonneg (add_nonneg hC₅ hC₆) (hθn _)
  have hC0 : 0 ≤ C := mul_nonneg hC27 (by have := mul_nonneg hκ0 (hθn (-((k : ℝ) + 1))); linarith)
  have hC10 : 0 ≤ C1 := by positivity
  have hC20 : 0 ≤ C2 := mul_nonneg hC27 (by have := mul_nonneg hκ0 (hθn (-(k : ℝ))); linarith)
  -- the radius `r₁`: smallness of `r₁^{-δ}` in (3.55), (3.59), (3.67)
  have hlim : ∀ L : ℝ, Tendsto (fun r : ℝ => L * r ^ (-δ)) atTop (𝓝 0) := fun L => by
    simpa using (tendsto_rpow_neg_atTop hδ0).const_mul L
  have hev : ∀ L b : ℝ, 0 < b → ∀ᶠ r : ℝ in atTop, L * r ^ (-δ) ≤ b := fun L b hb =>
    (hlim L).eventually (eventually_le_nhds hb)
  obtain ⟨r₁, hr₁r, hS1, hS2, hS3⟩ := ((eventually_ge_atTop r₀).and
    ((hev c (1 / 4) (by norm_num)).and
    ((hev (8 * c * C / (1 - τ)) 1 one_pos).and
      (hev (((k : ℝ) + 1) * (θ ^ (-(k : ℝ)) * C1 * C2 * (1 + θ⁻¹) / (1 - τ))) 1 one_pos)))).exists
  have hS2' : 8 * c * C * (r₁ ^ (-δ) / (1 - τ)) ≤ 1 := by
    have e : 8 * c * C * (r₁ ^ (-δ) / (1 - τ)) = 8 * c * C / (1 - τ) * r₁ ^ (-δ) := by ring
    rw [e]; exact hS2
  have hXr₁ : X ≤ r₁ := hXr.trans hr₁r
  have hr₁ : 0 < r₁ := by linarith
  set R : ℕ → ℝ := fun j => r₁ / θ ^ j with hRdef
  have hR : ∀ j, 0 < R j := fun j => div_pos hr₁ (pow_pos hθ0 j)
  have hsucc : ∀ j, θ * R (j + 1) = R j := fun j => by
    simp only [hRdef]; rw [pow_succ]; field_simp
  have hrmono : ∀ j, R j ≤ R (j + 1) := fun j => by
    rw [← hsucc j]; nlinarith [hR (j + 1)]
  have hRδ : ∀ j, R j ^ (-δ) = r₁ ^ (-δ) * τ ^ j := fun j => by
    have h := radius_rpow hθ0 hr₁ (-δ) j
    rw [neg_neg] at h
    exact h
  -- the minimizers `p_j` of `E_{k+1}(r_j)`
  have hex : ∀ j, ∃ P : MvPolynomial (Fin d) ℝ, P.totalDegree ≤ k + 1 ∧
      (fun x => eval x P) ∈ harmonicPolys A (k + 1) ∧
      scalarRms volume (E (r₁ / θ ^ j)) (fun x => u x - eval x P) =
        familyFlatness A (k + 1) E u (r₁ / θ ^ j) := fun j => by
    obtain ⟨p, hp, hpe⟩ := exists_eq_familyFlatness hE A (k + 1) (hmemu _ (hR j))
    obtain ⟨P, hP, hPe⟩ := hp.1
    have e : p = fun x => eval x P := funext hPe
    subst e
    exact ⟨P, hP, hp, hpe⟩
  choose P hPdeg hPharm hPmin using hex
  -- Steps 1–2: (3.64) with the extra term of the data
  obtain ⟨B, hxB, h364⟩ := steps_12_347 hE (A := A) (C27 := C27) (c := c) (C := C) (C1 := C1)
    hθ0 hθ1 hC₅ hC₆ hδ0 hδ1.le hX1 hXr₁ hC27 h27 rfl rfl rfl hS1 hS2' H50 hmemu hu2 hPdeg hPmin
  set x : ℕ → ℕ → ℝ := fun h j => scalarRms volume (E (r₁ / θ ^ j))
    (fun x => eval x (homogeneousComponent h (P j))) with hx
  have hx0 : ∀ h j, 0 ≤ x h j := fun h j => scalarRms_nonneg _ _
  set Et : ℕ → ℝ := fun j => R j ^ (-(k : ℝ)) * scalarRms volume (E (R j))
    (fun x => u x - eval x (truncPoly k (P j))) with hEt
  have hEt0 : ∀ j, 0 ≤ Et j := fun j => mul_nonneg (Real.rpow_nonneg (hR j).le _)
    (scalarRms_nonneg _ _)
  -- the increments of `π_k p_j`, (3.62)
  have hDh : ∀ h ≤ k, ∀ j, scalarRms volume (E (R j)) (fun x =>
      eval x (homogeneousComponent h (P j)) - eval x (homogeneousComponent h (P (j + 1)))) ≤
        C2 * R j ^ (k : ℝ) * (Et j + Et (j + 1)) :=
    increment_362 hE (P := P) hθ0 hθ1 hr₁ hC27 h27 hmemu
  -- (3.62), (3.65)
  have hw : ∀ h ∈ Finset.range (k + 1), ∀ j, θ ^ h * x h (j + 1) ≤
      x h j + C2 * (r₁ / θ ^ j) ^ (k : ℝ) * (Et j + Et (j + 1)) := by
    intro h hh j
    have hh' : h ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hh)
    have e : θ ^ h * x h (j + 1) = scalarRms volume (E (R j))
        (fun x => eval x (homogeneousComponent h (P (j + 1)))) := by
      change θ ^ h * scalarRms volume (E (R (j + 1))) _ = _
      rw [hE.hom h _ _ (hR (j + 1)), hE.hom h _ _ (hR j), ← hsucc j, mul_pow, mul_assoc]
    rw [e]
    have h1 := scalarRms_le_add_of_sub (U := E (R j)) (hE.memLp (homogeneousComponent h (P j)) _)
      (hE.memLp (homogeneousComponent h (P (j + 1))) _)
    exact h1.trans (add_le_add le_rfl (hDh h hh' j))
  -- the ω(m) iteration (3.65)–(3.69), with the extra term of the data (filled gap G9)
  have hsmall : ((k : ℝ) + 1) * (θ ^ (-(k : ℝ)) * C1 * C2 * (1 + θ⁻¹) / (1 - θ ^ δ)) *
      r₁ ^ (-δ) ≤ 1 := hS3
  obtain ⟨K, hK, hKb⟩ := iteration_361_369_data hk hθ0 hθ1 hδ0 hδ1 (hX1.trans hXr₁) hC10 hC20
    hx0 hxB hEt0 h364 hw hsmall
  -- (3.70)–(3.71): the parts of degree `k` converge
  have hqV : ∀ j, (fun x => eval x (homogeneousComponent k (P j))) ∈
      homogeneousHarmonic A k := fun j =>
    ⟨homogeneousComponent_mem_harmonicPolys (hPharm j) (hPdeg j) (fun x => rfl) k,
      homogeneousComponent k (P j), homogeneousComponent_mem k (P j), fun x => rfl⟩
  have hinc : ∀ j, scalarRms volume (E 1) (fun x =>
      eval x (homogeneousComponent k (P j)) - eval x (homogeneousComponent k (P (j + 1)))) ≤
      (2 * C2 * K * r₁ ^ (-δ)) * τ ^ j := by
    intro j
    have ed : (fun x => eval x (homogeneousComponent k (P j)) -
        eval x (homogeneousComponent k (P (j + 1)))) =
        fun x => eval x (homogeneousComponent k (P j - P (j + 1))) := by
      funext x; rw [map_sub, map_sub]
    have hsc := hE.hom k (P j - P (j + 1)) (R j) (hR j)
    have h1 := hDh k le_rfl j
    rw [ed, hsc, ← Real.rpow_natCast] at h1
    rw [ed]
    have hRpos := Real.rpow_pos_of_pos (hR j) (k : ℝ)
    have h2 : C2 * (Et j + Et (j + 1)) ≤ 2 * C2 * K * r₁ ^ (-δ) * τ ^ j := by
      have hE1' := (hKb j).1
      have hE2' := (hKb (j + 1)).1
      have hm : R (j + 1) ^ (-δ) ≤ R j ^ (-δ) :=
        Real.rpow_le_rpow_of_nonpos (hR j) (hrmono j) (by linarith)
      have hm' := mul_le_mul_of_nonneg_left hm hK
      have := mul_le_mul_of_nonneg_left
        (show Et j + Et (j + 1) ≤ 2 * (K * R j ^ (-δ)) by
          change Et j ≤ K * R j ^ (-δ) at hE1'
          change Et (j + 1) ≤ K * R (j + 1) ^ (-δ) at hE2'
          linarith) hC20
      rw [hRδ j] at this
      linarith
    have h3 : R j ^ (k : ℝ) * scalarRms volume (E 1)
        (fun x => eval x (homogeneousComponent k (P j - P (j + 1)))) ≤
        R j ^ (k : ℝ) * (C2 * (Et j + Et (j + 1))) := by
      refine h1.trans (le_of_eq ?_); ring
    exact (le_of_mul_le_mul_left h3 hRpos).trans h2
  obtain ⟨Cl, hCl, q, hq, hql⟩ :=
    exists_limit_homogeneousHarmonic_family hE hE1 hvol A k hqV hτ1 hinc
  -- (3.71)
  refine ⟨q, hq, r₁, hr₁r, K + k * K + Cl * (2 * C2 * K / (1 - τ)), by positivity, fun m => ?_⟩
  exact step_371 hE (L := 2 * C2 * K) hk hθ0 hθ1 hδ0 hr₁ hmemu hq hKb hql m

/-- The half balls satisfy the two extra hypotheses of `exists_homogeneous_growth`: `E_1`
contains a nonempty open set (itself) and `|E_1| > 0`. -/
theorem halfBall_open_vol {n : ℕ} {e : Vec (n + 1)} (he : euclideanNorm e = 1) :
    (∃ U, IsOpen U ∧ U.Nonempty ∧ U ⊆ ball (0 : Vec (n + 1)) 1 ∩ halfSpace e) ∧
      0 < volume.real (ball (0 : Vec (n + 1)) 1 ∩ halfSpace e) :=
  ⟨⟨_, (isOpen_ball 0 1).inter (halfSpace_isOpen e), ⟨_, smul_mem_ball_halfSpace he one_pos⟩,
    subset_rfl⟩, measureReal_halfBall_dir_pos he one_pos⟩

end HalfSpace347

end QSH
