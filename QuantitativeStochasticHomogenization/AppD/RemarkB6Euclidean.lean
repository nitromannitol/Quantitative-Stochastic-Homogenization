import QuantitativeStochasticHomogenization.AppD.LpDualityEuclidean

/-!
# Appendix D: Remark B.6 at order `α` on `ℝ^d`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Appendix D, Proof of Proposition D.1 for `α ∈ ℕ`, Step 1 (AKM.txt 29766-29775): every
`u ∈ W^{-α,p}(ℝ^d)` is `Σ_{|β|⩽α} ∂^β f_β` with `Σ ‖f_β‖_{L^p} ⩽ C ‖u‖_{W^{-α,p}(ℝ^d)}`
(`remark_B_6_integer_euclidean`, the fill F1). Here `u = Σ_{l ∈ S} ∂^l f_l` is given as in
`propositionD1_integer_upper_statement`, its norm is (B.4) against the norm (B.1)
(`negativeIntegerSobolevNormDistrib`), and the derivatives `∂^β` are indexed by the words of length
`⩽ α` (`ShortWord`), the representation being stated through the pairing with the tests.
-/

open MeasureTheory Filter Set
open scoped ENNReal ContDiff

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Words of length at most `α` -/

/-- The words `v : Fin k → Fin d` of length `k ⩽ α`. -/
abbrev ShortWord (d α : ℕ) := Σ k : Fin (α + 1), (Fin k → Fin d)

/-- The list of a word. -/
def ShortWord.list {α : ℕ} (v : ShortWord d α) : List (Fin d) := List.ofFn v.2

/-- An enumeration of the words of length `⩽ α`. -/
def shortWordEnum (d α : ℕ) : Fin (Fintype.card (ShortWord d α)) ≃ ShortWord d α :=
  (Fintype.equivFin _).symm

theorem exists_shortWord_list_eq {α : ℕ} (l : List (Fin d)) (hl : l.length ≤ α) :
    ∃ v : ShortWord d α, v.list = l :=
  ⟨⟨⟨l.length, Nat.lt_succ_of_le hl⟩, l.get⟩, List.ofFn_get l⟩

theorem exists_shortWordEnum_list_eq {α : ℕ} (l : List (Fin d)) (hl : l.length ≤ α) :
    ∃ i, (shortWordEnum d α i).list = l := by
  obtain ⟨v, hv⟩ := exists_shortWord_list_eq l hl
  exact ⟨(shortWordEnum d α).symm v, by rw [Equiv.apply_symm_apply, hv]⟩

/-! ## Iterated coordinate derivatives of smooth functions are linear -/

theorem foldr_coordinateDerivative_add_appD {f g : Vec d → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (l : List (Fin d)) :
    l.foldr coordinateDerivative (fun x => f x + g x) =
      fun x => l.foldr coordinateDerivative f x + l.foldr coordinateDerivative g x := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [List.foldr_cons, List.foldr_cons, List.foldr_cons, ih]
    funext x
    exact TwoScale.coordinateDerivative_add_of_contDiff
      (foldr_coordinateDerivative_contDiff hf l) (foldr_coordinateDerivative_contDiff hg l) j x

theorem foldr_coordinateDerivative_const_mul_appD {f : Vec d → ℝ} (hf : ContDiff ℝ ∞ f) (c : ℝ)
    (l : List (Fin d)) :
    l.foldr coordinateDerivative (fun x => c * f x) =
      fun x => c * l.foldr coordinateDerivative f x := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [List.foldr_cons, List.foldr_cons, ih]
    exact coordinateDerivative_const_mul (foldr_coordinateDerivative_contDiff hf l) c j

/-! ## The space of tests -/

/-- The smooth compactly supported functions on `ℝ^d`, as a submodule. -/
def smoothTestSubmodule (d : ℕ) : Submodule ℝ (Vec d → ℝ) where
  carrier := {g | ContDiff ℝ ∞ g ∧ HasCompactSupport g}
  add_mem' := fun ha hb => ⟨ha.1.add hb.1, ha.2.add hb.2⟩
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero⟩
  smul_mem' := fun c g hg => ⟨hg.1.const_smul c, hg.2.mono (Function.support_const_smul_subset c g)⟩

theorem memLp_foldr_of_test {g : Vec d → ℝ} (hg : ContDiff ℝ ∞ g) (hcg : HasCompactSupport g)
    (l : List (Fin d)) (r : ℝ≥0∞) : MemLp (l.foldr coordinateDerivative g) r volume := by
  obtain ⟨h1, h2⟩ := foldr_coordinateDerivative_smooth hg hcg l
  exact h1.continuous.memLp_of_hasCompactSupport h2

/-- The pairing `⟨u, g⟩` is additive in the test. -/
theorem distribPairing_add {p : ℝ} (hp : 1 < p) {S : Finset (List (Fin d))}
    {f : List (Fin d) → Vec d → ℝ} (hf : ∀ l ∈ S, MemLp (f l) (ENNReal.ofReal p) volume)
    {g g' : Vec d → ℝ} (hg : ContDiff ℝ ∞ g) (hcg : HasCompactSupport g) (hg' : ContDiff ℝ ∞ g')
    (hcg' : HasCompactSupport g') :
    distribPairing S f (fun x => g x + g' x) = distribPairing S f g + distribPairing S f g' := by
  have hpq : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal (p / (p - 1))) :=
    (Real.HolderConjugate.conjExponent hp).ennrealOfReal
  unfold distribPairing
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [foldr_coordinateDerivative_add_appD hg hg' l, ← mul_add]
  congr 1
  simp only [mul_add]
  exact integral_add
    ((hf l hl).integrable_mul (memLp_foldr_of_test hg hcg l (ENNReal.ofReal (p / (p - 1)))))
    ((hf l hl).integrable_mul (memLp_foldr_of_test hg' hcg' l (ENNReal.ofReal (p / (p - 1)))))

/-- The pairing `⟨u, g⟩` is homogeneous in the test. -/
theorem distribPairing_const_mul {S : Finset (List (Fin d))} (f : List (Fin d) → Vec d → ℝ)
    {g : Vec d → ℝ} (hg : ContDiff ℝ ∞ g) (c : ℝ) :
    distribPairing S f (fun x => c * g x) = c * distribPairing S f g := by
  unfold distribPairing
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [foldr_coordinateDerivative_const_mul_appD hg c l, ← integral_const_mul, ← integral_const_mul,
    ← integral_const_mul]
  congr 1
  funext x
  ring

/-- The norm (B.1) is homogeneous. -/
theorem integerSobolevNormLp_const_mul {m : ℕ} {q : ℝ} {g : Vec d → ℝ} (hg : ContDiff ℝ ∞ g)
    (c : ℝ) :
    integerSobolevNormLp m q (fun x => c * g x) = ‖c‖ₑ * integerSobolevNormLp m q g := by
  unfold integerSobolevNormLp multiIndexDerivative
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  split_ifs
  · rw [foldr_coordinateDerivative_const_mul_appD hg c, ← eLpNorm_const_smul]
    rfl
  · rw [mul_zero]

/-- The norm (B.1) of a test is controlled by the derivatives along the words of length `⩽ m`:
`‖g‖_{W^{m,q}} ⩽ K Σ_v ‖∂^v g‖_{L^q}`, `K` the number of multi-indices. -/
theorem integerSobolevNormLp_le_sum_shortWord {m : ℕ} {q : ℝ} {g : Vec d → ℝ} :
    integerSobolevNormLp m q g ≤
      (Fintype.card (Fin d → Fin (m + 1)) : ℝ≥0∞) *
        ∑ i, eLpNorm ((shortWordEnum d m i).list.foldr coordinateDerivative g)
          (ENNReal.ofReal q) volume := by
  unfold integerSobolevNormLp multiIndexDerivative
  rw [← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun β _ => ?_
  split_ifs with hβ
  · set l : List (Fin d) := (List.finRange d).flatMap fun j => List.replicate (β j).val j
    have hl : l.length ≤ m := by
      have h : l.length = ∑ j : Fin d, (β j).val := by
        simp only [l, List.length_flatMap, List.length_replicate, Fin.sum_univ_def]
      rw [h]
      exact hβ
    obtain ⟨i, hi⟩ := exists_shortWordEnum_list_eq l hl
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun i =>
      eLpNorm ((shortWordEnum d m i).list.foldr coordinateDerivative g) (ENNReal.ofReal q) volume)
      (fun _ _ => zero_le) (Finset.mem_univ i))
    simp only [hi, l]
  · exact zero_le

/-- `|⟨u, g⟩| ⩽ ‖u‖_{W^{-α,p}} ‖g‖_{W^{α,q}}` for a test `g`, by scaling. -/
theorem abs_distribPairing_le_norm {α : ℕ} {p : ℝ} {S : Finset (List (Fin d))}
    {f : List (Fin d) → Vec d → ℝ} (hu : negativeIntegerSobolevNormDistrib α p S f ≠ ⊤)
    {g : Vec d → ℝ} (hg : ContDiff ℝ ∞ g) (hcg : HasCompactSupport g)
    (hgn : integerSobolevNormLp α (p / (p - 1)) g ≠ ⊤) :
    |distribPairing S f g| ≤ (negativeIntegerSobolevNormDistrib α p S f).toReal *
      (integerSobolevNormLp α (p / (p - 1)) g).toReal := by
  set U := (negativeIntegerSobolevNormDistrib α p S f).toReal with hU
  set s := (integerSobolevNormLp α (p / (p - 1)) g).toReal with hs
  have hU0 : 0 ≤ U := ENNReal.toReal_nonneg
  have hs0 : 0 ≤ s := ENNReal.toReal_nonneg
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hε' : 0 < ε / (U + 1) := div_pos hε (by linarith)
  set c : ℝ := (s + ε / (U + 1))⁻¹ with hc
  have hc0 : 0 < c := inv_pos.mpr (by linarith)
  have hnorm : integerSobolevNormLp α (p / (p - 1)) (fun x => c * g x) ≤ 1 := by
    rw [integerSobolevNormLp_const_mul hg, Real.enorm_of_nonneg hc0.le,
      ← ENNReal.ofReal_toReal hgn, ← hs, ← ENNReal.ofReal_mul hc0.le]
    refine ENNReal.ofReal_le_one.mpr ?_
    rw [hc, inv_mul_le_iff₀ (by linarith)]
    linarith
  have hmem : ContDiff ℝ ∞ (fun x => c * g x) ∧ HasCompactSupport (fun x => c * g x) ∧
      integerSobolevNormLp α (p / (p - 1)) (fun x => c * g x) ≤ 1 :=
    ⟨contDiff_const.mul hg, hcg.mul_left, hnorm⟩
  have hle : ENNReal.ofReal |distribPairing S f (fun x => c * g x)| ≤
      negativeIntegerSobolevNormDistrib α p S f :=
    le_iSup (fun g : {g : Vec d → ℝ // ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      integerSobolevNormLp α (p / (p - 1)) g ≤ 1} =>
        ENNReal.ofReal |distribPairing S f g.1|) ⟨_, hmem⟩
  have hle' : |distribPairing S f (fun x => c * g x)| ≤ U := by
    have h := ENNReal.toReal_mono hu hle
    rwa [ENNReal.toReal_ofReal (abs_nonneg _)] at h
  rw [distribPairing_const_mul f hg c, abs_mul, abs_of_pos hc0, hc, inv_mul_le_iff₀ (by linarith)]
    at hle'
  calc |distribPairing S f g| ≤ (s + ε / (U + 1)) * U := hle'
    _ = U * s + ε * (U / (U + 1)) := by ring
    _ ≤ U * s + ε * 1 := by
        gcongr
        rw [div_le_one (by linarith)]
        linarith
    _ = U * s + ε := by ring

/-- The constant of `remark_B_6_integer_euclidean`. -/
def remarkB6IntegerConst (d α : ℕ) : ℝ :=
  (Fintype.card (ShortWord d α) : ℝ) * Fintype.card (Fin d → Fin (α + 1))

/-- **Remark B.6 at order `α` on `ℝ^d`.**
Filled gap (d1u F1; FILL ROUTE check lc-chk2 d1u: SOUND): Step 1 of the proof of Proposition D.1
(AKM.txt 29766-29775) uses Remark B.6 for W^{-α,p}(ℝ^d); the printed Remark B.6 (AKM.txt
28349-28356) states only W^{-1,p}(U) = ∇·L^p(U), without proof. Filled by Hahn–Banach and the
duality (L^q)^* = L^p, the latter on ℝ^d through the probability measure Φ(1,·)dx and the isometry
f ↦ Φ(1,·)^{-1/q} f; derivatives are indexed by words of length ⩽ α (constant C(α, d)).

For `u = Σ_{l ∈ S} ∂^l f_l`, `f_l ∈ L^p(ℝ^d)`, with `‖u‖_{W^{-α,p}(ℝ^d)} < ∞` (the norm (B.4)),
there are `F_v ∈ L^p(ℝ^d)`, one for each word `v` of length `⩽ α`, with
`⟨u, g⟩ = Σ_v ∫ F_v ∂^v g` for every `g ∈ C_c^∞(ℝ^d)` (that is, `u = Σ_v (-1)^{|v|} ∂^v F_v`) and
`‖F_v‖_{L^p} ⩽ C ‖u‖_{W^{-α,p}(ℝ^d)}`. -/
theorem remark_B_6_integer_euclidean (α : ℕ) {p : ℝ} (hp : 1 < p) {S : Finset (List (Fin d))}
    {f : List (Fin d) → Vec d → ℝ} (hf : ∀ l ∈ S, MemLp (f l) (ENNReal.ofReal p) volume)
    (hu : negativeIntegerSobolevNormDistrib α p S f ≠ ⊤) :
    ∃ F : Fin (Fintype.card (ShortWord d α)) → Vec d → ℝ,
      (∀ i, MemLp (F i) (ENNReal.ofReal p) volume) ∧
      (∀ g : Vec d → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
        distribPairing S f g =
          ∑ i, ∫ x, F i x * (shortWordEnum d α i).list.foldr coordinateDerivative g x) ∧
      ∀ i, eLpNorm (F i) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal (remarkB6IntegerConst d α) * negativeIntegerSobolevNormDistrib α p S f := by
  set N := Fintype.card (ShortWord d α) with hN
  set K : ℝ := (Fintype.card (Fin d → Fin (α + 1)) : ℝ) with hK
  set q := p / (p - 1) with hq
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hq0 : 0 < q := div_pos (by linarith) hp1
  set E := smoothTestSubmodule d
  let D : E →ₗ[ℝ] (Fin N → Vec d → ℝ) :=
    { toFun := fun g i => (shortWordEnum d α i).list.foldr coordinateDerivative g.1
      map_add' := fun g g' => by
        funext i
        exact foldr_coordinateDerivative_add_appD g.2.1 g'.2.1 _
      map_smul' := fun c g => by
        funext i
        exact foldr_coordinateDerivative_const_mul_appD g.2.1 c _ }
  have hD : ∀ g i, MemLp (D g i) (ENNReal.ofReal q) volume := fun g i =>
    memLp_foldr_of_test g.2.1 g.2.2 _ _
  -- the empty word
  obtain ⟨i₀, hi₀⟩ := exists_shortWordEnum_list_eq (α := α) ([] : List (Fin d)) (Nat.zero_le _)
  have hinj : ∀ g : E, (∀ i, D g i =ᵐ[volume] 0) → g = 0 := by
    intro g hg
    have h := hg i₀
    change (shortWordEnum d α i₀).list.foldr coordinateDerivative g.1 =ᵐ[volume] 0 at h
    rw [hi₀, List.foldr_nil] at h
    have heq : g.1 = 0 := (Continuous.ae_eq_iff_eq volume g.2.1.continuous continuous_const).mp h
    exact Subtype.ext heq
  let L : E →ₗ[ℝ] ℝ :=
    { toFun := fun g => distribPairing S f g.1
      map_add' := fun g g' => distribPairing_add hp hf g.2.1 g.2.2 g'.2.1 g'.2.2
      map_smul' := fun c g => distribPairing_const_mul f g.2.1 c }
  set U := (negativeIntegerSobolevNormDistrib α p S f).toReal with hU
  have hU0 : 0 ≤ U := ENNReal.toReal_nonneg
  have hL : ∀ g : E, |L g| ≤ (K * U) *
      ∑ i, (eLpNorm (D g i) (ENNReal.ofReal q) volume).toReal := by
    intro g
    have hfin : ∀ i, eLpNorm (D g i) (ENNReal.ofReal q) volume ≠ ⊤ := fun i => (hD g i).ne
    have hsum : integerSobolevNormLp α q g.1 ≤
        ENNReal.ofReal (K * ∑ i, (eLpNorm (D g i) (ENNReal.ofReal q) volume).toReal) := by
      refine integerSobolevNormLp_le_sum_shortWord.trans (le_of_eq ?_)
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg fun _ _ =>
        ENNReal.toReal_nonneg, hK, ENNReal.ofReal_natCast]
      congr 1
      exact Finset.sum_congr rfl fun i _ => (ENNReal.ofReal_toReal (hfin i)).symm
    have hne : integerSobolevNormLp α q g.1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsum
    calc |L g| ≤ U * (integerSobolevNormLp α q g.1).toReal :=
          abs_distribPairing_le_norm hu g.2.1 g.2.2 hne
      _ ≤ U * (K * ∑ i, (eLpNorm (D g i) (ENNReal.ofReal q) volume).toReal) := by
          gcongr
          exact ENNReal.toReal_le_of_le_ofReal (by positivity) hsum
      _ = _ := by ring
  obtain ⟨F, hFm, hrep, hFn⟩ :=
    exists_lpDensity_euclidean hp D hD hinj L (by positivity : (0 : ℝ) ≤ K * U) hL
  refine ⟨F, hFm, fun g hg hcg => hrep ⟨g, hg, hcg⟩, fun i => (hFn i).trans (le_of_eq ?_)⟩
  have hC0 : 0 ≤ remarkB6IntegerConst d α := by
    unfold remarkB6IntegerConst
    positivity
  rw [← ENNReal.ofReal_toReal hu, ← ENNReal.ofReal_mul hC0]
  congr 1
  rw [remarkB6IntegerConst, ← hN, ← hK, ← hU]
  ring

end QSH
