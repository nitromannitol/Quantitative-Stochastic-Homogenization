import QuantitativeStochasticHomogenization.Ch05.Sec05.Theorem532TestDerivativeBounds
import QuantitativeStochasticHomogenization.Ch05.Sec05.Theorem532Compact

/-!
# Finite nets of local negative Sobolev distributions

A finite net of the unit tests in the weaker positive-order test norm yields
finite labels for the bounded distributions: record their values on those
finitely many tests and use total boundedness of a bounded finite-dimensional
set. This route permits a fractional intermediate order.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace QSH
variable {d : ℕ}

/-- Finite nets of unit tests for the fractional intermediate order, when the
upper order is at most the next integer. -/
theorem exists_fractionalUnitTestNet (hd : 1 ≤ d) {m : ℕ} {a γ R ε : ℝ}
    (ha : 0 < a) (haγ : (m : ℝ)+a < γ) (hγ : γ ≤ (m : ℝ)+1)
    (hR : 0 < R) (hε : 0 < ε) :
    ∃ F : Finset (PDE.WeakTestFunction (ball (0 : Vec d) R)),
      ∀ g : PDE.WeakTestFunction (ball (0 : Vec d) R),
        sobolevTestNormOn γ 2 (ball 0 R) g.toFun ≤ 1 →
        ∃ v ∈ F, sobolevTestNormOn ((m : ℝ)+a) 2 (ball 0 R) (g-v).toFun ≤ ENNReal.ofReal ε := by
  classical
  let U := ball (0 : Vec d) R
  let T := {g : PDE.WeakTestFunction U // sobolevTestNormOn γ 2 U g.toFun ≤ 1}
  let f : T → Vec d → ℝ := fun g => g.1.toFun
  let : Nonempty T := ⟨⟨0, by
    change sobolevTestNormOn γ 2 U (fun _ => 0) ≤ 1
    rw [sobolevTestNormOn_zero]
    exact bot_le⟩⟩
  have hf (i : T) : IsSpatialTest U (f i) := ⟨i.1.contDiff, i.1.hasCompactSupport, i.1.tsupport_subset⟩
  have hmγ : (m : ℝ) < γ := by linarith
  have hW (i : T) : wkpNorm U 2 m (fun l => listDerivative l (f i)) ≤ 1 :=
    (wkpNorm_le_sobolevTestNormOn hmγ.le 2 U (f i)).trans i.2
  have hLp (i : T) (k : SobolevDerivativeIndex d m) :
      MemLp (listDerivative (List.ofFn k.2) (f i)) 2 (volume.restrict U) :=
    ((listDerivative_isSpatialTest (hf i) _).1.continuous.memLp_of_hasCompactSupport
      (listDerivative_isSpatialTest (hf i) _).2.1).restrict _
  have hex : ∃ b : ℝ, a < b ∧ b < 1 ∧ ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ 1 ≤ M ∧
      ∀ i : T, ∀ w : Fin m → Fin d,
        fractionalSeminormOn b 2 U (listDerivative (List.ofFn w) (f i)) ≤ M := by
    rcases hγ.lt_or_eq with hγ' | hγ'
    · refine ⟨γ-m, by linarith, by linarith, 1, ENNReal.one_ne_top, le_rfl, fun i w => ?_⟩
      exact (le_sobolevTestNormOn_of_lt_succ hmγ hγ' U (f i) w).2.trans i.2
    · let b := (a + 1) / 2
      have hab : a < b := by dsimp [b]; linarith
      have hb : b < 1 := by dsimp [b]; linarith
      obtain ⟨C, hC, h⟩ := exists_fractionalSeminormOn_listDerivative_le_wkpNorm (d := d)
        (by omega) (ha.trans hab) hb
      refine ⟨b, hab, hb, C+1, ENNReal.add_ne_top.2 ⟨hC, ENNReal.one_ne_top⟩, le_add_self, fun i w => ?_⟩
      refine (fractionalSeminormOn_mono (subset_univ U) _).trans ((h (m+1) U (f i) (hf i) _ (by simp)).trans ?_)
      have h' : wkpNorm U 2 (m+1) (fun l => listDerivative l (f i)) ≤ 1 :=
        (wkpNorm_le_sobolevTestNormOn (by rw [hγ']; norm_num) 2 U (f i)).trans i.2
      exact (mul_le_mul' le_rfl h').trans (by rw [mul_one]; exact le_self_add)
  obtain ⟨b, hab, hb, M, hM, hM1, hF⟩ := hex
  have hTB := totallyBounded_testDerivative_range hd (ha.trans hab) hb hR f hf hM
    (fun i => (hW i).trans hM1) hF hLp
  obtain ⟨F, hnet⟩ := exists_finite_sobolevTestNet ha hab hb hR hε hM f
    (fun i => (hf i).1) hF hLp hTB
  refine ⟨F.image Subtype.val, fun g hg => ?_⟩
  obtain ⟨v, hv, h⟩ := hnet ⟨g,hg⟩
  exact ⟨v.1, Finset.mem_image.2 ⟨v, hv, rfl⟩, h⟩

private theorem sobolevTestNorm_le_finite_testSum (hd : 0 < d) {α : ℝ} (hα : 0 ≤ α)
    {U : Set (Vec d)} (G : Finset (PDE.WeakTestFunction U))
    {g : PDE.WeakTestFunction U} (hg : g ∈ G) :
    sobolevTestNormOn α 2 U g.toFun ≤ ENNReal.ofReal
      ((∑ w ∈ G, (sobolevTestNormOn α 2 U w.toFun).toReal) + 1) := by
  have hfin := sobolevTestNormOn_two_ne_top hd hα g.contDiff g.hasCompactSupport U
  have hsum : (sobolevTestNormOn α 2 U g.toFun).toReal ≤
      ∑ w ∈ G, (sobolevTestNormOn α 2 U w.toFun).toReal :=
    Finset.single_le_sum (s := G) (a := g)
      (f := fun w : PDE.WeakTestFunction U => (sobolevTestNormOn α 2 U w.toFun).toReal)
      (fun _ _ => ENNReal.toReal_nonneg) hg
  exact (ENNReal.ofReal_toReal hfin).symm.le.trans
    (ENNReal.ofReal_le_ofReal (hsum.trans (le_add_of_nonneg_right zero_le_one)))

/-- The unit-test net converts to a finite net of distributions bounded on
the intermediate order, on the same ball. -/
theorem negSobolevBall_totallyBounded_of_testNet (hd : 0 < d) {α γ R M ε : ℝ}
    (hα : 0 ≤ α) (hε : 0 < ε)
    (hnet : ∀ η : ℝ, 0 < η → ∃ F : Finset (PDE.WeakTestFunction (ball (0 : Vec d) R)),
      ∀ g : PDE.WeakTestFunction (ball (0 : Vec d) R), sobolevTestNormOn γ 2 (ball 0 R) g.toFun ≤ 1 →
      ∃ v ∈ F, sobolevTestNormOn α 2 (ball 0 R) (g-v).toFun ≤ ENNReal.ofReal η) :
    ∃ F : Finset (TestVecField d →ₗ[ℝ] ℝ), ∀ u : TestVecField d →ₗ[ℝ] ℝ,
      negSobolevBallNorm α R u ≤ ENNReal.ofReal M →
      ∃ v ∈ F, negSobolevBallNorm γ R (u-v) < ENNReal.ofReal ε := by
  classical
  let U := ball (0 : Vec d) R
  let L := TestVecField d →ₗ[ℝ] ℝ
  let K := {u : L | negSobolevBallNorm α R u ≤ ENNReal.ofReal M}
  let : Nonempty K := ⟨⟨0, by rw [Set.mem_ofPred_eq, negSobolevBallNorm_zero]; exact bot_le⟩⟩
  let M' := max M 0
  have hM' : 0 ≤ M' := le_max_right _ _
  let η := ε / (8 * (M'+1))
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨G, hG⟩ := hnet η hη
  let I := Fin d × {g // g ∈ G}
  let ev : K → (I → ℝ) := fun u p => testVecComponent U p.1 u.1 p.2.1
  let C : ℝ := (∑ g ∈ G, (sobolevTestNormOn α 2 U g.toFun).toReal) + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hnorm (g : {g // g ∈ G}) : sobolevTestNormOn α 2 U g.1.toFun ≤ ENNReal.ofReal C :=
    sobolevTestNorm_le_finite_testSum hd hα G g.2
  have hEval (u : K) (i : Fin d) (g : PDE.WeakTestFunction U) {c : ℝ} (hc : 0 < c)
      (hg : sobolevTestNormOn α 2 U g.toFun ≤ ENNReal.ofReal c) :
      |testVecComponent U i u.1 g| ≤ M' * c := by
    have h := ofReal_abs_le_negativeSobolevNormOn_mul_of_le hα (testVecComponent U i u.1) g hc hg
    have hN : negativeSobolevNormOn α 2 U (testVecComponent U i u.1) ≤ ENNReal.ofReal M' :=
      (le_iSup (fun i => negativeSobolevNormOn α 2 U (testVecComponent U i u.1)) i).trans
        (u.2.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
    have h' := h.trans (mul_le_mul' hN le_rfl)
    rw [← ENNReal.ofReal_mul hM', ENNReal.ofReal_le_ofReal_iff (by positivity)] at h'
    exact h'
  have htb : TotallyBounded (range ev) := by
    apply (isCompact_closedBall (0 : I → ℝ) (M' * C)).totallyBounded.subset
    rintro _ ⟨u, rfl⟩
    rw [mem_closedBall_zero_iff]
    exact (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ M'*C)).2 fun p =>
      hEval u p.1 p.2.1 hC (hnorm p.2)
  obtain ⟨S, hS, code, hcode⟩ := exists_finite_code_of_totallyBounded htb (show 0 < ε/4 by positivity)
  let : Fintype S := hS.fintype
  let rep := Function.invFun code
  refine ⟨Finset.univ.image fun s => (rep s).1, fun u hu => ?_⟩
  let u' : K := ⟨u, hu⟩
  let v := rep (code u')
  have hv : code v = code u' := Function.invFun_eq (mem_range_self u')
  refine ⟨v.1, Finset.mem_image.2 ⟨code u', Finset.mem_univ _, rfl⟩,
    lt_of_le_of_lt (b := ENNReal.ofReal (ε/2)) ?_ ((ENNReal.ofReal_lt_ofReal_iff hε).2 (by linarith))⟩
  unfold negSobolevBallNorm negativeSobolevNormOn
  refine iSup_le fun i => iSup_le fun g => ENNReal.ofReal_le_ofReal ?_
  obtain ⟨g,hg⟩ := g
  rw [conjExponent_two_eq_two] at hg
  obtain ⟨w,hw,hgw⟩ := hG g hg
  have h1 := hEval u' i (g-w) hη hgw
  have h2 := hEval v i (g-w) hη hgw
  have h3 : |testVecComponent U i u g - testVecComponent U i v.1 w| ≤ M'*η + ε/4 := by
    have he := hcode u' v hv.symm
    rw [dist_eq_norm] at he
    have he' := norm_le_pi_norm (ev u' - ev v) (i,⟨w,hw⟩)
    have hpair : |testVecComponent U i u w - testVecComponent U i v.1 w| < ε/4 := by
      simpa only [Real.norm_eq_abs, Pi.sub_apply, ev] using he'.trans_lt he
    rw [map_sub] at h1
    calc _ = |(testVecComponent U i u g - testVecComponent U i u w) +
          (testVecComponent U i u w - testVecComponent U i v.1 w)| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add h1 hpair.le)
  rw [map_sub] at h2
  change |testVecComponent U i u g - testVecComponent U i v.1 g| ≤ ε/2
  calc _ = |(testVecComponent U i u g - testVecComponent U i v.1 w) -
      (testVecComponent U i v.1 g - testVecComponent U i v.1 w)| := by congr 1; ring
    _ ≤ M'*η + ε/4 + M'*η := (abs_sub _ _).trans (add_le_add h3 h2)
    _ ≤ _ := by
      have he : M' * η ≤ ε / 8 := by
        dsimp [η]
        rw [show M' * (ε / (8 * (M' + 1))) = ε/8 * (M'/(M'+1)) by field_simp]
        exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
      linarith

/-- Local finite nets at fractional `m+a < γ ≤ m+1`. -/
theorem negSobolevBall_totallyBounded_fractional (hd : 1 ≤ d) {m : ℕ} {a γ R M ε : ℝ}
    (ha : 0 < a) (haγ : (m : ℝ)+a < γ) (hγ : γ ≤ (m : ℝ)+1) (hR : 0 < R) (hε : 0 < ε) :
    ∃ F : Finset (TestVecField d →ₗ[ℝ] ℝ), ∀ u : TestVecField d →ₗ[ℝ] ℝ,
      negSobolevBallNorm ((m : ℝ)+a) R u ≤ ENNReal.ofReal M →
      ∃ v ∈ F, negSobolevBallNorm γ R (u-v) < ENNReal.ofReal ε :=
  negSobolevBall_totallyBounded_of_testNet (by omega) (by positivity) hε
    (fun η hη => exists_fractionalUnitTestNet hd ha haγ hγ hR hη)

end QSH
