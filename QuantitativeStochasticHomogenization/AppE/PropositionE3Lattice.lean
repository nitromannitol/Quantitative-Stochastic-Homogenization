import QuantitativeStochasticHomogenization.AppC.GlobalCaccioppoli
import QuantitativeStochasticHomogenization.Ch03.Sec01.BallDirichlet
import QuantitativeStochasticHomogenization.Ch03.Sec03.EllipticRepresentative
import QuantitativeStochasticHomogenization.Ch06.Sec03.LayerCutoff
import QuantitativeStochasticHomogenization.Ch08.Sec02.Statements
import PDEFoundation.Sobolev.Ch4.H10Truncation
import EllipticRegularity.Parabolic.Energy.Slab

/-!
# Proposition E.3: lattice operations in `H¹₀(U)`

Armstrong–Kuusi–Mourrat, Appendix E, Proposition E.3 (AKM.txt 30267–30289). Filled gap: the book
proves E.3 by "the parabolic De Giorgi–Nash–Moser theory, see Nash [110] and Moser [100, 101]". The
De Giorgi argument up to the parabolic boundary truncates the solution at levels above the boundary
data: `(u - k)₊` with `k ≥ ψ` vanishes on the lateral boundary, since `u - ψ ∈ H¹₀(U)` at almost
every time. This file supplies these facts about `H¹₀(U)` (`H01`), on an open set `U` of finite
measure:

* `H01_of_memH10`: an `H¹(U)` function of the elliptic regularity library which is in its `H¹₀(U)`
  is in `H01` with the same gradient;
* `H01.posPart_sub_const`: `(v - k)₊ ∈ H¹₀(U)` for `k ≥ 0`, with gradient `1_{v > k} ∇v`;
* `H01_of_nonneg_of_le`: `w ∈ H¹(U)` with `0 ≤ w ≤ f` a.e., `f ∈ H¹₀(U)`, is in `H¹₀(U)`;
* `H01_of_abs_le`: the same under `0 ≤ w ≤ |f|`;
* `H01_max`, `H01_min`, `H01_abs`, `H01.truncate`: the lattice operations;
* `H01.posPart_add_sub`: `(v + g - k)₊ ∈ H¹₀(U)` for `v ∈ H¹₀(U)`, `g ∈ H¹(U)` and `g ≤ k`;
* `IsParabolicDirichletZero.ae_slice_posPart_add_sub`: the same at almost every time slice of
  `H¹_par,⊔` data.

CORRESPONDENCE: no line of AKM states these lemmas; they are the lattice facts about `H¹₀(U)` used
in the De Giorgi–Nash–Moser theory behind AKM.txt 30288–30289.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ} {U : Set (Vec d)}

/-- **The library's `H¹₀(U)` gives `H01`.** An `H¹(U)` function `f` of the elliptic regularity
library whose representative is in the library's `H¹₀(U)` is in `H¹₀(U)` with the gradient `f.grad`
(weak gradients agree a.e. on the open set `U`). -/
theorem H01_of_memH10 (hU : IsOpen U) (hUt : volume U ≠ ⊤) (f : PDE.H1Function U)
    (hf : PDE.MemH10 U f.toFun) : H01 U f.toFun f.grad := by
  obtain ⟨W, hW⟩ := hf
  have h0 := H01_of_h10Function hUt W
  rw [hW] at h0
  refine h0.congr_gradient_ae hU ?_
  have hcoord : ∀ i : Fin d, (fun x => W.toH1Function.grad x i) =ᵐ[volume.restrict U]
      (fun x => f.grad x i) := by
    intro i
    refine PDE.HasWeakPartialDerivOn.ae_eq hU
      (PDE.Ch4Infra.locallyIntegrableOn_of_memL2On (W.toH1Function.gradMemL2 i))
      (PDE.Ch4Infra.locallyIntegrableOn_of_memL2On (f.gradMemL2 i)) ?_ (f.hasWeakGradient i)
    have h := W.toH1Function.hasWeakGradient i
    rwa [hW] at h
  filter_upwards [ae_all_iff.2 hcoord] with x hx
  exact funext hx

/-- **`(v - k)₊ ∈ H¹₀(U)` for `k ≥ 0`**, with gradient `1_{v > k} ∇v`: the library's truncation
`PDE.Ch4Infra.memH10_positivePart`. -/
theorem H01.posPart_sub_const (hU : IsOpen U) (hUt : volume U ≠ ⊤) {v : Vec d → ℝ}
    {g : Vec d → Vec d} (hv : H01 U v g) {k : ℝ} (hk : 0 ≤ k) :
    H01 U (fun x => max (v x - k) 0) ({y | k < v y}.indicator g) :=
  H01_of_memH10 hU hUt _ (PDE.Ch4Infra.memH10_positivePart hU hUt hv.toH10Function hk)


/-- The pointwise estimate behind `H01_of_nonneg_of_le`: for `0 ≤ w ≤ b`, the truncation
`(min (w, a₊))₊` of `w` (written with positive parts) is within `|b - a|` of `w`. -/
private theorem abs_sub_truncation_le {w a b : ℝ} (h0 : 0 ≤ w) (hb : w ≤ b) :
    |w - max (w - max (w - max (a - 0) 0 - 0) 0 - 0) 0| ≤ |a - b| := by
  simp only [sub_zero]
  have hm : 0 ≤ w - max (w - max a 0) 0 := by
    rcases le_total (w - max a 0) 0 with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith [le_max_right a 0]
  rw [max_eq_left hm, sub_sub_cancel, abs_of_nonneg (le_max_right _ _), abs_sub_comm]
  exact max_le (by linarith [le_max_left a 0, le_abs_self (b - a)]) (abs_nonneg _)

/-- **Domination by an `H¹₀(U)` function.** On an open set `U` of finite measure, a function
`w ∈ H¹(U)` with `0 ≤ w ≤ f` a.e. in `U` for some `f ∈ H¹₀(U)` is in `H¹₀(U)`, with its own
gradient. The approximations are `(min (w, (φₙ)₊))₊`, with `φₙ` the smooth compactly supported
approximations of `f` along an a.e. convergent subsequence: they vanish off the support of `φₙ`,
and their gradients converge by three applications of the library's convergence of truncated
gradients `PDE.Ch4Infra.tendsto_posPartGrad_eLpNorm`; in the limit the truncations disappear since
`w ≤ f` and `∇w = 0` a.e. on `{w = 0}`. -/
theorem H01_of_nonneg_of_le (hU : IsOpen U) (hUt : volume U ≠ ⊤) (w : PDE.H1Function U)
    {f : Vec d → ℝ} {Df : Vec d → Vec d} (hf : H01 U f Df)
    (h0 : ∀ᵐ x ∂(volume.restrict U), 0 ≤ w.toFun x)
    (hle : ∀ᵐ x ∂(volume.restrict U), w.toFun x ≤ f x) : H01 U w.toFun w.grad := by
  refine H01_of_memH10 hU hUt w ?_
  set F := hf.toH10Function with hFdef
  obtain ⟨σ, hσ, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
    F.tendsto_approx).exists_seq_tendsto_ae
  have hσt : Tendsto σ atTop atTop := hσ.tendsto_atTop
  let pos : PDE.H1Function U → PDE.H1Function U := fun u =>
    PDE.Ch4Infra.positivePartOpen hU u 0 (PDE.Ch4Infra.memL2On_positivePart_of_finite u hUt 0)
  let φ : ℕ → PDE.H1Function U := fun k =>
    (PDE.H10Function.ofContDiff hU (F.approx_smooth (σ k)) (F.approx_hasCompactSupport (σ k))
      (F.approx_support_subset (σ k))).toH1Function
  let Fh : PDE.H1Function U := F.toH1Function
  let A : ℕ → PDE.H1Function U := fun k => w - pos (φ k)
  let Ainf : PDE.H1Function U := w - pos Fh
  let M : ℕ → PDE.H1Function U := fun k => w - pos (A k)
  let Minf : PDE.H1Function U := w - pos Ainf
  let G : ℕ → PDE.H1Function U := fun k => pos (M k)
  -- convergence a.e. of the values
  have haeφ : ∀ᵐ x ∂(volume.restrict U), Tendsto (fun k => (φ k).toFun x) atTop (𝓝 (Fh.toFun x)) :=
    hae
  have haeA : ∀ᵐ x ∂(volume.restrict U),
      Tendsto (fun k => (A k).toFun x) atTop (𝓝 (Ainf.toFun x)) := by
    filter_upwards [haeφ] with x hx
    exact tendsto_const_nhds.sub ((hx.sub_const 0).max tendsto_const_nhds)
  have haeM : ∀ᵐ x ∂(volume.restrict U),
      Tendsto (fun k => (M k).toFun x) atTop (𝓝 (Minf.toFun x)) := by
    filter_upwards [haeA] with x hx
    exact tendsto_const_nhds.sub ((hx.sub_const 0).max tendsto_const_nhds)
  -- convergence of the truncated gradients, three times
  have hgφ : ∀ i, Tendsto (fun k => eLpNorm (fun x => (φ k).grad x i - Fh.grad x i) 2
      (volume.restrict U)) atTop (𝓝 0) := fun i => (F.tendsto_approx_grad i).comp hσt
  have h1 : ∀ i, Tendsto (fun k => eLpNorm (fun x => PDE.Ch4Infra.posPartGrad (φ k) 0 x i -
      PDE.Ch4Infra.posPartGrad Fh 0 x i) 2 (volume.restrict U)) atTop (𝓝 0) := fun i =>
    PDE.Ch4Infra.tendsto_posPartGrad_eLpNorm hU hUt Fh φ 0 hgφ haeφ i
  have hgA : ∀ i, Tendsto (fun k => eLpNorm (fun x => (A k).grad x i - Ainf.grad x i) 2
      (volume.restrict U)) atTop (𝓝 0) := by
    intro i
    refine (h1 i).congr fun k => ?_
    rw [PDE.eLpNorm_sub_swap]
    congr 1
    funext x
    simp only [A, Ainf, pos, PDE.H1Function.sub_grad, PDE.Ch4Infra.positivePartOpen, Pi.sub_apply]
    ring
  have h2 : ∀ i, Tendsto (fun k => eLpNorm (fun x => PDE.Ch4Infra.posPartGrad (A k) 0 x i -
      PDE.Ch4Infra.posPartGrad Ainf 0 x i) 2 (volume.restrict U)) atTop (𝓝 0) := fun i =>
    PDE.Ch4Infra.tendsto_posPartGrad_eLpNorm hU hUt Ainf A 0 hgA haeA i
  have hgM : ∀ i, Tendsto (fun k => eLpNorm (fun x => (M k).grad x i - Minf.grad x i) 2
      (volume.restrict U)) atTop (𝓝 0) := by
    intro i
    refine (h2 i).congr fun k => ?_
    rw [PDE.eLpNorm_sub_swap]
    congr 1
    funext x
    simp only [M, Minf, pos, PDE.H1Function.sub_grad, PDE.Ch4Infra.positivePartOpen, Pi.sub_apply]
    ring
  have h3 : ∀ i, Tendsto (fun k => eLpNorm (fun x => PDE.Ch4Infra.posPartGrad (M k) 0 x i -
      PDE.Ch4Infra.posPartGrad Minf 0 x i) 2 (volume.restrict U)) atTop (𝓝 0) := fun i =>
    PDE.Ch4Infra.tendsto_posPartGrad_eLpNorm hU hUt Minf M 0 hgM haeM i
  -- in the limit the truncations disappear
  have hlim : ∀ᵐ x ∂(volume.restrict U), w.grad x = PDE.Ch4Infra.posPartGrad Minf 0 x := by
    filter_upwards [h0, hle, PDE.Ch4Infra.grad_ae_zero_on_level_set hU hUt w 0] with x hx0 hxle hxz
    have hA : Ainf.toFun x ≤ 0 := by
      show w.toFun x - max (f x - 0) 0 ≤ 0
      linarith [le_max_left (f x - 0) 0]
    have hM : Minf.toFun x = w.toFun x := by
      show w.toFun x - max (Ainf.toFun x - 0) 0 = w.toFun x
      rw [sub_zero, max_eq_right hA, sub_zero]
    have hMg : Minf.grad x = w.grad x := by
      show w.grad x - {y | 0 < Ainf.toFun y}.indicator Ainf.grad x = w.grad x
      rw [Set.indicator_of_notMem (show x ∉ {y | 0 < Ainf.toFun y} from not_lt.2 hA), sub_zero]
    show w.grad x = {y | 0 < Minf.toFun y}.indicator Minf.grad x
    rcases hx0.lt_or_eq with hp | hz
    · rw [Set.indicator_of_mem (show x ∈ {y | 0 < Minf.toFun y} from by
        show 0 < Minf.toFun x
        rw [hM]; exact hp), hMg]
    · rw [Set.indicator_of_notMem (show x ∉ {y | 0 < Minf.toFun y} from by
        show ¬ 0 < Minf.toFun x
        rw [hM, ← hz]; exact lt_irrefl 0), hxz hz.symm]
  refine PDE.memH10_of_tendsto_H1 hU w G (fun k => ?_) ?_ (fun i => ?_)
  · refine ⟨PDE.Ch4Infra.toH10OfCompact hU (G k) (F.approx_support_subset (σ k))
      (F.approx_hasCompactSupport (σ k)) (fun x _ hx => ?_), rfl⟩
    have hφ0 : F.approx (σ k) x = 0 := image_eq_zero_of_notMem_tsupport hx
    show max (w.toFun x - max (w.toFun x - max (F.approx (σ k) x - 0) 0 - 0) 0 - 0) 0 = 0
    rw [hφ0]
    rcases le_total (w.toFun x) 0 with h | h
    · simp [max_eq_right h]
    · simp [max_eq_left h]
  · have hφf : Tendsto (fun k => eLpNorm (fun x => F.approx (σ k) x - f x) 2
        (volume.restrict U)) atTop (𝓝 0) := F.tendsto_approx.comp hσt
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hφf (fun k => bot_le)
      (fun k => ?_)
    beta_reduce
    refine eLpNorm_mono_ae
      (w.memL2.aestronglyMeasurable.sub (G k).memL2.aestronglyMeasurable) ?_
    filter_upwards [h0, hle] with x hx0 hxle
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact abs_sub_truncation_le hx0 hxle
  · refine (h3 i).congr' ?_
    refine Eventually.of_forall fun k => ?_
    beta_reduce
    rw [PDE.eLpNorm_sub_swap]
    refine eLpNorm_congr_ae ?_
    filter_upwards [hlim] with x hx
    show PDE.Ch4Infra.posPartGrad Minf 0 x i - PDE.Ch4Infra.posPartGrad (M k) 0 x i =
      w.grad x i - PDE.Ch4Infra.posPartGrad (M k) 0 x i
    rw [hx]

/-- `-f ∈ H¹₀(U)` with gradient `-Df`. -/
theorem H01.neg {f : Vec d → ℝ} {Df : Vec d → Vec d} (hf : H01 U f Df) :
    H01 U (fun x => -f x) (fun x => -Df x) :=
  (hf.linearCombination hf (-1) 0).congr (fun x => by ring) (fun x => by simp)

/-- **`|f| ∈ H¹₀(U)`** for `f ∈ H¹₀(U)`, with gradient `1_{f > 0} ∇f - 1_{f < 0} ∇f`:
`|f| = f₊ + (-f)₊`. -/
theorem H01_abs (hU : IsOpen U) (hUt : volume U ≠ ⊤) {f : Vec d → ℝ} {Df : Vec d → Vec d}
    (hf : H01 U f Df) :
    H01 U (fun x => |f x|) (fun x => {y | 0 < f y}.indicator Df x +
      {y | 0 < -f y}.indicator (fun y => -Df y) x) := by
  have h1 := hf.posPart_sub_const hU hUt le_rfl
  have h2 := hf.neg.posPart_sub_const hU hUt le_rfl
  refine (h1.linearCombination h2 1 1).congr (fun x => ?_) (fun x => by simp only [one_smul])
  rcases le_total (f x) 0 with h | h
  · rw [max_eq_right (by linarith : f x - 0 ≤ 0), max_eq_left (by linarith : 0 ≤ -f x - 0),
      abs_of_nonpos h]
    ring
  · rw [max_eq_left (by linarith : 0 ≤ f x - 0), max_eq_right (by linarith : -f x - 0 ≤ 0),
      abs_of_nonneg h]
    ring

/-- **Domination by `|f|`, `f ∈ H¹₀(U)`.** On an open set `U` of finite measure, `w ∈ H¹(U)` with
`0 ≤ w ≤ |f|` a.e. in `U` is in `H¹₀(U)`, with its own gradient. -/
theorem H01_of_abs_le (hU : IsOpen U) (hUt : volume U ≠ ⊤) (w : PDE.H1Function U)
    {f : Vec d → ℝ} {Df : Vec d → Vec d} (hf : H01 U f Df)
    (h0 : ∀ᵐ x ∂(volume.restrict U), 0 ≤ w.toFun x)
    (hle : ∀ᵐ x ∂(volume.restrict U), w.toFun x ≤ |f x|) : H01 U w.toFun w.grad :=
  H01_of_nonneg_of_le hU hUt w (H01_abs hU hUt hf) h0 hle

/-- **`max (u, v) ∈ H¹₀(U)`** for `u, v ∈ H¹₀(U)`, with gradient `∇u + 1_{v > u} (∇v - ∇u)`:
`max (u, v) = u + (v - u)₊`. -/
theorem H01_max (hU : IsOpen U) (hUt : volume U ≠ ⊤) {u v : Vec d → ℝ} {Du Dv : Vec d → Vec d}
    (hu : H01 U u Du) (hv : H01 U v Dv) :
    H01 U (fun x => max (u x) (v x))
      (fun x => Du x + {y | 0 < v y - u y}.indicator (fun y => Dv y - Du y) x) := by
  have h := (hv.sub hu).posPart_sub_const hU hUt le_rfl
  refine (hu.linearCombination h 1 1).congr (fun x => ?_) (fun x => by simp only [one_smul])
  rcases le_total (u x) (v x) with hl | hl
  · rw [max_eq_left (by linarith : 0 ≤ v x - u x - 0), max_eq_right hl]; ring
  · rw [max_eq_right (by linarith : v x - u x - 0 ≤ 0), max_eq_left hl]; ring

/-- **`min (u, v) ∈ H¹₀(U)`** for `u, v ∈ H¹₀(U)`, with gradient `∇u - 1_{u > v} (∇u - ∇v)`:
`min (u, v) = u - (u - v)₊`. -/
theorem H01_min (hU : IsOpen U) (hUt : volume U ≠ ⊤) {u v : Vec d → ℝ} {Du Dv : Vec d → Vec d}
    (hu : H01 U u Du) (hv : H01 U v Dv) :
    H01 U (fun x => min (u x) (v x))
      (fun x => Du x - {y | 0 < u y - v y}.indicator (fun y => Du y - Dv y) x) := by
  have h := (hu.sub hv).posPart_sub_const hU hUt le_rfl
  refine (hu.sub h).congr (fun x => ?_) (fun x => rfl)
  rcases le_total (u x) (v x) with hl | hl
  · rw [max_eq_right (by linarith : u x - v x - 0 ≤ 0), min_eq_left hl]; ring
  · rw [max_eq_left (by linarith : 0 ≤ u x - v x - 0), min_eq_right hl]; ring

/-- **Truncation at the levels `±k`**, `k ≥ 0`: `max (min (v, k), -k) ∈ H¹₀(U)` for `v ∈ H¹₀(U)`,
with gradient `1_{-k ≤ v ≤ k} ∇v`: it is `v - (v - k)₊ + (-v - k)₊`. -/
theorem H01.truncate (hU : IsOpen U) (hUt : volume U ≠ ⊤) {v : Vec d → ℝ} {Dv : Vec d → Vec d}
    (hv : H01 U v Dv) {k : ℝ} (hk : 0 ≤ k) :
    H01 U (fun x => max (min (v x) k) (-k)) ({y | -k ≤ v y ∧ v y ≤ k}.indicator Dv) := by
  have h1 := hv.posPart_sub_const hU hUt hk
  have h2 := hv.neg.posPart_sub_const hU hUt hk
  refine ((hv.sub h1).linearCombination h2 1 1).congr (fun x => ?_) (fun x => ?_)
  · simp only [one_mul, max_def, min_def]
    split_ifs <;> linarith
  · simp only [one_smul, Set.indicator_apply, Set.mem_ofPred_eq]
    by_cases h1 : k < v x
    · have h2 : ¬ k < -v x := not_lt.2 (by linarith)
      have h3 : ¬ (-k ≤ v x ∧ v x ≤ k) := fun h => by linarith [h.2]
      simp [h1, h2, h3]
    · by_cases h2 : k < -v x
      · have h3 : ¬ (-k ≤ v x ∧ v x ≤ k) := fun h => by linarith [h.1]
        simp [h1, h2, h3]
      · have h3 : -k ≤ v x ∧ v x ≤ k := ⟨by linarith, by linarith⟩
        simp [h1, h2, h3]

/-- **Truncation above boundary data.** On an open set `U` of finite measure, let `v ∈ H¹₀(U)` and
`g ∈ H¹(U)` with `g ≤ k` a.e. in `U`. Then `(v + g - k)₊ ∈ H¹₀(U)`, with gradient
`1_{v + g > k} (∇v + ∇g)`: it lies between `0` and `|v|`. With `v = u - ψ` and `g = ψ` this is the
truncation `(u - k)₊` of a solution at a level `k` above its boundary values `ψ`. -/
theorem H01.posPart_add_sub (hU : IsOpen U) (hUt : volume U ≠ ⊤) {v : Vec d → ℝ}
    {Dv : Vec d → Vec d} (hv : H01 U v Dv) (g : PDE.H1Function U) {k : ℝ}
    (hg : ∀ᵐ x ∂(volume.restrict U), g.toFun x ≤ k) :
    H01 U (fun x => max (v x + g.toFun x - k) 0)
      ({y | k < v y + g.toFun y}.indicator (fun y => Dv y + g.grad y)) := by
  let S : PDE.H1Function U := toH1FunctionOn hv.1 (fun i => MemLp.eval hv.2.1 i) hv.2.2.1 + g
  let W : PDE.H1Function U :=
    PDE.Ch4Infra.positivePartOpen hU S k (PDE.Ch4Infra.memL2On_positivePart_of_finite S hUt k)
  have h := H01_of_abs_le hU hUt W hv (Eventually.of_forall fun x => le_max_right _ _) (by
    filter_upwards [hg] with x hx
    show max (v x + g.toFun x - k) 0 ≤ |v x|
    exact max_le (by linarith [le_abs_self (v x)]) (abs_nonneg _))
  exact h

/-- **Time slices of `H¹_par,⊔` data truncated above the boundary data.** Let `v` (with spatial
gradient `Dv`) be in `H¹_par,⊔((t₀, t₁) × U)` (`IsParabolicDirichletZero`) and `ψ ∈ H¹_par` with
`ψ ≤ k` on `U × (t₀, t₁)`. At almost every time `t`, `(v + ψ - k)₊(·, t) ∈ H¹₀(U)` with gradient
`1_{v + ψ > k} (Dv + ∇ψ)(·, t)`. -/
theorem IsParabolicDirichletZero.ae_slice_posPart_add_sub (hU : IsOpen U) (hUt : volume U ≠ ⊤)
    {t₀ t₁ : ℝ} {v : Vec d × ℝ → ℝ} {Dv : Vec d × ℝ → Vec d}
    (hv : IsParabolicDirichletZero U t₀ t₁ v Dv) (ψ : PDE.ParH1Function U (Ioo t₀ t₁)) {k : ℝ}
    (hψ : ∀ z ∈ U ×ˢ Ioo t₀ t₁, ψ.toFun z ≤ k) :
    ∀ᵐ t ∂(volume.restrict (Ioo t₀ t₁)),
      H01 U (fun x => max (v (x, t) + ψ.toFun (x, t) - k) 0)
        ({y | k < v (y, t) + ψ.toFun (y, t)}.indicator (fun y => Dv (y, t) + ψ.grad (y, t))) := by
  have hvalue := PDE.Parabolic.Energy.ae_slice_memLp hU.measurableSet ψ.memL2
  have hgrad (i : Fin d) := PDE.Parabolic.Energy.ae_slice_memLp hU.measurableSet (ψ.gradMemL2 i)
  filter_upwards [hv.1, hvalue, ae_all_iff.2 hgrad, ψ.sliceWeakGradient,
    ae_restrict_mem measurableSet_Ioo] with t ht hψt hgt hw htI
  let g : PDE.H1Function U :=
    ⟨PDE.parSlice ψ.toFun t, PDE.parSlice ψ.grad t,
      (memLp_indicator_iff_restrict hU.measurableSet).1 hψt,
      fun i => (memLp_indicator_iff_restrict hU.measurableSet).1 (hgt i), hw⟩
  have hgk : ∀ᵐ x ∂(volume.restrict U), g.toFun x ≤ k :=
    ae_restrict_of_forall_mem hU.measurableSet fun x hx => hψ (x, t) ⟨hx, htI⟩
  exact ht.posPart_add_sub hU hUt g hgk

end QSH
