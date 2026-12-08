module

public import BKLMFiniteCylinderApprox
public import BKLMApproxTightExpression

@[expose] public section


open Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace BKLMBoxTestStability
open BKLMProductDisagreement BKLMCountableExpression BKLMApproxTightExpression BKLMVariationalApprox

variable {K J : Type*} [TopologicalSpace K] [CompactSpace K]
variable [Fintype J]

def narrow (R : ℝ) (x : ℝ) : ℝ := min R (max (-R) x)

theorem narrow_mem {R : ℝ} (hR : 0 ≤ R) (x : ℝ) :
    narrow R x ∈ Set.Icc (-R) R :=
  ⟨le_min (by linarith) (le_max_left _ _),min_le_left _ _⟩

theorem narrow_of_abs {R x : ℝ} (hx : |x| ≤ R) : narrow R x = x := by
  simp [narrow,max_eq_right (abs_le.mp hx).1,min_eq_right (abs_le.mp hx).2]

omit [Fintype J] in
theorem uniform_box {F : K × (J → ℝ) → ℝ} (hF : Continuous F)
    (R ε : ℝ) (hε : 0 < ε) :
    ∃ d > (0 : ℝ), ∀ k (x y : J → Set.Icc (-R) R),
      (∀ j, |(x j : ℝ)-(y j : ℝ)| < d) →
        |F (k,fun j => (x j : ℝ))-F (k,fun j => (y j : ℝ))| < ε := by
  classical
  by_contra hh
  push Not at hh
  have h (n : ℕ) := hh (tol n) (by unfold tol; positivity)
  choose k x y hxy hFxy using h
  let W := J → Set.Icc (-R) R
  have : CompactSpace (Set.Icc (-R) R) := isCompact_iff_compactSpace.mp isCompact_Icc
  let g : ℕ → K × W × W := fun n => (k n,x n,y n)
  obtain ⟨U,hU⟩ := exists_ultrafilter_le (atTop : Filter ℕ)
  obtain ⟨l,-,hl⟩ := isCompact_univ.ultrafilter_le_nhds (U.map g) (by simp)
  have hk : Tendsto k (U : Filter ℕ) (𝓝 l.1) := continuous_fst.continuousAt.tendsto.comp hl
  have hx : Tendsto x (U : Filter ℕ) (𝓝 l.2.1) :=
    (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hl
  have hy : Tendsto y (U : Filter ℕ) (𝓝 l.2.2) :=
    (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hl
  have he : l.2.1 = l.2.2 := by
    funext j
    have hc := continuous_subtype_val.comp (continuous_apply j : Continuous (fun v : W => v j))
    have ht := ((hc.tendsto l.2.1).comp hx |>.sub ((hc.tendsto l.2.2).comp hy)).abs
    have hl' := le_of_tendsto_of_tendsto ht (tendsto_tol.mono_left hU)
      (Eventually.of_forall fun n => (hxy n j).le)
    exact Subtype.ext (sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hl' (abs_nonneg _))))
  have hco : Continuous (fun z : W => fun j => (z j : ℝ)) :=
    continuous_pi fun j => continuous_subtype_val.comp (continuous_apply j)
  have hfx := (hF.tendsto (l.1,fun j => (l.2.1 j : ℝ))).comp
    (hk.prodMk_nhds ((hco.tendsto _).comp hx))
  have hfy := (hF.tendsto (l.1,fun j => (l.2.2 j : ℝ))).comp
    (hk.prodMk_nhds ((hco.tendsto _).comp hy))
  have hn : Tendsto (fun n => |F (k n,fun j => (x n j : ℝ)) - F (k n,fun j => (y n j : ℝ))|)
      (U : Filter ℕ) (𝓝 0) := by
    simpa only [he,sub_self,abs_zero,Function.comp_apply] using (hfx.sub hfy).abs
  exact hε.not_ge (le_of_tendsto_of_tendsto tendsto_const_nhds hn (Eventually.of_forall hFxy))

theorem eval_control {F : K × (J → ℝ) → ℝ} (hF : Continuous F)
    (hF' : ∀ x, F x ∈ Set.Icc 0 1) (R ε : ℝ) (hR : 0 < R) (hε : 0 < ε) :
    ∃ d > (0 : ℝ), ∀ k (x y : J → ℝ),
      |F (k,x)-F (k,y)| ≤ ε + ∑ j, tail R (x j) + (∑ j, delta (x j) (y j))/d := by
  classical
  obtain ⟨δ,hδ,hunif⟩ := uniform_box hF (R+1) ε hε
  let d : ℝ := min δ 1
  have hd : 0 < d := lt_min hδ (by norm_num)
  refine ⟨d,hd,?_⟩
  intro k x y
  have hmax : |F (k,x)-F (k,y)| ≤ 1 :=
    abs_le.mpr ⟨by linarith [(hF' (k,x)).1,(hF' (k,y)).2],
      by linarith [(hF' (k,x)).2,(hF' (k,y)).1]⟩
  have hn (j : J) : 0 ≤ tail R (x j) := delta_nonneg _ _
  have hm (j : J) : 0 ≤ delta (x j) (y j) := delta_nonneg _ _
  have hs := Finset.sum_nonneg (fun j (_ : j ∈ (Finset.univ : Finset J)) => hn j)
  have ht := div_nonneg (Finset.sum_nonneg (fun j (_ : j ∈ (Finset.univ : Finset J)) => hm j)) hd.le
  by_cases hx : ∀ j, |x j| ≤ R
  swap
  · push Not at hx
    obtain ⟨j,hj⟩ := hx
    have he : tail R (x j) = 1 := by
      rw [tail_eq hR,min_eq_left]
      exact (le_div_iff₀ hR).mpr (by simpa using hj.le)
    have hb := Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset J)) => hn j) (Finset.mem_univ j)
    rw [he] at hb
    linarith
  by_cases hy : ∀ j, |x j-y j| < d
  swap
  · push Not at hy
    obtain ⟨j,hj⟩ := hy
    have h₁ : d ≤ delta (x j) (y j) := le_min (min_le_right _ _) hj
    have h₂ := Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset J)) => hm j) (Finset.mem_univ j)
    have h₃ : (1 : ℝ) ≤ (∑ j, delta (x j) (y j))/d :=
      (le_div_iff₀ hd).mpr (by simpa only [one_mul] using h₁.trans h₂)
    linarith
  have hy' (j : J) : |y j| ≤ R+1 := by
    have h := abs_sub_abs_le_abs_sub (y j) (x j)
    rw [abs_sub_comm (y j) (x j)] at h
    linarith [hx j,hy j,min_le_right δ (1 : ℝ)]
  have hxx (j : J) : x j ∈ Set.Icc (-(R+1)) (R+1) := abs_le.mp ((hx j).trans (by linarith))
  have hyy (j : J) : y j ∈ Set.Icc (-(R+1)) (R+1) := abs_le.mp (hy' j)
  have hh := hunif k (fun j => ⟨x j,hxx j⟩) (fun j => ⟨y j,hyy j⟩)
    (fun j => (hy j).trans_le (min_le_left _ _))
  change |F (k,x)-F (k,y)| < ε at hh
  linarith

variable [MeasurableSpace K] [BorelSpace K]
variable {I : Type*} {Ω : I → Type*} [∀ i, MeasurableSpace (Ω i)] {L : Filter I}
  {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]

theorem expectation_control {F : K × (J → ℝ) → ℝ} (hF : Continuous F)
    (hF' : ∀ x, F x ∈ Set.Icc 0 1) (k : ∀ i, Ω i → K) (hk : ∀ i, Measurable (k i))
    (x : J → Obs Ω) (hx : ∀ j i, Measurable (x j i))
    (tx : ∀ j, Tight L μ (x j)) {p : ℕ → Obs Ω} (hp : ∀ n i, Measurable (p n i))
    (ax : ∀ j, Approx L μ p (x j)) (ε : ℝ) (hε : 0 < ε) :
    ∃ e : J → Expr, ∀ᶠ i in L, (∫ z, |F (k i z,fun j => x j i z) -
      F (k i z,fun j => read p (e j) i z)| ∂μ i) < ε := by
  classical
  let N : ℝ := Fintype.card J + 1
  have hN : 0 < N := by dsimp [N]; positivity
  let d₀ := ε/(4*N)
  have hd₀ : 0 < d₀ := by dsimp [d₀]; positivity
  have ht (j : J) := tx j d₀ hd₀
  choose R hR hR' using ht
  let S : ℝ := 1 + ∑ j, R j
  have hS : 0 < S := lt_of_lt_of_le zero_lt_one
    (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => (hR j).le))
  have hRS (j : J) : R j ≤ S := (Finset.single_le_sum
    (fun j (_ : j ∈ (Finset.univ : Finset J)) => (hR j).le) (Finset.mem_univ j)).trans
      (le_add_of_nonneg_left zero_le_one)
  obtain ⟨d,hd,H⟩ := eval_control hF hF' S (ε/4) hS (by positivity)
  have ha (j : J) := ax j (d*d₀) (mul_pos hd hd₀)
  choose e he using ha
  refine ⟨e,?_⟩
  filter_upwards [eventually_all.2 hR',eventually_all.2 he] with i hI hE
  let y (j : J) := read p (e j) i
  have hy (j : J) : Measurable (y j) := (e j).measurable_read hp i
  have leftm : Measurable (fun z => F (k i z,fun j => x j i z)) := hF.measurable.comp ((hk i).prodMk (measurable_pi_lambda _ fun j => hx j i))
  have rightm : Measurable (fun z => F (k i z,fun j => y j z)) := hF.measurable.comp ((hk i).prodMk (measurable_pi_lambda _ hy))
  have intL : Integrable (fun z => |F (k i z,fun j => x j i z)-F (k i z,fun j => y j z)|) (μ i) := by
    apply Integrable.of_bound (leftm.sub rightm).abs.aestronglyMeasurable 1
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_abs]
    simp only [Pi.sub_apply]
    exact abs_le.mpr ⟨by linarith [(hF' (k i z,fun j => x j i z)).1,(hF' (k i z,fun j => y j z)).2],
      by linarith [(hF' (k i z,fun j => x j i z)).2,(hF' (k i z,fun j => y j z)).1]⟩
  have int1 (j : J) : Integrable (fun z => tail (R j) (x j i z)) (μ i) :=
    integrable_tail (hx j i) _
  have int2 (j : J) : Integrable (fun z => delta (x j i z) (y j z)) (μ i) :=
    integrable_delta (hx j i) (hy j)
  have h1 := integrable_finsetSum (Finset.univ : Finset J) fun j _ => int1 j
  have h2 := integrable_finsetSum (Finset.univ : Finset J) fun j _ => int2 j
  have hL : (∫ z, |F (k i z,fun j => x j i z)-F (k i z,fun j => y j z)| ∂μ i) ≤
      ∫ z, ε/4 + (∑ j, tail (R j) (x j i z))+(∑ j, delta (x j i z) (y j z))/d ∂μ i := by
    apply integral_mono intL (((integrable_const _).add h1).add (h2.div_const _))
    intro z
    refine (H (k i z) (fun j => x j i z) (fun j => y j z)).trans ?_
    simp only [Pi.add_apply]
    gcongr with j
    exact tail_antitone (hR j) (hRS j) _
  have h3 := integral_add ((integrable_const (μ := μ i) (ε/4)).add h1) (h2.div_const d)
  have h4 := integral_add (integrable_const (μ := μ i) (ε/4)) h1
  simp only [Pi.add_apply] at h3
  rw [h3,h4,integral_div d (fun z => ∑ j, delta (x j i z) (y j z)),integral_finsetSum _ (fun j _ => int1 j),
    integral_finsetSum _ (fun j _ => int2 j),integral_const,probReal_univ,one_smul] at hL
  have hA : (∑ j, ∫ z, tail (R j) (x j i z) ∂μ i) ≤ (Fintype.card J : ℝ)*d₀ := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => (hI j).le)
  have hB : (∑ j, ∫ z, delta (x j i z) (y j z) ∂μ i) ≤ (Fintype.card J : ℝ)*(d*d₀) := by
    simpa [y,err] using Finset.sum_le_sum (s := Finset.univ) (fun j _ => (hE j).le)
  have hC : ((Fintype.card J : ℝ)*(d*d₀))/d = (Fintype.card J : ℝ)*d₀ := by field_simp
  have hD := div_le_div_of_nonneg_right hB hd.le
  rw [hC] at hD
  have hN' : (Fintype.card J : ℝ)*d₀ ≤ ε/4 := by
    have heq : N*d₀ = ε/4 := by dsimp [d₀]; field_simp
    exact (mul_le_mul_of_nonneg_right (show (Fintype.card J : ℝ) ≤ N by dsimp [N]; linarith) hd₀.le).trans heq.le
  linarith

#print axioms expectation_control
#print axioms eval_control
end BKLMBoxTestStability
