module

public import BKLMActualFeatureClass

@[expose] public section

open Filter
open scoped Topology
noncomputable section
namespace BKLMFiniteCylinderApprox

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
def truncate (z : K) (N : ℕ) (x : ℕ → K) (n : ℕ) : K := if n < N then x n else z

omit [CompactSpace K] [T2Space K] in
theorem continuous_truncate (z : K) (N : ℕ) : Continuous (truncate z N) := by
  apply continuous_pi
  intro n
  by_cases hn : n < N
  · simpa only [truncate,if_pos hn] using (continuous_apply n : Continuous (fun x : ℕ → K => x n))
  · simpa only [truncate,if_neg hn] using (continuous_const : Continuous (fun _ : ℕ → K => z))

theorem finite_coordinates {f : (ℕ → K) → ℝ} (hf : Continuous f) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ x y : ℕ → K, (∀ n < N, x n = y n) → |f x-f y| < ε := by
  classical
  by_contra hc
  push Not at hc
  choose x y hxy hd using hc
  obtain ⟨U,hU⟩ := exists_ultrafilter_le (atTop : Filter ℕ)
  let s := fun n => (x n,y n)
  obtain ⟨p,-,hp⟩ := isCompact_univ.ultrafilter_le_nhds (U.map s) (by simp)
  have hx : Tendsto x (U : Filter ℕ) (𝓝 p.1) := continuous_fst.continuousAt.tendsto.comp hp
  have hy : Tendsto y (U : Filter ℕ) (𝓝 p.2) := continuous_snd.continuousAt.tendsto.comp hp
  have he : p.1 = p.2 := by
    funext k
    have h1 := ((continuous_apply k).tendsto p.1).comp hx
    have h2 := ((continuous_apply k).tendsto p.2).comp hy
    have hI : ∀ᶠ n in (U : Filter ℕ), x n k = y n k :=
      (eventually_gt_atTop k).filter_mono hU |>.mono (fun n hn => hxy n k hn)
    exact tendsto_nhds_unique (h1.congr' hI) h2
  have ht : Tendsto (fun n => |f (x n)-f (y n)|) (U : Filter ℕ) (𝓝 0) := by
    simpa only [he,sub_self,abs_zero,Function.comp_apply] using
      (((hf.tendsto p.1).comp hx).sub ((hf.tendsto p.2).comp hy)).abs
  have hh := le_of_tendsto_of_tendsto tendsto_const_nhds ht (Eventually.of_forall hd)
  exact hε.not_ge hh

theorem uniformly_truncate (z : K) {f : (ℕ → K) → ℝ} (hf : Continuous f) (ε : ℝ) (hε : 0 < ε) :
    ∃ N, ∀ x, |f x-f (truncate z N x)| < ε := by
  obtain ⟨N,hN⟩ := finite_coordinates hf ε hε
  exact ⟨N,fun x => hN x _ (fun n hn => by simp only [truncate,if_pos hn])⟩

#print axioms finite_coordinates
#print axioms uniformly_truncate
end BKLMFiniteCylinderApprox
