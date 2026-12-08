module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Tactic
-- Restores the visibility this file had before conversion to a module.
public import Batteries.Classes.Cast
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.List.Count
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.Data.List.Enum
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.NumberTheory.MulChar.Lemmas
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.FreeCommRing
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.RingTheory.Valuation.IsTrivialOn
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Topology.Algebra.Module.UniformConvergence
public import Mathlib.Topology.Algebra.SeparationQuotient.Section
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.WithTopology

@[expose] public section


open Filter

namespace BKLMFrequencySplit

variable {ι K : Type*} [NormedField K] {E : ι → Type*}
variable [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace K (E i)]

/-- Frequency sequences with norm bounded on a filter-large set. -/
def bounded (L : Filter ι) : Submodule K (∀ i, E i) where
  carrier := {x | ∃ M : ℝ, ∀ᶠ i in L, ‖x i‖ ≤ M}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨A, hA⟩ ⟨B, hB⟩
    refine ⟨A+B, ?_⟩
    filter_upwards [hA, hB] with i hi hj
    exact (norm_add_le (x i) (y i)).trans (add_le_add hi hj)
  smul_mem' := by
    rintro c x ⟨A, hA⟩
    refine ⟨‖c‖ * A, ?_⟩
    filter_upwards [hA] with i hi
    change ‖c • x i‖ ≤ ‖c‖ * A
    exact (norm_smul_le c (x i)).trans (mul_le_mul_of_nonneg_left hi (norm_nonneg c))

theorem diverges_of_not_bounded (U : Ultrafilter ι) {x : ∀ i, E i}
    (hx : x ∉ bounded (K := K) (U : Filter ι)) :
    Tendsto (fun i => ‖x i‖) (U : Filter ι) atTop := by
  apply tendsto_atTop.2
  intro M
  have hh : ¬ ∀ᶠ i in (U : Filter ι), ‖x i‖ ≤ M :=
    fun h => hx ⟨M,h⟩
  have hh' : ∀ᶠ i in (U : Filter ι), ¬ ‖x i‖ ≤ M := by
    exact (Ultrafilter.eventually_not).2 hh
  exact hh'.mono fun _ h => (lt_of_not_ge h).le

/-- Split a selected frequency family into bounded and divergent directions,
using a vector-space complement inside the selected span. -/
theorem exists_high_complement (U : Ultrafilter ι)
    (F : Submodule K (∀ i, E i)) :
    ∃ H : Submodule K F, IsCompl ((bounded (K := K) (U : Filter ι)).comap F.subtype) H ∧
      ∀ x : F, x ∈ H → x ≠ 0 →
        Tendsto (fun i => ‖(x : ∀ i, E i) i‖) (U : Filter ι) atTop := by
  obtain ⟨H,hH⟩ := Submodule.exists_isCompl
    ((bounded (K := K) (U : Filter ι)).comap F.subtype)
  refine ⟨H,hH,?_⟩
  intro x hxh hx
  apply diverges_of_not_bounded (K := K) U
  intro hxb
  exact hx (Submodule.disjoint_def.mp hH.disjoint x hxb hxh)

/-- The only exact cancellations in the two independent frequency directions
are the three frequencies related by the order-three action. -/
theorem relation {V : Type*} [AddCommGroup V] [Module K V]
    (z : K) (hz : z ^ 2 + z + 1 = 0) (h1 : z ≠ 1)
    (a b c : V) :
    a + b + c = 0 ∧ a + z • b + z ^ 2 • c = 0 ↔
      b = z • a ∧ c = z ^ 2 • a := by
  have hz3 : z^3 = 1 := by calc
    z^3 = (z-1)*(z^2+z+1)+1 := by ring
    _ = 1 := by rw [hz]; ring
  have hz4 : z^2 * z^2 = z := by calc
    z^2 * z^2 = z^3*z := by ring
    _ = z := by simp [hz3]
  have hd : z - z^2 ≠ 0 := by
    intro hh
    have hh' : z = z^2 := sub_eq_zero.mp hh
    have hfac : z * (z-1) = 0 := by linear_combination -hh
    rcases mul_eq_zero.mp hfac with h | h
    · simp [h] at hz
    · exact h1 (sub_eq_zero.mp h)
  constructor
  · rintro ⟨hs,ht⟩
    have hc : c = -a-b := by
      calc
        c = (a+b+c)-a-b := by abel
        _ = -a-b := by rw [hs]; abel
    have hb0 : (z-z^2) • (b - z • a) = 0 := by
      have hcoef : (z-z^2)*z = z^2-1 := by linear_combination -hz3
      rw [smul_sub, smul_smul, hcoef, sub_smul, sub_smul, one_smul]
      rw [hc, smul_sub, smul_neg] at ht
      convert ht using 1; abel
    have hb : b = z • a := sub_eq_zero.mp ((smul_eq_zero.mp hb0).resolve_left hd)
    refine ⟨hb,?_⟩
    rw [hc,hb]
    have hh : z^2 • a + z • a + a = 0 := calc
      _ = (z^2+z+1) • a := by rw [add_smul, add_smul, one_smul]
      _ = 0 := by rw [hz, zero_smul]
    calc
      -a-z • a = z^2 • a - (z^2 • a + z • a + a) := by abel
      _ = z^2 • a := by rw [hh, sub_zero]
  · rintro ⟨rfl,rfl⟩
    have hh : z^2 • a + z • a + a = 0 := calc
      _ = (z^2+z+1) • a := by rw [add_smul, add_smul, one_smul]
      _ = 0 := by rw [hz, zero_smul]
    constructor
    · convert hh using 1; abel
    · rw [smul_smul, smul_smul, hz4, ← pow_two z]
      convert hh using 1; abel

/-- Conditional phase variance of the two independent Gaussian seeds. -/
noncomputable def variance (z : K) (a b c : ∀ i, E i) (i : ι) : ℝ :=
  (‖a i + b i + c i‖^2 + ‖a i + z • b i + z^2 • c i‖^2) / 2

theorem exact_or_variance_diverges (U : Ultrafilter ι) (H : Submodule K (∀ i, E i))
    (hH : Disjoint (bounded (K := K) (U : Filter ι)) H)
    (z : K) (hz : z^2+z+1=0) (h1 : z ≠ 1)
    {a b c : ∀ i, E i} (ha : a ∈ H) (hb : b ∈ H) (hc : c ∈ H)
    (hneq : ¬ (b = z • a ∧ c = z^2 • a)) :
    Tendsto (variance z a b c) (U : Filter ι) atTop := by
  have hs : ¬ (a+b+c=0 ∧ a+z • b+z^2 • c=0) :=
    fun h => hneq ((relation z hz h1 a b c).mp h)
  have hd (x : ∀ i, E i) (hx : x ∈ H) (hx' : x ≠ 0) :
      Tendsto (fun i => ‖x i‖) (U : Filter ι) atTop := by
    apply diverges_of_not_bounded (K := K) U
    intro hxb
    exact hx' (Submodule.disjoint_def.mp hH x hxb hx)
  apply tendsto_atTop.2
  intro M
  by_cases h : a+b+c=0
  · have h' : a+z • b+z^2 • c ≠ 0 := fun h' => hs ⟨h,h'⟩
    have hd' := hd _ (H.add_mem (H.add_mem ha (H.smul_mem _ hb)) (H.smul_mem _ hc)) h'
    filter_upwards [(tendsto_atTop.1 hd') (max 1 (2*M))] with i hi
    change max 1 (2*M) ≤ ‖a i + z • b i + z^2 • c i‖ at hi
    have hbig := (le_max_left 1 (2*M)).trans hi
    have hm := (le_max_right 1 (2*M)).trans hi
    unfold variance
    nlinarith [sq_nonneg ‖a i + b i + c i‖,
      mul_nonneg (sub_nonneg.mpr hbig) (norm_nonneg (a i + z • b i + z^2 • c i))]
  · have hd' := hd _ (H.add_mem (H.add_mem ha hb) hc) h
    filter_upwards [(tendsto_atTop.1 hd') (max 1 (2*M))] with i hi
    change max 1 (2*M) ≤ ‖a i + b i + c i‖ at hi
    have hbig := (le_max_left 1 (2*M)).trans hi
    have hm := (le_max_right 1 (2*M)).trans hi
    unfold variance
    nlinarith [sq_nonneg ‖a i + z • b i + z^2 • c i‖,
      mul_nonneg (sub_nonneg.mpr hbig) (norm_nonneg (a i + b i + c i))]

/-- The Haar character condition for the independent common base and shift. -/
theorem haar_relation {V : Type*} [AddCommGroup V] [Module K V]
    (z : K) (hz : z^2+z+1=0) (h1 : z ≠ 1) (a b c : V) :
    a+b+c=0 ∧ b-z^2 • c=0 ↔ b=z • a ∧ c=z^2 • a := by
  rw [← relation z hz h1 a b c]
  have h (hs : a+b+c=0) :
      a+z • b+z^2 • c = (z-1) • (b-z^2 • c) := by
    have hc : a = -b-c := by
      calc
        a = (a+b+c)-b-c := by abel
        _ = -b-c := by rw [hs]; abel
    have hc' : (z-1)*z^2 = 1-z^2 := by
      have hz3 : z^3=1 := calc
        _ = (z-1)*(z^2+z+1)+1 := by ring
        _ = 1 := by rw [hz]; ring
      linear_combination hz3
    rw [smul_sub, smul_smul, hc', sub_smul, sub_smul, one_smul, one_smul, hc]
    abel
  constructor
  · rintro ⟨hs,hb⟩
    exact ⟨hs, by rw [h hs,hb,smul_zero]⟩
  · rintro ⟨hs,hb⟩
    exact ⟨hs, (smul_eq_zero.mp ((h hs).symm.trans hb)).resolve_left (sub_ne_zero.mpr h1)⟩

theorem matched_variance_zero (z : K) (hz : z^2+z+1=0) (h1 : z ≠ 1)
    (a : ∀ i, E i) (i : ι) : variance z a (z • a) (z^2 • a) i = 0 := by
  obtain ⟨hs,ht⟩ := (relation z hz h1 (a i) (z • a i) (z^2 • a i)).2 ⟨rfl,rfl⟩
  change (‖a i + z • a i + z^2 • a i‖^2 +
    ‖a i + z • (z • a i) + z^2 • (z^2 • a i)‖^2)/2 = 0
  rw [hs,ht]
  norm_num

#print axioms haar_relation
#print axioms matched_variance_zero
#print axioms exact_or_variance_diverges
#print axioms bounded
#print axioms diverges_of_not_bounded
#print axioms exists_high_complement
#print axioms relation

end BKLMFrequencySplit
