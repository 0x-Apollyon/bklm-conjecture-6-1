module

public import BKLMWickGradeSurjective
public import BKLMWickTensorProjection
public import BKLMHermiteActualStein

@[expose] public section


noncomputable section
namespace BKLMWickCoordinateExpansion
open BKLMWickPureTensor BKLMWickTensorProjection BKLMWickHermiteGrade BKLMHermiteTensor
open BKLMHermiteHomogeneousAdjoint
variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J]
local notation "V" => EuclideanSpace ℝ ι

omit [Fintype ι] in
theorem toLp_update (x : ι → ℝ) (i : ι) (t : ℝ) :
    (WithLp.toLp 2 (Function.update x i t) : V) =
      WithLp.toLp 2 x + (t-x i) • EuclideanSpace.single i 1 := by
  ext j
  by_cases h : j=i
  · subst j
    simp [Function.update_self, PiLp.add_apply, PiLp.smul_apply]
  · simp [PiLp.add_apply, PiLp.smul_apply, h]

theorem derivative (p : ℕ) (c : J → ℝ) (u : J → V) (x : ι → ℝ) (i : ι) :
    HasDerivAt (fun t => wick (p+1) c u (WithLp.toLp 2 (Function.update x i t)))
      ((wickGradient p c u (WithLp.toLp 2 x)) i) (x i) := by
  have h := (wick_gradient_correct p c u (WithLp.toLp 2 x) (EuclideanSpace.single i 1)).comp_of_eq (x i)
      ((hasDerivAt_id (x i)).sub_const (x i)) (by simp)
  simpa only [Function.comp_def,id_eq,mul_one,EuclideanSpace.inner_single_right,starRingEnd_apply,star_trivial,one_mul,
    ← toLp_update x i] using h

theorem expansion_exists (n : ℕ) (c : J → ℝ) (u : J → V) :
    ∃ (s : Finset {a : ι → ℕ // degree a = n}) (b : s → ℝ),
      ∀ x : ι → ℝ, expansion (fun a : s => a.val.val) b x =
        wick n c u (WithLp.toLp 2 x) := by
  classical
  let f := fun x : ι → ℝ => wick n c u (WithLp.toLp 2 x)
  have hf : f ∈ graded Finset.univ n := by
    have h : (∑ j, c j • fun x : ι → ℝ =>
        BKLMWickJetLeibniz.direction n (u j) (WithLp.toLp 2 x)) ∈ graded Finset.univ n :=
        Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (direction_in_grade _ _)
    have he : f = ∑ j, c j • fun x : ι → ℝ =>
        BKLMWickJetLeibniz.direction n (u j) (WithLp.toLp 2 x) := by
      funext x
      simp [f,wick,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rwa [he]
  have hr : mode '' {a : ι → ℕ | degree a = n ∧ ∀ i ∉ (Finset.univ : Finset ι), a i = 0} =
      Set.range (fun a : {a : ι → ℕ // degree a = n} => mode a.val) := by
    ext y
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ⟨⟨a,ha.1⟩,rfl⟩
    · rintro ⟨a,rfl⟩
      exact ⟨a.val,⟨a.property,by simp⟩,rfl⟩
  rw [graded,hr] at hf
  obtain ⟨b,hb⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hf
  refine ⟨b.support,fun a => b a.val,fun x => ?_⟩
  have hx : (∑ a ∈ b.support, b a * mode a.val x) = f x := by
    simpa [Finsupp.linearCombination_apply,Finsupp.sum,Finset.sum_apply,Pi.smul_apply] using congrFun hb x
  exact (Finset.sum_attach b.support (fun a => b a * mode a.val x)).trans hx

theorem partial_eq (p : ℕ) (c : J → ℝ) (u : J → V)
    {K : Type*} [Fintype K] (a : K → ι → ℕ) (b : K → ℝ)
    (h : ∀ x : ι → ℝ, expansion a b x = wick (p+1) c u (WithLp.toLp 2 x)) (i : ι) (x : ι → ℝ) :
    partialExpansion a b i x = (wickGradient p c u (WithLp.toLp 2 x)) i := by
  have hd := expansion_hasDerivAt a b i x
  simp_rw [h] at hd
  exact hd.unique (derivative p c u x i)

#print axioms derivative
#print axioms expansion_exists
#print axioms partial_eq
end BKLMWickCoordinateExpansion
