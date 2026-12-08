module

public import BKLMHermiteRayPolynomial
public import BKLMWickRayPolynomial
public import BKLMWickModeCandidate

@[expose] public section


noncomputable section
namespace BKLMWickModeSurjective
open BKLMHermiteTensor BKLMWickHermiteGrade BKLMHermiteRayPolynomial
open BKLMWickRayPolynomial BKLMWickModeCandidate BKLMWickPureTensor
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "V" => EuclideanSpace ℝ ι

def exponent (a : ι → ℕ) : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm a

omit [DecidableEq ι] in
theorem exponent_injective : Function.Injective (exponent (ι:=ι)) :=
  Finsupp.equivFunOnFinite.symm.injective

omit [DecidableEq ι] in
theorem eval_monomial_full (x : ι → ℝ) (a : ι → ℕ) (c : ℝ) :
    MvPolynomial.eval x (MvPolynomial.monomial (exponent a) c) =
      c * ∏ i, x i ^ a i := by
  rw [MvPolynomial.eval_monomial]
  congr 1
  exact (Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (by simp))

/-- Within a fixed Hermite grade the top coefficient taken along every
real ray determines the function. This needs no asymptotic or measure
argument, only the injectivity of monomials as multivariate polynomials. -/
theorem grade_zero_of_ray_top_zero (n : ℕ) (f : (ι → ℝ) → ℝ)
    (hf : f ∈ graded Finset.univ n)
    (h : ∀ x : ι → ℝ, ∃ P : Polynomial ℝ,
      (∀ t, P.eval t = f (fun i => t*x i)) ∧ P.coeff n = 0) : f = 0 := by
  classical
  let G := {a : ι → ℕ // degree a = n}
  have hr : mode '' {a : ι → ℕ | degree a = n ∧ ∀ i ∉ (Finset.univ : Finset ι), a i = 0} =
      Set.range (fun a : G => mode a.val) := by
    ext y
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ⟨⟨a,ha.1⟩,rfl⟩
    · rintro ⟨a,rfl⟩
      exact ⟨a.val,⟨a.property,by simp⟩,rfl⟩
  rw [graded,hr] at hf
  obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hf
  have he (x : ι → ℝ) :
      f x = ∑ a ∈ c.support, c a * mode a.val x := by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, Pi.smul_apply] using
      (congrFun hc x).symm
  have hz (x : ι → ℝ) : ∑ a ∈ c.support, c a * ∏ i, x i ^ a.val i = 0 := by
    obtain ⟨P,hP,hcoeff⟩ := h x
    have hp : (∑ a ∈ c.support, Polynomial.C (c a) * rayMode a.val x) = P := by
      apply Polynomial.funext
      intro t
      simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, rayMode_eval]
      exact (he _).symm.trans (hP t).symm
    have hh := congrArg (fun p : Polynomial ℝ => p.coeff n) hp
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, hcoeff] at hh
    have hs : (∑ a ∈ c.support, c a * (rayMode a.val x).coeff n) =
        ∑ a ∈ c.support, c a * ∏ i, x i ^ a.val i := by
      apply Finset.sum_congr rfl
      intro a _
      have htop := rayMode_coeff a.val x
      rw [a.property] at htop
      rw [htop]
    exact hs.symm.trans hh
  have hpoly :
      (∑ a ∈ c.support, MvPolynomial.monomial (exponent a.val) (c a)) = 0 := by
    apply MvPolynomial.funext
    intro x
    simpa only [map_sum, eval_monomial_full, map_zero] using hz x
  have hcoef (a : G) (ha : a ∈ c.support) : c a = 0 := by
    have hh := congrArg (fun p : MvPolynomial ι ℝ => p.coeff (exponent a.val)) hpoly
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, MvPolynomial.coeff_zero,
      Finsupp.coe_zero, Pi.zero_apply] at hh
    rw [Finset.sum_eq_single_of_mem a ha] at hh
    · simpa only [if_true] using hh
    · intro b _ hb
      rw [if_neg (fun h => hb (Subtype.ext (exponent_injective h)))]
  funext x
  rw [he]
  exact Finset.sum_eq_zero fun a ha => by rw [hcoef a ha, zero_mul]

/-- Wick realization is onto the actual product-Hermite modes, not merely
an abstract space of the same dimension. -/
theorem mode_is_wick (a : ι → ℕ) :
    ∃ (s : Finset (ι → ℝ)) (c : s → ℝ), ∀ x : ι → ℝ,
      wick (degree a) c (fun j => WithLp.toLp 2 j.val) (WithLp.toLp 2 x) = mode a x := by
  classical
  obtain ⟨s,c,hg,ht⟩ := mode_candidate a
  let n := degree a
  let u : s → V := fun j => WithLp.toLp 2 j.val
  let f := fun x : ι → ℝ => wick n c u (WithLp.toLp 2 x)
  have hm : mode a ∈ graded Finset.univ n := by
    apply Submodule.subset_span
    exact ⟨a,⟨rfl,by simp⟩,rfl⟩
  have hsub : f - mode a ∈ graded Finset.univ n := Submodule.sub_mem _ hg hm
  have hv : f - mode a = 0 := by
    apply grade_zero_of_ray_top_zero n _ hsub
    intro x
    refine ⟨rayWick n c u (WithLp.toLp 2 x) - rayMode a x, ?_, ?_⟩
    · intro t
      simp only [Polynomial.eval_sub, rayMode_eval, rayWick_eval, Pi.sub_apply, f]
      rfl
    · rw [Polynomial.coeff_sub, rayWick_coeff]
      change topValue n c u (WithLp.toLp 2 x) - (rayMode a x).coeff (degree a) = 0
      rw [rayMode_coeff]
      exact sub_eq_zero.mpr (ht _)
  exact ⟨s,c,fun x => sub_eq_zero.mp (congrFun hv x)⟩

#print axioms grade_zero_of_ray_top_zero
#print axioms mode_is_wick
end BKLMWickModeSurjective
