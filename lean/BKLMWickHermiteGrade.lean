module

public import BKLMWickJetLeibniz
public import BKLMHermiteTensor

@[expose] public section


open MeasureTheory ProbabilityTheory
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace BKLMWickHermiteGrade
open BKLMWickJetLeibniz BKLMHermiteMehler BKLMHermiteTensor

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def graded (s : Finset ι) (n : ℕ) : Submodule ℝ ((ι → ℝ) → ℝ) :=
  Submodule.span ℝ (mode '' {a | degree a = n ∧ ∀ i ∉ s, a i = 0})

theorem update_degree (a : ι → ℕ) (i : ι) (k : ℕ) (ha : a i = 0) :
    degree (Function.update a i k) = k + degree a := by
  unfold degree
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i), ha, zero_add]
  congr 1
  exact Finset.sum_congr rfl fun j hj => Function.update_of_ne (Finset.ne_of_mem_erase hj) k a

theorem mul_mode (a : ι → ℕ) (i : ι) (k : ℕ) (ha : a i = 0) :
    (fun x => H k (x i) * mode a x) = mode (Function.update a i k) := by
  funext x
  unfold mode
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ha]
  simp only [H, Polynomial.hermite_zero, map_one, one_mul]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

def multiplyH (i : ι) (k : ℕ) : ((ι → ℝ) → ℝ) →ₗ[ℝ] ((ι → ℝ) → ℝ) where
  toFun f x := H k (x i) * f x
  map_add' f g := funext fun x => mul_add _ _ _
  map_smul' c f := funext fun x => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem multiply_mem {s : Finset ι} {i : ι} (hi : i ∉ s) (n k : ℕ)
    (f : (ι → ℝ) → ℝ) (hf : f ∈ graded s n) :
    multiplyH i k f ∈ graded (insert i s) (k+n) := by
  have hle : graded s n ≤ (graded (insert i s) (k+n)).comap (multiplyH i k) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,⟨ha,hs⟩,rfl⟩
    change (fun x => H k (x i) * mode a x) ∈ graded (insert i s) (k+n)
    rw [mul_mode a i k (hs i hi)]
    apply Submodule.subset_span
    refine ⟨_,⟨?_,?_⟩,rfl⟩
    · rw [update_degree a i k (hs i hi), ha]
    · intro j hj
      have hne : j ≠ i := fun e => hj (by simp [e])
      rw [Function.update_of_ne hne]
      exact hs j (fun h => hj (Finset.mem_insert_of_mem h))
  exact hle hf

theorem scale_gen (k : ℕ) (u x : ℝ) :
    iteratedDeriv k (fun t : ℝ => gen x (u*t)) 0 = u^k * H k x := by
  rw [iteratedDeriv_comp_const_mul (by unfold gen; fun_prop)]
  simp only [mul_zero, gen_deriv_zero]

def coordJet (s : Finset ι) (n : ℕ) (u x : ι → ℝ) : ℝ :=
  iteratedDeriv n (fun t : ℝ => ∏ i ∈ s, gen (x i) (u i*t)) 0

theorem coordJet_mem (s : Finset ι) (n : ℕ) (u : ι → ℝ) :
    coordJet s n u ∈ graded s n := by
  induction s using Finset.induction_on generalizing n with
  | empty =>
    by_cases hn : n = 0
    · subst n
      have he : coordJet ∅ 0 u = mode (ι := ι) (fun _ => 0) := by
        funext x
        simp [coordJet,mode,H,Polynomial.hermite_zero]
      rw [he]
      apply Submodule.subset_span
      exact ⟨_,⟨by simp [degree],by simp⟩,rfl⟩
    · have he : coordJet ∅ n u = 0 := by
        funext x
        simp [coordJet, iteratedDeriv_const, hn]
      rw [he]
      exact Submodule.zero_mem _
  | insert j s hj ih =>
    have he : coordJet (insert j s) n u =
        ∑ k ∈ Finset.range (n+1), ((n.choose k : ℝ)*u j^k) •
          multiplyH j k (coordJet s (n-k) u) := by
      funext x
      unfold coordJet
      simp_rw [Finset.prod_insert hj]
      have hg : ContDiff ℝ n (fun t : ℝ => gen (x j) (u j*t)) := by unfold gen; fun_prop
      have hprod : ContDiff ℝ n (fun t : ℝ => ∏ i ∈ s, gen (x i) (u i*t)) := by
        exact contDiff_prod fun i _ => by unfold gen; fun_prop
      rw [iteratedDeriv_fun_mul hg.contDiffAt hprod.contDiffAt]
      simp only [scale_gen, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, multiplyH,
        LinearMap.coe_mk, AddHom.coe_mk]
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [he]
    apply Submodule.sum_mem
    intro k hk
    have hkn : k ≤ n := by simpa using hk
    have h := multiply_mem hj (n-k) k _ (ih (n-k))
    rw [Nat.add_sub_of_le hkn] at h
    exact Submodule.smul_mem _ _ h

omit [DecidableEq ι] in
theorem direction_eq_coordJet (n : ℕ) (u x : EuclideanSpace ℝ ι) :
    direction n u x = coordJet Finset.univ n (fun i => u i) (fun i => x i) := by
  have he : (fun t : ℝ => ∏ i : ι, gen (x i) (u i*t)) =
      fun t : ℝ => Real.exp (⟪u,x⟫*t+(-‖u‖^2/2)*t^2) := by
    funext t
    unfold gen
    rw [← Real.exp_sum]
    congr 1
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Pi.star_apply, star_trivial]
    simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_mul,
      div_eq_mul_inv, ← Finset.sum_neg_distrib]
    congr 1
    · apply Finset.sum_congr rfl
      intro j _
      ring
    · apply Finset.sum_congr rfl
      intro j _
      ring
  unfold direction BKLMGaussianQuadraticJet.jet coordJet
  rw [he]

theorem direction_in_grade (n : ℕ) (u : EuclideanSpace ℝ ι) :
    (fun x : ι → ℝ => direction n u (WithLp.toLp 2 x)) ∈ graded Finset.univ n := by
  simp_rw [direction_eq_coordJet]
  exact coordJet_mem Finset.univ n (fun i => u i)

#print axioms direction_in_grade
end BKLMWickHermiteGrade
