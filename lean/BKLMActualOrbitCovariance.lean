module

public import BKLMActualCountableOrbit
public import BKLMWickGaugedRoleCovariance

@[expose] public section


open Filter MeasureTheory ProbabilityTheory
open scoped Topology RealInnerProductSpace
noncomputable section
namespace BKLMActualOrbitCovariance
open BKLMActualTensorRead BKLMActualOrbitRotation BKLMWickPureTensor
open BKLMWickGaugedRoleCovariance BKLMRolePolynomialPhase
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "V" => EuclideanSpace ℝ ι
local notation "W" => WithLp 2 (V × V)

def rho (j l : Fin 3) : ℝ := if j=l then 1 else -(1/2)

theorem actual_covariance (T : V ≃ₗᵢ[ℝ] V)
    (h3 : ∀ x, T.symm (T.symm x) = T x) (hS : ∀ x, x + T.symm x + T x = 0)
    (j l : Fin 3) {k : ℕ} (A B : ST (ι := ι) k) :
    (∫ x : W, A.eval (roleMap (rotation T j) x) * B.eval (roleMap (rotation T l) x)
      ∂stdGaussian W) =
      (k.factorial : ℝ) * rho j l ^ k *
        ⟪act (rotation T j).toLinearIsometry k A.val, act (rotation T l).toLinearIsometry k B.val⟫ := by
  let u := fun a => rotation T j (A.basis a)
  let v := fun b => rotation T l (B.basis b)
  have ha : act (rotation T j).toLinearIsometry k A.val = WithLp.toLp 2 (tensor k A.coeff u) := by
    rw [← WithLp.toLp_ofLp 2 A.val, ← A.tensor_eq, act_tensor]
    rfl
  have hb : act (rotation T l).toLinearIsometry k B.val = WithLp.toLp 2 (tensor k B.coeff v) := by
    rw [← WithLp.toLp_ofLp 2 B.val, ← B.tensor_eq, act_tensor]
    rfl
  rw [ha,hb,EuclideanSpace.inner_eq_star_dotProduct]
  have ht : ⟪(WithLp.toLp 2 (tensor k A.coeff u) : EuclideanSpace ℝ (Fin k → ι)),
      WithLp.toLp 2 (tensor k B.coeff v)⟫ =
      ∑ a, ∑ b, A.coeff a * B.coeff b * ⟪u a,v b⟫^k := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Pi.star_apply, star_trivial]
    exact (tensor_gram k B.coeff A.coeff v u).trans (by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [real_inner_comm, mul_comm (B.coeff b) (A.coeff a)])
  rw [← EuclideanSpace.inner_eq_star_dotProduct, ht]
  unfold ST.eval wick
  rw [wick_gauge T h3 hS]
  simp only [mul_pow]
  change (∑ a, ∑ b, A.coeff a * B.coeff b *
    ((k.factorial : ℝ) * (rho j l ^ k * ⟪u a,v b⟫^k))) = _
  simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

omit [DecidableEq ι] in
theorem different_grade (T : V ≃ₗᵢ[ℝ] V)
    (h3 : ∀ x, T.symm (T.symm x) = T x) (hS : ∀ x, x + T.symm x + T x = 0)
    (j l : Fin 3) {k m : ℕ} (hne : k ≠ m) (A : ST (ι := ι) k) (B : ST (ι := ι) m) :
    (∫ x : W, A.eval (roleMap (rotation T j) x) * B.eval (roleMap (rotation T l) x)
      ∂stdGaussian W) = 0 := by
  unfold ST.eval wick
  rw [wick_gauge T h3 hS]
  simp [hne]

#print axioms actual_covariance
#print axioms different_grade
end BKLMActualOrbitCovariance

namespace BKLMActualOrbitCovariance
open BKLMActualGramModel BKLMSequenceGramCore BKLMActualTensorRead
open BKLMWickGaugedRoleCovariance BKLMRolePolynomialPhase
open BKLMOrbitCountable BKLMOrbitOptionalProjection
variable {ω : ℕ → Type*} [∀ i, Fintype (ω i)] [∀ i, DecidableEq (ω i)]
variable (U : Ultrafilter ℕ) {k : ℕ}
local notation "V" => fun i => EuclideanSpace ℝ (ω i)

theorem model_covariance (T : ∀ i : ℕ, (V i) ≃ₗᵢ[ℝ] (V i))
    (h3 : ∀ i x, (T i).symm ((T i).symm x) = T i x)
    (hS : ∀ i x, x + (T i).symm x + T i x = 0)
    (j l : Fin 3) (A B : Model U ω k) :
    Tendsto (fun i =>
      ∫ x : WithLp 2 (V i × V i),
        (concrete (rep U A) i).eval (roleMap (rotation (T i) j) x) *
        (concrete (rep U B) i).eval (roleMap (rotation (T i) l) x)
        ∂stdGaussian (WithLp 2 (V i × V i))) (U : Filter ℕ)
      (𝓝 ((k.factorial : ℝ) * rho j l ^ k *
        ⟪rotate U (fun i => (rotation (T i) j).toLinearIsometry) A,
          rotate U (fun i => (rotation (T i) l).toLinearIsometry) B⟫)) := by
  rw [model_inner]
  have H := tendsto_gram U (rep U (rotate U (fun i => (rotation (T i) j).toLinearIsometry) A))
    (rep U (rotate U (fun i => (rotation (T i) l).toLinearIsometry) B))
  apply (H.const_mul ((k.factorial : ℝ) * rho j l ^ k)).congr
  intro i
  exact (actual_covariance (T i) (h3 i) (hS i) j l
    (concrete (rep U A) i) (concrete (rep U B) i)).symm

#print axioms model_covariance
end BKLMActualOrbitCovariance
