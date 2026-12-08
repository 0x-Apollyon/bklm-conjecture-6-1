module

public import BKLMFeaturePhaseInterface
public import BKLMWickGradeSurjective
public import BKLMActualTensorRead

@[expose] public section


open Filter MeasureTheory ProbabilityTheory
open scoped Topology
noncomputable section
namespace BKLMFeatureGradedTensors
open BKLMHermiteKernelMatrix BKLMActualTensorRead BKLMHermiteTensor BKLMWickHermiteGrade
open BKLMWickPureTensor BKLMWickTensorRealization BKLMWickGradeSurjective BKLMFiniteSeedUpdate
open BKLMSymmetricSplitWitness BKLMHermiteBasis

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "V" => EuclideanSpace ℝ ι
local notation "γ" => stdGaussian V

theorem realize_grade (k : ℕ) (f : (ι → ℝ) → ℝ) (hf : f ∈ graded Finset.univ k) :
    ∃ A : ST (ι := ι) k, ∀ᵐ x ∂γ, A.eval x = f x.ofLp := by
  obtain ⟨n,c,u,hr⟩ := grade_realizable k f hf
  let A : ST (ι := ι) k :=
    ⟨WithLp.toLp 2 (tensor k c u), by
      intro w σ
      simp only [tensor, power, Function.comp_apply]
      exact Finset.sum_congr rfl fun j _ => congrArg (c j * ·)
        (Fintype.prod_equiv σ _ _ fun b => rfl)⟩
  refine ⟨A, ?_⟩
  have h := wick_ae_eq_of_tensor_eq k A.coeff c A.basis u (by rw [A.tensor_eq])
  exact h.mono fun x hx => hx.trans (hr x.ofLp)

def piece (D k : ℕ) (c : (ι → ℕ) → ℂ) (R : ℂ →ₗ[ℝ] ℝ) (x : ι → ℝ) : ℝ :=
  ∑ a ∈ (BKLMFullMehlerCutoff.low D).filter (fun a => degree a = k),
    R (c a * (scal a : ℂ)) * mode a x

omit [DecidableEq ι] in
theorem piece_mem (D k : ℕ) (c : (ι → ℕ) → ℂ) (R : ℂ →ₗ[ℝ] ℝ) :
    piece D k c R ∈ graded Finset.univ k := by
  rw [show piece D k c R = ∑ a ∈ (BKLMFullMehlerCutoff.low D).filter (fun a => degree a = k),
      R (c a * (scal a : ℂ)) • mode a by
    funext x
    simp only [piece,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]]
  apply Submodule.sum_mem
  intro a ha
  apply Submodule.smul_mem
  exact Submodule.subset_span ⟨a,⟨(Finset.mem_filter.mp ha).2,by simp⟩,rfl⟩

omit [DecidableEq ι] in
theorem sum_pieces (D : ℕ) (c : (ι → ℕ) → ℂ) (R : ℂ →ₗ[ℝ] ℝ) (x : ι → ℝ) :
    ∑ k : Fin D, piece D k c R x = R (∑ a ∈ BKLMFullMehlerCutoff.low D, c a * φ a x) := by
  rw [map_sum]
  change (∑ k : Fin D, (fun j : ℕ => piece D j c R x) k.val) = _
  refine (Fin.sum_univ_eq_sum_range (fun j => piece D j c R x) D).trans ?_
  simp only [piece]
  rw [Finset.sum_fiberwise_eq_sum_filter]
  have he : (BKLMFullMehlerCutoff.low D).filter (fun a : ι → ℕ => degree a ∈ Finset.range D) =
      BKLMFullMehlerCutoff.low D := Finset.filter_true_of_mem fun a ha =>
        Finset.mem_range.mpr ((BKLMFullMehlerCutoff.mem_low D a).mp ha)
  rw [he]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [φ,← mul_assoc]
  have h : (mode a x) • (c a * (scal a : ℂ)) = c a * (scal a : ℂ) * (mode a x : ℂ) := by
    rw [Complex.real_smul]
    ring
  rw [← h,map_smul,smul_eq_mul,mul_comm]

theorem feature_tensors (D : ℕ) (p : MvPolynomial ι ℂ) (hp : degreeWitness D p)
    (R : ℂ →ₗ[ℝ] ℝ) :
    ∃ A : ∀ k : Fin D, ST (ι := ι) k,
      ∀ᵐ x ∂γ, R (polynomialValue p x) = ∑ k : Fin D, (A k).eval x := by
  obtain ⟨c,hc⟩ := hp
  have he (k : Fin D) := realize_grade k (piece D k c R) (piece_mem D k c R)
  choose A hA using he
  refine ⟨A, ?_⟩
  filter_upwards [ae_all_iff.mpr hA] with x hx
  rw [show polynomialValue p x = _ from hc x.ofLp,← sum_pieces D c R x.ofLp]
  exact Finset.sum_congr rfl fun k _ => (hx k).symm

#print axioms realize_grade
#print axioms feature_tensors
end BKLMFeatureGradedTensors
