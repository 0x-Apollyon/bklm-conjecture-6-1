module

public import BKLMGaussianCoordinateSplit
public import BKLMHermiteProductAdjoint

@[expose] public section


open MeasureTheory ProbabilityTheory
noncomputable section
namespace BKLMHermiteCoordinateAdjoint
open BKLMHermiteMehler BKLMHermiteTensor BKLMHermiteLadder
open BKLMGaussianCoordinateSplit BKLMHermiteProductAdjoint

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def restMode (a : ι → ℕ) (i : ι) (z : Rest i → ℝ) : ℝ :=
  ∏ j ∈ Finset.univ.erase i, H (a j) (if h : j ≠ i then z ⟨j,h⟩ else 0)

theorem mode_split (a : ι → ℕ) (i : ι) (n : ℕ) (p : (Rest i → ℝ) × ℝ) :
    mode (Function.update a i n) ((split i).symm p) = H n p.2 * restMode a i p.1 := by
  have h := mode_update (Function.update a i n) ((split i).symm p) i p.2
  rw [← inverse_here i p, Function.update_eq_self, inverse_here i p] at h
  rw [h, Function.update_self]
  congr 1
  unfold restMode
  apply Finset.prod_congr rfl
  intro j hj
  have hne := Finset.ne_of_mem_erase hj
  rw [Function.update_of_ne hne, dif_pos hne]
  exact congrArg (H (a j)) (inverse_rest i p ⟨j,hne⟩)

theorem coordinate_adjoint (i : ι) (a : ι → ℕ) (n : ℕ) (f df : (ι → ℝ) → ℂ)
    (hd : ∀ x : ι → ℝ, HasDerivAt (fun t => f (Function.update x i t)) (df x) (x i))
    (h0 : Integrable (fun x => (mode (Function.update a i n) x : ℂ) * f x) (law ι))
    (h1 : Integrable (fun x => (mode (Function.update a i (n+1)) x : ℂ) * f x) (law ι))
    (h2 : Integrable (fun x => (mode (Function.update a i n) x : ℂ) * df x) (law ι)) :
    (∫ x, (mode (Function.update a i (n+1)) x : ℂ) * f x ∂law ι) =
      ∫ x, (mode (Function.update a i n) x : ℂ) * df x ∂law ι := by
  let e := split i
  let F (p : (Rest i → ℝ) × ℝ) := (restMode a i p.1 : ℂ) * f (e.symm p)
  let D (p : (Rest i → ℝ) × ℝ) := (restMode a i p.1 : ℂ) * df (e.symm p)
  have he := (preserving i).symm e
  have hD : ∀ z x, HasDerivAt (fun y => F (z,y)) (D (z,x)) x := by
    intro z x
    have h := (hd (e.symm (z,x))).const_mul (restMode a i z : ℂ)
    rw [inverse_here i (z,x)] at h
    have heq : (fun y => (restMode a i z : ℂ) * f (Function.update ((split i).symm (z,x)) i y)) =
        (fun y => F (z,y)) := by
      funext y
      dsimp [F,e]
      rw [inverse_update i z x y]
    rw [heq] at h
    exact h
  have eqF (m : ℕ) (p : (Rest i → ℝ) × ℝ) :
      (H m p.2 : ℂ) * F p = (mode (Function.update a i m) (e.symm p) : ℂ) * f (e.symm p) := by
    simp only [e, F, mode_split, Complex.ofReal_mul, mul_assoc]
  have eqD (p : (Rest i → ℝ) × ℝ) :
      (H n p.2 : ℂ) * D p = (mode (Function.update a i n) (e.symm p) : ℂ) * df (e.symm p) := by
    simp only [e, D, mode_split, Complex.ofReal_mul, mul_assoc]
  have iF0 := (he.integrable_comp_emb e.symm.measurableEmbedding).2 h0
  have iF1 := (he.integrable_comp_emb e.symm.measurableEmbedding).2 h1
  have iD := (he.integrable_comp_emb e.symm.measurableEmbedding).2 h2
  have h := adjoint_prod (law (Rest i)) n F D (.of_forall hD)
    (iF0.congr (ae_of_all _ fun p => (eqF n p).symm))
    (iF1.congr (ae_of_all _ fun p => (eqF (n+1) p).symm))
    (iD.congr (ae_of_all _ fun p => (eqD p).symm))
  simp_rw [eqF, eqD] at h
  exact (he.integral_comp e.symm.measurableEmbedding
    (fun x => (mode (Function.update a i (n+1)) x : ℂ) * f x)).symm.trans
    (h.trans (he.integral_comp e.symm.measurableEmbedding
      (fun x => (mode (Function.update a i n) x : ℂ) * df x)))

/-- Summed Gaussian eigenvalue identity for one product Hermite mode.
All differentiability and integrability hypotheses are on the concrete
Gaussian test and its coordinate derivatives. -/
theorem mode_adjoint (a : ι → ℕ) (f : (ι → ℝ) → ℂ)
    (df : ι → (ι → ℝ) → ℂ)
    (hd : ∀ (i : ι) (x : ι → ℝ),
      HasDerivAt (fun t => f (Function.update x i t)) (df i x) (x i))
    (hf : Integrable (fun x => (mode a x : ℂ) * f x) (law ι))
    (h0 : ∀ i, a i ≠ 0 → Integrable
      (fun x => (mode (Function.update a i (a i-1)) x : ℂ) * f x) (law ι))
    (h1 : ∀ i, a i ≠ 0 → Integrable
      (fun x => (mode (Function.update a i (a i-1)) x : ℂ) * df i x) (law ι)) :
    (degree a : ℂ) * (∫ x, (mode a x : ℂ) * f x ∂law ι) =
      ∑ i, (a i : ℂ) * (∫ x, (mode (Function.update a i (a i-1)) x : ℂ) * df i x ∂law ι) := by
  rw [degree, Nat.cast_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : a i = 0
  · simp [hi]
  · have htop : Function.update a i (a i-1+1) = a := by
      rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hi), Function.update_eq_self]
    have hg : Integrable (fun x => (mode (Function.update a i (a i-1+1)) x : ℂ) * f x) (law ι) := by
      rwa [htop]
    have hh := coordinate_adjoint i a (a i-1) f (df i) (hd i) (h0 i hi) hg (h1 i hi)
    rw [htop] at hh
    exact congrArg (fun f => (a i : ℂ) * f) hh

#print axioms mode_adjoint
#print axioms coordinate_adjoint
end BKLMHermiteCoordinateAdjoint
