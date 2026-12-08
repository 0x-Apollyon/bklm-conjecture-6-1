module

public import BKLMActualBlockLimits
public import BKLMGaugedCovariance

@[expose] public section


open Matrix
noncomputable section
namespace BKLMHigherResidualPSD
open BKLMActualRoleBlocks BKLMOrbitOptionalProjection BKLMActualOrbitCovariance

abbrev I := Fin 3 × Fin 3

def target (k : ℕ) : Matrix I I ℝ := fun a b =>
  rho a.1 b.1 ^ k * ∑ j, roleTurn a.1 a.2 j * roleTurn b.1 b.2 j

def common : Matrix I I ℝ := fun a b => if a.2=b.2 then 1/12 else 0

def resid (k : ℕ) : Matrix I I ℝ := target k - common

def turnProbe (x : I → ℝ) (r j : Fin 3) : ℝ :=
  ∑ s, x (r,s) * roleTurn r s j

def quad (M : Matrix I I ℝ) (x : I → ℝ) : ℝ := x ⬝ᵥ M *ᵥ x

theorem sqrt_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

theorem turnProbe_energy (x : I → ℝ) (r : Fin 3) :
    (∑ j, turnProbe x r j ^ 2) = ∑ j : Fin 3, x (r,j) ^ 2 := by
  have hdiag : (1/4 : ℝ) + Real.sqrt 3 / 2 * (-Real.sqrt 3 / 2) = -1/2 := by
    nlinarith only [sqrt_sq]
  have hdiag' : -Real.sqrt 3 / 2 * (Real.sqrt 3 / 2) + 1/4 = -1/2 := by
    nlinarith only [sqrt_sq]
  fin_cases r <;>
    norm_num [turnProbe, roleTurn, turn, Fin.sum_univ_three, Matrix.cons_val_two]
  · linear_combination ((x (1,1))^2+(x (1,2))^2)/4 * sqrt_sq
  · rw [hdiag, hdiag']
    have hfin : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
    try simp only [hfin]
    linear_combination ((x (2,1))^2+(x (2,2))^2)/4 * sqrt_sq

theorem quad_sum (M : Matrix I I ℝ) (x : I → ℝ) :
    quad M x = ∑ r : Fin 3, ∑ s : Fin 3, ∑ l : Fin 3, ∑ t : Fin 3,
      (x (r,s) * x (l,t)) * M (r,s) (l,t) := by
  simp only [quad, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Finset.mul_sum]
  congr 1
  funext r
  congr 1
  funext s
  congr 1
  funext l
  congr 1
  funext t
  ring

theorem target_regroup (k : ℕ) (x : I → ℝ) :
    quad (target k) x = ∑ j : Fin 3, ∑ r : Fin 3, ∑ l : Fin 3,
      rho r l ^ k * turnProbe x r j * turnProbe x l j := by
  rw [quad_sum]
  simp only [target, turnProbe, Finset.mul_sum, Finset.sum_mul]
  calc
    _ = ∑ r : Fin 3, ∑ s : Fin 3, ∑ l : Fin 3, ∑ j : Fin 3, ∑ t : Fin 3,
        x (r,s) * x (l,t) * (rho r l ^ k * (roleTurn r s j * roleTurn l t j)) := by
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
        Finset.sum_congr rfl fun l _ => Finset.sum_comm
    _ = ∑ r : Fin 3, ∑ s : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3, ∑ t : Fin 3,
        x (r,s) * x (l,t) * (rho r l ^ k * (roleTurn r s j * roleTurn l t j)) := by
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => Finset.sum_comm
    _ = ∑ r : Fin 3, ∑ j : Fin 3, ∑ s : Fin 3, ∑ l : Fin 3, ∑ t : Fin 3,
        x (r,s) * x (l,t) * (rho r l ^ k * (roleTurn r s j * roleTurn l t j)) := by
      refine Finset.sum_congr rfl fun r _ => Finset.sum_comm
    _ = ∑ j : Fin 3, ∑ r : Fin 3, ∑ s : Fin 3, ∑ l : Fin 3, ∑ t : Fin 3,
        x (r,s) * x (l,t) * (rho r l ^ k * (roleTurn r s j * roleTurn l t j)) :=
          Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_comm (f := fun s l => ∑ t : Fin 3,
        x (r,s) * x (l,t) * (rho r l ^ k * (roleTurn r s j * roleTurn l t j)))]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_comm (f := fun s t =>
        x (r,s) * x (l,t) * (rho r l ^ k * (roleTurn r s j * roleTurn l t j)))]
      exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => by ring

theorem common_regroup (x : I → ℝ) :
    quad common x = ∑ j : Fin 3, (1/12:ℝ) * (∑ r : Fin 3, x (r,j))^2 := by
  rw [quad_sum]
  simp only [common, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    if_true]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Fin.sum_univ_three]
  ring

theorem resid_lower (k : ℕ) (hk : 2 ≤ k) (x : I → ℝ) :
    (1/2:ℝ) * (∑ r : Fin 3, ∑ j : Fin 3, x (r,j)^2) ≤ quad (resid k) x := by
  have h (j : Fin 3) :
      (3/4:ℝ) * (∑ r : Fin 3, turnProbe x r j ^ 2)
        ≤ ∑ r : Fin 3, ∑ l : Fin 3, rho r l ^ k * turnProbe x r j * turnProbe x l j := by
    obtain ⟨ha,hb⟩ := BKLMGaugedCovariance.grade_coeff_range k hk
    have h0 := BKLMGaugedCovariance.uniform_lower _ ha hb
      (turnProbe x 0 j) (turnProbe x 1 j) (turnProbe x 2 j)
    simp only [Real.norm_eq_abs, sq_abs] at h0
    simp only [Fin.sum_univ_three, rho]
    norm_num [Fin.ext_iff]
    linarith only [h0]
  have b (j : Fin 3) :
      (1/12:ℝ) * (∑ r : Fin 3, x (r,j))^2 ≤ (1/4:ℝ) * ∑ r : Fin 3, x (r,j)^2 := by
    have h0 := BKLMGaugedCovariance.three_norm_sum (x (0,j)) (x (1,j)) (x (2,j))
    simp only [Real.norm_eq_abs, sq_abs] at h0
    simp only [Fin.sum_univ_three]
    linarith only [h0]
  have h' := Finset.sum_le_sum (s := Finset.univ) (fun j _ => h j)
  have b' := Finset.sum_le_sum (s := Finset.univ) (fun j _ => b j)
  rw [← Finset.mul_sum, Finset.sum_comm (f := fun j r => turnProbe x r j ^ 2)] at h'
  simp only [turnProbe_energy, ← target_regroup] at h'
  rw [← common_regroup, ← Finset.mul_sum, Finset.sum_comm (f := fun j r => x (r,j)^2)] at b'
  have he : quad (resid k) x = quad (target k) x - quad common x := by
    unfold quad resid
    rw [Matrix.sub_mulVec, dotProduct_sub]
  rw [he]
  linarith only [h', b']

theorem resid_PSD (k : ℕ) (hk : 2 ≤ k) : (resid k).PosSemidef := by
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  refine ⟨?_, fun θ => ?_⟩
  · ext a b
    change (target k b a - common b a) = (target k a b - common a b)
    simp [target, common, rho, eq_comm, mul_comm]
  · exact le_trans (by positivity : 0 ≤ (1/2:ℝ) * ∑ r : Fin 3, ∑ j : Fin 3, θ (r,j)^2)
      (resid_lower k hk θ)

theorem common_PSD : common.PosSemidef := by
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  refine ⟨?_, fun x => ?_⟩
  · ext a b
    change common b a = common a b
    simp [common, eq_comm]
  · change 0 ≤ quad common x
    rw [common_regroup]
    positivity

theorem target_PSD (k : ℕ) (hk : 2 ≤ k) : (target k).PosSemidef := by
  have h := (resid_PSD k hk).add common_PSD
  simpa [resid] using h

#print axioms turnProbe_energy
#print axioms resid_PSD
end BKLMHigherResidualPSD
