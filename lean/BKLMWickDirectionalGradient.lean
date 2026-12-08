module

public import BKLMWickTripleMoment
public import BKLMHermiteLadder

@[expose] public section


open MeasureTheory ProbabilityTheory
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace BKLMWickDirectionalGradient
open BKLMWickJetLeibniz BKLMGaussianQuadraticJet BKLMHermiteMehler BKLMHermiteLadder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem norm_H (n : ℕ) (u x : E) (h : ‖u‖ ≠ 0) :
    direction n u x = ‖u‖^n * H n (⟪u,x⟫ / ‖u‖) := by
  let s := ‖u‖
  let z := ⟪u,x⟫ / s
  have hz : z*s = ⟪u,x⟫ := div_mul_cancel₀ _ h
  have hh : (fun t : ℝ => Real.exp (⟪u,x⟫*t+(-s^2/2)*t^2)) =
      fun t => gen z (s*t) := by
    funext t
    unfold gen
    congr 1
    rw [← hz]
    ring
  change iteratedDeriv n (fun t : ℝ => Real.exp (⟪u,x⟫*t+(-s^2/2)*t^2)) 0 = _
  rw [hh, iteratedDeriv_comp_const_mul (by unfold gen; fun_prop)]
  simp only [mul_zero, gen_deriv_zero, s,z]

theorem directional_succ (n : ℕ) (u x y : E) :
    HasDerivAt (fun t : ℝ => direction (n+1) u (x+t • y))
      (((n+1 : ℕ) : ℝ) * ⟪u,y⟫ * direction n u x) 0 := by
  by_cases h : u = 0
  · subst u
    have he : (fun t : ℝ => direction (n+1) (0:E) (x+t • y)) =
        fun _ => jet (n+1) 0 0 := by ext t; simp [direction]
    simpa [he] using hasDerivAt_const (0:ℝ) (jet (n+1) 0 0)
  · have hn : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr h
    have hf : (fun t : ℝ => ⟪u,x+t • y⟫ / ‖u‖) =
        fun t : ℝ => (⟪u,x⟫ + t * ⟪u,y⟫)/‖u‖ := by
      funext t
      rw [inner_add_right, real_inner_smul_right]
    have hd : HasDerivAt (fun t : ℝ => ⟪u,x+t • y⟫ / ‖u‖) (⟪u,y⟫/‖u‖) 0 := by
      rw [hf]
      simpa using (((hasDerivAt_id (0:ℝ)).mul_const ⟪u,y⟫).const_add ⟪u,x⟫).div_const ‖u‖
    have Hh := H_hasDerivAt (n+1) (⟪u,x+(0:ℝ) • y⟫ / ‖u‖)
    have hx := ((Hh.comp 0 hd).const_mul (‖u‖^(n+1)))
    simp only [norm_H _ u _ hn]
    apply hx.congr_deriv
    simp only [zero_smul, add_zero, Nat.add_sub_cancel]
    rw [pow_succ]
    field_simp [hn]

/-- The vector representing the derivative of a directional Wick power. -/
def gradient (n : ℕ) (u x : E) : E :=
  (((n+1 : ℕ) : ℝ) * direction n u x) • u

theorem gradient_rep (n : ℕ) (u x y : E) :
    HasDerivAt (fun t : ℝ => direction (n+1) u (x+t • y)) ⟪gradient n u x,y⟫ 0 := by
  have he : ⟪gradient n u x,y⟫ = ((n+1 : ℕ) : ℝ) * ⟪u,y⟫ * direction n u x := by
    unfold gradient
    rw [real_inner_smul_left]
    ring
  rw [he]
  exact directional_succ n u x y

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
open BKLMWickTripleMoment

omit [BorelSpace E] in
/-- The actual directional gradient projection on the same Gaussian space.
The first two directional polynomials have degrees p+1 and q+1. -/
theorem gradient_projection (p q r : ℕ) (u v w : E) :
    (∫ x, ⟪gradient p u x,gradient q v x⟫ * direction r w x ∂stdGaussian E) =
      ((p+1 : ℕ) : ℝ) * ((q+1 : ℕ) : ℝ) * ⟪u,v⟫ * tripleMoment p q r u v w := by
  unfold tripleMoment
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    simp only [gradient, real_inner_smul_left, real_inner_smul_right]
    ring

theorem gradient_projection_matches (i j k : ℕ) (u v w : E) :
    (∫ x, ⟪gradient (i+j) u x,gradient (i+k) v x⟫ *
        direction (j+k) w x ∂stdGaussian E) =
      (((i+j+1).factorial : ℝ) * ((i+k+1).factorial : ℝ) *
          ((j+k).factorial : ℝ)) /
        ((i.factorial : ℝ) * (j.factorial : ℝ) * (k.factorial : ℝ)) *
      ⟪u,v⟫^(i+1) * ⟪u,w⟫^j * ⟪v,w⟫^k := by
  rw [gradient_projection, tripleMoment_matches, Nat.factorial_succ (i+j),
    Nat.factorial_succ (i+k), pow_succ]
  push_cast
  ring

theorem gradient_projection_of_none (p q r : ℕ) (u v w : E)
    (hn : ¬ ∃ i j k : ℕ, p=i+j ∧ q=i+k ∧ r=j+k) :
    (∫ x, ⟪gradient p u x,gradient q v x⟫ * direction r w x ∂stdGaussian E) = 0 := by
  rw [gradient_projection, tripleMoment_of_none _ _ _ _ _ _ hn, mul_zero]

#print axioms gradient_projection_matches
#print axioms gradient_projection_of_none
#print axioms gradient_rep
end BKLMWickDirectionalGradient
