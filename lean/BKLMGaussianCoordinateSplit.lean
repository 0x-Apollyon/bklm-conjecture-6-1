module

public import BKLMHermiteTensor
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section


open MeasureTheory ProbabilityTheory
noncomputable section
namespace BKLMGaussianCoordinateSplit

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev Rest (i : ι) := {j : ι // j ≠ i}
abbrev Here (i : ι) := {j : ι // ¬ j ≠ i}
private local instance instHere (i : ι) : Unique (Here i) where
  default := ⟨i, by simp⟩
  uniq j := Subtype.ext (by simpa [Here] using j.property)

def restSplit (i : ι) : (ι → ℝ) ≃ᵐ ((Rest i → ℝ) × (Here i → ℝ)) :=
  MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) (fun j => j ≠ i)

def split (i : ι) : (ι → ℝ) ≃ᵐ ((Rest i → ℝ) × ℝ) :=
  (restSplit i).trans ((MeasurableEquiv.refl _).prodCongr (MeasurableEquiv.funUnique (Here i) ℝ))

theorem preserving (i : ι) :
    MeasurePreserving (split i) (BKLMHermiteTensor.law ι)
      ((BKLMHermiteTensor.law (Rest i)).prod (gaussianReal 0 1)) := by
  have hm := measurePreserving_funUnique (gaussianReal 0 1) (Here i)
  have he : (@Unique.fintype (Here i) (instHere i)) = Subtype.fintype (fun j : ι => ¬ j ≠ i) :=
    Subsingleton.elim _ _
  rw [show (@Measure.pi (Here i) (fun _ => ℝ) Unique.fintype _ (fun _ => gaussianReal 0 1)) =
    (@Measure.pi (Here i) (fun _ => ℝ) (Subtype.fintype _) _ (fun _ => gaussianReal 0 1)) from
    congrArg (fun u => @Measure.pi (Here i) (fun _ => ℝ) u _ (fun _ => gaussianReal 0 1)) he] at hm
  exact ((MeasurePreserving.id (BKLMHermiteTensor.law (Rest i))).prod
    hm).comp
    (measurePreserving_piEquivPiSubtypeProd (fun _ : ι => gaussianReal 0 1) (fun j => j ≠ i))

omit [Fintype ι] in
theorem split_here (i : ι) (u : ι → ℝ) : (split i u).2 = u i := rfl

omit [Fintype ι] in
theorem split_rest (i : ι) (u : ι → ℝ) (j : Rest i) : (split i u).1 j = u j := rfl

omit [Fintype ι] in
theorem inverse_here (i : ι) (p : (Rest i → ℝ) × ℝ) : (split i).symm p i = p.2 := by
  rw [← split_here i ((split i).symm p), MeasurableEquiv.apply_symm_apply]

omit [Fintype ι] in
theorem inverse_rest (i : ι) (p : (Rest i → ℝ) × ℝ) (j : Rest i) :
    (split i).symm p j = p.1 j := by
  rw [← split_rest i ((split i).symm p) j, MeasurableEquiv.apply_symm_apply]

omit [Fintype ι] in
theorem inverse_update (i : ι) (z : Rest i → ℝ) (x y : ℝ) :
    (split i).symm (z,y) = Function.update ((split i).symm (z,x)) i y := by
  funext j
  by_cases hj : j = i
  · subst j
    rw [Function.update_self, inverse_here]
  · rw [Function.update_of_ne hj]
    exact (inverse_rest i (z,y) ⟨j,hj⟩).trans (inverse_rest i (z,x) ⟨j,hj⟩).symm

#print axioms preserving
#print axioms inverse_update
end BKLMGaussianCoordinateSplit
