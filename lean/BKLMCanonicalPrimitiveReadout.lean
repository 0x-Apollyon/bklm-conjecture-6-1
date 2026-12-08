module

public import BKLMCanonicalBlockArray
public import BKLMActualWickLinear

@[expose] public section


open Filter MeasureTheory ProbabilityTheory
open scoped Topology RealInnerProductSpace
noncomputable section
namespace BKLMCanonicalPrimitiveReadout
open BKLMCanonicalBlockArray BKLMActualCountableOrbit BKLMActualGramModel
open BKLMActualOrbitRotation BKLMActualRoleBlocks BKLMActualWickLinear
open BKLMActualTensorRead BKLMSequenceGramCore BKLMWickGaugedRoleCovariance
open BKLMOrbitCountable BKLMOrbitSubtract BKLMOrbitInnovation BKLMRolePolynomialPhase

variable {ω : ℕ → Type*} [∀ i, Fintype (ω i)] [∀ i, DecidableEq (ω i)]
variable (U : Ultrafilter ℕ)
variable (T : ∀ i, EuclideanSpace ℝ (ω i) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (ω i))
variable (a : ∀ d : ℕ, ℕ → Model U ω (d+1))
local notation "R" => rotate U (fullRotation T)
local notation "V" => fun i => EuclideanSpace ℝ (ω i)
local notation "W" => fun i => WithLp 2 (V i × V i)

abbrev ReadIndex (n : ℕ) := (Fin n × Fin 3) ⊕ Fin 3

def toSlot (n : ℕ) (j : ReadIndex n) : ℕ × Fin 3 :=
  Sum.elim (fun s => (s.1.val,s.2)) (fun s => (n,s)) j

def weight (d n : ℕ) : ReadIndex n → ℝ :=
  let v := innovation (initialSlots R (a d) n) (a d n)
  Sum.elim (fun s => ⟪a d n, initialSlots R (a d) n s⟫)
    ![‖fixed R v‖, ‖moving R v‖, 0]

def reconstructed (d n : ℕ) : Model U ω (d+1) :=
  ∑ j : ReadIndex n, weight U T a d n j •
    blocks R (a d) (toSlot n j).1 (toSlot n j).2

theorem raw_norm_zero (d n : ℕ) : ‖a d n - reconstructed U T a d n‖ = 0 := by
  unfold reconstructed weight toSlot
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two]
  rw [show Matrix.vecHead (Matrix.vecTail ![‖moving R (innovation (initialSlots R (a d) n) (a d n))‖, 0]) = 0 from rfl,
    zero_smul, add_zero]
  exact original_readout R (a d) n

def primitiveRead (d n : ℕ) (i : ℕ) (x : V i) : ℝ := (concrete (rep U (a d n)) i).eval x

/-- Same finite coefficients in every role, using exactly the Wick block
array from the canonical joint law rather than an abstract seminorm class. -/
theorem actual_readout (d n : ℕ) (r : Fin 3) :
    Tendsto (fun i => ∫ x : W i,
        (primitiveRead U a d n i (roleMap (rotation (T i) r) x) -
          ∑ j : ReadIndex n, weight U T a d n j *
            (BKLMCanonicalBlockArray.sequence U T a ⟨d,(toSlot n j).1,(toSlot n j).2,r⟩ i).eval
              (roleMap (rotation (T i) r) x))^2 ∂stdGaussian (W i)) (U : Filter ℕ) (𝓝 0) := by
  have h := model_diff_wick U _ _ (raw_norm_zero U T a d n)
  refine h.congr fun i => ?_
  let q := rotation (T i) r
  have hm : MeasurePreserving (roleMap q) (stdGaussian (W i)) (stdGaussian (V i)) :=
    ⟨(roleMap q).measurable, role_map_law q⟩
  let f : V i → ℝ := fun x =>
    ((concrete (rep U (a d n)) i).eval x -
      (concrete (rep U (reconstructed U T a d n)) i).eval x)^2
  have hf : Measurable f := (((concrete (rep U (a d n)) i).measurable_eval).sub
    ((concrete (rep U (reconstructed U T a d n)) i).measurable_eval)).pow_const _
  change (∫ x, f x ∂stdGaussian (V i)) = _
  rw [← hm.map_eq, integral_map hm.measurable.aemeasurable hf.aestronglyMeasurable]
  apply integral_congr_ae
  have he := eval_ae_sum (concrete (rep U (reconstructed U T a d n)) i)
    (fun j : ReadIndex n => BKLMCanonicalBlockArray.sequence U T a ⟨d,(toSlot n j).1,(toSlot n j).2,r⟩ i)
    (weight U T a d n) (by
      let ev : Model U ω (d+1) →ₗ[ℝ] EuclideanSpace ℝ (Fin (d+1) → ω i) :=
        { toFun := fun z => (rep U z).val i
          map_add' := by intros; rfl
          map_smul' := by intros; rfl }
      change ev (∑ j : ReadIndex n, weight U T a d n j •
        blocks R (a d) (toSlot n j).1 (toSlot n j).2) =
        ∑ j : ReadIndex n, weight U T a d n j • ev (blocks R (a d) (toSlot n j).1 (toSlot n j).2)
      simp only [map_sum, map_smul])
  filter_upwards [hm.quasiMeasurePreserving.ae he] with x hx
  unfold f primitiveRead
  rw [show rotation (T i) r = q from rfl, hx]

#print axioms actual_readout
end BKLMCanonicalPrimitiveReadout
