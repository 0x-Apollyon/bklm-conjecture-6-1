module

public import BKLMActualOrbitRotation

@[expose] public section

open Filter
noncomputable section
namespace BKLMFlatLinearClosure
open BKLMActualSplitSpan BKLMGradientProperFlattening
variable {ι : Type*} [Fintype ι]
local notation "W" => fun n => Fin n → ι

def output {a r : ℕ} (A : W (a+r) → ℝ) (x : W r → ℝ) : EuclideanSpace ℝ (W a) :=
  WithLp.toLp 2 (fun j => ∑ k, A (Fin.append j k) * x k)

theorem bound_iff {a r : ℕ} (A : W (a+r) → ℝ) {η : ℝ} (hη : 0 ≤ η) :
    operatorBound a r A η ↔ ∀ x, ‖output A x‖ ≤ η * ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (W r))‖ := by
  unfold operatorBound
  refine forall_congr' fun x => ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hη (norm_nonneg _)), mul_pow,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  rfl

theorem output_add {a r : ℕ} (A B : W (a+r) → ℝ) (x : W r → ℝ) :
    output (A+B) x = output A x + output B x := by
  apply WithLp.ofLp_injective
  funext j
  simp [output, add_mul, Finset.sum_add_distrib]

theorem output_smul {a r : ℕ} (A : W (a+r) → ℝ) (t : ℝ) (x : W r → ℝ) :
    output (t • A) x = t • output A x := by
  apply WithLp.ofLp_injective
  funext j
  simp [output, mul_assoc, Finset.mul_sum, smul_eq_mul]

theorem operator_add {a r : ℕ} (A B : W (a+r) → ℝ) {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hA : operatorBound a r A α) (hB : operatorBound a r B β) :
    operatorBound a r (A+B) (α+β) := by
  rw [bound_iff _ (add_nonneg hα hβ)]
  intro x
  rw [output_add, add_mul]
  exact (norm_add_le _ _).trans (add_le_add ((bound_iff _ hα).mp hA x) ((bound_iff _ hβ).mp hB x))

theorem operator_smul {a r : ℕ} (A : W (a+r) → ℝ) (t : ℝ) {α : ℝ}
    (hα : 0 ≤ α) (hA : operatorBound a r A α) :
    operatorBound a r (t • A) (‖t‖*α) := by
  rw [bound_iff _ (mul_nonneg (norm_nonneg _) hα)]
  intro x
  rw [output_smul, norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((bound_iff _ hα).mp hA x) (norm_nonneg _)

variable {ω : ℕ → Type*} [∀ i, Fintype (ω i)]

theorem flat_add {i k : ℕ} {A B : EuclideanSpace ℝ (Fin k → ω i)} {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hA : FlatGood k A α) (hB : FlatGood k B β) :
    FlatGood k (A+B) (α+β) := by
  intro j hj hr
  have hadd {a b : ℕ} (h : a = b) (A B : EuclideanSpace ℝ (Fin a → ω i)) :
      castH (ι := ω) (i := i) h (A+B) = castH (ι := ω) (i := i) h A + castH (ι := ω) (i := i) h B := by
    cases h
    rfl
  rw [hadd, WithLp.ofLp_add]
  exact operator_add _ _ hα hβ (hA j hj hr) (hB j hj hr)

theorem flat_smul {i k : ℕ} {A : EuclideanSpace ℝ (Fin k → ω i)} (t : ℝ) {α : ℝ}
    (hα : 0 ≤ α) (hA : FlatGood k A α) : FlatGood k (t • A) (‖t‖*α) := by
  intro j hj hr
  have hmul {a b : ℕ} (h : a = b) (A : EuclideanSpace ℝ (Fin a → ω i)) :
      castH (ι := ω) (i := i) h (t • A) = t • castH (ι := ω) (i := i) h A := by
    cases h
    rfl
  rw [hmul, WithLp.ofLp_smul]
  exact operator_smul _ _ hα (hA j hj hr)

def Small (U : Ultrafilter ℕ) {k : ℕ} (A : TensorSeq (ι := ω) k) : Prop :=
    ∀ ε > (0 : ℝ), ∀ᶠ i in (U : Filter ℕ), FlatGood k (A i) ε

theorem small_zero (U : Ultrafilter ℕ) (k : ℕ) : Small U (0 : TensorSeq (ι := ω) k) := by
  intro ε hε
  exact Eventually.of_forall fun i => BKLMPrimitiveProbeInputs.flatGood_frobenius k
    (⟨0, by intro w p; rfl⟩ : BKLMActualTensorRead.ST (ι := ω i) k) ε (by simpa using hε.le)

theorem Small.add {U : Ultrafilter ℕ} {k : ℕ} {A B : TensorSeq (ι := ω) k}
    (ha : Small U A) (hb : Small U B) : Small U (A+B) := by
  intro ε hε
  have hh : 0 < ε/2 := by positivity
  filter_upwards [ha _ hh, hb _ hh] with i hA hB
  have hs := flat_add hh.le hh.le hA hB
  rwa [show ε/2 + ε/2 = ε by ring] at hs

theorem Small.smul {U : Ultrafilter ℕ} {k : ℕ} {A : TensorSeq (ι := ω) k}
    (ha : Small U A) (t : ℝ) : Small U (t • A) := by
  intro ε hε
  let δ := ε/(‖t‖+1)
  have hδ : 0 < δ := by positivity
  filter_upwards [ha _ hδ] with i hA
  apply FlatGood.mono (mul_nonneg (norm_nonneg _) hδ.le) _ (flat_smul t hδ.le hA)
  dsimp [δ]
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  nlinarith

#print axioms Small.add
#print axioms Small.smul
end BKLMFlatLinearClosure
