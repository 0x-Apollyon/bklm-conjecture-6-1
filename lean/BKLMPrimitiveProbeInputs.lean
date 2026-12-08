module

public import BKLMActualCountablePrimitives

@[expose] public section


open Filter
open scoped Topology
noncomputable section
namespace BKLMPrimitiveProbeInputs
open BKLMActualTensorRead BKLMApproximantParts BKLMActualCountablePrimitives
open BKLMActualSplitSpan BKLMGradientProperFlattening
variable {ω : ℕ → Type*} [∀ i, Fintype (ω i)]
variable {J : Type*} [Fintype J]

theorem operatorBound_frobenius {ι : Type*} [Fintype ι] {a r : ℕ}
    (T : EuclideanSpace ℝ (Fin (a+r) → ι)) :
    operatorBound a r T.ofLp ‖T‖ := by
  intro u
  calc
    _ ≤ ∑ x : (Fin a → ι), (∑ z : (Fin r → ι), (T.ofLp (Fin.append x z))^2) *
        ∑ z, (u z)^2 := by
      apply Finset.sum_le_sum
      intro x _
      exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = _ := by
      rw [← Finset.sum_mul, EuclideanSpace.real_norm_sq_eq, ← BKLMWickProjectionBound.append_sum a r]

theorem flatGood_frobenius {i : ℕ} (k : ℕ) (A : ST (ι := ω i) k)
    (B : ℝ) (hB : ‖A.val‖ ≤ B) : FlatGood k A.val B := by
  intro a ha hr u
  let T := castH (Nat.add_sub_of_le (show a.val ≤ k by omega)).symm A.val
  have h := operatorBound_frobenius T u
  rw [castH_norm] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) hB 2) (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- Bridge from eventual per-primitive proper flattening to the single
globally defined vanishing error bound needed by the finite-probe CLT. -/
theorem common_flat (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (A : J → Label ω)
    (hA : ∀ j ε, 0 < ε → ∀ᶠ i in (U : Filter ℕ),
      FlatGood (A j).1 ((A j).2.val i).val ε) :
    ∃ κ : ℕ → ℝ, Tendsto κ (U : Filter ℕ) (𝓝 0) ∧
      (∀ i, 0 ≤ κ i) ∧ ∀ i j, FlatGood (A j).1 ((A j).2.val i).val (κ i) := by
  classical
  choose B hB hb using fun j => (A j).2.property
  let B₀ := ∑ j, B j
  have hnn : 0 ≤ B₀ := Finset.sum_nonneg fun j _ => hB j
  have hfull (i : ℕ) (j : J) : FlatGood (A j).1 ((A j).2.val i).val B₀ :=
    flatGood_frobenius _ _ _ ((hb j i).trans
      (Finset.single_le_sum (fun a _ => hB a) (Finset.mem_univ j)))
  let T := BKLMVariationalApprox.tol
  have hT (m : ℕ) : 0 < T m := by
    unfold T BKLMVariationalApprox.tol
    positivity
  let P (m i : ℕ) := ∀ j, FlatGood (A j).1 ((A j).2.val i).val (T m)
  have hP (m : ℕ) : ∀ᶠ i in (U : Filter ℕ), P m i :=
    eventually_all.2 (fun j => hA j _ (hT m))
  obtain ⟨d,hd,_,hs⟩ := BKLMPrimitiveDiagonal.depth (U : Filter ℕ) hU P hP
  let κ (i : ℕ) := if d i = 0 then B₀ else T (d i - 1)
  refine ⟨κ, ?_, ?_, ?_⟩
  · have he : ∀ᶠ i in (U : Filter ℕ), 1 ≤ d i := (tendsto_atTop.1 hd) 1
    have hdm : Tendsto (fun i => d i - 1) (U : Filter ℕ) atTop := by
      apply tendsto_atTop.2
      intro n
      filter_upwards [(tendsto_atTop.1 hd) (n+1)] with i hi
      omega
    refine (BKLMVariationalApprox.tendsto_tol.comp hdm).congr' ?_
    filter_upwards [he] with i hi
    simp [T, κ, show d i ≠ 0 by omega]
  · intro i
    by_cases hi : d i = 0 <;> simp [κ, hi, hnn, (hT _).le]
  · intro i j
    by_cases hi : d i = 0
    · simpa only [κ, hi, if_pos] using hfull i j
    · have hh := hs i (d i-1) (by omega) j
      simpa [κ, hi] using hh

theorem flat_slice {i : ℕ} {a r : ℕ} (A : ST (ι := ω i) (a+r))
    {κ : ℝ} (h : FlatGood (a+r) A.val κ) (ha : 0 < a) (hr : 0 < r) :
    operatorBound a r A.val.ofLp κ := by
  let j : Fin (a+r+1) := ⟨a, by omega⟩
  have H := h j ha (by change 0 < a+r-a; omega)
  have helper (q : ℕ) (e : a+r = a+q)
      (hh : operatorBound a q (castH e A.val).ofLp κ) :
      operatorBound a r A.val.ofLp κ := by
    have hqr : q = r := Nat.add_left_cancel e.symm
    subst q
    exact hh
  exact helper _ _ H


theorem tensor_flat_slice {i : ℕ} {k a r : ℕ} (A : ST (ι := ω i) k)
    (hgrade : k = a+r) {κ : ℝ} (h : FlatGood k A.val κ)
    (ha : 0 < a) (hr : 0 < r) :
    operatorBound a r (BKLMWickPureTensor.tensor (a+r) A.coeff A.basis) κ := by
  subst k
  rw [A.tensor_eq]
  exact flat_slice A h ha hr

theorem tensor_energy_slice {i : ℕ} {k a r : ℕ} (A : ST (ι := ω i) k)
    (hgrade : k = a+r) :
    ∑ z, (BKLMWickPureTensor.tensor (a+r) A.coeff A.basis z)^2 = ‖A.val‖^2 := by
  subst k
  rw [A.tensor_eq, EuclideanSpace.real_norm_sq_eq]

/-- The exact tensor and norm hypotheses of the finite role Wick CLT
are available for every finite collection drawn from the primitive family. -/
theorem finite_probe_inputs (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (d : J → ℕ) (A : (j : J) → Seq (ω := ω) (d j+1))
    (hu : ∀ j, Uniform (A j))
    (hA : ∀ j ε, 0 < ε → ∀ᶠ i in (U : Filter ℕ), FlatGood (d j+1) (A j i).val ε) :
    ∃ (κ : ℕ → ℝ) (B : ℝ), Tendsto κ (U : Filter ℕ) (𝓝 0) ∧ 0 ≤ B ∧
      (∀ i j a r, d j = a+r → 0 < a →
        operatorBound a (r+1) (BKLMWickPureTensor.tensor (a+(r+1)) (A j i).coeff (A j i).basis) (κ i)) ∧
      ∀ i j a r, d j = a+r →
        ∑ z, (BKLMWickPureTensor.tensor (a+(r+1)) (A j i).coeff (A j i).basis z)^2 ≤ B := by
  obtain ⟨κ,hκ,_,hf⟩ := common_flat U hU (fun j => ⟨d j+1, A j, hu j⟩) hA
  classical
  have hu' := hu
  choose C _hC hc using hu'
  let B : ℝ := ∑ j, C j ^ 2
  refine ⟨κ, B, hκ, Finset.sum_nonneg (fun _ _ => sq_nonneg _), ?_, ?_⟩
  · intro i j a r h ha
    exact tensor_flat_slice (A j i) (by omega) (hf i j) ha (by omega)
  · intro i j a r h
    rw [tensor_energy_slice (A j i) (by omega : d j + 1 = a+(r+1))]
    exact (pow_le_pow_left₀ (norm_nonneg _) (hc j i) 2).trans
      (Finset.single_le_sum (f := fun j => C j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j))

#print axioms common_flat
#print axioms flat_slice
#print axioms finite_probe_inputs
end BKLMPrimitiveProbeInputs
