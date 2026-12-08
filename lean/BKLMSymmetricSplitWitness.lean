module

public import BKLMGradientProperFlattening

@[expose] public section


noncomputable section
namespace BKLMSymmetricSplitWitness

variable {ι : Type*} [Fintype ι]
local notation "W" => fun n => Fin n → ι

def Sym {n : ℕ} (A : W n → ℝ) : Prop :=
  ∀ x : W n, ∀ p : Equiv.Perm (Fin n), A (x ∘ p) = A x

def normSq {n : ℕ} (x : W n → ℝ) : ℝ := ∑ w, (x w)^2

def left {a r : ℕ} (A : W (a+r) → ℝ) (u : W r → ℝ) (x : W a) : ℝ :=
  ∑ z, A (Fin.append x z) * u z

def right {a r : ℕ} (A : W (a+r) → ℝ) (v : W a → ℝ) (z : W r) : ℝ :=
  ∑ x, A (Fin.append x z) * v x

def split {a r : ℕ} (A : W (a+r) → ℝ) (v : W a → ℝ) (u : W r → ℝ) : ℝ :=
  ∑ x, v x * left A u x

omit [Fintype ι] in
theorem append_left_perm {a r : ℕ} (u : W a) (v : W r) (p : Equiv.Perm (Fin a)) :
    Fin.append (u ∘ p) v = (Fin.append u v) ∘
      ((finSumFinEquiv.symm.trans (p.sumCongr (Equiv.refl (Fin r)))).trans finSumFinEquiv) := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp [Function.comp_apply]

omit [Fintype ι] in
theorem append_right_perm {a r : ℕ} (u : W a) (v : W r) (p : Equiv.Perm (Fin r)) :
    Fin.append u (v ∘ p) = (Fin.append u v) ∘
      ((finSumFinEquiv.symm.trans ((Equiv.refl (Fin a)).sumCongr p)).trans finSumFinEquiv) := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp [Function.comp_apply]

theorem left_sym {a r : ℕ} {A : W (a+r) → ℝ} (hA : Sym A) (u : W r → ℝ) :
    Sym (left A u) := by
  intro x p
  unfold left
  apply Finset.sum_congr rfl
  intro z _
  rw [append_left_perm, hA]

theorem right_sym {a r : ℕ} {A : W (a+r) → ℝ} (hA : Sym A) (v : W a → ℝ) :
    Sym (right A v) := by
  intro z p
  unfold right
  apply Finset.sum_congr rfl
  intro x _
  rw [append_right_perm, hA]

theorem split_transpose {a r : ℕ} (A : W (a+r) → ℝ) (v : W a → ℝ) (u : W r → ℝ) :
    split A v u = ∑ z, right A v z * u z := by
  unfold split left right
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_congr rfl fun j _ => by ring

theorem normSq_nonneg {n : ℕ} (v : W n → ℝ) : 0 ≤ normSq v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem normSq_scale {n : ℕ} (v : W n → ℝ) (c : ℝ) :
    normSq (fun x => c * v x) = c^2 * normSq v := by
  simp only [normSq, mul_pow, Finset.mul_sum]

theorem split_scale {a r : ℕ} (A : W (a+r) → ℝ) (v : W a → ℝ) (u : W r → ℝ) (c d : ℝ) :
    split A (fun x => c * v x) (fun z => d * u z) = c*d * split A v u := by
  have h (x : W a) : left A (fun z => d * u z) x = d * left A u x := by
    simp only [left, Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => by ring
  simp only [split, h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

theorem split_self_left {a r : ℕ} (A : W (a+r) → ℝ) (u : W r → ℝ) :
    split A (left A u) u = normSq (left A u) := by
  simp only [split, normSq, pow_two]

theorem split_self_right {a r : ℕ} (A : W (a+r) → ℝ) (v : W a → ℝ) :
    split A v (right A v) = normSq (right A v) := by
  rw [split_transpose]
  simp only [normSq, pow_two]

/-- A failed concrete flattening bound has symmetric, unit-norm test vectors on
both sides. The witnesses are obtained via one matrix action and one transpose
action, so no separate projection or averaging construction is needed. -/
theorem exists_symmetric_split {a r : ℕ} (A : W (a+r) → ℝ) (hA : Sym A)
    (κ : ℝ) (_hκ : 0 ≤ κ) (h : ¬ BKLMGradientProperFlattening.operatorBound a r A κ) :
    ∃ (v : W a → ℝ) (u : W r → ℝ), Sym v ∧ Sym u ∧ normSq v = 1 ∧ normSq u = 1 ∧
      κ < split A v u := by
  unfold BKLMGradientProperFlattening.operatorBound at h
  push Not at h
  obtain ⟨u, hu⟩ := h
  let v := left A u
  let w := right A v
  let V := normSq v
  let U := normSq u
  let R := normSq w
  change κ^2 * U < V at hu
  have hU : 0 ≤ U := normSq_nonneg u
  have hR : 0 ≤ R := normSq_nonneg w
  have hV : 0 < V := (mul_nonneg (sq_nonneg κ) hU).trans_lt hu
  have hCS : V^2 ≤ U * R := by
    have he : V = ∑ z, u z * w z := by
      change normSq (left A u) = ∑ z, u z * right A (left A u) z
      rw [← split_self_left A u, split_transpose]
      exact Finset.sum_congr rfl fun z _ => mul_comm _ _
    rw [he]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hUp : 0 < U := by
    by_contra! hh
    have he : U = 0 := le_antisymm hh hU
    rw [he, zero_mul] at hCS
    nlinarith [sq_pos_of_pos hV]
  have hRV : κ^2 * V < R := by
    apply (mul_lt_mul_iff_right₀ hUp).1
    calc
      U * (κ^2 * V) = (κ^2 * U) * V := by ring
      _ < V^2 := by nlinarith [mul_lt_mul_of_pos_right hu hV]
      _ ≤ U * R := hCS
  have hRp : 0 < R := (mul_nonneg (sq_nonneg κ) hV.le).trans_lt hRV
  let c := (Real.sqrt V)⁻¹
  let d := (Real.sqrt R)⁻¹
  have hc2 : c^2 * V = 1 := by
    dsimp [c]
    rw [inv_pow, Real.sq_sqrt hV.le, inv_mul_cancel₀ hV.ne']
  have hd2 : d^2 * R = 1 := by
    dsimp [d]
    rw [inv_pow, Real.sq_sqrt hRp.le, inv_mul_cancel₀ hRp.ne']
  refine ⟨fun x => c*v x, fun z => d*w z, ?_, ?_, ?_, ?_, ?_⟩
  · intro x p
    change c * left A u (x ∘ p) = c * left A u x
    rw [left_sym hA u x p]
  · intro z p
    change d * right A v (z ∘ p) = d * right A v z
    rw [right_sym hA v z p]
  · rw [normSq_scale]
    exact hc2
  · rw [normSq_scale]
    exact hd2
  · rw [split_scale, split_self_right]
    change κ < c*d*R
    have hc : 0 < c := inv_pos.mpr (Real.sqrt_pos.2 hV)
    have hd : 0 < d := inv_pos.mpr (Real.sqrt_pos.2 hRp)
    have hEq : (c*d*R)^2 * V = R := by
      calc
        _ = (c^2 * V) * (d^2 * R) * R := by ring
        _ = R := by rw [hc2,hd2]; ring
    by_contra! hbad
    have hh := pow_le_pow_left₀ (le_of_lt (mul_pos (mul_pos hc hd) hRp)) hbad 2
    have hh' := mul_le_mul_of_nonneg_right hh hV.le
    rw [hEq] at hh'
    exact hRV.not_ge hh'

#print axioms left_sym
#print axioms right_sym
#print axioms exists_symmetric_split
end BKLMSymmetricSplitWitness
