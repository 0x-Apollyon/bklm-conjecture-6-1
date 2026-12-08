module

public import BKLMHermitianAnchor
public import BKLMSpectralCut

@[expose] public section


open Matrix
open scoped BigOperators ComplexConjugate

namespace BKLMHermitianSplit

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Entrywise squared Frobenius size, i.e. the trace of the Gram matrix. -/
def frobSq (A : Matrix ι κ ℂ) : ℝ := ∑ i, ∑ j, Complex.normSq (A i j)

theorem trace_gram_eq (A : Matrix ι κ ℂ) :
    (Aᴴ * A).trace = (frobSq A : ℂ) := by
  classical
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    frobSq, Complex.ofReal_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [← Complex.mul_conj]
  exact mul_comm _ _

variable [DecidableEq ι]

/-- A unitary basis change preserves the actual squared Frobenius size. -/
theorem frobSq_unitary (A : Matrix ι ι ℂ) (U : unitary (Matrix ι ι ℂ)) :
    frobSq ((↑U : Matrix ι ι ℂ)ᴴ * A * (↑U : Matrix ι ι ℂ)) = frobSq A := by
  have hUU : (↑U : Matrix ι ι ℂ) * (↑U : Matrix ι ι ℂ)ᴴ = 1 := by
    exact Unitary.coe_mul_star_self U
  apply Complex.ofReal_injective
  rw [← trace_gram_eq, ← trace_gram_eq]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have he : (↑U : Matrix ι ι ℂ)ᴴ * (Aᴴ * (↑U : Matrix ι ι ℂ)) * ((↑U : Matrix ι ι ℂ)ᴴ * A * (↑U : Matrix ι ι ℂ)) =
      (↑U : Matrix ι ι ℂ)ᴴ * (Aᴴ * A) * (↑U : Matrix ι ι ℂ) := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (↑U : Matrix ι ι ℂ), hUU, Matrix.one_mul]
  rw [he, Matrix.trace_mul_cycle, hUU, Matrix.one_mul]

theorem frobSq_diagonal (e : ι → ℝ) :
    frobSq (Matrix.diagonal (fun i => (e i : ℂ))) = ∑ i, (e i)^2 := by
  classical
  unfold frobSq
  apply Finset.sum_congr rfl
  intro i _
  simp [Matrix.diagonal_apply, apply_ite, Complex.normSq_ofReal, pow_two]

/-- For an antitone real list with zero mean, the squared spectral diameter
dominates the averaged sum of eigenvalue squares. -/
theorem diameter_ge_rms {r : ℕ} (hr : 0 < r) (e : Fin r → ℝ) (he : Antitone e)
    (hz : ∑ i, e i = 0) :
    (∑ i, (e i)^2) ≤ (r : ℝ) *
      (e ⟨0, hr⟩ - e ⟨r-1, by omega⟩)^2 := by
  let a : Fin r := ⟨0, hr⟩
  let b : Fin r := ⟨r-1, by omega⟩
  change _ ≤ (r : ℝ) * (e a - e b)^2
  have ha (i : Fin r) : e i ≤ e a := he (by exact Nat.zero_le _)
  have hb (i : Fin r) : e b ≤ e i := he (by show i.val ≤ r-1; omega)
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have h_a : 0 ≤ e a := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => ha i)
    rw [hz] at h
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    exact nonneg_of_mul_nonneg_right h hr'
  have h_b : e b ≤ 0 := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb i)
    rw [hz] at h
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    exact nonpos_of_mul_nonpos_right h hr'
  calc
    _ ≤ ∑ i : Fin r, (e a - e b)^2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hab : |e i| ≤ e a-e b := abs_le.mpr ⟨by linarith [hb i], by linarith [ha i]⟩
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by linarith : 0 ≤ e a-e b)).2 hab
    _ = _ := by simp [nsmul_eq_mul]

/-- A sufficiently large squared norm forces a nonempty proper adjacent spectral split. -/
theorem scalar_proper_split {r : ℕ} (hr : 2 ≤ r) (e : Fin r → ℝ) (he : Antitone e)
    (hz : ∑ i, e i = 0) (s S : ℝ) (hs : 0 < s) (hS : (r : ℝ)^4 * s < S)
    (hEnergy : S^2 ≤ ∑ i, (e i)^2) :
    ∃ k : ℕ, k < r-1 ∧
      ∀ (i j : Fin r), k < i.val → j.val ≤ k →
        (r : ℝ) * S * s < (e i-e j)^2 := by
  have hr0 : 0 < r := by omega
  have hrR : 2 ≤ (r : ℝ) := by exact_mod_cast hr
  let x (i : ℕ) := if hi : i < r then e ⟨i, hi⟩ else 0
  have hx (i : ℕ) (hi : i < r) : x i = e ⟨i,hi⟩ := dif_pos hi
  obtain ⟨k, hk, hkavg⟩ := BKLMSpectralCut.exists_adjacent_gap x (r-1) (by omega)
  let a : Fin r := ⟨0, hr0⟩
  let b : Fin r := ⟨r-1, by omega⟩
  let c : Fin r := ⟨k, by omega⟩
  let d : Fin r := ⟨k+1, by omega⟩
  have hx' (i : Fin r) : x i.val = e i := by simpa only using hx i.val i.isLt
  have hAB : S^2 ≤ (r : ℝ) * (e a-e b)^2 := hEnergy.trans (diameter_ge_rms hr0 e he hz)
  have hn : ((r-1 : ℕ) : ℝ) = (r : ℝ)-1 := by simpa only [Nat.cast_one] using (Nat.cast_sub (R := ℝ) (show 1 ≤ r by omega))
  have hkavg' : e a - e b ≤ ((r : ℝ)-1) * (e c - e d) := by
    rw [hn] at hkavg
    calc
      _ = x 0 - x (r-1) := by rw [hx 0 hr0, hx (r-1) (by omega)]
      _ ≤ (↑r-1) * (x k - x (k+1)) := hkavg
      _ = _ := by rw [hx k (by omega), hx (k+1) (by omega)]
  have hAB0 : 0 ≤ e a - e b := sub_nonneg.mpr (he (by exact Nat.zero_le _))
  have hCD0 : 0 ≤ e c - e d := sub_nonneg.mpr (he (by show k ≤ k+1; omega))
  have hr1 : 0 < (r : ℝ)-1 := by linarith
  have hrpos : 0 < (r : ℝ) := by linarith
  have hgSq : S^2 / ((r : ℝ)*((r : ℝ)-1)^2) ≤ (e c-e d)^2 := by
    rw [div_le_iff₀ (by positivity : 0 < (r : ℝ)*((r : ℝ)-1)^2)]
    calc
      _ ≤ (r : ℝ) * (e a-e b)^2 := hAB
      _ ≤ (r : ℝ) * (((r : ℝ)-1) * (e c-e d))^2 :=
        mul_le_mul_of_nonneg_left
          ((sq_le_sq₀ hAB0 (mul_nonneg hr1.le hCD0)).2 hkavg') hrpos.le
      _ = _ := by ring
  have hg := (BKLMHermitianAnchor.scalar_gap (r : ℝ) s S hrR hs hS).trans_le hgSq
  refine ⟨k, hk, fun i j hi hj => hg.trans_le ?_⟩
  have hjc : e c ≤ e j := he hj
  have hid : e i ≤ e d := he (by show k+1 ≤ i.val; omega)
  rw [show (e i-e j)^2 = (e j-e i)^2 by ring]
  exact (sq_le_sq₀ hCD0 (by linarith : 0 ≤ e j-e i)).2 (by linarith)

/-- The actual eigenvector unitary of a sufficiently energetic trace-zero Hermitian anchor
has a nonempty proper spectral prefix with the dimension-uniform gap budget. -/
theorem exists_anchor_eigenbasis_split (A : Matrix ι ι ℂ) (hA : A.IsHermitian)
    (hzero : A.trace = 0) (hr : 2 ≤ Fintype.card ι)
    (s S : ℝ) (hs : 0 < s) (hS : (Fintype.card ι : ℝ)^4 * s < S)
    (hE : S^2 ≤ frobSq A) :
    ∃ P : Finset ι, P.Nonempty ∧ Pᶜ.Nonempty ∧
      (↑hA.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ * A *
        (↑hA.eigenvectorUnitary : Matrix ι ι ℂ) =
        Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) ∧
      ∀ i ∈ Pᶜ, ∀ j ∈ P,
        (Fintype.card ι : ℝ) * S * s < (hA.eigenvalues i - hA.eigenvalues j)^2 := by
  classical
  let r := Fintype.card ι
  let ord : Fin r ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin _)
  let e := hA.eigenvalues₀
  let U : Matrix ι ι ℂ := hA.eigenvectorUnitary
  have hD : Uᴴ * A * U = Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) := by
    have h := hA.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at h
    exact h
  have htrans (i : Fin r) : hA.eigenvalues (ord i) = e i := by
    simp [Matrix.IsHermitian.eigenvalues, ord, e]
  have hsum (f : ℝ → ℝ) :
      (∑ i : Fin r, f (e i)) = ∑ i : ι, f (hA.eigenvalues i) := by
    simp_rw [← htrans]
    exact ord.sum_comp (fun i => f (hA.eigenvalues i))
  have htrace : (∑ i, e i) = 0 := by
    rw [hsum (fun z => z)]
    have hh := hA.trace_eq_sum_eigenvalues
    rw [hzero] at hh
    change (0 : ℂ) = ∑ i : ι, (hA.eigenvalues i : ℂ) at hh
    rw [← Complex.ofReal_sum] at hh
    exact Complex.ofReal_injective (by simpa only [Complex.ofReal_zero] using hh.symm)
  have hsq : frobSq A = ∑ i, (e i)^2 := by
    rw [hsum (fun z => z^2), ← frobSq_diagonal, ← hD]
    exact (frobSq_unitary A hA.eigenvectorUnitary).symm
  obtain ⟨k, hk, hgap⟩ := scalar_proper_split hr e hA.eigenvalues₀_antitone htrace s S hs hS
    (hE.trans_eq hsq)
  let P : Finset ι := Finset.univ.filter (fun i => (ord.symm i).val ≤ k)
  have hp : P.Nonempty := by
    refine ⟨ord ⟨0, by omega⟩, ?_⟩
    simp [P]
  have hq : Pᶜ.Nonempty := by
    refine ⟨ord ⟨k+1, by omega⟩, ?_⟩
    simp [P]
  refine ⟨P, hp, hq, hD, fun i hi j hj => ?_⟩
  have hi' : k < (ord.symm i).val := by
    simpa [P] using hi
  have hj' : (ord.symm j).val ≤ k := by
    simpa [P] using hj
  have hh := hgap (ord.symm i) (ord.symm j) hi' hj'
  simpa only [← htrans, Equiv.apply_symm_apply] using hh

section WeightedAnchor

variable {J : Type*} [Fintype J]

def entry (A : Matrix ι ι ℂ) (c : Bool × ι × ι) : ℝ :=
  if c.1 then (A c.2.1 c.2.2).re else (A c.2.1 c.2.2).im

omit [DecidableEq ι] in
theorem entry_energy (A : Matrix ι ι ℂ) :
    (∑ c : Bool × ι × ι, (entry A c)^2) = frobSq A := by
  simp only [frobSq, Fintype.sum_prod_type, Fintype.sum_bool, entry, Bool.false_eq_true,
    ↓reduceIte, Complex.normSq_apply, pow_two]
  simp_rw [Finset.sum_add_distrib]

omit [DecidableEq ι] in
theorem entry_sq_le_frob (A : Matrix ι ι ℂ) (c : Bool × ι × ι) :
    (entry A c)^2 ≤ frobSq A := by
  have hn (i : ι) : 0 ≤ ∑ k, Complex.normSq (A i k) :=
    Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)
  calc
    _ ≤ Complex.normSq (A c.2.1 c.2.2) := by
      unfold entry
      rw [Complex.normSq_apply]
      split <;> nlinarith [sq_nonneg (A c.2.1 c.2.2).re, sq_nonneg (A c.2.1 c.2.2).im]
    _ ≤ ∑ j, Complex.normSq (A c.2.1 j) :=
      Finset.single_le_sum (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ c.2.2)
    _ ≤ _ := Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ c.2.1)

def weighted (a : J → ℝ) (M : J → Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑ j, (a j : ℂ) • M j

omit [Fintype ι] [DecidableEq ι] in
theorem entry_weighted (a : J → ℝ) (M : J → Matrix ι ι ℂ) (c : Bool × ι × ι) :
    entry (weighted a M) c = ∑ j, a j * entry (M j) c := by
  unfold entry weighted
  by_cases h : c.1 = true <;>
    simp [h, Matrix.sum_apply, Matrix.smul_apply,
      Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im]

omit [DecidableEq ι] in
/-- Select an actual matrix-entry anchor; no changes to the family index are needed. -/
theorem exists_weighted_anchor [Nonempty ι]
    (M : J → Matrix ι ι ℂ) (hM : ∀ j, (M j).IsHermitian)
    (hzero : ∀ j, (M j).trace = 0) (s : ℝ) (hr : 2 ≤ Fintype.card ι)
    (hBig : 2*(Fintype.card ι : ℝ)^6 * s < ∑ j, frobSq (M j)) :
    ∃ a : J → ℝ, let S := ∑ j, (a j)^2
      (Fintype.card ι : ℝ)^4 * s < S ∧ (weighted a M).IsHermitian ∧
      (weighted a M).trace = 0 ∧ S^2 ≤ frobSq (weighted a M) := by
  obtain ⟨c, hc⟩ := BKLMHermitianAnchor.heavy_coordinate (fun j c => entry (M j) c)
  simp_rw [entry_energy] at hc
  let a : J → ℝ := fun j => entry (M j) c
  let S := ∑ j, (a j)^2
  let r : ℝ := Fintype.card ι
  have hr' : 0 < r := by
    dsimp [r]
    exact_mod_cast (by omega : 0 < Fintype.card ι)
  have he : (Fintype.card (Bool × ι × ι) : ℝ) = 2*r^2 := by
    simp [r, Fintype.card_prod]
    ring
  rw [he] at hc
  change 2*r^6*s < _ at hBig
  have hlt : 2*r^2 * (r^4*s) < 2*r^2 * S := calc
    _ = 2*r^6*s := by ring
    _ < ∑ j, frobSq (M j) := hBig
    _ ≤ _ := hc
  refine ⟨a, (mul_lt_mul_iff_right₀ (by positivity : 0 < 2*r^2)).1 hlt, ?_, ?_, ?_⟩
  · unfold weighted
    exact isSelfAdjoint_sum _ (fun j _ =>
      (hM j).smul (show IsSelfAdjoint (a j : ℂ) by simp [IsSelfAdjoint]))
  · simp [weighted, Matrix.trace_sum, Matrix.trace_smul, hzero]
  · have he' : entry (weighted a M) c = S := by
      rw [entry_weighted]
      simp [a, S, pow_two]
    change S^2 ≤ _
    rw [← he']
    exact entry_sq_le_frob _ _

/-- Complex Cauchy--Schwarz for one real-weighted coordinate. -/
theorem normSq_weighted_sum_le (a : J → ℝ) (z : J → ℂ) :
    Complex.normSq (∑ j, (a j : ℂ) * z j) ≤ (∑ j, (a j)^2) * ∑ j, Complex.normSq (z j) := by
  have hre := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a (fun j => (z j).re)
  have him := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a (fun j => (z j).im)
  have h := add_le_add hre him
  rw [← mul_add, ← Finset.sum_add_distrib] at h
  simpa only [Complex.normSq_apply, Complex.re_sum, Complex.im_sum,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, add_zero, ← pow_two] using h

omit [DecidableEq ι] in
theorem frobSq_weighted_le (a : J → ℝ) (M : J → Matrix ι ι ℂ) :
    frobSq (weighted a M) ≤ (∑ j, (a j)^2) * ∑ j, frobSq (M j) := by
  simp only [weighted, frobSq, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset J))]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset J))]
  simp_rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun k _ =>
    by simpa only [Finset.mul_sum] using normSq_weighted_sum_le a (fun j => M j i k)))

def comm (A B : Matrix ι ι ℂ) : Matrix ι ι ℂ := A*B - B*A

omit [DecidableEq ι] in
theorem comm_weighted (a : J → ℝ) (M : J → Matrix ι ι ℂ) (B : Matrix ι ι ℂ) :
    comm (weighted a M) B = weighted a (fun j => comm (M j) B) := by
  simp only [comm, weighted, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    smul_sub, ← Finset.sum_sub_distrib]

/-- Move to the basis of a unitary, transporting matrix products and adjoints. -/
def inBasis (U : unitary (Matrix ι ι ℂ)) : Matrix ι ι ℂ ≃⋆ₐ[ℂ] Matrix ι ι ℂ :=
  Unitary.conjStarAlgAut ℂ _ (star U)

theorem inBasis_apply (U : unitary (Matrix ι ι ℂ)) (A : Matrix ι ι ℂ) :
    inBasis U A = (↑U : Matrix ι ι ℂ)ᴴ * A * (↑U : Matrix ι ι ℂ) :=
  Unitary.conjStarAlgAut_star_apply (S := ℂ) U A

theorem frobSq_inBasis (U : unitary (Matrix ι ι ℂ)) (A : Matrix ι ι ℂ) :
    frobSq (inBasis U A) = frobSq A := by
  rw [inBasis_apply, frobSq_unitary]

theorem comm_inBasis (U : unitary (Matrix ι ι ℂ)) (A B : Matrix ι ι ℂ) :
    comm (inBasis U A) (inBasis U B) = inBasis U (comm A B) := by
  simp only [comm, map_sub, map_mul]

def offBlockSq (P : Finset ι) (A : Matrix ι ι ℂ) : ℝ :=
  ∑ i ∈ Pᶜ, ∑ j ∈ P, Complex.normSq (A i j)

/-- The large-energy branch of the matrix induction: the weighted anchor
produces a proper spectral block for the whole family with total squared
off-block leakage at most s/r. No commutation estimate is postulated. -/
theorem exists_low_leakage_split (M : J → Matrix ι ι ℂ) (hM : ∀ j, (M j).IsHermitian)
    (hzero : ∀ j, (M j).trace = 0) (s : ℝ) (hs : 0 < s)
    (hr : 2 ≤ Fintype.card ι)
    (hBig : 2*(Fintype.card ι : ℝ)^6 * s < ∑ j, frobSq (M j))
    (hComm : ∑ j, ∑ k, frobSq (comm (M j) (M k)) ≤ s^2) :
    ∃ (U : unitary (Matrix ι ι ℂ)) (P : Finset ι), P.Nonempty ∧ Pᶜ.Nonempty ∧
      (∑ j, offBlockSq P (inBasis U (M j))) ≤ s / (Fintype.card ι : ℝ) := by
  let _ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let r : ℝ := Fintype.card ι
  have hrpos : 0 < r := by
    dsimp only [r]
    exact_mod_cast (by omega : 0 < Fintype.card ι)
  obtain ⟨a, hSa, hA, htr, hEnergy⟩ := exists_weighted_anchor M hM hzero s hr hBig
  let S := ∑ j, (a j)^2
  let A := weighted a M
  change r^4*s < S at hSa
  have hS : 0 < S := lt_trans (by positivity : 0 < r^4*s) hSa
  let g := r*S*s
  have hpos : 0 < g := by dsimp only [g]; positivity
  obtain ⟨P, hp, hq, hD, hgap⟩ := exists_anchor_eigenbasis_split A hA htr hr s S hs hSa hEnergy
  let U := hA.eigenvectorUnitary
  have hD' : inBasis U A = Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) :=
    (inBasis_apply U A).trans hD
  have hSingle (j : J) :
      offBlockSq P (inBasis U (M j)) ≤ frobSq (comm A (M j)) / g := by
    have h := BKLMHermitianAnchor.leakage hA.eigenvalues (inBasis U (M j)) P Pᶜ g hpos
      (fun i hi k hk => (hgap i hi k hk).le)
    change offBlockSq P (inBasis U (M j)) ≤
      frobSq (comm (Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))) (inBasis U (M j))) / g at h
    rw [← hD', comm_inBasis, frobSq_inBasis] at h
    exact h
  have hWeighted (j : J) : frobSq (comm A (M j)) ≤ S * ∑ k, frobSq (comm (M k) (M j)) := by
    dsimp only [A]
    rw [comm_weighted]
    exact frobSq_weighted_le a _
  refine ⟨U,P,hp,hq,?_⟩
  calc
    _ ≤ ∑ j, frobSq (comm A (M j)) / g := Finset.sum_le_sum (fun j _ => hSingle j)
    _ = (∑ j, frobSq (comm A (M j))) / g := (Finset.sum_div _ _ _).symm
    _ ≤ (S * ∑ j, ∑ k, frobSq (comm (M k) (M j))) / g := by
      apply div_le_div_of_nonneg_right _ hpos.le
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun j _ => hWeighted j)
    _ ≤ (S*s^2) / g := by
      rw [Finset.sum_comm]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hComm hS.le) hpos.le
    _ = s/r := by
      dsimp only [g]
      field_simp [ne_of_gt hrpos, ne_of_gt hS, ne_of_gt hs]

end WeightedAnchor

#print axioms trace_gram_eq
#print axioms frobSq_unitary
#print axioms frobSq_diagonal
#print axioms diameter_ge_rms
#print axioms scalar_proper_split
#print axioms exists_anchor_eigenbasis_split
#print axioms exists_weighted_anchor
#print axioms frobSq_weighted_le
#print axioms frobSq_inBasis
#print axioms comm_inBasis
#print axioms exists_low_leakage_split
end BKLMHermitianSplit
