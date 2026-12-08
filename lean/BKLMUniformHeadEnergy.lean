module

public import BKLMPaddedMidpointSpectrum
public import BKLMActualHeadObservable
public import BKLMSpectralGapHead

@[expose] public section


open MeasureTheory Matrix
open scoped BigOperators Matrix
noncomputable section
namespace BKLMUniformHeadEnergy

open BKLMHermiteTensor BKLMHermiteKernelMatrix BKLMHermiteBoxIntertwining
open BKLMHermiteBoxMomentum BKLMTakagiHeadCompression BKLMTakagiActualFrame
open BKLMMomentumFrobenius BKLMMomentumFrameBudget BKLMMomentumCancellation
open BKLMHeadDerivativeBudget BKLMHermitianRecurse

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def α (δ : ℝ) := Real.sqrt δ/2
def rankBound (δ : ℝ) := 4/δ
def gap (δ : ℝ) (N : ℕ) := α δ/N
def weight (δ C : ℝ) := C/(α δ)^2
def leak (δ C : ℝ) (N : ℕ) := rankBound δ * weight δ C / (gap δ N)^2
def position (δ C : ℝ) := (rankBound δ)^2 * weight δ C
def commCap (δ C : ℝ) (N : ℕ) :=
  1 + 16*(leak δ C N)^2 + 16*(rankBound δ * weight δ C)*leak δ C N + (position δ C)^2
def energyCap (δ C : ℝ) (N : ℕ) :=
  leak δ C N + (1/2)*position δ C + 4*(rankBound δ)^6*commCap δ C N

theorem α_pos {δ : ℝ} (hδ : 0 < δ) : 0 < α δ := by unfold α; positivity
theorem rankBound_pos {δ : ℝ} (hδ : 0 < δ) : 0 < rankBound δ := by unfold rankBound; positivity

theorem energyCap_nonneg {δ C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) (N : ℕ) :
    0 ≤ energyCap δ C N := by
  unfold energyCap commCap position leak weight gap rankBound α
  positivity

/-- Select the actual, normalized finite head direction at uniform energy
cost, even when the ambient polynomial box and dimension vary. -/
theorem head_direction {n : ℕ}
    (A : Matrix (ι → Fin n) (ι → Fin n) ℂ)
    (U : unitary (Matrix (ι → Fin n) (ι → Fin n) ℂ))
    (L : (ι → Fin n) → ℝ) (hL : ∀ k, 0 ≤ L k)
    (hA : A = ((↑U : Matrix (ι → Fin n) (ι → Fin n) ℂ) *
      diagonal (fun k => (L k : ℂ))) * (↑U : Matrix (ι → Fin n) (ι → Fin n) ℂ)ᵀ)
    (hrow : ∀ a b, (∃ j, n ≤ (a j).val + 1) → A a b = 0)
    (hD : ∀ j, BKLMHermiteBoxMomentum.deriv n j * A =
      A * (BKLMHermiteBoxMomentum.deriv n j)ᵀ)
    (δ C : ℝ) (hδ : 0 < δ) (hC : 0 ≤ C) (N : ℕ) (hN : rankBound δ < (N : ℝ))
    (hm : ∑ k, (L k)^2 ≤ 1) (hbox : δ ≤ ∑ k, (L k)^4)
    (hkernel : ∀ v : ι → ℂ, Integrable (fun p : (ι → ℝ) × (ι → ℝ) =>
        ‖linearTest v p.1‖^2 * ‖kernel (modes n) A p.1 p.2‖^2) ((law ι).prod (law ι)) ∧
      ∫ p : (ι → ℝ) × (ι → ℝ), ‖linearTest v p.1‖^2 * ‖kernel (modes n) A p.1 p.2‖^2
        ∂(law ι).prod (law ι) ≤ C * ∑ j, ‖v j‖^2) :
    ∃ (t : ℝ),
      let a := {k : (ι → Fin n) // t ≤ L k}
      let b := {k : (ι → Fin n) // ¬ t ≤ L k}
      ∃ (e : a ⊕ b ≃ (ι → Fin n)) (v : a → ℂ) (ξ : ι → ℝ),
        vecSq v = 1 ∧ (∀ i : a, α δ ≤ L (e (Sum.inl i))) ∧
        (∑ j, vecSq (BKLMHeadDerivativeBudget.shifted
          (changed (↑U) (BKLMHermiteBoxMomentum.deriv n j) e) (ξ j) v)) ≤
          energyCap δ C N := by
  classical
  obtain ⟨t,k,hk,hαt,hcard,hgap⟩ := BKLMSpectralGapHead.choose_head L hL δ hδ hm hbox N hN
  let a := {k : (ι → Fin n) // t ≤ L k}
  let b := {k : (ι → Fin n) // ¬ t ≤ L k}
  let e : a ⊕ b ≃ (ι → Fin n) := Equiv.sumCompl (fun k => t ≤ L k)
  let T : Matrix (ι → Fin n) (ι → Fin n) ℂ := ↑U
  have hU₁ : Tᴴ * T = 1 := Unitary.coe_star_mul_self U
  have hU₂ : T * Tᴴ = 1 := Unitary.coe_mul_star_self U
  let R := rankBound δ
  let M := weight δ C
  let E₀ := leak δ C N
  let P₀ := position δ C
  let s := commCap δ C N
  let D := fun j => changed T (BKLMHermiteBoxMomentum.deriv n j) e
  let H := fun j => momentum (D j - (D j)ᴴ).toBlocks₁₁
  let E := ∑ j, sqF (D j).toBlocks₂₁
  let P := ∑ j, sqF (D j + (D j)ᴴ).toBlocks₁₁
  let G := (Fintype.card a : ℝ)*M
  have ha : 0 < Fintype.card a := Fintype.card_pos_iff.mpr ⟨⟨k,hk⟩⟩
  have haR : (Fintype.card a : ℝ) ≤ R := by
    have he : Fintype.card a = (Finset.univ.filter fun k => t ≤ L k).card := by
      rw [Fintype.card_subtype]
    rw [he]
    exact hcard
  have hn : 0 < (N : ℝ) := (rankBound_pos hδ).trans hN
  have hg : 0 < gap δ N := div_pos (α_pos hδ) hn
  have hhead (i : a) : α δ ≤ L (e (.inl i)) := hαt.trans i.property
  have htail (l : b) : L (e (.inr l)) < t := lt_of_not_ge l.property
  have hsubl : ∑ l : b, (L (e (.inr l)))^2 ≤ 1 := by
    have hsplit : (∑ k, (L k)^2) =
        (∑ i : a, (L (e (.inl i)))^2) + (∑ l : b, (L (e (.inr l)))^2) := by
      rw [← e.sum_comp (fun k => (L k)^2), Fintype.sum_sum_type]
    rw [hsplit] at hm
    linarith [Finset.sum_nonneg (fun (i : a) (_ : i ∈ Finset.univ) => sq_nonneg (L (e (.inl i))))]
  obtain ⟨hHerm,hE,hP,hB⟩ := BKLMPaddedHeadMomentum.padded_budget A T L hU₁ hU₂ hA hrow hD e
    (α δ) C (gap δ N) (α_pos hδ) hC hg hhead (fun l => hL _) (fun i l => hgap _ _ i.property
      (htail l)) hsubl hkernel
  have hPos (j : ι) : changed T (pos n j) e = D j + (D j)ᴴ := by rw [pos,change_add,change_star]
  have hSkew (j : ι) : changed T (skew n j) e = D j - (D j)ᴴ := by rw [skew, change_sub,change_star]
  simp_rw [hSkew] at hHerm hB
  simp_rw [hPos] at hP hB
  change (gap δ N)^2 * E ≤ G at hE
  change P ≤ (Fintype.card a : ℝ)^2 * M at hP
  change budget (fun j k => comm (H j) (H k)) ≤ 16*E^2+16*G*E+((Fintype.card a : ℝ)^2*M)^2 at hB
  have hM : 0 ≤ M := by unfold M weight; positivity
  have hG : G ≤ R*M := mul_le_mul_of_nonneg_right haR hM
  have hE₀ : E ≤ E₀ := by
    apply (le_div_iff₀ (sq_pos_of_pos hg)).2
    rw [mul_comm]
    exact hE.trans hG
  have hP₀ : P ≤ P₀ := hP.trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) haR 2) hM)
  have hE0 : 0 ≤ E := Finset.sum_nonneg fun _ _ => sqF_nonneg _
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun _ _ => sqF_nonneg _
  have hG0 : 0 ≤ G := by unfold G; positivity
  have hs₁ : 1 ≤ s := by
    change 1 ≤ 1 + 16*E₀^2 + 16*(R*M)*E₀ + P₀^2
    have hE₀0 := hE0.trans hE₀
    have hRM0 := hG0.trans hG
    nlinarith [sq_nonneg E₀, sq_nonneg P₀, mul_nonneg hRM0 hE₀0]
  have hs : 0 < s := by linarith
  have hComm : budget (fun j k => comm (H j) (H k)) ≤ s^2 := by
    calc
      _ ≤ 16*E^2+16*G*E+((Fintype.card a : ℝ)^2*M)^2 := hB
      _ ≤ 16*E₀^2+16*(R*M)*E₀+P₀^2 := by unfold P₀ position; change _ ≤ 16*E₀^2+16*(R*M)*E₀+(R^2*M)^2; gcongr; positivity [hG0.trans hG]
      _ ≤ s := by unfold s commCap; dsimp [R,M,E₀,P₀]; linarith
      _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr hs₁) hs.le]
  obtain ⟨v,ξ,hv,hev⟩ := BKLMPaddedHeadMomentum.momentum_common H ha hHerm s hs hComm
  refine ⟨t,e,v,ξ,hv,hhead,?_⟩
  have Hbound := BKLMHeadDerivativeBudget.shifted_sum D ξ v hv
  change _ ≤ E + (1/2)*P + 2*(∑ j, vecSq (residual (H j) (ξ j) v)) at Hbound
  apply Hbound.trans
  change _ ≤ E₀ + (1/2)*P₀ + 4*R^6*s
  have hpow := pow_le_pow_left₀ (show (0:ℝ) ≤ (Fintype.card a : ℝ) by positivity) haR 6
  linarith only [mul_le_mul_of_nonneg_left hev (by norm_num : (0:ℝ) ≤ 2),
    mul_le_mul_of_nonneg_right hpow hs.le, hE₀, hP₀]

#print axioms energyCap_nonneg
#print axioms head_direction
end BKLMUniformHeadEnergy
