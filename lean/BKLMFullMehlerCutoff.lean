module

public import BKLMFullMehlerSpectrum
public import Mathlib.Analysis.SpecificLimits.Basic
-- Restores the visibility this file had before conversion to a module.
public import Batteries.Classes.Cast
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Mathlib.Algebra.BigOperators.Associated
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.List.Enum
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Topology.WithTopology

@[expose] public section


open MeasureTheory
open scoped ENNReal ComplexConjugate
noncomputable section
namespace BKLMFullMehlerCutoff
open BKLMHermiteBasis BKLMHermiteTensor BKLMFullMehlerSpectrum

variable {ι : Type*} [Fintype ι]

def low (N : ℕ) : Finset (ι → ℕ) := by
  classical
  exact (Fintype.piFinset (fun _ : ι => Finset.range N)).filter (fun a => degree a < N)

theorem mem_low (N : ℕ) (a : ι → ℕ) : a ∈ low N ↔ degree a < N := by
  classical
  unfold low
  rw [Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨And.right, fun h => ⟨fun i => Finset.mem_range.mpr (lt_of_le_of_lt ?_ h), h⟩⟩
  exact Finset.single_le_sum (fun j _ => Nat.zero_le (a j)) (Finset.mem_univ i)

def coeffMass (f : Lp ℂ 2 (law ι)) (a : ι → ℕ) : ℝ :=
  Complex.normSq ((hermiteBasis (ι := ι)).repr f a)

theorem sum_mass (f : Lp ℂ 2 (law ι)) : HasSum (coeffMass f) (‖f‖^2) := by
  let b := hermiteBasis (ι := ι)
  have hs := (b.hasSum_inner_mul_inner f f).mapL Complex.reCLM
  have hh (a : ι → ℕ) :
      (inner ℂ f (b a) * inner ℂ (b a) f).re = coeffMass f a := by
    unfold coeffMass
    change _ = Complex.normSq (b.repr f a)
    have he : inner ℂ f (b a) = conj (b.repr f a) := by
      rw [b.repr_apply_apply, inner_conj_symm]
    rw [he, ← b.repr_apply_apply f a, mul_comm, Complex.mul_conj, Complex.ofReal_re]
  have htarget : Complex.reCLM (inner ℂ f f) = ‖f‖^2 := by
    rw [inner_self_eq_norm_sq_to_K]
    change ((‖f‖ : ℂ)^2).re = ‖f‖^2
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  rw [htarget] at hs
  simpa only [Complex.reCLM_apply, hh] using hs

theorem sum_weighted_mass (r s : ℝ) (hrs : r^2+s^2=1) (f : Lp ℂ 2 (law ι)) :
    HasSum (fun a => r^degree a * coeffMass f a)
      (inner ℂ (pull (gaussianMix r s) (preserving_mix r s hrs) f)
        (pull Prod.fst fst_preserving f)).re := by
  have h := (hasSum_full_mehler r s hrs f).mapL Complex.reCLM
  simpa only [Complex.reCLM_apply, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    Complex.ofReal_re, coeffMass] using h

/-- A positive Mehler correlation forces a low Hermite degree mass in
arbitrary Gaussian L². The cutoff depends on r and δ, not the dimension. -/
theorem low_mass_of_mehler (r s δ : ℝ) (hr : 0 ≤ r) (hr1 : r < 1)
    (hrs : r^2+s^2=1) (N : ℕ) (hN : r^N ≤ δ/2)
    (f : Lp ℂ 2 (law ι)) (hf : ‖f‖ ≤ 1)
    (hm : δ ≤ (inner ℂ (pull (gaussianMix r s) (preserving_mix r s hrs) f)
        (pull Prod.fst fst_preserving f)).re) :
    δ/2 ≤ ∑ a ∈ low N, coeffMass f a := by
  classical
  let W (a : ι → ℕ) := r^degree a * coeffMass f a
  let A := coeffMass f
  let U := low (ι := ι) N
  have hA : Summable A := (sum_mass f).summable
  have hW : Summable W := (sum_weighted_mass r s hrs f).summable
  have hnon (a : ι → ℕ) : 0 ≤ A a := Complex.normSq_nonneg _
  have haSum : (∑' a, A a) ≤ 1 := by
    rw [(sum_mass f).tsum_eq]
    nlinarith [norm_nonneg f]
  have hwSum : δ ≤ ∑' a, W a := by
    rw [(sum_weighted_mass r s hrs f).tsum_eq]
    exact hm
  have hd1 : (∑ a ∈ U, W a) ≤ ∑ a ∈ U, A a :=
    Finset.sum_le_sum (fun a _ => mul_le_of_le_one_left (hnon a) (pow_le_one₀ hr hr1.le))
  have hsub := hA.subtype (fun a => a ∉ U)
  have hd2 : (∑' a : {a // a ∉ U}, W a) ≤
      r^N * (∑' a : {a // a ∉ U}, A a) := by
    rw [← tsum_mul_left]
    apply (hW.subtype _).tsum_le_tsum _ (hsub.mul_left _)
    intro a
    have hg : N ≤ degree (a : ι → ℕ) := Nat.le_of_not_gt (fun h => a.2 ((mem_low _ _).mpr h))
    have hp := pow_le_pow_of_le_one hr hr1.le hg
    exact mul_le_mul_of_nonneg_right hp (hnon _)
  have hd3 : (∑' a : {a // a ∉ U}, A a) ≤ 1 := by
    have ht := hA.sum_add_tsum_subtype_compl U
    have hs : 0 ≤ ∑ a ∈ U, A a := Finset.sum_nonneg (fun a _ => hnon a)
    linarith
  have ht := hW.sum_add_tsum_subtype_compl U
  have htail := mul_le_mul_of_nonneg_left hd3 (pow_nonneg hr N)
  linarith

theorem exists_uniform_cutoff (r δ : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) (hδ : 0 < δ) :
    ∃ N : ℕ, r^N ≤ δ/2 := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr1).eventually
    (gt_mem_nhds (by linarith : 0 < δ/2))
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp h
  exact ⟨N,(hN N le_rfl).le⟩

#print axioms low_mass_of_mehler
#print axioms exists_uniform_cutoff
end BKLMFullMehlerCutoff
