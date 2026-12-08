module

public import BKLMVariationalApprox
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Data.Nat.Find
-- Restores the visibility this file had before conversion to a module.
public import Batteries.Classes.Cast
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.List.Enum
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Topology.WithTopology

@[expose] public section


open Filter
open scoped Topology
noncomputable section
namespace BKLMPrimitiveDiagonal

/-- A countable set of large-set constraints can be imposed to depths
tending to infinity without changing the original filter. -/
theorem depth (L : Filter ℕ) (hL : L ≤ atTop) (P : ℕ → ℕ → Prop)
    (hP : ∀ k, ∀ᶠ s in L, P k s) :
    ∃ d : ℕ → ℕ, Tendsto d L atTop ∧
      (∀ s, d s ≤ s) ∧
      (∀ s k, k < d s → P k s) := by
  classical
  let Good (m s : ℕ) := ∀ k < m, P k s
  have hGood (m : ℕ) : ∀ᶠ s in L, Good m s := by
    have he : ∀ᶠ s in L, ∀ k : Fin m, P k.val s := eventually_all.2 fun k => hP k.val
    exact he.mono fun s hs k hk => hs ⟨k,hk⟩
  let d (s : ℕ) := Nat.findGreatest (fun m => Good m s) s
  have hds (s : ℕ) : d s ≤ s := Nat.findGreatest_le s
  have hdP (s : ℕ) : Good (d s) s :=
    Nat.findGreatest_spec (P := fun m => Good m s) (Nat.zero_le s) (by intro k hk; omega)
  refine ⟨d, tendsto_atTop.2 fun m => ?_, hds, hdP⟩
  have hms : ∀ᶠ s in L, m ≤ s := hL (eventually_ge_atTop m)
  filter_upwards [hGood m,hms] with s hms' hs
  exact Nat.le_findGreatest hs hms'

/-- Diagonalization of two convergent countable rows, while retaining
eventual comparison with every fixed row. -/
theorem paired_rows (L : Filter ℕ) (hL : L ≤ atTop)
    (F E : ℕ → ℕ → ℝ) (f e : ℕ → ℝ) (eInf : ℝ)
    (hF : ∀ m, Tendsto (F m) L (𝓝 (f m)))
    (hE : ∀ m, Tendsto (E m) L (𝓝 (e m)))
    (hf : Tendsto f atTop (𝓝 0)) (he : Tendsto e atTop (𝓝 eInf)) :
    ∃ d : ℕ → ℕ, Tendsto d L atTop ∧
      Tendsto (fun s => F (d s) s) L (𝓝 0) ∧
      Tendsto (fun s => E (d s) s) L (𝓝 eInf) := by
  let tol := BKLMVariationalApprox.tol
  have hp (m : ℕ) : 0 < tol m := by
    unfold tol BKLMVariationalApprox.tol
    positivity
  let P (m s : ℕ) := |F m s - f m| < tol m ∧ |E m s - e m| < tol m
  have hh (m : ℕ) : ∀ᶠ s in L, P m s := by
    have h₁ := (Metric.tendsto_nhds.1 (hF m)) (tol m) (hp m)
    have h₂ := (Metric.tendsto_nhds.1 (hE m)) (tol m) (hp m)
    filter_upwards [h₁,h₂] with s h₁ h₂
    exact ⟨by simpa [Real.dist_eq] using h₁, by simpa [Real.dist_eq] using h₂⟩
  obtain ⟨n,hn,_,hN⟩ := depth L hL P hh
  let d (s : ℕ) := n s - 1
  have hd : Tendsto d L atTop := by
    apply tendsto_atTop.2
    intro m
    filter_upwards [(tendsto_atTop.1 hn) (m+1)] with s hs
    dsimp [d]
    omega
  have hg : ∀ᶠ s in L, P (d s) s := by
    filter_upwards [(tendsto_atTop.1 hn) 1] with s hs
    exact hN s (d s) (by dsimp [d]; omega)
  have ht := BKLMVariationalApprox.tendsto_tol.comp hd
  have aux (A : ℕ → ℕ → ℝ) (a : ℕ → ℝ) (c : ℝ)
      (ha : Tendsto a atTop (𝓝 c))
      (hA : ∀ᶠ s in L, |A (d s) s - a (d s)| < tol (d s)) :
      Tendsto (fun s => A (d s) s) L (𝓝 c) := by
    have hz : Tendsto (fun s => |A (d s) s - a (d s)|) L (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
        (Eventually.of_forall fun s => abs_nonneg _) (hA.mono fun _ h => h.le)
    have hz' : Tendsto (fun s => A (d s) s - a (d s)) L (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simpa only [Real.norm_eq_abs] using hz
    have hsum := hz'.add (ha.comp hd)
    simpa only [sub_add_cancel, zero_add, Function.comp_apply] using hsum
  exact ⟨d,hd,aux F f 0 hf (hg.mono fun _ h => h.1),aux E e eInf he (hg.mono fun _ h => h.2)⟩

#print axioms paired_rows
#print axioms depth
end BKLMPrimitiveDiagonal
