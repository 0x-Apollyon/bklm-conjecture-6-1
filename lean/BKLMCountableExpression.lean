module

public import BKLMProductDisagreement
public import Mathlib.Data.Nat.Pairing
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


open Filter MeasureTheory

namespace BKLMCountableExpression

/-- Readouts have finite support by construction. -/
inductive Expr where
  | const : ℝ → Expr
  | var : ℕ → Expr
  | add : Expr → Expr → Expr
  | mul : Expr → Expr → Expr

def Expr.eval (x : ℕ → ℝ) : Expr → ℝ
  | .const c => c
  | .var i => x i
  | .add e f => e.eval x + f.eval x
  | .mul e f => e.eval x * f.eval x

def Expr.rename (g : ℕ → ℕ) : Expr → Expr
  | .const c => .const c
  | .var i => .var (g i)
  | .add e f => .add (e.rename g) (f.rename g)
  | .mul e f => .mul (e.rename g) (f.rename g)

@[simp] theorem Expr.eval_rename (x : ℕ → ℝ) (g : ℕ → ℕ) (e : Expr) :
    (e.rename g).eval x = e.eval (x ∘ g) := by
  induction e <;> simp [Expr.rename, Expr.eval, *]

theorem Expr.continuous_eval (e : Expr) : Continuous (fun x => e.eval x) := by
  induction e with
  | const _ => exact continuous_const
  | var i => exact continuous_apply i
  | add a b ha hb => exact ha.add hb
  | mul a b ha hb => exact ha.mul hb

section
variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
abbrev Obs (Ω : ι → Type*) := ∀ i, Ω i → ℝ

def read (p : ℕ → Obs Ω) (e : Expr) : Obs Ω :=
  fun i z => e.eval fun n => p n i z

noncomputable def err (μ : ∀ i, Measure (Ω i)) (x y : Obs Ω) (i : ι) : ℝ :=
  ∫ z, BKLMProductDisagreement.delta (x i z) (y i z) ∂μ i

def Approx (U : Filter ι) (μ : ∀ i, Measure (Ω i)) (p : ℕ → Obs Ω) (x : Obs Ω) :
    Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ e : Expr, ∀ᶠ i in U, err μ x (read p e) i < ε

theorem Approx.rename {U : Filter ι} {μ : ∀ i, Measure (Ω i)} {p q : ℕ → Obs Ω}
    {x : Obs Ω} (h : Approx U μ p x) (g : ℕ → ℕ) (hg : ∀ n, q (g n) = p n) :
    Approx U μ q x := by
  intro ε hε
  obtain ⟨e, he⟩ := h ε hε
  refine ⟨e.rename g, ?_⟩
  have eq : read q (e.rename g) = read p e := by
    funext i z
    simp only [read, e.eval_rename]
    congr 1
    funext n
    exact congrFun (congrFun (hg n) i) z
  simpa only [eq]

theorem Expr.measurable_read {p : ℕ → Obs Ω}
    (hp : ∀ n i, Measurable (p n i)) (e : Expr) (i : ι) :
    Measurable (read p e i) := (e.continuous_eval.measurable.comp (Measurable.of_eval (fun n => hp n i)))

theorem Approx.coordinate {U : Filter ι} {μ : ∀ i, Measure (Ω i)} {p : ℕ → Obs Ω}
    (j : ℕ) : Approx U μ p (p j) := by
  intro ε hε
  refine ⟨.var j, Eventually.of_forall fun i => ?_⟩
  simpa [err, read, Expr.eval, BKLMProductDisagreement.delta] using hε

theorem merge {U : Filter ι} {μ : ∀ i, Measure (Ω i)}
    (p : ℕ → ℕ → Obs Ω) (x : ℕ → Obs Ω)
    (h : ∀ j, Approx U μ (p j) (x j)) :
    ∃ q : ℕ → Obs Ω, (∀ n, q n = p n.unpair.1 n.unpair.2) ∧
      ∀ j, Approx U μ q (x j) := by
  refine ⟨fun n => p n.unpair.1 n.unpair.2, fun _ => rfl, fun j => ?_⟩
  apply (h j).rename (Nat.pair j)
  intro n
  simp

/-- The bounded metric is stable under finite algebraic assembly. -/
theorem delta_add (x y a b : ℝ) :
    BKLMProductDisagreement.delta (x+a) (y+b) ≤
      BKLMProductDisagreement.delta x y + BKLMProductDisagreement.delta a b := by
  open BKLMProductDisagreement in
  by_cases h₁ : |x-y| ≤ 1
  · by_cases h₂ : |a-b| ≤ 1
    · rw [delta, delta, delta, min_eq_right h₁, min_eq_right h₂]
      exact (min_le_right _ _).trans (by
        rw [show x+a-(y+b) = (x-y)+(a-b) by ring]
        exact abs_add_le _ _)
    · rw [show delta a b = 1 from min_eq_left (le_of_not_ge h₂)]
      linarith [delta_le_one (x+a) (y+b), delta_nonneg x y]
  · rw [show delta x y = 1 from min_eq_left (le_of_not_ge h₁)]
    linarith [delta_le_one (x+a) (y+b), delta_nonneg a b]

variable {U : Filter ι} {μ : ∀ i, Measure (Ω i)} [∀ i, IsFiniteMeasure (μ i)]
variable {p : ℕ → Obs Ω} {x y : Obs Ω}

theorem err_add {a b : Obs Ω} (i : ι)
    (hx : Measurable (x i)) (hy : Measurable (y i))
    (ha : Measurable (a i)) (hb : Measurable (b i)) :
    err μ (fun i z => x i z + a i z) (fun i z => y i z + b i z) i ≤
      err μ x y i + err μ a b i := by
  open BKLMProductDisagreement in
  unfold err
  rw [← integral_add (integrable_delta hx hy) (integrable_delta ha hb)]
  exact integral_mono (integrable_delta (hx.add ha) (hy.add hb))
    ((integrable_delta hx hy).add (integrable_delta ha hb)) (fun z => delta_add _ _ _ _)

theorem Approx.add (hp : ∀ n i, Measurable (p n i)) (hx : ∀ i, Measurable (x i))
    (hy : ∀ i, Measurable (y i)) (ax : Approx U μ p x) (ay : Approx U μ p y) :
    Approx U μ p (fun i z => x i z + y i z) := by
  intro ε hε
  obtain ⟨e, he⟩ := ax (ε/2) (by positivity)
  obtain ⟨f, hf⟩ := ay (ε/2) (by positivity)
  refine ⟨.add e f, ?_⟩
  filter_upwards [he, hf] with i hi hj
  have h := err_add (μ := μ) i (hx i) (e.measurable_read hp i) (hy i) (f.measurable_read hp i)
  change err μ (fun i z => x i z + y i z)
    (fun i z => read p e i z + read p f i z) i < ε
  linarith

theorem Approx.mul (hp : ∀ n i, Measurable (p n i)) (hx : ∀ i, Measurable (x i))
    (hy : ∀ i, Measurable (y i))
    (hx₂ : ∀ i, Integrable (fun z => x i z ^ 2) (μ i))
    (hy₂ : ∀ i, Integrable (fun z => y i z ^ 2) (μ i))
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ᶠ i in U, (∫ z, x i z ^ 2 ∂μ i) + (∫ z, y i z ^ 2 ∂μ i) ≤ C)
    (ax : Approx U μ p x) (ay : Approx U μ p y) :
    Approx U μ p (fun i z => x i z * y i z) := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 + 2*C/ε)
  let R : ℝ := N
  have hR : 1 < R := by
    change 1 + 2*C/ε < R at hN
    linarith [div_nonneg (show 0 ≤ 2*C by positivity) hε.le]
  have htail : C / R^2 < ε/2 := by
    rw [div_lt_iff₀ (by positivity : 0 < R^2)]
    have hh : 2*C/ε < R := by
      change 1 + 2*C/ε < R at hN
      linarith
    have hh := (div_lt_iff₀ hε).mp hh
    have hsq : R ≤ R^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hR.le) (show 0 ≤ R by linarith)]
    nlinarith [mul_le_mul_of_nonneg_right hsq hε.le]
  have hR' : 0 < R := by linarith
  let η : ℝ := ε / (4*(R+1))
  have hη : 0 < η := by positivity
  have hη' : (R+1)*(η+η) = ε/2 := by
    dsimp [η]
    field_simp
    ring
  obtain ⟨e, he⟩ := ax η hη
  obtain ⟨f, hf⟩ := ay η hη
  refine ⟨.mul e f, ?_⟩
  filter_upwards [he, hf, hbound] with i hi hj hb
  have h := BKLMProductDisagreement.product_integral hR' (hx i) (hy i)
    (e.measurable_read hp i) (f.measurable_read hp i) (hx₂ i) (hy₂ i)
  change err μ (fun i z => x i z * y i z)
    (fun i z => read p e i z * read p f i z) i < ε
  change (∫ z, BKLMProductDisagreement.delta (x i z * y i z)
    (read p e i z * read p f i z) ∂μ i) < ε
  have hb' := div_le_div_of_nonneg_right hb (show 0 ≤ R^2 by positivity)
  have hm := mul_lt_mul_of_pos_left (add_lt_add hi hj) (show 0 < R+1 by positivity)
  rw [add_div] at hb'
  dsimp only [err] at hm
  linarith

omit [∀ i, IsFiniteMeasure (μ i)] in
/-- Assemble a single family on the same filter, using independently solved
countably many lower-grade children at each grade. -/
theorem graded_family {α : Type*} (grade : α → ℕ)
    (value : α → Obs Ω) (primitive : Obs Ω → Prop)
    (residual : α → Obs Ω) (hr : ∀ a, primitive (residual a))
    (child : α → ℕ → Option α)
    (hchild : ∀ a j b, child a j = some b → grade b < grade a)
    (step : ∀ a (p : ℕ → Obs Ω), (∀ n, primitive (p n)) →
      Approx U μ p (residual a) →
      (∀ j b, child a j = some b → Approx U μ p (value b)) →
      Approx U μ p (value a)) :
    ∀ a, ∃ p : ℕ → Obs Ω, (∀ n, primitive (p n)) ∧ Approx U μ p (value a) := by
  classical
  intro a
  suffices H : ∀ k a, grade a = k →
      ∃ p : ℕ → Obs Ω, (∀ n, primitive (p n)) ∧ Approx U μ p (value a) from
    H (grade a) a rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro a ha
    have hc (j : ℕ) : ∃ q : ℕ → Obs Ω, (∀ n, primitive (q n)) ∧
        ∀ b, child a j = some b → Approx U μ q (value b) := by
      cases hj : child a j with
      | none => exact ⟨fun _ => residual a, fun _ => hr a, by simp⟩
      | some b =>
        obtain ⟨q, hq, hb⟩ := ih (grade b) (ha ▸ hchild a j b hj) b rfl
        exact ⟨q, hq, by intro b' h; cases h; exact hb⟩
    choose q hq hqa using hc
    let p : ℕ → Obs Ω
      | 0 => residual a
      | n+1 => q n.unpair.1 n.unpair.2
    have hp : ∀ n, primitive (p n) := by
      intro n
      cases n with
      | zero => exact hr a
      | succ n => exact hq _ _
    refine ⟨p, hp, step a p hp (Approx.coordinate 0) ?_⟩
    intro j b hb
    apply (hqa j b hb).rename (fun n => Nat.pair j n + 1)
    intro n
    simp [p]

omit [∀ i, IsFiniteMeasure (μ i)] in
theorem graded_observations {α : Type*} (value : α → Obs Ω) (primitive : Obs Ω → Prop)
    (h : ∀ a, ∃ p : ℕ → Obs Ω, (∀ n, primitive (p n)) ∧ Approx U μ p (value a))
    (observed : ℕ → α) :
    ∃ p : ℕ → Obs Ω, (∀ n, primitive (p n)) ∧
      ∀ j, Approx U μ p (value (observed j)) := by
  choose p hp hpa using fun j => h (observed j)
  obtain ⟨q, hq, hqA⟩ := merge p _ hpa
  exact ⟨q, fun n => hq n ▸ hp _ _, hqA⟩

end
#print axioms Expr.continuous_eval
#print axioms merge
#print axioms Approx.add
#print axioms Approx.mul
#print axioms graded_family
#print axioms graded_observations
end BKLMCountableExpression
