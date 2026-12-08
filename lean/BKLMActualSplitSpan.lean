module

public import BKLMSymmetricSplitLimit
public import BKLMPrimitiveDiagonalResidual

@[expose] public section


open Filter
open scoped Topology RealInnerProductSpace
noncomputable section
namespace BKLMActualSplitSpan

open BKLMSymmetricSplitWitness BKLMSymmetricSplitProjection
variable {I : Type*} {ι : I → Type*} [∀ i, Fintype (ι i)]
local notation "W" => fun (i : I) (n : ℕ) => Fin n → ι i
local notation "H" => fun (i : I) (n : ℕ) => EuclideanSpace ℝ (W i n)
abbrev TensorSeq (k : ℕ) := (i : I) → H i k

def castH {a b : ℕ} (h : a = b) {i : I} (x : H i a) : H i b := h ▸ x

theorem castH_norm {a b : ℕ} (h : a = b) {i : I} (x : H i a) : ‖castH h x‖ = ‖x‖ := by
  subst b
  rfl

omit [∀ i, Fintype (ι i)] in
theorem castH_sub_smul {a b : ℕ} (h : a = b) {i : I} (x : H i a) (y : H i b) (t : ℝ) :
    castH h x - t • y = castH h (x-t • castH h.symm y) := by
  subst b
  rfl

omit [∀ i, Fintype (ι i)] in
theorem castH_symm_castH {a b : ℕ} (h : a = b) {i : I} (x : H i a) :
    castH h.symm (castH h x) = x := by
  subst b
  rfl

omit [∀ i, Fintype (ι i)] in
theorem castH_sym {a b : ℕ} (h : a = b) {i : I} (x : H i a) (hx : Sym x.ofLp) :
    Sym (castH h x).ofLp := by
  subst b
  exact hx

def SplitGenerator (k : ℕ) (A : TensorSeq (ι := ι) k) : Prop :=
  ∃ a r : ℕ, 0 < a ∧ 0 < r ∧ ∃ h : a+r=k,
    ∃ (v : ∀ i : I, W i a → ℝ) (u : ∀ i : I, W i r → ℝ),
      (∀ i, Sym (v i) ∧ Sym (u i) ∧ normSq (v i) ≤ 1 ∧ normSq (u i) ≤ 1) ∧
      ∀ i, A i = castH h (symOuter (v i) (u i))

def splitSpan (k : ℕ) : Submodule ℝ (TensorSeq (ι := ι) k) := Submodule.span ℝ (Set.ofPred (SplitGenerator k))

/-- Membership gives a fixed finite list of actual split sequences
and coefficients, with no dependence of the coefficients on the seed index. -/
theorem splitSpan_finite {k : ℕ} (P : splitSpan (I := I) (ι := ι) k) :
    ∃ c : {A : TensorSeq (ι := ι) k // SplitGenerator k A} →₀ ℝ,
      ∀ i, P.val i = ∑ A ∈ c.support, c A • A.val i := by
  let G := {A : TensorSeq (ι := ι) k // SplitGenerator k A}
  have h : P.val ∈ Submodule.span ℝ (Set.range (fun A : G => A.val)) := by
    have hs : Set.range (fun A : G => A.val) = Set.ofPred (SplitGenerator k) := by
      ext a
      constructor
      · rintro ⟨b,rfl⟩
        exact b.property
      · intro ha
        exact ⟨⟨a,ha⟩,rfl⟩
    rw [hs]
    exact P.property
  obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h
  refine ⟨c,fun i => ?_⟩
  simpa only [Finsupp.sum,Finset.sum_apply,Pi.smul_apply] using (congrFun hc i).symm

def bounded (k : ℕ) : Submodule ℝ (TensorSeq (ι := ι) k) where
  carrier := {A | ∃ C : ℝ, ∀ i, ‖A i‖ ≤ C}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro A B ⟨C,hC⟩ ⟨D,hD⟩
    exact ⟨C+D, fun i => (norm_add_le (A i) (B i)).trans (add_le_add (hC i) (hD i))⟩
  smul_mem' := by
    rintro c A ⟨C,hC⟩
    refine ⟨‖c‖*C,fun i => ?_⟩
    change ‖c • A i‖ ≤ _
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hC i) (norm_nonneg c)

theorem splitSpan_bounded (k : ℕ) : (splitSpan (I := I) (ι := ι) k) ≤ bounded k := by
  apply Submodule.span_le.mpr
  rintro A ⟨a,r,_,_,h,v,u,hvu,hA⟩
  refine ⟨1,fun i => ?_⟩
  rw [hA i,castH_norm]
  exact symOuter_norm_le (v i) (u i) (hvu i).2.2.1 (hvu i).2.2.2

def symmetric (k : ℕ) : Submodule ℝ (TensorSeq (ι := ι) k) where
  carrier := {A | ∀ i, Sym (A i).ofLp}
  zero_mem' := by intro i x p; rfl
  add_mem' := by
    intro A B hA hB i x p
    change (A i).ofLp (x ∘ p) + (B i).ofLp (x ∘ p) = (A i).ofLp x + (B i).ofLp x
    rw [hA i x p,hB i x p]
  smul_mem' := by
    intro c A hA i x p
    change c*(A i).ofLp (x ∘ p) = c*(A i).ofLp x
    rw [hA i x p]

theorem splitSpan_symmetric (k : ℕ) : (splitSpan (I := I) (ι := ι) k) ≤ symmetric k := by
  apply Submodule.span_le.mpr
  rintro A ⟨a,r,_,_,h,v,u,_,hA⟩ i
  rw [hA i]
  exact castH_sym h _ (symAverage_sym _)

theorem exists_energy_limit (U : Ultrafilter I) (k : ℕ) (f P : TensorSeq (ι := ι) k)
    (hf : f ∈ bounded k) (hP : P ∈ bounded k) :
    ∃ l : ℝ, Tendsto (fun i => BKLMVariationalApprox.loss (f i) (P i))
      (U : Filter I) (𝓝 l) := by
  rcases hf with ⟨B,hB⟩
  rcases hP with ⟨C,hC⟩
  let E (i : I) := BKLMVariationalApprox.loss (f i) (P i)
  have he (i : I) : E i ∈ Set.Icc (0 : ℝ) ((B+C)^2) := by
    refine ⟨sq_nonneg _,?_⟩
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add (hB i) (hC i))) 2
  have hlarge : ∀ᶠ y in (U.map E : Filter ℝ), y ∈ Set.Icc 0 ((B+C)^2) := by
    change ∀ᶠ i in (U : Filter I), E i ∈ Set.Icc 0 ((B+C)^2)
    exact Eventually.of_forall he
  obtain ⟨l,_,hl⟩ := isCompact_Icc.ultrafilter_le_nhds' (U.map E) hlarge
  exact ⟨l,hl⟩

def energy (U : Ultrafilter I) (k : ℕ) (f : TensorSeq (ι := ι) k) (hf : f ∈ bounded k)
    (P : splitSpan (ι := ι) k) : ℝ :=
  Classical.choose (exists_energy_limit U k f P.val hf (splitSpan_bounded k P.property))

theorem energy_limit (U : Ultrafilter I) (k : ℕ) (f : TensorSeq (ι := ι) k) (hf : f ∈ bounded k)
    (P : splitSpan (ι := ι) k) :
    Tendsto (fun i => BKLMVariationalApprox.loss (f i) (P.val i))
      (U : Filter I) (𝓝 (energy U k f hf P)) :=
  Classical.choose_spec (exists_energy_limit U k f P.val hf (splitSpan_bounded k P.property))

theorem energy_nonneg (U : Ultrafilter I) (k : ℕ) (f : TensorSeq (ι := ι) k) (hf : f ∈ bounded k)
    (P : splitSpan (ι := ι) k) : 0 ≤ energy U k f hf P := by
  exact ge_of_tendsto (energy_limit U k f hf P) (Eventually.of_forall fun _ => sq_nonneg _)

def FlatGood {i : I} (k : ℕ) (A : H i k) (κ : ℝ) : Prop :=
  ∀ a : Fin (k+1), ∀ (_ha : 0 < a.val) (_hr : 0 < k-a.val),
    BKLMGradientProperFlattening.operatorBound a.val (k-a.val)
      (castH (Nat.add_sub_of_le (show a.val ≤ k by omega)).symm A).ofLp κ

theorem eventual_flatGood (U : Ultrafilter I) (k : ℕ) (f : TensorSeq (ι := ι) k) (hf : f ∈ bounded k)
    (hfs : f ∈ symmetric k) (P : splitSpan (ι := ι) k) (κ : ℝ) (hκ : 0 < κ)
    (hgap : energy U k f hf P - sInf (Set.range (energy U k f hf)) < κ^2) :
    ∀ᶠ i in (U : Filter I), FlatGood k (f i - P.val i) κ := by
  have hb : BddBelow (Set.range (energy U k f hf)) := ⟨0, by
    rintro l ⟨Q,rfl⟩
    exact energy_nonneg U k f hf Q⟩
  apply eventually_all.2
  intro a
  by_cases hp : 0 < a.val ∧ 0 < k-a.val
  swap
  · exact Eventually.of_forall fun _ ha hr => (hp ⟨ha,hr⟩).elim
  let r := k-a.val
  have h : a.val+r=k := Nat.add_sub_of_le (show a.val ≤ k by omega)
  let R (i : I) := castH h.symm (f i - P.val i)
  have hR (i : I) : Sym (R i).ofLp := by
    apply castH_sym
    exact (symmetric k).sub_mem hfs (splitSpan_symmetric k P.property) i
  have hE : Tendsto (fun i => ‖R i‖^2) (U : Filter I) (𝓝 (energy U k f hf P)) := by
    simpa only [R,castH_norm,BKLMVariationalApprox.loss] using energy_limit U k f hf P
  have hmin (v : ∀ i : I, W i a.val → ℝ) (u : ∀ i : I, W i r → ℝ)
      (hvu : ∀ i, Sym (v i) ∧ Sym (u i) ∧ normSq (v i) ≤ 1 ∧ normSq (u i) ≤ 1) :
      ∃ l, sInf (Set.range (energy U k f hf)) ≤ l ∧
        Tendsto (fun i => ‖R i - κ • symOuter (v i) (u i)‖^2) (U : Filter I) (𝓝 l) := by
    let Z (i : I) := castH h (symOuter (v i) (u i))
    have hZ : Z ∈ splitSpan k := Submodule.subset_span ⟨a.val,r,hp.1,hp.2,h,v,u,hvu,fun _ => rfl⟩
    let Q : splitSpan k := ⟨P.val + κ • Z,(splitSpan k).add_mem P.property
      ((splitSpan k).smul_mem κ hZ)⟩
    refine ⟨energy U k f hf Q, csInf_le hb ⟨Q,rfl⟩,?_⟩
    convert energy_limit U k f hf Q using 1
    funext i
    change ‖castH h.symm (f i - P.val i) - κ • symOuter (v i) (u i)‖^2 =
      ‖f i - (P.val i + κ • Z i)‖^2
    rw [castH_sub_smul,castH_norm]
    congr 2
    simp only [Z]
    abel
  have hh := BKLMSymmetricSplitLimit.eventual_bound_of_minimal U R hR _ _ κ hκ hgap hE hmin
  exact hh.mono fun _ hs _ _ => hs

theorem FlatGood.mono {i : I} {k : ℕ} {A : H i k} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hA : FlatGood k A a) : FlatGood k A b := by
  intro j hj hr u
  exact (hA j hj hr u).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ ha hab 2) (Finset.sum_nonneg fun _ _ => sq_nonneg _))

section Sequence
variable {ω : ℕ → Type*} [∀ i, Fintype (ω i)]

/-- Actual graded primitive decomposition on the original ultrafilter:
the residual has all proper operator bounds tending to zero and the
difference is approximated by fixed finite split combinations. -/
theorem exists_primitive_residual (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (k : ℕ) (f : ∀ i, EuclideanSpace ℝ (Fin k → ω i))
    (hf : f ∈ bounded k) (hfs : f ∈ symmetric k) :
    ∃ R : ∀ i, EuclideanSpace ℝ (Fin k → ω i),
      R ∈ bounded k ∧ R ∈ symmetric k ∧
      (∀ ε > (0 : ℝ), ∀ᶠ i in (U : Filter ℕ), FlatGood k (R i) ε) ∧
      (∀ ε > (0 : ℝ), ∃ P : splitSpan (ι := ω) k,
        ∀ᶠ i in (U : Filter ℕ), ‖(f i - R i) - P.val i‖ < ε) := by
  classical
  let cost := energy U k f hf
  let m := sInf (Set.range cost)
  have hb : BddBelow (Set.range cost) := ⟨0, by
    rintro l ⟨Q,rfl⟩
    exact energy_nonneg U k f hf Q⟩
  obtain ⟨P,hP⟩ := BKLMVariationalApprox.exists_countable_label_selection cost hb
  let e (j : ℕ) := cost (P j)
  let tol := BKLMVariationalApprox.tol
  let κ (j : ℕ) := 2*Real.sqrt (tol j)
  have htol (j : ℕ) : 0 < tol j := one_div_pos.mpr (by positivity)
  have hκp (j : ℕ) : 0 < κ j :=
    mul_pos (by norm_num) (Real.sqrt_pos.2 (htol j))
  have hκt : Tendsto κ atTop (𝓝 0) := by
    have hS := (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp
      BKLMVariationalApprox.tendsto_tol
    have ht := hS.const_mul (2 : ℝ)
    simpa only [κ,Function.comp_apply,Real.sqrt_zero,mul_zero] using ht
  have hg (j : ℕ) : e j - m < (κ j)^2 := by
    have ht := (hP j).2
    change e j < m + tol j at ht
    have h4 : (κ j)^2 = 4*tol j := by
      dsimp [κ]
      rw [mul_pow,Real.sq_sqrt (htol j).le]
      ring
    rw [h4]
    linarith [htol j]
  have he : Tendsto e atTop (𝓝 m) := by
    have hc : Tendsto (fun _ : ℕ => m) atTop (𝓝 m) := tendsto_const_nhds
    have hh := hc.add BKLMVariationalApprox.tendsto_tol
    have hh' : Tendsto (fun j => m+tol j) atTop (𝓝 m) := by simp only [add_zero] at hh; exact hh
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh'
      (fun j => (hP j).1) (fun j => (hP j).2.le)
  let F (j i : ℕ) := FlatGood k (f i - (P j).val i) (κ j)
  have hF (j : ℕ) : ∀ᶠ i in (U : Filter ℕ), F j i :=
    eventual_flatGood U k f hf hfs (P j) (κ j) (hκp j) (hg j)
  have hE (j : ℕ) := energy_limit U k f hf (P j)
  have hmid (j l : ℕ) : ∃ d, m ≤ d ∧
    Tendsto (fun i => BKLMVariationalApprox.loss (f i)
      (BKLMVariationalApprox.midpoint ((P j).val i) ((P l).val i))) (U : Filter ℕ) (𝓝 d) := by
    let Q : splitSpan (ι := ω) k := (1/2 : ℝ) • (P j + P l)
    exact ⟨cost Q,csInf_le hb ⟨Q,rfl⟩,energy_limit U k f hf Q⟩
  obtain ⟨d,hd,hfd,hclose⟩ := BKLMPrimitiveDiagonalResidual.chosen_residual
    (U : Filter ℕ) hU f (fun j => (P j).val) F hF e m hE he hmid
  let R₀ i := f i - (P (d i)).val i
  have hsym (i : ℕ) : Sym (R₀ i).ofLp :=
    (symmetric k).sub_mem hfs (splitSpan_symmetric k (P (d i)).property) i
  obtain ⟨j,hj⟩ := hclose 1 (by norm_num)
  have hcl := hj j le_rfl
  have hrow : (fun i => f i - (P j).val i) ∈ bounded k :=
    (bounded k).sub_mem hf (splitSpan_bounded k (P j).property)
  obtain ⟨B,hB⟩ := hrow
  let R (i : ℕ) := if ‖R₀ i‖ ≤ B+1 then R₀ i else (0 : EuclideanSpace ℝ (Fin k → ω i))
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hRb : R ∈ bounded k := by
    refine ⟨B+1,fun i => ?_⟩
    by_cases hi : ‖R₀ i‖ ≤ B+1
    · simpa only [R,if_pos hi] using hi
    · simp [R,hi,show 0 ≤ B+1 by positivity]
  have hRs : R ∈ symmetric k := by
    intro i
    by_cases hi : ‖R₀ i‖ ≤ B+1
    · simpa only [R,if_pos hi] using hsym i
    · simp only [R,if_neg hi]
      intro x p
      rfl
  have hReq : ∀ᶠ i in (U : Filter ℕ), R i = R₀ i := by
    filter_upwards [hcl] with i hi
    have hId : R₀ i = (R₀ i - (f i - (P j).val i)) + (f i - (P j).val i) := by abel
    have hh := norm_add_le (R₀ i - (f i - (P j).val i)) (f i - (P j).val i)
    rw [← hId] at hh
    exact if_pos (hh.trans (by linarith [hB i,hi]))
  refine ⟨R,hRb,hRs,?_,?_⟩
  · intro ε hε
    have hkd : Tendsto (fun i => κ (d i)) (U : Filter ℕ) (𝓝 0) := hκt.comp hd
    filter_upwards [hfd,hReq,hkd.eventually (gt_mem_nhds hε)] with i hi he hr
    rw [he]
    exact FlatGood.mono (hκp _).le hr.le hi
  · intro ε hε
    obtain ⟨l,hl⟩ := hclose ε hε
    refine ⟨P l,?_⟩
    filter_upwards [hReq,hl l le_rfl] with i hi ht
    rw [hi]
    change ‖(f i - (f i - (P (d i)).val i)) - (P l).val i‖ < ε
    have eq : (f i - (f i - (P (d i)).val i)) - (P l).val i =
        -((f i - (P (d i)).val i) - (f i - (P l).val i)) := by abel
    rw [eq, norm_neg]
    exact ht

#print axioms exists_primitive_residual
end Sequence

#print axioms splitSpan_finite
#print axioms splitSpan_bounded
#print axioms splitSpan_symmetric
#print axioms eventual_flatGood
end BKLMActualSplitSpan
