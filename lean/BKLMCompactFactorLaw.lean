module

public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.MetricSpace.ProperSpace.Real
public import Mathlib.Topology.Metrizable.Urysohn
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

@[expose] public section


open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace BKLMCompactFactorLaw

local instance : MeasurableSpace Circle := borel _
local instance : BorelSpace Circle := ⟨rfl⟩

abbrev Row (A C : Type*) := Set.Icc (0 : ℝ) 1 × (A → EReal) × (C → Circle)
abbrev Joint (A C : Type*) := Fin 3 → Row A C

variable {I A C A' C' : Type*}
local instance rowMeas : MeasurableSpace (Row A C) := borel _
local instance rowBorel : BorelSpace (Row A C) := ⟨rfl⟩
local instance jointMeas : MeasurableSpace (Joint A C) := borel _
local instance jointBorel : BorelSpace (Joint A C) := ⟨rfl⟩
variable [Countable A] [Countable C] [Countable A'] [Countable C']

def restrictRow (a : A → A') (c : C → C') (x : Row A' C') : Row A C :=
  (x.1, x.2.1 ∘ a, x.2.2 ∘ c)

def restrictJoint (a : A → A') (c : C → C') (x : Joint A' C') : Joint A C :=
  fun j => restrictRow a c (x j)

omit [Countable A] [Countable C] [Countable A'] [Countable C'] in
theorem continuous_restrictRow (a : A → A') (c : C → C') :
    Continuous (restrictRow a c) :=
  continuous_fst.prodMk
    ((continuous_pi fun i => (continuous_apply (a i)).comp (continuous_fst.comp continuous_snd)).prodMk
      (continuous_pi fun i => (continuous_apply (c i)).comp (continuous_snd.comp continuous_snd)))

omit [Countable A] [Countable C] [Countable A'] [Countable C'] in
theorem continuous_restrictJoint (a : A → A') (c : C → C') :
    Continuous (restrictJoint a c) :=
  continuous_pi fun j => (continuous_restrictRow a c).comp (continuous_apply j)

def marginal (η : ProbabilityMeasure (Joint A C)) (j : Fin 3) :
    ProbabilityMeasure (Row A C) :=
  η.map (continuous_apply j).measurable.aemeasurable

omit [Countable A] [Countable C] in
/-- Actual countable compactified features and the bounded density
coordinate share one three-role weak law. Every finite/ countable
feature restriction uses its pushforward, and equal role marginals
persist through that same joint limit. -/
theorem exists_joint_limit (U : Ultrafilter I) (η : I → ProbabilityMeasure (Joint A' C'))
    (h : ∀ i j k, marginal (η i) j = marginal (η i) k) :
    ∃ ξ : ProbabilityMeasure (Joint A' C'),
      Tendsto η (U : Filter I) (𝓝 ξ) ∧
      (∀ j k, marginal ξ j = marginal ξ k) ∧
      (∀ (a : A → A') (c : C → C'),
        Tendsto (fun i => (η i).map (continuous_restrictJoint a c).measurable.aemeasurable)
          (U : Filter I) (𝓝 (ξ.map (continuous_restrictJoint a c).measurable.aemeasurable))) := by
  obtain ⟨ξ,_,hξ⟩ := isCompact_univ.ultrafilter_le_nhds (U.map η)
    (by simp)
  have hx : Tendsto η (U : Filter I) (𝓝 ξ) := hξ
  refine ⟨ξ,hx,?_,fun a c =>
    ((ProbabilityMeasure.continuous_map (continuous_restrictJoint a c)).tendsto ξ).comp hx⟩
  intro j k
  have hc (j : Fin 3) : Continuous (fun x : Joint A' C' => x j) := continuous_apply j
  have hj := ((ProbabilityMeasure.continuous_map (hc j)).tendsto ξ).comp hx
  have hk := ((ProbabilityMeasure.continuous_map (hc k)).tendsto ξ).comp hx
  change Tendsto (fun i => marginal (η i) j) (U : Filter I) (𝓝 (marginal ξ j)) at hj
  change Tendsto (fun i => marginal (η i) k) (U : Filter I) (𝓝 (marginal ξ k)) at hk
  exact tendsto_nhds_unique (hj.congr (fun i => h i j k)) hk

#print axioms exists_joint_limit
end BKLMCompactFactorLaw
