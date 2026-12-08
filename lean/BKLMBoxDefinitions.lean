module

public import BKLMPaddedMidpointSpectrum

@[expose] public section


open MeasureTheory
open scoped BigOperators ComplexConjugate
noncomputable section
namespace BKLMBoxDefinitions
open BKLMHermiteTensor BKLMHermiteKernelMatrix
variable {ι : Type*} [Fintype ι]
local notation "X" => (ι → ℝ)

def midpointScale : ℝ := Real.sqrt (1/2 : ℝ)

theorem midpointScale_sq : midpointScale * midpointScale + midpointScale * midpointScale = 1 := by
  unfold midpointScale
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 1/2 by norm_num)]

def boxValue (f : X → ℂ) : ℝ :=
  (BKLMRectangleContinuity.value (law ι) (law ι)
    (fun p => f (midpoint midpointScale p.1 p.2))
    (fun p => conj (f (midpoint midpointScale p.1 p.2)))
    (fun p => conj (f (midpoint midpointScale p.1 p.2)))
    (fun p => f (midpoint midpointScale p.1 p.2))).re

end BKLMBoxDefinitions
