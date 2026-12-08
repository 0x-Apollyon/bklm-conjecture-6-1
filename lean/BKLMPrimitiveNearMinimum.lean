module

public import BKLMVariationalApprox

@[expose] public section


open Filter
open scoped Topology InnerProductSpace
noncomputable section
namespace BKLMPrimitiveNearMinimum

theorem square_bound (m e b : ℝ)
    (h : m ≤ e - 2*b*b + b^2) : b^2 ≤ e-m := by linarith

/-- A uniformly unit split witness is enough to control the limiting
pairing with a nearly optimal residual. All perturbation coefficients
are fixed reals along the original filter. -/
theorem limiting_split_pairing {I : Type*} {L : Filter I} [L.NeBot]
    {E : I → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    (r w : ∀ i, E i) (m e b : ℝ)
    (hE : Tendsto (fun i => ‖r i‖^2) L (𝓝 e))
    (hB : Tendsto (fun i => ⟪r i,w i⟫_ℝ) L (𝓝 b))
    (hW : ∀ᶠ i in L, ‖w i‖ ≤ 1)
    (hmin : ∀ t : ℝ, ∃ l : ℝ, m ≤ l ∧
      Tendsto (fun i => ‖r i - t • w i‖^2) L (𝓝 l)) :
    b^2 ≤ e-m := by
  obtain ⟨l,hl,hlim⟩ := hmin b
  have htest : Tendsto (fun i => ‖r i‖^2 - 2*b*⟪r i,w i⟫_ℝ + b^2) L
      (𝓝 (e-2*b*b+b^2)) :=
    (hE.sub (tendsto_const_nhds.mul hB)).add tendsto_const_nhds
  have hv : (fun i => ‖r i - b • w i‖^2) ≤ᶠ[L]
      (fun i => ‖r i‖^2 - 2*b*⟪r i,w i⟫_ℝ + b^2) := by
    filter_upwards [hW] with i hi
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right]
    have h := pow_le_pow_left₀ (norm_nonneg _) hi 2
    nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg b)]
  have hle := le_of_tendsto_of_tendsto hlim htest hv
  exact square_bound m e b (hl.trans hle)

#print axioms limiting_split_pairing
end BKLMPrimitiveNearMinimum
