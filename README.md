# Dimension-uniform same-set counting for the Gaussian law of BKLM Conjecture 6.1

A Lean 4 / Mathlib proof of Conjecture 6.1 of A. Bhangale, S. Khot, Y. P. Liu and D. Minzer,
*A Counting Lemma for Somewhat Restricted 3-APs*, arXiv:2608.17365v1 (Section 6, Eq. (18)).

## The claim

For every `α > 0` there is `β > 0` such that for every dimension `n` and every measurable set
`D ⊆ ℂ^{2n}` with Gaussian measure at least `α`,

```
P[ (G₁,G₄) ∈ D, (G₂,G₅) ∈ D, (G₃,G₆) ∈ D ] ≥ β,
```

where, independently in each of the `n` coordinates, `(G₁, …, G₆)` is a centred **proper**
complex Gaussian with the covariance matrix `M` of Eq. (18). `β` depends only on `α`; the proof
gives no explicit value.

The source reports that dimension-dependent bounds are available and that the difficulty is a
bound valid in all dimensions. `M` is singular, and the source shows that with three *different*
functions the corresponding expectation can be `0`; the conjecture concerns the same set in all
three roles.

## Files

| File | Contents |
|---|---|
| `Challenge.lean` | The statement `BKLM61.conjecture61`, with all definitions, importing only Mathlib. Its module documentation explains how the Lean definitions encode Eq. (18). |
| `Solution.lean` | The same definitions, and the proof: `BKLMConjecture61.conjecture61` from the library, read through these definitions. |
| `lean/` | The proof library: 313 modules (about 32,000 lines). |
| `comparator.json` | Checks that `BKLM61.conjecture61` has the same statement in both files and uses only `propext`, `Classical.choice`, `Quot.sound`. |

## Fidelity to the source

* **Proper Gaussian.** The conjecture says "centred complex Gaussian random variables with the
  covariance matrix M". The Challenge uses the proper (circular) Gaussian, `E[G Gᵀ] = 0`, the
  convention of the source's Section 5.1.3 (`G = P^{1/2} Z`, `Z ∼ CN(0, I)`).
* **Covariance.** `BKLMComplexBoxMoments.triple_covariance_eq18` proves that the Lean law has,
  coordinate by coordinate, the Hermitian covariance `E[ω^{a xᵢ} ω^{-b xⱼ}]` of Eq. (18), with the
  two sectors uncorrelated. `triple_pseudo` proves the pseudo-covariance is `0`, and
  `triple_coord_centered` that it is centred. `BKLMComplexIndependent.coordinate_blocks_independent`
  proves independence across coordinates.
* **Measure of `D`.** `BKLMConjecture61.marginal_matches` proves that `properMarginal n`, in which
  `D` must have mass `α`, is the law of a single role.
* **Same set.** `f` is the indicator of a measurable set `D`, used identically in all three roles.

## Proof architecture

The decisive steps, by module:

1. **Generalisation.** `BKLMUniformHilbert.uniform_hilbert` proves the bound for every
   finite-dimensional real inner product space `E` and every linear isometry `J` with
   `x + Jx + J⁻¹x = 0`, for measurable `f : E → [0,1]` whose mean under the standard Gaussian on
   `E` (covariance `I`) is at least `α`. For independent standard Gaussians `u, v` on `E`, the
   three roles are the normalised sums `(u + v)/√2`, `(u + Jv)/√2` and `(u + J⁻¹v)/√2`
   (`BKLMRolePolynomialPhase.roleMap`). Each role is again a standard Gaussian with covariance
   `I`, the law under which the mean of `f` is measured. The theorem reduces to Euclidean spaces
   (`BKLMUniformEuclidean.uniform_recurrence`).

   The Eq. (18) law is the complex specialisation: `E = Output n` and `J` multiplies the two
   sectors by `ζ̄` and `ζ`. Each normalised role is scaled by a further factor `1/√2`, so every
   real coordinate has variance `1/2` (`E|z|² = 1` per complex coordinate). This is the variance
   used in the Challenge, where `seedLaw` gives seeds `z, w` of real-coordinate variance `1/4` and
   the roles are `z + w`, `z + rotation w` and `z + rotation⁻¹ w`.
2. **Contradiction via a limit model.** If no uniform `β` exists, there is a sequence of
   dimensions and functions with mass `≥ α` whose triple counts tend to `0`.
   `BKLMSameSetScalarAssembly.clips_toLatent` transfers the counts along an ultrafilter into a
   factored Gaussian–Haar model.
3. **Characteristic observable.** A near-minimising readout is extracted from the original bounded
   measurable functions (`BKLMCharacteristicObservable`), using a dimension-uniform Gaussian inverse
   and a finite-input least-squares perturbation. Witnesses are clipped before any weak limit.
4. **Wick grades.** Selected coordinates split into symmetric Wick grades, each with a uniform
   energy budget (`BKLMFeatureTensorBudget`). The high/low phase split preserves the cyclic
   structure (`BKLMFeaturePhaseSplit`).
5. **Scalar transfer.** Each readout is approximated by a finite cylinder, transferred into the
   common Wick/phase model, and passed to the limit through one `L²`-Cauchy sequence on the shared
   marginal (`BKLMScalarTransfer`, `BKLMScalarCylinderReadout`, `BKLMCanonicalScalarTests`). The
   mean and the same-set triple count pass to the same canonical observable.
6. **Positivity in the limit.** The canonical observable `g` takes values in `[0,1]` and can
   vanish outside its support. Its marginal mean is the limit of the original means, so it is at
   least `α > 0`, and therefore the support of `g` has positive measure
   (`integral_pos_iff_support_of_nonneg`). Recurrence for the countable Gaussian–Haar model
   (`BKLMCanonicalCountableRecurrence.countable_head_recurrence`) shows that all three roles land
   in that support simultaneously with positive probability. The product of the three evaluations
   of `g` is therefore positive on a set of positive measure, so its expectation is strictly
   positive (`BKLMCanonicalObservable.observable_recurrence`). By step 5 that expectation is the
   limit of the original triple counts, which tend to `0` by step 2: a contradiction.

## Provenance, AI involvement and review

The proof was produced mostly by AI models, with Aditya Manuja choosing the problem, directing the
work and checking that it builds. The port to Lean's module system and this packaging were also
done with AI assistance. No independent human review of the proof has been carried out. Novelty
has not been established: a full literature search and contact with the source authors are
pending.

## Building

```
lake exe cache get
lake build
```

## Licence

Apache-2.0 (see `LICENSE`).