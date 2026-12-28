# From conditional covariance to sharp concentration

Read [the paper](https://doi.org/10.5281/zenodo.25672791) alongside `Vertical/Definitions.lean`. The main theorem names are in the namespace `Vertical.Geometry`. The comparison uses all three main theorems. No additional assumptions enter through a supporting result.

In `RegistryChallenge.lean` the comments above the compared theorems name all hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## The hypotheses and the ball

Take d, b ≥ 1, 0 ≤ k < d and fixed weights αᵢ ≥ 1. Use the maximum of Euclidean spatial distance and the b quantities |Δtᵢ|^(1/αᵢ). Put s = k + Σᵢ αᵢ. For a locally finite Borel measure of support diameter D > 0, possibly infinite, require growth between l R^s and U R^s with 0 < l ≤ U for 0 < R < D, and the vertical square bound M R^s with M ≥ 0 for all R > 0, at all support centers. The square integral uses dμ(q) on B(p,R) and dr/r on 0 < r < R. Its integrand is r^(-s-2) times the infimum, over affine spatial k-planes P, of the integral of dist(x,P)² against μ on B(q,r). In an open ball centered on the support with 0 < R < D, subtract the center and divide space by R, each projected coordinate by R^αᵢ and mass by R^s. Call the resulting measure σ.

With σ the normalized restriction, the cost of the probability density g is H = 1 + ∫ g log(K U g) dσ. Here K ≥ 1 depends only on the geometry. Projected entropy uses ∫ w log w against Lebesgue measure, with 0 log 0 taken as zero.

The ambient space is the product of a Euclidean space and real coordinates. Local finiteness of a Borel measure here gives the Radon setting. A positive radius is below the diameter exactly when a pair of support points has larger distance. This works for unbounded supports. The plane offset and direction in the infimum range over all affine spatial planes of the prescribed dimension. The growth and square bounds use extended nonnegative reals. The entropy, local averages and moment formulas use real integrals. `MeasurableBeta` proves measurability and the relation with the radial integral.

`source` restricts the original measure to the chosen open ball and rescales coordinates and mass. `Zoom.normalized` identifies it with the restriction of an admissible measure on the entire space. The whole measure is used in the grid argument. A density on the restricted source extends by zero outside the ball.

## Theorem 1.3

`Gaussian`, `GaussianLaw`, `HeatIntegral`, `Fisher`, `MMSE`, `Endpoint` and `Gauss` prove Lemma 2.1. The spatial derivative of the conditional mean, with the projected observation fixed, gives normalized conditional covariance. `SimplexId` and `Standardize` prove Lemma 2.2 using the second moment of the augmented determinant and the principal minors of the covariance.

`Mart` proves (3.1) on translated grids for K at least `Mart.rootFactor G`. `Local.local_comparison` proves Lemma 3.1. `WeightedPacking` proves (4.1) for the same K. `Shell`, `Tail`, `Volume`, `LargeBox` and `SmallBox` handle (4.3) through (4.5), with conditional sampling under the actual joint law. `ShellEstimate` combines the two cases. `IntegralError` integrates the resulting charges for every lower cutoff strictly between zero and one. `SmoothLimit` removes Gaussian noise. Finite cost and finite projected entropy include integrability of their defining functions. A singular projection cannot satisfy the density conclusion.

## Theorems 1.1 and 1.2

`Main`, `Limit`, `Dual` and `LpPower` turn Theorem 1.3 into the density and Borel estimates by exponential tilting and duality. The density uses Lebesgue measure on the full target.

`Stopped.ae_stops` proves almost-sure stopping. For block length N ≥ 2, `Product.patches` lifts the countable family of planes to the full product. `ProductSquare.square_bound` bounds its square cost by a geometric constant times N for N ≥ 2. `Geometry.patches.smul` preserves concentration under mass rescaling. `Flat.patches` treats the compact flat example. `Geometry.upper_obstructions` proves both upper bounds separately from the entropy argument. Each supremum in Theorem 1.2 is over a nonempty set bounded above in its stated range.

## What the checks establish

Lean 4.37.1 elaborates the proofs against Mathlib v4.37.1. `PrintAxioms.lean` reports the dependencies of the final declarations. NanoDa independently rechecks the exported terms. Comparator checks the match between the proved statements and the separate declaration file. Comparing the mathematical meaning to the paper requires reading the definitions. The challenge has three intentional proof holes. The solution imports the completed proofs and does not import the challenge.

The proof uses Mathlib for ordinary measure theory, Gaussian integration, matrix spectra, product laws and differentiation. In the martingale argument, telescoping logarithms of running maxima gives the maximal integral bound. For the final entropy limit the proof sets continuous tests to a negative constant outside the cube, subtracts a quadratic penalty and extends the bound to bounded measurable tests. The integrated deficit is proved with a uniform bound for all lower cutoffs and the same limit conclusion. No equality of best numerical constants is asserted.

The formalization uses the maximum metric throughout. It does not compare the alternate metric mentioned after Theorem 1.2. The three final theorems are in `Vertical/IntegralError.lean`.
