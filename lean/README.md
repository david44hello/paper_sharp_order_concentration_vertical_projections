<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All main theorems of the paper are proved using only Lean's three standard axioms, with no external results assumed.

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda | a second proof checker, written independently, agrees with Lean | passed |
| Comparator | the proved theorems match their stated Lean declarations | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_sharp_order_concentration_vertical_projections/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 1 of the paper.

# Vertical Flatness Stops Space-Time Mass from Cramming into a Small Set of Times, at a Power Rate of Optimal Order

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_sharp_order_concentration_vertical_projections).

## What the proof covers

The proofs of all three main theorems use the stated hypotheses and no unproved theorem inputs. They use zero cited axioms and zero computer-check hypotheses.

Take d, b ≥ 1, 0 ≤ k < d and fixed weights αᵢ ≥ 1. Use the maximum of Euclidean spatial distance and the b quantities |Δtᵢ|^(1/αᵢ). Put s = k + Σᵢ αᵢ. For a locally finite Borel measure of support diameter D > 0, possibly infinite, require growth between l R^s and U R^s with 0 < l ≤ U for 0 < R < D, and the vertical square bound M R^s with M ≥ 0 for all R > 0, at all support centers. The square integral uses dμ(q) on B(p,R) and dr/r on 0 < r < R. Its integrand is r^(-s-2) times the infimum, over affine spatial k-planes P, of the integral of dist(x,P)² against μ on B(q,r). In an open ball centered on the support with 0 < R < D, subtract the center and divide space by R, each projected coordinate by R^αᵢ and mass by R^s. Call the resulting measure σ. The dimension k may be zero. All constants in the estimates may depend on d, b, k and the weights alone.

**Theorem 1.1** — `Vertical.Geometry.main`. The normalized projection has a Lebesgue density with L^(1 + c/(1 + M/l²)) norm at most C U. The mass over every Borel set F is at most C U times |F|^(c′/(1 + M/l²)). The positive constants depend only on d, b, k and the weights.

**Theorem 1.2** — `Vertical.Geometry.sharp`. Set U = A and l = 1/A. For all sufficiently large A and all M ≥ 0, the supremum of the positive concentration powers is comparable to 1/(1 + A²M). The same holds for positive gains in the density exponent when A²M is sufficiently large. For either supremum a single finite positive bound must work for every such measure and normalized ball at the given parameters and exponent. Compact examples carried by countably many vertical plane patches force both upper bounds. The comparison factors and thresholds depend only on d, b, k and the weights.

**Theorem 1.3** — `Vertical.Geometry.entropy`. For each nonnegative measurable g with ∫ g dσ = 1 and finite H = 1 + ∫ g log(K U g) dσ, the projected probability has a Lebesgue density w with w log w integrable and ∫ w log w ≤ C (1 + M/l²) H. The constants K ≥ 1 and C > 0 depend only on d, b, k and the weights.

The growth and square estimates are the hypotheses on the original measure. The probability reweighting in Theorem 1.3 has finite entropy cost. No result in the bibliography is assumed. The proofs allow compact support with limit points outside the union of patches. They determine the order of the exponents up to geometric factors. The unnumbered observation about a different but comparable parabolic metric is outside the comparison.

## How to verify

Install Lean with elan and make the pinned Mathlib dependency available. From the `lean` directory run

```sh
./scripts/check.sh
```

The script checks the frozen hashes, builds the two modules and prints the axiom dependencies of all three proofs. Comparator ends with `Your solution is okay!` on a successful comparison. The independent nanoda checks can be repeated with the toolchain's additional kernel checks using `lake comparator --paranoid`.

The comparison target repeats the definitions and has three open proofs by design. The solution imports only the proved library. The comparison checks the solution against those independent Lean statements. See the [proof guide](WHAT_TO_READ.md) and [claim map](CLAIM_MAP.tsv).

Copyright (C) Dave Goel 2026–now. All rights reserved. See the [license](../LICENSE) for this copy.
