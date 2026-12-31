# Lean formalisation

Lean 4.37.1 with Mathlib v4.37.1 (commit 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf).

## Building

    lake update
    lake exe cache get     # optional: downloads prebuilt Mathlib
    lake build

Without the cache, Mathlib is compiled from source, which takes much longer.
The build prints the axioms used by the final theorems: `propext`,
`Classical.choice`, `Quot.sound`. There is no `sorry`, `native_decide` or added axiom.

## What is verified

Names are in `DegreeBound/Main.lean` unless stated; `n = m + 1`.

| Lean name | Statement | Paper |
|---|---|---|
| `main_theorem` | 2^n \|D\| <= sum_F C(n,k_F) <= f C(n, floor(n/2)) | Theorem 1, in facet form |
| `corollary` | 0 <= s_n <= 2^-n C(n, floor(n/2)), which is asymptotic to sqrt(2/(pi n)); s_n -> 0 | Corollary 2 |
| `polyDegree_indep` (`Polytope.lean`) | D does not depend on the generic direction u | Section 1 |
| `sum_faceSum` (`Bound.lean`) | sum of the face sums S_A = 2^n D | Lemma 4 |
| `cancellation_polynomial` | the cancellation identity at generic points | Lemma 5 |
| `abs_faceSum_le` (`Bound.lean`) | \|S_A\| <= number of facets through A with \|I_A(F)\| = m | Lemma 6 |

Checks on the definitions: `polyDegree_self` (for y = x the degree is 1),
`instances_exist` (the hypotheses can be met for all n >= 2, V >= n+1),
`is_vertex` (each listed point is a vertex), `maxFacets_pos` (M(n,V) > 0).

## Definitions to read before relying on it

* `IsSimplicialPolytope x` (`Polytope.lean`, `Limit.lean`): V points in R^n with 0 in the
  interior of their convex hull; the points on each supporting hyperplane {z.v = 1} are
  linearly independent; every point lies on a facet.
* `facets x`: sets of exactly n points cut out by such a hyperplane.
* `polyDegree x y u`: the sum, over facets F with u in the open cone of y_F, of
  sign det(x_F) * sign det(y_F). This is formula (1) of the paper, taken as the
  definition of D.
* `(lower x c F).card`: k_F, the number of neighbours of F whose polar vertex is lower.
* `maxFacets` is M(n,V), `maxDegree` the largest |D|, `share m` is s_n.

## Not in Lean

That formula (1) is the topological degree of the map; the h-vector form of Theorem 1;
the bound (2); the corollary for fewnomial maps; the consequence for linear
complementarity; the translation of P to contain the origin.

## Differences from the written proof

The independence of u is proved by crossing walls along a segment. The cancellation
identity is proved at a generic point by restricting to a line. The final count uses a
bijection in place of the binomial identity.
