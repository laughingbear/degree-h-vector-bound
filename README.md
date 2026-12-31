# An h-vector bound for the degree of vertex maps of simplicial polytopes, in every dimension

Laughing Bear, independent researcher. ORCID: 0009-0000-5554-3174

Assign to the vertices of a simplicial convex n-polytope P vectors of R^n in general
position and extend linearly over each facet. The degree D of the resulting map from the
boundary of P to the sphere satisfies

    2^n |D|  <=  sum_k h_k(P) C(n,k)  <=  f C(n, floor(n/2)),

where h is the h-vector of P and f its number of facets. Hence the largest possible ratio
of |D| to the maximum number of facets tends to 0 as n grows.

* `paper/` the paper (PDF and LaTeX source)
* `lean/` a Lean 4 formalisation of the facet form of the inequality and of the limit;
  see `lean/README.md` for exactly what is and is not covered
* `companion/` a second paper: lower bounds for the largest ratio, and a criterion for
  exponential decay on even-dimensional cyclic polytopes, with the program for its finite
  sign checks. It is not formalised in Lean, and its own "Use of AI" section applies to it.

## Use of AI (first paper)

The author posed the problem and directed the investigation, which was carried out with AI
systems, and decided to put the whole problem to GPT Pro (OpenAI). The argument proved
here comes from GPT Pro's answer to a brief that the AI assistant Claude (Anthropic)
drafted at the author's request. Claude also checked the argument, formalised it in Lean
and drafted the text. No human has checked the proofs or the definitions in the Lean files.

## Licence

The code is released under the MIT licence (see `LICENSE`). The papers are released
under CC BY 4.0.
