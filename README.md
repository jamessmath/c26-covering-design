# C(26,9,3) = 39

**James S. · v1.0.0 · Formalized in Lean 4.19.0 · Open for expert review**

[Eight-page manuscript](formalization/C26-Manuscript-v1.pdf) · [LaTeX](formalization/C26-Manuscript-v1.tex) · [Complete Lean proof](formalization/C26_Lean_Review_RC1.zip) · [Build instructions](formalization/README.md) · [Zenodo](https://doi.org/10.5281/zenodo.25433971)

Exactly 39 nine-element subsets of a 26-element set are needed to cover all 2,600 triples. Section 7 gives three base blocks whose cyclic images attain the bound.

## Why 38 blocks cannot suffice

Each point would lie in at least 13 blocks. Since 38 × 9 = 342, only four point incidences remain above the minimum of 338. At least 22 points must consequently lie in exactly 13 blocks. Their links determine projective planes of order three. Comparing the links requires at least 66 excess pair incidences across a cut that can accommodate at most 48.

## What to verify

The [formalization directory](formalization/) contains the release archive with all 34 Lean files. Extract it and inspect `C26_Lean/C26Lean/Defs.lean` and `C26_Lean/C26Lean/Theorem2.lean`. The theorem `C26.C26_9_3_eq_39` proves existence at 39 and nonexistence for every size through 38. The classification is now a theorem. The fresh release build passed 59 axiom checks. See [formalization status](FORMALIZATION_STATUS.md) for scope and reproduction.

## Earlier material

The [v0.1.0 release](https://github.com/jamessmath/c26-covering-design/releases/tag/v0.1.0) preserves the partial formalization. The top-level `lean/`, `proof/`, `certificates/`, `verify.sh` and original proof notes document that earlier approach. For the current proof use the staged script inside the [v1.0.0 archive](formalization/C26_Lean_Review_RC1.zip).

James S. used Neon for research, drafting and Lean development, and ChatGPT for checks, corrections and manuscript preparation. [MIT](LICENSE) covers original code and [CC BY 4.0](LICENSE-CC-BY-4.0) covers the manuscript. No claim of priority or peer review is made.
