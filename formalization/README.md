# The triple covering number C(26,9,3)

James S. · v1.0.0 · 19 December 2026

[Manuscript](C26-Manuscript-v1.pdf) · [LaTeX](C26-Manuscript-v1.tex) · [Lean source and certificates](C26_Lean_Review_RC1.zip)

The formalization proves that 39 blocks suffice and that every family of at most 38 blocks misses a triple. The main theorem `C26.C26_9_3_eq_39` in `C26Lean/Theorem2.lean` now has no hypotheses. It uses the proof of `C26.link13_classification` in that file. The older Python and C++ computations are retained in the repository for comparison.

## Reproduce the proof

Use Linux with Lean 4.19.0 and Lake available. Allow at least 16 GiB of available RAM. The script serializes the twelve largest certificate files. From this directory run

```bash
sha256sum -c SHA256SUMS
unzip C26_Lean_Review_RC1.zip
cd C26_Lean
sha256sum -c SHA256_FINAL.txt
bash scripts/clean_rebuild.sh
sha256sum -c SHA256_FINAL.txt
```

The filename RC1 identifies the exact archive that passed the release check. Its internal README predates that check. The subsequent fresh extraction built all 34 modules in 1,261 seconds with zero errors or warnings and 14.48 GiB peak RSS. All 49 internal digests matched before and after the build. The 59 axiom reports matched the archived audit and used only subsets of propext, Classical.choice and Quot.sound. These checks concern the formal result. Expert review and priority are separate questions.

James S. used Neon for research, drafting and Lean development and ChatGPT for checks, corrections and manuscript preparation. Original code is under the MIT license. The manuscript is under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
