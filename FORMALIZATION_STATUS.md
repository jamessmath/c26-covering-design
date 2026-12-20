# Formalization status for v1.0.0

The main result is unconditional. The original definition quantifies over an indexed family of 9-subsets of Fin 26. It requires coverage of every triple of distinct points. Repeated blocks are allowed, which cannot improve the minimum.

In the [archive](formalization/C26_Lean_Review_RC1.zip), `C26Lean/Theorem2.lean` proves the link classification, rules out a covering of size 38, then discharges the hypothesis in the earlier deduction.

```lean
theorem C26_9_3_eq_39 :
    Nonempty (Covering26_9_3 39) ∧ ∀ b : Nat, b ≤ 38 → ¬ Nonempty (Covering26_9_3 b)
```

The intersection-two argument in Lemma 2.3 uses 70 C2 subtree checks and one C3 certificate. Lean checks the branch coverage and checker soundness. Section 8 of the [manuscript](formalization/C26-Manuscript-v1.pdf) describes how this differs from the original external computations.

## Fresh extraction

The release candidate was rebuilt on Linux with Lean 4.19.0 in 1,261 seconds, with no warnings or errors. All 49 manifest entries matched before and after the build. All 59 audited declarations depend only on subsets of `propext`, `Classical.choice` and `Quot.sound`. The archive includes the original logs. Follow the [reproduction steps](formalization/README.md) to generate a new set of logs.

The release does not claim expert review or third-party certification.
