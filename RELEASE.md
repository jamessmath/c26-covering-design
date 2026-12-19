# C(26,9,3) = 39 — A Proposed Computer-Assisted Proof

James S. · v0.1.0 · Proposed proof awaiting peer review

Can 38 nine-element subsets of a 26-element set cover every triple? This work proposes a negative answer. Two explicit 39-block coverings establish the upper bound. The proposed lower bound uses a computational classification of the links at points that occur in exactly 13 blocks.

The Lean 4.19.0 project proves the upper bound and derives the lower bound from one explicit hypothesis, `Link13Classification`. Python and C++ programs supply the external classification evidence. The classification remains outside the Lean kernel. This work awaits peer review. No claim of priority is made.

Reviewers are especially invited to check the completeness of the symmetry reductions in Lemma 2.3 and the passage to the cyclic projective plane in Lemma 2.4. The archive includes the corrected Claim 1b enumeration, independent checks of the intermediate configurations and explicit relabellings.

Run `bash verify.sh` for the short Python checks or `bash verify.sh full` for the C++ searches and clean Lean build as well. See README.md for prerequisites, attribution, licensing and AI disclosure.
