# C(26,9,3) computational audit

The earlier computational audit revision preserved the original research files except for the Claim 1b correction, refreshed Claim 1b output, local links in the proof and a regenerated manifest. Original archive SHA-256 is 277b68366b65a114a9a3d507d035fb58285d97c27dd0e3fc1655d49057fd9997. Historical logs describe the earlier run. New replay outputs are in audit/. No priority or formal verification claim is made.

## Correction to Lemma 2.4

The original certify_claim1b_all.cpp combined two incompatible orders. In Case 9 it required the three 5-set masks to be numerically sorted and also the first two mod-3 signatures to be sorted. For example, masks 6496, 6560, 6692 with the extra incidence at zero-based coordinate 8 pass the intersection and residue tests. Their signatures are 165239, 156719, 738656. The only sorted mask ordering fails the signature test. This is a skipped intermediate candidate, not a covering. Case 10 similarly combined signature ordering within pairs and between pair sums with global mask ordering.

In run_3 the revised code keeps mask order only for equal sizes. In run_4 it keeps the signature order inside each pair and the sum-signature order between pairs, removing all mask ordering. Any four sets can be paired, each pair sorted by signature, then the two pairs exchanged as needed. Equal signatures, repeated sets and ties remain allowed. All 11 cases returned zero solutions after correction. See audit/change.diff.

Run from the archive directory with Python 3.10+ and GCC.

    sha256sum -c SHA256SUMS.txt
    cd certificates
    python3 audit/verify.py
    g++ -O3 -std=c++17 certify_claim1b_all.cpp -o claim
    ./claim

## Audit scope

The new Python check counts all 2,600 triples for each of the two 39-block constructions and checks the skipped candidate. The other replays use the supplied research code. The 271 orbit tasks reproduced 0, 0, 54 and 6,342 intermediate configurations in order of decreasing c. Sorting the regenerated and archived rows gave identical multisets. The separate extension checker tests those rows. It shares the generator's input assumptions and cannot detect an omitted orbit. This audit did not independently reimplement the full classification or rerun the optional unreduced search.

## Short check of the final contradiction

Assume Theorem 2. For a regular x and regular extra point p in position r, put k = e(x,p). For each regular u in A_r with e(x,u) = 0, exactly two blocks contain x,u,p. One is the base-line intersection and the other is the extra incidence at r. No other extra incidence of p lies on u's line. If e(u,p) were zero, the two lines for x and p in the link of u would meet in one or four blocks, impossible. Likewise if w is regular and k = 1 then x,w,p occur together twice, forcing e(w,p) positive.

Write s for the number of regular extra positions and h for the number of exceptional points. Use x_r and n_r as in Theorem 3. Each regular extra position requires x_r+n_r at least 2+k by the excess budget of p. Thus 3s is at most h minus the indicator of exceptional w plus s. Since h is at most four, s at least two would require equality, s=2, h=4, w regular and k=1 at both positions. The additional positive contribution from w then contradicts equality. Therefore s is at most one. Regular points need at least 3(26-h) excess across the cut, while exceptional points supply at most 4h+32. Even at h=4 this requires 66 from a budget of 48.
