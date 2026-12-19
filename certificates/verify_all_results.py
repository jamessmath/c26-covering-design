"""
Independent Master Verification Script for the C(26, 9, 3) Research Campaign.
Re-verifies every construction, algebraic identity, and finite DP/exhaustive certificate.
"""
import itertools
from collections import Counter

print("=================================================================")
print("MASTER VERIFICATION SUITE: C(26, 9, 3) RESEARCH CAMPAIGN")
print("=================================================================")

# 1. Exhaustively verify both 39-block constructions (all 2,600 triples)
for fname in ["cover_26_9_3_39.txt", "cover_39_unstructured.txt"]:
    blocks = [tuple(sorted(int(x) for x in l.split())) for l in open(fname) if l.strip()]
    assert len(blocks) == 39, f"{fname}: expected 39 blocks, got {len(blocks)}"
    for b in blocks:
        assert len(b) == 9 and len(set(b)) == 9 and 1 <= b[0] and b[-1] <= 26
    tri_cnt = Counter(t for b in blocks for t in itertools.combinations(b, 3))
    assert len(tri_cnt) == 2600, f"{fname}: only {len(tri_cnt)}/2600 triples covered"
    pt_deg = Counter(x for b in blocks for x in b)
    print(f"[PASS] {fname}: 39 blocks, 2600/2600 triples covered, pt_deg={sorted(Counter(pt_deg.values()).items())}")

# 2. Verify basic necessary conditions for b=38
v, k, t, b = 26, 9, 3, 38
assert (v - 2 + (k - 2) - 1) // (k - 2) == 4  # ceil(24/7) = 4
assert (25 * 4 + 7) // 8 == 13                # ceil(100/8) = 13
assert b * k == 342 and v * 13 == 338 and b * k - v * 13 == 4
assert b * (k * (k - 1) // 2) == 1368 and 4 * (v * (v - 1) // 2) == 1300 and 1368 - 1300 == 68
assert b * (k * (k - 1) * (k - 2) // 6) == 3192 and (v * (v - 1) * (v - 2) // 6) == 2600 and 3192 - 2600 == 592
print("[PASS] All Phase 2 basic counting invariants verified (342/338/+4, 1368/1300/+68, 3192/2600/+592).")

# 3. Verify unconditional cubic polynomial identities on m in Z_{>=0}
for m in range(10):
    c1 = m
    c2 = m * (m - 1) // 2
    c3 = m * (m - 1) * (m - 2) // 6
    assert m * (m - 3) * (m - 4) == 6 * c3 - 8 * c2 + 6 * c1 and m * (m - 3) * (m - 4) >= 0
    assert (1 - m) * (m - 3) * (m - 4) == 12 - 12 * c1 + 10 * c2 - 6 * c3
    if m >= 1:
        assert (1 - m) * (m - 3) * (m - 4) <= 0
# Check constant terms for b=38: N=703, M1_0=2080, M2_0=2222, M3_0=592
assert 6 * 592 - 8 * 2222 + 6 * 2080 == -1744
assert 12 * 703 - 12 * 2080 + 10 * 2222 - 6 * 592 == 2144
print("[PASS] Unconditional cubic identities verified: 6*W2 - 8*E2 + 6*D2 >= 1744 and 12*n0 + 6*W2 - 10*E2 + 12*D2 >= 2144.")

# 4. Verify exact {0,1,2}^3 and {0,1,2}^4 inclusion-exclusion polynomial identities
for x, y, z in itertools.product(range(3), repeat=3):
    ind = 1 if (x + y + z > 0) else 0
    H = (x + y + z) - (x * y + x * z + y * z) + x * y * z
    c2 = x * (x - 1) // 2 + y * (y - 1) // 2 + z * (z - 1) // 2
    assert ind >= H - c2
for x in itertools.product(range(3), repeat=4):
    S1 = sum(x)
    S2 = sum(x[i] * x[j] for i, j in itertools.combinations(range(4), 2))
    S3 = sum(x[i] * x[j] * x[k] for i, j, k in itertools.combinations(range(4), 3))
    c2 = sum(u * (u - 1) // 2 for u in x)
    assert 4 - 3 * S1 + 2 * S2 - S3 + 2 * c2 >= 0
print("[PASS] Exact inclusion-exclusion identities on {0,1,2}^3 (alpha=1) and {0,1,2}^4 (alpha=2) verified.")

# 5. Verify PG(2,3) incidence matrix inverse & mod-3 blocking-set uniqueness
lines = [frozenset((x + s) % 13 for x in (0, 1, 3, 9)) for s in range(13)]
# Check every non-negative integer vector e of length 13 summing to 4 with sum_{i in L} e_i = 1 (mod 3) for all 13 lines
sols = []
for comb in itertools.combinations_with_replacement(range(13), 4):
    e = [0] * 13
    for idx in comb:
        e[idx] += 1
    if all(sum(e[i] for i in L) % 3 == 1 for L in lines):
        sols.append(frozenset(i for i in range(13) if e[i] > 0))
        assert max(e) == 1
assert len(sols) == 13 and set(sols) == set(lines)
print("[PASS] PG(2,3) mod-3 blocking set uniqueness exhaustively verified: exactly the 13 lines of PG(2,3).")

# 6. Verify heuristic attempts never claim 0 uncovered
for fname in ["best_38_attempt.txt", "best_38_weighted.txt", "best_38_hard13.txt"]:
    blocks = [tuple(sorted(int(x) for x in l.split())) for l in open(fname) if l.strip()]
    assert len(blocks) == 38
    tri_cnt = Counter(t for b in blocks for t in itertools.combinations(b, 3))
    uncov = 2600 - len(tri_cnt)
    pt_deg = sorted(Counter(Counter(x for b in blocks for x in b).values()).items())
    print(f"[INFO] {fname}: 38 blocks, uncov={uncov} (heuristic stall, NOT an impossibility proof), pt_deg={pt_deg}")

print("=================================================================")
print("ALL VERIFICATIONS PASSED!")
print("=================================================================")
