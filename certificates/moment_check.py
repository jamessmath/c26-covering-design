import itertools
from collections import Counter

# Check the exact cubic identity and ALL valid degree <= 3 moment inequalities for b=38 vs b=39!
# For b=38:
#   N = C(38, 2) = 703
#   M1 = sum m_ij = 2080 + D2   (where D2 = sum C(d_x, 2) in {0, 1, 2, 3, 6})
#   M2 = sum C(m_ij, 2) = 2222 + E2  (where E2 = sum C(e_xy, 2) >= 0)
#   M3 = sum C(m_ij, 3) = 592 + W2   (where W2 = sum C(c_xyz - 1, 2) >= 0)

# Wait: what about m(m-2)(m-3) or m(m-3)(m-4) or (m-2)(m-3)^2 etc.?
# Let's check ALL non-negative polynomials of degree <= 3 on Z_{>=0}!
# Wait: for m in {0,1,2,3,4,5,6,7,8,9}, any polynomial P(m) = a0 + a1*m + a2*C(m,2) + a3*C(m,3) >= 0 on Z_{>=0}:
# Notice the extreme rays of {P(m) >= 0 for m in 0..9} in (a0, a1, a2, a3)!

print("=== CHECKING MOMENT INEQUALITIES FOR b=38 ===")
for name, coeffs in [
    ("m(m-3)(m-4) = 6*C3 - 8*C2 + 6*m", (0, 6, -8, 6)),
    ("m(m-2)(m-3) = 6*C3 - 4*C2 + 2*m", (0, 2, -4, 6)),
    ("(m-1)(m-2)(m-3) ... wait negative at m=0", None),
    ("m(m-3)^2 = 6*C3 - 6*C2 + 4*m", (0, 4, -6, 6)),
    ("(m-3)^2 = 2*C2 - 5*m + 9", (9, -5, 2, 0)),
    ("(m-2)(m-3) = 2*C2 - 4*m + 6", (6, -4, 2, 0)),
    ("(m-3)(m-4) = 2*C2 - 6*m + 12", (12, -6, 2, 0)),
]:
    if coeffs is None: continue
    a0, a1, a2, a3 = coeffs
    vals = [a0 + a1*m + a2*(m*(m-1)//2) + a3*(m*(m-1)*(m-2)//6) for m in range(10)]
    minv = min(vals)
    # Compute base LHS for b=38 (D2=0, E2=0, W2=0):
    base = a0*703 + a1*2080 + a2*2222 + a3*592
    print(f"{name}:")
    print(f"  vals(0..9) = {vals} (min={minv})")
    print(f"  b=38 sum = {base} + {a1}*D2 + {a2}*E2 + {a3}*W2")

# Also check what happens on our verified 39-block covers!
for fname in ["cover_26_9_3_39.txt", "cover_39_unstructured.txt"]:
    blocks = [tuple(int(x) for x in l.split()) for l in open(fname) if l.strip()]
    pt = Counter(x for b in blocks for x in b)
    pr = Counter(p for b in blocks for p in itertools.combinations(b, 2))
    tr = Counter(t for b in blocks for t in itertools.combinations(b, 3))
    D2 = sum((d-13)*(d-14)//2 for d in pt.values())
    E2 = sum((e-4)*(e-5)//2 for e in pr.values())
    W2 = sum((c-1)*(c-2)//2 for c in tr.values())
    inter = Counter(len(set(blocks[i]) & set(blocks[j])) for i in range(len(blocks)) for j in range(i+1, len(blocks)))
    s_m34 = sum(cnt * m*(m-3)*(m-4) for m, cnt in inter.items())
    print(f"\n{fname}: D2={D2}, E2={E2}, W2={W2}, sum m(m-3)(m-4)={s_m34}")
    print(f"  inter={sorted(inter.items())}")
    # Check pair excess e_xy distribution and W2 per pair!
    print(f"  tri mults={sorted(Counter(tr.values()).items())}")
