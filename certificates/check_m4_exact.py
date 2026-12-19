import itertools

# Check the 3 remaining m=4 cases of tau(H) <= 3 for (25, 8, 2) on 13 blocks!
# Recall: T = {1, 2, 3} misses m=4 points M (each of size 5 in U = {4..13}, total 20 incidences in U).
# All 21 other points hit T and have size EXACTLY 4 (because all 4 excess incidences are used by M!).
# Let's check the EXACT degree sums in U of each type!
# - Type 1, 2, 3: each has size 3 in U!
# - Type 12, 13, 23: each has size 2 in U!
# - Type 123: each has size 1 in U!
# Total incidences in U of types 1..123 = 3*(a1+a2+a3) + 2*(b12+b13+b23) + 1*c = 60.
# WAIT A SECOND!
# In check_m4.py, we did NOT constrain the TOTAL sum of x_t(u) over u in U for EACH type t!!
# Let's check:
#   sum_{u in U} x_1(u) = 3 * a1
#   sum_{u in U} x_2(u) = 3 * a2
#   sum_{u in U} x_3(u) = 3 * a3
#   sum_{u in U} x_12(u) = 2 * b12
#   sum_{u in U} x_13(u) = 2 * b13
#   sum_{u in U} x_23(u) = 2 * b23
#   sum_{u in U} x_123(u) = 1 * c
# AND remember: for EACH of the 3 surviving cases, check what x_1, x_2, x_3, x_12, ... MUST look like!
# Even simpler: compute the EXACT upper bound using the quadratic identity:
# At vertex u:
#   pairs_noM(u) = x_1*x_2 + x_1*x_3 + x_2*x_3 + x_1*x_23 + x_2*x_13 + x_3*x_12
# Wait! Notice:
#   Let A1 = x_1 + x_12 + x_13? No!
#   Let's expand (x_1 + x_2 + x_3 + x_12 + x_13 + x_23)^2 = (8 - x_M - x_123)^2!
#   Write s = x_1 + x_2 + x_3, b = x_12 + x_13 + x_23, so s + b + x_123 = 8 - x_M!
#   Notice that sum_{u in U} s(u) = 3*(a1+a2+a3), and sum_{u in U} b(u) = 2*(b12+b13+b23), sum x_123 = c!
#   AND at each vertex u, pairs_noM(u) <= floor(s^2 / 3) + s*b - ... wait:
#   (x_1*x_23 + x_2*x_13 + x_3*x_12) <= max(x_1, x_2, x_3) * b <= ...
#   Actually let's compute the EXACT maximum of pairs_noM(u) for fixed (x_M, b_u, c_u) AND do DP over
#   (sum x_M, sum x_M*(8-x_M), sum b_u, sum c_u)!! That's tiny and 100% exact!

masks = [0, 1, 2, 4, 3, 5, 6, 7]

def check_m4_exact(b12, b13, b23, c):
    m = 4
    a1 = 8 - b12 - b13 - c
    a2 = 8 - b12 - b23 - c
    a3 = 8 - b13 - b23 - c
    cnt = [m, a1, a2, a3, b12, b13, b23, c]
    B_tot = 2 * (b12 + b13 + b23)
    C_tot = c
    req_noM = 0
    for i in range(1, 8):
        for j in range(i+1, 8):
            if (masks[i] & masks[j]) == 0:
                req_noM += cnt[i] * cnt[j]

    # Precompute best_val[(xm, bu, cu)] for a single vertex u
    # Also note: each point in M has size 5, and wait: for ANY 2 points in M, their intersection?
    # First just track (xm, bu, cu)!
    best_u = {}
    for xm in range(5):
        rem = 8 - xm
        active = [t for t in range(1, 8) if cnt[t] > 0]
        def rec(idx, left, cur):
            if idx == len(active) - 1:
                t = active[idx]
                if left <= cnt[t]:
                    cur[t] = left
                    bu = cur[4] + cur[5] + cur[6]
                    cu = cur[7]
                    p_noM = 0
                    for i in range(1, 8):
                        if cur[i] == 0: continue
                        for j in range(i+1, 8):
                            if cur[j] == 0: continue
                            if (masks[i] & masks[j]) == 0:
                                p_noM += cur[i] * cur[j]
                    key = (xm, bu, cu)
                    if p_noM > best_u.get(key, -1):
                        best_u[key] = p_noM
                    cur[t] = 0
                return
            t = active[idx]
            for v in range(min(left, cnt[t]) + 1):
                cur[t] = v
                rec(idx+1, left - v, cur)
            cur[t] = 0
        rec(0, rem, [0]*8)

    items = list(best_u.items())
    # DP state: (sum_xm, sum_q, sum_b, sum_c) -> max pairs_noM
    dp = {(0, 0, 0, 0): 0}
    for step in range(10):
        ndp = {}
        rem_steps = 9 - step
        for (sx, sq, sb, sc), val in dp.items():
            for (xm, bu, cu), p in items:
                nsx = sx + xm
                nsb = sb + bu
                nsc = sc + cu
                if nsx > 20 or nsx + 4*rem_steps < 20: continue
                if nsb > B_tot or nsb + (b12+b13+b23)*rem_steps < B_tot: continue
                if nsc > C_tot or nsc + c*rem_steps < C_tot: continue
                nsq = sq + xm*(8 - xm)
                if nsq + 16*rem_steps < 84: continue
                k = (nsx, nsq, nsb, nsc)
                nv = val + p
                if nv > ndp.get(k, -1):
                    ndp[k] = nv
        dp = ndp

    best = -1
    best_q = -1
    for (sx, sq, sb, sc), val in dp.items():
        if sx == 20 and sq >= 84 and sb == B_tot and sc == C_tot:
            if val > best:
                best = val
                best_q = sq
    print(f"b=({b12},{b13},{b23}), c={c}, a=({a1},{a2},{a3}) | B_tot={B_tot}, C_tot={C_tot} | max={best} (at q={best_q}) vs req={req_noM} -> {'IMPOSSIBLE' if best < req_noM else 'POSSIBLE'}")

for b12, b13, b23, c in [(0,0,3,0), (0,1,2,0), (1,1,1,0), (0,0,1,1)]:
    check_m4_exact(b12, b13, b23, c)
