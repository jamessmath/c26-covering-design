import itertools

# 1. Exact check of whether ANY (25, 8, 2)-covering on 13 blocks can have a 3-set T
#    hitting ALL size-4 dual sets H (i.e., tau(H) <= 3).
# Suppose T = {1,2,3} misses m points M (each of size >= 5, so sum_{y in M} |S_y| >= 5m).
# Actually, let's not even restrict to size-4: suppose ANY 3-set T misses m points (m >= 1).
# Wait: for ANY 3-set T in ANY (25, 8, 2)-covering on 13 blocks:
#   The 25 points partition by their intersection with T into 8 types:
#   empty (m points), {1} (a1), {2} (a2), {3} (a3), {1,2} (b12), {1,3} (b13), {2,3} (b23), {1,2,3} (c).
#   Constraints:
#     a1 + b12 + b13 + c = 8
#     a2 + b12 + b23 + c = 8
#     a3 + b13 + b23 + c = 8
#     m + a1 + a2 + a3 + b12 + b13 + b23 + c = 25
#   Hence m = 1 + b12 + b13 + b23 + 2*c.
#   If T hits all 4-sets, then every point in M has |S_y| >= 5, so sum_{y in M} (|S_y| - 4) >= m => m <= 4!
#   Wait: even more generally, let's check for EVERY valid (m, a1, a2, a3, b12, b13, b23, c) with m <= 4
#   whether the cross-intersection count outside T can possibly be met!

print("=== CHECKING ALL CONFIGURATIONS WHERE A 3-SET T HITS ALL 4-SETS (m <= 4) ===")
# Wait: for each vertex i in U = {4..13} (10 vertices), let x_t(i) be the number of points of type t containing i,
# where types are: M (size m), 1 (a1), 2 (a2), 3 (a3), 12 (b12), 13 (b13), 23 (b23), 123 (c).
# Wait: two points of types t1, t2 MUST intersect in U whenever t1 cap t2 == empty!
# In particular, let's compute the EXACT maximum over integer vectors (x_M, x_1, x_2, x_3, x_12, x_13, x_23) summing to <= 8
# of the number of disjoint-type pairs covered at a single vertex i!
# Wait: we even know sum_i x_M(i) >= 5*m (if all M have size >= 5)!
# Actually, let's include M pairs too!
# Every point in M must intersect EVERY other point (including other points in M, and all points in 1,2,3,12,13,23,123)!
# Let's check for each tuple (a1,a2,a3,b12,b13,b23,c) with m <= 4:

types = ['M', '1', '2', '3', '12', '13', '23', '123']
masks = [0, 1, 2, 4, 3, 5, 6, 7]
# Required cross pairs: pairs of distinct points (p, q) whose T-masks are disjoint!
# Wait: if both are in M (mask 0), they ALSO must intersect in U!

# Let's precompute for each s_M in 0..4 and total s_rest = 8 - s_M:
# max value of f(x) = sum_{t1 <= t2, masks[t1]&masks[t2]==0} (C(x_M,2) if t1=t2=M else x_{t1}*x_{t2})
# Wait: since type 123 intersects everything except M, x_123 only contributes x_M * x_123!
# Even simpler: we can maximize f(x) subject to x_M fixed and sum_{t != M} x_t = 8 - x_M,
# AND x_t <= count[t]!

def check_config(b12, b13, b23, c):
    m = 1 + b12 + b13 + b23 + 2*c
    if m > 4:
        return
    a1 = 8 - b12 - b13 - c
    a2 = 8 - b12 - b23 - c
    a3 = 8 - b13 - b23 - c
    if min(a1, a2, a3) < 0:
        return
    cnt = [m, a1, a2, a3, b12, b13, b23, c]
    # Required pairs in U (pairs with disjoint T-masks):
    req = m*(m-1)//2
    for i in range(8):
        for j in range(i+1, 8):
            if (masks[i] & masks[j]) == 0:
                req += cnt[i] * cnt[j]
    # Wait: ALSO note that each point in M has |S_y| >= 5, so sum_{u in U} x_M(u) >= 5*m.
    # For each value of x_M in 0..m, compute max cross-pairs at a single vertex u in U
    # subject to x_t <= cnt[t] and sum_{t>=1} x_t = 8 - x_M.
    # Actually, let's check BOTH:
    # (A) Ignoring M completely (only pairs among types 1..23 with disjoint masks), where s_rest = 8 - x_M
    # (B) Including M!
    req_noM = 0
    for i in range(1, 8):
        for j in range(i+1, 8):
            if (masks[i] & masks[j]) == 0:
                req_noM += cnt[i] * cnt[j]
    
    # For a single vertex u with x_M fixed, find max pairs_noM and max pairs_all
    best_noM = [0]*(m+1)
    best_all = [0]*(m+1)
    for xm in range(m+1):
        rem = 8 - xm
        # Distribute rem among types 1..7 (we can brute force since rem <= 8 and many cnt[t]==0)
        active = [t for t in range(1, 8) if cnt[t] > 0]
        def rec(idx, left, cur):
            if idx == len(active) - 1:
                t = active[idx]
                if left <= cnt[t]:
                    cur[t] = left
                    p_noM = 0
                    for i in range(1, 8):
                        if cur[i] == 0: continue
                        for j in range(i+1, 8):
                            if cur[j] == 0: continue
                            if (masks[i] & masks[j]) == 0:
                                p_noM += cur[i] * cur[j]
                    p_all = p_noM + xm*(xm-1)//2 + xm*rem
                    if p_noM > best_noM[xm]: best_noM[xm] = p_noM
                    if p_all > best_all[xm]: best_all[xm] = p_all
                    cur[t] = 0
                return
            t = active[idx]
            for v in range(min(left, cnt[t]) + 1):
                cur[t] = v
                rec(idx+1, left - v, cur)
            cur[t] = 0
        rec(0, rem, [0]*8)
    
    # Now maximize sum_{u=1}^{10} best_noM[x_M(u)] and best_all[x_M(u)]
    # subject to sum_{u=1}^{10} x_M(u) >= 5*m and 0 <= x_M(u) <= m
    # DP over 10 vertices and sum S in 0..10*m
    NEG = -10**9
    dp_noM = [NEG]*(10*m + 1)
    dp_all = [NEG]*(10*m + 1)
    dp_noM[0] = 0
    dp_all[0] = 0
    for _ in range(10):
        ndp_noM = [NEG]*(10*m + 1)
        ndp_all = [NEG]*(10*m + 1)
        for s in range(len(dp_noM)):
            if dp_noM[s] < 0: continue
            for xm in range(m+1):
                if dp_noM[s] + best_noM[xm] > ndp_noM[s + xm]:
                    ndp_noM[s + xm] = dp_noM[s] + best_noM[xm]
                if dp_all[s] + best_all[xm] > ndp_all[s + xm]:
                    ndp_all[s + xm] = dp_all[s] + best_all[xm]
        dp_noM, dp_all = ndp_noM, ndp_all
    
    max_noM = max(dp_noM[5*m:])
    max_all = max(dp_all[5*m:])
    status = "IMPOSSIBLE" if (max_noM < req_noM or max_all < req) else "POSSIBLE"
    print(f"m={m}, b=({b12},{b13},{b23}), c={c}, a=({a1},{a2},{a3}) | noM: {max_noM} vs {req_noM} | all: {max_all} vs {req} -> {status}")

for c in range(3):
    for b12 in range(4):
        for b13 in range(b12, 4):
            for b23 in range(b13, 4):
                check_config(b12, b13, b23, c)
