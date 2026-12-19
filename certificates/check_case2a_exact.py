import itertools

# Check Case 2a (A={0,1,2,3}, B={0,1,2,4}) with the EXACT M-intersection condition!
# Recall: T = {0, 1, 2}.
# M = points missing T (size m = 1 + b12 + b13 + b23 + 2*c, with c >= 2 and m <= 7).
# EVERY point in M contains BOTH 3 and 4!
# Let R = {5..12} (8 vertices).
# Every point in G_1, G_2, G_3, B_12, B_13, B_23, C \ {A, B}:
#   There are (25 - m - 2) = (23 - m) other points besides M, A, B.
#   Wait: vertex 3 has (7 - m) incidences left on those (23 - m) points.
#   Vertex 4 has (7 - m) incidences left on those (23 - m) points.
#   So AT MOST 2*(7 - m) of those (23 - m) points intersect {3, 4}!
#   Therefore, AT LEAST (23 - m) - 2*(7 - m) = (9 + m) points hit T and MISS {3, 4}!!
#   Actually, even better: for EACH point y in M (m points), y intersects a point z hitting T
#   either at {3, 4} (at most 2*(7 - m) points z) OR inside R = {5..12}!!
#   WAIT A SECOND!!
#   Look at the sum over all y in M of (number of points z in (types 1..6) hitting S_y inside R):
#   Let x_M(u) be the number of points in M containing u (for u in R, 8 vertices).
#   Let x_rest(u) = 8 - x_M(u) - x_123(u) <= 8 - x_M(u).
#   Wait: EVERY pair (y in M, z in types 1..6) MUST intersect in {3, 4} cup R!
#   There are m * (25 - m - c) pairs (y in M, z in types 1..6)!
#   How many of them can intersect at {3, 4}?
#     At most m * (count of incidences of {3, 4} in types 1..6) <= m * 2*(7 - m)!
#   Wait: actually, at vertex 3 there are at most (7 - m) points of types 1..6, and at vertex 4 at most (7 - m),
#   so sum_{u in {3,4}} x_M(u)*x_rest(u) <= m * 2*(7 - m)!
#   THEREFORE, in R = {5..12}, we MUST have:
#     sum_{u in R} x_M(u) * (8 - x_M(u)) >= m * (25 - m - c) - 2 * m * (7 - m)
#                                         = m * (11 + m - c)!!
#
#   HOLD ON! ALSO WHAT IS sum_{u in R} x_M(u)?!
#   Since sum_{y in [25]} (|S_y| - 4) = 4, and every point in M has |S_y cap {3,4}| = 2:
#     2*m <= sum_{u in R} x_M(u) <= 2*m + 4!!
#   Let's check ALL 5 configs of Case 2a with exact DP over (sum x_M, sum x_M*(8 - x_M)) on the 8 vertices of R!

masks = [0, 1, 2, 4, 3, 5, 6, 7]

print("=== CHECKING CASE 2a WITH EXACT M-INTERSECTION CONDITION ===")
for c in range(2, 5):
    for b12 in range(5):
        for b13 in range(b12, 5):
            for b23 in range(b13, 5):
                m = 1 + b12 + b13 + b23 + 2*c
                if m > 7: continue
                a1 = 8 - b12 - b13 - c
                a2 = 8 - b12 - b23 - c
                a3 = 8 - b13 - b23 - c
                if min(a1, a2, a3) < 0: continue
                cnt = [m, a1, a2, a3, b12, b13, b23, c]
                req_noM = 0
                for i in range(1, 7):
                    for j in range(i+1, 7):
                        if (masks[i] & masks[j]) == 0:
                            req_noM += cnt[i] * cnt[j]
                best_rem = [0]*9
                for rem in range(9):
                    active = [t for t in range(1, 7) if cnt[t] > 0]
                    def rec(idx, left, cur):
                        if idx == len(active) - 1:
                            t = active[idx]
                            if left <= cnt[t]:
                                cur[t] = left
                                p = 0
                                for i in range(1, 7):
                                    if cur[i] == 0: continue
                                    for j in range(i+1, 7):
                                        if cur[j] == 0: continue
                                        if (masks[i] & masks[j]) == 0:
                                            p += cur[i] * cur[j]
                                if p > best_rem[rem]: best_rem[rem] = p
                                cur[t] = 0
                            return
                        t = active[idx]
                        for v in range(min(left, cnt[t]) + 1):
                            cur[t] = v
                            rec(idx+1, left - v, cur)
                        cur[t] = 0
                    rec(0, rem, [0]*8)
                
                req_q = m * (25 - m - c) - 2 * m * (7 - m)
                # DP on 8 vertices of R: state = (sum_xm, sum_q) -> max sum best_rem[8 - xm]
                dp = {(0, 0): 0}
                for _ in range(8):
                    ndp = {}
                    for (sx, sq), val in dp.items():
                        for xm in range(m + 1):
                            nsx = sx + xm
                            if nsx > 2*m + 4: continue
                            nsq = sq + xm*(8 - xm)
                            nv = val + best_rem[8 - xm]
                            if nv > ndp.get((nsx, nsq), -1):
                                ndp[(nsx, nsq)] = nv
                    dp = ndp
                best_r = -1
                for (sx, sq), val in dp.items():
                    if 2*m <= sx <= 2*m + 4 and sq >= req_q:
                        if val > best_r: best_r = val
                tot = 2*best_rem[7 - m] + best_r if best_r >= 0 else -1
                print(f"c={c}, b=({b12},{b13},{b23}), m={m}, a=({a1},{a2},{a3}) | req_q={req_q} | max={tot} vs req={req_noM} -> {'IMPOSSIBLE' if tot < req_noM else 'POSSIBLE'}")
