import itertools

# Finish Case NL-3 (k=1) with 100% rigor across ALL 13 surviving M-configs!
# Recall:
#   - 18 points of G = G1 (6) cup G2 (6) cup G3 (6).
#   - Total cross-pairs in G1 x G2 cup G1 x G3 cup G2 x G3 = 108.
#   - B_3, B_4 cover at most 1+1 = 2 cross-pairs (from P3, P4).
#   - B_5, B_6 have 7 points of G each => at most floor(7^2/3) = 16 cross-pairs each => 32 total.
#   - So B_7..B_12 (6 blocks, caps[0..5]) MUST cover at least 108 - 32 - 2 = 74 DISTINCT cross-pairs!
#   - Even better: count ALL pairs inside G (total C(18, 2) = 153 pairs, minus 3*C(6,2)=45 internal pairs in B0,B1,B2 = 108 cross-pairs).
#   - Actually, for ANY fixed (x_weights, y_weights) on the 6 blocks B_7..B_12:
#     1. Every block j has cap[j] points of G, so it covers AT MOST floor(cap[j]^2 / 3) cross-pairs!
#     2. WAIT: What if two points u, v of G BOTH choose the SAME pair of blocks {i, j} in B_7..B_12?!
#        If w = x[(i,j)] + y[(i,j)] points ALL lie in BOTH B_i and B_j, then those w points form C(w, 2) pairs
#        that appear TWICE (once in B_i and once in B_j)!
#        How many of those C(w, 2) repeated pairs can be INTERNAL to G1, G2, or G3 (rather than cross-pairs)?
#        At most: split w into (a, b, c) with a+b+c = w => at least w*(w-1)//2 - ... no, MAX internal pairs
#        is C(w, 2) if all w points are in the SAME G_r (which requires w <= 6)!
#        WAIT: if all w points are in the SAME G_r, THEN inside block B_i (size cap[i]), having w points in the SAME G_r
#        REDUCES the number of cross-pairs in B_i from floor(cap[i]^2/3) down to:
#          max_{a+b+c=cap[i], a>=w} (ab + ac + bc)!!
#        OH!! MY!! GOD!! COMPUTE THAT EXACT BOUND FOR EACH (x, y) SOLUTION!!
#        For each unordered pair (i, j) with multiplicity w_{ij} = x[(i,j)] + y[(i,j)] >= 2:
#        Any cross-pair among those w_{ij} points is DUPLICATED across B_i and B_j (reducing distinct cross-pairs by 1!),
#        AND any internal pair among those w_{ij} points reduces cross-pairs in BOTH B_i AND B_j!
#        In fact, let's compute the EXACT total distinct pairs inside G = 153? No, even simpler:
#        Each point p in P3 cup P4 (4 points, on y_edges) MUST cover >= 11 OTHER points of G in its 2 blocks {i, j}!
#        Wait: total OTHER points of G in B_i cup B_j is:
#          (cap[i] - 1) + (cap[j] - 1) - (w_{ij} - 1) = cap[i] + cap[j] - 1 - w_{ij}!!
#        Because EVERY one of the (w_{ij} - 1) OTHER points on edge (i, j) is counted in BOTH B_i and B_j!!
#        SO FOR EVERY y-EDGE (i, j) USED BY A POINT OF P3 cup P4:
#          cap[i] + cap[j] - 1 - w_{ij} >= 11  ==>  w_{ij} <= cap[i] + cap[j] - 12!!
#        CHECK THAT!!
#        AND FOR EVERY x-EDGE (i, j) (14 points in G \ (P3 cup P4)):
#          That point ALREADY covered 5 other points in its group G_a (in B0/B1/B2), AND 6 other points in B_5 or B_6
#          (at most 6 cross-points in B_5/B_6!). So in B_i cup B_j it MUST cover at least 12 - 6 = 6 cross-points...
#          Actually, let's check BOTH the cap[i]+cap[j]-1-w_{ij} >= 11 condition AND the EXACT cross-pair bound!

def popc(m): return bin(m).count("1")
def max_cross(n): return (n * n) // 3

perms4 = list(itertools.permutations(range(4)))
def canon_M(ms):
    best = None
    for p in perms4:
        t = tuple(sorted(sum(((m >> b) & 1) << p[b] for b in range(4)) for m in ms))
        if best is None or t < best: best = t
    return best

valid_M = []
seen = set()
for comb in itertools.combinations_with_replacement(range(16), 6):
    if all(sum((m >> b) & 1 for m in comb) == 3 for b in range(4)):
        c = canon_M(comb)
        if c not in seen:
            seen.add(c)
            valid_M.append(c)

surviving_full = []
for M in valid_M:
    caps = [8 - popc(m) for m in M]
    # Check max possible cross-pairs across the 6 blocks BEFORE any overlap penalty!
    raw_cross = sum(max_cross(c) for c in caps)
    if raw_cross < 74:
        continue
    x_edges = [(i, j) for i in range(6) for j in range(i+1, 6) if (M[i] | M[j]) == 15]
    y_edges = [(i, j) for i in range(6) for j in range(i+1, 6) if popc(M[i]) + popc(M[j]) <= 3]
    if not x_edges or not y_edges:
        continue
    # Enumerate ALL (y_combo, x_weights) solutions and check:
    #   (a) For every y-edge (i, j) with y_cnt > 0: w_{ij} <= caps[i] + caps[j] - 12!
    #   (b) Distinct pairs among G covered by B_5..B_12 (counting ALL pairs of G, cross + internal):
    #       Even better: let's check exact cross-pair upper bound taking into account w_{ij} >= 2!
    #       For ANY edge (i, j) with w = w_{ij} >= 2, suppose k of the w points are in G1, l in G2, m in G3 (k+l+m=w).
    #       Notice: at least one of these holds:
    #         - every cross-pair among the w points (kl + km + lm of them) is counted TWICE (loss >= kl+km+lm),
    #         - every internal pair among the w points (C(k,2)+C(l,2)+C(m,2)) is an internal pair in BOTH B_i AND B_j!
    #       WAIT A SECOND!!
    #       Look at the TOTAL number of ALL pairs (cross + internal) inside G covered by B_7..B_12:
    #       sum_j C(caps[j], 2) = sum_j (cross_j + int_j)!
    #       While sum_j (cross_j) = distinct_cross_in_B7..12 + dup_cross_in_B7..12 >= 74 + sum_{i<j} cross_on_edge(i,j)!
    #       And inside each block B_j of size c_j, int_j >= C(a_j,2) + C(b_j,2) + C(d_j,2) >= min_int(c_j) = C(c_j,2) - max_cross(c_j)!
    #       Even simpler: for any pair (i,j) with w_{ij} >= 2:
    #         If you put all w_{ij} points in the same group G_r, you force int_i >= C(w,2) + min_int_rest(c_i - w, 2)
    #         AND int_j >= C(w,2) + min_int_rest(c_j - w, 2)!
    #         Let's compute the EXACT loss L(c_i, c_j, w) = min_{k+l+m=w} [ (kl+km+lm) + (max_cross(c_i) - max_cross_with(c_i,k,l,m)) + (max_cross(c_j) - max_cross_with(c_j,k,l,m)) ]!
    #       WAIT: EVEN SIMPLER! Just check (a) FIRST, and print any survivors!
    def max_cross_with(c, k, l, m):
        # Max ab + ad + bd for a>=k, b>=l, d>=m, a+b+d=c
        rem = c - (k + l + m)
        assert rem >= 0
        arr = [k, l, m]
        for _ in range(rem):
            idx = arr.index(min(arr))
            arr[idx] += 1
        return arr[0]*arr[1] + arr[0]*arr[2] + arr[1]*arr[2]

    def edge_loss(ci, cj, w):
        if w <= 1: return 0
        best = 10**9
        for k in range(w + 1):
            for l in range(w - k + 1):
                m = w - k - l
                dup_c = k*l + k*m + l*m
                loss_i = max_cross(ci) - max_cross_with(ci, k, l, m)
                loss_j = max_cross(cj) - max_cross_with(cj, k, l, m)
                if dup_c + loss_i + loss_j < best:
                    best = dup_c + loss_i + loss_j
        return best

    for y_combo in itertools.combinations_with_replacement(y_edges, 4):
        rem = list(caps)
        ok = True
        y_cnt = {}
        for e in y_combo:
            rem[e[0]] -= 1; rem[e[1]] -= 1
            y_cnt[e] = y_cnt.get(e, 0) + 1
            if rem[e[0]] < 0 or rem[e[1]] < 0: ok = False; break
        if not ok: continue
        # Check y-edge condition BEFORE even solving x: y_cnt[e] <= caps[i]+caps[j]-12
        if any(cnt > caps[e[0]] + caps[e[1]] - 12 for e, cnt in y_cnt.items()):
            continue
        # Solve ALL x-weight assignments!
        x_w = [0]*len(x_edges)
        def rec(rem_cur, idx):
            if idx == len(x_edges):
                if not all(r == 0 for r in rem_cur): return
                # Build total w_map
                w_map = dict(y_cnt)
                for k, e in enumerate(x_edges):
                    if x_w[k] > 0:
                        w_map[e] = w_map.get(e, 0) + x_w[k]
                # Check y-edge condition with full w_map
                for e in y_cnt:
                    if w_map[e] > caps[e[0]] + caps[e[1]] - 12:
                        return
                # Check single-edge loss (any SINGLE edge e with loss > raw_cross - 74 kills it!
                # Even better: sum of dup_c over ALL edges <= raw_cross - 74, wait: loss_i could overlap across edges
                # incident to i, so use ONLY max single-edge loss OR disjoint-edge loss OR just sum dup_c?
                # Wait: for a SINGLE edge e, raw_cross - edge_loss(ci, cj, w) is 100% rigorous!
                # Also for ANY vertex-disjoint matching of edges, the losses ADD 100% rigorously!
                max_single = max((edge_loss(caps[e[0]], caps[e[1]], w) for e, w in w_map.items()), default=0)
                if raw_cross - max_single < 74:
                    return
                # Also check 2-edge or 3-edge vertex-disjoint matchings!
                edges_list = [(e, w, edge_loss(caps[e[0]], caps[e[1]], w)) for e, w in w_map.items() if w >= 2]
                # Max weight matching on 6 vertices (tiny!)
                best_m = 0
                for a in range(len(edges_list)):
                    e1, _, l1 = edges_list[a]
                    if l1 > best_m: best_m = l1
                    for b in range(a+1, len(edges_list)):
                        e2, _, l2 = edges_list[b]
                        if e1[0] in e2 or e1[1] in e2: continue
                        if l1 + l2 > best_m: best_m = l1 + l2
                        for c in range(b+1, len(edges_list)):
                            e3, _, l3 = edges_list[c]
                            if e3[0] in e1 or e3[1] in e1 or e3[0] in e2 or e3[1] in e2: continue
                            if l1 + l2 + l3 > best_m: best_m = l1 + l2 + l3
                if raw_cross - best_m < 74:
                    return
                surviving_full.append((M, caps, dict(y_cnt), dict(w_map), raw_cross, best_m))
                return
            i, j = x_edges[idx]
            hi = min(rem_cur[i], rem_cur[j])
            lo = 0
            if not any(i in x_edges[k] for k in range(idx+1, len(x_edges))): lo = max(lo, rem_cur[i])
            if not any(j in x_edges[k] for k in range(idx+1, len(x_edges))): lo = max(lo, rem_cur[j])
            if lo > hi: return
            for w in range(lo, hi + 1):
                x_w[idx] = w
                rem_cur[i] -= w; rem_cur[j] -= w
                rec(rem_cur, idx + 1)
                rem_cur[i] += w; rem_cur[j] += w
            x_w[idx] = 0
        rec(list(rem), 0)

print(f"Total surviving (M, y, x) configurations in Case NL-3 (k=1): {len(surviving_full)}")
for s in surviving_full[:10]:
    print("  SURVIVOR:", s)
