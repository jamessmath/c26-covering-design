import itertools

# EXACT COMPUTATION OF THE INCLUSION-EXCLUSION LOWER BOUND ON PAIR EXCESS!
#
# For a fixed degree-13 point x_0 with PG(2,3)-based link D_{x_0}:
# We have 12 twin pairs P_0..P_11 (corresponding to lines L_1..L_12 of PG(2,3)) and singleton w (on L_0).
# And 4 extra incidences p_0, p_1, p_2, p_3 placed one on each of the 4 blocks b_0, b_1, b_2, b_3 of L_0!
#
# For ANY non-collinear triple (i, j, k) of twin pairs in {0..11}:
# Let x_B = |B cap P_i|, y_B = |B cap P_j|, z_B = |B cap P_k| for each B in R (|R| = 25).
# By our exact identity on {0,1,2}^3:
#   1_{x+y+z>0} >= (x+y+z) - (xy+xz+yz) + xyz - (C(x,2) + C(y,2) + C(z,2))
# Summing over all 25 blocks B in R:
#   25 >= sum(x+y+z) - sum(xy+xz+yz) + sum(xyz) - (e_int(i) + e_int(j) + e_int(k))
#
# Now let's compute the EXACT values of:
#   sum(x) = 18 + d(P_i) - e(x_0, P_i)
#   sum(xy) = 12 + e(P_i, P_j) - extra_pairs_in_Bx0(P_i, P_j)
#   sum(xyz) >= 8 - triples_in_Bx0(P_i, P_j, P_k)
#
# Notice that extra_pairs_in_Bx0(P_i, P_j) is the number of extra pair incidences between P_i and P_j
# created by the 4 extra incidences of D_{x_0} on L_0!
# Specifically, for each r in {0,1,2,3} (block b_r in L_0, with extra point p_r in P_{t_r}):
#   - p_r creates +2 extra pairs in B_{x_0} with EVERY twin pair P_m that contains block b_r!
#   - p_r creates +4 triples in B_{x_0} with {P_m, P_n} iff BOTH P_m and P_n contain block b_r (i.e. L_m cap L_n = {b_r})!
#
# Rearranging the inequality for each non-collinear triple (i, j, k):
#   e(P_i, P_j) + e(P_i, P_k) + e(P_j, P_k) + e_int(i) + e_int(j) + e_int(k)
#   >= 1 + d(P_i) + d(P_j) + d(P_k) - [e(x_0, P_i) + e(x_0, P_j) + e(x_0, P_k)]
#      + [extra_pairs(i,j) + extra_pairs(i,k) + extra_pairs(j,k)]
#      - triples_in_Bx0(i, j, k)!!
#
# HOLD ON! LET'S COMPUTE THE EXACT RHS FOR ALL 180 NON-COLLINEAR TRIPLES FOR EVERY POSSIBLE
# PLACEMENT OF THE 4 EXTRA INCIDENCES (p_0, p_1, p_2, p_3) ON L_0!!

lines = [frozenset((x + s) % 13 for x in (0, 1, 3, 9)) for s in range(13)]
L0 = lines[0]
L0_list = sorted(L0)
P_lines = lines[1:] # 12 twin pairs 0..11

non_col = [(i,j,k) for i,j,k in itertools.combinations(range(12), 3)
           if len(P_lines[i] & P_lines[j] & P_lines[k]) == 0]

# For each block b_r in L0_list, which twin pairs contain b_r? (Always 3 twin pairs!)
in_b = [[i for i in range(12) if b in P_lines[i]] for b in L0_list]
not_in_b = [[i for i in range(12) if b not in P_lines[i]] for b in L0_list]
print("Twin pairs per L0 block:", in_b)

# Notice: each extra point p_r is chosen from some twin pair t_r in not_in_b[r] (9 choices per block).
# Wait: does it matter WHICH of the 2 points in P_{t_r} is chosen?
# Only if two blocks choose the SAME twin pair P_t (same point vs twin point)!
# Wait: whether it's the same point or twin point doesn't even change:
#   - e(x_0, P_t) (still +1 per extra incidence on P_t!)
#   - extra_pairs(P_t, P_m) for P_m in in_b[r] (still +2 per extra incidence on block b_r!)
#   - triples_in_Bx0(P_t, P_m, P_n) for P_m, P_n in in_b[r] (still +4 per extra incidence on block b_r!
#     Wait: if two DIFFERENT blocks b_r1, b_r2 hit the SAME (i,j,k), they are disjoint blocks so at most 4+4=8!)
# Let's check ALL 9^3 = 729 placements (fixing t_0 = not_in_b[0][0] by symmetry)!

min_sum_rhs = 10**9
max_sum_rhs = -10**9
min_pos_rhs = 10**9
min_lb_on_edges = 10**9

t0 = not_in_b[0][0]
for t1 in not_in_b[1]:
    for t2 in not_in_b[2]:
        for t3 in not_in_b[3]:
            ts = (t0, t1, t2, t3)
            # Compute e_x0[i] = count of r with ts[r] == i
            ex0 = [0]*12
            for t in ts: ex0[t] += 1
            # Compute extra_pairs[i][j] (symmetric)
            ep = [[0]*12 for _ in range(12)]
            for r in range(4):
                t = ts[r]
                for m in in_b[r]:
                    ep[t][m] += 2
                    ep[m][t] += 2
            # Compute triples_in_Bx0 for each (i,j,k) in non_col
            sum_rhs_all = 0
            sum_rhs_pos = 0
            # Also compute dual LP lower bound using uniform weights on triples with rhs > 0:
            # Wait: for each triple with rhs > 0, weight 1:
            # Let c_edge[(i,j)] = number of pos-rhs triples containing {i,j},
            #     c_int[i] = number of pos-rhs triples containing i.
            # Then (sum_{e} e_val * c_edge[e]) + (sum_i e_int[i] * c_int[i]) >= sum_{pos} rhs!
            # Wait: c_int[i] is ~2x bigger than c_edge[(i,j)]!
            # Even better: let's check BOTH (A) max over edges AND internal pairs, and (B) just if e_int = 0!
            c_edge = {}
            c_int = [0]*12
            for (i, j, k) in non_col:
                t_cov = 0
                for r in range(4):
                    t = ts[r]
                    if t == i and (j in in_b[r]) and (k in in_b[r]): t_cov += 4
                    if t == j and (i in in_b[r]) and (k in in_b[r]): t_cov += 4
                    if t == k and (i in in_b[r]) and (j in in_b[r]): t_cov += 4
                rhs = 1 - (ex0[i] + ex0[j] + ex0[k]) + (ep[i][j] + ep[i][k] + ep[j][k]) - t_cov
                sum_rhs_all += rhs
                if rhs > 0:
                    sum_rhs_pos += rhs
                    c_int[i] += 1; c_int[j] += 1; c_int[k] += 1
                    for e in ((i,j),(i,k),(j,k)):
                        c_edge[e] = c_edge.get(e, 0) + 1
            max_coeff = max(max(c_int), max(c_edge.values()) if c_edge else 1)
            lb = sum_rhs_pos / max_coeff
            if sum_rhs_all < min_sum_rhs: min_sum_rhs = sum_rhs_all
            if sum_rhs_all > max_sum_rhs: max_sum_rhs = sum_rhs_all
            if sum_rhs_pos < min_pos_rhs: min_pos_rhs = sum_rhs_pos
            if lb < min_lb_on_edges: min_lb_on_edges = lb

print(f"\nAcross all 729 placements of 4 extra incidences on L0:")
print(f"  sum_rhs_all in [{min_sum_rhs}, {max_sum_rhs}]")
print(f"  min sum_rhs_pos = {min_pos_rhs}")
print(f"  min simple uniform LB on sum(e_cross + e_int) inside V\\{{x0,w0}} = {min_lb_on_edges:.3f}")
