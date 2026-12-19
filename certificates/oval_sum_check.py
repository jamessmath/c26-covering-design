import itertools

# 1. Check whether summing the exact 180-triple IE invariant over all x0 in D_13
#    (combined with W2(z*) and pair-excess bounds) eliminates Profile 5 (or P4, P3, P2, P1)!
#
# Recall: for EVERY x0 in D_13 (with PG(2,3)-based link):
#   45 * e_int(x0) + 9 * e_L0(x0) + 8 * e_out(x0) >= 324 - 45 * d_{w_{x0}}
# Note: e_L0(x0) + e_out(x0) = e_tot(x0) - e_int(x0), where e_tot(x0) = 60 - 8 * d_{w_{x0}}.
# Even simpler:
#   36 * e_int(x0) + e_L0(x0) + 8 * e_tot(x0) >= 324 - 45 * d_{w_{x0}}
#   Wait: 8 * e_tot(x0) = 480 - 64 * d_{w_{x0}}!
#   Notice: for d_w = 0: 480 >= 324 (already satisfied even with e_int = 0!).
#   For d_w = 4: 480 - 256 = 224 >= 324 - 180 = 144 (already satisfied even with e_int = 0!).
# So the UNIFORM sum over all 180 triples is satisfied even with e_int = 0!
#
# Wait: what about the OVAL sum (all ovals in PG(2,3)\{L0})?!
# Let's check the EXACT invariant sum over ALL ovals of PG(2,3)\{L0} right now!
lines = [frozenset((x + s) % 13 for x in (0, 1, 3, 9)) for s in range(13)]
L0 = lines[0]
L0_list = sorted(L0)
P_lines = lines[1:]
in_b = [[i for i in range(12) if b in P_lines[i]] for b in L0_list]
not_in_b = [[i for i in range(12) if b not in P_lines[i]] for b in L0_list]

# Find ALL ovals (4-subsets of 0..11 with NO 3 collinear!)
ovals = []
for S in itertools.combinations(range(12), 4):
    ok = True
    for i, j, k in itertools.combinations(S, 3):
        if len(P_lines[i] & P_lines[j] & P_lines[k]) > 0:
            ok = False
            break
    if ok:
        ovals.append(S)
print(f"Total ovals in PG(2,3)\\{{L0}}: {len(ovals)}")
# Check degree of each vertex i and each edge (i,j) in ovals!
vdeg = [sum(1 for S in ovals if i in S) for i in range(12)]
edeg_L0 = set()
edeg_out = set()
for i, j in itertools.combinations(range(12), 2):
    cnt = sum(1 for S in ovals if i in S and j in S)
    if (P_lines[i] & P_lines[j]) <= L0:
        edeg_L0.add(cnt)
    else:
        edeg_out.add(cnt)
print(f"Oval vertex degrees: {set(vdeg)}, edge degs (L0): {edeg_L0}, edge degs (out): {edeg_out}")

# Check exact identity on {0,1,2}^4 for the oval polynomial!
# Recall for (x1,x2,x3,x4) in {0,1}^4:
#   P(s) = 4 - 3*s + 2*C(s,2) - C(s,3) >= 0.
# For (x1,x2,x3,x4) in {0,1,2}^4, what is the exact min alpha such that:
#   4 - 3*S1 + 2*S2 - S3 + alpha * C2_int >= 0
# where S1 = sum x_i, S2 = sum_{i<j} x_i*x_j, S3 = sum_{i<j<k} x_i*x_j*x_k, C2_int = sum C(x_i, 2)?!
max_alpha = 0.0
for x in itertools.product(range(3), repeat=4):
    S1 = sum(x)
    S2 = sum(x[i]*x[j] for i,j in itertools.combinations(range(4), 2))
    S3 = sum(x[i]*x[j]*x[k] for i,j,k in itertools.combinations(range(4), 3))
    c2 = sum(v*(v-1)//2 for v in x)
    val = 4 - 3*S1 + 2*S2 - S3
    if val < 0:
        alpha = -val / c2
        if alpha > max_alpha:
            max_alpha = alpha
print(f"Exact min alpha for oval polynomial on {{0,1,2}}^4: alpha = {max_alpha:.3f}")

# Now sum the oval inequality over ALL 162 ovals (check if invariant across all 729 placements of L0 extras!):
# For an oval S = (i,j,k,l):
#   2*e_cross(S) + alpha*e_int(S) >= 4 + 3*d(S) - 3*e_x0(S) + 2*ep(S) - t_cov(S)
# Wait: check 4 + 3*d(S) summed over all ovals!
#   If each vertex is in vdeg ovals, and each edge in edeg ovals:
#   Compare LHS (2*edeg * e_tot) vs RHS (4*|ovals| + 3*vdeg*d_tot - 3*vdeg*4 + 2*... - ...)
t0 = not_in_b[0][0]
min_rhs_ov = 10**9
max_rhs_ov = -10**9
for t1 in not_in_b[1]:
    for t2 in not_in_b[2]:
        for t3 in not_in_b[3]:
            ts = (t0, t1, t2, t3)
            ex0 = [0]*12
            for t in ts: ex0[t] += 1
            ep = [[0]*12 for _ in range(12)]
            for r in range(4):
                t = ts[r]
                for m in in_b[r]:
                    ep[t][m] += 2; ep[m][t] += 2
            s_rhs = 0
            for S in ovals:
                s_ex0 = sum(ex0[i] for i in S)
                s_ep = sum(ep[i][j] for i,j in itertools.combinations(S, 2))
                tc = 0
                for i,j,k in itertools.combinations(S, 3):
                    for r in range(4):
                        t = ts[r]
                        if t == i and (j in in_b[r]) and (k in in_b[r]): tc += 4
                        if t == j and (i in in_b[r]) and (k in in_b[r]): tc += 4
                        if t == k and (i in in_b[r]) and (j in in_b[r]): tc += 4
                s_rhs += 4 - 3*s_ex0 + 2*s_ep - tc
            min_rhs_ov = min(min_rhs_ov, s_rhs)
            max_rhs_ov = max(max_rhs_ov, s_rhs)
print(f"Oval sum_rhs (at d=0) across all 729 placements: [{min_rhs_ov}, {max_rhs_ov}]")
print(f"With d(V\\{{x0,w0}}) = 4: RHS = {min_rhs_ov} + 3*{vdeg[0]}*4 = {min_rhs_ov + 12*vdeg[0]}")
print(f"Compare to 2 * edeg_out * 60 = {2 * min(edeg_out) * 60} (and for d_w=4: RHS={min_rhs_ov}, 2*edeg_out*28={2*min(edeg_out)*28})")
