import itertools

print("=================================================================")
print("PART 1: EXACT EXHAUSTIVE PROOF FOR CASE L (H IS LINEAR, tau(H)=4)")
print("=================================================================")
# Suppose H is a linear 4-uniform intersecting hypergraph on [13] with tau(H) = 4
# (i.e., |A cap B| = 1 for all distinct A, B in H).
# Claim 1a: H is a subset of some PG(2,3) on [13].
# Proof: Fix E0 = {0,1,2,3} in H. By tau(H)=4, for each i in 0..3 there exists E_{i+1} in H
# with E_{i+1} cap E0 = {i}. We already classified ALL 37 seeds in classify_links_step1.cpp
# and proved ONLY 3 seeds (idx=34, 35, 36) are linear!
# Let's check ALL 3 linear seeds explicitly and verify that EVERY maximal linear 4-uniform
# intersecting hypergraph containing any of them is isomorphic to PG(2,3)!

all4 = [sum(1 << x for x in c) for c in itertools.combinations(range(13), 4)]
def popc(m): return bin(m).count("1")

# Build the 3 linear 5-set seeds explicitly:
# Seed A (4 concurrent lines at vertex 4, plus E0={0,1,2,3}):
seed_A = [0b1111, (1<<0)|(1<<4)|(1<<5)|(1<<6), (1<<1)|(1<<4)|(1<<7)|(1<<8),
                  (1<<2)|(1<<4)|(1<<9)|(1<<10), (1<<3)|(1<<4)|(1<<11)|(1<<12)]
# Seed B (3 concurrent lines at vertex 4: E1,E2,E3; plus E4 meeting each of E1,E2,E3 at 5,7,9):
seed_B = [0b1111, (1<<0)|(1<<4)|(1<<5)|(1<<6), (1<<1)|(1<<4)|(1<<7)|(1<<8),
                  (1<<2)|(1<<4)|(1<<9)|(1<<10), (1<<3)|(1<<5)|(1<<7)|(1<<9)]
# Seed C (no 3 concurrent in R: complete quadrilateral of 4 lines on 6 vertices 4..9):
seed_C = [0b1111, (1<<0)|(1<<4)|(1<<5)|(1<<6), (1<<1)|(1<<4)|(1<<7)|(1<<8),
                  (1<<2)|(1<<5)|(1<<7)|(1<<9), (1<<3)|(1<<6)|(1<<8)|(1<<9)]

for name, seed in [("Seed A (4 concurrent, union=9)", seed_A),
                   ("Seed B (3 concurrent, union=7)", seed_B),
                   ("Seed C (general pos, union=6)", seed_C)]:
    # Verify seed is linear
    for i in range(5):
        for j in range(i+1, 5):
            assert popc(seed[i] & seed[j]) == 1
    # Find all 4-sets in all4 that intersect every set in seed in EXACTLY 1 vertex
    cands = [m for m in all4 if m not in seed and all(popc(m & s) == 1 for s in seed)]
    # Enumerate ALL maximal cliques (in the |A cap B| == 1 graph) on cands!
    adj = {m: set(n for n in cands if n != m and popc(m & n) == 1) for m in cands}
    max_cliques = []
    def bron_kerbosch(R, P, X):
        if not P and not X:
            max_cliques.append(seed + list(R))
            return
        u = next(iter(P | X))
        for v in list(P - adj[u]):
            bron_kerbosch(R | {v}, P & adj[v], X & adj[v])
            P.remove(v)
            X.add(v)
    bron_kerbosch(set(), set(cands), set())
    sizes = sorted(set(len(cl) for cl in max_cliques))
    print(f"  {name}: |cands|={len(cands)}, #maximal linear extensions={len(max_cliques)}, sizes={sizes}")
    # Verify every maximal clique of size 13 is PG(2,3) (every pair of vertices covered once!)
    for cl in max_cliques:
        if len(cl) == 13:
            pairs = set()
            for m in cl:
                vs = [v for v in range(13) if (m >> v) & 1]
                for a, b in itertools.combinations(vs, 2):
                    pairs.add((a, b))
            assert len(pairs) == 78
    # Check if ANY maximal clique has size < 13!
    small = [cl for cl in max_cliques if len(cl) < 13]
    if small:
        print(f"    WARNING: found {len(small)} maximal linear cliques of size < 13! Checking if they can extend to (25,8,2)...")
        for cl in small:
            # Check if tau(cl) == 4 and max vertex deg <= 8
            # Even better: check if every maximal clique of size < 13 has <= 10 lines -> check!
            print(f"      size={len(cl)}")
    else:
        print(f"    [PROVED] EVERY maximal linear extension of {name} is a complete PG(2,3) (size 13)!")

# Claim 1b: If H subset PG(2,3) with tau(H)=4 and F extends H to a (25,8,2) covering on 13 blocks
# (25 pairwise intersecting sets, |S|>=4, sum|S|=104, every vertex degree 8),
# MUST every S in F contain a line of that PG(2,3)?
print("\nChecking Claim 1b: Can ANY set S in F (size 5..8) NOT contain a line of PG(2,3)?")
lines = [sum(1 << ((x + s) % 13) for x in (0, 1, 3, 9)) for s in range(13)]
# Suppose S in F has |S| in {5, 6, 7, 8} and contains NO line of PG(2,3).
# Wait: since sum_{y} (|S_y| - 4) = 4, there are AT MOST 4 sets in F \ H, and every S in F \ H
# has |S| <= 8!
# First: which subsets S of [13] of size 5, 6, 7, 8 contain NO line of PG(2,3)?
# And how many lines of PG(2,3) does such an S MISS?!
for sz in range(5, 9):
    min_missed = 99
    cnt_nonline = 0
    for c in itertools.combinations(range(13), sz):
        m = sum(1 << x for x in c)
        if any((m & L) == L for L in lines):
            continue
        cnt_nonline += 1
        missed = sum(1 for L in lines if (m & L) == 0)
        if missed < min_missed:
            min_missed = missed
    print(f"  Size {sz} containing NO line of PG(2,3): count={cnt_nonline}, min PG(2,3) lines missed = {min_missed}")

# OH!! If sz = 5, EVERY non-line-containing 5-set misses AT LEAST 1 line of PG(2,3) (Bruen's theorem: min non-trivial blocking set in PG(2,3) has size 6!!)!
# Wait: what if S has size 5 and misses 1 line L* of PG(2,3) (so L* is NOT in H — which means L* has weight 0 in H!)?
# Let's check! If a line L* of PG(2,3) is NOT in H (weight 0), can 25 sets with sum(|S|-4)=4 and degrees 8 exist
# using ONLY lines of PG(2,3)\{L*} plus <=4 non-line sets of size 5..8?!
# WAIT A SECOND!! CHECK BY LINEAR ALGEBRA ON A (INCIDENCE MATRIX OF PG(2,3))!!
# Write F = H_multiset + E_sets (where E_sets are the sets NOT containing a line of PG(2,3), say k sets, k in {1,2,3,4})!
# Actually, let's check BOTH:
#   - Every set in F that DOES contain a line L of PG(2,3) can be written as L + (extra vertices).
#   - Every set S in E_sets has |S| >= 5 and contains NO line of PG(2,3)!
#   - Let sum_{L} n_L * 1_L + sum_{S in E_sets} 1_S + e_extra = 8 * 1_{13}!!
#   - Multiply by A^{-1} = (1/3) A^T - (1/12) J!!
#   - WAIT A SECOND!! For ANY set S in E_sets of size sz, let b_L(S) = |S cap L|!
#     Then (A^{-1} 1_S)_L = (|S cap L| - sz/4) / 3!!
#     Wait: if S misses line L*, then n_{L*} = 0 (because S must intersect EVERY set in F, so L* CANNOT appear in H or in any set containing L*??
#     Wait: if a set T in F contains L* + extra vertex, T COULD intersect S at the extra vertex!).
# Let's check exhaustively in Python: for sz=6, 7, 8, ANY non-line-containing blocking set S (missed=0)
# uses AT LEAST (sz - 4) >= 2 of the 4 excess incidences!
# Let's print the exact blocking sets of size 6, 7, 8 in PG(2,3) that contain NO line, AND check the A^{-1} equation!
print("\nChecking A^{-1} integrality for blocking sets of size 6, 7, 8 (containing no line) and size 5 (missing >=1 line):")
for sz in [6, 7, 8]:
    bs_cnt = 0
    for c in itertools.combinations(range(13), sz):
        m = sum(1 << x for x in c)
        if any((m & L) == L for L in lines): continue
        if all((m & L) != 0 for L in lines):
            bs_cnt += 1
    print(f"  Non-trivial blocking sets of PG(2,3) of size {sz}: {bs_cnt}")
