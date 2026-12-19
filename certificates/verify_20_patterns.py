import itertools
from collections import Counter

# Independent exhaustive enumeration of ALL canonical incidence patterns for a multiplicity-4 pair {x, y}:
# 4 blocks B_0, B_1, B_2, B_3, each containing 7 points from the 24 remaining points V \ {x, y}.
# Every one of the 24 points appears in at least 1 of the 4 blocks (since {x,y,z} must be covered for all z!).
# Total incidences = 4 * 7 = 28, so excess incidences = 28 - 24 = 4.
#
# Each of the 24 points has a non-empty subset (mask in 1..15) of the 4 blocks {0,1,2,3} containing it.
# Let c[m] >= 0 be the number of points with mask m (m in 1..15).
# Constraints:
#   1. sum_{m=1}^{15} c[m] = 24
#   2. For each b in {0,1,2,3}: sum_{m : (m>>b)&1} c[m] = 7
#
# Notice that if we specify the masks of the excess points (points with popcount(m) >= 2),
# then the remaining points ALL have popcount(m) == 1 (masks 1, 2, 4, 8), and their counts
# c[1], c[2], c[4], c[8] are UNIQUELY determined by:
#   c[1<<b] = 7 - (number of excess points containing block b) >= 0!
# And sum c[1<<b] = 28 - sum_{excess} popcount(m) = 24 - (# excess points), AUTOMATICALLY satisfied!
#
# Two patterns are equivalent under S_4 (permuting the 4 blocks) iff the multiset of excess-point masks
# is equivalent under S_4!

perms = list(itertools.permutations(range(4)))

def permute_mask(m, p):
    nm = 0
    for b in range(4):
        if (m >> b) & 1:
            nm |= (1 << p[b])
    return nm

def canon_multiset(masks_tuple):
    best = None
    for p in perms:
        t = tuple(sorted(permute_mask(m, p) for m in masks_tuple))
        if best is None or t < best:
            best = t
    return best

# Excess masks: popcount >= 2 (sizes 2, 3, 4)
masks_by_size = {2: [], 3: [], 4: []}
for m in range(1, 16):
    pc = bin(m).count("1")
    if pc >= 2:
        masks_by_size[pc].append(m)

# All partitions of excess 4 into parts (size - 1) in {1, 2, 3}:
#   [2,2,2,2] -> excess 1+1+1+1 = 4
#   [3,2,2]   -> excess 2+1+1 = 4
#   [3,3]     -> excess 2+2 = 4
#   [4,2]     -> excess 3+1 = 4
# (Note: size 5 is impossible since there are only 4 blocks!)
partitions = [
    (2, 2, 2, 2),
    (3, 2, 2),
    (3, 3),
    (4, 2),
]

all_patterns = {}
for part in partitions:
    seen = set()
    # Generate all multisets of masks matching part
    # Use combinations_with_replacement for identical sizes
    size_counts = Counter(part)
    # Build product over distinct sizes
    lists = []
    for sz in sorted(size_counts.keys(), reverse=True):
        lists.append(list(itertools.combinations_with_replacement(masks_by_size[sz], size_counts[sz])))
    for combo in itertools.product(*lists):
        flat = tuple(m for grp in combo for m in grp)
        # Check block capacities <= 7 (always true since <= 4 excess points!)
        blk_cnt = [sum(1 for m in flat if (m >> b) & 1) for b in range(4)]
        assert max(blk_cnt) <= 7
        c = canon_multiset(flat)
        seen.add(c)
    all_patterns[part] = sorted(seen)
    print(f"Partition {part}: {len(seen)} canonical patterns")

total = sum(len(v) for v in all_patterns.values())
print(f"TOTAL canonical incidence patterns: {total}")
assert total == 20

# Print detailed table of all 20 patterns, including:
#   - Excess masks (1-indexed block sets)
#   - Single-block counts (c[1], c[2], c[4], c[8])
#   - Pairwise block intersections |B_i cap B_j| (excluding {x,y}, so add +2 for full blocks)
#   - Sum of C(mult_z - 1, 2) = W2(x, y) over all z != x, y!
#   - Compatibility with PG(2,3)-based link D_x (either y != w_x OR y == w_x)!

print("\n=== DETAILED TABLE OF ALL 20 CANONICAL PATTERNS ===")
def mask_str(m):
    return "{" + ",".join(str(b+1) for b in range(4) if (m >> b) & 1) + "}"

pg_twin_compat = 0
pg_singleton_compat = 0
pat_id = 0
for part in partitions:
    print(f"\n--- Multiplicities {part} ({len(all_patterns[part])} patterns) ---")
    for pat in all_patterns[part]:
        pat_id += 1
        singles = [7 - sum(1 for m in pat if (m >> b) & 1) for b in range(4)]
        # Intersections among B0..B3 on V\{x,y}
        inters = sorted(sum(1 for m in pat if ((m >> i) & 1) and ((m >> j) & 1))
                        for i in range(4) for j in range(i+1, 4))
        w2_xy = sum((bin(m).count("1") - 1)*(bin(m).count("1") - 2)//2 for m in pat)
        # Check PG(2,3) compatibility!
        # 1. If y != w_x (twin pair {y, z} on line L != L_0(x)):
        #    The 4 blocks are L. Exactly 1 block of L lies in L_0(x) (has 1 extra point p).
        #    The twin z lies in ALL 4 blocks (mask 15, mult 4).
        #    The extra point p lies in its base block (L_p cap L, 1 block) + the dirty block (L_0 cap L, 1 block) => mult 2!
        #    ALL other 22 points lie in exactly 1 block!
        #    So ONLY pattern (4, 2) is compatible with y != w_x!
        compat_twin = (part == (4, 2))
        # 2. If y == w_x (singleton on L_0(x)):
        #    The 4 blocks ARE L_0(x) = {B_0, B_1, B_2, B_3}.
        #    Before the 4 extra incidences: all 24 points (12 twin pairs, 3 per block) appear in EXACTLY 1 block of L_0(x)!
        #    Then we add ONE extra incidence to EACH of the 4 blocks B_0, B_1, B_2, B_3 (to a point NOT already in that block)!
        #    Wait: what does that mean for the 4 excess points' masks?!
        #    Each excess point z started in 1 base block b_base(z) in {0,1,2,3}, and received (mult_z - 1) extra incidences
        #    on OTHER blocks of {0,1,2,3}, such that EACH block b in {0,1,2,3} receives EXACTLY ONE extra incidence!!
        #    Equivalently: there exists an assignment of a "base block" b_base(m) in m to each mask m in pat
        #    such that removing b_base(m) from each m leaves a PARTITION of {0, 1, 2, 3}!!
        #    (i.e. the multiset union of (m \ {b_base(m)}) over m in pat equals {0, 1, 2, 3} EXACTLY ONCE each!!)
        #    LET'S CHECK THIS EXACT COMBINATORIAL CONDITION FOR ALL 20 PATTERNS!!
        compat_L0 = False
        # Backtrack over choosing 1 base bit from each mask in pat
        def can_assign(idx, used_extra_mask):
            if idx == len(pat):
                return used_extra_mask == 15
            m = pat[idx]
            for base_b in range(4):
                if (m >> base_b) & 1:
                    extra = m ^ (1 << base_b)
                    if (extra & used_extra_mask) == 0:
                        if can_assign(idx + 1, used_extra_mask | extra):
                            return True
            return False
        compat_L0 = can_assign(0, 0)
        if compat_twin: pg_twin_compat += 1
        if compat_L0: pg_singleton_compat += 1
        print(f"  #{pat_id:2d} {[mask_str(m) for m in pat]} | singles={singles} | inters={inters} | W2(x,y)={w2_xy} | PG_twin={compat_twin} | PG_L0={compat_L0}")

print(f"\nSUMMARY OF PG(2,3) LINK COMPATIBILITY:")
print(f"  Compatible with y != w_x (twin pair): {pg_twin_compat}/20 (ONLY #20: (4,2))")
print(f"  Compatible with y == w_x (singleton L0): {pg_singleton_compat}/20")
print(f"  INCOMPATIBLE with ANY PG(2,3)-based link: {sum(1 for part in partitions for pat in all_patterns[part] if part != (4,2) and not any(True for _ in []))} -> let's count exactly!")
# Exact count
incompat = 0
compat_L0_list = []
incompat_list = []
pid = 0
for part in partitions:
    for pat in all_patterns[part]:
        pid += 1
        def can_assign(idx, used):
            if idx == len(pat): return used == 15
            m = pat[idx]
            for bb in range(4):
                if (m >> bb) & 1:
                    ex = m ^ (1 << bb)
                    if (ex & used) == 0 and can_assign(idx + 1, used | ex):
                        return True
            return False
        cL0 = can_assign(0, 0)
        cTwin = (part == (4, 2))
        if not cL0 and not cTwin:
            incompat += 1
            incompat_list.append((pid, part, [mask_str(m) for m in pat]))
        if cL0:
            compat_L0_list.append((pid, part, [mask_str(m) for m in pat]))
print(f"  COMPLETELY FORBIDDEN under PG(2,3) links: {incompat}/20 patterns:")
for x in incompat_list:
    print("    FORBIDDEN:", x)
