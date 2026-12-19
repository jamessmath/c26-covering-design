import itertools
from collections import Counter

def verify_cover(path, v=26, k=9, t=3):
    blocks = []
    with open(path) as f:
        for line in f:
            line = line.strip()
            if not line or line.startswith('#'):
                continue
            b = tuple(sorted(int(x) for x in line.split()))
            assert len(b) == k, f"Block size {len(b)} != {k}"
            assert len(set(b)) == k, "Duplicate points in block"
            assert min(b) >= 1 and max(b) <= v, "Point out of range"
            blocks.append(b)
    # Check all triples
    triple_counts = Counter()
    for b in blocks:
        for tri in itertools.combinations(b, t):
            triple_counts[tri] += 1
    total_triples = 26 * 25 * 24 // 6
    missing = [tri for tri in itertools.combinations(range(1, v+1), t) if triple_counts[tri] == 0]
    print(f"File: {path}")
    print(f"Blocks: {len(blocks)}, Covered triples: {len(triple_counts)}/{total_triples}, Missing: {len(missing)}")
    # Point degrees
    pt_deg = Counter()
    pair_deg = Counter()
    for b in blocks:
        for x in b:
            pt_deg[x] += 1
        for p in itertools.combinations(b, 2):
            pair_deg[p] += 1
    print("Point degree distribution:", sorted(Counter(pt_deg.values()).items()))
    print("Pair multiplicity distribution:", sorted(Counter(pair_deg.values()).items()))
    print("Triple multiplicity distribution:", sorted(Counter(triple_counts.values()).items()))
    # Check block intersections
    inter = Counter()
    for i in range(len(blocks)):
        s1 = set(blocks[i])
        for j in range(i+1, len(blocks)):
            inter[len(s1 & set(blocks[j]))] += 1
    print("Block intersection distribution:", sorted(inter.items()))
    # Inspect a degree-13 link
    deg13_pts = [x for x, d in pt_deg.items() if d == 13]
    if deg13_pts:
        x0 = deg13_pts[0]
        link = [tuple(p for p in b if p != x0) for b in blocks if x0 in b]
        l_pt = Counter(p for b in link for p in b)
        l_pair = Counter(pr for b in link for pr in itertools.combinations(b, 2))
        l_inter = Counter(len(set(link[i]) & set(link[j])) for i in range(13) for j in range(i+1, 13))
        print(f"Link of deg-13 point {x0}:")
        print("  Link point degrees:", sorted(Counter(l_pt.values()).items()))
        print("  Link pair mults:", sorted(Counter(l_pair.values()).items()))
        print("  Link block intersections:", sorted(l_inter.items()))
    return len(missing) == 0

if __name__ == "__main__":
    ok = verify_cover("cover_26_9_3_39.txt")
    assert ok, "39-block cover FAILED verification!"
    print("39-block cover EXHAUSTIVELY VERIFIED!")
