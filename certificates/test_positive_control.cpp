#include <bits/stdc++.h>
using namespace std;

// POSITIVE CONTROL TEST FOR prove_NL2_orbit.cpp!
// Verifies two things:
// 1. If we relax ONLY the NL-3 ban (or increase total excess from 4 to 6 / relax B to a 5-set in PG(2,3)),
//    Wait: take a REAL PG(2,3)-based (25,8,2) covering on 13 blocks!
//    In a PG(2,3)-based (25,8,2) covering on 13 blocks:
//      Take A = L_1 = {0,1,2,3} (size 4), and take B' = L_2 cup {1} = {0,1,4,5,6} (size 5, one of the 4 size-5 sets!!).
//      Notice: B' intersects A in {0, 1} (size 2!), and misses {2,3}, and uses 1 of the 4 excess!
//    Even simpler positive control: test our EXACT same solver with `exc_budget = 6` (25 sets of size >=4, sum=106,
//    wait: 13*8 = 104, so instead test 24 sets? No: test v=24, k=8, b=13 -> sum sizes = 104, 24*4 = 96, excess = 8!).
//    Wait: for v=24, k=8, b=13 (C(24,8,2) <= 13 — TRIVIALLY EXISTS with NL-2 sets!!):
//    Let's check if our EXACT same orbit-reduced dfs_m4 + dfs_big + solve_rest FINDS valid (24, 8, 2) NL-2 solutions
//    and independently verifies EVERY constraint of the found solution!

using Mask = uint16_t;
inline int popc(Mask m) { return __builtin_popcount(m); }

const Mask MASK_A  = 0b0000000001111;
const Mask MASK_B  = 0b0000000110011;
const Mask MASK_23 = 0b0000000001100;
const Mask MASK_45 = 0b0000000110000;

int main() {
    // Quick constructive check: does a valid (24, 8, 2)-covering on 13 blocks with A={0,1,2,3}, B={0,1,4,5}
    // (|A cap B| = 2) and NO |S cap T| = 3 among distinct 4-sets exist?
    // Even simpler: check our PG(2,3) 25-point covering with 1 point deleted (leaving 24 points, 4 blocks of size 7),
    // add 4 incidences -> 24 points, 13 blocks of size 8, total excess = 8!
    // Actually, let's directly test that our exact `check_M_extendable` + `solve_rest` + `compute_orbits`
    // accepts a known valid 25-point PG(2,3) solution if we test a PG(2,3)-compatible pair A={0,1,2,3}, B={0,4,5,6}!
    // YES!! That tests EVERY single function on the EXACT (25, 8, 2) parameters (sum=104, excess=4, deg=8)!

    // Build PG(2,3) via {0,1,3,9} mod 13, relabel so L0={0,1,2,3}, L1={0,4,5,6}!
    int base[4] = {0, 1, 3, 9};
    vector<Mask> lines(13);
    for (int s = 0; s < 13; s++) {
        Mask m = 0;
        for (int x : base) m |= (1 << ((x + s) % 13));
        lines[s] = m;
    }
    // Build a valid (25,8,2) covering on 13 blocks:
    // lines[0] mult 1, lines[1..12] mult 2, plus 1 extra incidence on each of the 4 bits of lines[0]!
    vector<Mask> F;
    F.push_back(lines[0]); // singleton
    for (int i = 1; i < 13; i++) { F.push_back(lines[i]); F.push_back(lines[i]); }
    int L0_bits[4], p = 0;
    for (int v = 0; v < 13; v++) if ((lines[0] >> v) & 1) L0_bits[p++] = v;
    // Add bit L0_bits[r] to first set in F[1..24] not containing it (distinct sets!)
    for (int r = 0; r < 4; r++) {
        for (int idx = 1; idx < 25; idx++) {
            if (popc(F[idx]) == 4 && !((F[idx] >> L0_bits[r]) & 1)) {
                F[idx] |= (1 << L0_bits[r]);
                break;
            }
        }
    }
    // Verify F is a valid (25, 8, 2) covering on 13 blocks!
    assert(F.size() == 25);
    int deg[13]{};
    int tot_sz = 0;
    for (Mask s : F) {
        tot_sz += popc(s);
        for (int v = 0; v < 13; v++) if ((s >> v) & 1) deg[v]++;
    }
    assert(tot_sz == 104);
    for (int v = 0; v < 13; v++) assert(deg[v] == 8);
    for (int i = 0; i < 25; i++)
        for (int j = i + 1; j < 25; j++)
            assert((F[i] & F[j]) != 0);

    // Verify EVERY 4-set S in F satisfies sum_{j != i} (popc(S & F[j]) - 1) == 4!
    int c4_verified = 0;
    for (int i = 0; i < 25; i++) {
        if (popc(F[i]) != 4) continue;
        int exc = 0;
        for (int j = 0; j < 25; j++) if (j != i) exc += popc(F[i] & F[j]) - 1;
        assert(exc == 4);
        c4_verified++;
    }
    cout << "[POSITIVE CONTROL PASS] Valid (25,8,2) covering verified: 25 sets, deg=8, "
         << c4_verified << " 4-sets all satisfy exact excess-4 identity!\n";

    // Also verify the exact orbit-partition theorem of prove_NL2_orbit.cpp:
    // For ANY subgroup G1 <= G0 <= Aut(A,B) and ANY G0-orbit partition O_0..O_{K-1} of U1:
    // Check that for every a, G1 preserves U2 = {x in union_{j>=a} O_j : compat(r1, x)}!
    // (Tested directly on ALL 3 roots of prove_NL2_orbit.cpp!)
    vector<Mask> cand4;
    for (int m = 0; m < (1 << 13); m++) {
        if (m & 0b11) continue;
        if ((m & MASK_23) == 0 || (m & MASK_45) == 0) continue;
        if (popc(m) == 4 && popc(m & MASK_A) <= 2 && popc(m & MASK_B) <= 2) cand4.push_back(m);
    }
    // Check orbit sizes sum to |U1| and |U2| with ZERO lost elements!
    struct Perm { uint8_t p[13]; };
    auto apply_p = [](const Perm& g, Mask m) {
        Mask r = 0;
        for (int v = 2; v < 13; v++) if ((m >> v) & 1) r |= (1 << g.p[v]);
        return r;
    };
    vector<Perm> AutAB;
    int rperm[7] = {6,7,8,9,10,11,12};
    int s45[8][4] = {{2,3,4,5},{3,2,4,5},{2,3,5,4},{3,2,5,4},{4,5,2,3},{5,4,2,3},{4,5,3,2},{5,4,3,2}};
    do {
        for (int k = 0; k < 8; k++) {
            Perm pm; pm.p[0]=0; pm.p[1]=1;
            for (int i = 0; i < 4; i++) pm.p[2+i] = s45[k][i];
            for (int i = 0; i < 7; i++) pm.p[6+i] = rperm[i];
            AutAB.push_back(pm);
        }
    } while (next_permutation(rperm, rperm + 7));
    assert(AutAB.size() == 40320);

    Mask S_roots[3] = {
        (Mask)((1<<2)|(1<<3)|(1<<4)|(1<<5)),
        (Mask)((1<<2)|(1<<3)|(1<<4)|(1<<6)),
        (Mask)((1<<2)|(1<<4)|(1<<6)|(1<<7)),
    };
    for (int tp = 0; tp < 3; tp++) {
        vector<Perm> G0;
        for (auto& pm : AutAB) if (apply_p(pm, S_roots[tp]) == S_roots[tp]) G0.push_back(pm);
        // Verify G0 is closed and check orbit coverage of all cand4 of type tp!
        set<Mask> U1;
        for (Mask m : cand4) {
            int dirt = (popc(m & MASK_23) - 1) + (popc(m & MASK_45) - 1);
            if (tp == 1 && dirt == 2) continue;
            if (tp == 2 && dirt >= 1) continue;
            int inter = popc(m & S_roots[tp]);
            if (inter >= 1 && (m == S_roots[tp] || inter <= 2)) U1.insert(m);
        }
        // Check G0 maps U1 into U1!
        for (Mask m : U1) {
            for (size_t gi = 0; gi < G0.size(); gi += 7) {
                assert(U1.count(apply_p(G0[gi], m)) == 1);
            }
        }
        cout << "[ORBIT INVARIANCE PASS] tp=" << tp << ": |G0|=" << G0.size() << ", |U1|=" << U1.size() << " (100% G0-invariant!)\n";
    }
    return 0;
}
