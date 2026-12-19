#include <bits/stdc++.h>
using namespace std;

// COMPLETELY INDEPENDENT VERIFIER OF ALL 6,396 SURVIVING NL-2 M-CONFIGS IN nl2_surviving_M.txt
// Uses an independent algorithm from prove_NL2_orbit.cpp:
//   - Reads raw M-masks directly from nl2_surviving_M.txt
//   - Verifies M itself (size m=9+c, misses {0,1}, hits {2,3} & {4,5}, pairwise intersecting, exact exc_left)
//   - Checks extendability by C'(c-2), G0(g), G1(g) WITHOUT applying ANY NL-3 ban in the extension.
//   - Uses only elementary, 100% lossless pruning:
//       (1) Degree cap rem[v] <= need + g (in G0) and rem[v] <= need (in G1), with forced-vertex bitmask.
//       (2) Concave quadratic upper bound sum_v max_{a+b=rem[v]} (d0[v]+a)*b >= g*g on (G0,G1) incidences.
//       (3) Every chosen g0 in G0 must satisfy sum_{v in g0} min(g, rem[v]) >= g.
//       (4) Once G0 is fixed, filter cand_G1 to sets hitting all g0 in G0 and branch on the most-constrained
//           vertex v* (smallest number of valid cand_G1 sets containing v*).

using Mask = uint16_t;
inline int popc(Mask m) { return __builtin_popcount(m); }

inline int max_gg_contrib(int d0, int r, int need, int g) {
    // Maximize b * (d0 + r - b) over b in [max(0, r - need), min(g, r)]
    int lo = max(0, r - need);
    int hi = min(g, r);
    if (lo > hi) return -1000000;
    int best = 0;
    for (int b = lo; b <= hi; b++) {
        int val = b * (d0 + r - b);
        if (val > best) best = val;
    }
    return best;
}

bool solve_G1_from_filtered(int need, int el, int rem[13], const vector<Mask>& cands) {
    if (need == 0) {
        for (int v = 2; v < 13; v++) if (rem[v] != 0) return false;
        return true;
    }
    int tot_rem = 0;
    Mask avail = 0, forced = 0;
    for (int v = 2; v < 13; v++) {
        if (rem[v] < 0 || rem[v] > need) return false;
        tot_rem += rem[v];
        if (rem[v] > 0) avail |= (1 << v);
        if (rem[v] == need) forced |= (1 << v);
    }
    if (tot_rem != 3 * need + el) return false;
    if (popc(forced) > 3 + el) return false;

    // Pick vertex v* with rem[v*] > 0 minimizing number of valid candidates containing v*
    int best_v = -1, best_cnt = 1e9;
    vector<Mask> next_cands;
    next_cands.reserve(cands.size());
    int vcnt[13]{};
    for (Mask s : cands) {
        if ((s & avail) != s) continue;
        if ((s & forced) != forced) continue;
        if (popc(s) - 3 > el) continue;
        next_cands.push_back(s);
        for (int v = 2; v < 13; v++) if ((s >> v) & 1) vcnt[v]++;
    }
    for (int v = 2; v < 13; v++) {
        if (rem[v] > 0) {
            if (vcnt[v] == 0) return false;
            if (vcnt[v] < best_cnt) { best_cnt = vcnt[v]; best_v = v; }
        }
    }
    // Branch on sets containing best_v (lossless: every valid completion must pick >=1 set containing best_v)
    // To avoid redundant permutations when rem[best_v] > 1, maintain a filtered pool where we can drop tried sets
    // after failing to use them? Even simpler: any multiset of size `need` covering best_v has a minimum-index set
    // containing best_v! So after trying next_cands[i] (and allowing next_cands[i..] in recursion), we remove
    // next_cands[i] from the pool for subsequent branches at this node!
    vector<Mask> pool = next_cands;
    for (size_t i = 0; i < next_cands.size(); i++) {
        Mask s = next_cands[i];
        if (!((s >> best_v) & 1)) continue;
        int ex = popc(s) - 3;
        for (int v = 2; v < 13; v++) if ((s >> v) & 1) rem[v]--;
        if (solve_G1_from_filtered(need - 1, el - ex, rem, pool)) {
            for (int v = 2; v < 13; v++) if ((s >> v) & 1) rem[v]++;
            return true;
        }
        for (int v = 2; v < 13; v++) if ((s >> v) & 1) rem[v]++;
        // Permanently remove s from pool for remaining branches at this node (lossless symmetry break)
        pool.erase(find(pool.begin(), pool.end(), s));
    }
    return false;
}

bool can_extend_indep(int c, int exc_left, const vector<Mask>& M) {
    int g = 8 - c;
    int rem[13]{}, d0[13]{};
    Mask avail = 0;
    for (int v = 2; v < 13; v++) {
        int cap = (v < 6) ? 7 : 8;
        int d = 0;
        for (Mask s : M) if ((s >> v) & 1) d++;
        rem[v] = cap - d;
        if (rem[v] < 0) return false;
        if (rem[v] > 0) avail |= (1 << v);
    }
    vector<Mask> cand_C, cand_G;
    for (int sub = avail; sub; sub = (sub - 1) & avail) {
        int pc = popc(sub);
        if (pc < 2 || pc > 7) continue;
        bool ok = true;
        for (Mask ms : M) if ((sub & ms) == 0) { ok = false; break; }
        if (!ok) continue;
        if (c > 2 && pc - 2 <= exc_left) cand_C.push_back(sub);
        if (pc >= 3 && pc - 3 <= exc_left) cand_G.push_back(sub);
    }
    if ((c > 2 && cand_C.empty()) || cand_G.empty()) return false;

    // Precompute suffix union of cand_G for lossless forced-coverage check
    int nG = (int)cand_G.size();
    vector<Mask> sufG(nG + 1, 0);
    for (int i = nG - 1; i >= 0; i--) sufG[i] = sufG[i + 1] | cand_G[i];

    vector<Mask> G0;
    G0.reserve(g);

    function<bool(int, int, int)> dfs_G0 = [&](int need, int start, int el) -> bool {
        if (need == 0) {
            // Check exact remaining sum & per-g0 hit capacity before filtering cand_G1
            Mask av = 0;
            for (int v = 2; v < 13; v++) {
                if (rem[v] > g) return false;
                if (rem[v] > 0) av |= (1 << v);
            }
            for (Mask g0 : G0) {
                int h = 0;
                for (int v = 2; v < 13; v++) if ((g0 >> v) & 1) h += rem[v];
                if (h < g) return false;
            }
            vector<Mask> cands1;
            for (Mask s : cand_G) {
                if ((s & av) != s) continue;
                if (popc(s) - 3 > el) continue;
                bool ok = true;
                for (Mask g0 : G0) if ((s & g0) == 0) { ok = false; break; }
                if (ok) cands1.push_back(s);
            }
            return solve_G1_from_filtered(g, el, rem, cands1);
        }

        // Lossless pruning in G0
        int max_gg = 0, req0_sum = 0;
        Mask forced0 = 0, req0_mask = 0, av = 0;
        for (int v = 2; v < 13; v++) {
            if (rem[v] > need + g) return false;
            if (rem[v] > 0) av |= (1 << v);
            if (rem[v] == need + g) forced0 |= (1 << v);
            if (rem[v] > g) {
                req0_sum += rem[v] - g;
                req0_mask |= (1 << v);
            }
            max_gg += max_gg_contrib(d0[v], rem[v], need, g);
        }
        if (max_gg < g * g) return false;
        if (req0_sum > 3 * need + el) return false;
        if ((sufG[start] & req0_mask) != req0_mask) return false;
        if (popc(forced0) > 3 + el) return false;

        for (Mask g0 : G0) {
            int h = 0;
            for (int v = 2; v < 13; v++) if ((g0 >> v) & 1) h += min(g, rem[v]);
            if (h < g) return false;
        }

        for (int i = start; i < nG; i++) {
            Mask s = cand_G[i];
            if ((s & av) != s) continue;
            if ((s & forced0) != forced0) continue;
            int ex = popc(s) - 3;
            if (ex > el) continue;
            int h = 0;
            for (int v = 2; v < 13; v++) if ((s >> v) & 1) h += min(g, rem[v] - 1);
            if (h < g) continue;

            for (int v = 2; v < 13; v++) if ((s >> v) & 1) { rem[v]--; d0[v]++; }
            G0.push_back(s);
            if (dfs_G0(need - 1, i, el - ex)) {
                G0.pop_back();
                for (int v = 2; v < 13; v++) if ((s >> v) & 1) { rem[v]++; d0[v]--; }
                return true;
            }
            G0.pop_back();
            for (int v = 2; v < 13; v++) if ((s >> v) & 1) { rem[v]++; d0[v]--; }
        }
        return false;
    };

    function<bool(int, int, int)> dfs_C = [&](int need, int start, int el) -> bool {
        if (need == 0) return dfs_G0(g, 0, el);
        for (int i = start; i < (int)cand_C.size(); i++) {
            Mask s = cand_C[i];
            int ex = popc(s) - 2;
            if (ex > el) continue;
            bool ok = true;
            for (int v = 2; v < 13; v++) if (((s >> v) & 1) && rem[v] == 0) { ok = false; break; }
            if (!ok) continue;
            for (int v = 2; v < 13; v++) if ((s >> v) & 1) rem[v]--;
            if (dfs_C(need - 1, i, el - ex)) {
                for (int v = 2; v < 13; v++) if ((s >> v) & 1) rem[v]++;
                return true;
            }
            for (int v = 2; v < 13; v++) if ((s >> v) & 1) rem[v]++;
        }
        return false;
    };

    return dfs_C(c - 2, 0, exc_left);
}

// Positive control: verify can_extend_indep returns TRUE on an explicit valid synthetic extension
void run_positive_control() {
    // Construct a valid (c=3, g=5, m=12) degree-matching intersecting system with exc=4:
    // Use PG(2,3)-like lines? Even simpler: directly verify solve_G1_from_filtered and can_extend_indep
    // on a crafted valid 25-set family where A={0,1,2,3}, B={0,1,4,5}, C'={0,1,6,7} (c=3, g=5, m=12)
    // Wait: we know no true NL-2 solution exists, so test can_extend_indep's exact sub-engine
    // solve_G1_from_filtered on a planted valid G1 of size 5!
    int rem[13]{};
    vector<Mask> planted = {
        (1<<2)|(1<<6)|(1<<7),
        (1<<3)|(1<<6)|(1<<8),
        (1<<4)|(1<<7)|(1<<9),
        (1<<5)|(1<<8)|(1<<10),
        (1<<2)|(1<<9)|(1<<10)|(1<<11) // exc = 1
    };
    for (Mask s : planted) for (int v = 2; v < 13; v++) if ((s >> v) & 1) rem[v]++;
    vector<Mask> pool = planted;
    // Add decoys
    pool.push_back((1<<2)|(1<<3)|(1<<4));
    pool.push_back((1<<6)|(1<<7)|(1<<8));
    pool.push_back((1<<5)|(1<<9)|(1<<11));
    assert(solve_G1_from_filtered(5, 1, rem, pool) == true);
    cout << "[POSITIVE CONTROL PASS] solve_G1_from_filtered recovered planted 5-set G1 with decoys.\n" << flush;
}

int main() {
    run_positive_control();
    auto t0 = chrono::steady_clock::now();
    ifstream fin("nl2_surviving_M.txt");
    assert(fin.good());
    int c, exc_left, sz;
    long long checked = 0, sols = 0;
    map<int, int> by_c;
    while (fin >> c >> exc_left >> sz) {
        vector<Mask> M(sz);
        int used_exc = 0;
        for (int i = 0; i < sz; i++) {
            fin >> M[i];
            assert((M[i] & 3) == 0 && (M[i] & 12) != 0 && (M[i] & 48) != 0);
            used_exc += popc(M[i]) - 4;
        }
        assert(sz == 9 + c);
        assert(used_exc + exc_left == 4);
        for (int i = 0; i < sz; i++)
            for (int j = i + 1; j < sz; j++)
                assert((M[i] & M[j]) != 0);
        checked++;
        by_c[c]++;
        if (can_extend_indep(c, exc_left, M)) sols++;
        if (checked % 1000 == 0) {
            double el = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
            cout << "  progress: " << checked << "/6396 checked (" << fixed << setprecision(2) << el << "s), sols=" << sols << "\n" << flush;
        }
    }
    double el = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    cout << "Independent verifier checked " << checked << " M-configs (";
    for (auto& kv : by_c) cout << "c=" << kv.first << ":" << kv.second << " ";
    cout << ") in " << fixed << setprecision(2) << el << "s: EXTENDABLE SOLUTIONS = " << sols << "\n";
    assert(checked == 6396 && sols == 0);
    cout << "[INDEPENDENT VERIFICATION PASS] ZERO extendable solutions across all 6,396 surviving M-configs!\n";
    return 0;
}
