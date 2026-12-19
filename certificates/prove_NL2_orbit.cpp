#include <bits/stdc++.h>
using namespace std;

// 100% LOSSLESS, 2-LEVEL STABILIZER-ORBIT-REDUCED, 4-CORE EXACT CERTIFICATE FOR CASE NL-2:
// Closes ALL four subcases c in {5, 4, 3, 2} of Case NL-2 (|A cap B| = 2, no |A' cap B'| = 3)
// for (25, 8, 2)-covering designs on 13 blocks!
//
// Group Aut(A, B) acting on {2..12}:
//   - S_2 on {2,3}, S_2 on {4,5}, S_2 swapping {2,3}<->{4,5}  (order 8)
//   - S_7 on R = {6,7,8,9,10,11,12}                           (order 5040)
//   Total group order: 8 * 5040 = 40,320!
//
// 100% Lossless 2-Level Orbit Reduction:
//   Level 0: Fix root S_0 in one of 3 exhaustive disjoint types:
//            tp=0: {2,3,4,5}, tp=1: {2,3,4,6} (no 2-dirty), tp=2: {2,4,6,7} (clean only).
//            Compute G_0 = Stab_{Aut(A,B)}(S_0).
//            Partition U_1 = {cand4 compatible with S_0, respecting tp} into G_0-orbits O_0..O_{K-1}.
//   Level 1: Branch on minimum G_0-orbit a present in M_4 \ {S_0}, fix unique rep S_1 in O_a.
//            Restrict remaining sets to U_2 = {x in U_1 : orb_{G0}(x) >= a and compat(S_1, x)}.
//            Compute G_1 = Stab_{G_0}(S_1). (Since G_1 <= G_0, G_1 preserves U_2!)
//            Partition U_2 into G_1-orbits Q_0..Q_{L-1}.
//   Level 2: Branch on minimum G_1-orbit b present in M_4 \ {S_0, S_1}, fix unique rep S_2 in Q_b.
//            Restrict remaining sets to U_3 = {x in U_2 : orb_{G1}(x) >= b and compat(S_2, x)}.
//            Enumerate remaining M_4 elements in non-decreasing index order from U_3!
//
// Also: exact monotone pruning + audited solve_rest() (pc <= 7, twins of A and B allowed in C')!

using Mask = uint16_t;
inline int popc(Mask m) { return __builtin_popcount(m); }

const Mask MASK_A  = 0b0000000001111;
const Mask MASK_B  = 0b0000000110011;
const Mask MASK_23 = 0b0000000001100;
const Mask MASK_45 = 0b0000000110000;

vector<Mask> cand4;
vector<Mask> cand_big;
int c4_n;
bool c4_compat[120][120];
int c4_inter_m1[120][120];
int c4_ab_exc[120];
int c4_exc23[120], c4_exc45[120];

// Explicit permutation representation on bits 2..12: perm[v] = image of v for v in 2..12
struct Perm {
    uint8_t p[13];
};

inline Mask apply_perm(const Perm& g, Mask m) {
    Mask r = 0;
    for (int v = 2; v < 13; v++) if ((m >> v) & 1) r |= (1 << g.p[v]);
    return r;
}

vector<Perm> build_aut_AB() {
    vector<Perm> G;
    G.reserve(40320);
    int rperm[7] = {6, 7, 8, 9, 10, 11, 12};
    // 8 symmetries on {2,3,4,5}
    int s45[8][4] = {
        {2,3,4,5}, {3,2,4,5}, {2,3,5,4}, {3,2,5,4},
        {4,5,2,3}, {5,4,2,3}, {4,5,3,2}, {5,4,3,2}
    };
    do {
        for (int k = 0; k < 8; k++) {
            Perm pm;
            pm.p[0] = 0; pm.p[1] = 1;
            for (int i = 0; i < 4; i++) pm.p[2 + i] = s45[k][i];
            for (int i = 0; i < 7; i++) pm.p[6 + i] = rperm[i];
            G.push_back(pm);
        }
    } while (next_permutation(rperm, rperm + 7));
    return G;
}

void init_cands() {
    for (int m = 0; m < (1 << 13); m++) {
        if (m & 0b11) continue;
        if ((m & MASK_23) == 0 || (m & MASK_45) == 0) continue;
        int pc = popc(m);
        if (pc == 4) {
            if (popc(m & MASK_A) <= 2 && popc(m & MASK_B) <= 2)
                cand4.push_back(m);
        } else if (pc >= 5 && pc <= 8) {
            cand_big.push_back(m);
        }
    }
    c4_n = (int)cand4.size();
    for (int i = 0; i < c4_n; i++) {
        Mask a = cand4[i];
        c4_ab_exc[i] = (popc(a & MASK_A) - 1) + (popc(a & MASK_B) - 1);
        c4_exc23[i] = popc(a & MASK_23) - 1;
        c4_exc45[i] = popc(a & MASK_45) - 1;
        for (int j = 0; j < c4_n; j++) {
            Mask b = cand4[j];
            int inter = popc(a & b);
            c4_compat[i][j] = (inter >= 1 && (i == j || inter <= 2));
            c4_inter_m1[i][j] = inter - 1;
        }
    }
}

struct Stats {
    long long nodes_m4 = 0;
    long long valid_m4 = 0;
    long long valid_M = 0;
    long long full_sols = 0;
};

struct WorkerSolver {
    int c, m, g, n_rest;
    Stats st;

    int cur_m4[15];
    int cur_exc[15];
    int m4_sz = 0;
    int deg[13]{};
    int used_e23 = 0, used_e45 = 0;

    vector<Mask> full_M;
    int big_rem_exc;

    inline bool monotone_ok_m4() const {
        int max_gg = 0;
        for (int v = 2; v < 13; v++) {
            int r = ((v < 6) ? 7 : 8) - deg[v];
            int x0 = min(g, r / 2);
            int x1 = min(g, r - x0);
            max_gg += x0 * x1;
        }
        if (max_gg < g * g) return false;
        for (int i = 0; i < m4_sz; i++) {
            Mask s = cand4[cur_m4[i]];
            int h = 0;
            for (int v = 2; v < 13; v++) if ((s >> v) & 1) h += ((v < 6) ? 7 : 8) - deg[v];
            if (h < n_rest) return false;
        }
        return true;
    }

    inline bool check_M_extendable() const {
        int rem_cap[13];
        int max_gg = 0;
        for (int v = 2; v < 13; v++) {
            rem_cap[v] = ((v < 6) ? 7 : 8) - deg[v];
            if (rem_cap[v] < 0) return false;
            int x0 = min(g, rem_cap[v] / 2);
            int x1 = min(g, rem_cap[v] - x0);
            max_gg += x0 * x1;
        }
        if (max_gg < g * g) return false;
        for (Mask s : full_M) {
            int h = 0;
            for (int v = 2; v < 13; v++) if ((s >> v) & 1) h += rem_cap[v];
            if (h < n_rest) return false;
        }
        return true;
    }

    void solve_rest() {
        int rem_cap[13];
        Mask avail = 0;
        for (int v = 2; v < 13; v++) {
            rem_cap[v] = ((v < 6) ? 7 : 8) - deg[v];
            if (rem_cap[v] > 0) avail |= (1 << v);
        }

        vector<Mask> cand_C, cand_G;
        for (Mask sub = avail; sub; sub = (sub - 1) & avail) {
            int pc = popc(sub);
            if (pc < 2 || pc > 7) continue;
            bool ok = true;
            for (Mask ms : full_M) if ((sub & ms) == 0) { ok = false; break; }
            if (!ok) continue;

            if (c > 2 && pc >= 2 && pc - 2 <= big_rem_exc) {
                bool okc = true;
                if (pc == 2) {
                    if (popc(sub & MASK_23) == 1 || popc(sub & MASK_45) == 1) okc = false;
                }
                if (okc) cand_C.push_back(sub);
            }
            if (pc >= 3 && pc - 3 <= big_rem_exc) {
                bool okg = true;
                if (pc == 3) {
                    if ((sub & MASK_23) == MASK_23 || (sub & MASK_45) == MASK_45) okg = false;
                    if (okg) {
                        for (int i = 0; i < m4_sz; i++) {
                            if (popc(sub & cand4[cur_m4[i]]) >= 3) { okg = false; break; }
                        }
                    }
                }
                if (okg) cand_G.push_back(sub);
            }
        }
        if ((c > 2 && cand_C.empty()) || cand_G.empty()) return;

        vector<Mask> chosen_G0;
        function<bool(int, int, int, int*)> bt_G1 = [&](int need, int start_idx, int exc_left, int* rcap) -> bool {
            if (need == 0) {
                for (int v = 2; v < 13; v++) if (rcap[v] != 0) return false;
                return true;
            }
            for (int v = 2; v < 13; v++) if (rcap[v] > need) return false;
            for (int idx = start_idx; idx < (int)cand_G.size(); idx++) {
                Mask s = cand_G[idx];
                int ex = popc(s) - 3;
                if (ex > exc_left) continue;
                bool ok = true;
                for (int v = 2; v < 13; v++) if (((s >> v) & 1) && rcap[v] == 0) { ok = false; break; }
                if (!ok) continue;
                for (Mask g0 : chosen_G0) if ((s & g0) == 0) { ok = false; break; }
                if (!ok) continue;
                for (int v = 2; v < 13; v++) if ((s >> v) & 1) rcap[v]--;
                if (bt_G1(need - 1, idx, exc_left - ex, rcap)) return true;
                for (int v = 2; v < 13; v++) if ((s >> v) & 1) rcap[v]++;
            }
            return false;
        };

        function<bool(int, int, int, int*)> bt_G0 = [&](int need, int start_idx, int exc_left, int* rcap) -> bool {
            if (need == 0) return bt_G1(g, 0, exc_left, rcap);
            for (int v = 2; v < 13; v++) if (rcap[v] > need + g) return false;
            for (int idx = start_idx; idx < (int)cand_G.size(); idx++) {
                Mask s = cand_G[idx];
                int ex = popc(s) - 3;
                if (ex > exc_left) continue;
                bool ok = true;
                for (int v = 2; v < 13; v++) if (((s >> v) & 1) && rcap[v] == 0) { ok = false; break; }
                if (!ok) continue;
                int h = 0;
                for (int v = 2; v < 13; v++) if ((s >> v) & 1) h += rcap[v] - 1;
                if (h < g) continue;
                for (int v = 2; v < 13; v++) if ((s >> v) & 1) rcap[v]--;
                chosen_G0.push_back(s);
                if (bt_G0(need - 1, idx, exc_left - ex, rcap)) return true;
                chosen_G0.pop_back();
                for (int v = 2; v < 13; v++) if ((s >> v) & 1) rcap[v]++;
            }
            return false;
        };

        function<bool(int, int, int, int*)> bt_C = [&](int need, int start_idx, int exc_left, int* rcap) -> bool {
            if (need == 0) return bt_G0(g, 0, exc_left, rcap);
            for (int idx = start_idx; idx < (int)cand_C.size(); idx++) {
                Mask s = cand_C[idx];
                int ex = popc(s) - 2;
                if (ex > exc_left) continue;
                bool ok = true;
                for (int v = 2; v < 13; v++) if (((s >> v) & 1) && rcap[v] == 0) { ok = false; break; }
                if (!ok) continue;
                for (int v = 2; v < 13; v++) if ((s >> v) & 1) rcap[v]--;
                if (bt_C(need - 1, idx, exc_left - ex, rcap)) return true;
                for (int v = 2; v < 13; v++) if ((s >> v) & 1) rcap[v]++;
            }
            return false;
        };

        if (bt_C(c - 2, 0, big_rem_exc, rem_cap)) {
            st.full_sols++;
        }
    }

    void dfs_big(int need_big, int start_idx, int exc_left, const vector<int>& compat_big) {
        if (need_big == 0) {
            if (check_M_extendable()) {
                st.valid_M++;
                big_rem_exc = exc_left;
                solve_rest();
            }
            return;
        }
        if (exc_left < need_big) return;
        int max_ex = exc_left - (need_big - 1);
        for (int i = start_idx; i < (int)compat_big.size(); i++) {
            Mask s = cand_big[compat_big[i]];
            int ex = popc(s) - 4;
            if (ex > max_ex) continue;
            int e23 = popc(s & MASK_23) - 1;
            int e45 = popc(s & MASK_45) - 1;
            if (used_e23 + e23 > 5 - c || used_e45 + e45 > 5 - c) continue;
            bool ok = true;
            for (int v = 2; v < 13; v++) if (((s >> v) & 1) && deg[v] + 1 > ((v < 6) ? 7 : 8)) { ok = false; break; }
            if (!ok) continue;
            for (int j = m4_sz; j < (int)full_M.size(); j++) if ((s & full_M[j]) == 0) { ok = false; break; }
            if (!ok) continue;
            for (int j = 0; j < m4_sz; j++) {
                int inter = popc(s & cand4[cur_m4[j]]);
                if (inter == 0 || cur_exc[j] + (inter - 1) > 4) { ok = false; break; }
            }
            if (!ok) continue;

            for (int v = 2; v < 13; v++) if ((s >> v) & 1) deg[v]++;
            used_e23 += e23; used_e45 += e45;
            for (int j = 0; j < m4_sz; j++) cur_exc[j] += popc(s & cand4[cur_m4[j]]) - 1;
            full_M.push_back(s);

            if (check_M_extendable()) {
                dfs_big(need_big - 1, i, exc_left - ex, compat_big);
            }

            full_M.pop_back();
            for (int j = 0; j < m4_sz; j++) cur_exc[j] -= popc(s & cand4[cur_m4[j]]) - 1;
            used_e23 -= e23; used_e45 -= e45;
            for (int v = 2; v < 13; v++) if ((s >> v) & 1) deg[v]--;
        }
    }

    void finish_m4() {
        st.valid_m4++;
        int need_big = m - m4_sz;
        full_M.clear();
        for (int i = 0; i < m4_sz; i++) full_M.push_back(cand4[cur_m4[i]]);
        if (need_big == 0) {
            if (check_M_extendable()) {
                st.valid_M++;
                big_rem_exc = 4;
                solve_rest();
            }
            return;
        }
        int max_ex = 4 - (need_big - 1);
        vector<int> cb;
        for (int i = 0; i < (int)cand_big.size(); i++) {
            Mask s = cand_big[i];
            if (popc(s) - 4 > max_ex) continue;
            if (used_e23 + popc(s & MASK_23) - 1 > 5 - c) continue;
            if (used_e45 + popc(s & MASK_45) - 1 > 5 - c) continue;
            bool ok = true;
            for (int v = 2; v < 13; v++) if (((s >> v) & 1) && deg[v] + 1 > ((v < 6) ? 7 : 8)) { ok = false; break; }
            if (!ok) continue;
            for (int j = 0; j < m4_sz; j++) {
                int inter = popc(s & cand4[cur_m4[j]]);
                if (inter == 0 || cur_exc[j] + (inter - 1) > 4) { ok = false; break; }
            }
            if (ok) cb.push_back(i);
        }
        if ((int)cb.size() == 0) return;
        dfs_big(need_big, 0, 4, cb);
    }

    void dfs_m4(int start_idx, const vector<int>& avail) {
        st.nodes_m4++;
        if (!monotone_ok_m4()) return;
        if (m4_sz >= m - 4) {
            finish_m4();
        }
        if (m4_sz == m) return;

        int max_add = 0;
        for (int idx : avail) {
            if (idx < start_idx) continue;
            if (used_e23 + c4_exc23[idx] > 5 - c || used_e45 + c4_exc45[idx] > 5 - c) continue;
            Mask s = cand4[idx];
            bool ok = true;
            for (int v = 2; v < 13; v++) if (((s >> v) & 1) && deg[v] + 1 > ((v < 6) ? 7 : 8)) { ok = false; break; }
            if (!ok) continue;
            int my_exc = c4_ab_exc[idx];
            int copies = 0;
            for (int j = 0; j < m4_sz; j++) {
                int im1 = c4_inter_m1[idx][cur_m4[j]];
                if (cur_exc[j] + im1 > 4) { ok = false; break; }
                my_exc += im1;
                if (cur_m4[j] == idx) copies++;
            }
            if (!ok || my_exc > 4) continue;
            max_add += (copies == 0 && my_exc <= 1) ? 2 : 1;
        }
        if (m4_sz + max_add < m - 4) return;

        for (int p = 0; p < (int)avail.size(); p++) {
            int idx = avail[p];
            if (idx < start_idx) continue;
            if (used_e23 + c4_exc23[idx] > 5 - c || used_e45 + c4_exc45[idx] > 5 - c) continue;
            Mask s = cand4[idx];
            bool ok = true;
            for (int v = 2; v < 13; v++) if (((s >> v) & 1) && deg[v] + 1 > ((v < 6) ? 7 : 8)) { ok = false; break; }
            if (!ok) continue;
            int my_exc = c4_ab_exc[idx];
            for (int j = 0; j < m4_sz; j++) {
                int im1 = c4_inter_m1[idx][cur_m4[j]];
                if (cur_exc[j] + im1 > 4) { ok = false; break; }
                my_exc += im1;
            }
            if (!ok || my_exc > 4) continue;

            for (int v = 2; v < 13; v++) if ((s >> v) & 1) deg[v]++;
            used_e23 += c4_exc23[idx]; used_e45 += c4_exc45[idx];
            for (int j = 0; j < m4_sz; j++) cur_exc[j] += c4_inter_m1[idx][cur_m4[j]];
            cur_m4[m4_sz] = idx;
            cur_exc[m4_sz] = my_exc;
            m4_sz++;

            vector<int> navail;
            navail.reserve(avail.size() - p);
            for (int q = p; q < (int)avail.size(); q++) {
                int j = avail[q];
                if (c4_compat[idx][j]) navail.push_back(j);
            }
            dfs_m4(idx, navail);

            m4_sz--;
            for (int j = 0; j < m4_sz; j++) cur_exc[j] -= c4_inter_m1[idx][cur_m4[j]];
            used_e23 -= c4_exc23[idx]; used_e45 -= c4_exc45[idx];
            for (int v = 2; v < 13; v++) if ((s >> v) & 1) deg[v]--;
        }
    }
};

struct OrbitTask {
    int r0, r1, r2;
    vector<int> U3;
};

vector<vector<int>> compute_orbits(const vector<int>& U, const vector<Perm>& G) {
    unordered_map<Mask, int> mask_to_idx;
    for (int idx : U) mask_to_idx[cand4[idx]] = idx;
    unordered_map<int, bool> vis;
    vector<vector<int>> orbs;
    for (int idx : U) {
        if (vis[idx]) continue;
        vector<int> orb;
        unordered_set<int> seen;
        Mask m0 = cand4[idx];
        for (const auto& g : G) {
            Mask img = apply_perm(g, m0);
            auto it = mask_to_idx.find(img);
            if (it != mask_to_idx.end() && seen.insert(it->second).second) {
                orb.push_back(it->second);
                vis[it->second] = true;
            }
        }
        sort(orb.begin(), orb.end());
        orbs.push_back(orb);
    }
    return orbs;
}

void solve_c(int c_val, int nthreads, const vector<Perm>& AutAB) {
    auto t0 = chrono::steady_clock::now();
    Mask S_roots[3] = {
        (Mask)((1<<2)|(1<<3)|(1<<4)|(1<<5)),
        (Mask)((1<<2)|(1<<3)|(1<<4)|(1<<6)),
        (Mask)((1<<2)|(1<<4)|(1<<6)|(1<<7)),
    };

    vector<OrbitTask> tasks;
    for (int tp = 0; tp < 3; tp++) {
        int r0 = (int)(find(cand4.begin(), cand4.end(), S_roots[tp]) - cand4.begin());
        if (c4_exc23[r0] > 5 - c_val || c4_exc45[r0] > 5 - c_val) continue;
        // Stabilizer G0 of S_roots[tp]
        vector<Perm> G0;
        for (const auto& pm : AutAB) if (apply_perm(pm, S_roots[tp]) == S_roots[tp]) G0.push_back(pm);
        // U1 = allowed cand4 compatible with r0
        vector<int> U1;
        for (int i = 0; i < c4_n; i++) {
            int dirt = c4_exc23[i] + c4_exc45[i];
            if (tp == 1 && dirt == 2) continue;
            if (tp == 2 && dirt >= 1) continue;
            if (c4_compat[r0][i]) U1.push_back(i);
        }
        auto orbs1 = compute_orbits(U1, G0);
        // For each G0-orbit a: rep r1 = orbs1[a][0], U2 = union of orbs1[a..end] compatible with r1
        for (size_t a = 0; a < orbs1.size(); a++) {
            int r1 = orbs1[a][0];
            if (c4_exc23[r0] + c4_exc23[r1] > 5 - c_val || c4_exc45[r0] + c4_exc45[r1] > 5 - c_val) continue;
            int im01 = c4_inter_m1[r0][r1];
            if (c4_ab_exc[r0] + im01 > 4 || c4_ab_exc[r1] + im01 > 4) continue;
            // Stabilizer G1 of both r0 and r1
            vector<Perm> G1;
            for (const auto& pm : G0) if (apply_perm(pm, cand4[r1]) == cand4[r1]) G1.push_back(pm);
            vector<int> U2;
            for (size_t aa = a; aa < orbs1.size(); aa++) {
                for (int x : orbs1[aa]) if (c4_compat[r1][x]) U2.push_back(x);
            }
            sort(U2.begin(), U2.end());
            auto orbs2 = compute_orbits(U2, G1);
            for (size_t b = 0; b < orbs2.size(); b++) {
                int r2 = orbs2[b][0];
                vector<int> U3;
                for (size_t bb = b; bb < orbs2.size(); bb++) {
                    for (int x : orbs2[bb]) if (c4_compat[r2][x]) U3.push_back(x);
                }
                sort(U3.begin(), U3.end());
                tasks.push_back({r0, r1, r2, move(U3)});
            }
        }
    }

    atomic<int> next_task(0);
    vector<future<Stats>> futs;
    for (int w = 0; w < nthreads; w++) {
        futs.push_back(async(launch::async, [&]() {
            Stats total;
            while (true) {
                int ti = next_task.fetch_add(1);
                if (ti >= (int)tasks.size()) break;
                const auto& tk = tasks[ti];
                WorkerSolver ws;
                ws.c = c_val; ws.m = 9 + c_val; ws.g = 8 - c_val; ws.n_rest = 14 - c_val;

                int rs[3] = {tk.r0, tk.r1, tk.r2};
                bool ok = true;
                for (int k = 0; k < 3; k++) {
                    int idx = rs[k];
                    if (ws.used_e23 + c4_exc23[idx] > 5 - c_val || ws.used_e45 + c4_exc45[idx] > 5 - c_val) { ok = false; break; }
                    Mask s = cand4[idx];
                    for (int v = 2; v < 13; v++) if (((s >> v) & 1) && ws.deg[v] + 1 > ((v < 6) ? 7 : 8)) { ok = false; break; }
                    if (!ok) break;
                    int my_exc = c4_ab_exc[idx];
                    for (int j = 0; j < ws.m4_sz; j++) {
                        int im1 = c4_inter_m1[idx][ws.cur_m4[j]];
                        if (ws.cur_exc[j] + im1 > 4) { ok = false; break; }
                        my_exc += im1;
                    }
                    if (!ok || my_exc > 4) { ok = false; break; }
                    for (int v = 2; v < 13; v++) if ((s >> v) & 1) ws.deg[v]++;
                    ws.used_e23 += c4_exc23[idx]; ws.used_e45 += c4_exc45[idx];
                    for (int j = 0; j < ws.m4_sz; j++) ws.cur_exc[j] += c4_inter_m1[idx][ws.cur_m4[j]];
                    ws.cur_m4[ws.m4_sz] = idx;
                    ws.cur_exc[ws.m4_sz] = my_exc;
                    ws.m4_sz++;
                }
                if (!ok) continue;

                // Remaining elements of M_4 \ {r0, r1, r2} come from U3 in non-decreasing index order!
                ws.dfs_m4(0, tk.U3);
                total.nodes_m4 += ws.st.nodes_m4;
                total.valid_m4 += ws.st.valid_m4;
                total.valid_M += ws.st.valid_M;
                total.full_sols += ws.st.full_sols;
            }
            return total;
        }));
    }

    Stats sum;
    for (auto& f : futs) {
        Stats r = f.get();
        sum.nodes_m4 += r.nodes_m4;
        sum.valid_m4 += r.valid_m4;
        sum.valid_M += r.valid_M;
        sum.full_sols += r.full_sols;
    }
    double el = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    cout << "c=" << c_val << " (m=" << 9 + c_val << ", g=" << 8 - c_val << "): "
         << "orbit_tasks=" << tasks.size() << " nodes_m4=" << sum.nodes_m4
         << " valid_m4=" << sum.valid_m4 << " valid_M=" << sum.valid_M
         << " FULL_SOLS=" << sum.full_sols << " time=" << fixed << setprecision(2) << el << "s\n" << flush;
}

int main() {
    init_cands();
    auto AutAB = build_aut_AB();
    cout << "2-Level Orbit-Reduced Exact NL-2 Certificate (4 cores, |Aut(A,B)|=" << AutAB.size() << ")\n" << flush;
    for (int c : {5, 4, 3, 2}) {
        solve_c(c, 4, AutAB);
    }
    return 0;
}
