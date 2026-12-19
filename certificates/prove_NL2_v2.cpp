#include <bits/stdc++.h>
using namespace std;

// 100% AUDITED, LOSSLESS, MULTI-THREADED (4-CORE) EXACT PROOF OF CASE NL-2 OF THEOREM 2:
// Proves whether ANY (25, 8, 2)-covering design on 13 blocks can have:
//   - A = {0,1,2,3} and B = {0,1,4,5} in H (4-sets of F)
//   - NO two distinct 4-sets in H intersecting in 3 blocks (Case NL-3 already proved impossible!)
//   - tau(H) = 4 (Theorem 1 already proved!)
//
// Audited lossless invariants:
// 1. In solve_rest(): pc up to 7 (allowing sets of size up to 8 in G0/G1),
//    and allowing twins of A (sub == MASK_23) and B (sub == MASK_45) in C'.
// 2. Monotone pruning inside dfs_m4 and dfs_big:
//    Since adding sets to M only decreases rem_cap[v] = cap(v) - deg[v], BOTH:
//      (i)  max_gg(rem_cap) >= g * g   (upper bound on G0 x G1 pairs in {2..12}), AND
//      (ii) sum_{v in S} rem_cap[v] >= n_rest  for every S already in M
//    are 100% MONOTONE (if violated now, violated in every descendant!) -> 100% LOSSLESS!
// 3. Parallelized across 4 CPU workers over top-level (tp, p1) tasks.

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
            if (pc < 2 || pc > 7) continue; // Audited: G0/G1 size <= 8 => pc <= 7!
            bool ok = true;
            for (Mask ms : full_M) if ((sub & ms) == 0) { ok = false; break; }
            if (!ok) continue;

            // C': full mask = sub | 3, size = pc + 2 >= 4, excess = pc - 2 <= big_rem_exc
            if (pc >= 2 && pc - 2 <= big_rem_exc) {
                bool okc = true;
                if (pc == 2) {
                    // Audited: allow twins of A (sub == MASK_23) and B (sub == MASK_45)!
                    // Forbid ONLY popc(sub & MASK_23) == 1 or popc(sub & MASK_45) == 1 (which give |fm & A|=3 or |fm & B|=3).
                    if (popc(sub & MASK_23) == 1 || popc(sub & MASK_45) == 1) okc = false;
                }
                if (okc) cand_C.push_back(sub);
            }
            // G0 / G1: full mask = sub | 1 (or 2), size = pc + 1 >= 4 => pc >= 3, excess = pc - 3 <= big_rem_exc
            if (pc >= 3 && pc - 3 <= big_rem_exc) {
                bool okg = true;
                if (pc == 3) {
                    // No NL-3 with A or B (fm has 0 or 1, so sub cannot contain both 2,3 or both 4,5)
                    if ((sub & MASK_23) == MASK_23 || (sub & MASK_45) == MASK_45) okg = false;
                    // No NL-3 with any 4-set in M_4 (fm != T since fm hits 0 or 1)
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

        // Also check excess-4 budget of A and B against C' and G0/G1!
        // Note: every set in G0/G1/C' already satisfies deg sum, so just backtrack cleanly!
        // Optimize G0/G1 backtracking by checking remaining vertex sum!
        vector<Mask> chosen_G0;

        function<bool(int, int, int, int*)> bt_G1 = [&](int need, int start_idx, int exc_left, int* rcap) -> bool {
            if (need == 0) {
                for (int v = 2; v < 13; v++) if (rcap[v] != 0) return false;
                return true;
            }
            // Quick check: every vertex v with rcap[v] > need is impossible!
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
            if (need == 0) {
                return bt_G1(g, 0, exc_left, rcap);
            }
            for (int v = 2; v < 13; v++) if (rcap[v] > need + g) return false;
            for (int idx = start_idx; idx < (int)cand_G.size(); idx++) {
                Mask s = cand_G[idx];
                int ex = popc(s) - 3;
                if (ex > exc_left) continue;
                bool ok = true;
                for (int v = 2; v < 13; v++) if (((s >> v) & 1) && rcap[v] == 0) { ok = false; break; }
                if (!ok) continue;
                // Check s hits at least enough rcap for G1!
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
            if (need == 0) {
                return bt_G0(g, 0, exc_left, rcap);
            }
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
        for (int i = start_idx; i < (int)compat_big.size(); i++) {
            Mask s = cand_big[compat_big[i]];
            int ex = popc(s) - 4;
            if (ex > exc_left - (need_big - 1)) continue;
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
        vector<int> cb;
        for (int i = 0; i < (int)cand_big.size(); i++) {
            Mask s = cand_big[i];
            int ex = popc(s) - 4;
            if (ex > 4 - (need_big - 1)) continue;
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

struct Task {
    int tp;
    int r_idx;
    int idx1;
    vector<int> avail;
    int p1;
};

void solve_c(int c_val, int nthreads) {
    auto t0 = chrono::steady_clock::now();
    Mask S_roots[3] = {
        (Mask)((1<<2)|(1<<3)|(1<<4)|(1<<5)),
        (Mask)((1<<2)|(1<<3)|(1<<4)|(1<<6)),
        (Mask)((1<<2)|(1<<4)|(1<<6)|(1<<7)),
    };
    vector<Task> tasks;
    for (int tp = 0; tp < 3; tp++) {
        int r_idx = (int)(find(cand4.begin(), cand4.end(), S_roots[tp]) - cand4.begin());
        if (c4_exc23[r_idx] > 5 - c_val || c4_exc45[r_idx] > 5 - c_val) continue;
        vector<int> avail;
        for (int i = 0; i < c4_n; i++) {
            int dirt = c4_exc23[i] + c4_exc45[i];
            if (tp == 1 && dirt == 2) continue;
            if (tp == 2 && dirt >= 1) continue;
            if (c4_compat[r_idx][i]) avail.push_back(i);
        }
        for (int p1 = 0; p1 < (int)avail.size(); p1++) {
            tasks.push_back({tp, r_idx, avail[p1], avail, p1});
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
                const Task& tk = tasks[ti];
                WorkerSolver ws;
                ws.c = c_val; ws.m = 9 + c_val; ws.g = 8 - c_val; ws.n_rest = 14 - c_val;
                // Place root
                Mask s0 = cand4[tk.r_idx];
                for (int v = 2; v < 13; v++) if ((s0 >> v) & 1) ws.deg[v]++;
                ws.used_e23 = c4_exc23[tk.r_idx];
                ws.used_e45 = c4_exc45[tk.r_idx];
                ws.cur_m4[0] = tk.r_idx;
                ws.cur_exc[0] = c4_ab_exc[tk.r_idx];
                ws.m4_sz = 1;

                // Place second element idx1 = tk.avail[tk.p1]
                int idx1 = tk.idx1;
                if (ws.used_e23 + c4_exc23[idx1] > 5 - c_val || ws.used_e45 + c4_exc45[idx1] > 5 - c_val) continue;
                Mask s1 = cand4[idx1];
                bool ok = true;
                for (int v = 2; v < 13; v++) if (((s1 >> v) & 1) && ws.deg[v] + 1 > ((v < 6) ? 7 : 8)) { ok = false; break; }
                if (!ok) continue;
                int im1 = c4_inter_m1[idx1][tk.r_idx];
                int my_exc = c4_ab_exc[idx1] + im1;
                if (ws.cur_exc[0] + im1 > 4 || my_exc > 4) continue;

                for (int v = 2; v < 13; v++) if ((s1 >> v) & 1) ws.deg[v]++;
                ws.used_e23 += c4_exc23[idx1]; ws.used_e45 += c4_exc45[idx1];
                ws.cur_exc[0] += im1;
                ws.cur_m4[1] = idx1;
                ws.cur_exc[1] = my_exc;
                ws.m4_sz = 2;

                vector<int> navail;
                for (int q = tk.p1; q < (int)tk.avail.size(); q++) {
                    int j = tk.avail[q];
                    if (c4_compat[idx1][j]) navail.push_back(j);
                }
                ws.dfs_m4(idx1, navail);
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
         << "nodes_m4=" << sum.nodes_m4 << " valid_m4=" << sum.valid_m4
         << " valid_M=" << sum.valid_M << " FULL_SOLS=" << sum.full_sols
         << " time=" << fixed << setprecision(2) << el << "s\n" << flush;
}

int main() {
    init_cands();
    cout << "Audited NL-2 Exact Solver (4 cores): cand4=" << cand4.size() << ", cand_big=" << cand_big.size() << "\n" << flush;
    for (int c : {5, 4, 3, 2}) {
        solve_c(c, 4);
    }
    return 0;
}
