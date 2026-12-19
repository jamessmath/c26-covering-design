#include <bits/stdc++.h>
using namespace std;

// Complete standalone exact C++ certificate for Claim 1b of Theorem 2:
// If H subset PG(2,3), then NO non-line sets of size 5, 6, 7, or 8 can exist in F!
// Covers ALL 11 possible excess-cost partitions of 4 (Cases 0 through 10) exhaustively.

using Mask = uint16_t;
int lines[13];
inline int popc(Mask m) { return __builtin_popcount(m); }

uint32_t vec_to_mod3(const int v[13]) {
    uint32_t res = 0;
    for (int i = 0; i < 13; i++) {
        int s = 0;
        for (int b = 0; b < 13; b++) if ((lines[i] >> b) & 1) s += v[b];
        res = res * 3 + (s % 3);
    }
    return res;
}

uint32_t mask_to_mod3(Mask m) {
    int v[13];
    for (int b = 0; b < 13; b++) v[b] = (m >> b) & 1;
    return vec_to_mod3(v);
}

uint32_t add_mod3(uint32_t a, uint32_t b) {
    int d[13];
    for (int i = 12; i >= 0; i--) {
        d[i] = ((a % 3) + (b % 3)) % 3;
        a /= 3; b /= 3;
    }
    uint32_t r = 0;
    for (int i = 0; i < 13; i++) r = r * 3 + d[i];
    return r;
}

uint32_t sub_mod3(int target, uint32_t a) {
    int d[13];
    for (int i = 12; i >= 0; i--) {
        d[i] = (target - (int)(a % 3) + 3) % 3;
        a /= 3;
    }
    uint32_t r = 0;
    for (int i = 0; i < 13; i++) r = r * 3 + d[i];
    return r;
}

bool check_valid(const vector<Mask>& S_list, const array<int, 13>& e_vec) {
    int v[13], sv = 0;
    for (int b = 0; b < 13; b++) {
        int x = e_vec[b];
        for (Mask m : S_list) if ((m >> b) & 1) x++;
        v[b] = 8 - x;
        if (v[b] < 0) return false;
        sv += v[b];
    }
    int n[13];
    for (int i = 0; i < 13; i++) {
        int sL = 0;
        for (int b = 0; b < 13; b++) if ((lines[i] >> b) & 1) sL += v[b];
        int num = 4 * sL - sv;
        if (num < 0 || num % 12 != 0) return false;
        n[i] = num / 12;
    }
    for (size_t i = 0; i < S_list.size(); i++)
        for (size_t j = i + 1; j < S_list.size(); j++)
            if ((S_list[i] & S_list[j]) == 0) return false;
    for (Mask m : S_list) {
        int missed_n = 0;
        for (int i = 0; i < 13; i++) if ((m & lines[i]) == 0) missed_n += n[i];
        int extra_in = 0;
        for (int b = 0; b < 13; b++) if ((m >> b) & 1) extra_in += e_vec[b];
        if (missed_n > extra_in) return false;
    }
    return true;
}

int main() {
    int base[4] = {0, 1, 3, 9};
    for (int s = 0; s < 13; s++) {
        int m = 0;
        for (int x : base) m |= (1 << ((x + s) % 13));
        lines[s] = m;
    }

    unordered_map<uint32_t, vector<Mask>> by_m3[9];
    for (int m = 0; m < (1 << 13); m++) {
        int pc = popc(m);
        if (pc < 5 || pc > 8) continue;
        bool has_line = false;
        for (int i = 0; i < 13; i++) if ((m & lines[i]) == lines[i]) { has_line = true; break; }
        if (!has_line) by_m3[pc][mask_to_mod3(m)].push_back(m);
    }

    unordered_map<uint32_t, vector<array<int, 13>>> e_by_m3[4];
    array<int, 13> zero_e{};
    e_by_m3[0][0].push_back(zero_e);
    for (int a = 0; a < 13; a++) {
        array<int, 13> ev{}; ev[a] = 1;
        e_by_m3[1][vec_to_mod3(ev.data())].push_back(ev);
        for (int b = a; b < 13; b++) {
            array<int, 13> ev2 = ev; ev2[b]++;
            e_by_m3[2][vec_to_mod3(ev2.data())].push_back(ev2);
            for (int c = b; c < 13; c++) {
                array<int, 13> ev3 = ev2; ev3[c]++;
                e_by_m3[3][vec_to_mod3(ev3.data())].push_back(ev3);
            }
        }
    }

    auto run_1 = [&](const string& name, int sz, int es) {
        int target = (1 + 1) % 3;
        long long hits = 0;
        for (auto& kv : by_m3[sz]) {
            uint32_t need = sub_mod3(target, kv.first);
            auto it = e_by_m3[es].find(need);
            if (it == e_by_m3[es].end()) continue;
            for (Mask m : kv.second)
                for (auto& ev : it->second)
                    if (check_valid({m}, ev)) hits++;
        }
        cout << "  " << name << ": solutions=" << hits << "\n";
        return hits;
    };

    auto run_2 = [&](const string& name, int sz1, int sz2, int es) {
        int target = (2 + 1) % 3;
        long long hits = 0;
        unordered_map<uint32_t, vector<pair<const vector<Mask>*, const vector<array<int,13>>*>>> right;
        for (auto& kv2 : by_m3[sz2])
            for (auto& kve : e_by_m3[es])
                right[add_mod3(kv2.first, kve.first)].push_back({&kv2.second, &kve.second});
        for (auto& kv1 : by_m3[sz1]) {
            uint32_t need = sub_mod3(target, kv1.first);
            auto it = right.find(need);
            if (it == right.end()) continue;
            for (auto& pr : it->second)
                for (Mask m1 : kv1.second)
                    for (Mask m2 : *pr.first) {
                        if (sz1 == sz2 && m2 < m1) continue;
                        if ((m1 & m2) == 0) continue;
                        for (auto& ev : *pr.second)
                            if (check_valid({m1, m2}, ev)) hits++;
                    }
        }
        cout << "  " << name << ": solutions=" << hits << "\n";
        return hits;
    };

    auto run_3 = [&](const string& name, int sz1, int sz2, int sz3, int es) {
        int target = (3 + 1) % 3;
        long long hits = 0;
        unordered_map<uint32_t, vector<pair<const vector<Mask>*, const vector<array<int,13>>*>>> right;
        for (auto& kv3 : by_m3[sz3])
            for (auto& kve : e_by_m3[es])
                right[add_mod3(kv3.first, kve.first)].push_back({&kv3.second, &kve.second});
        for (auto& kv1 : by_m3[sz1])
            for (auto& kv2 : by_m3[sz2]) {
                uint32_t need = sub_mod3(target, add_mod3(kv1.first, kv2.first));
                auto it = right.find(need);
                if (it == right.end()) continue;
                for (auto& pr : it->second)
                    for (Mask m1 : kv1.second)
                        for (Mask m2 : kv2.second) {
                            if (sz1 == sz2 && m2 < m1) continue;
                            if ((m1 & m2) == 0) continue;
                            for (Mask m3 : *pr.first) {
                                if (sz2 == sz3 && m3 < m2) continue;
                                if ((m1 & m3) == 0 || (m2 & m3) == 0) continue;
                                for (auto& ev : *pr.second)
                                    if (check_valid({m1, m2, m3}, ev)) hits++;
                            }
                        }
            }
        cout << "  " << name << ": solutions=" << hits << "\n";
        return hits;
    };

    auto run_4 = [&](const string& name) {
        int target = (4 + 1) % 3;
        long long hits = 0;
        vector<pair<uint32_t, vector<Mask>>> s5(by_m3[5].begin(), by_m3[5].end());
        sort(s5.begin(), s5.end());
        unordered_map<uint32_t, vector<pair<int, int>>> pair_sigs;
        for (int i = 0; i < (int)s5.size(); i++)
            for (int j = i; j < (int)s5.size(); j++)
                pair_sigs[add_mod3(s5[i].first, s5[j].first)].push_back({i, j});
        for (auto& kv : pair_sigs) {
            uint32_t need = sub_mod3(target, kv.first);
            if (need < kv.first) continue;
            auto it = pair_sigs.find(need);
            if (it == pair_sigs.end()) continue;
            for (auto& p1 : kv.second)
                for (auto& p2 : it->second)
                    for (Mask m1 : s5[p1.first].second)
                        for (Mask m2 : s5[p1.second].second) {
                            if ((m1 & m2) == 0) continue;
                            for (Mask m3 : s5[p2.first].second) {
                                if ((m1 & m3) == 0 || (m2 & m3) == 0) continue;
                                for (Mask m4 : s5[p2.second].second) {
                                    if ((m1 & m4) == 0 || (m2 & m4) == 0 || (m3 & m4) == 0) continue;
                                    if (check_valid({m1, m2, m3, m4}, zero_e)) hits++;
                                }
                            }
                        }
        }
        cout << "  " << name << ": solutions=" << hits << "\n";
        return hits;
    };

    cout << "=== COMPLETE CLAIM 1b CERTIFICATE (ALL 11 EXCESS PARTITIONS, SIZES 5..8) ===\n";
    long long tot = 0;
    tot += run_1("Case  0: (8) + e=0", 8, 0);
    tot += run_1("Case  1: (7) + e=1", 7, 1);
    tot += run_2("Case  2: (7,5) + e=0", 7, 5, 0);
    tot += run_1("Case  3: (6) + e=2", 6, 2);
    tot += run_2("Case  4: (6,5) + e=1", 6, 5, 1);
    tot += run_3("Case  5: (6,5,5) + e=0", 6, 5, 5, 0);
    tot += run_2("Case  6: (6,6) + e=0", 6, 6, 0);
    tot += run_1("Case  7: (5) + e=3", 5, 3);
    tot += run_2("Case  8: (5,5) + e=2", 5, 5, 2);
    tot += run_3("Case  9: (5,5,5) + e=1", 5, 5, 5, 1);
    tot += run_4("Case 10: (5,5,5,5) + e=0");
    cout << "TOTAL Claim 1b non-line solutions across ALL 11 cases: " << tot << "\n";
    return tot == 0 ? 0 : 1;
}
