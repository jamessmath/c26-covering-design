#include <bits/stdc++.h>
using namespace std;

// Fast Z_13-invariant search for 39-block (26,9,3) covering
// Points: 0..12 = orbit 0, 13..25 = orbit 1.
// Shift by s in 0..12 adds s mod 13 within each orbit.

int shift_pt(int p, int s) {
    int orb = p / 13;
    int idx = (p % 13 + s) % 13;
    return orb * 13 + idx;
}

int main() {
    // Map all 2600 triples to 200 Z_13 orbits
    int triple_to_orbit[26][26][26];
    memset(triple_to_orbit, -1, sizeof(triple_to_orbit));
    int num_orbits = 0;
    for (int a = 0; a < 26; a++) {
        for (int b = a + 1; b < 26; b++) {
            for (int c = b + 1; c < 26; c++) {
                if (triple_to_orbit[a][b][c] != -1) continue;
                int id = num_orbits++;
                for (int s = 0; s < 13; s++) {
                    int x[3] = {shift_pt(a, s), shift_pt(b, s), shift_pt(c, s)};
                    sort(x, x + 3);
                    triple_to_orbit[x[0]][x[1]][x[2]] = id;
                }
            }
        }
    }
    cout << "Orbits: " << num_orbits << "\n";

    // Simulated annealing / tabu search for 3 base blocks of size 9 covering all 200 orbits
    mt19937 rng(42);
    for (int restart = 0; restart < 200; restart++) {
        array<array<int, 9>, 3> B;
        array<array<bool, 26>, 3> inB{};
        for (int i = 0; i < 3; i++) {
            vector<int> p(26);
            iota(p.begin(), p.end(), 0);
            shuffle(p.begin(), p.end(), rng);
            for (int j = 0; j < 9; j++) {
                B[i][j] = p[j];
                inB[i][p[j]] = true;
            }
        }
        vector<int> cov(200, 0);
        int uncov = 200;
        auto add_block = [&](int i, int delta) {
            for (int x = 0; x < 9; x++)
                for (int y = x + 1; y < 9; y++)
                    for (int z = y + 1; z < 9; z++) {
                        int p[3] = {B[i][x], B[i][y], B[i][z]};
                        sort(p, p + 3);
                        int o = triple_to_orbit[p[0]][p[1]][p[2]];
                        if (cov[o] == 0 && delta > 0) uncov--;
                        cov[o] += delta;
                        if (cov[o] == 0 && delta < 0) uncov++;
                    }
        };
        for (int i = 0; i < 3; i++) add_block(i, +1);

        int best_uncov = uncov;
        double T = 2.0;
        for (int step = 0; step < 300000 && uncov > 0; step++) {
            int bi = rng() % 3;
            int out_idx = rng() % 9;
            int out_p = B[bi][out_idx];
            int in_p;
            do { in_p = rng() % 26; } while (inB[bi][in_p]);

            int old_uncov = uncov;
            // Remove triples with out_p
            for (int x = 0; x < 9; x++) if (x != out_idx)
                for (int y = x + 1; y < 9; y++) if (y != out_idx) {
                    int p[3] = {out_p, B[bi][x], B[bi][y]};
                    sort(p, p + 3);
                    int o = triple_to_orbit[p[0]][p[1]][p[2]];
                    if (--cov[o] == 0) uncov++;
                }
            // Add triples with in_p
            for (int x = 0; x < 9; x++) if (x != out_idx)
                for (int y = x + 1; y < 9; y++) if (y != out_idx) {
                    int p[3] = {in_p, B[bi][x], B[bi][y]};
                    sort(p, p + 3);
                    int o = triple_to_orbit[p[0]][p[1]][p[2]];
                    if (cov[o]++ == 0) uncov--;
                }
            int diff = uncov - old_uncov;
            if (diff <= 0 || uniform_real_distribution<double>(0, 1)(rng) < exp(-diff / T)) {
                inB[bi][out_p] = false;
                inB[bi][in_p] = true;
                B[bi][out_idx] = in_p;
                if (uncov < best_uncov) best_uncov = uncov;
            } else {
                // Revert
                for (int x = 0; x < 9; x++) if (x != out_idx)
                    for (int y = x + 1; y < 9; y++) if (y != out_idx) {
                        int p[3] = {in_p, B[bi][x], B[bi][y]};
                        sort(p, p + 3);
                        int o = triple_to_orbit[p[0]][p[1]][p[2]];
                        if (--cov[o] == 0) uncov++;
                    }
                for (int x = 0; x < 9; x++) if (x != out_idx)
                    for (int y = x + 1; y < 9; y++) if (y != out_idx) {
                        int p[3] = {out_p, B[bi][x], B[bi][y]};
                        sort(p, p + 3);
                        int o = triple_to_orbit[p[0]][p[1]][p[2]];
                        if (cov[o]++ == 0) uncov--;
                    }
            }
            if (step % 5000 == 0) T = max(0.08, T * 0.96);
        }
        if (uncov == 0) {
            cout << "FOUND Z_13 39-block covering on restart " << restart << "!\n";
            ofstream fout("cover_26_9_3_39.txt");
            for (int i = 0; i < 3; i++) {
                sort(B[i].begin(), B[i].end());
                cout << "Base " << i << ":";
                for (int x : B[i]) cout << " " << x + 1;
                cout << "\n";
                for (int s = 0; s < 13; s++) {
                    vector<int> blk;
                    for (int x : B[i]) blk.push_back(shift_pt(x, s) + 1);
                    sort(blk.begin(), blk.end());
                    for (int j = 0; j < 9; j++) fout << blk[j] << (j == 8 ? "\n" : " ");
                }
            }
            fout.close();
            return 0;
        }
        if (restart % 20 == 0) cout << "Restart " << restart << " best_uncov=" << best_uncov << "\n";
    }
    cout << "No Z_13 solution found in 200 restarts.\n";
    return 0;
}
