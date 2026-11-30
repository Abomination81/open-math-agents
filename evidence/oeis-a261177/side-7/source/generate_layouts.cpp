// Enumerate every injective placement of each group. Inputs are fixed at size seven.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <limits>
#include <numeric>
#include <vector>

const std::array<int, 19> price = {
    0, 49, 98, -1, 266, 357, -1, -1, 680, 801, 926, -1, -1, 1397, -1, -1, -1, -1, 2358
};

int main() {
    std::array<int, 25> phi{};
    std::array<int, 50> weight{};
    for (int d = 1; d <= 24; ++d) {
        for (int k = 1; k <= d; ++k) phi[d] += std::gcd(k, d) == 1;
        for (int i = d; i <= 49; i += d) weight[i] += phi[d] * (49 / d);
    }
    std::vector<std::vector<int>> groups{
        {14,28,21,42}, {16,32,24,48}, {11,33,22,44}, {13,26,39}, {15,30,45},
        {17,34}, {18,36}, {19,38}, {20,40}, {23,46}
    };
    std::array<bool,50> used{};
    for (const auto& group : groups) for (int label : group) used[label] = true;
    for (int label = 1; label <= 49; ++label) if (!used[label]) groups.push_back({label});

    for (const auto& group : groups) {
        std::vector<int> ds;
        for (int d = 2; d <= 24; ++d) {
            bool contained = true;
            for (int i = d; i <= 49; i += d)
                if (std::find(group.begin(), group.end(), i) == group.end()) contained = false;
            if (contained) ds.push_back(d);
        }
        std::vector<int> cells(group.size());
        int maximum = std::numeric_limits<int>::min();
        // The first pass has no symmetry restriction. The second retains the square's anchor.
        for (int pass = 0; pass <= 1; ++pass) {
            if (pass == 1) {
                std::cout << "group " << maximum;
                for (int label : group) std::cout << " " << label;
                std::cout << "\n";
            }
            auto enumerate = [&](auto&& self, std::size_t j, std::uint64_t occupied, int value) -> void {
                if (j == group.size()) {
                    for (int d : ds) {
                        int sx = 0, sy = 0;
                        for (std::size_t t = 0; t < group.size(); ++t) if (group[t] % d == 0) {
                            sx += cells[t] / 7 - 3;
                            sy += cells[t] % 7 - 3;
                        }
                        value -= phi[d] * (sx * sx + sy * sy);
                    }
                    if (pass == 0) maximum = std::max(maximum, value);
                    else if (maximum - value <= 69) {
                        std::cout << maximum - value;
                        for (int cell : cells) std::cout << " " << cell;
                        std::cout << "\n";
                    }
                    return;
                }
                for (int cell = 0; cell < 49; ++cell) {
                    const auto bit = std::uint64_t{1} << cell;
                    if (occupied & bit) continue;
                    const int x = cell / 7 - 3, y = cell % 7 - 3, r = x*x + y*y;
                    if (pass == 1 && group[j] == 48 && !(0 <= x && x <= y)) continue;
                    cells[j] = cell;
                    self(self, j + 1, occupied | bit, value + weight[group[j]] * r - price[r]);
                }
            };
            enumerate(enumerate, 0, 0, 0);
        }
    }
}
