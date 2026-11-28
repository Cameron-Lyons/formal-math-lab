// The finite path lemma for Graham's rearrangement conjecture modulo 53.
//
// Proves that for three explicit partitions F_53 \ {0, 1} = U_i u W_i:
//   - every sum-1 subset of Q (nonzero squares mod 53) has a simple 0 -> 1 walk
//     with interior vertices in U_i for at least 2 of the 3 partitions;
//   - every sum-1 subset of N u {1} (nonsquares with 1 adjoined) has a simple
//     0 -> 1 walk with interior vertices in W_i for at least 2 of the 3.
// Every witnessed walk is independently replayed from its returned step order.
#include <array>
#include <bit>
#include <cstddef>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <utility>
#include <vector>

namespace {

using Mask = std::uint64_t;
constexpr int p = 53;
constexpr Mask bit(int x) { return Mask{1} << x; }
constexpr Mask interior = ((Mask{1} << p) - 1) ^ bit(0) ^ bit(1);

// Three subsets U_0, U_1, U_2 of F_53 \ {0, 1}; their complements are W_i = interior ^ U_i.
constexpr std::array<Mask, 3> partitions = {
    0x04f426660bec70ULL,
    0x10fef4724704e0ULL,
    0x108fe123874ff8ULL,
};

std::uint64_t count_sum_one_dp(Mask alphabet) {
    std::array<std::uint64_t, p> dp{};
    dp[0] = 1;
    for (Mask left = alphabet; left; left &= left - 1) {
        const int x = std::countr_zero(left);
        std::array<std::uint64_t, p> next = dp;
        for (int r = 0; r < p; ++r) next[(r + x) % p] += dp[r];
        dp = next;
    }
    return dp[1];
}

std::array<std::vector<Mask>, p> group_by_sum(const std::array<int, p>& elems, int begin, int end) {
    std::array<std::vector<Mask>, p> groups;
    auto visit = [&](auto& self, int idx, Mask cur, int sum) -> void {
        if (idx == end) {
            groups[sum].push_back(cur);
            return;
        }
        self(self, idx + 1, cur, sum);
        int next = sum + elems[idx];
        if (next >= p) next -= p;
        self(self, idx + 1, cur | bit(elems[idx]), next);
    };
    visit(visit, begin, 0, 0);
    return groups;
}

bool find_path(Mask steps, int vertex, Mask free_vertices, int* order) {
    if (std::has_single_bit(steps)) {
        const int x = std::countr_zero(steps);
        if ((vertex + x) % p != 1) return false;
        *order = x;
        return true;
    }
    for (Mask left = steps; left; left &= left - 1) {
        const int x = std::countr_zero(left);
        int next = vertex + x;
        if (next >= p) next -= p;
        if (free_vertices & bit(next)) {
            *order = x;
            if (find_path(steps ^ bit(x), next, free_vertices ^ bit(next), order + 1)) {
                return true;
            }
        }
    }
    return false;
}

bool replay_path(Mask steps, Mask allowed, const int* order) {
    const int len = std::popcount(steps);
    Mask used = 0, visited = 0;
    int vertex = 0;
    for (int i = 0; i < len; ++i) {
        const int step = order[i];
        if (step < 1 || step >= p) return false;
        used |= bit(step);
        vertex = (vertex + step) % p;
        if (i + 1 < len) {
            if (!(allowed & bit(vertex)) || (visited & bit(vertex))) return false;
            visited |= bit(vertex);
        }
    }
    return used == steps && vertex == 1;
}

std::uint64_t certify(Mask alphabet, const std::array<Mask, 3>& regions) {
    std::array<int, p> elems{};
    int n = 0;
    for (Mask left = alphabet; left; left &= left - 1) elems[n++] = std::countr_zero(left);
    const auto left = group_by_sum(elems, 0, n / 2);
    const auto right = group_by_sum(elems, n / 2, n);

    std::vector<std::pair<int, std::size_t>> work;
    for (int s = 0; s < p; ++s) {
        for (std::size_t i = 0; i < left[s].size(); ++i) work.emplace_back(s, i);
    }

    std::uint64_t checked = 0, failures = 0;
#ifdef _OPENMP
    #pragma omp parallel for schedule(dynamic, 64) reduction(+:checked,failures)
#endif
    for (std::size_t idx = 0; idx < work.size(); ++idx) {
        const auto [s, i] = work[idx];
        const Mask a = left[s][i];
        std::array<int, p> order{};
        for (Mask b : right[(p + 1 - s) % p]) {
            const Mask steps = a | b;
            int hits = 0;
            for (Mask region : regions) {
                if (find_path(steps, 0, region, order.data())) {
                    if (!replay_path(steps, region, order.data())) {
                        throw std::logic_error("path replay failed");
                    }
                    if (++hits == 2) break;
                }
            }
            if (hits < 2) ++failures;
            ++checked;
        }
    }
    if (failures != 0) throw std::runtime_error("subset failed 2-of-3 check");
    if (checked != count_sum_one_dp(alphabet)) throw std::logic_error("count mismatch");
    return checked;
}

} // namespace

int main() {
    Mask squares = 0, nonsquares = 0;
    for (int x = 1; x < p; ++x) squares |= bit((x * x) % p);
    for (int x = 1; x < p; ++x) if (!(squares & bit(x))) nonsquares |= bit(x);

    const Mask nonzero = (Mask{1} << p) - 2;
    if (std::popcount(squares) != 26 || std::popcount(nonsquares) != 26 ||
        (squares & nonsquares) != 0 || (squares | nonsquares) != nonzero ||
        !(squares & bit(p - 1)) || !(nonsquares & bit(2))) {
        throw std::logic_error("unexpected quadratic structure mod 53");
    }

    std::array<Mask, 3> U = partitions, W{};
    for (std::size_t i = 0; i < 3; ++i) {
        if (U[i] & ~interior) throw std::logic_error("region leaves interior");
        W[i] = interior ^ U[i];
    }

    const auto first = certify(squares, U);
    const auto second = certify(nonsquares | bit(1), W);
    if (first != 1'266'208ULL || second != 2'532'431ULL) {
        throw std::logic_error("unexpected subset counts");
    }
    std::cout << "Sum-one subsets of Q: " << first
              << "\nSum-one subsets of N union {1}: " << second
              << "\nIndependently replayed paths: " << 2 * (first + second)
              << "\nEvery subset passed in at least 2 of the 3 partitions.\n";
    return 0;
}
