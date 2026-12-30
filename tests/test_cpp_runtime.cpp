// Exercise the same postconditions with native C++17 and the standard library.
#include <algorithm>
#include <cassert>
#include <cstdlib>
#include <limits>
#include <vector>

unsigned alias_sum(unsigned x);
unsigned with_temp(unsigned x);
unsigned forward_mix(unsigned& x, unsigned& y);
void clear_pair(int& a, int& b);
int count_two();
bool truth(int x);
std::size_t append_size(std::vector<int>& a);
int vec_minmax_swap(std::vector<int>& a);
int vec_reverse_abs(std::vector<int>& a);

int main() {
    for (unsigned x : {0u, 1u, 42u, std::numeric_limits<unsigned>::max()}) {
        assert(alias_sum(x) == 4u * (x + 1u));
        assert(with_temp(x) == 2u * x + 1u);
        // Equal values in different objects must retain separate identities.
        unsigned a = x, b = x;
        const unsigned result = forward_mix(a, b);
        assert(a == 2u * x + 1u && b == x && result == x);
    }

    int a = 8, b = -5;
    clear_pair(a, b);
    assert(a == 0 && b == 0);
    a = 9;
    clear_pair(a, a);
    assert(a == 0);

    assert(truth(-3) && !truth(0) && truth(2));
    assert(count_two() == 3);

    std::vector<int> empty;
    assert(append_size(empty) == 1 && empty == std::vector<int>{7});
    for (int len : {2, 3, 1000}) {
        std::vector<int> original(len, -9);
        original[0] = -1000000;
        original[1] = 1000000;
        auto actual = original;
        auto expected = original;
        std::swap(expected[0], expected[1]);
        expected.push_back(2000000);
        assert(vec_minmax_swap(actual) == len + 1);
        assert(actual == expected);

        actual = expected = original;
        std::reverse(expected.begin(), expected.end());
        expected.pop_back();
        assert(vec_reverse_abs(actual) == std::abs(original.back()) + len - 1);
        assert(actual == expected);
    }
}
