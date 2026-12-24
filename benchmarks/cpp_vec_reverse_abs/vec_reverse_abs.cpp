#include <algorithm>
#include <cstdlib>
#include <vector>

int vec_reverse_abs(std::vector<int>& a) {
    std::reverse(a.begin(), a.end());
    a.pop_back();
    int head = std::abs(a[0]);
    return head + static_cast<int>(a.size());
}
