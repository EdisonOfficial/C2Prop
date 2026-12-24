#include <algorithm>
#include <vector>

int vec_minmax_swap(std::vector<int>& a) {
    std::swap(a[0], a[1]);
    int lo = std::min(a[0], a[1]);
    int hi = std::max(a[0], a[1]);
    a.push_back(hi - lo);
    return a.size();
}
