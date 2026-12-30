#include <vector>

std::size_t append_size(std::vector<int>& a) {
    a.push_back(0);
    return a.size();
}
