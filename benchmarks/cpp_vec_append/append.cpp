#include <vector>

void append(std::vector<int>& dst) {
    dst.push_back(7);
}

std::size_t append_size(std::vector<int>& a) {
    append(a);
    return a.size();
}
