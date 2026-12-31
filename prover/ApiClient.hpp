#pragma once

#include <cstddef>
#include <string>

namespace c2prop {

class ApiClient {
public:
    static constexpr std::size_t maxTextBytes = 2 * 1024 * 1024;

    static ApiClient fromEnvironment();
    std::string generate(const std::string& instructions, const std::string& input) const;

private:
    ApiClient() = default;
    std::string key_;
    std::string endpoint_;
    std::string model_;
    bool responses_ = false;
    long timeoutSeconds_ = 180;
};

} // namespace c2prop
