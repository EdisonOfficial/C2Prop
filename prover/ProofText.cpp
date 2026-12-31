#include "ProofText.hpp"
#include "ApiClient.hpp"

#include <algorithm>
#include <charconv>
#include <stdexcept>
#include <vector>

namespace c2prop {
namespace {

std::string_view trim(std::string_view text) {
    constexpr auto space = " \r\n\t";
    const auto first = text.find_first_not_of(space);
    if (first == text.npos) return {};
    return text.substr(first, text.find_last_not_of(space) - first + 1);
}

std::string_view unwrap(std::string_view text) {
    text = trim(text);
    const auto fence = text.find("```");
    if (fence != text.npos) {
        text.remove_prefix(fence + 3);
        const auto newline = text.find('\n');
        const auto tag = trim(text.substr(0, newline));
        if (newline == text.npos || (!tag.empty() && tag != "lean" && tag != "lean4"))
            throw std::runtime_error("Expected a Lean code block");
        text.remove_prefix(newline + 1);
        const auto end = text.find("```");
        if (end == text.npos || text.find("```", end + 3) != text.npos)
            throw std::runtime_error("Expected exactly one complete Lean code block");
        text = trim(text.substr(0, end));
    }
    if (text.empty() || text.find('\0') != text.npos)
        throw std::runtime_error("Empty or invalid proof text");
    return text;
}

std::string_view nextLine(std::string_view& text) {
    const auto end = text.find('\n');
    auto line = text.substr(0, end);
    text.remove_prefix(end == text.npos ? text.size() : end + 1);
    if (line.ends_with('\r')) line.remove_suffix(1);
    return line;
}

struct Edit {
    size_t first;
    size_t last;
    std::string replacement;
};

size_t lineNumber(std::string_view token) {
    size_t value = 0;
    const auto end = token.data() + token.size();
    const auto [ptr, err] = std::from_chars(token.data(), end, value);
    if (err != std::errc{} || ptr != end || value == 0)
        throw std::runtime_error("Invalid repair line number");
    return value;
}

std::vector<Edit> parseEdits(std::string_view text) {
    constexpr std::string_view prefix = "<<<REPLACE ";
    std::vector<Edit> edits;
    while (!text.empty()) {
        auto header = trim(nextLine(text));
        if (header.empty()) continue;
        if (!header.starts_with(prefix) || !header.ends_with(">>>"))
            throw std::runtime_error("Expected a repair block");
        header.remove_prefix(prefix.size());
        header.remove_suffix(3);
        const auto space = header.find(' ');
        if (space == header.npos) throw std::runtime_error("Expected a repair line range");
        auto& edit = edits.emplace_back(lineNumber(header.substr(0, space)),
                                        lineNumber(header.substr(space + 1)), std::string{});
        for (;;) {
            if (text.empty()) throw std::runtime_error("Incomplete repair block");
            const auto line = nextLine(text);
            if (trim(line) == "<<<END>>>") break;
            if (trim(line).starts_with("<<<")) throw std::runtime_error("Nested repair block");
            edit.replacement.append(line).push_back('\n');
        }
    }
    std::ranges::sort(edits, {}, &Edit::first);
    return edits;
}

// Apply a complete set of replacements in memory. Each edit addresses the same
// checked source, even when earlier edits insert or remove lines.
std::string applyEdits(std::string_view proof, std::string_view text) {
    std::string out;
    size_t line = 1;
    for (const auto& edit : parseEdits(text)) {
        if (edit.first < line || edit.last < edit.first)
            throw std::runtime_error("Overlapping or reversed repair range");
        while (line <= edit.last) {
            if (proof.empty()) throw std::runtime_error("Repair range outside Proof.lean");
            const auto original = nextLine(proof);
            if (line < edit.first) out.append(original).push_back('\n');
            ++line;
        }
        out += edit.replacement;
    }
    out += proof;
    return out;
}

} // namespace

std::string numberedProof(std::string_view proof) {
    std::string numbered;
    for (size_t i = 1; !proof.empty(); ++i) {
        numbered += std::to_string(i);
        numbered.push_back('|');
        numbered.append(nextLine(proof)).push_back('\n');
    }
    return numbered;
}

std::string extractProof(std::string_view reply, std::string_view previous) {
    const auto text = unwrap(reply);
    std::string proof;
    if (previous.empty() || text.starts_with("import ")) {
        proof = std::string(text) + '\n';
    } else {
        proof = applyEdits(previous, text);
    }
    if (trim(proof).empty() || proof.size() > ApiClient::maxTextBytes)
        throw std::runtime_error("Empty proof or proof exceeds 2 MiB");
    return proof;
}

} // namespace c2prop
