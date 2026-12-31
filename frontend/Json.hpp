#pragma once

#include <cctype>
#include <cstdint>
#include <map>
#include <stdexcept>
#include <string>
#include <variant>
#include <vector>

namespace c2prop {

inline std::string jsonEscape(const std::string& s) {
    std::string out;
    for (char c : s) {
        switch (c) {
            case '"': out += "\\\""; break;
            case '\\': out += "\\\\"; break;
            case '\n': out += "\\n"; break;
            case '\r': out += "\\r"; break;
            case '\t': out += "\\t"; break;
            default:
                if (static_cast<unsigned char>(c) < 0x20) {
                    constexpr char hex[] = "0123456789abcdef";
                    out += "\\u00";
                    out += hex[c >> 4];
                    out += hex[c & 15];
                } else {
                    out.push_back(c);
                }
        }
    }
    return out;
}

struct JsonValue {
    using Array = std::vector<JsonValue>;
    using Object = std::map<std::string, JsonValue>;

    std::variant<std::nullptr_t, bool, double, std::string, Array, Object> data;

    bool isNull() const { return std::holds_alternative<std::nullptr_t>(data); }
    bool isBool() const { return std::holds_alternative<bool>(data); }
    bool isNumber() const { return std::holds_alternative<double>(data); }
    bool isString() const { return std::holds_alternative<std::string>(data); }
    bool isArray() const { return std::holds_alternative<Array>(data); }
    bool isObject() const { return std::holds_alternative<Object>(data); }

    bool asBool() const { return std::get<bool>(data); }
    double asNumber() const { return std::get<double>(data); }
    const std::string& asString() const { return std::get<std::string>(data); }
    const Array& asArray() const { return std::get<Array>(data); }
    const Object& asObject() const { return std::get<Object>(data); }

    bool hasKey(const std::string& k) const {
        if (!isObject()) return false;
        return asObject().find(k) != asObject().end();
    }

    const JsonValue& at(const std::string& k) const {
        const auto& obj = asObject();
        auto it = obj.find(k);
        if (it == obj.end()) {
            throw std::runtime_error("Missing JSON key: " + k);
        }
        return it->second;
    }

    std::string getStringOr(const std::string& k, const std::string& fallback = "") const {
        if (!hasKey(k)) return fallback;
        const auto& v = at(k);
        return v.isString() ? v.asString() : fallback;
    }

    bool getBoolOr(const std::string& k, bool fallback = false) const {
        if (!hasKey(k)) return fallback;
        const auto& v = at(k);
        return v.isBool() ? v.asBool() : fallback;
    }
};

class JsonParser {
public:
    explicit JsonParser(const std::string& input, size_t maxDepth = SIZE_MAX)
        : s_(input), pos_(0), maxDepth_(maxDepth) {}

    JsonValue parse() {
        skipWs();
        JsonValue v = parseValue(0);
        skipWs();
        if (pos_ != s_.size()) {
            throw std::runtime_error("Trailing characters in JSON input");
        }
        return v;
    }

private:
    const std::string& s_;
    size_t pos_;
    size_t maxDepth_;

    void skipWs() {
        while (pos_ < s_.size() && std::isspace(static_cast<unsigned char>(s_[pos_]))) {
            ++pos_;
        }
    }

    char peek() const {
        if (pos_ >= s_.size()) throw std::runtime_error("Unexpected end of JSON");
        return s_[pos_];
    }

    char get() {
        char c = peek();
        ++pos_;
        return c;
    }

    void expect(const std::string& lit) {
        if (s_.compare(pos_, lit.size(), lit) != 0) {
            throw std::runtime_error("Expected JSON literal: " + lit);
        }
        pos_ += lit.size();
    }

    JsonValue parseValue(size_t depth) {
        if (depth > maxDepth_) throw std::runtime_error("JSON nesting limit exceeded");
        skipWs();
        char c = peek();
        if (c == '{') return parseObject(depth + 1);
        if (c == '[') return parseArray(depth + 1);
        if (c == '"') return JsonValue{parseString()};
        if (c == 't') { expect("true"); return JsonValue{true}; }
        if (c == 'f') { expect("false"); return JsonValue{false}; }
        if (c == 'n') { expect("null"); return JsonValue{nullptr}; }
        if (c == '-' || std::isdigit(static_cast<unsigned char>(c))) return parseNumber();
        throw std::runtime_error(std::string("Unexpected JSON token: ") + c);
    }

    JsonValue parseObject(size_t depth) {
        get(); // '{'
        JsonValue::Object obj;
        skipWs();
        if (peek() == '}') { get(); return JsonValue{std::move(obj)}; }
        while (true) {
            skipWs();
            if (peek() != '"') throw std::runtime_error("Expected string key in JSON object");
            std::string key = parseString();
            skipWs();
            if (get() != ':') throw std::runtime_error("Expected ':' in JSON object");
            JsonValue val = parseValue(depth);
            obj.emplace(std::move(key), std::move(val));
            skipWs();
            char next = get();
            if (next == '}') break;
            if (next != ',') throw std::runtime_error("Expected ',' or '}' in JSON object");
        }
        return JsonValue{std::move(obj)};
    }

    JsonValue parseArray(size_t depth) {
        get(); // '['
        JsonValue::Array arr;
        skipWs();
        if (peek() == ']') { get(); return JsonValue{std::move(arr)}; }
        while (true) {
            arr.push_back(parseValue(depth));
            skipWs();
            char next = get();
            if (next == ']') break;
            if (next != ',') throw std::runtime_error("Expected ',' or ']' in JSON array");
        }
        return JsonValue{std::move(arr)};
    }

    std::string parseString() {
        get(); // '"'
        std::string out;
        while (true) {
            char c = get();
            if (c == '"') break;
            if (static_cast<unsigned char>(c) < 0x20)
                throw std::runtime_error("Unescaped control character in JSON string");
            if (c == '\\') {
                char esc = get();
                switch (esc) {
                    case '"': out.push_back('"'); break;
                    case '\\': out.push_back('\\'); break;
                    case '/': out.push_back('/'); break;
                    case 'b': out.push_back('\b'); break;
                    case 'f': out.push_back('\f'); break;
                    case 'n': out.push_back('\n'); break;
                    case 'r': out.push_back('\r'); break;
                    case 't': out.push_back('\t'); break;
                    case 'u': {
                        if (pos_ + 4 > s_.size()) throw std::runtime_error("Invalid \\u escape");
                        unsigned code = 0;
                        for (int i = 0; i < 4; ++i) {
                            char h = get();
                            code <<= 4;
                            if (h >= '0' && h <= '9') code |= (h - '0');
                            else if (h >= 'a' && h <= 'f') code |= (h - 'a' + 10);
                            else if (h >= 'A' && h <= 'F') code |= (h - 'A' + 10);
                            else throw std::runtime_error("Invalid hex in \\u escape");
                        }
                        if (code < 0x80) {
                            out.push_back(static_cast<char>(code));
                        } else if (code < 0x800) {
                            out.push_back(static_cast<char>(0xC0 | (code >> 6)));
                            out.push_back(static_cast<char>(0x80 | (code & 0x3F)));
                        } else {
                            out.push_back(static_cast<char>(0xE0 | (code >> 12)));
                            out.push_back(static_cast<char>(0x80 | ((code >> 6) & 0x3F)));
                            out.push_back(static_cast<char>(0x80 | (code & 0x3F)));
                        }
                        break;
                    }
                    default: throw std::runtime_error("Invalid escape sequence in JSON string");
                }
            } else {
                out.push_back(c);
            }
        }
        return out;
    }

    JsonValue parseNumber() {
        size_t start = pos_;
        if (s_[pos_] == '-') ++pos_;
        while (pos_ < s_.size() && std::isdigit(static_cast<unsigned char>(s_[pos_]))) ++pos_;
        if (pos_ < s_.size() && s_[pos_] == '.') {
            ++pos_;
            while (pos_ < s_.size() && std::isdigit(static_cast<unsigned char>(s_[pos_]))) ++pos_;
        }
        if (pos_ < s_.size() && (s_[pos_] == 'e' || s_[pos_] == 'E')) {
            ++pos_;
            if (pos_ < s_.size() && (s_[pos_] == '+' || s_[pos_] == '-')) ++pos_;
            while (pos_ < s_.size() && std::isdigit(static_cast<unsigned char>(s_[pos_]))) ++pos_;
        }
        return JsonValue{std::stod(s_.substr(start, pos_ - start))};
    }
};

} // namespace c2prop
