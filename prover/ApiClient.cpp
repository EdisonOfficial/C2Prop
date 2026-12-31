#include "ApiClient.hpp"
#include "../frontend/Json.hpp"

#include <curl/curl.h>

#include <charconv>
#include <cstdlib>
#include <memory>
#include <sstream>
#include <stdexcept>
#include <string_view>

namespace c2prop {
namespace {

struct CurlRuntime {
    CurlRuntime() {
        if (curl_global_init(CURL_GLOBAL_DEFAULT) != CURLE_OK)
            throw std::runtime_error("Could not initialize libcurl");
    }
    ~CurlRuntime() { curl_global_cleanup(); }
};

std::string required(const char* name) {
    const char* value = std::getenv(name);
    if (!value || !*value || std::string_view(value).find_first_of("\r\n") != std::string::npos)
        throw std::runtime_error(std::string("Set ") + name + " to a nonempty single line");
    return value;
}

void validateBase(const std::string& base) {
    std::unique_ptr<CURLU, decltype(&curl_url_cleanup)> url(curl_url(), curl_url_cleanup);
    if (!url || base.find_first_of("?#") != std::string::npos ||
        curl_url_set(url.get(), CURLUPART_URL, base.c_str(), CURLU_DISALLOW_USER) != CURLUE_OK)
        throw std::runtime_error("Invalid C2PROP_BASE_URL: use an API base without credentials, query or fragment");

    auto part = [&](CURLUPart name) {
        char* value = nullptr;
        if (curl_url_get(url.get(), name, &value, 0) != CURLUE_OK)
            throw std::runtime_error("Invalid C2PROP_BASE_URL");
        std::string result(value);
        curl_free(value);
        return result;
    };
    const auto scheme = part(CURLUPART_SCHEME);
    const auto host = part(CURLUPART_HOST);
    const bool local = host == "localhost" || host == "127.0.0.1" || host == "[::1]";
    if (scheme != "https" && !(scheme == "http" && local))
        throw std::runtime_error("C2PROP_BASE_URL requires HTTPS or loopback HTTP");
}

// A stream can carry thousands of event envelopes and several copies of the text.
struct ResponseBuffer {
    size_t limit;
    std::string bytes;
};

size_t receive(char* bytes, size_t size, size_t count, void* opaque) noexcept {
    auto& out = *static_cast<ResponseBuffer*>(opaque);
    if (size && count > (out.limit - out.bytes.size()) / size) return 0;
    try {
        out.bytes.append(bytes, size * count);
        return size * count;
    } catch (...) {
        return 0;
    }
}

std::string responseText(const JsonValue& response) {
    if (response.getStringOr("status", "completed") != "completed") return {};
    std::string text;
    for (const auto& item : response.at("output").asArray()) {
        if (item.getStringOr("type") != "message" || item.getStringOr("role") != "assistant")
            continue;
        for (const auto& part : item.at("content").asArray()) {
            if (part.getStringOr("type") == "output_text") text += part.at("text").asString();
        }
    }
    return text;
}

// A Responses stream can carry both deltas and the full final message.
// Use the final text once, and never check a partial stream as a proof.
std::string streamText(const std::string& body) {
    std::istringstream events(body);
    std::string line, deltas;
    while (std::getline(events, line)) {
        if (!line.starts_with("data:")) continue;
        const auto start = line.find_first_not_of(" \t\r", 5);
        if (start == line.npos) continue;
        const auto data = line.substr(start);
        if (data.starts_with("[DONE]")) break;
        const auto event = JsonParser(data, 64).parse();
        const auto type = event.getStringOr("type");
        if (type == "response.output_text.delta") deltas += event.at("delta").asString();
        if (type == "response.completed") {
            const auto& response = event.at("response");
            if (response.getStringOr("status") != "completed") return {};
            if (response.hasKey("output") && !response.at("output").asArray().empty())
                return responseText(response);
            return deltas;
        }
        if (type == "error" || type == "response.failed" || type == "response.incomplete") return {};
    }
    return {};
}

std::string extractText(const std::string& body, bool responses) {
    // Keep server-controlled error messages and payloads out of diagnostics.
    try {
        const auto first = body.find_first_not_of(" \t\r\n");
        if (responses && first != body.npos && body[first] != '{') return streamText(body);
        const auto root = JsonParser(body, 64).parse();
        if (root.hasKey("error") && !root.at("error").isNull()) return {};
        if (!responses) {
            const auto& choice = root.at("choices").asArray().at(0);
            if (choice.getStringOr("finish_reason", "stop") != "stop") return {};
            return choice.at("message").at("content").asString();
        }
        return responseText(root);
    } catch (const std::exception&) {
        throw std::runtime_error("Invalid API response: expected JSON with assistant text");
    }
}

} // namespace

ApiClient ApiClient::fromEnvironment() {
    static CurlRuntime runtime;
    ApiClient api;
    api.key_ = required("C2PROP_API_KEY");
    // Neither Clang nor the proof checker needs the API credential.
    if (unsetenv("C2PROP_API_KEY") != 0) throw std::runtime_error("Could not isolate API credential");
    api.model_ = required("C2PROP_MODEL");
    auto base = required("C2PROP_BASE_URL");
    while (!base.empty() && base.back() == '/') base.pop_back();
    validateBase(base);
    if (const char* format = std::getenv("C2PROP_API_FORMAT")) {
        api.responses_ = std::string_view(format) == "responses";
        if (!api.responses_ && std::string_view(format) != "chat")
            throw std::runtime_error("C2PROP_API_FORMAT must be chat or responses");
    }
    api.endpoint_ = base + (api.responses_ ? "/responses" : "/chat/completions");
    if (const char* timeout = std::getenv("C2PROP_TIMEOUT_SECONDS")) {
        auto end = timeout + std::char_traits<char>::length(timeout);
        auto [ptr, err] = std::from_chars(timeout, end, api.timeoutSeconds_);
        if (err != std::errc{} || ptr != end || api.timeoutSeconds_ < 1 || api.timeoutSeconds_ > 600)
            throw std::runtime_error("C2PROP_TIMEOUT_SECONDS must be an integer from 1 to 600");
    }
    return api;
}

std::string ApiClient::generate(const std::string& instructions, const std::string& input) const {
    std::string request = "{\"model\":\"" + jsonEscape(model_) + "\",";
    const auto user = "{\"role\":\"user\",\"content\":\"" + jsonEscape(input) + "\"}";
    if (responses_) {
        request += "\"stream\":true,\"store\":false,\"instructions\":\"" + jsonEscape(instructions) +
                   "\",\"input\":[" + user + "]}";
    } else {
        request += "\"stream\":false,\"messages\":[{\"role\":\"system\",\"content\":\"" +
                   jsonEscape(instructions) + "\"}," + user + "]}";
    }

    using Headers = std::unique_ptr<curl_slist, decltype(&curl_slist_free_all)>;
    Headers headers(curl_slist_append(nullptr, "Content-Type: application/json"), curl_slist_free_all);
    if (!headers || !curl_slist_append(headers.get(), ("Authorization: Bearer " + key_).c_str()))
        throw std::runtime_error("Could not construct HTTP headers");
    ResponseBuffer body{responses_ ? 16 * 1024 * 1024 : maxTextBytes, {}};
    std::unique_ptr<CURL, decltype(&curl_easy_cleanup)> http(curl_easy_init(), curl_easy_cleanup);
    if (!http) throw std::runtime_error("Could not create HTTP client");
    const auto set = [&](CURLoption opt, auto value) {
        if (curl_easy_setopt(http.get(), opt, value) != CURLE_OK)
            throw std::runtime_error("Could not configure HTTP client");
    };
    set(CURLOPT_URL, endpoint_.c_str());
    set(CURLOPT_HTTPHEADER, headers.get());
    set(CURLOPT_POSTFIELDS, request.c_str());
    set(CURLOPT_POSTFIELDSIZE_LARGE, static_cast<curl_off_t>(request.size()));
    set(CURLOPT_CONNECTTIMEOUT, 10L);
    set(CURLOPT_TIMEOUT, timeoutSeconds_);
    set(CURLOPT_FOLLOWLOCATION, 0L);
    set(CURLOPT_NOSIGNAL, 1L);
    set(CURLOPT_WRITEFUNCTION, &receive);
    set(CURLOPT_WRITEDATA, &body);

    auto result = curl_easy_perform(http.get());
    if (result == CURLE_WRITE_ERROR) throw std::runtime_error("API response too large");
    if (result != CURLE_OK)
        throw std::runtime_error(std::string("API request failed: ") + curl_easy_strerror(result));
    long status = 0;
    curl_easy_getinfo(http.get(), CURLINFO_RESPONSE_CODE, &status);
    if (status < 200 || status >= 300)
        throw std::runtime_error("API request failed: HTTP " + std::to_string(status));
    auto text = extractText(body.bytes, responses_);
    if (text.empty()) throw std::runtime_error("API returned no complete assistant text");
    if (text.size() > maxTextBytes) throw std::runtime_error("Assistant text exceeds 2 MiB");
    if (key_.size() >= 8 && text.find(key_) != std::string::npos)
        throw std::runtime_error("API returned credential material");
    return text;
}

} // namespace c2prop
