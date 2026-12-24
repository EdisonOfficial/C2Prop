#!/usr/bin/env bash
set -euo pipefail
ROOT_DIR="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT_DIR"
mkdir -p build
g++ -std=c++20 -O2 -Wall -Wextra -Wpedantic -Werror \
  -Ifrontend -Icompiler -Iverifier \
  tests/test_cpp_codegen.cpp compiler/PropCompiler.cpp \
  -o build/test_cpp_codegen
./build/test_cpp_codegen
