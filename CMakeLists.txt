cmake_minimum_required(VERSION 3.16)
project(C2Prop VERSION 0.1.0 LANGUAGES CXX)

set(CMAKE_CXX_STANDARD 20)
set(CMAKE_CXX_STANDARD_REQUIRED ON)
set(CMAKE_CXX_EXTENSIONS OFF)

add_executable(c2prop
    src/main.cpp
    frontend/ClangFrontend.cpp
    frontend/CppFrontend.cpp
    compiler/PropCompiler.cpp
    verifier/Verifier.cpp
)

target_include_directories(c2prop PRIVATE
    ${CMAKE_CURRENT_SOURCE_DIR}/frontend
    ${CMAKE_CURRENT_SOURCE_DIR}/compiler
    ${CMAKE_CURRENT_SOURCE_DIR}/verifier
)

target_compile_options(c2prop PRIVATE -Wall -Wextra -Wpedantic)

option(C2PROP_ENABLE_PROVER "Enable API proof generation and repair with libcurl" OFF)
if(C2PROP_ENABLE_PROVER)
    find_package(CURL 7.62 REQUIRED)
    target_sources(c2prop PRIVATE prover/ApiClient.cpp prover/ProofText.cpp prover/Prover.cpp)
    target_link_libraries(c2prop PRIVATE CURL::libcurl)
    target_compile_definitions(c2prop PRIVATE C2PROP_ENABLE_PROVER=1)
endif()
