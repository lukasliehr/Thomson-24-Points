#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
g++ -std=c++20 -O3 -march=x86-64-v3 -static-libstdc++ -static-libgcc -funroll-loops -fPIC -shared oracle.cpp -o fast.so
g++ -std=c++20 -O3 -march=x86-64-v3 -static-libstdc++ -static-libgcc -funroll-loops -fPIC -shared -DSUBDIVIDE oracle.cpp -o stable.so
