#!/bin/bash
set -eu
cd "$(dirname "$0")"
g++ -std=c++20 -O3 -march=x86-64-v3 -Wall -static-libstdc++ -static-libgcc box.cpp -o boxtest
