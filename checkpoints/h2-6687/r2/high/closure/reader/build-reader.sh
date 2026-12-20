#!/bin/bash
set -euo pipefail
lib="$(lean --print-prefix)/lib/lean"
inc="$(lean --print-prefix)/include"
lean -j1 -c ReadPublic.c ReadPublic.lean
gcc -O2 -fPIC -o read-public ReadPublic.c storageNative.c -I"$inc" -L"$lib" -Wl,-rpath,"$lib" -Wl,--export-dynamic -lleanshared -lleanshared_1 -lleanshared_2 -lInit_shared -lzstd -lcrypto -pthread
