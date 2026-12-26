#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")/.."
sys="$PWD/deb32/root";clang="$PWD/emsdk/upstream/bin/clang";cpp="$PWD/emsdk/upstream/bin/clang++"
gccdir="$sys/usr/lib/gcc/i686-linux-gnu/14";lib="$sys/usr/lib/i386-linux-gnu";rt="$PWD/aot-spike/runtime-fixed"
headers=(--target=i686-linux-gnu -m32 -msse2 -mfpmath=sse --sysroot="$sys" -isystem "$sys/usr/include/i386-linux-gnu" -isystem "$sys/usr/include" -isystem /usr/include -idirafter /usr/include/x86_64-linux-gnu -I "$PWD/toolchain32/include")
"$cpp" -isystem "$sys/usr/include/c++/14" -isystem "$sys/usr/include/i386-linux-gnu/c++/14" "${headers[@]}" -fPIC -O2 -std=c++20 -shared -nostdlib -fuse-ld=/usr/bin/ld "$rt/string_data_interpose.cpp" -o "$rt/string_data_i386.so"
"$clang" "${headers[@]}" -fPIC -O2 -c "$rt/string_list_regression.c" -o "$rt/string_list_regression_i386.o"
"$clang" --target=i686-linux-gnu -m32 --sysroot="$sys" -fuse-ld=/usr/bin/ld -nostdlib -no-pie "$lib/crt1.o" "$lib/crti.o" "$gccdir/crtbegin.o" "$rt/string_list_regression_i386.o" -L "$PWD/toolchain32/lib/lean" -L "$lib" -L "$gccdir" -Wl,-rpath-link,"$lib" -l:libleanshared.so -l:libc.so.6 -l:libgcc_s.so.1 "$gccdir/crtend.o" "$lib/crtn.o" -Wl,--dynamic-linker=/lib/ld-linux.so.2 -o "$rt/string_list_regression_i386"
lp="$PWD/toolchain32/lib/lean:$PWD/toolchain32/lib:$lib"
set +e
qemu/usr/bin/qemu-i386 "$sys/usr/lib/ld-linux.so.2" --library-path "$lp" "$rt/string_list_regression_i386" > "$rt/i386-regression-before.log" 2>&1;old=$?
qemu/usr/bin/qemu-i386 "$sys/usr/lib/ld-linux.so.2" --library-path "$lp" --preload "$rt/string_data_i386.so" "$rt/string_list_regression_i386" > "$rt/i386-regression-after.log" 2>&1;new=$?
set -e
echo before:$old after:$new;cat "$rt/i386-regression-before.log" "$rt/i386-regression-after.log"
test $old -eq 1 -a $new -eq 0
