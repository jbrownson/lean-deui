#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")/.."
mkdir -p deb32/root qemu
cat > deb32/urls.txt <<'URLS'
https://deb.debian.org/debian/pool/main/g/gcc-14/libatomic1_14.2.0-19_i386.deb
https://deb.debian.org/debian/pool/main/g/gcc-14/libgcc-s1_14.2.0-19_i386.deb
https://deb.debian.org/debian/pool/main/g/gcc-14/libstdc++6_14.2.0-19_i386.deb
https://deb.debian.org/debian/pool/main/g/glibc/libc6_2.41-12+deb13u5_i386.deb
https://deb.debian.org/debian/pool/main/g/gmp/libgmp10_6.3.0+dfsg-3_i386.deb
https://deb.debian.org/debian/pool/main/libf/libffi/libffi8_3.4.8-2_i386.deb
https://deb.debian.org/debian/pool/main/libu/libunwind/libunwind8_1.8.1-0.1_i386.deb
https://deb.debian.org/debian/pool/main/libu/libuv1/libuv1t64_1.50.0-2_i386.deb
https://deb.debian.org/debian/pool/main/libz/libzstd/libzstd1_1.5.7+dfsg-1_i386.deb
https://deb.debian.org/debian/pool/main/o/openssl/libssl3t64_3.5.9-1~deb13u1_i386.deb
https://deb.debian.org/debian/pool/main/x/xz-utils/liblzma5_5.8.1-1+deb13u2_i386.deb
https://deb.debian.org/debian/pool/main/z/zlib/zlib1g_1.3.dfsg+really1.3.1-1+deb13u1_i386.deb
https://deb.debian.org/debian/pool/main/g/glibc/libc6-dev_2.41-12+deb13u5_i386.deb
https://deb.debian.org/debian/pool/main/g/gcc-14/libstdc++-14-dev_14.2.0-19_i386.deb
https://deb.debian.org/debian/pool/main/g/gcc-14/libgcc-14-dev_14.2.0-19_i386.deb
URLS
while read -r url;do f=${url##*/}; curl -fsSL --retry 2 "$url" -o "deb32/$f";dpkg-deb -x "deb32/$f" deb32/root;rm "deb32/$f";done < deb32/urls.txt
# exact qemu 10.0.13 package may be superseded: discover a current trixie static qemu-user package from official Debian index.
curl -fsSL --retry 2 https://deb.debian.org/debian/pool/main/q/qemu/ > qemu/index.html
f=$(grep -o 'qemu-user_[^" ]*amd64.deb' qemu/index.html | sort -u | grep 'deb13' | tail -1)
test -n "$f"
curl -fsSL --retry 2 "https://deb.debian.org/debian/pool/main/q/qemu/$f" -o qemu/qemu.deb
dpkg-deb --fsys-tarfile qemu/qemu.deb |tar -xf - -C qemu ./usr/bin/qemu-i386
rm qemu/qemu.deb
qemu/usr/bin/qemu-i386 --version
