#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")/.."
mkdir -p browser-deb/root
base='https://deb.debian.org/debian-security/pool/updates/main/c/chromium'
for p in chromium-headless-shell chromium-common;do f="${p}_156.0.8078.159-1~deb13u1_amd64.deb";curl -fsSL --retry 2 "$base/$f" -o "browser-deb/$f";dpkg-deb -x "browser-deb/$f" browser-deb/root;rm "browser-deb/$f";done
ldd browser-deb/root/usr/lib/chromium/chromium-headless-shell |grep 'not found' || true
