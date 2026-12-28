# Make is the native developer entry point. Lake owns the compiled
# dependency graph; the launcher checks/provisions only local build files.
# System prerequisites are installed separately by the developer.
# Linux checks an explicitly installed SDK; macOS can provision pinned local files.
.DEFAULT_GOAL := build
.PHONY: build run deps check-deps

build:
	@./run --build

run:
	@./run $(ARGS)

deps:
	@./run --setup

check-deps:
	@./run --check-deps
