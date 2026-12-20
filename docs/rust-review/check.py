"""Check the pinned Rust ranges and the decisions linked from the review."""
from collections import Counter, defaultdict
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
RUST = Path(sys.argv[1]).expanduser() if len(sys.argv) > 1 else Path.home() / "git/progred"
PIN = "2e97eef1010a72ec3d2ce7da807cfd6497fc40e7"
LINK = re.compile(r"\[\x60[^\x60]+\x60 (\d+)–(\d+)\]\(https://github.com/jbrownson/progred/blob/"
                  + PIN + r"/([^#]+\.rs)#L(\d+)-L(\d+)\)")


def git(*args):
    return subprocess.check_output(["git", "-C", str(RUST), *args])


def source():
    paths = git("ls-tree", "-r", "--name-only", PIN).decode().splitlines()
    names = [name for name in paths if name.endswith(".rs")]
    requests = "".join(f"{PIN}:{name}\n" for name in names)
    reply = subprocess.run(["git", "-C", str(RUST), "cat-file", "--batch"],
                           input=requests.encode(), stdout=subprocess.PIPE, check=True).stdout
    offset = 0
    for name in names:
        start = reply.index(b"\n", offset) + 1
        end = start + int(reply[offset:start].split()[2])
        yield name, len(reply[start:end].decode().splitlines())
        offset = end + 1


def decisions():
    topics = {}
    status = None
    for line in (HERE / "decisions.md").read_text().splitlines():
        if line.startswith("## "):
            status = line[3:]
        if line.startswith("### "):
            slug = "-".join(line[4:].lower().split())
            if slug in topics or status not in {"Basics", "Adopted", "Keep", "Decide", "Defer"}:
                sys.exit(f"Check topic in decisions.md: {line}")
            topics[slug] = status
    return topics


def check():
    ranges = defaultdict(list)
    counts = Counter()
    topics = decisions()
    used = set()
    rows = defaultdict(Counter)
    for file in sorted(HERE.glob("*.md")):
        for row in file.read_text().splitlines():
            if not row.startswith("[`"):
                continue
            links, label, note = row.split(" | ")
            decision, arrow, current = label.partition(" → ")
            if decision not in {"Take", "Discuss", "Present", "Skip"} or not note.strip():
                sys.exit(f"Missing decision or note in {file.name}: {row}")
            if decision in {"Discuss", "Present"}:
                match = re.fullmatch(r"\[(\w+)\]\(decisions\.md#([a-z0-9-]+)\)", current)
                if not match or topics.get(match[2]) != match[1]:
                    sys.exit(f"Check decision in {file.name}: {label}")
                used.add(match[2])
                rows[decision][match[1]] += 1
            elif arrow:
                sys.exit(f"Unexpected decision in {file.name}: {label}")
            for link in links.split("<br>"):
                match = LINK.fullmatch(link)
                if not match or match.groups()[:2] != match.groups()[-2:]:
                    sys.exit(f"Check {file.name}: {link}")
                first, last, name, _, _ = match.groups()
                ranges[name].append((int(first), int(last)))
                counts[decision] += int(last) - int(first) + 1
    if topics.keys() - used:
        sys.exit(f"Unreferenced topics: {sorted(topics.keys() - used)}")
    sizes = dict(source())
    if set(sizes) != set(ranges):
        sys.exit(f"Files missing or unexpected: {sorted(set(sizes) ^ set(ranges))}")
    for name, size in sizes.items():
        expected = 1
        for first, last in sorted(ranges[name]):
            if first != expected or last < first or last > size:
                sys.exit(f"{name} expected line {expected}, got {first}–{last}")
            expected = last + 1
        if expected != size + 1:
            sys.exit(f"{name} stops at {expected - 1} of {size} lines")
    print(f"{len(sizes)} files, {sum(map(len, ranges.values()))} ranges, {sum(sizes.values())} lines")
    print(dict(counts))
    print(f"Topics: {dict(Counter(topics.values()))}")
    for decision, statuses in rows.items():
        print(f"{decision}: {sum(statuses.values())} rows {dict(statuses)}")
    changes = git("diff", "--name-status", PIN, "--", "*.rs").decode()
    if changes:
        print("Tracked Rust changes since review")
        print(changes, end="")


if __name__ == "__main__":
    check()
