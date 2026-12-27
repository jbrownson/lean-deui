"""Optional static pack metadata verifier for actual source-library fixtures.

Integrate only in the next combined release. It preserves existing exact
fixture inventory and merely adds the three explicitly verified IDs.
"""
from hashlib import sha256
import json
import re

MODULES = [
    ("editor-source-lean-data", "Progred/LeanData.lean", "LeanData · source graph"),
    ("editor-source-projection-fields", "Progred/ProjectionFields.lean", "ProjectionFields · layout laws"),
    ("editor-source-display", "Progred/Display.lean", "Display · projection vocabulary"),
]
PART = 2 * 1024 * 1024
SOURCE_COMMIT = '1c30609006e8c4f6db0e87a42b276d66f58c4ec5'
HEX = re.compile(r"[0-9a-f]{64}")
GIT = re.compile(r"[0-9a-f]{40}")
def need(ok, message):
    if not ok: raise ValueError(message)

def source_library(z, source_reader):
    names = set(z.namelist())
    manifest = "project/source-library.json"
    expected_assets = {"project/examples/" + m[0] + ".gid" for m in MODULES}
    marker="project/wasm-source-library"
    if manifest not in names:
        need(marker not in names and not names.intersection(expected_assets), "Unprofiled source library assets")
        return None
    need(marker in names and z.read(marker).decode().strip()=="1","Missing source library profile marker")
    need(source_reader, "Source library requires browser/source reader profile")
    data = json.loads(z.read(manifest))
    need(data.get("format") == 1 and data.get("schema") == "imported-source-snapshot"
         and data.get("proofCheckedInBrowser") is False
         and data.get("sourceCommit")==SOURCE_COMMIT and data.get("gidLayout")=="compact",
         "Invalid source library provenance")
    rows = data.get("modules")
    need(isinstance(rows, list) and len(rows) == len(MODULES), "Invalid source library module list")
    need(expected_assets <= names, "Missing source library GID asset")
    for row, (slug,file,title) in zip(rows,MODULES):
        need((row.get("id"),row.get("file"),row.get("title")) == (slug,file,title),
             "Unexpected source library fixture")
        for key in ("sourceSha256","gidSha256","canonicalGidSha256","outlineSha256"):
            need(isinstance(row.get(key),str) and HEX.fullmatch(row[key]), "Invalid source hash")
        need(isinstance(row.get("sourceBlob"),str) and GIT.fullmatch(row["sourceBlob"]), "Invalid source blob")
        for key in ("sourceBytes","gidBytes","canonicalGidBytes","blocks","sameModuleReferences","referenceBlocks","resolvedImportOccurrences"):
            need(type(row.get(key)) is int and row[key]>0, "Invalid source library statistic")
        need(row["gidBytes"] <= PART and row["canonicalGidBytes"]<=16*1024*1024 and row["sourceBytes"]<=128*1024 and row["blocks"]<=512 and row["sameModuleReferences"]<=8192 and row["referenceBlocks"] <= row["blocks"],
             "Source library fixture/statistic exceeds bound")
        path="project/examples/"+slug+".gid"
        need(z.getinfo(path).file_size==row["gidBytes"], "Source library GID size differs")
        with z.open(path) as fp:
            digest=sha256()
            while chunk:=fp.read(1024*1024):digest.update(chunk)
        need(digest.hexdigest()==row["gidSha256"], "Source library GID checksum differs")
    return data

def source_library_ids(data):
    return tuple(row["id"] for row in data["modules"]) if data else ()
