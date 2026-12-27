"""Actual browser source-reader acceptance: exact graph export and download."""
from hashlib import sha1,sha256
from pathlib import Path
import subprocess

def source_probe(page,out,prefix,result):
    root=Path(__file__).resolve().parent.parent
    pinned=subprocess.check_output(["git","show",
      "c6f3f2252dfd396efe005465c267bc69faa5a5b8:Progred/Toolpaths.lean"],
      cwd=root.parent.parent)
    expected=(root/"project/Progred/Toolpaths.lean").read_bytes()
    assert expected==pinned and len(expected)==4787
    assert sha1(b"blob "+str(len(expected)).encode()+b"\0"+expected).hexdigest()=="a4c678fa67a75296bba980d3bfe15b0cbe60b38f"
    assert result["browsingOnly"] and result["expanded"] and result["refolded"]
    assert result["proofChecked"] is False and result["sourceBlocks"]==25
    assert result["referenceBlocks"]==16 and result["importReferences"]==28
    assert result["initial"]==result["restored"] and not result["dirtyAfter"] and not result["dirtyUndo"]
    assert bytes.fromhex(result["sourceHex"])==expected
    assert page.locator("#source-note").is_visible()
    assert "not rechecked" in page.locator("#source-note").inner_text()
    # Use the genuine public source export control; bytes originate from
    # LeanData.exportBytes on the live graph, not a stored .lean asset.
    with page.expect_download(timeout=60000) as info:
        page.locator("#export-lean").click()
    download=info.value
    assert download.suggested_filename=="Toolpaths.lean"
    dest=Path(out)/(prefix+"-export.lean")
    download.save_as(dest)
    actual=dest.read_bytes()
    assert actual==expected,"actual browser source download differs from pinned tracked bytes"
    return {"verified":True,"bytes":len(actual),"sha256":sha256(actual).hexdigest(),
            "sourceBlob":"a4c678fa67a75296bba980d3bfe15b0cbe60b38f",
            "download":dest.name,"proofChecked":False}
