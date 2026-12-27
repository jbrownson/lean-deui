#!/usr/bin/env python3
import hashlib,pathlib,shutil,sys
study=pathlib.Path(__file__).resolve().parent
root=pathlib.Path(sys.argv[1]).resolve()
bridge=root/"native/fidget-bridge"
def blob(p):
    b=p.read_bytes()
    return hashlib.sha1(f"blob {len(b)}\0".encode()+b).hexdigest()
assert blob(bridge/"Cargo.lock")=="382e164d2a6f318ad9c8112593c869d9a07dda08"
assert blob(bridge/"Cargo.toml")=="da23979b2686a3752f347888fbc54ed8098fea86"
assert (root/"lean-toolchain").read_text().strip()=="leanprover/lean4:v4.34.0"
assert not (bridge/"src/incremental_study.rs").exists()
assert not (root/"Spike/FidgetIncrementalFixture.lean").exists()
shutil.copyfile(study/"Fixture.lean",root/"Spike/FidgetIncrementalFixture.lean")
with (root/"lakefile.lean").open("a") as f:
    f.write("\nlean_exe fidget_incremental_fixture where\n  root := `Spike.FidgetIncrementalFixture\n  supportInterpreter := true\n")
shutil.copyfile(study/"incremental_study.rs",bridge/"src/incremental_study.rs")
(bridge/"src/bin").mkdir(exist_ok=True)
shutil.copyfile(study/"driver.rs",bridge/"src/bin/retained_study.rs")
with (bridge/"src/lib.rs").open("a") as f:
    f.write('\n#[cfg(target_arch="wasm32")]\nmod incremental_study;\n')
with (bridge/"Cargo.toml").open("a") as f:
    f.write('\n[target.\'cfg(target_arch = "wasm32")\'.dependencies]\nwasm-bindgen = "=0.2.131"\n')
# wasm-bindgen is already in exact vendor lock. Add direct edge only.
p=bridge/"Cargo.lock";s=p.read_text()
old='name = "geometry-spike"\nversion = "0.1.0"\ndependencies = [\n "fidget-core",\n "fidget-raster",\n "nalgebra",\n]'
assert s.count(old)==1 and 'name = "wasm-bindgen"\nversion = "0.2.131"' in s
p.write_text(s.replace(old,old[:-1]+' "wasm-bindgen",\n]'))
print("Archived study prepared; lock only adds existing wasm-bindgen direct edge")
