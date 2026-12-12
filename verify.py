"""Clean-room Lean build, public type checks, allowlist and fresh replay."""
from pathlib import Path
import hashlib
import json
import re
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parent
lib = [Path("Spike.lean")] + sorted(p.relative_to(root) for p in (root/"Spike").glob("*.lean"))
inputs = lib + [Path(f) for f in ["Audit.lean", "Statements.lean", "lean-toolchain",
                                "lakefile.toml", "lake-manifest.json", "verify.py"]]
if json.loads((root/"lake-manifest.json").read_text())["packages"] != []:
    sys.exit("Unexpected dependency")
signatures = (root/"Statements.lean").read_text(encoding="utf-8")
names = []
for file in lib:
    text = (root/file).read_text(encoding="utf-8")
    reject = r"\b(axiom|sorry|sorryAx|admit|native_decide|unsafe|partial|ofReduceBool|ofReduceNat|skipKernelTC|implemented_by|extern|run_cmd|run_tac|trustCompiler)\b"
    if re.search(reject, text):
        sys.exit(f"Unexpected token in {file}")
    names += re.findall(r"^theorem (\w+)", text, re.M)
for command in ("#check", "#print axioms"):
    if sorted(names) != sorted(re.findall(r"^"+command+r" Spike\.(\w+)$", signatures, re.M)):
        sys.exit("Statement check list is incomplete")
logs = {}
with tempfile.TemporaryDirectory(dir=root, prefix=".check-") as scratch:
    tmp = Path(scratch)
    for p in inputs:
        (tmp/p).parent.mkdir(exist_ok=True)
        (tmp/p).write_bytes((root/p).read_bytes().replace(b"\r\n", b"\n"))

    def run(cmd, *checks):
        print("+", cmd, flush=True)
        result = subprocess.run(cmd.split(), cwd=tmp, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, encoding="utf8", errors="replace")
        out = result.stdout
        if result.returncode or any(w in out for w in ["error:", "warning:", "sorryAx"]) or any(
                w not in out for w in checks):
            sys.exit(out + f"\n{cmd} failed")
        return "$ " + cmd + "\n" + out.strip() + "\nexit 0\n"

    logs["build"] = run("lean --version", "4.36.0", "611c117b") + run("lake --version", "4.36.0")
    logs["build"] += run("lake build", "Build completed successfully")
    logs["statements"] = run("lake env lean Statements.lean", *[f"'Spike.{n}'" for n in names])
    logs["axioms"] = run("lake env lean Audit.lean", f"PASS {len(lib)} modules,",
                         *["MODULE " + ".".join(p.with_suffix("").parts) + " (" for p in lib])
    logs["replay"] = run("lake env leanchecker --fresh --verbose Spike",
                         "replaying Spike with --fresh")
    logs["sha256"] = "".join(hashlib.sha256((tmp/p).read_bytes()).hexdigest() +
                             "  " + p.as_posix() + "\n" for p in inputs)
if "--record" in sys.argv:
    dest = root/"verification"
    dest.mkdir(exist_ok=True)
    for name, data in logs.items():
        (dest/(name+".txt")).write_bytes(data.encode("utf8"))
print("PASS", len(names), "public theorems with types and axiom reports")
print(logs["axioms"].splitlines()[-2])
print("PASS fresh kernel replay")
