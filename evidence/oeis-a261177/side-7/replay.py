"""Rebuild the finite case tree and replay its cutting-planes certificates."""
from hashlib import sha256
from pathlib import Path
import argparse
import json
import shutil
import subprocess
import sys
import tempfile

base = Path(__file__).resolve().parent
source = base / "source"
parser = argparse.ArgumentParser()
parser.add_argument("--veripb", default="veripb")
parser.add_argument("--cxx", default="c++")
args = parser.parse_args()
rows = json.loads((base / "manifest.json").read_text())
by_case = {tuple(row["case"]): row for row in rows}
assert len(by_case) == len(rows)
threshold = "57193"

def digest(file):
    h = sha256()
    with Path(file).open("rb") as f:
        for block in iter(lambda: f.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()

def model_cmd(name, out, branch):
    return [sys.executable, "-B", str(source / name), threshold, str(out), *map(str, branch)]

def visit(branch, visited):
    if branch in by_case:
        visited.add(branch)
        return
    assert len(branch) < 3, f"uncovered branch {branch}"
    name = ("case_pb.py", "case_pb4.py", "case_pb5.py")[len(branch)]
    choices = json.loads(subprocess.check_output(model_cmd(name, "/dev/null", (*branch, -1))))
    for i in range(len(choices)):
        visit((*branch, i), visited)

visited = set()
visit((), visited)
assert visited == set(by_case)
print(f"Complete prefix tree with {len(visited)} leaves.", flush=True)
with tempfile.TemporaryDirectory() as td:
    temp = Path(td)
    exe, table = temp / "layouts", temp / "initial-table.txt"
    subprocess.run([args.cxx, "-O3", "-std=c++17", str(source / "generate_layouts.cpp"), "-o", str(exe)], check=True)
    with table.open("wb") as f:
        subprocess.run([str(exe)], stdout=f, check=True)
    assert table.read_bytes() == (source / "layouts.txt").read_bytes()
    print("All group maxima and retained arrangements reproduced by full enumeration.", flush=True)
    subprocess.run([sys.executable, "-B", str(base / "check_witness.py")], check=True)
    model, trace = temp / "branch.opb", temp / "branch.pbp"
    for index, row in enumerate(rows, 1):
        subprocess.run(model_cmd(row["generator"], model, row["case"]), check=True, stdout=subprocess.DEVNULL)
        assert digest(model) == row["model_sha256"], row["case"]
        with trace.open("wb") as f:
            subprocess.run(["zstd", "-dq", "-c", str(base / "proofs" / (row["proof_sha256"] + ".pbp.zst"))], check=True, stdout=f)
        assert digest(trace) == row["proof_sha256"], row["case"]
        result = subprocess.run([args.veripb, str(model), str(trace)], check=True, capture_output=True, text=True)
        assert "s VERIFIED UNSATISFIABLE" in result.stdout + result.stderr, row["case"]
        if index % 20 == 0 or index == len(rows):
            print(f"Verified {index} of {len(rows)} models.", flush=True)
print("All integer models exclude a board scoring 57,193 or more.")
