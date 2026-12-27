#!/usr/bin/env python3
"""Fast consistency checks for this project. Lean checks the actual proofs."""

import argparse
import hashlib
import json
import os
import re
import subprocess
from pathlib import Path
from urllib.error import URLError
from urllib.request import Request, urlopen

try:
    import tomllib
except ImportError:
    import tomli as tomllib

import jsonschema
import yaml

ROOT = Path(__file__).resolve().parents[1]
SCHEMA_REV = "99c678e569c7c4c0772db297c5ddd5e4c9b6322e"
SCHEMA_URLS = (
    "https://raw.githubusercontent.com/mathlib-initiative/formalization.yaml/"
    f"{SCHEMA_REV}/schema/v0.4.schema.json",
    "https://api.github.com/repos/mathlib-initiative/formalization.yaml/contents/"
    f"schema/v0.4.schema.json?ref={SCHEMA_REV}",
)
SCHEMA_HASH = "25ff6b25ca4511635aff4443cf20480c15e59dddf19591c730950b442ea54fce"
LICENSE_HASH = "b40930bbcf80744c86c46a12bc9da056641d722716c378f5659b9e555ef833e1"
TARGETS = [
    "StrictPolya.counting_bound",
    "StrictPolya.strict_polya",
    "StrictPolya.spectral_data",
    "StrictPolya.operator_spectrum",
]
AUXILIARY = ["StrictPolya.counting_bound_pairing"]
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
AUTHORS = ["Xiang He", "Quanyu Tang", "Zuoqin Wang"]


def require(ok, message):
    if not ok:
        raise SystemExit(f"error: {message}")


def load_json(path):
    def unique(pairs):
        result = dict(pairs)
        require(len(result) == len(pairs), f"duplicate key in {path}")
        return result

    return json.loads(Path(path).read_text(encoding="utf-8"), object_pairs_hook=unique)


class UniqueSafeLoader(yaml.SafeLoader):
    """Reject ambiguous keys before PyYAML can merge or overwrite them."""

    def construct_mapping(self, node, deep=False):
        keys = set()
        for key, _ in node.value:
            line = key.start_mark.line + 1
            require(key.tag != "tag:yaml.org,2002:merge", f"YAML merge key on line {line}")
            value = self.construct_object(key, deep=deep)
            require(isinstance(value, str), f"non-string YAML key on line {line}")
            require(value not in keys, f"duplicate YAML key {value!r} on line {line}")
            keys.add(value)
        return super().construct_mapping(node, deep=deep)


def load_mapping(path):
    raw = Path(path).read_bytes()
    require(len(raw) <= 256 * 1024, f"{path} exceeds 256 KiB")
    doc = yaml.load(raw.decode("utf-8"), Loader=UniqueSafeLoader)
    require(isinstance(doc, dict), f"{path} must contain one mapping")
    return doc


def fetch_schema():
    failures = []
    for url in SCHEMA_URLS:
        request = Request(url, headers={"Accept": "application/vnd.github.raw+json"})
        try:
            with urlopen(request, timeout=30) as response:
                return response.read()
        except (TimeoutError, URLError) as error:
            failures.append(str(error))
    raise SystemExit(f"Could not fetch the pinned schema. Try --schema PATH. {failures}")


def check_metadata(schema_path):
    schema = schema_path.read_bytes() if schema_path else fetch_schema()
    require(hashlib.sha256(schema).hexdigest() == SCHEMA_HASH, "wrong schema hash")
    meta = load_mapping("formalization.yaml")
    jsonschema.validate(meta, json.loads(schema))
    require(meta["version"] == "v0.4", "expected formalization.yaml v0.4")
    project = meta["project"]
    require(0 < len(project["name"].strip()) <= 300, "invalid project name")
    require(project["authors"] == AUTHORS, "author list changed")
    require(project["responsible_maintainers"], "missing responsible maintainer")
    require(0 < len(project["description"].strip()) <= 10000, "invalid project description")
    require(project["license"] == "Apache-2.0", "unexpected license in metadata")
    license_hash = hashlib.sha256(Path("LICENSE").read_bytes()).hexdigest()
    require(license_hash == LICENSE_HASH, "license differs from the recorded Apache-2.0 text")
    citation = load_mapping("CITATION.cff")
    require(citation["license"] == project["license"], "citation license mismatch")
    names = [person["given-names"] + " " + person["family-names"] for person in citation["authors"]]
    require(names == AUTHORS, "citation authors differ from formalization.yaml")
    require(citation["title"] == project["name"], "citation title differs from project name")
    require(meta["classification"] == {"arxiv": ["math.SP", "math.AP"], "msc2020": ["35P15", "35J05"]},
            "review the subject classifications")
    require(any(src["relationship"] == "formalizes" for src in meta["sources"]), "missing manuscript")
    require(meta["automation"]["methods"] and meta["review"]["status"], "review production metadata")
    status = meta["status"]
    require(status["sorry_count"] == status["sorry_in_definitions"] == 0, "proof holes reported")
    require(set(status["axioms"]) == AXIOMS, "unexpected axiom list")
    require([r["declaration"] for r in status["main_results"]] == TARGETS, "main results changed")
    for entry in status["main_results"]:
        require(entry["file"] == "Solution.lean" and entry["comparator_config"] == "comparator.json",
                f"check the location of {entry['declaration']}")
        require(entry["sorry_count"] == 0 and set(entry["axioms"]) == AXIOMS, "check result status")
    print("Metadata, author list, citation and license verified.")


def check_packages():
    lean = Path("lean-toolchain").read_text().strip()
    require(re.fullmatch(r"leanprover/lean4:v\d+\.\d+\.\d+", lean), "expected a stable Lean release")
    lake = tomllib.loads(Path("lakefile.toml").read_text())
    require(set(lake["defaultTargets"]) == {"StrictPolya", "Solution", "Challenge"}, "Lake targets")
    manifest = load_json("lake-manifest.json")
    require(manifest["name"] == lake["name"] == "StrictPolya", "Lake package name mismatch")
    packages = manifest["packages"]
    for pkg in packages:
        require(pkg["type"] == "git" and re.fullmatch(r"https://github[.]com/[a-zA-Z0-9._-]+/[a-zA-Z0-9._-]+", pkg["url"])
                and re.fullmatch("[0-9a-f]{40}", pkg["rev"]), f"unlocked package {pkg['name']}")
    mathlib, = [pkg for pkg in packages if pkg["name"] == "mathlib"]
    require(lake["require"] == [{"name": "mathlib", "git": mathlib["url"], "rev": mathlib["rev"]}],
            "Mathlib in lakefile.toml must match lake-manifest.json")
    require(mathlib["url"] == "https://github.com/leanprover-community/mathlib4",
            "check Mathlib upstream")
    pin = Path(".lake/packages/mathlib/lean-toolchain")
    if pin.exists():
        require(lean == pin.read_text().strip(), "Mathlib expects a different toolchain")
    print(f"{lean} with {len(packages)} pinned packages.")


def code_only(text):
    """Remove nested block comments, line comments and strings for simple source checks."""
    tokens = re.compile(r'/-|-/|--[^\n]*|"(?:[^"\\]|\\.)*"')
    delimiters = re.compile(r"/-|-/")
    pos, depth, out = 0, 0, []
    while match := (delimiters if depth else tokens).search(text, pos):
        if depth == 0:
            out.extend((text[pos:match.start()], " "))
        if match[0] == "/-":
            depth += 1
        elif depth and match[0] == "-/":
            depth -= 1
        pos = match.end()
    require(depth == 0, "unterminated comment")
    return "".join(out) + text[pos:]


def signatures(text, extra=()):
    matches = re.findall(r"^theorem (\w+)(.*?) := by\n", text, flags=re.S | re.M)
    require(["StrictPolya." + name for name, _ in matches] == TARGETS + list(extra), "unexpected result names")
    return matches[:len(TARGETS)]


def check_sources():
    config = load_json("comparator.json")
    require(set(config) == {"challenge_module", "solution_module", "theorem_names", "permitted_axioms"},
            "unexpected Comparator fields")
    require(config["challenge_module"] == "Challenge" and config["solution_module"] == "Solution",
            "unexpected entry points")
    require(config["theorem_names"] == TARGETS, "Comparator must check all four targets")
    require(set(config["permitted_axioms"]) == AXIOMS, "unexpected permitted axioms")
    imports, sources = {}, {}
    for root, dirs, files in os.walk("."):
        dirs[:] = [d for d in dirs if d not in {".git", ".lake", ".venv", "logs"}]
        for name in files:
            path = Path(root) / name
            if path.suffix != ".lean":
                continue
            require(not path.is_symlink(), f"symlink: {path}")
            raw = path.read_text(encoding="utf-8")
            text = code_only(raw)
            require(re.match(r"\s*module\s", text), f"missing module header: {path}")
            n = len(raw.splitlines())
            require(n <= 10000, f"over 10,000 lines: {path}")
            module = ".".join(path.with_suffix("").parts)
            if module == "Challenge":
                require(n <= 1000 and path.stat().st_size <= 100 * 1024, "Challenge exceeds registry limits")
                require(text.count("sorry") == len(TARGETS), "unexpected statement placeholders")
            else:
                require(not re.search(r"\b(sorry|admit|sorryAx|native_decide|axiom|unsafe|"
                                      r"ofReduceBool|ofReduceNat|trustCompiler)\b", text),
                        f"check proof source: {path}")
            sources[module] = raw
            imports[module] = re.findall(r"^\s*(?:(?:public|meta) )*import ([\w.]+)", text, re.M)
    require(imports["Challenge"] and all(m.startswith("Mathlib.") for m in imports["Challenge"]),
            "the statement must import only Mathlib")
    definitions = sources["StrictPolya.Statement"].split("end StrictPolya")[0]
    challenge = sources["Challenge"]
    for dep in ("Analysis.InnerProductSpace.LinearPMap", "Analysis.InnerProductSpace.l2Space",
                "Analysis.Normed.Operator.Compact.Basic"):
        challenge = challenge.replace(f"public import Mathlib.{dep}\n", "")
    require(challenge.startswith(definitions), "statement definitions have diverged")
    require(signatures(sources["Solution"], AUXILIARY) == signatures(challenge), "signatures differ")

    seen, pending = set(), ["Solution"]
    while pending:
        mod = pending.pop()
        if mod in seen or mod.split(".")[0] in {"Lean", "Mathlib"}:
            continue
        require(mod != "Challenge", "Solution depends on Challenge")
        require(mod in imports, f"missing proof module {mod}")
        seen.add(mod)
        pending.extend(imports[mod])
    checks = {"verification.Audit", "verification.CompareTypes", "verification.Dependencies"}
    require(set(sources) - seen == checks | {"Challenge"},
            f"check files outside the solution: {sorted(set(sources) - seen)}")
    print(f"{len(sources)} Lean sources checked. Solution reaches {len(seen)} modules.")
    print("Definition text and all four theorem signatures match.")


def check_snapshot():
    """Check the tracked source tree and the coverage of its hash manifest."""
    if not Path(".git").exists():
        return
    records = subprocess.check_output(["git", "ls-files", "--stage", "-z"]).decode().split("\0")
    paths = []
    for record in filter(None, records):
        attrs, name = record.split("\t", 1)
        path = Path(name)
        require(attrs.split()[0] in ("100644", "100755"), f"unexpected Git mode: {name}")
        require(not path.is_symlink() and path.is_file(), f"expected a regular file: {name}")
        require(".lake" not in path.parts and path.suffix.lower() not in {
            ".tex", ".pdf", ".olean", ".ilean", ".a", ".bc", ".dll", ".dylib",
            ".o", ".obj", ".so", ".trace", ".zip", ".ndjson", ".log", ".pyc"
        }, f"unexpected tracked file: {name}")
        require(not path.read_bytes().startswith(b"version https://git-lfs."), f"LFS pointer: {name}")
        if name != "verification/SHA256SUMS":
            paths.append(name)
    manifest = Path("verification/SHA256SUMS")
    require(manifest.is_file(), "missing source manifest")
    expected = "".join(f"{hashlib.sha256(Path(p).read_bytes()).hexdigest()}  {p}\n" for p in sorted(paths))
    require(manifest.read_text() == expected, "source files differ from verification/SHA256SUMS")
    print(f"Checked the complete manifest of {len(paths)} tracked source files.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--schema", type=Path, help="use a local copy of the pinned v0.4 schema")
    args = parser.parse_args()
    if args.schema:
        args.schema = args.schema.resolve()
    os.chdir(ROOT)
    check_packages()
    check_sources()
    check_metadata(args.schema)
    check_snapshot()
