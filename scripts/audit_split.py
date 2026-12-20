#!/usr/bin/env python3
"""Check the application against its pinned library with Python 3.9+.

This checks the source and import graph. The Lean builds and Audit.lean files
check elaboration and transitive axiom dependencies separately.
"""
import argparse
import json
import os
from pathlib import Path
import re
import sys
import subprocess
from graphlib import TopologicalSorter

LIB = "LevyIntegration"
APP = "LevySHE"
SIBLING = "../levy-integration-lean"
LIB_URL = "https://github.com/JuanJimenez961/levy-integration-lean.git"
BYPASS = re.compile(
    r"\b(?:sorry|sorryAx|admit|axiom|unsafe|native_decide|implemented_by|extern|run_tac)\b"
    r"|\bset_option\s+(?:debug\.|allowUnsafe|warn\.sorry)"
)
# Inspect comments too. General integral limit uniqueness is permitted.
APPLICATION = re.compile(
    r"LevySHE|uniqueness_SHE|\bSHE\b|Mild|\bheat\b|HeatKernel|heatWeight"
    r"|Chong(?!\s*(?:and|&|[-–—]+)\s*Kl[üu]ppelberg)"
    r"|\bComparison\s+d\b|MomentComparison|theorem_1_1|corollary_1_2"
    r"|InitialData|ConvolutionPair|terminalKernel|StoppedMomentLaw|TruncatedJumpLaw"
    r"|stochastic\s+convolution|parabolic\s+Anderson",
    re.IGNORECASE,
)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def clean(text):
    """Erase nested Lean comments and string literals, keeping line breaks."""
    chars = list(text)
    depth, quoted, i = 0, False, 0
    while i < len(text):
        pair = text[i:i+2]
        if not quoted and pair == "/-":
            depth += 1
            size = 2
        elif depth and pair == "-/":
            depth -= 1
            size = 2
        elif not depth and not quoted and pair == "--":
            end = text.find("\n", i)
            size = (len(text) if end == -1 else end) - i
        elif not depth and text[i] == '"':
            quoted = not quoted
            size = 1
        elif depth or quoted:
            size = 2 if quoted and text[i] == "\\" else 1
        else:
            i += 1
            continue
        for k in range(i, min(i + size, len(text))):
            if chars[k] != "\n":
                chars[k] = " "
        i += size
    require(not quoted and not depth, "Unterminated Lean string or comment")
    return "".join(chars)


def requirements(file, expected_name):
    text = file.read_text(encoding="utf-8")
    try:
        import tomllib
    except ImportError:
        # The system Python on older macOS releases has no TOML parser.
        # Read the [[require]] tables and quoted fields used by these packages.
        project = re.split(r"(?m)^\s*\[", text, 1)[0]
        name = re.search(r"""(?m)^\s*name\s*=\s*["']([^"'\n]+)["']""", project)
        package_name = name and name.group(1)
        header = r"(?m)^\s*\[\[\s*require\s*\]\]\s*(?:#.*)?$"
        tables = re.split(header, text)[1:]
        require(len(tables) == len(re.findall(r"(?m)^\s*\[+\s*require\b", text)),
                f"{file}: use Python 3.11+ for other TOML layouts")
        rows = []
        for block in tables:
            body = re.split(r"(?m)^\s*\[", block, 1)[0]
            fields = re.findall(r"""(?m)^\s*(\w+)\s*=\s*["']([^"'\n]*)["']""", body)
            rows.append(dict(fields))
    else:
        config = tomllib.loads(text)
        package_name, rows = config["name"], config.get("require", [])
    require(package_name == expected_name, f"{file}: expected package name {expected_name}")
    by_name = {entry["name"]: entry for entry in rows}
    require(len(by_name) == len(rows), f"{file}: repeated dependency")
    return by_name


def config(folder, name, dependency):
    deps = requirements(folder / "lakefile.toml", name)
    require(set(deps) == {dependency}, f"{folder}: expected only {dependency} as a direct dependency")
    manifest = json.loads((folder / "lake-manifest.json").read_text(encoding="utf-8"))
    require(manifest["name"] == name, f"{folder}: stale package name in manifest")
    require(manifest["packagesDir"] == ".lake/packages", f"{folder}: unexpected packagesDir")
    packages = {p["name"]: p for p in manifest["packages"]}
    require(len(packages) == len(manifest["packages"]), f"{folder}: duplicate manifest entries")
    require({n for n, p in packages.items() if not p["inherited"]} == {dependency},
            f"{folder}: manifest must list only {dependency} as direct")
    return deps[dependency], packages


def check_checkout(folder, rev):
    require((folder / ".git").exists(), f"{folder}: missing Git checkout. Run lake build first.")

    def git(*args):
        return subprocess.check_output(
            ["git", "--no-optional-locks", "-C", str(folder), *args], text=True).strip()

    require(git("rev-parse", "HEAD") == rev.lower(), f"{folder}: expected commit {rev}")
    require(not git("status", "--porcelain", "--untracked-files=normal"),
            f"{folder}: Git checkout has local changes")


def library_path(app, check_sibling):
    dep, app_packages = config(app, APP, LIB)
    entry = app_packages.pop(LIB)
    require(set(dep) == {"name", "git", "rev"} and dep["git"] == LIB_URL,
            f"{app}: expected a pinned Git dependency on {LIB_URL}")
    rev = dep["rev"]
    require(re.fullmatch(r"[0-9a-fA-F]{40}", rev), f"{app}: pin {LIB} to a full Git commit")
    require(entry["type"] == "git" and entry["url"] == LIB_URL and entry["inputRev"] == rev
            and entry["rev"].lower() == rev.lower() and not entry.get("subDir"),
            f"{app}: stale {LIB} Git dependency in manifest")
    installed = app / ".lake" / "packages"
    lib = installed / LIB
    require(lib.resolve() == lib, f"{lib}: expected a separate checkout")
    check_checkout(lib, rev)
    if check_sibling:
        sibling = app / SIBLING
        require(not sibling.is_symlink(), f"{sibling}: expected sibling directory")
        check_checkout(sibling, rev)
        print(f"Local {LIB} matches the pinned commit {rev}.")

    math, packages = config(lib, LIB, "mathlib")
    require(set(math) == {"name", "git", "rev"} and packages["mathlib"]["url"] == math["git"]
            and packages["mathlib"]["inputRev"] == math["rev"],
            f"{lib}: Mathlib dependency disagrees with manifest")

    def pins(rows):
        for name, row in rows.items():
            require(row["type"] == "git" and re.fullmatch(r"[0-9a-fA-F]{40}", row["rev"]),
                    f"{name}: expected a resolved Git revision")
        return {name: (row["url"], row["rev"], row.get("inputRev"), row.get("subDir"))
                for name, row in rows.items()}

    require(pins(packages) == pins(app_packages), "Inconsistent Git dependencies across manifests")
    for name, package in app_packages.items():
        check_checkout(installed / name, package["rev"])
    return lib


def sources(folder, root, graph, seen, audits):
    for parent, dirs, files in os.walk(folder):
        dirs[:] = [d for d in dirs if d not in {".lake", ".git"}]
        for d in dirs:
            require(not (Path(parent) / d).is_symlink(), f"{parent}/{d}: linked source directory")
        for name in files:
            if name in {".git", ".lake"}:
                continue
            file = Path(parent) / name
            require(not file.is_symlink(), f"{file}: linked source file")
            if root != LIB and file.suffix != ".lean":
                continue
            if file.suffix == ".lean":
                raw = file.read_text(encoding="utf-8")
            else:
                data = file.read_bytes()
                if data.startswith((b"\xff\xfe", b"\xfe\xff")):
                    raw = data.decode("utf-16", errors="replace")
                else:
                    raw = "" if b"\0" in data else data.decode("utf-8", errors="replace")
            if root == LIB:
                hit = APPLICATION.search(str(file.relative_to(folder)) + "\n" + raw)
                require(not hit, f"{file}: application-specific text {hit and hit.group()!r}")
            if file.suffix != ".lean":
                continue
            code = clean(raw)
            hit = BYPASS.search(code)
            require(not hit, f"{file}: review proof construct {hit and hit.group()!r}")
            audit = file == folder / "Audit.lean"
            module = ".".join(file.relative_to(folder).with_suffix("").parts)
            if not audit:
                require(module.split(".")[0] == root, f"{file}: unexpected module namespace")
                require(module not in graph, f"Repeated module {module}")
                graph[module] = set()
                body = re.sub(r"(?m)^.*\bimport\b.*$|^\s*open\b.*$", "", code)
                key = re.sub(r"\s+", "", re.sub(r"LevyIntegration|LevySHE", "_", body))
                if re.search(r"\b(?:theorem|lemma|def|structure|abbrev|instance)\b", body):
                    require(key not in seen, f"{file}: duplicates {seen.get(key)}")
                    seen[key] = file
            imports = audits.setdefault(file, set()) if audit else graph[module]
            for match in re.finditer(r"\bimport\s+(?:all\s+)?(\S+)", code):
                dep = match.group(1)
                require(re.fullmatch(r"[\w.']+", dep), f"{file}: review unusual import {dep}")
                package = dep.split(".")[0]
                if package == "Mathlib" or (audit and package == "Lean"):
                    continue
                require(package == root or (root == APP and package == LIB),
                        f"{file}: disallowed import {dep}")
                imports.add(dep)
            if audit:
                require(root in imports, f"{file}: audit must load {root}")


def reachable(graph, start):
    todo, found = [start], set()
    while todo:
        name = todo.pop()
        if name in found:
            continue
        require(name in graph, f"Missing module {name}")
        found.add(name)
        todo.extend(graph[name])
    return found


def check(app, check_sibling=False):
    lib = library_path(app, check_sibling)
    require((lib / "lean-toolchain").read_text().strip() == (app / "lean-toolchain").read_text().strip(),
            "Lean toolchains differ")
    graph, seen, audits = {}, {}, {}
    for folder, root in [(lib, LIB), (app, APP)]:
        sources(folder, root, graph, seen, audits)
    for module, deps in {**graph, **audits}.items():
        require(not deps - graph.keys(), f"{module}: missing imports {deps - graph.keys()}")
    tuple(TopologicalSorter(graph).static_order())
    library = reachable(graph, LIB)
    application = reachable(graph, APP)
    missing = graph.keys() - library - application
    require(not missing, f"Modules unreachable from package roots: {sorted(missing)}")
    require(library & application, f"{APP} must depend on {LIB}")
    for name in graph:
        if name.split(".")[0] == LIB:
            require(name in library, f"{name} absent from the library entry point")
    print(f"PASS: {len(application - library)} application modules import "
          f"{len(application & library)} of {len(library)} library modules transitively. "
          f"Dependency: {APP} -> {LIB} -> Mathlib.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("app", nargs="?", type=Path, default=Path(__file__).resolve().parents[1],
                        help="path to uniqueness_SHE (default: enclosing project)")
    parser.add_argument("--check-sibling", action="store_true",
                        help=f"also check the revision and working tree of {SIBLING}")
    args = parser.parse_args()
    try:
        check(args.app.resolve(), args.check_sibling)
    except (OSError, KeyError, TypeError, ValueError, subprocess.CalledProcessError) as error:
        sys.exit(f"FAIL: {error}")
