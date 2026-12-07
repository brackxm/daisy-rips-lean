#!/usr/bin/env python3
"""Check the maintained Lean module layout without launching a compiler."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re

WORK = Path(__file__).resolve().parents[1] / "lean"
# The unmodified Apache 2.0 text used by classical-theorems-lean.
APACHE_2_LICENSE_SHA256 = "cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30"
LEAN_LICENSE_HEADER = (
    b"/-\n"
    b"Copyright 2026 Michael Brackx\n"
    b"SPDX-License-Identifier: Apache-2.0\n"
    b"-/\n\n"
)


LEAN_NONCODE = re.compile(r'--[^\n]*|/-|"(?:[^"\\]|\\.)*"')
LEAN_COMMENT_DELIMITER = re.compile(r"/-|-/")


def lean_code(source):
    """Blank comments and string literals without moving command boundaries."""
    pieces = []
    end = 0
    while token := LEAN_NONCODE.search(source, end):
        pieces.append(source[end:token.start()])
        end = token.end()
        if token[0] == "/-":
            depth = 1
            while depth:
                delimiter = LEAN_COMMENT_DELIMITER.search(source, end)
                if delimiter is None:
                    raise SystemExit("Unclosed Lean block comment")
                depth += 1 if delimiter[0] == "/-" else -1
                end = delimiter.end()
        pieces.append(" " + "\n" * source.count("\n", token.start(), end))
    pieces.append(source[end:])
    return "".join(pieces)


def comparator_theorems(path):
    source = lean_code(path.read_text(encoding="utf-8"))
    declarations = list(re.finditer(r"^[ \t]*theorem[ \t]+([^\s{]+)(\{[^}]+\})?", source, re.M))
    results = []
    for index, declaration in enumerate(declarations):
        end = declarations[index + 1].start() if index + 1 < len(declarations) else len(source)
        name, universes = declaration.groups()
        levels = "." + "".join(universes.split()) if universes else ""
        results.append((name.removesuffix("."), levels, source[declaration.end():end]))
    return results


def check_comparator(modules):
    config_path = WORK / "comparator.json"
    if not config_path.exists():
        raise SystemExit("Missing Comparator configuration")
    config = json.loads(config_path.read_text(encoding="utf-8"))
    challenge = config.get("challenge_module")
    solution = config.get("solution_module")
    if (challenge, solution) != ("Comparator.Challenge", "Comparator.Solution"):
        raise SystemExit("Unexpected Comparator module names")
    if challenge not in modules or solution not in modules:
        raise SystemExit("Missing Comparator challenge or solution module")

    statements = comparator_theorems(modules[challenge])
    wrappers = comparator_theorems(modules[solution])
    challenge_names = [name for name, _, _ in statements]
    solution_names = [name for name, _, _ in wrappers]
    if (not challenge_names or len(set(challenge_names)) != len(challenge_names)
            or challenge_names != solution_names or challenge_names != config.get("theorem_names")):
        raise SystemExit("Comparator theorem lists must match the challenge and solution")
    audit_source = lean_code((WORK / "AxiomAudit.lean").read_text(encoding="utf-8"))
    audited = set(re.findall(r"^#print axioms (DaisyRips\.[^\s]+)\s*$", audit_source, re.M))
    for (name, levels, statement), (_, wrapper_levels, wrapper) in zip(statements, wrappers):
        original = name.removeprefix("Comparator.")
        if not name.startswith("Comparator.DaisyRips.") or original not in audited:
            raise SystemExit(f"Comparator target {name} must wrap a DaisyRips declaration in AxiomAudit.lean")
        statement_type, _, placeholder = statement.rpartition(":=")
        if "type_of%" in statement_type or placeholder.strip() != "sorry":
            raise SystemExit(f"Comparator challenge {name} must state its type independently and use sorry")
        reference = f"@_root_.{original}{levels}"
        if levels != wrapper_levels or "".join(wrapper.split()) != f":type_of%{reference}:={reference}":
            raise SystemExit(f"Comparator solution {name} must use the type and proof of {original}")
    if config.get("permitted_axioms") != ["propext", "Classical.choice", "Quot.sound"]:
        raise SystemExit("Unexpected Comparator axiom allowlist")


def check():
    modules = {}
    for path in sorted(path for directory in ("DaisyRips", "Comparator")
                       for path in (WORK / directory).rglob("*.lean")):
        name = ".".join(path.relative_to(WORK).with_suffix("").parts)
        if name in modules:
            raise SystemExit(f"Multiple Lean paths resolve to {name}: {modules[name]} and {path}")
        modules[name] = path
    modules["DaisyRips"] = WORK / "DaisyRips.lean"
    if len({m.casefold() for m in modules}) != len(modules):
        raise SystemExit("Case-colliding Lean module paths")
    flat = [p.name for p in WORK.glob("DaisyRips*.lean") if p.name != "DaisyRips.lean"]
    if flat:
        raise SystemExit(f"Legacy flat sources remain: {flat}")
    import_sources = {**modules, "AxiomAudit": WORK / "AxiomAudit.lean"}
    license_file = WORK.parent / "LICENSE"
    license_text = license_file.read_bytes() if license_file.is_file() else b""
    if not license_text.strip():
        raise SystemExit("Missing or empty Apache 2.0 license: LICENSE")
    # Git can check out both the license and Lean sources with CRLF endings.
    if sha256(license_text.replace(b"\r\n", b"\n")).hexdigest() != APACHE_2_LICENSE_SHA256:
        raise SystemExit("Incorrect Apache 2.0 license text: LICENSE")
    sources = {*import_sources.values(), *WORK.glob("*.lean"), WORK / "lakefile.lean"}
    for path in sorted(sources):
        if not path.is_file():
            raise SystemExit(f"Missing Lean source: {path}")
        source = path.read_bytes().replace(b"\r\n", b"\n")
        if not source.startswith(LEAN_LICENSE_HEADER):
            raise SystemExit(f"Missing Lean copyright and license header: {path}")
        if source.removeprefix(LEAN_LICENSE_HEADER).lstrip().startswith(LEAN_LICENSE_HEADER):
            raise SystemExit(f"Duplicate Lean copyright and license header: {path}")
    imports = {}
    for module, path in import_sources.items():
        source = lean_code(path.read_text(encoding="utf-8"))
        if re.search(r"^local instance(?=\s*[:{(\[])", source, re.M):
            raise SystemExit(f"Anonymous local instances must be private: {path}")
        dependencies = re.findall(
            r"^[ \t]*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([^\s]+)",
            source, re.M,
        )
        for dependency in dependencies:
            if re.fullmatch(r"DaisyRips[A-Z]\w*", dependency):
                raise SystemExit(f"Legacy flat import in {path}: {dependency}")
            if dependency.startswith("Comparator.") and (
                not module.startswith("Comparator.")
                or module == "Comparator.Solution"
                or dependency == "Comparator.Solution"
            ):
                raise SystemExit(f"Comparator challenge must be isolated: {path} imports {dependency}")
            if dependency.split(".", 1)[0] in ("DaisyRips", "Comparator") and dependency not in modules:
                raise SystemExit(f"Missing local import in {path}: {dependency}")
        imports[module] = [d for d in dependencies if d in import_sources]
    visited, active = set(), set()

    def visit(module):
        if module in active:
            raise SystemExit(f"Lean import cycle at {module}")
        if module in visited:
            return
        active.add(module)
        for dependency in imports[module]:
            visit(dependency)
        active.remove(module)
        visited.add(module)

    visit("AxiomAudit")
    unaudited = sorted(module for module in modules
                       if module.split(".", 1)[0] == "DaisyRips" and module not in visited)
    if unaudited:
        raise SystemExit(f"AxiomAudit.lean must reach all production modules: {', '.join(unaudited)}")

    for module in imports:
        visit(module)
    comparator_modules = {name: path for name, path in modules.items() if name.startswith("Comparator.")}
    if comparator_modules or (WORK / "comparator.json").exists():
        check_comparator(comparator_modules)
        if "AxiomAudit" not in imports["Comparator.Solution"]:
            raise SystemExit("Comparator.Solution must import AxiomAudit")
    scientific_modules = len(modules) - len(comparator_modules) - 1
    print(f"PASS Lean layout: {scientific_modules} scientific modules, umbrella and audit; imports resolve and are acyclic")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.parse_args()
    check()
