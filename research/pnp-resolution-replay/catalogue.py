#!/usr/bin/env python3
"""Build the source-linked catalogue from the checker's Lean inventory."""

import argparse
from collections import defaultdict
import json
from pathlib import Path
import re


HERE = Path(__file__).resolve().parent
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
DECLARATION = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)?"
    r"(?:(?:private|protected|local|noncomputable)\s+)*"
    r"(theorem|lemma|example)(?=\s|:|\()\s*([^\s:{(\[]+)?"
)


def audited_theorems(path):
    inventory = defaultdict(dict)
    count = 0
    for line in path.read_text().splitlines():
        tag, module, raw_name, deps = line.split("\t")
        if tag != "AUDIT":
            raise ValueError(f"Unexpected inventory tag: {tag}")
        axioms = sorted(deps.split(",")) if deps else []
        if set(axioms) - ALLOWED_AXIOMS:
            raise ValueError(f"Unexpected axioms for {raw_name}: {axioms}")
        name = re.sub(r"^_private\.[^.]+\.\d+\.", "", raw_name)
        inventory[module][name] = axioms
        count += 1
    return inventory, count


def source_declarations(module, audited):
    stack = []
    results = []
    rows = (HERE / f"{module}.lean").read_text().splitlines()
    for line_no, line in enumerate(rows, 1):
        if match := re.fullmatch(r"namespace\s+(\S+)\s*", line):
            stack.append(match[1])
        elif match := re.fullmatch(r"end\s+(\S+)\s*", line):
            if stack and match[1] == stack[-1]:
                stack.pop()
        match = DECLARATION.match(line)
        if not match:
            continue
        kind, raw_name = match.groups()
        if kind == "example":
            label = line.strip().split(" := ", 1)[0]
            results.append({"name": label, "line": line_no, "kind": "example"})
            continue
        if raw_name.startswith("_root_."):
            name = raw_name.removeprefix("_root_.")
        else:
            name = ".".join([*stack, raw_name])
        if name not in audited:
            raise ValueError(f"{module}.lean:{line_no}: no audited declaration for {name}")
        results.append({"name": name, "line": line_no, "kind": kind, "axioms": audited[name]})
    return results


def markdown(catalogue):
    modules = catalogue["modules"]
    named = catalogue["namedTheorems"]
    examples = catalogue["examples"]
    audited = catalogue["auditedConstants"]
    lines = [
        "# Lean-verified P versus NP research",
        "",
        f"Lean {catalogue['leanVersion']} checked **{len(modules)} modules** with trust level zero.",
        f"This index links **{named} source-authored named theorems** and **{examples} checked examples**.",
        f"The dependency audit inspected **{audited} theorem constants**, including generated helpers.",
        "",
        "The work covers restricted SAT solvers, proof systems, and cache models.",
        "P versus NP remains open.",
        "",
        "## Reproduce",
        "",
        "From this directory, with Lean 4.33.1 on PATH:",
        "",
        "```sh",
        "LEMMAPILOT_AUDIT_INVENTORY=/tmp/lemmapilot-theorems.tsv sh check.sh",
        "python3 catalogue.py /tmp/lemmapilot-theorems.tsv --check",
        "```",
        "",
        "The audit rejects dependencies outside the allowed standard axioms.",
        "The per-theorem dependencies are recorded in [the JSON index](verified-results.json).",
        "Remove `--check` to regenerate the catalogue after rechecking a later revision.",
        "",
        "The decomposition and bit-machine modules are from the earlier checked SAT branches.",
        "The fixed-order and neural-accounting modules are from the companion SAT research archive.",
        "Runtime measurements from Python and Lean benchmark programs are reported separately and are not theorem claims.",
        "",
    ]
    groups = dict.fromkeys(module["group"] for module in modules)
    for group in groups:
        lines.extend([f"## {group}", ""])
        for module in modules:
            if module["group"] != group:
                continue
            name = module["module"]
            slug = f"{name}.lean"
            lines.extend([f"### {module['title']}", "", f"[{slug}]({slug})", "", module["summary"], "",
                          "<details>", f"<summary>{len(module['declarations'])} source declarations</summary>", ""])
            for result in module["declarations"]:
                line_no = result["line"]
                label = result["name"].replace("|", "\\|").replace("`", "")
                lines.append(f"- [`{label}`]({slug}#L{line_no})")
            lines.extend(["", "</details>", ""])
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("inventory", type=Path, help="Output of LEMMAPILOT_AUDIT_INVENTORY")
    parser.add_argument("--check", action="store_true", help="Fail if the checked-in catalogue is stale")
    args = parser.parse_args()
    audited, audited_count = audited_theorems(args.inventory)
    modules = []
    named = examples = 0
    for row in (HERE / "catalogue-topics.tsv").read_text().splitlines():
        group, module, title, summary = row.split("\t")
        declarations = source_declarations(module, audited[module])
        example_count = sum(result["kind"] == "example" for result in declarations)
        examples += example_count
        named += len(declarations) - example_count
        modules.append({"group": group, "module": module, "title": title, "summary": summary,
                        "declarations": declarations})
    if set(audited) != {module["module"] for module in modules}:
        raise ValueError("Audit modules differ from the catalogue topics")
    catalogue = {"leanVersion": "4.33.1", "trustLevel": 0, "namedTheorems": named,
                 "examples": examples, "auditedConstants": audited_count, "modules": modules}
    outputs = {"verified-results.json": json.dumps(catalogue, ensure_ascii=False, indent=2) + "\n",
               "VERIFIED-RESULTS.md": markdown(catalogue)}
    for name, content in outputs.items():
        target = HERE / name
        if args.check:
            if target.read_text() != content:
                raise SystemExit(f"{name} is stale")
        else:
            target.write_text(content)
    print(f"{len(modules)} modules, {named} named theorems, {examples} examples, "
          f"{audited_count} audited theorem constants")


if __name__ == "__main__":
    main()
