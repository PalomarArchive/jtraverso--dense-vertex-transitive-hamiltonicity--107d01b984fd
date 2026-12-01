#!/usr/bin/env python3
"""Verify that each requested Lean declaration has one axiom report."""
import pathlib
import re
import sys

allowed = {"propext", "Classical.choice", "Quot.sound"}
decls = [
    "DenseLovaszEngine.degree_eq",
    "DenseLovaszEngine.robust_adapter",
    "DenseLovaszEngine.directed_adapter",
    "DenseLovaszEngine.undirected_linkage",
    "DenseLovaszEngine.opposite_side_contracted_linkage",
    "DenseLovaszEngine.physical_bipartite_linkage",
    "DenseLovaszEngine.local_bipartite_threshold",
    "DenseLovaszEngine.robust_router_threshold",
    "DenseLovaszEngine.bipartite_router_threshold",
    "DenseLovaszEngine.iron_router_threshold",
    "DenseLovaszEngine.dense_integer",
    "DenseLovaszEngine.chm_dense_mathlib",
    "DenseLovaszEngine.lovasz_dense_mathlib"
]
if len(sys.argv) != 2:
    raise SystemExit("usage: python3 check_axioms.py AXIOM_LOG")
log = pathlib.Path(sys.argv[1]).read_text(encoding="utf-8")
# Lean can report either a list (possibly empty) or no axioms.
reports = {}
for line in log.splitlines():
    m = re.fullmatch(r"\s*'([^']+)' depends on axioms: \[([^\]]*)\]\s*", line)
    if m:
        name, listed = m.groups()
        axioms = {x.strip() for x in listed.split(",") if x.strip()}
    else:
        m = re.fullmatch(r"\s*'([^']+)' does not depend on any axioms\.?\s*", line)
        if not m:
            continue
        name, axioms = m.group(1), set()
    if name in decls:
        if name in reports:
            raise SystemExit(f"duplicate axiom report: {name}")
        reports[name] = axioms
missing = set(decls) - reports.keys()
if missing:
    raise SystemExit(f"missing reports: {sorted(missing)}")
for name in decls:
    bad = reports[name] - allowed
    if bad:
        raise SystemExit(f"{name}: unexpected axioms {sorted(bad)}")
print(f"PASS: {len(decls)} declarations; standard-axiom allowlist satisfied")
