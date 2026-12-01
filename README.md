# Hamilton cycles in dense vertex-transitive graphs

A Lean 4 / Mathlib formalization of the existence statement of Theorem 2 of

> Demetres Christofides, Jan Hladký and András Máthé, *Hamilton cycles in dense
> vertex-transitive graphs*, J. Combin. Theory Ser. B 109 (2014), 34–72,
> [doi:10.1016/j.jctb.2014.05.001](https://doi.org/10.1016/j.jctb.2014.05.001),
> [arXiv:1008.2193](https://arxiv.org/abs/1008.2193).

For every real `α > 0` there is `N ≥ 3` such that every connected vertex-transitive finite
simple graph on `n ≥ N` vertices with minimum degree at least `αn` is Hamiltonian. As a
corollary such graphs have a Hamilton path (the dense case of Lovász's question on Hamilton
paths in vertex-transitive graphs). The polynomial-time algorithm of the paper is not
formalized.

| Statement | Lean |
|---|---|
| CHM 2014, Theorem 2 (existence) | `DenseLovaszEngine.chm_dense_mathlib` |
| Hamilton-path corollary | `DenseLovaszEngine.lovasz_dense_mathlib` |

## Layout

- `DenseLovaszChallenge.lean` — the statements, with Mathlib imports only. The two definitions
  (`DenseLovasz.GlobalIslands.IsAut`, `DenseLovasz.GlobalIslands.Transitive`) have full bodies.
- `DenseLovaszEngine.lean` — the solution module (same names and types); it does not import the
  Challenge.
- `DenseLovasz/` — the development: fixed-budget islands and an automorphism-invariant
  partition, the upgrade to iron connectivity (after CHM Lemmas 9–12), iron ⇒ robust expansion
  unless almost bipartite, an invariant maximum cut in the near-bipartite case, a
  perfect-matching contraction for balanced bipartite linkages, and the Euler-circuit splice of
  the blockwise spanning paths.
- `comparator.json` — Comparator configuration (Challenge `DenseLovaszChallenge`, Solution
  `DenseLovaszEngine`).
- `checks/` — named axiom audit (`Audit.lean`, `check_axioms.py`, `test_axiom_audit.py`).

## Dependency

The spanning-linkage theorems for robust expanders are imported, not copied, from
[jtraverso/overfull-criteria @ ce7f10c](https://github.com/jtraverso/overfull-criteria/tree/ce7f10c99acd753956f214fa93f1b9f48ecba654)
([PALOMAR-2026-11-22-000032](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-22-000032&version=1)).

## Build

Lean `v4.35.0-rc3`, Mathlib `c55e6e786f49471c72fbddbec5415808896aec1e`.

```bash
lake exe cache get
lake build DenseLovaszChallenge DenseLovaszEngine
lake env lean checks/Audit.lean > axioms.txt && python3 checks/check_axioms.py axioms.txt
```

Every audited declaration depends only on `propext`, `Classical.choice` and `Quot.sound`.

## License

Apache-2.0. Author: Juan Pablo Traverso Gianini. The Lean development was written with AI
agents under the author's direction; see `formalization.yaml`.
