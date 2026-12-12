# Two induced disjoint paths without an H₃ subgraph

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25132534.svg)](https://doi.org/10.5281/zenodo.25132534)

**Yuanhongde Wang · 12 December 2026 · Research preprint**

[Paper (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex) · [中文说明](paper/proof.zh-CN.md) · [Formalization](lean) · [Verification log](verification/clean.log)

## The question and answer

[Martin, Paulusma, Siggers and Smith, Dagstuhl Seminar 25041, §4.7, p. 118](https://drops.dagstuhl.de/storage/04dagstuhl-reports/volume15/issue01/25041/DagRep.15.1.105/DagRep.15.1.105.pdf#page=14) ask for the complexity of $k$-Induced Disjoint Paths when $H_3$ is excluded as an **ordinary subgraph**. This is also [Lozin et al., ISAAC 2024, §6 and Open Problem 2](https://drops.dagstuhl.de/storage/00lipics/lipics-vol322-isaac2024/LIPIcs.ISAAC.2024.47/LIPIcs.ISAAC.2024.47.pdf#page=16).

**For each fixed $k\ge 2$ the decision problem is NP-complete.** The construction has maximum degree five and terminals of degree one. The case $k=1$ is ordinary connectivity. Together with the earlier results this settles the missing length in the $H_i$ family.

- The pattern $H_3$ has eight distinct vertices: the ends of a three-edge path each have two additional leaves. Extra edges between these vertices do not invalidate a copy.
- Terminal pairs are prescribed. Different paths must be disjoint and no edge may run between them. Individual chords can be removed by shortening.
- No subcubic conclusion is claimed. Ordinary subgraph exclusion is not induced-subgraph or induced-minor exclusion.

## Why two paths suffice

The reduction from 3-SAT uses three tracks but only **two paths**. The red path goes out along one track and folds back along the second. The blue track continues to a chain of clause tests. A four-gate block forces each variable to reserve just one literal sign for the clause tests. The final gate of each variable omits one spoke: with it, the two red arms could locally meet at an exit junction before reaching the intended fold.

An edge that is intended to block a path could itself become a shortcut. Accordingly, the proof uses only the **local degrees** of the two chord-shortened paths. It allows same-side turns and does not assume a monotone traversal. Every short-edge component is a star or an isolate. All other connections are private four-edge threads, so no simple three-edge path can have two degree-three-or-higher endpoints.

## Verification and its limits

[The verification map](verification/CROSSWALK.md) gives the precise interfaces. In particular:

- [H3Shape](lean/H3Shape.lean) proves the thread rule and ordinary $H_3$ exclusion for a layered graph. [H3Ports](lean/H3Ports.lean) converts the physical vertex-degree conditions to a necessary star constraint.
- [H3Lock](lean/H3Lock.lean), [H3Tail](lean/H3Tail.lean) and [H3Variable](lean/H3Variable.lean) prove the four-gate block, sign swap, cap and variable handoff for any number of occurrences.
- [H3Rows](lean/H3Rows.lean) and [H3Check](lean/H3Check.lean) combine arbitrarily many variables and clauses using the very same occurrence ports. The final theorem `H3.reduction` is **Plan ↔ Sat** for arbitrary lists of three-literal clauses. The port system intentionally allows extra local turns, which cannot generate false positives.
- The **paper** builds the graph, identifies its incidences with the local interfaces, exhibits actual paths for satisfying assignments, and proves the reduction's size and complexity bounds. Lean does not encode a complete graph compiler or the definition of NP-completeness.

[The graph-level SAT check](verification/folded.py) agrees with direct truth tables on 239 formulas, 224 positive and 15 negative. It uses the expanded adjacency lists, not the port equations. [A separate fixed-point calculation](verification/rail_audit.py) checks all 729 cut states and unbounded repetitions of the occurrence block. [An additional structural audit](verification/shape_audit.py) recovers site and thread incidences independently from the expanded graph on those cases and 64 reordered inputs. Finite checks supplement the proof.

## Replay

Use Python 3.10 or newer, a system Z3 shared library accessible as `libz3` (tested on Linux with 4.13.3.0; no Python binding needed), Lean 4.33.1 and [Mathlib at 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). After the initial toolchain and dependency setup, the verification is local:

~~~sh
(cd lean && lake update && lake exe cache get)
(cd lean && lake env python3 -B ../verify.py)
python3 -B verification/shape_audit.py > shape-run.json
cmp shape-run.json verification/shape_audit.json
sha256sum -c SHA256SUMS
~~~

If the pinned dependencies are already on `LEAN_PATH` and Lean is on `PATH`, use `python3 -B verify.py` directly. Run without Python optimization. The verifier compiles all seven Lean modules and the combined check in a fresh temporary directory with warnings treated as errors, checks 88 distinct theorem reports against the standard axiom set, and replays the graph-level and fixed-point suites. The structural audit is a separately replayable supplement. The PDF can be rebuilt with Tectonic or two passes of XeLaTeX.

## Provenance

The [full version of the ISAAC paper, Figure 9](https://arxiv.org/pdf/2211.14214#page=22) provides the earlier gadget. As shown on page 1 of this preprint, stretching only its dashed links leaves an $H_3$. The [public CoPEER record](https://github.com/qqliu/CoPEER/blob/105523fdaf018b62eaf2883347724dfe79935611/studies/open_problem_retrieval/cohorts/open_frontier_paired_v2_20260901/audits/baseline/tcs_h3_free_induced_disjoint_paths.json) also documents partial work on this question. The present construction uses shared star centers rather than a short-edge matching.

AI tools assisted with developing and reviewing the mathematics, writing, Lean formalization and computational checks. This is a preprint, not an externally peer-reviewed result or a claim of priority.
