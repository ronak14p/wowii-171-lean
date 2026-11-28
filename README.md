# A tree counterexample to Graffiti.pc Conjecture 171

Ronak Patel (Avon Labs) · Apache-2.0

The tree has 399 vertices and 58 leaves. Its largest even-distance count is 216 and the mean distance between distinct peripheral vertices is 62/17. The proposed lower bound on the leaf number is 3655/62, exceeding 58 by 59/62.

The manuscript gives the complete construction and proof. The independent Python verifier builds the tree edge by edge and performs breadth-first search from every vertex. Python 3 and its standard library suffice.

## Formal statement

The catalogue theorem is `Peripheral.not_conjecture171`. It uses Mathlib's `SimpleGraph.dist` and `SimpleGraph.IsTree`. A leaf has exactly one neighbor. The periphery consists of endpoints of diametral pairs. The formal inequality sums distances over ordered pairs in the periphery. Each diagonal term vanishes. Multiplication by the positive number of distinct ordered pairs and their positive mean clears the denominator on every connected graph of order at least two.

The universal formulation requires a spanning tree attaining the bound for each vertex. Finiteness makes this equivalent to comparing the maximum leaf count with the maximum even-distance count. The proof refutes it at a single vertex of the counterexample. Distance zero is even. The second theorem, `Peripheral.not_conjecture171_positive`, also refutes the alternative reading that excludes distance zero. Its maximum count is 215 and its required leaf number is 1819/31, exceeding 58 by 21/31. Minimality of the counterexample's order is open here.

## Reproduction

From the project root, with the pinned Lean toolchain installed, run

```sh
sha256sum -c SHA256SUMS.txt
lake exe cache get Mathlib.Combinatorics.SimpleGraph.Acyclic Mathlib.Tactic.DeriveFintype
lake build
lake env leanchecker -v Solution Challenge
lake env lake comparator
python3 verify.py
```

On November 27, 2026 the clean project build succeeded on Lean 4.35.0-rc2. Both modules passed leanchecker. The sandboxed Comparator accepted the solution with NanoDa and the default Lean kernel. The public metadata passed the formalization.yaml schema. The axiom report lists only `propext`, `Classical.choice` and `Quot.sound`.

The build prints the transitive axiom dependencies for both theorems. The two modules are separate compilation units with matching names for the compared declarations. Both contain the full proof, allowing either to be read and rebuilt on its own. The registry layout is described in the [Palomar submission guide](https://palomar-registry.org/how-to-submit).

## Provenance

DeLaViña's maintained list marks Conjecture 171 open. A later computational study explicitly leaves 171 among its unresolved cases. The November 27, 2026 search of arXiv-indexed material, public code and PRs in Formal Conjectures and Open Math Agents found no earlier resolution. The Formal Conjectures tree at revision `f606af160664c5a10952e9a957b100a1cd45bbeb` has no Conjecture 171 module in its Written on the Wall II collection. The formal statement here follows the original list. Public searches cannot establish worldwide priority. [Original list](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/wowiiaii.pdf) · [Computational study](https://github.com/takumayellow/math-autoresearch/tree/c24c95c4e0f706f5e236ad6b5bd68ca9a851710c/papers/p0010_wowii_ls_lower_bounds)

An AI assistant helped find the construction, write the proof and software, and prepare the manuscript. Human peer review is pending.
