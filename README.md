# Graph reconstruction from Kempe swaps

Lean 4 formalization of [*Reconstructing a graph from Kempe swaps with one spare colour*](https://hexagonmath.org/2612.11655v1) by Maxim Tverdov, together with a subsequent result about competing graphs that have no spare colour.

**Lean 4.37.1** · [Pinned mathlib](https://github.com/leanprover-community/mathlib4/commit/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf) · [Proof sources](Lean/) · [Earlier verification record](verification.txt)

## Results

For a finite nonempty simple graph $G$, the vertices of $\mathcal K_k(G)$ are all proper colourings of $G$ with $k$ named colours. Each edge exchanges two colours on one connected component of the subgraph they induce. We compare the resulting graphs up to ordinary graph isomorphism, with no colour or move labels. A spare colour means that at least one colouring omits a colour. Neither graph needs to be connected.

**Theorem 1.1 of [the preprint](https://hexagonmath.org/pdf/2612.11655v1).** Suppose $k>\chi(G)$ and $\ell>\chi(H)$. If $\mathcal K_k(G)\cong\mathcal K_\ell(H)$, then $k=\ell$ and $G\cong H$.

**Subsequent extension, provisionally numbered 7.1.** Suppose $k\ge 2$ and $k>\chi(G)$. A graph $H$ with $\chi(H)=k$ and $\mathcal K_k(G)\cong\mathcal K_k(H)$ exists exactly when $G$ contains a clique of size $k-1$. Every larger order is then possible. The difference in orders is at least the number of $k$-chromatic connected components of $H$. This extension is separate from the published v1.

For example, both a triangle and a cycle of length five need three colours. With four colours, the triangle has the same Kempe graph as the complete graph on four vertices. The five-cycle has no triangle, so its Kempe graph has no four-chromatic competitor.

**Consequence.** With exactly one spare colour, the original graph and palette are uniquely determined among all presentations if and only if $\omega(G)<\chi(G)$. The competing palette can initially be unknown.

## Where to read the claims

| Result | Formal statement and proof | Separate specification | Equivalence and certificate |
| --- | --- | --- | --- |
| Theorem 1.1 | [FinishStatement.lean](Lean/FinishStatement.lean) | [FinishSpec.lean](Lean/FinishSpec.lean) | [FinishCertificate.lean](Lean/FinishCertificate.lean) |
| Clique criterion and order bounds | [MixedStatement.lean](Lean/MixedStatement.lean) | [MixedSpec.lean](Lean/MixedSpec.lean) | [MixedCertificate.lean](Lean/MixedCertificate.lean) |
| Unrestricted uniqueness | [MixedUnique.lean](Lean/MixedUnique.lean) | | |

The original [pilot](Lean/KempePilot.lean) defines the state graph and a reconstruction target. Its header describes that early module. The proof of the target is `Hexagon.reconstruction` in [FinishStatement.lean](Lean/FinishStatement.lean). The separate specifications use a pointwise definition of exchange with only mathlib as an external dependency.

## Reproduce the verification

Use a POSIX shell, Git, `shasum` and [elan](https://github.com/leanprover/elan). The first run needs network access to obtain the pinned toolchain, dependencies and mathlib cache. The project scripts use one Lean worker by default.

```sh
git clone https://github.com/Spacetime-Research-Lab/kempe-reconstruction.git
cd kempe-reconstruction
git rev-parse HEAD
sh scripts/cache.sh
sh scripts/check.sh --replay
```

To reproduce a specific snapshot, check out its full commit hash with `git checkout --detach <commit>` before running the scripts. For a quicker build, omit `--replay`. The shorter command still checks all 74 source hashes, rebuilds in a temporary directory with warnings treated as errors, checks the 185 named axiom reports and runs three negative controls. The full command also runs `leanchecker` on each module against its imports.

The final declarations use only `propext`, `Classical.choice` and `Quot.sound`. Each negative control deliberately alters a temporary copy of a statement. Three type mismatch messages followed by the corresponding `PASS negative control` lines are expected. A successful run exits with code zero. See the [verification script](scripts/check.sh), [mutations](scripts/controls.sh) and [source hashes](SHA256SUMS).

The [recorded run](verification.txt) predates the public release and the module-system port. A second machine reproduced the [first public snapshot](https://github.com/Spacetime-Research-Lab/kempe-reconstruction/tree/926ae6835c7f45fe684cb3e543579796376e1356) with cached mathlib on macOS arm64. Both runs concern the earlier sources. Use the hashes and scripts at the selected commit for its own verification. These checks establish the formal propositions in the pinned environment. They do not establish priority or certify every claim in the surrounding exposition.

## Comparing the two statements

[Challenge.lean](Challenge.lean) imports only Mathlib. It gives a pointwise definition of an exchange, then states two targets. [Solution.lean](Solution.lean) supplies both proofs through the certificates above. The two deliberate `sorry` placeholders in the Challenge mark the questions for Comparator. Neither the Solution nor the 74 proof modules import the Challenge or contain placeholders.

* `KempePalomar.reconstruction` compares arbitrary state graphs whose adjacency is exactly the exchange relation. The two palettes may have different sizes initially.
* `KempePalomar.cliqueCriterion` uses a bijection preserving the exchange relation in both directions, equivalent to an isomorphism of state graphs. The palette size is fixed. The existence and order statements use the same universe for the two vertex types. The bound allows different universes.

The [Comparator configuration](comparator.json) selects both targets. To check them, start from a fresh checkout on Linux with bubblewrap and the pinned Lean toolchain, then run `lake comparator --config comparator.json`. See [formalization.yaml](formalization.yaml) for the scope, mathematical sources and review history.

A responsible maintainer may run [Palomar mechanical preflight](.github/workflows/palomar-preflight.yml) manually in GitHub Actions. Select the branch or tag to test and confirm the maintainer role. The workflow uses the exact commit of that ref. It does not submit or register the project. Keep the tested commit hash for any later submission.

## Attribution

Maxim Tverdov initiated and coordinated the investigation. OpenAI ChatGPT and Codex were used to develop arguments, write and test Lean code, and prepare documentation. Anthropic Claude assisted with adversarial review. The [preprint's provenance statement](https://hexagonmath.org/2612.11655v1) gives the context for v1.

The starting question is Question 1.6 in [Berthe et al., *Determining a graph from its reconfiguration graph*](https://arxiv.org/abs/2504.19783). Theorem 1.1 and the subsequent extension have different hypotheses on the competing graph, as stated above.

For a reproduction issue, include the commit, operating system, output of `lean --version` and the first failing command. Remove private paths or credentials from logs before sharing them.

## License and citation

The original code and documentation in this repository are licensed under the [Apache License 2.0](LICENSE). The [Hexagon preprint](https://hexagonmath.org/2612.11655v1) retains its HEX 1.0 license. Dependencies retain their own licenses.

To cite the formalization, use [CITATION.cff](CITATION.cff) and include the commit hash you checked. For Theorem 1.1, please also cite [Maxim Tverdov, *Reconstructing a graph from Kempe swaps with one spare colour*, Hexagon 2612.11655v1 (2026)](https://hexagonmath.org/2612.11655v1). For the later clique criterion, cite the repository directly.
