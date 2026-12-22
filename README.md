# Potts local fields in Lean 4

Formalization of Xiapeng Huang, [*A reverse Sidorenko inequality for the antiferromagnetic Potts model with local fields*](https://doi.org/10.5281/zenodo.25163209), version 2, December 2026 (all-versions DOI).

We have formalized all seven numbered results, the equality cases in Theorem 1.1 and the regular-graph corollary. The historical discussion is outside the scope of the formalization. The DOI in the Lean source headers identifies [version 1](https://doi.org/10.5281/zenodo.25163210). The mathematical text is unchanged in version 2.

Start with [the model](PottsFields/Model.lean) and [the propositions](PottsFields/Statements.lean). These files can be built without importing the long proofs. [PottsFields.lean](PottsFields.lean) checks the proofs against these propositions. The library works over the reals on finite simple graphs. Spin labels start at zero. Theorem 1.1 allows zero diagonal entries and zero vertex activities.

## Verification

Install Git, Python 3.10 or later, and elan. Place `lean` and `lake` on PATH. From this directory run

```sh
python verify.py --replay
```

This builds in a new temporary directory, fetches the Git revisions in [the lock file](lake-manifest.json), obtains the needed Mathlib objects via its cache tool, runs `lake build`, checks every name in [Audit.lean](Audit.lean), and replays the library and its imports in an empty Lean kernel environment. A local Mathlib archive cache may be used. The script prints the retained working directory and writes `audit.txt` there. It never copies a project build directory.

- Omit `--replay` for a fresh build and axiom audit alone.
- Use `--parent PATH` to choose an existing directory for temporary builds. A short local path helps on Windows.
- For a prebuilt dependency tree, add `--packages PATH_TO_DOT_LAKE_PACKAGES`. The script checks each revision and tracked-file status before linking that tree. Only use a trusted cache. The normal mode performs fresh Git checkouts.
- The environment variable `LEAN_NUM_THREADS` defaults to 4 in the script. Lower it if memory is tight.

With the locked dependencies and Mathlib cache already present in a working copy, the individual checks are

```sh
lake build
lake env lean Audit.lean
lake env leanchecker -v --fresh PottsFields
```

Lean is pinned to `v4.37.0` (commit `8ace68f13a4e75a6379035dc8cb6366221ca8c1d`). Mathlib is pinned to `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`. The project has no additional direct dependency. All 31 audited declarations are required to have exactly the standard axiom set `propext`, `Classical.choice`, `Quot.sound`.

## Coverage

All names in the second column are in namespace `PottsFields`.

| Paper | Public declarations | Proof entry points |
|---|---|---|
| Theorem 1.1 | `theorem_1_1`, `theorem_1_1_equality`, `regular_corollary` | PottsLocalFields, Equality, Regular |
| Lemmas 2.1 and 3.1 | `lemma_2_1`, `lemma_3_1` | PottsLocalFields |
| Theorem 4.1 | `theorem_4_1`, `theorem_4_1_equality` | StabFinal, Exact |
| Theorem 5.1 | `theorem_5_1`, `theorem_5_1_spectral` | Three |
| Proposition 5.2 | `proposition_5_2`, `proposition_5_2_regular` | ExpansionFour, ExpansionRegular |
| Theorem 5.3 | `theorem_5_3`, `theorem_5_3_unrestricted` | Five, Consequences |

The normalized log comparison, ordinary polynomial, proper-colouring interpretation and restriction of the quadratic form to the zero-sum subspace are in [Consequences](PottsFields/Consequences.lean). [NoTriangle](PottsFields/NoTriangle.lean) proves the triangle-free bound used in Theorem 5.3 directly, without assuming the result cited in the paper. [ThreeControl](PottsFields/ThreeControl.lean) checks the failure for the identity interaction on a triangle. [StabControl](PottsFields/StabControl.lean) rules out both the upper endpoint and a uniform positive rate on the entire half-open interval.

## Proof choices

- The degree induction proves the Potts and triangle-free bounds together. Component products give the equality cases. The stability argument charges each strict deletion to a bounded number of surviving three-step walks. A direct binary calculation handles the endpoint.
- The three-spin proof uses an exact polynomial comparison of the triangle and the square. It averages ordered spin pairs over flips on the double cover. The spectral assertions use Mathlib eigenvalues with multiplicity.
- Both counterexamples use a centred perturbation. Subtracting the row and column means of the perturbation makes the row sums equal. A second-order diagonal correction enforces the strict signature. We compensate for the change of interaction by rescaling the fields according to the vertex degrees. The four-spin construction preserves rationality. For five spins a planar Gram construction gives a positive leading coefficient after summing over triangles. The calculations use finite sums and continuous remainders.

These proofs establish the mathematical results using some arguments different from those in the paper. Checking the correspondence between the statements and the manuscript is a separate human review task. Kernel checking does not constitute peer review or establish priority.

## Attribution and license

We used OpenAI GPT-6.3 Astra (via Codex) to develop this formalization. We adapted the proof of the inequality in Theorem 1.1 from the Lean project accompanying Xiapeng Huang, [*Bipartite double covers and fixed targets in extremal graph homomorphism counts*, version 2](https://doi.org/10.5281/zenodo.25517675). We used Google Gemini Helium (via Antigravity) to develop that earlier proof. As an independent check, we used Anthropic Claude Opus 5.6 (via Claude Code) to rebuild this project from a clean copy and compare the definitions and statements with the paper.

The code is licensed under Apache 2.0. See [NOTICE](NOTICE) for the modified modules and [LICENSE](LICENSE) for the terms. This distribution includes all required code from the earlier project.
