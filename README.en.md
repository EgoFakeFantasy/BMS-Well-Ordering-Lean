# Well-ordering the Bashicu Matrix System in Lean

[中文](README.md) | [English](README.en.md)

This Lean 4 project proves **strict well-ordering of generated notations for BM4**, the fourth official BMS version. It combines array expansion and stable representations with formulas and reflection in the constructible hierarchy, using the logic and set theory of YesMetaZFC.

## Proof versions and status as of 2026-10-10

[`zfc-constructible`](https://github.com/EgoFakeFantasy/BMS-Well-Ordering-Lean/tree/zfc-constructible) preserves snapshot `0f8e912`. Commit [`c0db059`](https://github.com/EgoFakeFantasy/BMS-Well-Ordering-Lean/commit/c0db059b6f182ccad1426da5fb27d57bc47ef7b5) on `main` added the Z₂ proof while keeping the ZFC modules and public interfaces. See the [version guide](docs/PROOF_VARIANTS.md).

For **each externally fixed row bound H**, [SecondOrderHereditaryBMSWellOrder.lean](ConstructibleBridge/BMSConstructibleBridge/SecondOrderHereditaryBMSWellOrder.lean) gives the following object-theoretic derivation.

```lean
theorem derives_m (H : Nat) :
    Derives SecondOrderArithmetic.theory_m [] (SecondOrderConcreteFormula.closed_m H)
```

The sentence rules out infinite chains of strict one-step expansions of generated BM4 arrays whose current heights are all at most H. Seed heights remain unrestricted. There is no `hSources`, source model or arithmetic correspondence hypothesis. H indexes a scheme externally. This gives individual derivations, leaving a uniform universal statement inside Z₂ and object-level linear comparability outside this interface.

The background is the original Z₂ presentation with full second-order comprehension. The extra pair/start/step slots add no axioms and occur in neither the comprehension body nor the target. A separate minimal-signature export lies outside this work.

The recorded joint build completed 3,993 jobs, with strict individual file profiling, `lean --trust=0` imports and final axiom checks. Both `root-build` and `constructible-bridge` passed in [CI for that proof commit](https://github.com/EgoFakeFantasy/BMS-Well-Ordering-Lean/actions/runs/37917963731). See the [progress record](docs/CURRENT_PROGRESS.md).

The October 10 refactoring removed 379 lines across 86 core modules while preserving public signatures, background theory and the final closed sentence. Serial trust-zero checks covered 89 related modules, the final derivation and axiom guards. All 163 legacy ZFC resources stayed unchanged. Full rechecking of this batch was assigned to remote CI. Later experiments are excluded.

## Reusable tools

[BMSTools](docs/BMS_TOOLS.md) offers separate imports for set constructions, internal recursion, finite assignments, record coding and signed truth certificates. The Z₂ endpoint requires its own import.

## ZFC results

In [FinalAssembly.lean](ConstructibleBridge/BMSConstructibleBridge/FinalAssembly.lean) under `YesMetaZFC.BMS.ConstructibleBridge`, `bm4_strictWellOrder_l` proves

```lean
StrictWellOrder GeneratedArray GeneratedStrictDescent
```

and `bm4_no_infinite_descent_l` proves

```lean
¬ ∃ chain : Nat → GeneratedArray,
  ∀ index, GeneratedStep (chain (index + 1)) (chain index)
```

The domain consists of the generated BM4 arrays specified in [Stage 0](YesMetaZFC/BMS/STAGE0.md). Arbitrary integer arrays, other versions and the exact order type are outside the statement. Concrete constructions discharge all intermediate stability, reflection and model parameters.

## Proof outline

The [fixed-height guide](docs/FIXED_HEIGHT_Z2.md) covers Z₂. The original ZFC proof proceeds as follows.

| Stage | Construction |
|---|---|
| 0 | Fix arrays, expansion, descent and the well-ordering interface |
| 1 | Develop stable representations, copy blocks and finite descent |
| 2 | Connect the constructible hierarchy, Lévy hierarchy and truth formulas at fixed finite levels |
| 3 | Internalize stability and prove complexity bounds and finite reflection |
| 4 | Iterate reflection to represent expansions with strictly decreasing bounds, then prove well-foundedness and global comparability |

See [BMS_FORMALIZATION.md](BMS_FORMALIZATION.md) and the [Stage 4 record](YesMetaZFC/BMS/STAGE4.md).

## Reading guide

| Entry | Purpose |
|---|---|
| [YesMetaZFC/BMS/](YesMetaZFC/BMS/) | Arrays, expansion, stability and combinatorial descent |
| [YesMetaZFC/BMS.lean](YesMetaZFC/BMS.lean) | Combinatorial imports |
| [ConstructibleBridge/BMSConstructibleBridge/](ConstructibleBridge/BMSConstructibleBridge/) | Constructible semantics, internalization, absoluteness and reflection |
| [BMSConstructibleBridge.lean](ConstructibleBridge/BMSConstructibleBridge.lean) | Bridge imports |
| [ConstructibleStabilityFormulaData.lean](ConstructibleBridge/BMSConstructibleBridge/ConstructibleStabilityFormulaData.lean) | Concrete stability data |
| [FinalAssembly.lean](ConstructibleBridge/BMSConstructibleBridge/FinalAssembly.lean) | Both final ZFC results |
| [AxiomAudit.lean](ConstructibleBridge/BMSConstructibleBridge/AxiomAudit.lean) | ZFC axiom guards |
| [SecondOrderHereditaryBMSWellOrder.lean](ConstructibleBridge/BMSConstructibleBridge/SecondOrderHereditaryBMSWellOrder.lean) | Closed Z₂ derivations at each external height |
| [SecondOrderHereditaryBMSAxiomAudit.lean](ConstructibleBridge/BMSConstructibleBridge/SecondOrderHereditaryBMSAxiomAudit.lean) | Z₂ axiom guards |
| [SecondOrderCoreAxiomAudit.lean](ConstructibleBridge/BMSConstructibleBridge/SecondOrderCoreAxiomAudit.lean) | Bridge declarations in both final import closures |

The September 10 version had 44,989 Lean lines in 165 files covering the combinatorics, bridge, entry points and audits. At `c0db059` the combinatorics, entire bridge including historical research, and BMSTools totaled 314,553 lines in 2,419 files. These counts exclude unrelated upstream sources and do not measure the minimal Z₂ dependency closure.

## Build and verification

Install elan and keep the two pinned Lake toolchains and lockfiles. The root uses Lean 4.37.1 with Std. `ConstructibleBridge/` uses 4.37.1, the root project, Mathlib and lean-constructible-universe. From the root with Bash 4 or newer run

```bash
bash scripts/check-all.sh
```

The script checks root modules and scanners serially, builds the bridge and audits the endpoints. It requires Python 3. Each library also goes through `leanchecker` module replay followed by independent verification of its exported theorems and their dependencies with Lean4Lean. Pass `root` or `bridge` for a single stage.

The pinned lean-constructible-universe uses an older Mathlib API. The full script runs `scripts/prepare-bridge.py` before building the bridge. It verifies the upstream commit and each affected file, then adapts the cached copy under the bridge’s `.lake/packages/`. Repeated runs are safe. Unexpected edits to the affected files stop the script.

To check only the main entries and endpoint audits, run

```bash
lake build
python3 scripts/prepare-bridge.py
cd ConstructibleBridge
lake build BMSConstructibleBridge
lake env lean --trust=0 BMSConstructibleBridge/AxiomAudit.lean
lake env lean --trust=0 BMSConstructibleBridge/SecondOrderHereditaryBMSAxiomAudit.lean
lake env lean --trust=0 BMSConstructibleBridge/SecondOrderCoreAxiomAudit.lean
```

A root build alone leaves the bridge unchecked. Skip `lake update` for normal reproduction. On Windows choose a short path such as `C:\src\bms`. On a 16 GB machine try `$env:LEAN_NUM_THREADS = "1"`. Run only one build per shared directory.

## Trust and CI

The [original LF fingerprints](docs/legacy-resource-baseline.json) for all 163 archived proof files remain unchanged. The [line-by-line migration record](docs/legacy-lean437.json) lists the affected sources. Run `pwsh -File scripts/check-legacy-resources.ps1` from the repository root to check each migrated SHA-256, reverse the recorded edits in memory and verify every original fingerprint. CI runs the same check.

The BMS proofs use no `sorry` or `admit`. Both ZFC results and Z₂'s `models_l` and `derives_m` report

```text
propext, Classical.choice, Quot.sound
```

[AxiomAudit.lean](ConstructibleBridge/BMSConstructibleBridge/AxiomAudit.lean) guards the printed output with `#guard_msgs`. [SecondOrderHereditaryBMSAxiomAudit.lean](ConstructibleBridge/BMSConstructibleBridge/SecondOrderHereditaryBMSAxiomAudit.lean) separately checks the Z₂ endpoints. Theorem parameters remain invisible to `#print axioms`, so read the signatures when assessing theory strength.

[SecondOrderCoreAxiomAudit.lean](ConstructibleBridge/BMSConstructibleBridge/SecondOrderCoreAxiomAudit.lean) checks all bridge declarations in both import closures and fails on excess dependencies. A negative control removes `Classical.choice` and requires rejection of a known dependent endpoint. This replaces print-only checks. [Lean CI](https://github.com/EgoFakeFantasy/BMS-Well-Ordering-Lean/actions/workflows/lean_action_ci.yml) runs the projects on separate runners. Existing bridge linter warnings remain. Refactoring must preserve results, interfaces, hypotheses and axioms and undergo fresh checks.

## Sources and license

- [lanxinge/YesMetaZFC](https://github.com/lanxinge/YesMetaZFC/tree/b36e2434459fa71bd6d5ff91f0882058a9746399) at `b36e243` supplies logic and set theory. The repository retains upstream history and modules. Rosser and incompleteness results belong to upstream.
- [05-02-07/lean-constructible-universe](https://github.com/05-02-07/lean-constructible-universe/tree/7f5a7d03d63d9769172f17350bbe8303996e5b53) at `7f5a7d0` provides the constructible universe.
- [Mathlib](https://github.com/leanprover-community/mathlib4) is pinned by the bridge manifest.

The BMS work is concentrated in `YesMetaZFC/BMS/` and `ConstructibleBridge/`. Original code and documentation use [Apache License 2.0](LICENSE). See [NOTICE](NOTICE) for attribution. YesMetaZFC retains its Apache-2.0 terms and credits. Third-party dependencies retain their own licenses.
