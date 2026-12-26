# Checking the two finiteness theorems

[Solution.lean](../Solution.lean) contains the proofs of `Erdos388.erdos_388` and `Erdos388.erdos_388.variants.general`. Compare them with the [source statements](../provenance/statements.txt) or with the [pinned Formal Conjectures file](https://github.com/google-deepmind/formal-conjectures/blob/685248b9d6c7d694d8f07fa39723ebd7d4c32768/FormalConjectures/ErdosProblems/388.lean). In both, the first factor of a block is one more than its starting parameter. In particular, a starting parameter of zero is allowed.

## Reproduction

With Elan installed, run these commands from the repository root. The [toolchain](../lean-toolchain) and [manifest](../lake-manifest.json) pin Lean and Mathlib.

```sh
lake exe cache get
lake build Solution
lake env lean Audit.lean
```

[Audit.lean](../Audit.lean) checks both statements by direct assignment, then prints their proof terms and axiom dependencies. Both use only `propext`, `Classical.choice` and `Quot.sound`. See the [audit output](audit.txt).

Lean, con-ron and NanoDa accepted both proofs. The [Comparator log](comparator.txt) records the result. The [SHA-256 digests](exports.sha256) identify the two exports used in that run. The challenge and solution were exported separately with the same roots.

To repeat the comparison on Linux with Bubblewrap, con-ron and NanoDa on the path, run

```sh
lake comparator --config verification/comparator.json
```

[Challenge.lean](../Challenge.lean) imports only Mathlib. Its two `by sorry` lines are the questions supplied to Comparator. The solution never imports this file. The proof development has no placeholders. The [local configuration](comparator.json) selects the two external kernels con-ron and NanoDa in addition to Lean. The [registry configuration](../comparator.json) specifies the same names and permitted axioms and leaves the choice of kernels to Palomar.

## Guide to the proof

| Part of the argument | Lean entry point |
|---|---|
| The product and its elementary estimates | [Ratio](../Runs/Ratio.lean) |
| Two fixed lengths | [RatioFixed](../Runs/RatioFixed.lean), [RatioBelyi](../Runs/RatioBelyi.lean), [RatioRamification](../Runs/RatioRamification.lean) |
| Prime factors at polynomial height | [EndpointInteger](../Runs/EndpointInteger.lean), [EndpointLow](../Runs/EndpointLow.lean) |
| Common divisors for two growing lengths | [FinalPair](../Runs/FinalPair.lean), [FinalTransform](../Runs/FinalTransform.lean), [TransportEstimate](../Runs/TransportEstimate.lean) |
| The exclusion when the later length stays fixed | [FinalSource](../Runs/FinalSource.lean), [FibreEntries](../Runs/FibreEntries.lean), [GammaFinal](../Runs/GammaFinal.lean) |
| Putting the estimates together | [FinalReduction](../Runs/FinalReduction.lean), [FinalEndpoint](../Runs/FinalEndpoint.lean), [Solution](../Solution.lean) |

The paper uses earlier fixed-length results of Beukers, Shorey and Tijdeman. The formal proof instead separates critical values of the two product polynomials, constructs a Belyi polynomial and applies the abc inequality. It also derives the reciprocal exponential sum estimates it needs. The imported results from [OpenAI's library](../upstream/OAI) are proved as part of the build.

## Source record

[inputs.sha256](inputs.sha256) covers every Lean file, the Lake configuration, dependency manifest, toolchain and root Comparator configuration. On Linux, run `sha256sum -c verification/inputs.sha256`. The [upstream table](../provenance/oai-files.tsv) records the original and included file hashes for each imported module. The [patch](../provenance/oai-port.patch) records every change over that revision.
