# Verifying the Lean development

This is a standalone Lake project. A fresh checkout needs the public
dependencies in [lake-manifest.json](../lake-manifest.json). All of the
project's proofs, including the parts from the earlier development, are
ordinary Lean source files in this repository.

## Build

[Elan](https://github.com/leanprover/elan) selects the version in
[lean-toolchain](../lean-toolchain). Use the committed manifest to keep
Mathlib and all of its dependencies at their recorded revisions.

```sh
lean --version
lake exe cache get
lake build
lake env lean --run verification/CompareTypes.lean
lake env lean verification/Audit.lean
lake env lean --run verification/Dependencies.lean
```

To build only the proof, run `lake build Solution`. The default build
also compiles [Challenge](../Challenge.lean) in a separate environment.
There are four expected placeholder warnings in the Challenge, one for each
statement checked by Comparator. Never import both entry points in one Lean
file, since they declare the same names.

## What the audits check

[CompareTypes.lean](../verification/CompareTypes.lean) reads the compiled
modules as data. It compares the elaborated types and bodies of all ten
statement definitions and the types of the four theorem declarations.
This catches differences in implicit arguments that a text comparison can miss.

[Audit.lean](../verification/Audit.lean) uses `Lean.collectAxioms` on
exported project declarations and prints the transitive axioms of the four
targets, the pairing variant and selected supporting lemmas.
[Dependencies.lean](../verification/Dependencies.lean) imports the complete
module data, including private declarations. It follows the constants in
types and proof terms and rejects any axiom outside `propext`,
`Classical.choice` and `Quot.sound`. Both checks reject a dependency on
the Challenge.

To inspect the final statements in Lean, create a scratch file with the
following content in a checkout where `Solution` has been built.

```lean
module
import Solution

#print StrictPolya.counting_bound
#print StrictPolya.strict_polya
#print StrictPolya.spectral_data
#print StrictPolya.operator_spectrum
#print StrictPolya.counting_bound_pairing
```

## Comparing and replaying the proofs

### Local replay on macOS or Linux

After a trusted local build, run the following with Python 3.

```sh
python3 scripts/replay.py
```

The [local replay script](../scripts/replay.py) exports the four statements
and their proofs with `leanexport`. The proof export also contains the
positive-index heat-pairing theorem. It runs `con-ron --verified --compare`
on the two exports and `leanchecker --from-export` on the proof export.
The temporary files are removed when the script finishes. This local check
uses existing build products without a sandbox. Run the axiom audits above
as well.

### Sandboxed Linux check

On Linux, after building, use a non-root account with bubblewrap and working
user namespaces.

```sh
./scripts/verify-comparator.sh
```

The [script](../scripts/verify-comparator.sh) runs `lake comparator`
in a sandbox. Comparator checks that the Solution proves the statements in
the Challenge. The script selects the toolchain's `con-ron` in verified mode
as an independent kernel alongside Lean. It keeps this selection in a
temporary configuration, leaving [comparator.json](../comparator.json)
unchanged. The [Lean workflow](../.github/workflows/lean.yml) runs these
steps on a fresh Ubuntu runner. Replaying the dependency closure of the
proofs requires substantial memory and disk space.

## Checking the source snapshot

In a Python 3.11 or newer virtual environment, run

```sh
python -m pip install PyYAML==6.0.3 jsonschema==4.25.1
python scripts/check-project.py
sha256sum --check --quiet verification/SHA256SUMS
```

On macOS the last check can also be run with
`shasum -a 256 -c verification/SHA256SUMS`.
The [preflight script](../scripts/check-project.py) fetches the
[pinned v0.4 schema](https://github.com/mathlib-initiative/formalization.yaml/blob/99c678e569c7c4c0772db297c5ddd5e4c9b6322e/schema/v0.4.schema.json)
and verifies its SHA-256 digest. Pass `--schema PATH` to use an offline
copy. The loader rejects duplicate and merge keys in YAML. The checks cover
the [project metadata](../formalization.yaml),
citation, license, dependency pins, source layout, import graph, statement
definitions and theorem signatures. In a Git checkout they also ensure that
[SHA256SUMS](../verification/SHA256SUMS) covers every tracked file except
the manifest itself. These checks run in the
[preflight workflow](../.github/workflows/palomar.yml).

## Registry files

| Field | Value |
| --- | --- |
| Project directory | Repository root |
| Comparator configuration | [comparator.json](../comparator.json) |
| Metadata | [formalization.yaml](../formalization.yaml) |
| Statement module | [Challenge](../Challenge.lean) |
| Proof module | [Solution](../Solution.lean) |
| License | [Apache-2.0](../LICENSE) |

The [Palomar submission guide](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md)
describes the requirements for an exact commit, submission authorization
and registry review. The repository workflows run independently of the
registry's mechanical verification and editorial review.
