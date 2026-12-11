# Comparing the Mathlib-only Iwasawa theorems

The nested project uses Lean 4.35.0's standard `lake comparator` command.
Install Bubblewrap (`bwrap`) and the pinned Lean toolchain; no separate
Comparator checkout, exporter, Go installation, or Landrun is needed.

From the repository root:

```bash
(cd IwasawalibCFT && lake build IwasawalibCFT Challenge Solution)
scripts/check-comparator.sh
```

The script runs `lake comparator` inside `IwasawalibCFT/`. The committed
manifest is required. The initial build populates the shared dependency
artifacts outside the nested package's writable `.lake` directory.
Bubblewrap needs unprivileged user namespaces or a suitable system installation.
The script preserves Lake's sandbox and propagates its exit status. Lake 4.35
hides home directories and otherwise cannot see this nested project's `..`
path dependency. `scripts/comparator-bwrap.sh` exposes only the repository
read-only and its two `.lake` caches writable via `COMPARATOR_BWRAP`, retaining
Lake's process and network restrictions. It does not disable sandboxing.

`comparator.json` selects two endpoints:

* `NumberField.multiplicity_classNumber_eq_of_finrank_eq_pow`
* `IwasawaChallenge.ZpExtension.multiplicity_classNumber_layer_eq`

Challenge imports only `Mathlib.FieldTheory.Galois.Infinite`,
`Mathlib.NumberTheory.Padics.RingHoms`, and
`Mathlib.NumberTheory.NumberField.ClassNumber`.

The first endpoint states the growth formula for an increasing cyclic Galois
tower of degrees `p^n` inside an arbitrary ambient extension. The second
defines a `ZpExtension` as a Galois extension whose Galois group is
topologically isomorphic to the additive group `ℤ_[p]`; it constructs the
canonical layers as fixed fields of reduction modulo `p^n`, proves that these
layers have degree `p^n`, and states the same growth formula for them.

The two final Challenge theorems use `sorry`. These are intentional
specification holes, not unresolved proofs; the surrounding `ZpExtension`
definitions and layer lemmas are proved. Solution imports the proofs that
construct the union as a Z_p-extension, recover the tower layers, and identify
the `ZpExtension` layers with the layers of an `MvZpExtension`. Only
`propext`, `Classical.choice`, and `Quot.sound` are permitted.

`lake comparator --paranoid` additionally runs all external checkers bundled
with the toolchain. Palomar independently uses its protected verification
configuration with NanoDa enabled; a local default Lake run is not a claim of
Palomar acceptance or NanoDa verification.

The November 9 and 10 verification records in `docs/` concern the previous
Lean 4.33 snapshots. They do not certify this Lean 4.35 migration.

The Lean 4.35 migration passed standard Lake Comparator on 2026-11-19; see
[the verification record](../docs/lean435-verification.md). The configuration now selects both
Mathlib-only endpoints.
