# Iwasawa's class-number growth theorem in Lean

[Project website](https://acmepjz.github.io/lean-iwasawa)

This repository contains a Lean 4 / Mathlib formalization of Iwasawa's theorem on the growth of
class groups in a `ℤₚ`-extension. It formalizes a known theorem; it does not claim a new
mathematical result.

## The theorem in plain language

Let `p` be a prime and `K` a number field. A `ℤₚ`-extension of `K` is an infinite Galois
extension `K∞/K` whose Galois group is isomorphic, as a topological group, to the additive group
of the `p`-adic integers. Such an extension has finite layers

`K = K₀ ⊆ K₁ ⊆ K₂ ⊆ ⋯`,

where `Kₙ` is the fixed field of the `pⁿ`-th power subgroup of the Galois group.

The class group `Cl(Kₙ)` measures the failure of unique factorization in the ring of integers of
`Kₙ`; its order is the class number. Iwasawa's theorem says that the `p`-part of these class
numbers grows in a very rigid way: there are nonnegative integers `μ` and `λ`, an integer `ν`,
and a bound `N` such that, for every `n > N`,

`ord_p(#Cl(Kₙ)) = μ pⁿ + λ n + ν`.

Thus the `p`-adic multiplicity of the class number is eventually a linear function of `n` plus
the term `μ pⁿ`. The constants `μ` and `λ` are the Iwasawa invariants of the extension.

## What the library proves

The main formalized results are:

* `MvZpExtension.multiplicity_classNumber_Kn_eq₁` — Iwasawa's growth theorem for a
  `ℤₚ`-extension of a number field, with no `sorry` and only the standard axioms
  `propext`, `Classical.choice` and `Quot.sound`.
* `NumberField.exists_cyclotomic_multiplicity_classNumber_eq` — the same formula for the
  cyclotomic `ℤₚ`-extension of every number field.
* `MvZpExtension.multiplicity_classNumber_Kn_eq₁_of_hcf` — the same theorem in the root library,
  proved from two explicit Hilbert class field statements. This isolates the class field theory
  input and keeps the root package independent of the external CFT library.
* `NumberField.exists_isCyclotomicZpExtension` — every number field has a genuine cyclotomic
  `ℤₚ`-extension, whose layers have degree `pⁿ`.

The proof develops substantial supporting material: group cohomology, Tate cohomology, local and
global class field theory, Iwasawa algebras, pseudo-null modules, and the structure theory of
modules over the Iwasawa algebra. The blueprint in `blueprint/` gives the mathematical outline.

## Repository layout

| Path | Contents |
| --- | --- |
| `Iwasawalib/` | Root Lake package. Contains the proof of Iwasawa's theorem conditional on the two Hilbert class field statements, and the supporting algebra, cohomology, CFT and `ℤₚ`-extension theory. It contains no `sorry`. |
| `IwasawalibCFT/` | Separate nested Lake package. Proves the two Hilbert class field statements from the external, `sorry`-free `Nyll` class field theory library, giving the unconditional theorem and the cyclotomic specialization. It also contains the Comparator `Challenge`/`Solution` pair. |
| `blueprint/` | Informal blueprint and dependency graph for the formalization. |
| `docs/` | Verification records, provenance notes, and Palomar submission preparation. |
| `formalization.yaml` | Structured metadata: sources, authors, automation, review scope and main results. |

The root package does not depend on the external class field theory library. The nested package
does, and is built separately.

## Building

Build the root library with:

```bash
lake build
```

Build the nested package, including the external `Nyll` dependency and the Comparator modules:

```bash
cd IwasawalibCFT
lake build IwasawalibCFT Challenge Solution
```

To compare the Mathlib-only statements, return to the repository root and run:

```bash
cd ..
scripts/check-comparator.sh
```

See `IwasawalibCFT/COMPARATOR.md` for the sandbox and toolchain requirements.

## The Mathlib-only Comparator statements

`IwasawalibCFT/comparator.json` selects two statements, both stated using only Mathlib concepts:

1. **Tower form** (`NumberField.multiplicity_classNumber_eq_of_finrank_eq_pow`). Start with an
   increasing tower `Kₙ` of cyclic Galois extensions of degree `pⁿ` inside an arbitrary ambient
   extension `L/K`. Then the Iwasawa growth formula holds for the layers `Kₙ`.

2. **`ℤₚ`-extension form**
   (`IwasawaChallenge.ZpExtension.multiplicity_classNumber_layer_eq`). Start with a genuine
   `ℤₚ`-extension: a Galois extension whose Galois group is topologically isomorphic to the
   additive group `ℤ_[p]`. Construct its canonical layers as the fixed fields of reduction modulo
   `pⁿ`, and prove the same growth formula for those layers. The Challenge file also defines the
   `ZpExtension` structure, its reduction maps and its layers, and proves the layer lemmas.

The two final theorems are the only `sorry`s in `Challenge.lean`; they are intentional
specification holes, not unresolved proofs. `Solution.lean` imports the proofs, which are checked
by Comparator against the Challenge statements.

## Verification and provenance

`formalization.yaml` records the sources, authorship, automation, review scope and main results
in the official v0.4 format. The unconditional library theorems are checked at build time to
depend only on `propext`, `Classical.choice` and `Quot.sound`.

Human contributors developed the original library. The identified Copilot and Aristotle
contributions, the September 2026 Claude Code/MMAT completion and CFT integration, the Codex
migration work, and later maintenance sessions are recorded in `formalization.yaml` and
`docs/formalization-history.md`.

The Comparator configuration covers both Mathlib-only endpoints. The recorded Lean 4.35
Comparator run of 2026-11-19 is documented in `docs/lean435-verification.md`. These are local
automated checks, not a claim of independent human peer review or of a Palomar verdict.

## Further documentation

* [Blueprint](https://acmepjz.github.io/lean-iwasawa/blueprint/) and
  [blueprint PDF](https://acmepjz.github.io/lean-iwasawa/blueprint.pdf)
* [Comparator setup](IwasawalibCFT/COMPARATOR.md)
* [Recovered formalization history](docs/formalization-history.md)
* [Lean 4.35 verification record](docs/lean435-verification.md)
* [Palomar submission preparation](docs/palomar-submission.md)

## License

Apache-2.0. See `LICENSE`.
