# Iwasawa's class-number growth theorem

Let `p` be a prime and `K` a number field. For an increasing tower of finite cyclic Galois
extensions

`K = K₀ ⊆ K₁ ⊆ K₂ ⊆ ⋯`, with `[Kₙ : K] = pⁿ`,

Iwasawa's theorem asserts that there are nonnegative integers `μ` and `λ`, an integer `ν`, and a
bound `N` such that, for every `n > N`,

`ord_p(#Cl(Kₙ)) = μ pⁿ + λ n + ν`.

Equivalently, the exponent of `p` in the class number of `Kₙ` is eventually `μ pⁿ + λ n + ν`.
This is the classical theorem of Iwasawa (Washington, *Introduction to cyclotomic fields*,
second edition, Theorem 13.13; Iwasawa, *On Gamma-extensions of algebraic number fields*,
Theorem 11). No new informal theorem or solution of an open problem is claimed.

## What this package does

This directory is a separate Lake package. It proves the growth theorem unconditionally by
proving the two Hilbert class field inputs from the external, `sorry`-free class field theory
library [Nyll](https://github.com/n-yamaguchi-0729/ClassFieldTheory) (pinned at commit
`b9a2dddb`). The unconditional theorem is

`MvZpExtension.multiplicity_classNumber_Kn_eq₁`,

whose axioms are `propext`, `Classical.choice` and `Quot.sound` only. The package also proves the
cyclotomic specialization `NumberField.exists_cyclotomic_multiplicity_classNumber_eq`.

## The two Mathlib-only Comparator statements

The package contains a `Challenge`/`Solution` pair for `lake comparator`. Two statements are
compared, both using only Mathlib concepts:

1. **Tower form** — `NumberField.multiplicity_classNumber_eq_of_finrank_eq_pow`. It starts with
   an increasing tower of cyclic Galois layers of degree `pⁿ` in an arbitrary ambient extension
   `L/K` and concludes the Iwasawa growth formula for those layers.

2. **`ℤₚ`-extension form** — `IwasawaChallenge.ZpExtension.multiplicity_classNumber_layer_eq`.
   It starts with a `ZpExtension`: a Galois extension whose Galois group is topologically
   isomorphic to the additive group `ℤ_[p]`. The Challenge file constructs the canonical layers
   as fixed fields of reduction modulo `pⁿ`, proves that these layers have degree `pⁿ`, and
   states the same growth formula for them.

The Challenge uses only Mathlib definitions. It explicitly assumes that every layer is a number
field so that class numbers are available in the statement; this follows mathematically from
the finite degree condition. The ambient field `L` in the tower form need not itself be algebraic
or Galois over `K`.

The two final Challenge theorems are the only `sorry`s. They are intentional specification
holes, not unresolved proofs. The definitions and layer lemmas around `ZpExtension` are proved.
`Solution.lean` imports the proofs. The tower proof forms the union of the layers and identifies
its Galois group with the additive `p`-adic integers; the `ZpExtension` proof constructs its
layers and identifies them with the layers of an `MvZpExtension`. External class field theory
proves the Hilbert class field inputs; they are not additional axioms.

## Building and comparing

From the repository root:

```bash
(cd IwasawalibCFT && lake build IwasawalibCFT Challenge Solution)
scripts/check-comparator.sh
```

The first command also builds the pinned external CFT dependency. See
[`COMPARATOR.md`](COMPARATOR.md) for sandbox requirements and the exact comparison setup.

`comparator.json` covers both endpoints. The Lean 4.35 verification record is in
[`docs/lean435-verification.md`](../docs/lean435-verification.md).

## Provenance

Human contributors developed the original library. The identified Copilot and Aristotle
contributions, the September 2026 Claude Code/MMAT completion and CFT integration, and the Codex
migration work are recorded in the root `formalization.yaml` and in
[`docs/formalization-history.md`](../docs/formalization-history.md). The review claims are
automated checks and agent review, not independent human peer review.
