# Baroco, the reductio step, and Darapti, in Lean

Baroco is proved by a direct constructive argument; the step Aristotle takes in the reductio — from "it is not the case that some S is not M" to "all S are M" — is equivalent to excluded middle and to double-negation elimination; and Darapti holds only when existential import is written down, failing on an empty type.

The certificate does not show whether these predicates are Aristotle's terms, or whether the reading of "some" is his: Lean checks the steps, not the meanings we give the signs.

A short page of the same proofs, in the four-colour code style, is at [drewarrowood.github.io/wittgenstein-lean-baroco](https://drewarrowood.github.io/wittgenstein-lean-baroco/); the source of that page is `docs/index.html`. The `#print axioms` output for each main theorem is in [AXIOMS.txt](AXIOMS.txt).

## Build

Lean 4.34.1, core Lean only (no Mathlib). There is no `sorry`.

```bash
source "$HOME/.elan/env"
cd /workspace/wittgenstein-lean-baroco
lake build
```

Axiom audit (the output is saved in `AXIOMS.txt`):

```bash
lake env lean WittgensteinBaroco.lean
```

The already-built toolchain at `/workspace/russell-lean-check` can also compile the file:

```bash
cd /workspace/russell-lean-check && lake env lean /workspace/wittgenstein-lean-baroco/WittgensteinBaroco.lean
```


## Theorems

All statements are in `WittgensteinBaroco.lean`.

1. `baroco`. From `∀ x, M x → P x` and `∃ x, S x ∧ ¬ P x`, derive `∃ x, S x ∧ ¬ M x`. The witness is the given object: if it were M, it would be P. No axioms.

2. `ReductioStep` is the statement `¬(∃ x, S x ∧ ¬ M x) → ∀ x, S x → M x`, for every type and every pair of predicates. `reductio_step_iff_lem` and `reductio_step_iff_dne` prove this equivalent to excluded middle and to double-negation elimination. Both directions of each equivalence are axiom-free, because the classical law is taken as a hypothesis. The direction from the step to excluded middle uses no classical library. `reductio_step` discharges the same step with `Classical.em`; `#print axioms` then lists `propext`, `Classical.choice` and `Quot.sound`. That is Lean's usual footprint for classical choice, not an extra assumption written in this file.

3. `darapti` is the mood "all M are P, all M are S, therefore some S is P", with the import written as `∃ x, M x`. `darapti_of_nonempty` writes the same import as `[Nonempty { x // M x }]`. `darapti_fails_on_empty` is the countermodel on `Empty`: the premises hold vacuously and the conclusion fails. No axioms.

4. `ReductioStepStruck` is the same step with the predicate names written `A` and `B`. The proofs are the same proofs. `reductio_step_eq_struck` is `rfl`: the kernel treats the two statements as the same.
