# finite-integral-ra

This repository formalizes the number of finite integral relation algebras up to isomorphism through
7 atoms, a total of 344,814,057,187 relation algebras. It also provides a catalog (see
[`Catalog`](Catalog/)) of relation algebras through five atoms, for which we prove representability
or non-representability for all but 45 of 4,527 algebras. This catalog is proven to uniquely
enumerate the isomorphism classes of relation algebras through five atoms.

The fundamental definitions and statements about isomorphism classes were previously reviewed in
[CSLib](https://github.com/leanprover/cslib/), along with the term elaborator used for constructing
the catalog. Across four main sessions totaling about 114 hours, Claude Fable 5.2, Claude Opus 5.5,
Astra 6.2, Astra 6.3, and other subagents used about 9.56 billion input tokens and 36.7 million
output tokens to provide proofs. About 57% of those tokens went to 79₈₃ alone.

For efficiency reasons, these proofs use a certificate system, with the Lean files being generated
by the [`certgen`](certgen/) Rust development. The script
[`scripts/check-regen.sh`](scripts/check-regen.sh) is offered as a wrapper to regenerate all of
these solutions in a temporary directory and confirm identical output. Please note that the
`certgen` README is fully AI-generated.

The generated certificates are committed to this repo so you can build the project as a normal Lean
library. On a 6-core / 12-thread AMD Ryzen AI 5 PRO 340 with 86 GiB of RAM, `lake build Solution`
took approximately 45 minutes before the addition of the network proofs for 760₁₃₁₆, 771₁₃₁₆, 1048₁₃₁₆ and 1300₁₃₁₆.

Each count, catalog uniqueness, or representability result has a JSON config under
[`comparator_configs`](comparator_configs/). The corresponding challenge files appear in the same
relative directory under [`Challenges`](Challenges/). To check a result against its proof in
[`Solution`](Solution/), run `lake comparator --config <path-to-config.json>` from the repository
root.
