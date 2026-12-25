# Translative Packing Density of the Regular Tetrahedron (`C_102f`)

Lean 4.36.0 formalization proving `delta_T(T) <= 367483/1000000 = 0.367483`,
improving on `0.367565074` (Houlberg 2026), `0.368333384` (Pütz 2016), and
`0.374568355` (Dostert et al. 2017; `Δ ≈ 8.2e-5` below Houlberg).
See [`upper-bound-lean/`](upper-bound-lean/) for the Lean package, documentation,
and `formalization.yaml`.

## AI Assistance

Prepared with AI assistance.

## License

Copyright (c) 2026 G. Du (degree-34 witness, certificate modules, and proof assembly),
adapting the CC-BY-NC-SA-4.0 base framework (Copyright (c) 2026 Anders Houlberg):
`Challenge.lean`, `Solution.lean`, `Tet/Defs.lean`, `Tet/PackingBound.lean`,
`Tet/CholeskyNat.lean`, `Tet/Geometry.lean`, and `Tet/PolyInterp.lean`.
Released under `CC-BY-NC-SA-4.0` (see [`upper-bound-lean/LICENSE`](upper-bound-lean/LICENSE)).
Note: the inherited NonCommercial term restricts reuse in MIT/Apache-2.0 libraries such as Mathlib.
