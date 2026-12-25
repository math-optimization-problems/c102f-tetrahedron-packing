# Translative Packing Density of the Regular Tetrahedron (`C_102f`)

Machine-checked Lean 4.36.0 proof establishing the upper bound

$$
\delta_T(T) \le \frac{367483}{1000000} = 0.367483
$$

for the translative packing density of the regular tetrahedron $T \subset \mathbb{R}^3$
(constant `102f` in `teorth/optimizationproblems`), strictly improving `0.367565074`
(Houlberg 2026), `0.368333384` (Pütz 2016), and `0.374568355` (Dostert, Guzmán,
de Oliveira Filho, and Vallentin, *Discrete & Computational Geometry* 58(2):449–481, 2017,
doi:10.1007/s00454-017-9882-y).

## Method Overview

Applies the three-dimensional Cohn–Elkies linear programming bound with a degree-34
even tetrahedral-symmetric Hermite witness (`D = 17`, cutoff radius `σ = 21/20`,
237 orbits).

- **Dual positivity (`f̂ ≥ 0`)**: Verified via 10 integer Cholesky PSD blocks
  (`Tet/CertW1.lean`–`Tet/CertW10.lean`) and Kronecker-packed polynomial Gram
  identities (`Tet/CheckGram1.lean`–`Tet/CheckGram6.lean`, `Tet/PolyIdentities.lean`).
- **Exterior negativity (`f ≤ 0`)**:
  - Chart 1 (`y0 ≥ 21/10`, 273 flat simplex leaves across 18 shards
    `Tet/CertExt1_00.lean`–`Tet/CertExt1_17.lean`): radial-slice Bernstein
    positivity checked via degree-factored Kronecker base-`(2^512, 2^9216)`
    arithmetic with an explicit `L¹` carry-freedom check (`Tet/Chart1PackCore.lean`).
  - Chart 2 (`y0 < 21/10`, `y0 + y1 + y2 ≥ 21/5`, 2 flat tetrahedra):
    exact 3D Bernstein certification (`Tet/Chart2Core.lean`,
    `Tet/CertExt2H.lean`, `Tet/CertExt2M0.lean`–`Tet/CertExt2M3.lean`,
    `Tet/CertExt2G.lean`, `Tet/CertExt2.lean`).
- **Main assembly**: `Tet/Main.lean` proves `Tet.upper_bound_proof` and
  `Tet.tet_beats_prior_records_proof`; `Solution.lean` re-exports
  `Tet.upper_bound` and `Tet.tet_beats_prior_records` matching `Challenge.lean`.

## Verification

```sh
lake exe cache get
lake build
```

All proofs in `Solution` and `Tet` depend only on the standard axioms
`[propext, Classical.choice, Quot.sound]`. The only `sorry` declarations are
the two target stubs in `Challenge.lean` used by `comparator`.

## AI Assistance

Prepared with AI assistance.

## License

Copyright (c) 2026 G. Du (degree-34 witness, certificate modules, and proof assembly),
adapting the CC-BY-NC-SA-4.0 Lean 4 framework (Copyright (c) 2026 Anders Houlberg;
`https://github.com/joangorting/ainders-tetrahedron-translative-palomar`, commit `ddef4fb`,
`PALOMAR-2026-12-22-000166 v1`).

- **Adapted from Houlberg (2026), modified by G. Du (2026)**: `Challenge.lean`, `Solution.lean`,
  `Tet/Defs.lean`, `Tet/PackingBound.lean`, `Tet/CholeskyNat.lean`, `Tet/Geometry.lean`,
  and `Tet/PolyInterp.lean`.
- **New modules by G. Du (2026)**: `Tet.lean`, `Tet/Main.lean`, `Tet/CohnElkies.lean`,
  `Tet/HermiteFourier.lean`, `Tet/Kronecker.lean`, `Tet/GramCore.lean`, `Tet/GramW.lean`,
  `Tet/WitnessData.lean`, `Tet/PolyIdentities.lean`, `Tet/Chart1Cover.lean`,
  `Tet/Chart1LeafCore.lean`, `Tet/Chart1PackCore.lean`, `Tet/Chart2Core.lean`,
  `Tet/CertW1.lean`–`Tet/CertW10.lean`, `Tet/CheckGram1.lean`–`Tet/CheckGram6.lean`,
  `Tet/CertExt1.lean`, `Tet/CertExt1_00.lean`–`Tet/CertExt1_17.lean`,
  `Tet/CertExt2.lean`, `Tet/CertExt2G.lean`, `Tet/CertExt2H.lean`,
  and `Tet/CertExt2M0.lean`–`Tet/CertExt2M3.lean`.

Released under `CC-BY-NC-SA-4.0` as described in [`../LICENSE`](../LICENSE).
Note: the inherited NonCommercial term restricts reuse in MIT/Apache-2.0 libraries such as Mathlib.
