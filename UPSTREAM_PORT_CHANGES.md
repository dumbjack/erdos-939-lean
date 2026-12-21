# Upstream `OAI` Port Changes (`v4.34.1` → `v4.36.0`)

This repository vendors the exact 923-module transitive dependency closure of `OAI.NumberTheory.Beal` from [`openai/math`](https://github.com/openai/math) at pinned commit `d8a83e95f2784780115951f4e26343f0de305676` (Apache-2.0). All credit for the upstream mathematical and Lean formalization belongs to OpenAI and contributors.

Because `openai/math` at `d8a83e95f2784780115951f4e26343f0de305676` targets Lean `v4.34.1`, **52** of the 923 vendored `OAI/` files were minimally patched for Lean `v4.36.0` + Mathlib `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) compatibility, with **zero** changes to mathematical statements or axioms.

## 1. Pre-ported Transcendence / Witt / ERH files reused from `dumbjack/erdos-145-lean` (23 files)

Reused from `dumbjack/erdos-145-lean` (`palomar-lean436-verified`, commit `65ad828feba8a608a4b52246bbf9522f1d7b827f`, registered as `PALOMAR-2026-12-15-000067`):

- `OAI/NumberTheory/ABC/Witt/Basic.lean`
- `OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Envelope/Admissible.lean`
- `OAI/NumberTheory/Transcendence/Arith/Gauge/Exact.lean`
- `OAI/NumberTheory/Transcendence/Arith/Gauge/Minkowski.lean`
- `OAI/NumberTheory/Transcendence/Arith/Geometry/Count.lean`
- `OAI/NumberTheory/Transcendence/Arith/Geometry/Lattice.lean`
- `OAI/NumberTheory/Transcendence/Arith/Place/Defs.lean`
- `OAI/NumberTheory/Transcendence/Arith/Place/Infinity.lean`
- `OAI/NumberTheory/Transcendence/Arith/Place/Value.lean`
- `OAI/NumberTheory/Transcendence/MatrixApprox/PiKronecker.lean`
- `OAI/NumberTheory/Transcendence/Schanuel/Cube/Geodesic.lean`
- `OAI/NumberTheory/Transcendence/Schanuel/TensorHeight/Boundary.lean`
- `OAI/NumberTheory/Transcendence/Schanuel/TensorHeight/FiniteGeneration.lean`
- `OAI/NumberTheory/Transcendence/Schanuel/TensorHeight/Weights.lean`
- `OAI/NumberTheory/Transcendence/Schanuel/TensorPrice/Basic.lean`
- `OAI/NumberTheory/Transcendence/Schanuel/TensorPrice/Tensor.lean`
- `OAI/NumberTheory/Transcendence/Schanuel/ThermalPrice/Operator.lean`
- `OAI/NumberTheory/Transcendence/Shared/Batcher.lean`
- `OAI/NumberTheory/Transcendence/Shared/Compound.lean`
- `OAI/NumberTheory/Transcendence/Shared/SpectralBooks/Kernel.lean`
- `OAI/NumberTheory/Transcendence/Shared/SpectralBooks/Rigidity.lean`
- `OAI/NumberTheory/Transcendence/Tensor/Diagonal/HostCargo.lean`
- `OAI/NumberTheory/Transcendence/Tensor/Tropical/Object.lean`

## 2. Lean 4.36.0 `module` Header Additions (5 files)

Added `module`, `public import`, and `@[expose] public section` headers to the 5 upstream Beal files that lacked them:

- `OAI/NumberTheory/Beal/Klein/HeightExclusion.lean`
- `OAI/NumberTheory/Beal/Klein/Signature347.lean`
- `OAI/NumberTheory/Beal/Main.lean`
- `OAI/NumberTheory/Beal/Mordell/Signature34.lean`
- `OAI/NumberTheory/Beal/Signatures.lean`

## 3. Minimal Lean 4.36.0 / Mathlib 4.36.0 Compatibility Patches (24 files)

- `OAI/NumberTheory/Beal/Bose/Measure.lean`: removed redundant `apply propext` on an `↔` goal.
- `OAI/NumberTheory/Beal/Bose/Newton.lean`: qualified `Finset.prod_apply`.
- `OAI/NumberTheory/Beal/Calibration/MoveCosts.lean`: qualified `Matrix.one_apply` (now `protected` in Mathlib 4.36).
- `OAI/NumberTheory/Beal/Cone/Batch.lean`: updated `Nat.strong_induction_on` case label `| h =>` to `| ind =>`.
- `OAI/NumberTheory/Beal/Cone/Geometry.lean`: imported `Mathlib.Analysis.SpecialFunctions.Pow.Deriv` and replaced `.sqrt` derivative call with `Real.sqrt_eq_rpow` + `HasDerivAt.rpow_const`.
- `OAI/NumberTheory/Beal/Cyclic/Rational.lean`: imported `Mathlib.Data.Nat.PadicValNat` and bridged `multiplicity`/`padicValNat` via `Nat.padicValNat_def`.
- `OAI/NumberTheory/Beal/Degree/Interpolation.lean`: updated `Nat.strong_induction_on` case label `| h =>` to `| ind =>`.
- `OAI/NumberTheory/Beal/Degree/Multinomial.lean`: imported `Mathlib.Data.Nat.PadicValNat` and bridged `padicValNat`/`multiplicity` via `Nat.padicValNat_def`.
- `OAI/NumberTheory/Beal/Eisenstein/Basic.lean`: removed redundant `; rfl` after `by simp`.
- `OAI/NumberTheory/Beal/Eisenstein/Descent334.lean`: updated `Nat.strong_induction_on` case label `| h =>` to `| ind =>`.
- `OAI/NumberTheory/Beal/Frobenius.lean`: used `Ideal.absNorm_ne_zero_iff` and `Ideal.absNorm_eq_natCard`.
- `OAI/NumberTheory/Beal/Jets/Cast.lean`: imported `Mathlib.Data.Nat.PadicValNat` and used `Nat.padicValNat_def` + `pow_multiplicity_dvd`.
- `OAI/NumberTheory/Beal/Jets/FontaineWitt.lean`: added `import Mathlib.RingTheory.AdicCompletion.Functoriality`.
- `OAI/NumberTheory/Beal/Jets/Valuation.lean`: imported `Mathlib.Data.Nat.PadicValNat` and bridged `padicValNat`/`multiplicity` via `Nat.padicValNat_def`.
- `OAI/NumberTheory/Beal/Pair/FifthDescent.lean`: added `import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic`.
- `OAI/NumberTheory/Beal/PrimeEstimate/Disk.lean`: added `import Mathlib.Analysis.Complex.RemovableSingularity`.
- `OAI/NumberTheory/Beal/PrimeEstimate/Laplace.lean`: added `import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals`.
- `OAI/NumberTheory/Beal/PrimeEstimate/Right.lean`: added `import Mathlib.MeasureTheory.Function.Floor` and explicit measurability composition for `⌊Real.exp x⌋₊`.
- `OAI/NumberTheory/Beal/Profile/RasterInterpolation.lean`: qualified `Cone.up`, `Cone.up_mul`, `Cone.up_add`, `Cone.up_zero`.
- `OAI/NumberTheory/Beal/Segre/Grid.lean`: replaced `fun_prop` with explicit `ContinuousAt.mul`, `Real.continuousAt_log`, and `ContinuousAt.div`.
- `OAI/NumberTheory/Beal/Width/Shape.lean`: bridged `Nat.card` and `Ideal.absNorm` via `Ideal.absNorm_eq_natCard`.
- `OAI/NumberTheory/Beal/Width/Sphere.lean`: qualified `Matrix.mul_apply` and unfolded `Rmat` after `basis_apply`.
- `OAI/NumberTheory/Transcendence/Arith/Local/Adic.lean`: updated `Ideal.jacobson ⊥` / `isLocalHom_of_le_jacobson_bot` to `Ring.jacobson` / `ringJacobson_eq_maximalIdeal` / `isLocalHom_of_le_jacobson`.
- `OAI/NumberTheory/Transcendence/Arith/Local/Basic.lean`: aligned `Valuation.RankLeOne.hom'` with `Valuation.RankOne.hom` before `PadicComplex.RankOne.hom_eq_embedding`.
