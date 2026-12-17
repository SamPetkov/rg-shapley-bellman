# Verification on 17 December 2026

Lean 4.31.0 elaborated the 6 proof modules in `RGShapleyBellman/`. Each compiled module passed a separate `leanchecker --verbose` replay. The import file [`RGShapleyBellman.lean`](RGShapleyBellman.lean) was then compiled against those same modules and passed its own replay. The check used prebuilt dependencies with Mathlib at `fabf563a7c95a166b8d7b6efca11c8b4dc9d911f`.

[`CheckAxioms.lean`](CheckAxioms.lean) printed the dependencies of 96 selected declarations. The only axioms reported were `propext`, `Classical.choice` and `Quot.sound`.

See the [statement guide](SCOPE.md) for the hypotheses and the arguments that remain outside Lean. The [replay instructions](REPLAY.md) give the Lake commands for a fresh checkout.

## SHA-256 of the release inputs

```text
e569135ec4aad8732732dffe11e0492713feca79fdfc68e4df1e2ec15f266632  CheckAxioms.lean
c2ff45de43e4da5ed1a84e57a262f8180dbd7be4d7671023f72df81f8e134f79  RGShapleyBellman.lean
9a9773e7b453bfe5c98d6057e1280840814b341c0a9e23df5090463a19340089  RGShapleyBellman/Basic.lean
a5e1a3006bc18a4c9d7e903afbb9b16496262b458ddfcd400f7eb13e85235ffb  RGShapleyBellman/CriticalGaussianRG.lean
e1959fa8e42b6c3f63e56bab18c583e655f9b6699f76fdf59e69245e51bbed74  RGShapleyBellman/FeatureRG.lean
af064b967ebe4564bfb5a355d560487db2ee154ce3038d032827f7a840d0eebb  RGShapleyBellman/HomogeneousRG.lean
13030737853575b27ca67ad435f7c9bafb1c0deb7ce76e2139ec2e7acd11697e  RGShapleyBellman/StageDecimation.lean
b90dca1e123c6ea32ff88e982b1875c2c0cf5a9ea8cca553c0bc006632e567cc  RGShapleyBellman/Z2Sector.lean
c5a4f4bef389669a60b9f95fcba75d30a3b165c5262ee10eb4c998e9d128e245  lakefile.toml
efac0b94923b2d8b6840cd35be9177ad0fc5ab2332f4f4311c98712cee92fdee  lean-toolchain
```
