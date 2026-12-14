# Renormalization Group and Mean-Field Scaling for the ReLU and Softplus Shapley–Bellman Equations

Samuil Petkov · [Hexagon 2612.00683v1](https://hexagonmath.org/abs/2612.00683v1) · 7 December 2026

[Paper](paper/main.pdf) · [LaTeX](paper/main.tex) · [Verification script](verification/verify_rg_shapley_bellman.py) · [Reference results](verification/verification_results.json)

The paper studies a two-player stopping game whose backward recursion evaluates a ReLU or Softplus neural network. How does the uncertainty in a box of possible inputs propagate through many units? Separating the midpoint from the radius gives two recursions. The midpoint depends on signed weights, while the radius depends on their absolute values. Consequently, cancellations that control the midpoint can leave the interval wide.

The [paper](paper/main.pdf) develops this distinction for weights that scale with width as $1/N$ and $1/\sqrt{N}$. It also studies the effect of replacing several layers by a single game and the evolution of the resulting equations with depth.

## Reproduce the numerical results

The eight checks use the fixed random seed `20261119`. The reference run was reproduced with Python 3.14.3, NumPy 2.3.5, SciPy 1.18.0 and mpmath 1.3.0. In a Python environment, run

```sh
python -m pip install -r requirements.txt
python verification/verify_rg_shapley_bellman.py
```

The script prints the result of each group and overwrites `verification/verification_results.json`. The expected summary is `8/8 passed`. The `elapsed_seconds` field records wall time. On 14 December 2026 all other JSON fields matched the reference run. Floating-point results can vary across platforms.

| Check | What the script tests |
| --- | --- |
| 1 | Player exchange, the midpoint and radius identities, and a finite-difference Jacobian |
| 2 | How the game discount and interval width change with network width under the two scalings |
| 3 | Counterexamples for two ReLU layers and a representation by a concurrent game |
| 4 | The variational formula for combining two Softplus layers |
| 5 | Projection onto a rank-$r$ collective subspace |
| 6 | Logistic and Gaussian averaging, including a 50-digit interval calculation for the Gaussian approximation bound |
| 7 | Upper and lower envelopes for monotone blocks |
| 8 | Fixed points, a period-doubling threshold and critical scaling with depth |

These are computational checks of selected statements. The proofs of the log-partition formula, the large-depth limits in Theorem 5.2(i), and the counterexample in Theorem 3.3(ii) appear in the paper. The project includes no Lean formalization.

## Source and attribution

The [Hexagon source record](https://hexagonmath.org/api/v1/works/2612.00683v1/source) lists only `main.tex`, which includes its bibliography. The public preprint and its source are © Samuil Petkov, 2026, licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The Python script and reference output accompany the paper separately. The manuscript describes the use of AI assistants.

The [checksums](SHA256SUMS) cover the files as distributed, before rerunning the script.
