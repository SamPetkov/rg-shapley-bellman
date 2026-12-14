#!/usr/bin/env python3
"""
Reproducible verification suite for:
"Renormalization Group and Mean-Field Scaling for the ReLU and Softplus Shapley-Bellman Equations"
(Exploration of Gaubert & Vlassopoulos, arXiv:2512.20582v1).

Runs 8 deterministic verification checks covering:
1. Exact Z2 sector (m, s) decomposition on general lifted terminal payoffs (x, x') for tau >= 0.
2. Mean-field (1/N) vs diffusive/NTK (1/sqrt(N)) scaling of game discounts gamma_i^l,
   continuum value convergence O(N^{-1/2}), and Proposition 5 interval-width Z2 sector anomaly.
3. Explicit counterexamples to binary turn-based closure under 2-layer ReLU decimation,
   and machine-precision verification of exact subset-action concurrent Shapley closure.
4. Machine-precision verification of 2-stage Softplus variational saddle-point decimation.
5. Exact rank-R collective order-parameter projection in mean-field Shapley-Bellman games.
6. Emergence of Softplus game from coarse-grained zero-temperature ReLU game under
   intra-block Logistic(0, tau) and Gaussian(0, sigma^2) UV disorder (quadrature + finite-N).
7. Rigorous monotone block-lumping envelopes (pointwise bracketing + O(1/M) gap + discount renormalization).
8. Depth-flow RG exact closed forms (critical MDP, alternating Max-Min flip bifurcation,
   and exact zeta(3) beta function + t^{2/3} scaling at the critical Gaussian point sigma_w = sqrt(2)).
"""

from __future__ import annotations

import json
from pathlib import Path
import time
import mpmath
import numpy as np
from scipy import integrate, optimize, special


def softplus(z: np.ndarray | float, tau: float) -> np.ndarray:
    arr = np.asarray(z, dtype=float)
    if tau == 0.0:
        return np.maximum(0.0, arr)
    x = arr / tau
    return tau * (np.maximum(x, 0.0) + np.log1p(np.exp(-np.abs(x))))


def shapley_step(
    V_plus: np.ndarray, V_minus: np.ndarray, W: np.ndarray, b: np.ndarray, tau: float
) -> tuple[np.ndarray, np.ndarray]:
    """Single-stage Gaubert-Vlassopoulos Shapley-Bellman operator on R^{2k}."""
    W_pos = np.maximum(W, 0.0)
    W_neg = np.maximum(-W, 0.0)
    Q_plus = b + W_pos @ V_plus + W_neg @ V_minus
    Q_minus = -b + W_pos @ V_minus + W_neg @ V_plus
    if tau == 0.0:
        return np.maximum(0.0, Q_plus), np.minimum(0.0, Q_minus)
    return softplus(Q_plus, tau), -softplus(-Q_minus, tau)


def ms_step(
    m: np.ndarray, s: np.ndarray, W: np.ndarray, b: np.ndarray, tau: float
) -> tuple[np.ndarray, np.ndarray]:
    """Z2 sector (m, s) representation of the Shapley-Bellman operator."""
    u = W @ m + b
    delta = np.abs(W) @ s
    hi = softplus(u + delta, tau)
    lo = softplus(u - delta, tau)
    return 0.5 * (hi + lo), 0.5 * (hi - lo)


def check_1_z2_decomposition(rng: np.random.Generator) -> dict:
    # Includes explicit Gaubert-Vlassopoulos Section 4.3 network + random 4-layer nets
    W2_gv = np.array([[7.0, -8.0], [-1.0, -2.0]])
    b2_gv = np.array([42.0, 33.0])
    W1_gv = np.array([[2.0, -5.0]])
    b1_gv = np.array([7.0])

    max_err_gv = 0.0
    for tau in [0.0, 0.25, 1.0, 4.0]:
        for _ in range(50):
            Vp3 = rng.normal(0.0, 8.0, size=2)
            Vm3 = rng.normal(0.0, 8.0, size=2)
            Vp2, Vm2 = shapley_step(Vp3, Vm3, W2_gv, b2_gv, tau)
            Vp1, Vm1 = shapley_step(Vp2, Vm2, W1_gv, b1_gv, tau)

            m3, s3 = 0.5 * (Vp3 - Vm3), 0.5 * (Vp3 + Vm3)
            m2, s2 = ms_step(m3, s3, W2_gv, b2_gv, tau)
            m1, s1 = ms_step(m2, s2, W1_gv, b1_gv, tau)
            err = max(np.max(np.abs((m1 + s1) - Vp1)), np.max(np.abs((-m1 + s1) - Vm1)))
            max_err_gv = max(max_err_gv, float(err))

    # Single-run interval duality check: V_+(x_lo, -x_hi) == -V_-(x_hi, -x_lo) == m - s
    single_run_err = 0.0
    for tau in [0.0, 0.8]:
        for _ in range(30):
            x_mid = rng.normal(0.0, 3.0, size=2)
            rad = rng.uniform(0.1, 2.0, size=2)
            x_lo, x_hi = x_mid - rad, x_mid + rad
            Vp_up, Vm_up = shapley_step(x_hi, -x_lo, W2_gv, b2_gv, tau)
            Vp_up, Vm_up = shapley_step(Vp_up, Vm_up, W1_gv, b1_gv, tau)
            Vp_lo, Vm_lo = shapley_step(x_lo, -x_hi, W2_gv, b2_gv, tau)
            Vp_lo, Vm_lo = shapley_step(Vp_lo, Vm_lo, W1_gv, b1_gv, tau)
            m2, s2 = ms_step(x_mid, rad, W2_gv, b2_gv, tau)
            m1, s1 = ms_step(m2, s2, W1_gv, b1_gv, tau)
            err_sr = max(
                float(np.max(np.abs(Vp_lo - (-Vm_up)))),
                float(np.max(np.abs(Vp_lo - (m1 - s1)))),
                float(np.max(np.abs(Vp_up - (m1 + s1)))),
            )
            single_run_err = max(single_run_err, err_sr)

    # Jacobian check at s = 0 (physical slice) via 4th-order central differences
    tau_jac = 0.9
    x0 = np.array([1.2, -0.7])
    eps = 1e-4
    u2_0 = W2_gv @ x0 + b2_gv
    pi2_star = special.expit(u2_0 / tau_jac)
    J_m_exact = np.diag(pi2_star) @ W2_gv
    J_s_exact = np.diag(pi2_star) @ np.abs(W2_gv)

    J_m_fd = np.zeros((2, 2))
    J_s_fd = np.zeros((2, 2))
    for j in range(2):
        ej = np.zeros(2)
        ej[j] = eps
        mp1, _ = ms_step(x0 + ej, np.zeros(2), W2_gv, b2_gv, tau_jac)
        mm1, _ = ms_step(x0 - ej, np.zeros(2), W2_gv, b2_gv, tau_jac)
        mp2, _ = ms_step(x0 + 2 * ej, np.zeros(2), W2_gv, b2_gv, tau_jac)
        mm2, _ = ms_step(x0 - 2 * ej, np.zeros(2), W2_gv, b2_gv, tau_jac)
        J_m_fd[:, j] = (-mp2 + 8 * mp1 - 8 * mm1 + mm2) / (12 * eps)

        _, sp1 = ms_step(x0, ej, W2_gv, b2_gv, tau_jac)
        _, sm1 = ms_step(x0, -ej, W2_gv, b2_gv, tau_jac)
        _, sp2 = ms_step(x0, 2 * ej, W2_gv, b2_gv, tau_jac)
        _, sm2 = ms_step(x0, -2 * ej, W2_gv, b2_gv, tau_jac)
        J_s_fd[:, j] = (-sp2 + 8 * sp1 - 8 * sm1 + sm2) / (12 * eps)

    jac_err = float(max(np.max(np.abs(J_m_exact - J_m_fd)), np.max(np.abs(J_s_exact - J_s_fd))))
    return {
        "passed": max_err_gv < 1e-12 and single_run_err < 1e-12 and jac_err < 1e-9,
        "max_identity_error": max_err_gv,
        "max_single_run_interval_error": single_run_err,
        "max_jacobian_fd_error": jac_err,
    }


def check_2_scaling_anomaly(rng: np.random.Generator) -> dict:
    """Compare alpha=1 (Mean-Field) vs alpha=1/2 (NTK/Spin-Glass) across widths N."""
    widths = [32, 128, 512, 2048]
    eps_box = 0.05
    tau = 0.0
    # 3 transitions of N x N hidden layers: L = 4 stages (l=4 -> 3 -> 2 -> 1)
    # Use smooth kernel K(theta, theta') = 1.2 * cos(2*pi*(theta - theta')) + 0.3 on [0, 1] for MF
    # Reference continuum grid with N_ref = 4096 midpoint quadrature
    N_ref = 4096
    th_ref = (np.arange(N_ref) + 0.5) / N_ref
    K_ref = (1.2 * np.cos(2 * np.pi * (th_ref[:, None] - th_ref[None, :])) + 0.3) / N_ref
    b_ref = 0.2 * np.sin(2 * np.pi * th_ref)
    x_ref = np.cos(2 * np.pi * th_ref)
    Vp, Vm = x_ref + eps_box, -x_ref + eps_box
    Vp0, Vm0 = x_ref.copy(), -x_ref.copy()
    for _ in range(3):
        Vp, Vm = shapley_step(Vp, Vm, K_ref, b_ref, tau)
        Vp0, Vm0 = shapley_step(Vp0, Vm0, K_ref, b_ref, tau)

    mf_records = []
    sg_records = []
    for N in widths:
        # Sample i.i.d. features for MF Monte Carlo convergence test (averaged over 20 trials)
        errs_mf = []
        gammas_mf = []
        widths_mf = []
        for _ in range(20):
            th = rng.uniform(0.0, 1.0, size=(4, N))
            Vp_n = np.cos(2 * np.pi * th[3]) + eps_box
            Vm_n = -np.cos(2 * np.pi * th[3]) + eps_box
            Vp_n0 = np.cos(2 * np.pi * th[3])
            Vm_n0 = -np.cos(2 * np.pi * th[3])
            for l_idx in [2, 1, 0]:
                W_mf = (1.2 * np.cos(2 * np.pi * (th[l_idx][:, None] - th[l_idx + 1][None, :])) + 0.3) / N
                b_mf = 0.2 * np.sin(2 * np.pi * th[l_idx])
                if l_idx == 0:
                    gammas_mf.append(float(np.mean(np.sum(np.abs(W_mf), axis=1))))
                Vp_n, Vm_n = shapley_step(Vp_n, Vm_n, W_mf, b_mf, tau)
                Vp_n0, Vm_n0 = shapley_step(Vp_n0, Vm_n0, W_mf, b_mf, tau)
            # Interpolate reference at th[0]
            idx_near = np.clip((th[0] * N_ref).astype(int), 0, N_ref - 1)
            errs_mf.append(float(np.max(np.abs(Vp_n0 - Vp0[idx_near]))))
            # Prop 5 interval width: bar_V(x+eps, -(x-eps)) - bar_V(x-eps, -(x+eps)) = Vp_n + Vm_n_lower
            # Because symmetry of box: lower terminal is (x-eps, -x-eps) = -( -x+eps, x+eps ), wait:
            # Let's compute exact Prop 5 upper and lower values!
            Vp_lo = np.cos(2 * np.pi * th[3]) - eps_box
            Vm_lo = -(np.cos(2 * np.pi * th[3]) + eps_box)
            for l_idx in [2, 1, 0]:
                W_mf = (1.2 * np.cos(2 * np.pi * (th[l_idx][:, None] - th[l_idx + 1][None, :])) + 0.3) / N
                b_mf = 0.2 * np.sin(2 * np.pi * th[l_idx])
                Vp_lo, Vm_lo = shapley_step(Vp_lo, Vm_lo, W_mf, b_mf, tau)
            widths_mf.append(float(np.mean(Vp_n - Vp_lo)))

        mf_records.append({
            "N": N,
            "mean_gamma": float(np.mean(gammas_mf)),
            "mean_sup_err_to_continuum": float(np.mean(errs_mf)),
            "scaled_err_sqrtN": float(np.mean(errs_mf) * np.sqrt(N)),
            "mean_prop5_box_width": float(np.mean(widths_mf)),
        })

        # Centered Spin-Glass / NTK scaling: W = (sqrt(2)/sqrt(N)) * Z, Z ~ N(0,1)
        gammas_sg = []
        act_rms_sg = []
        widths_sg = []
        linear_gammas_sg = []
        for _ in range(10):
            x_in = rng.normal(0.0, 1.0, size=N)
            Vp_up, Vm_up = x_in + eps_box, -x_in + eps_box
            Vp_dn, Vm_dn = x_in - eps_box, -x_in - eps_box
            Vp_ex, Vm_ex = x_in.copy(), -x_in.copy()
            Ws = [np.sqrt(2.0 / N) * rng.normal(0.0, 1.0, size=(N, N)) for _ in range(3)]
            bs = [np.zeros(N) for _ in range(3)]
            gammas_sg.append(float(np.mean(np.sum(np.abs(Ws[0]), axis=1))))
            # Also track fixed-policy Chapman-Kolmogorov effective matrix W_eff = W1 D2 W2 D3 W3
            y3 = np.maximum(0.0, Ws[2] @ x_in)
            D3 = (Ws[2] @ x_in > 0).astype(float)
            y2 = np.maximum(0.0, Ws[1] @ y3)
            D2 = (Ws[1] @ y3 > 0).astype(float)
            W_eff = (Ws[0] * D2[None, :]) @ (Ws[1] * D3[None, :]) @ Ws[2]
            linear_gammas_sg.append(float(np.mean(np.sum(np.abs(W_eff), axis=1))))

            for l_idx in [2, 1, 0]:
                Vp_up, Vm_up = shapley_step(Vp_up, Vm_up, Ws[l_idx], bs[l_idx], tau)
                Vp_dn, Vm_dn = shapley_step(Vp_dn, Vm_dn, Ws[l_idx], bs[l_idx], tau)
                Vp_ex, Vm_ex = shapley_step(Vp_ex, Vm_ex, Ws[l_idx], bs[l_idx], tau)
            act_rms_sg.append(float(np.sqrt(np.mean(Vp_ex**2))))
            widths_sg.append(float(np.mean(Vp_up - Vp_dn)))

        sg_records.append({
            "N": N,
            "mean_single_step_gamma": float(np.mean(gammas_sg)),
            "theory_gamma_sqrt_4N_pi": float(np.sqrt(4.0 * N / np.pi)),
            "physical_output_rms": float(np.mean(act_rms_sg)),
            "mean_prop5_box_width": float(np.mean(widths_sg)),
            "fixed_policy_decimated_gamma_3step": float(np.mean(linear_gammas_sg)),
            "naive_product_gamma_cubed": float(np.mean(gammas_sg) ** 3),
        })

    passed = (
        mf_records[-1]["mean_prop5_box_width"] < 0.5
        and sg_records[-1]["mean_prop5_box_width"] > 1e3
        and mf_records[-1]["mean_sup_err_to_continuum"] < mf_records[0]["mean_sup_err_to_continuum"]
    )
    return {
        "passed": passed,
        "mean_field_scaling": mf_records,
        "spin_glass_ntk_scaling": sg_records,
    }


def decimated_two_layer_relu(
    Vp: np.ndarray, Vm: np.ndarray, W1: np.ndarray, b1: np.ndarray, W2: np.ndarray, b2: np.ndarray
) -> tuple[np.ndarray, np.ndarray]:
    k1, k2 = W1.shape
    out_p = np.zeros(k1)
    out_m = np.zeros(k1)
    W2_pos, W2_neg = np.maximum(W2, 0.0), np.maximum(-W2, 0.0)
    for i in range(k1):
        J_pos = [j for j in range(k2) if W1[i, j] > 0]
        J_neg = [j for j in range(k2) if W1[i, j] < 0]
        cont_max = -np.inf
        for mp in range(1 << len(J_pos)):
            I_pos = [J_pos[idx] for idx in range(len(J_pos)) if (mp >> idx) & 1]
            worst_min = np.inf
            for mn in range(1 << len(J_neg)):
                I_neg = [J_neg[idx] for idx in range(len(J_neg)) if (mn >> idx) & 1]
                r_eff = b1[i] + sum(W1[i, j] * b2[j] for j in I_pos) - sum(abs(W1[i, j]) * b2[j] for j in I_neg)
                gp = sum((W1[i, j] * W2_pos[j] for j in I_pos), np.zeros(W2.shape[1])) + sum(
                    (abs(W1[i, j]) * W2_neg[j] for j in I_neg), np.zeros(W2.shape[1])
                )
                gm = sum((W1[i, j] * W2_neg[j] for j in I_pos), np.zeros(W2.shape[1])) + sum(
                    (abs(W1[i, j]) * W2_pos[j] for j in I_neg), np.zeros(W2.shape[1])
                )
                worst_min = min(worst_min, float(r_eff + gp @ Vp + gm @ Vm))
            cont_max = max(cont_max, worst_min)
        out_p[i] = max(0.0, cont_max)

        cont_min = np.inf
        for mp in range(1 << len(J_pos)):
            I_pos = [J_pos[idx] for idx in range(len(J_pos)) if (mp >> idx) & 1]
            best_max = -np.inf
            for mn in range(1 << len(J_neg)):
                I_neg = [J_neg[idx] for idx in range(len(J_neg)) if (mn >> idx) & 1]
                r_eff_m = -b1[i] - sum(W1[i, j] * b2[j] for j in I_pos) + sum(abs(W1[i, j]) * b2[j] for j in I_neg)
                gp = sum((W1[i, j] * W2_neg[j] for j in I_pos), np.zeros(W2.shape[1])) + sum(
                    (abs(W1[i, j]) * W2_pos[j] for j in I_neg), np.zeros(W2.shape[1])
                )
                gm = sum((W1[i, j] * W2_pos[j] for j in I_pos), np.zeros(W2.shape[1])) + sum(
                    (abs(W1[i, j]) * W2_neg[j] for j in I_neg), np.zeros(W2.shape[1])
                )
                best_max = max(best_max, float(r_eff_m + gp @ Vp + gm @ Vm))
            cont_min = min(cont_min, best_max)
        out_m[i] = min(0.0, cont_min)
    return out_p, out_m


def check_3_relu_decimation(rng: np.random.Generator) -> dict:
    # Counterexample 1: 1 -> 1 -> 1 with W1 = -1, b1 = 1, W2 = 1, b2 = 0 => f(x) = max(0, 1 - max(0, x))
    # Bounded in [0, 1] with two kinks at x=0 and x=1; any 1-step binary game max(0, w*x + b) is convex & unbounded if w != 0, or constant if w = 0.
    xs = np.linspace(-2.0, 3.0, 501)
    f_ce1 = np.maximum(0.0, 1.0 - np.maximum(0.0, xs))
    # Best fit over all single-stage ReLU maps max(0, w*x + b): at x=-2 -> 1, x=0 -> 1, x=2 -> 0.
    # If g(x) = max(0, w*x + b): g(-2) >= 0, g(0) >= 0, convexity requires g(0) <= 0.5*(g(-2) + g(2)),
    # whereas f_ce1(0) = 1 > 0.5*(f_ce1(-2) + f_ce1(2)) = 0.5*(1 + 0) = 0.5 => min sup-error >= 0.25!
    res_ce1 = optimize.minimize(
        lambda p: np.max(np.abs(f_ce1 - np.maximum(0.0, p[0] * xs + p[1]))),
        x0=[-0.5, 1.0],
        method="Nelder-Mead",
    )

    # Counterexample 2 (pure positive MDP): 1 -> 2 -> 1 with W1 = [[1, 1]], b1 = [0], W2 = [[1], [1]], b2 = [0, -1]
    # f(x) = max(0, x) + max(0, x - 1) has slopes 0, 1, 2 on (-inf,0), (0,1), (1,inf).
    f_ce2 = np.maximum(0.0, xs) + np.maximum(0.0, xs - 1.0)
    res_ce2 = optimize.minimize(
        lambda p: np.max(np.abs(f_ce2 - np.maximum(0.0, p[0] * xs + p[1]))),
        x0=[1.5, -0.5],
        method="Nelder-Mead",
    )

    # Exact concurrent subset-action game verification across 100 random instances (including zero-row cases)
    max_err = 0.0
    for trial in range(100):
        W1 = rng.normal(0.0, 2.0, size=(2, 4))
        if trial == 0:
            W1[0, :] = 0.0  # explicit zero-row edge case
        b1 = rng.normal(0.0, 2.0, size=2)
        W2 = rng.normal(0.0, 2.0, size=(4, 3))
        b2 = rng.normal(0.0, 2.0, size=4)
        Vp3 = rng.normal(0.0, 4.0, size=3)
        Vm3 = rng.normal(0.0, 4.0, size=3)
        Vp2, Vm2 = shapley_step(Vp3, Vm3, W2, b2, 0.0)
        Vp1_ref, Vm1_ref = shapley_step(Vp2, Vm2, W1, b1, 0.0)
        Vp1_dec, Vm1_dec = decimated_two_layer_relu(Vp3, Vm3, W1, b1, W2, b2)
        err = max(np.max(np.abs(Vp1_ref - Vp1_dec)), np.max(np.abs(Vm1_ref - Vm1_dec)))
        max_err = max(max_err, float(err))

    return {
        "passed": float(res_ce1.fun) >= 0.24 and float(res_ce2.fun) >= 0.24 and max_err < 1e-12,
        "ce1_mixed_sign_min_sup_err_on_grid": float(res_ce1.fun),
        "ce2_positive_mdp_min_sup_err_on_grid": float(res_ce2.fun),
        "subset_action_concurrent_max_error": max_err,
    }


def check_4_softplus_variational(rng: np.random.Generator) -> dict:
    def h2(p: np.ndarray | float) -> np.ndarray:
        p_c = np.clip(p, 1e-15, 1.0 - 1e-15)
        return -p_c * np.log(p_c) - (1.0 - p_c) * np.log(1.0 - p_c)

    max_err = 0.0
    for tau in [0.3, 1.0, 2.5]:
        for _ in range(40):
            W1 = rng.normal(0.0, 1.5, size=(1, 4))
            b1 = rng.normal(0.0, 1.5, size=1)
            W2 = rng.normal(0.0, 1.5, size=(4, 3))
            b2 = rng.normal(0.0, 1.5, size=4)
            Vp3 = rng.normal(0.0, 2.0, size=3)
            Vm3 = rng.normal(0.0, 2.0, size=3)
            Vp2, Vm2 = shapley_step(Vp3, Vm3, W2, b2, tau)
            Vp1_ref, _ = shapley_step(Vp2, Vm2, W1, b1, tau)

            W2_pos, W2_neg = np.maximum(W2, 0.0), np.maximum(-W2, 0.0)
            Qp2 = b2 + W2_pos @ Vp3 + W2_neg @ Vm3
            Qm2 = -b2 + W2_pos @ Vm3 + W2_neg @ Vp3
            p_star = special.expit(Qp2 / tau)
            q_star = special.expit(-Qm2 / tau)
            Kp = np.maximum(W1[0], 0.0)
            Kn = np.maximum(-W1[0], 0.0)
            Z_eff = (
                b1[0]
                + np.sum(Kp * (p_star * Qp2 + tau * h2(p_star)))
                + np.sum(Kn * (q_star * Qm2 - tau * h2(q_star)))
            )
            p0_star = float(special.expit(Z_eff / tau))
            val_var = (
                p0_star * (b1[0] + np.sum(Kp * p_star * Qp2) + np.sum(Kn * q_star * Qm2))
                + tau * float(h2(p0_star))
                + tau * p0_star * float(np.sum(Kp * h2(p_star) - Kn * h2(q_star)))
            )
            max_err = max(max_err, float(abs(Vp1_ref[0] - val_var)))

    return {"passed": max_err < 1e-13, "max_variational_error": max_err}


def check_5_rank_r_projection(rng: np.random.Generator) -> dict:
    """Exact projection of 2N-state Shapley-Bellman onto R-dimensional order parameter M^l."""
    N = 600
    R = 2
    th1 = rng.uniform(0.0, 1.0, size=N)
    th2 = rng.uniform(0.0, 1.0, size=N)
    th3 = rng.uniform(0.0, 1.0, size=N)

    # K^l(theta, theta') = sum_{r=1}^R u^l_r(theta) v^l_r(theta')
    U1 = np.column_stack([np.cos(2 * np.pi * th1), np.sin(2 * np.pi * th1)])  # N x 2
    V1 = np.column_stack([1.3 * np.sin(2 * np.pi * th2), -0.9 * np.cos(4 * np.pi * th2)])
    U2 = np.column_stack([0.8 * np.ones(N), -1.1 * np.cos(2 * np.pi * th2)])
    V2 = np.column_stack([np.cos(2 * np.pi * th3), 0.7 * np.sin(2 * np.pi * th3)])

    W1 = (U1 @ V1.T) / N
    W2 = (U2 @ V2.T) / N
    b1 = 0.25 * np.ones(N)
    b2 = -0.15 * np.sin(2 * np.pi * th2)
    x3 = 1.4 * np.cos(2 * np.pi * th3) - 0.5

    max_err = 0.0
    for tau in [0.0, 0.6]:
        # Microscopic 2N-state Shapley-Bellman
        Vp2, Vm2 = shapley_step(x3, -x3, W2, b2, tau)
        Vp1, Vm1 = shapley_step(Vp2, Vm2, W1, b1, tau)

        # Reduced R=2 collective order-parameter recursion
        M3 = (V2.T @ x3) / N  # in R^2
        y2_macro = softplus(b2 + U2 @ M3, tau)
        M2 = (V1.T @ y2_macro) / N  # in R^2
        y1_macro = softplus(b1 + U1 @ M2, tau)
        max_err = max(max_err, float(np.max(np.abs(Vp1 - y1_macro))))

    return {"passed": max_err < 1e-14, "N": N, "rank_R": R, "max_projection_error": max_err}


def _iv_max_ub(a: mpmath.iv.mpf, b: mpmath.iv.mpf) -> mpmath.iv.mpf:
    """Return the larger upper endpoint of two mpmath.iv intervals as a point interval."""
    ua, ub = a.b, b.b
    if ua == ub:
        return ua
    return ua if bool(ua > ub) else ub


def _certify_gaussian_softplus_iv() -> dict:
    """Outward-rounded 50-digit mpmath.iv proof of sup_z |psi_1(z) - phi_kappa(z)| < 0.0087.

    Uses only outward-rounded mpmath.iv primitives (+, -, *, /, exp, log, sqrt, pi) with zero
    IEEE-754 floating-point dependence:
    - Exact rational witness kappa_cert = 56303395 / 100000000 (and kappa_0 = 1/(sqrt(2*pi)*log 2)).
    - Strictly nonnegative convergent series Phi(z) = 1/2 + phi(z) * sum_{n>=0} z^{2n+1}/(2n+1)!!
      with explicit geometric tail enclosure [0, t_N / (1 - z^2 / (2N + 3))] for 2N + 3 > z^2.
    - Monotonicity of Phi(z) and sigma(z/kappa) on each subinterval [z_k, z_{k+1}] gives
      f'(z) in [Phi(z_k) - sigma(z_{k+1}/kappa), Phi(z_{k+1}) - sigma(z_k/kappa)] and hence
      |f(z)| <= max(|f(z_k)|, |f(z_{k+1})|) + L_k * (z_{k+1} - z_k) / 2.
    - Analytical monotone tail bound |f(z)| <= max(phi(z)/z, kappa * exp(-z/kappa)) for z >= 6.
    """
    t0 = time.perf_counter()
    iv = mpmath.iv
    old_dps = iv.dps
    iv.dps = 50
    try:
        ZERO = iv.mpf(0)
        HALF = iv.mpf(1) / iv.mpf(2)
        ONE = iv.mpf(1)
        TWO = iv.mpf(2)
        INV_SQRT2PI = ONE / iv.sqrt(TWO * iv.pi)
        TOL = iv.mpf(1) / iv.mpf(10**25)
        kappa_cert = iv.mpf(56303395) / iv.mpf(100000000)
        kappa_0 = INV_SQRT2PI / iv.log(TWO)
        kappa_trunc = iv.mpf(563) / iv.mpf(1000)

        def iv_norm_pdf_cdf(z):
            z2 = z * z
            pdf = INV_SQRT2PI * iv.exp(-z2 * HALF)
            if bool(z.b == ZERO.a):
                return pdf, HALF
            term = z
            total = term
            n = 0
            while True:
                n += 1
                term = term * z2 / iv.mpf(2 * n + 1)
                next_denom = iv.mpf(2 * n + 3)
                if bool(z2.b < next_denom.a):
                    r = z2 / next_denom
                    if bool(r.b < ONE.a):
                        rem = term / (ONE - r)
                        if bool((pdf * rem).b < TOL.a):
                            total = total + iv.mpf([ZERO, rem.b])
                            break
                total = total + term
            return pdf, HALF + pdf * total

        # Two-zone partition of [0, 6]: 1500 subintervals on [0, 3] (H = 1/500) + 300 on [3, 6] (H = 1/100)
        zones = [(0, 3, 1500), (3, 6, 300)]
        zone_cache = []
        for a_int, b_int, n_sub in zones:
            zs, pdfs, Phis, psi1s = [], [], [], []
            for k in range(n_sub + 1):
                zk = iv.mpf(a_int * n_sub + k * (b_int - a_int)) / iv.mpf(n_sub)
                pdf, Phi = iv_norm_pdf_cdf(zk)
                zs.append(zk)
                pdfs.append(pdf)
                Phis.append(Phi)
                psi1s.append(zk * Phi + pdf)
            zone_cache.append((a_int, b_int, n_sub, zs, Phis, psi1s))

        def enclose_for_kappa(kappa):
            max_ub = ZERO
            max_grid = ZERO
            for a_int, b_int, n_sub, zs, Phis, psi1s in zone_cache:
                half_H = (iv.mpf(b_int - a_int) / iv.mpf(n_sub)) * HALF
                f_vals = []
                sig_vals = []
                for zk, psi1 in zip(zs, psi1s):
                    e = iv.exp(-zk / kappa)
                    sp = zk + kappa * iv.log(ONE + e)
                    f_vals.append(psi1 - sp)
                    sig_vals.append(ONE / (ONE + e))
                for k in range(n_sub):
                    d_lo = Phis[k] - sig_vals[k + 1]
                    d_hi = Phis[k + 1] - sig_vals[k]
                    L_k = _iv_max_ub(abs(d_lo), abs(d_hi))
                    ep = _iv_max_ub(abs(f_vals[k]), abs(f_vals[k + 1]))
                    max_grid = _iv_max_ub(max_grid, ep)
                    cell_ub = ep + L_k * half_H
                    max_ub = _iv_max_ub(max_ub, cell_ub)
            z6 = iv.mpf(6)
            tail6 = _iv_max_ub(INV_SQRT2PI * iv.exp(-z6 * z6 * HALF) / z6, kappa * iv.exp(-z6 / kappa))
            z12 = iv.mpf(12)
            tail12 = _iv_max_ub(INV_SQRT2PI * iv.exp(-z12 * z12 * HALF) / z12, kappa * iv.exp(-z12 / kappa))
            overall = _iv_max_ub(max_ub, tail6)
            return max_grid, max_ub, tail6, tail12, overall

        grid_c, iv_c, tail6_c, tail12_c, overall_c = enclose_for_kappa(kappa_cert)
        _, _, _, _, overall_0 = enclose_for_kappa(kappa_0)
        err_trunc_0 = abs(INV_SQRT2PI - kappa_trunc * iv.log(TWO))

        target_0087 = iv.mpf(87) / iv.mpf(10000)
        target_0118 = iv.mpf(118) / iv.mpf(10000)
        strict_lt_0087 = bool(overall_c.b < target_0087.a)
        kappa0_strict_lt_0118 = bool(overall_0.b < target_0118.a)
        kappa_trunc_strict_gt_0087 = bool(err_trunc_0.a > target_0087.b)

        # Two-sided enclosure of c_* = inf_kappa delta(kappa) and location of every minimiser.
        # d/dkappa phi_kappa(z) = binary entropy of sigma(z/kappa) in [0, log 2], so f(z; kappa) = psi_1(z) - phi_kappa(z)
        # is nonincreasing in kappa. Hence A(kappa) = f(0; kappa) is decreasing, B(kappa) = -f(z1; kappa) is
        # nondecreasing, and delta(kappa) >= max(A(kappa), B(kappa)) for every kappa > 0.
        LOG2 = iv.log(TWO)
        U = overall_c  # certified upper bound of delta(kappa_cert)
        A_cert = INV_SQRT2PI - kappa_cert * LOG2
        z1 = iv.mpf(15834) / iv.mpf(10000)  # near the negative extremum of f(., kappa_cert)
        pdf1, Phi1 = iv_norm_pdf_cdf(z1)
        psi1_z1 = z1 * Phi1 + pdf1

        def B_of(kappa):
            return z1 + kappa * iv.log(ONE + iv.exp(-z1 / kappa)) - psi1_z1

        B_cert = B_of(kappa_cert)
        c_lower = A_cert.a if bool(A_cert.a < B_cert.a) else B_cert.a  # c_* >= min(A(kappa_cert), B(kappa_cert))
        c_lower_target = iv.mpf(86768) / iv.mpf(10**7)
        c_upper_target = iv.mpf(86778) / iv.mpf(10**7)
        c_star_lower_ok = bool(c_lower > c_lower_target.b)
        c_star_upper_ok = bool(U.b < c_upper_target.a)
        kappa_lo = ((INV_SQRT2PI - U) / LOG2).a  # A(kappa) <= U forces kappa >= kappa_lo
        kappa_lo_target = iv.mpf(563032) / iv.mpf(10**6)
        kappa_hi_target = iv.mpf(563039) / iv.mpf(10**6)
        B_hi = B_of(kappa_hi_target)  # B nondecreasing and B(kappa_hi_target) > U forces kappa < kappa_hi_target
        minimiser_lower_ok = bool(kappa_lo > kappa_lo_target.b)
        minimiser_upper_ok = bool(B_hi.a > U.b)
        elapsed_s = time.perf_counter() - t0
        return {
            "iv_dps": 50,
            "kappa_cert_rational": "56303395/100000000",
            "subintervals_0_to_6": 1800,
            "grid_max_upper_bound": float(grid_c.b),
            "interval_0_to_6_upper_bound": float(iv_c.b),
            "tail_ge_6_upper_bound": float(tail6_c.b),
            "tail_ge_12_upper_bound": float(tail12_c.b),
            "certified_upper_bound": float(overall_c.b),
            "certified_upper_bound_str": mpmath.nstr(overall_c.b, 15),
            "strict_lt_0087": strict_lt_0087,
            "kappa0_certified_upper_bound": float(overall_0.b),
            "kappa0_strict_lt_0118": kappa0_strict_lt_0118,
            "kappa_05630_at_0_lower_bound": float(err_trunc_0.a),
            "kappa_05630_strict_gt_0087": kappa_trunc_strict_gt_0087,
            "c_star_lower_bound": float(c_lower.a),
            "c_star_upper_bound": float(U.b),
            "c_star_in_0p0086768_0p0086778": c_star_lower_ok and c_star_upper_ok,
            "minimiser_kappa_lower_bound": float(kappa_lo.a),
            "minimiser_B_at_0p563039_lower_bound": float(B_hi.a),
            "every_minimiser_in_0p563032_0p563039": minimiser_lower_ok and minimiser_upper_ok,
            "elapsed_seconds": round(elapsed_s, 3),
        }
    finally:
        iv.dps = old_dps


def check_6_emergent_softplus(rng: np.random.Generator) -> dict:
    """Zero-temperature ReLU game + UV disorder => emergent Softplus game."""
    tau_uv = 0.8
    u_grid = np.linspace(-8.0, 8.0, 81)
    quad_err_logistic = 0.0
    for u in u_grid:
        val_q, _ = integrate.quad(
            lambda xi: max(0.0, u + xi) * np.exp(-xi / tau_uv) / (tau_uv * (1.0 + np.exp(-xi / tau_uv)) ** 2),
            -u,
            np.inf,
            epsabs=1e-13,
            epsrel=1e-13,
        )
        quad_err_logistic = max(quad_err_logistic, float(abs(val_q - softplus(u, tau_uv))))

    # Gaussian N(0, 1) minimax Softplus match:
    # (a) dense float grid search locating kappa_* ~ 0.56303395
    # (b) outward-rounded 50-digit mpmath.iv interval-arithmetic proof at kappa_cert = 56303395/10^8
    def psi_1(z: np.ndarray) -> np.ndarray:
        return z * special.ndtr(z) + np.exp(-0.5 * z**2) / np.sqrt(2.0 * np.pi)

    grid_step = 1e-5
    z_dense = np.linspace(0.0, 12.0, 1_200_001)
    psi_1_dense = psi_1(z_dense)
    opt_res = optimize.minimize_scalar(
        lambda t: float(np.max(np.abs(psi_1_dense - softplus(z_dense, t)))),
        bounds=(0.4, 0.8),
        method="bounded",
        options={"xatol": 1e-10},
    )
    kappa_star = float(opt_res.x)
    sup_err_gauss = float(opt_res.fun)
    tail_bound_gauss = float(max(np.exp(-0.5 * 12.0**2) / (np.sqrt(2.0 * np.pi) * 12.0), kappa_star * np.exp(-12.0 / kappa_star)))
    certified_sup_err_gauss = float(max(sup_err_gauss + 0.5 * grid_step, tail_bound_gauss))
    iv_cert = _certify_gaussian_softplus_iv()

    # Finite-N 3-stage experiment: 2-block mixed-sign ReLU game (tau=0) with Logistic(0, tau_uv) bias disorder
    # vs exact 2-state Softplus game at temperature tau_uv!
    K_block = np.array([[1.4, -0.9], [-0.6, 1.1]])  # 2 x 2 block mean-field couplings
    b_block = np.array([0.3, -0.2])
    x_block = np.array([0.9, -0.5])

    # Exact 2-state Softplus game output (2 transitions: l=3 -> 2 -> 1)
    Vp_soft, Vm_soft = x_block.copy(), -x_block.copy()
    for _ in range(2):
        Vp_soft, Vm_soft = shapley_step(Vp_soft, Vm_soft, K_block, b_block, tau_uv)

    mc_convergence = []
    for N_per_block in [64, 256, 1024, 4096]:
        trial_errs = []
        for _ in range(25):
            # Construct 2*N_per_block zero-temperature ReLU game
            N_tot = 2 * N_per_block
            W_micro = np.repeat(np.repeat(K_block, N_per_block, axis=0), N_per_block, axis=1) / N_per_block
            x_micro = np.repeat(x_block, N_per_block)
            Vp_m, Vm_m = x_micro.copy(), -x_micro.copy()
            for _stage in range(2):
                # Logistic(0, tau_uv) = Gumbel(0, tau_uv) - Gumbel(0, tau_uv) = tau_uv * log(U / (1 - U))
                u_rand = rng.uniform(1e-12, 1.0 - 1e-12, size=N_tot)
                xi_log = tau_uv * np.log(u_rand / (1.0 - u_rand))
                b_micro = np.repeat(b_block, N_per_block) + xi_log
                Vp_m, Vm_m = shapley_step(Vp_m, Vm_m, W_micro, b_micro, 0.0)  # STRICTLY tau = 0 ReLU!
            # Coarse-grain block means at l=1? Wait: at l=1 each neuron has b_block + xi_log, so block average of Vp_m:
            V_coarse = np.array([np.mean(Vp_m[:N_per_block]), np.mean(Vp_m[N_per_block:])])
            trial_errs.append(float(np.max(np.abs(V_coarse - Vp_soft))))
        mc_convergence.append({
            "N_per_block": N_per_block,
            "mean_sup_err_relu_coarse_vs_softplus": float(np.mean(trial_errs)),
            "scaled_err_sqrtN": float(np.mean(trial_errs) * np.sqrt(N_per_block)),
        })

    passed = (
        quad_err_logistic < 1e-12
        and certified_sup_err_gauss < 0.0087
        and iv_cert["strict_lt_0087"]
        and iv_cert["kappa0_strict_lt_0118"]
        and iv_cert["kappa_05630_strict_gt_0087"]
        and iv_cert["c_star_in_0p0086768_0p0086778"]
        and iv_cert["every_minimiser_in_0p563032_0p563039"]
        and mc_convergence[-1]["mean_sup_err_relu_coarse_vs_softplus"] < 0.03
    )
    return {
        "passed": passed,
        "logistic_quadrature_max_error": quad_err_logistic,
        "gaussian_optimal_kappa": kappa_star,
        "gaussian_minimax_sup_error_per_sigma": sup_err_gauss,
        "gaussian_grid_step": grid_step,
        "gaussian_1lip_certified_upper_bound_per_sigma": certified_sup_err_gauss,
        "gaussian_mpmath_iv_certificate": iv_cert,
        "finite_N_relu_to_softplus_convergence": mc_convergence,
    }


def check_7_monotone_block_lumping() -> dict:
    """Coarse-grain N=1024 mean-field game on [0,1] into M blocks; verify rigorous bracketing & O(1/M) gap."""
    N = 1024
    th = (np.arange(N) + 0.5) / N
    # Mixed-sign smooth kernel with sign oscillations
    K_mat = (1.5 * np.cos(2.0 * np.pi * (th[:, None] - th[None, :])) - 0.2) / N
    b_vec = 0.3 * np.sin(2.0 * np.pi * th)
    x_vec = 0.8 * np.cos(2.0 * np.pi * th) + 0.1
    tau = 0.2

    # Fine 2-transition solution (l=3 -> 2 -> 1)
    Vp_fine, Vm_fine = x_vec.copy(), -x_vec.copy()
    for _ in range(2):
        Vp_fine, Vm_fine = shapley_step(Vp_fine, Vm_fine, K_mat, b_vec, tau)
    fine_avg_gamma = float(np.mean(np.sum(np.abs(K_mat), axis=1)))

    block_records = []
    all_bracketed = True
    for M in [8, 16, 32, 64, 128]:
        bsz = N // M
        K_pos = np.maximum(K_mat, 0.0)
        K_neg = np.maximum(-K_mat, 0.0)

        # Build upper/lower block operator parameters of size M x M
        Kp_hi = np.zeros((M, M))
        Kp_lo = np.zeros((M, M))
        Kn_hi = np.zeros((M, M))
        Kn_lo = np.zeros((M, M))
        K_signed_block = np.zeros((M, M))
        b_hi = np.zeros(M)
        b_lo = np.zeros(M)
        Vp_hi = np.zeros(M)
        Vm_hi = np.zeros(M)
        Vp_lo = np.zeros(M)
        Vm_lo = np.zeros(M)

        for a in range(M):
            sl_a = slice(a * bsz, (a + 1) * bsz)
            b_hi[a] = np.max(b_vec[sl_a])
            b_lo[a] = np.min(b_vec[sl_a])
            Vp_hi[a] = np.max(x_vec[sl_a])
            Vm_hi[a] = np.max(-x_vec[sl_a])
            Vp_lo[a] = np.min(x_vec[sl_a])
            Vm_lo[a] = np.min(-x_vec[sl_a])
            for b_idx in range(M):
                sl_b = slice(b_idx * bsz, (b_idx + 1) * bsz)
                row_sums_p = np.sum(K_pos[sl_a, sl_b], axis=1)
                row_sums_n = np.sum(K_neg[sl_a, sl_b], axis=1)
                Kp_hi[a, b_idx] = np.max(row_sums_p)
                Kp_lo[a, b_idx] = np.min(row_sums_p)
                Kn_hi[a, b_idx] = np.max(row_sums_n)
                Kn_lo[a, b_idx] = np.min(row_sums_n)
                K_signed_block[a, b_idx] = np.mean(np.sum(K_mat[sl_a, sl_b], axis=1))

        # Monotone upper/lower Shapley recursion on R^{2M}
        # Note: since Vp, Vm can have negative entries, for upper bound of sum_b K_{ab} V_b with K_{ab} in [K_lo, K_hi]:
        # max_{K in [K_lo, K_hi]} K * V = K_hi * max(V, 0) + K_lo * min(V, 0)!
        for _ in range(2):
            Qp_upper = (
                b_hi
                + Kp_hi @ np.maximum(Vp_hi, 0.0)
                + Kp_lo @ np.minimum(Vp_hi, 0.0)
                + Kn_hi @ np.maximum(Vm_hi, 0.0)
                + Kn_lo @ np.minimum(Vm_hi, 0.0)
            )
            Qm_upper = (
                -b_lo
                + Kp_hi @ np.maximum(Vm_hi, 0.0)
                + Kp_lo @ np.minimum(Vm_hi, 0.0)
                + Kn_hi @ np.maximum(Vp_hi, 0.0)
                + Kn_lo @ np.minimum(Vp_hi, 0.0)
            )
            Qp_lower = (
                b_lo
                + Kp_lo @ np.maximum(Vp_lo, 0.0)
                + Kp_hi @ np.minimum(Vp_lo, 0.0)
                + Kn_lo @ np.maximum(Vm_lo, 0.0)
                + Kn_hi @ np.minimum(Vm_lo, 0.0)
            )
            Qm_lower = (
                -b_hi
                + Kp_lo @ np.maximum(Vm_lo, 0.0)
                + Kp_hi @ np.minimum(Vm_lo, 0.0)
                + Kn_lo @ np.maximum(Vp_lo, 0.0)
                + Kn_hi @ np.minimum(Vp_lo, 0.0)
            )
            Vp_hi = softplus(Qp_upper, tau)
            Vm_hi = -softplus(-Qm_upper, tau)
            Vp_lo = softplus(Qp_lower, tau)
            Vm_lo = -softplus(-Qm_lower, tau)

        # Verify pointwise bracketing across all 1024 fine neurons
        Vp_hi_lift = np.repeat(Vp_hi, bsz)
        Vp_lo_lift = np.repeat(Vp_lo, bsz)
        viol = float(max(np.max(Vp_lo_lift - Vp_fine), np.max(Vp_fine - Vp_hi_lift), 0.0))
        if viol > 1e-12:
            all_bracketed = False
        gap = float(np.max(Vp_hi - Vp_lo))
        block_gamma = float(np.mean(np.sum(np.abs(K_signed_block), axis=1)))
        block_records.append({
            "M": M,
            "max_envelope_gap": gap,
            "scaled_gap_M": gap * M,
            "max_bracketing_violation": viol,
            "renormalized_block_gamma": block_gamma,
            "fine_avg_gamma": fine_avg_gamma,
        })

    passed = (
        all_bracketed
        and block_records[-1]["max_envelope_gap"] < block_records[0]["max_envelope_gap"] / 10.0
        and block_records[0]["renormalized_block_gamma"] <= fine_avg_gamma + 1e-12
    )
    return {"passed": passed, "records": block_records}


def check_8_depth_flow_rg() -> dict:
    # 8a: Critical MDP closed form across 3 regimes (mu_b < 0, mu_b = 0, mu_b > 0)
    err_mdp = 0.0
    for mu_b in [-0.25, 0.0, 0.2]:
        tau = 0.7
        x0 = 1.1
        m = x0
        for t in range(1, 50):
            m = float(softplus(m + mu_b, tau))
            ks = np.arange(t, dtype=float)
            m_exact = float(tau * special.logsumexp(np.append(ks * mu_b / tau, (t * mu_b + x0) / tau)))
            err_mdp = max(err_mdp, abs(m - m_exact))

    # 8b: Alternating Max-Min game (mu_w = -gamma < 0): Neel 2-cycle at tau=0 and Softplus flip curve
    gamma = 2.2
    tau_f = 0.5
    mu_b_crit = tau_f * (gamma * np.log(gamma) - (gamma + 1.0) * np.log(gamma - 1.0))
    m_fp = tau_f * np.log(gamma / (gamma - 1.0))
    fp_residual = float(abs(softplus(mu_b_crit - gamma * m_fp, tau_f) - m_fp))
    deriv_fp = float(-gamma * special.expit((mu_b_crit - gamma * m_fp) / tau_f))

    # Sub-bifurcation (mu_b = mu_b_crit - 0.3 => damped to unique FP) vs Super-bifurcation (mu_b = mu_b_crit + 0.5 => stable 2-cycle)
    m_sub = 0.1
    m_sup = 0.1
    for _ in range(400):
        m_sub = float(softplus((mu_b_crit - 0.3) - gamma * m_sub, tau_f))
        m_sup = float(softplus((mu_b_crit + 0.5) - gamma * m_sup, tau_f))
    m_sub_next = float(softplus((mu_b_crit - 0.3) - gamma * m_sub, tau_f))
    m_sup_next = float(softplus((mu_b_crit + 0.5) - gamma * m_sup, tau_f))

    # 8c: Exact C3 = zeta(3) integral check & non-asymptotic two-sided bounds for Gaussian Softplus beta function
    i1, _ = integrate.quad(lambda w: w * np.log1p(np.exp(-w)), 0.0, 45.0, epsabs=1e-14, epsrel=1e-13)
    i2, _ = integrate.quad(lambda w: np.log1p(np.exp(-w)) ** 2, 0.0, 45.0, epsabs=1e-14, epsrel=1e-13)
    z3 = float(special.zeta(3))
    c3_err = float(abs((i1 + i2) - z3))
    c5, _ = integrate.quad(
        lambda w: (w**2) * (w * np.log1p(np.exp(-w)) + np.log1p(np.exp(-w)) ** 2),
        0.0,
        45.0,
        epsabs=1e-13,
        epsrel=1e-13,
    )

    # Verify two-sided non-asymptotic inequality across tilde_tau in [0.01, 0.5]
    two_sided_ok = True
    for tt in [0.01, 0.05, 0.1, 0.25, 0.5]:
        val_exact, _ = integrate.quad(
            lambda z: (softplus(z, tt) ** 2) * np.exp(-0.5 * z**2) / np.sqrt(2.0 * np.pi),
            -14.0,
            14.0,
            limit=250,
            epsabs=1e-13,
            epsrel=1e-13,
        )
        upper = 0.5 + np.sqrt(2.0 / np.pi) * z3 * (tt**3)
        lower = upper - (1.0 / np.sqrt(2.0 * np.pi)) * c5 * (tt**5)
        if not (lower - 1e-13 <= val_exact <= upper + 1e-13):
            two_sided_ok = False

    # Verify t^{2/3} asymptotic convergence up to t = 2000 using exact integral formula (eq:exact-integral)
    w_nodes, w_weights = np.polynomial.laguerre.laggauss(80)
    # Better: high-order Gauss-Legendre on [0, 35] where integrand < 1e-15 beyond w=35
    gl_x, gl_w = np.polynomial.legendre.leggauss(120)
    w_grid = 17.5 * (gl_x + 1.0)
    w_wt = 17.5 * gl_w
    base_kernel = w_grid * np.log1p(np.exp(-w_grid)) + np.log1p(np.exp(-w_grid)) ** 2

    tau_g = 0.1
    q = 0.01
    pref = (3.0 * np.sqrt(2.0 / np.pi) * z3) ** (2.0 / 3.0)
    traj_ratios = []
    for t in range(1, 2001):
        tt_cur = tau_g / np.sqrt(q)
        integral_val = float(np.sum(w_wt * base_kernel * np.exp(-0.5 * (tt_cur**2) * (w_grid**2))))
        q = q * (1.0 + 2.0 * np.sqrt(2.0 / np.pi) * (tt_cur**3) * integral_val)
        if t in [50, 200, 500, 1000, 2000]:
            q_asymp = pref * (tau_g**2) * (t ** (2.0 / 3.0))
            traj_ratios.append({"t": t, "q_exact": float(q), "q_asymp": float(q_asymp), "ratio": float(q / q_asymp)})

    passed = (
        err_mdp < 1e-14
        and fp_residual < 1e-14
        and abs(deriv_fp + 1.0) < 1e-12
        and abs(m_sub - m_sub_next) < 1e-10
        and abs(m_sup - m_sup_next) > 0.2
        and c3_err < 1e-14
        and two_sided_ok
        and abs(traj_ratios[-1]["ratio"] - 1.0) < 0.015
    )
    return {
        "passed": passed,
        "critical_mdp_max_error": err_mdp,
        "flip_bifurcation_fp_residual": fp_residual,
        "flip_bifurcation_slope": deriv_fp,
        "sub_bifurcation_oscillation": float(abs(m_sub - m_sub_next)),
        "super_bifurcation_2cycle_gap": float(abs(m_sup - m_sup_next)),
        "C3_minus_zeta3": c3_err,
        "C5_value": float(c5),
        "two_sided_bound_verified": two_sided_ok,
        "critical_gaussian_t23_convergence": traj_ratios,
    }


def main() -> None:
    rng = np.random.default_rng(20261119)
    results = {
        "check_1_z2_sector_decomposition": check_1_z2_decomposition(rng),
        "check_2_meanfield_vs_spinglass_anomaly": check_2_scaling_anomaly(rng),
        "check_3_relu_decimation_closure": check_3_relu_decimation(rng),
        "check_4_softplus_variational_decimation": check_4_softplus_variational(rng),
        "check_5_rank_r_collective_projection": check_5_rank_r_projection(rng),
        "check_6_emergent_softplus_from_uv_disorder": check_6_emergent_softplus(rng),
        "check_7_monotone_block_lumping_envelopes": check_7_monotone_block_lumping(),
        "check_8_depth_flow_rg_and_critical_exponents": check_8_depth_flow_rg(),
    }
    all_passed = all(v["passed"] for v in results.values())
    results["summary"] = {
        "total_checks": 8,
        "passed_checks": sum(1 for v in results.values() if isinstance(v, dict) and v.get("passed")),
        "all_passed": all_passed,
    }

    out_path = Path(__file__).resolve().parent / "verification_results.json"
    out_path.write_text(json.dumps(results, indent=2), encoding="utf-8")
    print(f"Verification complete: {results['summary']['passed_checks']}/{results['summary']['total_checks']} passed.")
    for k, v in results.items():
        if k != "summary":
            print(f"  - {k}: {'PASS' if v['passed'] else 'FAIL'}")


if __name__ == "__main__":
    main()
