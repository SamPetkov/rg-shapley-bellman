import RGShapleyBellman.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.NormNum

/-!
# Homogeneous Mean-Field Depth RG: Cooperative MDP vs. Frustrated Max–Min Games

Formalizes Theorem 5.2 (`thm:homog-rg`) of *Renormalization Group and Mean-Field
Scaling for the ReLU and Softplus Shapley–Bellman Equations*:
- Part (i) — Critical cooperative MDP (`μ_w = 1, τ > 0`): exact closed-form
  trajectory (Eq. (5.1)) and all three large-depth limits (`μ_b < 0`, `μ_b = 0`
  with explicit `O(t⁻¹)` error bound, and `μ_b > 0`).
- Part (ii) at `τ = 0` — Frustrated alternating Max–Min ReLU game (`μ_w = -γ < 0`):
  extinction for `μ_b ≤ 0`, unique fixed point `m* = μ_b / (1 + γ)`, global
  contraction for `0 < γ < 1`, period-2 orbits on `[0, μ_b]` at `γ = 1`, and
  finite-time capture into the exact Néel 2-cycle `(0, μ_b)` for every `m₀ ≠ m*`
  when `γ > 1`.
- Part (ii) at `τ > 0` — Frustrated alternating Max–Min Softplus game:
  existence and uniqueness of the positive fixed point `m*`, global asymptotic
  stability for all `0 < γ ≤ 1` and `μ_b ∈ ℝ`, exact flip-bifurcation curve
  `μ_{b,c}(γ, τ)` and `m*_c` (Eq. (5.2)), exact stability threshold iff,
  existence of a nontrivial 2-cycle in the supercritical regime `μ_b > μ_{b,c}`,
  and the exact negative Schwarzian derivative identity
  `S f_τ(m) = -(γ² / (2τ²))(1 - σ(z)²) < 0`.
-/

namespace RGShapleyBellman

open scoped BigOperators
open Filter Topology

/-! ### Theorem 5.2(i): Critical cooperative MDP (`μ_w = 1, τ > 0`) -/

/-- Homogeneous critical cooperative MDP iteration `m_{t+1} = φ_τ(m_t + μ_b)`. -/
noncomputable def mdpIter (τ μb x : ℝ) : ℕ → ℝ
  | 0 => x
  | t + 1 => phi τ (mdpIter τ μb x t + μb)

/-- **Theorem 5.2(i), exact closed-form trajectory (Eq. (5.1)):**
`m_t = τ log(∑_{k=0}^{t-1} e^{k μ_b / τ} + e^{(t μ_b + x) / τ})` for all `t ≥ 0`. -/
theorem critical_mdp_closed_form {τ : ℝ} (hτ : 0 < τ) (μb x : ℝ) (t : ℕ) :
    mdpIter τ μb x t =
      τ * Real.log ((∑ k ∈ Finset.range t, Real.exp ((k : ℝ) * μb / τ)) +
        Real.exp (((t : ℝ) * μb + x) / τ)) := by
  have hτne : τ ≠ 0 := ne_of_gt hτ
  have hexp_eq : ∀ n : ℕ,
      Real.exp (mdpIter τ μb x n / τ) =
        (∑ k ∈ Finset.range n, Real.exp ((k : ℝ) * μb / τ)) +
          Real.exp (((n : ℝ) * μb + x) / τ) := by
    intro n
    induction n with
    | zero =>
      simp [mdpIter]
    | succ n ih =>
      dsimp only [mdpIter]
      rw [phi_pos hτ]
      have harg : τ * Real.log (1 + Real.exp ((mdpIter τ μb x n + μb) / τ)) / τ =
          Real.log (1 + Real.exp ((mdpIter τ μb x n + μb) / τ)) := by
        field_simp
      rw [harg, Real.exp_log (by positivity : 0 < 1 + Real.exp _)]
      have hsplit : (mdpIter τ μb x n + μb) / τ = μb / τ + mdpIter τ μb x n / τ := by ring
      rw [hsplit, Real.exp_add, ih, mul_add]
      have hterm1 : Real.exp (μb / τ) * ∑ k ∈ Finset.range n, Real.exp ((k : ℝ) * μb / τ) =
          ∑ k ∈ Finset.range n, Real.exp (((k + 1 : ℕ) : ℝ) * μb / τ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro k _
        rw [← Real.exp_add]
        congr 1; push_cast; ring
      have hterm2 : Real.exp (μb / τ) * Real.exp (((n : ℝ) * μb + x) / τ) =
          Real.exp ((((n + 1 : ℕ) : ℝ) * μb + x) / τ) := by
        rw [← Real.exp_add]
        congr 1; push_cast; ring
      rw [hterm1, hterm2, Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, zero_div, Real.exp_zero]
      ring
  have hpos : 0 < (∑ k ∈ Finset.range t, Real.exp ((k : ℝ) * μb / τ)) +
      Real.exp (((t : ℝ) * μb + x) / τ) := by
    have hs : 0 ≤ ∑ k ∈ Finset.range t, Real.exp ((k : ℝ) * μb / τ) :=
      Finset.sum_nonneg fun k _ => le_of_lt (Real.exp_pos _)
    linarith [Real.exp_pos (((t : ℝ) * μb + x) / τ)]
  have hlog := congr_arg Real.log (hexp_eq t)
  rw [Real.log_exp] at hlog
  exact ((div_eq_iff hτne).mp hlog).trans (mul_comm _ _)

/-- **Theorem 5.2(i), subcritical bias limit (`μ_b < 0`):**
`m_t → -τ log(1 - e^{μ_b / τ})` as `t → ∞`. -/
theorem critical_mdp_limit_neg {τ μb : ℝ} (hτ : 0 < τ) (hμ : μb < 0) (x : ℝ) :
    Tendsto (mdpIter τ μb x) atTop (𝓝 (-τ * Real.log (1 - Real.exp (μb / τ)))) := by
  set β := Real.exp (μb / τ)
  have hβ0 : 0 < β := Real.exp_pos _
  have hβ1 : β < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos hμ hτ)
  have hβne : β ≠ 1 := ne_of_lt hβ1
  have hpow : Tendsto (fun t : ℕ => β ^ t) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hβ0) hβ1
  have hsum_eq : ∀ t : ℕ,
      (∑ k ∈ Finset.range t, Real.exp ((k : ℝ) * μb / τ)) +
        Real.exp (((t : ℝ) * μb + x) / τ) =
      (1 - β ^ t) / (1 - β) + β ^ t * Real.exp (x / τ) := by
    intro t
    have h1 : ∑ k ∈ Finset.range t, Real.exp ((k : ℝ) * μb / τ) = ∑ k ∈ Finset.range t, β ^ k := by
      apply Finset.sum_congr rfl; intro k _
      dsimp only [β]
      rw [← Real.exp_nat_mul]
      congr 1; ring
    have h2 : Real.exp (((t : ℝ) * μb + x) / τ) = β ^ t * Real.exp (x / τ) := by
      dsimp only [β]
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; ring
    rw [h1, h2, geom_sum_eq hβne t]
    have hne : 1 - β ≠ 0 := by linarith
    have hne' : β - 1 ≠ 0 := by linarith
    have hfrac : (β ^ t - 1) / (β - 1) = (1 - β ^ t) / (1 - β) := by
      field_simp; ring
    rw [hfrac]
  have hinner : Tendsto (fun t : ℕ => (1 - β ^ t) / (1 - β) + β ^ t * Real.exp (x / τ))
      atTop (𝓝 ((1 - β)⁻¹)) := by
    have h1 : Tendsto (fun t : ℕ => (1 - β ^ t) / (1 - β)) atTop (𝓝 ((1 - 0) / (1 - β))) :=
      (tendsto_const_nhds.sub hpow).div_const (1 - β)
    have h2 : Tendsto (fun t : ℕ => β ^ t * Real.exp (x / τ)) atTop (𝓝 (0 * Real.exp (x / τ))) :=
      hpow.mul_const _
    simpa [one_div] using h1.add h2
  have hlog : Tendsto (fun t : ℕ => τ * Real.log ((1 - β ^ t) / (1 - β) + β ^ t * Real.exp (x / τ)))
      atTop (𝓝 (τ * Real.log ((1 - β)⁻¹))) := by
    have hpos : (1 - β)⁻¹ ≠ 0 := inv_ne_zero (by linarith)
    exact ((Real.continuousAt_log hpos).tendsto.comp hinner).const_mul τ
  have hlim_eq : τ * Real.log ((1 - β)⁻¹) = -τ * Real.log (1 - β) := by
    rw [Real.log_inv]; ring
  rw [hlim_eq] at hlog
  refine hlog.congr fun t => ?_
  rw [critical_mdp_closed_form hτ μb x t, hsum_eq t]

/-- **Theorem 5.2(i), zero-bias logarithmic growth (`μ_b = 0`):**
`m_t = τ log(t + e^{x/τ})` and for all `t ≥ 1`,
`0 < m_t - τ log t ≤ τ e^{x/τ} / t` (explicit `O(t⁻¹)` bound). -/
theorem critical_mdp_zero_exact_and_bound {τ : ℝ} (hτ : 0 < τ) (x : ℝ) :
    (∀ t : ℕ, mdpIter τ 0 x t = τ * Real.log ((t : ℝ) + Real.exp (x / τ))) ∧
    (∀ t : ℕ, 1 ≤ t →
      0 < mdpIter τ 0 x t - τ * Real.log (t : ℝ) ∧
      mdpIter τ 0 x t - τ * Real.log (t : ℝ) ≤ τ * Real.exp (x / τ) / (t : ℝ)) := by
  have hexact : ∀ t : ℕ, mdpIter τ 0 x t = τ * Real.log ((t : ℝ) + Real.exp (x / τ)) := by
    intro t
    rw [critical_mdp_closed_form hτ 0 x t]
    simp
  refine ⟨hexact, ?_⟩
  intro t ht
  rw [hexact t]
  have htpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one ht)
  have hexp_pos : 0 < Real.exp (x / τ) := Real.exp_pos _
  have hdiv : ((t : ℝ) + Real.exp (x / τ)) / (t : ℝ) = 1 + Real.exp (x / τ) / (t : ℝ) := by
    field_simp [ne_of_gt htpos]
  have hdiff : τ * Real.log ((t : ℝ) + Real.exp (x / τ)) - τ * Real.log (t : ℝ) =
      τ * Real.log (1 + Real.exp (x / τ) / (t : ℝ)) := by
    rw [← mul_sub, ← Real.log_div (by positivity) (ne_of_gt htpos), hdiv]
  rw [hdiff]
  constructor
  · exact mul_pos hτ (Real.log_pos (by have : 0 < Real.exp (x / τ) / (t : ℝ) := div_pos hexp_pos htpos; linarith))
  · have hlog : Real.log (1 + Real.exp (x / τ) / (t : ℝ)) ≤ Real.exp (x / τ) / (t : ℝ) := by
      have hpos : 0 < 1 + Real.exp (x / τ) / (t : ℝ) := by positivity
      linarith [Real.log_le_sub_one_of_pos hpos]
    calc τ * Real.log (1 + Real.exp (x / τ) / (t : ℝ))
        ≤ τ * (Real.exp (x / τ) / (t : ℝ)) := mul_le_mul_of_nonneg_left hlog (le_of_lt hτ)
      _ = τ * Real.exp (x / τ) / (t : ℝ) := by ring

/-- **Theorem 5.2(i), supercritical bias limit (`μ_b > 0`):**
`m_t - μ_b t → τ log((e^{μ_b/τ} - 1)⁻¹ + e^{x/τ})` as `t → ∞`. -/
theorem critical_mdp_limit_pos {τ μb : ℝ} (hτ : 0 < τ) (hμ : 0 < μb) (x : ℝ) :
    Tendsto (fun t : ℕ => mdpIter τ μb x t - μb * (t : ℝ)) atTop
      (𝓝 (τ * Real.log ((Real.exp (μb / τ) - 1)⁻¹ + Real.exp (x / τ)))) := by
  set β := Real.exp (μb / τ)
  have hβ1 : 1 < β := Real.one_lt_exp_iff.mpr (div_pos hμ hτ)
  have hβ0 : 0 < β := by linarith
  have hβne : β ≠ 1 := ne_of_gt hβ1
  have hinv_pow : Tendsto (fun t : ℕ => (β⁻¹) ^ t) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (le_of_lt hβ0)) (inv_lt_one_of_one_lt₀ hβ1)
  have hrew : ∀ t : ℕ, mdpIter τ μb x t - μb * (t : ℝ) =
      τ * Real.log ((1 - (β⁻¹) ^ t) / (β - 1) + Real.exp (x / τ)) := by
    intro t
    rw [critical_mdp_closed_form hτ μb x t]
    have hτne : τ ≠ 0 := ne_of_gt hτ
    have hβt_pos : 0 < β ^ t := pow_pos hβ0 t
    have hsum : (∑ k ∈ Finset.range t, Real.exp ((k : ℝ) * μb / τ)) +
          Real.exp (((t : ℝ) * μb + x) / τ) =
        β ^ t * ((1 - (β⁻¹) ^ t) / (β - 1) + Real.exp (x / τ)) := by
      have h1 : ∑ k ∈ Finset.range t, Real.exp ((k : ℝ) * μb / τ) = ∑ k ∈ Finset.range t, β ^ k := by
        apply Finset.sum_congr rfl; intro k _
        dsimp only [β]; rw [← Real.exp_nat_mul]; congr 1; ring
      have h2 : Real.exp (((t : ℝ) * μb + x) / τ) = β ^ t * Real.exp (x / τ) := by
        dsimp only [β]; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
      rw [h1, h2, geom_sum_eq hβne t, inv_pow]
      have hne1 : β - 1 ≠ 0 := by linarith
      have hne2 : β ^ t ≠ 0 := ne_of_gt hβt_pos
      field_simp
    have hinner_pos : 0 < (1 - (β⁻¹) ^ t) / (β - 1) + Real.exp (x / τ) := by
      have h1 : 0 ≤ 1 - (β⁻¹) ^ t := by
        have hle : (β⁻¹) ^ t ≤ 1 := pow_le_one₀ (inv_nonneg.mpr (le_of_lt hβ0))
          (le_of_lt (inv_lt_one_of_one_lt₀ hβ1))
        linarith
      have h2 : 0 ≤ (1 - (β⁻¹) ^ t) / (β - 1) := div_nonneg h1 (by linarith)
      linarith [Real.exp_pos (x / τ)]
    rw [hsum, Real.log_mul (ne_of_gt hβt_pos) (ne_of_gt hinner_pos), Real.log_pow]
    have hlogβ : Real.log β = μb / τ := Real.log_exp (μb / τ)
    rw [hlogβ]
    field_simp [hτne]
    ring
  have hinner : Tendsto (fun t : ℕ => (1 - (β⁻¹) ^ t) / (β - 1) + Real.exp (x / τ))
      atTop (𝓝 ((β - 1)⁻¹ + Real.exp (x / τ))) := by
    have h1 : Tendsto (fun t : ℕ => (1 - (β⁻¹) ^ t) / (β - 1)) atTop (𝓝 ((1 - 0) / (β - 1))) :=
      (tendsto_const_nhds.sub hinv_pow).div_const (β - 1)
    simpa [one_div] using h1.add tendsto_const_nhds
  have hpos_lim : (β - 1)⁻¹ + Real.exp (x / τ) ≠ 0 := by
    have h1 : 0 < (β - 1)⁻¹ := inv_pos.mpr (by linarith)
    linarith [Real.exp_pos (x / τ)]
  have hlog := ((Real.continuousAt_log hpos_lim).tendsto.comp hinner).const_mul τ
  exact hlog.congr fun t => (hrew t).symm

/-! ### Theorem 5.2(ii) at `τ = 0`: Frustrated alternating Max–Min ReLU game -/

/-- Alternating Max–Min ReLU map `f_0(m) = max(0, μ_b - γ m)` (`γ > 0`). -/
def altReLU (γ μb m : ℝ) : ℝ := max 0 (μb - γ * m)

/-- **Theorem 5.2(ii), `τ = 0`, nonpositive bias:** `m_t = 0` for all `t ≥ 2`. -/
theorem altReLU_nonpos_bias_vanish {γ μb : ℝ} (hγ : 0 < γ) (hμ : μb ≤ 0) (m0 : ℝ) :
    ∀ t : ℕ, 2 ≤ t → (altReLU γ μb)^[t] m0 = 0 := by
  have hzero_fix : altReLU γ μb 0 = 0 := by
    unfold altReLU; rw [mul_zero, sub_zero, max_eq_left hμ]
  have hm2 : (altReLU γ μb)^[2] m0 = 0 := by
    change altReLU γ μb (altReLU γ μb m0) = 0
    have hm1 : 0 ≤ altReLU γ μb m0 := le_max_left _ _
    unfold altReLU
    apply max_eq_left
    have : 0 ≤ γ * max 0 (μb - γ * m0) := mul_nonneg (le_of_lt hγ) hm1
    linarith
  intro t ht
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  clear ht
  induction k with
  | zero => exact hm2
  | succ k ih =>
    rw [show 2 + (k + 1) = (2 + k) + 1 by omega, Function.iterate_succ_apply', ih, hzero_fix]

/-- **Theorem 5.2(ii), `τ = 0`, unique fixed point for `μ_b > 0`:** `m* = μ_b / (1 + γ)`. -/
theorem altReLU_unique_fp {γ μb : ℝ} (hγ : 0 < γ) (hμ : 0 < μb) (m : ℝ) :
    altReLU γ μb m = m ↔ m = μb / (1 + γ) := by
  have h1γ : 0 < 1 + γ := by linarith
  constructor
  · intro h
    have hm0 : 0 ≤ m := by rw [← h]; exact le_max_left _ _
    unfold altReLU at h
    rcases le_total (μb - γ * m) 0 with hle | hge
    · rw [max_eq_left hle] at h
      subst h; linarith
    · rw [max_eq_right hge] at h
      have hne : 1 + γ ≠ 0 := ne_of_gt h1γ
      field_simp [hne]; linarith
  · rintro rfl
    unfold altReLU
    have hval : μb - γ * (μb / (1 + γ)) = μb / (1 + γ) := by
      have hne : 1 + γ ≠ 0 := ne_of_gt h1γ
      field_simp [hne]; ring
    rw [hval, max_eq_right (le_of_lt (div_pos hμ h1γ))]

/-- **Theorem 5.2(ii), `τ = 0`, global contraction for `0 < γ < 1`:**
`f_0^[t](m₀) → μ_b / (1 + γ)` for every `m₀ ∈ ℝ`. -/
theorem altReLU_contraction_limit {γ μb : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hμ : 0 < μb) (m0 : ℝ) :
    Tendsto (fun t : ℕ => (altReLU γ μb)^[t] m0) atTop (𝓝 (μb / (1 + γ))) := by
  set mStar := μb / (1 + γ)
  have hfix : altReLU γ μb mStar = mStar := (altReLU_unique_fp hγ0 hμ mStar).mpr rfl
  have hlip : ∀ x y : ℝ, |altReLU γ μb x - altReLU γ μb y| ≤ γ * |x - y| := by
    intro x y
    unfold altReLU
    calc |max 0 (μb - γ * x) - max 0 (μb - γ * y)|
        = |phi 0 (μb - γ * x) - phi 0 (μb - γ * y)| := by rw [phi_zero, phi_zero]
      _ ≤ |(μb - γ * x) - (μb - γ * y)| := phi_one_lipschitz (le_refl 0) _ _
      _ = |-(γ * (x - y))| := by congr 1; ring
      _ = γ * |x - y| := by rw [abs_neg, abs_mul, abs_of_pos hγ0]
  have hiter : ∀ t : ℕ, |(altReLU γ μb)^[t] m0 - mStar| ≤ γ ^ t * |m0 - mStar| := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Function.iterate_succ_apply', pow_succ']
      calc |altReLU γ μb ((altReLU γ μb)^[t] m0) - mStar|
          = |altReLU γ μb ((altReLU γ μb)^[t] m0) - altReLU γ μb mStar| := by rw [hfix]
        _ ≤ γ * |(altReLU γ μb)^[t] m0 - mStar| := hlip _ _
        _ ≤ γ * (γ ^ t * |m0 - mStar|) := mul_le_mul_of_nonneg_left ih (le_of_lt hγ0)
        _ = γ * γ ^ t * |m0 - mStar| := by ring
  have hdom : Tendsto (fun t : ℕ => γ ^ t * |m0 - mStar|) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hγ0) hγ1).mul_const |m0 - mStar|
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ hdom
  filter_upwards with t
  rw [Real.norm_eq_abs]
  exact hiter t

/-- **Theorem 5.2(ii), `τ = 0`, neutral period-2 orbits at `γ = 1`:**
Every `m ∈ [0, μ_b]` is a period-2 point of `f_0`. -/
theorem altReLU_gamma_one_period2 {μb m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ μb) :
    altReLU 1 μb (altReLU 1 μb m) = m := by
  unfold altReLU
  simp only [one_mul]
  rw [max_eq_right (by linarith : 0 ≤ μb - m), show μb - (μb - m) = m by ring,
      max_eq_right hm0]

/-- **Theorem 5.2(ii), `τ = 0`, exact Néel 2-cycle `(0, μ_b)` for `γ > 1`:** -/
theorem altReLU_neel_cycle {γ μb : ℝ} (hγ : 1 < γ) (hμ : 0 < μb) :
    altReLU γ μb 0 = μb ∧ altReLU γ μb μb = 0 := by
  unfold altReLU
  constructor
  · rw [mul_zero, sub_zero, max_eq_right (le_of_lt hμ)]
  · apply max_eq_left
    nlinarith

/-- **Theorem 5.2(ii), `τ = 0`, finite-time capture into the Néel 2-cycle (`γ > 1`):**
Every initial condition `m₀ ≠ μ_b / (1 + γ)` enters `(0, μ_b, 0, μ_b, …)` in finite time. -/
theorem altReLU_finite_time_neel_capture {γ μb : ℝ} (hγ : 1 < γ) (hμ : 0 < μb)
    (m0 : ℝ) (hne : m0 ≠ μb / (1 + γ)) :
    ∃ T : ℕ, ∀ k : ℕ,
      (altReLU γ μb)^[T + 2 * k] m0 = 0 ∧
      (altReLU γ μb)^[T + 2 * k + 1] m0 = μb := by
  have hγ0 : 0 < γ := by linarith
  have ⟨h0μ, hμ0⟩ := altReLU_neel_cycle hγ hμ
  suffices hhit : ∃ T : ℕ, (altReLU γ μb)^[T] m0 = 0 by
    obtain ⟨T, hT⟩ := hhit
    refine ⟨T, fun k => ?_⟩
    induction k with
    | zero =>
      refine ⟨by simpa using hT, ?_⟩
      rw [Nat.mul_zero, add_zero, Function.iterate_succ_apply', hT, h0μ]
    | succ k ih =>
      have h1 : (altReLU γ μb)^[T + 2 * (k + 1)] m0 = 0 := by
        rw [show T + 2 * (k + 1) = (T + 2 * k + 1) + 1 by omega,
            Function.iterate_succ_apply', ih.2, hμ0]
      have h2 : (altReLU γ μb)^[T + 2 * (k + 1) + 1] m0 = μb := by
        rw [Function.iterate_succ_apply', h1, h0μ]
      exact ⟨h1, h2⟩
  by_cases hge : μb / γ ≤ m0
  · refine ⟨1, ?_⟩
    change altReLU γ μb m0 = 0
    unfold altReLU
    apply max_eq_left
    have := mul_le_mul_of_nonneg_left hge (le_of_lt hγ0)
    have hmul : γ * (μb / γ) = μb := by field_simp [ne_of_gt hγ0]
    linarith
  · push Not at hge
    by_cases hle0 : m0 ≤ 0
    · refine ⟨2, ?_⟩
      change altReLU γ μb (altReLU γ μb m0) = 0
      have hm1 : altReLU γ μb m0 = μb - γ * m0 := by
        unfold altReLU
        apply max_eq_right
        have : γ * m0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hγ0) hle0
        linarith
      rw [hm1]
      unfold altReLU
      apply max_eq_left
      have h1 : γ * m0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hγ0) hle0
      have h2 : μb ≤ μb - γ * m0 := by linarith
      have h3 : γ * μb ≤ γ * (μb - γ * m0) := mul_le_mul_of_nonneg_left h2 (le_of_lt hγ0)
      nlinarith
    · push Not at hle0
      set mStar := μb / (1 + γ)
      have hfix : μb - γ * mStar = mStar := by
        have hne1 : 1 + γ ≠ 0 := by linarith
        dsimp only [mStar]; field_simp [hne1]; ring
      have hexit : ∃ t : ℕ, ¬ (0 < (altReLU γ μb)^[t] m0 ∧ (altReLU γ μb)^[t] m0 < μb / γ) := by
        by_contra hall
        push Not at hall
        have hdist : ∀ t : ℕ, |(altReLU γ μb)^[t] m0 - mStar| = γ ^ t * |m0 - mStar| := by
          intro t
          induction t with
          | zero => simp
          | succ t ih =>
            have ht := hall t
            have hstep : (altReLU γ μb)^[t + 1] m0 = μb - γ * (altReLU γ μb)^[t] m0 := by
              rw [Function.iterate_succ_apply']
              change max 0 (μb - γ * (altReLU γ μb)^[t] m0) = _
              apply max_eq_right
              have hlt := mul_lt_mul_of_pos_left ht.2 hγ0
              have hmul : γ * (μb / γ) = μb := by field_simp [ne_of_gt hγ0]
              linarith
            rw [hstep, pow_succ']
            have hsub : μb - γ * (altReLU γ μb)^[t] m0 - mStar =
                -(γ * ((altReLU γ μb)^[t] m0 - mStar)) := by linarith
            rw [hsub, abs_neg, abs_mul, abs_of_pos hγ0, ih]
            ring
        have hpos_d : 0 < |m0 - mStar| := abs_pos.mpr (sub_ne_zero.mpr hne)
        have hgrow : Tendsto (fun t : ℕ => γ ^ t * |m0 - mStar|) atTop atTop :=
          (tendsto_pow_atTop_atTop_of_one_lt hγ).atTop_mul_const hpos_d
        obtain ⟨t, ht⟩ := (Filter.tendsto_atTop.mp hgrow (μb / γ + mStar + 1)).exists
        have hb := hall t
        have hbd : |(altReLU γ μb)^[t] m0 - mStar| ≤ μb / γ + mStar := by
          have hmStar_pos : 0 < mStar := div_pos hμ (by linarith)
          rw [abs_le]
          constructor <;> linarith [hb.1, hb.2]
        rw [← hdist t] at ht
        linarith
      classical
      let T := Nat.find hexit
      have hT_spec : ¬ (0 < (altReLU γ μb)^[T] m0 ∧ (altReLU γ μb)^[T] m0 < μb / γ) :=
        Nat.find_spec hexit
      have hT_pos : 0 < T := by
        by_contra h0
        have hT0 : T = 0 := by omega
        rw [hT0] at hT_spec
        exact hT_spec ⟨hle0, hge⟩
      have hprev_in : 0 < (altReLU γ μb)^[T - 1] m0 ∧ (altReLU γ μb)^[T - 1] m0 < μb / γ := by
        by_contra hnot
        exact Nat.find_min hexit (Nat.sub_lt hT_pos Nat.zero_lt_one) hnot
      have hmT_pos : 0 < (altReLU γ μb)^[T] m0 := by
        have hsucc : T = (T - 1) + 1 := by omega
        rw [hsucc, Function.iterate_succ_apply']
        change 0 < max 0 (μb - γ * (altReLU γ μb)^[T - 1] m0)
        have hlt := mul_lt_mul_of_pos_left hprev_in.2 hγ0
        have hmul : γ * (μb / γ) = μb := by field_simp [ne_of_gt hγ0]
        rw [max_eq_right (by linarith)]
        linarith
      have hmT_ge : μb / γ ≤ (altReLU γ μb)^[T] m0 := by
        by_contra hlt
        push Not at hlt
        exact hT_spec ⟨hmT_pos, hlt⟩
      refine ⟨T + 1, ?_⟩
      rw [Function.iterate_succ_apply']
      change max 0 (μb - γ * (altReLU γ μb)^[T] m0) = 0
      apply max_eq_left
      have hle := mul_le_mul_of_nonneg_left hmT_ge (le_of_lt hγ0)
      have hmul : γ * (μb / γ) = μb := by field_simp [ne_of_gt hγ0]
      linarith

/-! ### Theorem 5.2(ii) at `τ > 0`: Frustrated Softplus game, flip curve, and Schwarzian -/

/-- Alternating Max–Min Softplus map `f_τ(m) = φ_τ(μ_b - γ m)`. -/
noncomputable def altSoftplus (γ μb τ m : ℝ) : ℝ := phi τ (μb - γ * m)

lemma altSoftplus_strictAnti {γ τ : ℝ} (hγ : 0 < γ) (hτ : 0 < τ) (μb : ℝ) :
    StrictAnti (altSoftplus γ μb τ) := by
  intro a b hab
  unfold altSoftplus
  exact phi_strictMono hτ (by nlinarith)

lemma altSoftplus_hasDerivAt {τ : ℝ} (hτ : 0 < τ) (γ μb m : ℝ) :
    HasDerivAt (altSoftplus γ μb τ) (-γ * sigmoid ((μb - γ * m) / τ)) m := by
  have hlin : HasDerivAt (fun x : ℝ => μb - γ * x) (-γ) m := by
    refine ((hasDerivAt_const m μb).sub ((hasDerivAt_id m).const_mul γ)).congr_deriv ?_
    ring
  have hcomp := (hasDerivAt_phi hτ (μb - γ * m)).comp m hlin
  refine hcomp.congr_deriv ?_
  ring

lemma altSoftplus_continuous {τ : ℝ} (hτ : 0 < τ) (γ μb : ℝ) :
    Continuous (altSoftplus γ μb τ) :=
  continuous_iff_continuousAt.mpr fun m => (altSoftplus_hasDerivAt hτ γ μb m).continuousAt

/-- **Theorem 5.2(ii), `τ > 0`, unique positive fixed point:**
For every `γ > 0`, `τ > 0`, and `μ_b ∈ ℝ`, `f_τ(m) = φ_τ(μ_b - γ m)` has a unique
fixed point `m* ∈ (0, ∞)`. -/
theorem altSoftplus_existsUnique_fp {γ τ : ℝ} (hγ : 0 < γ) (hτ : 0 < τ) (μb : ℝ) :
    ∃! mStar : ℝ, altSoftplus γ μb τ mStar = mStar ∧ 0 < mStar := by
  let g : ℝ → ℝ := fun m => m - altSoftplus γ μb τ m
  have hg_strictMono : StrictMono g := by
    intro a b hab
    dsimp only [g]
    have := altSoftplus_strictAnti hγ hτ μb hab
    linarith
  have hg_cont : Continuous g := continuous_id.sub (altSoftplus_continuous hτ γ μb)
  have hg0 : g 0 < 0 := by
    dsimp only [g, altSoftplus]
    rw [mul_zero, sub_zero, zero_sub]
    exact neg_lt_zero.mpr (phi_strictPos hτ μb)
  set M : ℝ := phi τ μb + 1
  have hM_pos : 0 < M := by linarith [phi_strictPos hτ μb]
  have hgM : 0 < g M := by
    dsimp only [g, altSoftplus]
    have hle : phi τ (μb - γ * M) ≤ phi τ μb :=
      phi_mono (le_of_lt hτ) (by nlinarith)
    dsimp only [M]
    linarith
  obtain ⟨mStar, hmStar_mem, hmStar_eq⟩ :=
    intermediate_value_Icc (le_of_lt hM_pos) hg_cont.continuousOn ⟨le_of_lt hg0, le_of_lt hgM⟩
  have hfix : altSoftplus γ μb τ mStar = mStar := by
    dsimp only [g] at hmStar_eq; linarith
  have hmStar_pos : 0 < mStar := by
    rw [← hfix]; exact phi_strictPos hτ _
  refine ⟨mStar, ⟨hfix, hmStar_pos⟩, ?_⟩
  rintro y ⟨hy_fix, _⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hg_strictMono hlt
    dsimp only [g] at this; linarith
  · have := hg_strictMono hgt
    dsimp only [g] at this; linarith

/-- **Theorem 5.2(ii), `τ > 0`, global asymptotic stability for `0 < γ ≤ 1`:**
For every `0 < γ ≤ 1`, `τ > 0`, `μ_b ∈ ℝ`, and `m₀ ∈ ℝ`, `f_τ^[t](m₀) → m*` as `t → ∞`. -/
theorem altSoftplus_global_stability_le_one {γ τ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hτ : 0 < τ) (μb mStar : ℝ) (hfix : altSoftplus γ μb τ mStar = mStar) (m0 : ℝ) :
    Tendsto (fun t : ℕ => (altSoftplus γ μb τ)^[t] m0) atTop (𝓝 mStar) := by
  let f := altSoftplus γ μb τ
  have hfix' : f mStar = mStar := hfix
  have hanti : StrictAnti f := altSoftplus_strictAnti hγ0 hτ μb
  have hcont : Continuous f := altSoftplus_continuous hτ γ μb
  have hstrict_contr : ∀ x : ℝ, x ≠ mStar → |f x - mStar| < |x - mStar| := by
    intro x hx
    have harg_ne : μb - γ * x ≠ μb - γ * mStar := by
      intro h; apply hx; nlinarith
    calc |f x - mStar| = |f x - f mStar| := by rw [hfix']
      _ = |phi τ (μb - γ * x) - phi τ (μb - γ * mStar)| := rfl
      _ < |(μb - γ * x) - (μb - γ * mStar)| := phi_strict_one_lipschitz hτ harg_ne
      _ = γ * |x - mStar| := by
          have : (μb - γ * x) - (μb - γ * mStar) = -(γ * (x - mStar)) := by ring
          rw [this, abs_neg, abs_mul, abs_of_pos hγ0]
      _ ≤ 1 * |x - mStar| := mul_le_mul_of_nonneg_right hγ1 (abs_nonneg _)
      _ = |x - mStar| := one_mul _
  have hcontr : ∀ x : ℝ, |f x - mStar| ≤ |x - mStar| := fun x => by
    by_cases hx : x = mStar
    · subst hx; simp [f, hfix]
    · exact le_of_lt (hstrict_contr x hx)
  let d : ℕ → ℝ := fun t => |f^[t] m0 - mStar|
  have hd_anti : Antitone d := by
    refine antitone_nat_of_succ_le fun t => ?_
    dsimp only [d]
    rw [Function.iterate_succ_apply']
    exact hcontr _
  have hd_bdd : BddBelow (Set.range d) := ⟨0, by rintro _ ⟨t, rfl⟩; exact abs_nonneg _⟩
  set dInf := ⨅ t : ℕ, d t
  have hd_lim : Tendsto d atTop (𝓝 dInf) := tendsto_atTop_ciInf hd_anti hd_bdd
  have hdInf_nonneg : 0 ≤ dInf := ge_of_tendsto' hd_lim fun t => abs_nonneg _
  suffices hdInf_zero : dInf = 0 by
    rw [hdInf_zero] at hd_lim
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [Real.norm_eq_abs, d] using hd_lim
  by_contra hne0
  have hdInf_pos : 0 < dInf := lt_of_le_of_ne hdInf_nonneg (Ne.symm hne0)
  have hge_of_shift : ∀ a : ℝ, mStar ≤ a →
      ∀ k : ℕ, mStar ≤ f^[2 * k] a ∧ f^[2 * k + 1] a ≤ mStar := by
    intro a ha k
    induction k with
    | zero =>
      refine ⟨ha, ?_⟩
      change f a ≤ mStar
      rw [← hfix]
      exact hanti.antitone ha
    | succ k ih =>
      have h1 : mStar ≤ f^[2 * (k + 1)] a := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Function.iterate_succ_apply', ← hfix]
        exact hanti.antitone ih.2
      have h2 : f^[2 * (k + 1) + 1] a ≤ mStar := by
        rw [Function.iterate_succ_apply', ← hfix]
        exact hanti.antitone h1
      exact ⟨h1, h2⟩
  have hstart : ∃ s : ℕ, mStar ≤ f^[s] m0 := by
    rcases le_total mStar m0 with h | h
    · exact ⟨0, h⟩
    · refine ⟨1, ?_⟩
      change mStar ≤ f m0
      rw [← hfix]
      exact hanti.antitone h
  obtain ⟨s, hs⟩ := hstart
  have heven_eq : ∀ k : ℕ, f^[s + 2 * k] m0 = mStar + d (s + 2 * k) := by
    intro k
    have hge : mStar ≤ f^[s + 2 * k] m0 := by
      rw [add_comm, Function.iterate_add_apply]
      exact (hge_of_shift (f^[s] m0) hs k).1
    dsimp only [d]
    rw [abs_of_nonneg (sub_nonneg.mpr hge)]
    ring
  have hodd_eq : ∀ k : ℕ, f^[s + 2 * k + 1] m0 = mStar - d (s + 2 * k + 1) := by
    intro k
    have hle : f^[s + 2 * k + 1] m0 ≤ mStar := by
      rw [show s + 2 * k + 1 = (2 * k + 1) + s by omega, Function.iterate_add_apply]
      exact (hge_of_shift (f^[s] m0) hs k).2
    dsimp only [d]
    rw [abs_of_nonpos (sub_nonpos.mpr hle)]
    ring
  have hsub_even : Tendsto (fun k : ℕ => s + 2 * k) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b; refine ⟨b, fun k hk => by omega⟩
  have hsub_odd : Tendsto (fun k : ℕ => s + 2 * k + 1) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b; refine ⟨b, fun k hk => by omega⟩
  have hlim_even : Tendsto (fun k : ℕ => f^[s + 2 * k] m0) atTop (𝓝 (mStar + dInf)) := by
    simp_rw [heven_eq]
    exact tendsto_const_nhds.add (hd_lim.comp hsub_even)
  have hlim_odd1 : Tendsto (fun k : ℕ => f^[s + 2 * k + 1] m0) atTop (𝓝 (mStar - dInf)) := by
    simp_rw [hodd_eq]
    exact tendsto_const_nhds.sub (hd_lim.comp hsub_odd)
  have hlim_odd2 : Tendsto (fun k : ℕ => f^[s + 2 * k + 1] m0) atTop (𝓝 (f (mStar + dInf))) := by
    have hcomp := (hcont.tendsto (mStar + dInf)).comp hlim_even
    refine hcomp.congr fun k => ?_
    exact (Function.iterate_succ_apply' f (s + 2 * k) m0).symm
  have hfeq : f (mStar + dInf) = mStar - dInf := tendsto_nhds_unique hlim_odd2 hlim_odd1
  have hlt := hstrict_contr (mStar + dInf) (by linarith)
  rw [hfeq] at hlt
  have h1 : |mStar - dInf - mStar| = dInf := by
    rw [show mStar - dInf - mStar = -dInf by ring, abs_neg, abs_of_pos hdInf_pos]
  have h2 : |mStar + dInf - mStar| = dInf := by
    rw [show mStar + dInf - mStar = dInf by ring, abs_of_pos hdInf_pos]
  linarith

/-- Critical flip-bifurcation bias `μ_{b,c}(γ, τ) = τ [γ log γ - (γ + 1) log(γ - 1)]` (Eq. (5.2)). -/
noncomputable def flipBias (γ τ : ℝ) : ℝ :=
  τ * (γ * Real.log γ - (γ + 1) * Real.log (γ - 1))

/-- Critical flip-bifurcation fixed point `m*_c = τ log(γ / (γ - 1))` (Eq. (5.2)). -/
noncomputable def flipFP (γ τ : ℝ) : ℝ :=
  τ * Real.log (γ / (γ - 1))

/-- **Theorem 5.2(ii), exact flip-bifurcation curve (Eq. (5.2)):**
At `μ_b = μ_{b,c}(γ, τ)` (`γ > 1, τ > 0`), `m*_c = τ log(γ/(γ-1)) > 0` is the exact
fixed point of `f_τ` and satisfies `f'_τ(m*_c) = -1`. -/
theorem altSoftplus_flip_exact {γ τ : ℝ} (hγ : 1 < γ) (hτ : 0 < τ) :
    0 < flipFP γ τ ∧
    altSoftplus γ (flipBias γ τ) τ (flipFP γ τ) = flipFP γ τ ∧
    deriv (altSoftplus γ (flipBias γ τ) τ) (flipFP γ τ) = -1 := by
  have hγ0 : 0 < γ := by linarith
  have hγ1 : 0 < γ - 1 := by linarith
  have hτne : τ ≠ 0 := ne_of_gt hτ
  have harg : (flipBias γ τ - γ * flipFP γ τ) / τ = -Real.log (γ - 1) := by
    unfold flipBias flipFP
    rw [Real.log_div (ne_of_gt hγ0) (ne_of_gt hγ1)]
    field_simp [hτne]
    ring
  have hfp_pos : 0 < flipFP γ τ := by
    unfold flipFP
    apply mul_pos hτ
    apply Real.log_pos
    rw [one_lt_div hγ1]
    linarith
  have hfix : altSoftplus γ (flipBias γ τ) τ (flipFP γ τ) = flipFP γ τ := by
    unfold altSoftplus
    rw [phi_pos hτ, harg, Real.exp_neg, Real.exp_log hγ1]
    unfold flipFP
    have h1 : 1 + (γ - 1)⁻¹ = γ / (γ - 1) := by
      field_simp [ne_of_gt hγ1]; ring
    rw [h1]
  have hderiv : deriv (altSoftplus γ (flipBias γ τ) τ) (flipFP γ τ) = -1 := by
    rw [(altSoftplus_hasDerivAt hτ γ (flipBias γ τ) (flipFP γ τ)).deriv, harg]
    unfold sigmoid
    rw [neg_neg, Real.exp_log hγ1]
    have h1 : 1 + (γ - 1) = γ := by ring
    rw [h1]
    field_simp [ne_of_gt hγ0]
  exact ⟨hfp_pos, hfix, hderiv⟩

/-- **Theorem 5.2(ii), exact linear stability threshold for `γ > 1, τ > 0`:**
At the unique fixed point `m*` of `f_τ`, the multiplier `f'_τ(m*)` satisfies:
`μ_b < μ_{b,c} ↔ -1 < f'_τ(m*)`, `μ_b = μ_{b,c} ↔ f'_τ(m*) = -1`,
and `μ_{b,c} < μ_b ↔ f'_τ(m*) < -1`. -/
theorem altSoftplus_stability_threshold {γ τ : ℝ} (hγ : 1 < γ) (hτ : 0 < τ)
    (μb mStar : ℝ) (hfix : altSoftplus γ μb τ mStar = mStar) :
    (deriv (altSoftplus γ μb τ) mStar < 0) ∧
    (μb < flipBias γ τ ↔ -1 < deriv (altSoftplus γ μb τ) mStar) ∧
    (μb = flipBias γ τ ↔ deriv (altSoftplus γ μb τ) mStar = -1) ∧
    (flipBias γ τ < μb ↔ deriv (altSoftplus γ μb τ) mStar < -1) := by
  have hγ0 : 0 < γ := by linarith
  have hγ1 : 0 < γ - 1 := by linarith
  have hτne : τ ≠ 0 := ne_of_gt hτ
  set zStar := (μb - γ * mStar) / τ
  set zCrit := -Real.log (γ - 1)
  have hderiv_eq : deriv (altSoftplus γ μb τ) mStar = -γ * sigmoid zStar :=
    (altSoftplus_hasDerivAt hτ γ μb mStar).deriv
  have hsig_crit : sigmoid zCrit = γ⁻¹ := by
    unfold sigmoid
    dsimp only [zCrit]
    rw [neg_neg, Real.exp_log hγ1, show 1 + (γ - 1) = γ by ring]
  let H : ℝ → ℝ := fun z => z + γ * Real.log (1 + Real.exp z)
  have hH_strictMono : StrictMono H := by
    intro a b hab
    dsimp only [H]
    have hlog : Real.log (1 + Real.exp a) < Real.log (1 + Real.exp b) :=
      Real.log_lt_log (by positivity) (by linarith [Real.exp_lt_exp.mpr hab])
    nlinarith
  have hH_zStar : H zStar = μb / τ := by
    have hm : mStar = τ * Real.log (1 + Real.exp zStar) := by
      have h := hfix.symm
      unfold altSoftplus at h
      rwa [phi_pos hτ] at h
    have hlog : Real.log (1 + Real.exp zStar) = mStar / τ := by
      rw [hm, mul_div_cancel_left₀ _ hτne]
    dsimp only [H]
    rw [hlog]
    dsimp only [zStar]
    ring
  have hH_zCrit : H zCrit = flipBias γ τ / τ := by
    dsimp only [H, zCrit, flipBias]
    rw [Real.exp_neg, Real.exp_log hγ1]
    have h1 : 1 + (γ - 1)⁻¹ = γ / (γ - 1) := by field_simp [ne_of_gt hγ1]; ring
    rw [h1, Real.log_div (ne_of_gt hγ0) (ne_of_gt hγ1)]
    field_simp [hτne]
    ring
  have hlt_iff : μb < flipBias γ τ ↔ zStar < zCrit := by
    rw [← div_lt_div_iff_of_pos_right hτ, ← hH_zStar, ← hH_zCrit, hH_strictMono.lt_iff_lt]
  have hgt_iff : flipBias γ τ < μb ↔ zCrit < zStar := by
    rw [← div_lt_div_iff_of_pos_right hτ, ← hH_zStar, ← hH_zCrit, hH_strictMono.lt_iff_lt]
  have heq_iff : μb = flipBias γ τ ↔ zStar = zCrit := by
    constructor
    · intro h
      have hdiv : H zStar = H zCrit := by rw [hH_zStar, hH_zCrit, h]
      exact hH_strictMono.injective hdiv
    · intro h
      have hdiv : μb / τ = flipBias γ τ / τ := by rw [← hH_zStar, ← hH_zCrit, h]
      field_simp [hτne] at hdiv
      exact hdiv
  have hsig_lt : -1 < -γ * sigmoid zStar ↔ zStar < zCrit := by
    have h1 : -1 < -γ * sigmoid zStar ↔ sigmoid zStar < sigmoid zCrit := by
      rw [hsig_crit]
      constructor
      · intro h
        have hmul : γ * sigmoid zStar < 1 := by linarith
        have := mul_lt_mul_of_pos_left hmul (inv_pos.mpr hγ0)
        rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hγ0), one_mul, mul_one] at this
        exact this
      · intro h
        have := mul_lt_mul_of_pos_left h hγ0
        rw [mul_inv_cancel₀ (ne_of_gt hγ0)] at this
        linarith
    rw [h1, sigmoid_strictMono.lt_iff_lt]
  have hsig_gt : -γ * sigmoid zStar < -1 ↔ zCrit < zStar := by
    have h1 : -γ * sigmoid zStar < -1 ↔ sigmoid zCrit < sigmoid zStar := by
      rw [hsig_crit]
      constructor
      · intro h
        have : 1 < γ * sigmoid zStar := by linarith
        have := mul_lt_mul_of_pos_left this (inv_pos.mpr hγ0)
        rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hγ0), one_mul, mul_one] at this
        exact this
      · intro h
        have := mul_lt_mul_of_pos_left h hγ0
        rw [mul_inv_cancel₀ (ne_of_gt hγ0)] at this
        linarith
    rw [h1, sigmoid_strictMono.lt_iff_lt]
  have hsig_eq : -γ * sigmoid zStar = -1 ↔ zStar = zCrit := by
    have h1 : -γ * sigmoid zStar = -1 ↔ sigmoid zStar = sigmoid zCrit := by
      rw [hsig_crit]
      constructor
      · intro h
        have : γ * sigmoid zStar = 1 := by linarith
        field_simp [ne_of_gt hγ0]
        linarith
      · intro h
        rw [h, neg_mul, mul_inv_cancel₀ (ne_of_gt hγ0)]
    rw [h1, sigmoid_strictMono.injective.eq_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hderiv_eq]
    have := mul_pos hγ0 (sigmoid_pos zStar)
    linarith
  · rw [hderiv_eq, hlt_iff, hsig_lt]
  · rw [hderiv_eq, heq_iff, hsig_eq]
  · rw [hderiv_eq, hgt_iff, hsig_gt]

/-- **Theorem 5.2(ii), supercritical 2-cycle existence (`μ_b > μ_{b,c}`):**
Beyond the flip-bifurcation threshold, `f_τ` admits a nontrivial period-2 orbit
`0 < m₁ < m* < f_τ(m₁)` with `f_τ(f_τ(m₁)) = m₁`. -/
theorem altSoftplus_exists_two_cycle_supercritical {γ τ μb mStar : ℝ}
    (hγ : 1 < γ) (hτ : 0 < τ) (hsuper : flipBias γ τ < μb)
    (hfix : altSoftplus γ μb τ mStar = mStar) :
    ∃ m₁ : ℝ, 0 < m₁ ∧ m₁ < mStar ∧ mStar < altSoftplus γ μb τ m₁ ∧
      altSoftplus γ μb τ (altSoftplus γ μb τ m₁) = m₁ := by
  let f := altSoftplus γ μb τ
  have hfix' : f mStar = mStar := hfix
  have hγ0 : 0 < γ := by linarith
  have hcont_f : Continuous f := altSoftplus_continuous hτ γ μb
  have hmStar_pos : 0 < mStar := by rw [← hfix]; exact phi_strictPos hτ _
  have hdf : HasDerivAt f (deriv f mStar) mStar := by
    have hd := altSoftplus_hasDerivAt hτ γ μb mStar
    rwa [← hd.deriv] at hd
  have hd_lt : deriv f mStar < -1 :=
    ((altSoftplus_stability_threshold hγ hτ μb mStar hfix).2.2.2).mp hsuper
  let g2 : ℝ → ℝ := fun m => f (f m) - m
  have hg2_cont : Continuous g2 := (hcont_f.comp hcont_f).sub continuous_id
  have hg2_zero : g2 mStar = 0 := by dsimp only [g2]; rw [hfix', hfix', sub_self]
  have hg2_at0 : 0 < g2 0 := by
    dsimp only [g2, f, altSoftplus]; rw [sub_zero]; exact phi_strictPos hτ _
  have hg2_deriv : HasDerivAt g2 ((deriv f mStar) ^ 2 - 1) mStar := by
    have hff : HasDerivAt (fun m => f (f m)) (deriv f mStar * deriv f mStar) mStar := by
      have houter : HasDerivAt f (deriv f mStar) (f mStar) := by rw [hfix']; exact hdf
      exact houter.comp mStar hdf
    refine (hff.sub (hasDerivAt_id mStar)).congr_deriv ?_
    ring
  have hslope_pos : 0 < (deriv f mStar) ^ 2 - 1 := by nlinarith
  have hlim_slope : Tendsto (fun m : ℝ => (g2 m - g2 mStar) / (m - mStar))
      (𝓝[≠] mStar) (𝓝 ((deriv f mStar) ^ 2 - 1)) := by
    have hs := hasDerivAt_iff_tendsto_slope.mp hg2_deriv
    refine hs.congr fun m => ?_
    exact slope_def_field g2 mStar m
  have hev_pos : ∀ᶠ m in 𝓝[≠] mStar, 0 < (g2 m - g2 mStar) / (m - mStar) :=
    hlim_slope.eventually (lt_mem_nhds hslope_pos)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_pos
  obtain ⟨δ, hδ_pos, hδ⟩ := hev_pos
  set mNeg : ℝ := mStar - min (δ / 2) (mStar / 2)
  have hmNeg_pos : 0 < mNeg := by
    dsimp only [mNeg]
    have : min (δ / 2) (mStar / 2) ≤ mStar / 2 := min_le_right _ _
    linarith
  have hmNeg_lt : mNeg < mStar := by
    dsimp only [mNeg]
    have : 0 < min (δ / 2) (mStar / 2) := lt_min (by linarith) (by linarith)
    linarith
  have hmNeg_dist : dist mNeg mStar < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hmNeg_lt)]
    dsimp only [mNeg]
    have : min (δ / 2) (mStar / 2) ≤ δ / 2 := min_le_left _ _
    linarith
  have hq_pos : 0 < (g2 mNeg - g2 mStar) / (mNeg - mStar) :=
    hδ hmNeg_dist (ne_of_lt hmNeg_lt)
  have hg2_mNeg_neg : g2 mNeg < 0 := by
    rw [hg2_zero, sub_zero] at hq_pos
    have hden : mNeg - mStar < 0 := sub_neg.mpr hmNeg_lt
    have hmul := mul_neg_of_pos_of_neg hq_pos hden
    have hne : mNeg - mStar ≠ 0 := ne_of_lt hden
    field_simp [hne] at hmul
    linarith
  obtain ⟨m₁, hm₁_mem, hm₁_neg_eq⟩ :=
    intermediate_value_Icc (le_of_lt hmNeg_pos) hg2_cont.neg.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (-g2 0) (-g2 mNeg) from
        ⟨by linarith [hg2_at0], by linarith [hg2_mNeg_neg]⟩)
  have hm₁_eq : g2 m₁ = 0 := by linarith [hm₁_neg_eq]
  have hm₁_fix2 : f (f m₁) = m₁ := by dsimp only [g2] at hm₁_eq; linarith
  have hm₁_pos : 0 < m₁ := by
    rcases eq_or_lt_of_le hm₁_mem.1 with h0 | hpos
    · exfalso; rw [← h0] at hm₁_eq; linarith [hg2_at0]
    · exact hpos
  have hm₁_lt : m₁ < mStar := lt_of_le_of_lt hm₁_mem.2 hmNeg_lt
  have hfm₁_gt : mStar < f m₁ := by
    rw [← hfix]
    exact altSoftplus_strictAnti hγ0 hτ μb hm₁_lt
  exact ⟨m₁, hm₁_pos, hm₁_lt, hfm₁_gt, hm₁_fix2⟩

/-- **Theorem 5.2(ii), exact negative Schwarzian derivative identity (proof of Thm. 5.2(ii)):**
`S f_τ(m) = f'''_τ(m)/f'_τ(m) - (3/2)(f''_τ(m)/f'_τ(m))² = -(γ² / (2τ²))(1 - σ(z)²) < 0`
for every `m ∈ ℝ`. -/
theorem altSoftplus_schwarzian_eq_and_neg {γ τ : ℝ} (hγ : 0 < γ) (hτ : 0 < τ) (μb m : ℝ) :
    let z : ℝ → ℝ := fun x => (μb - γ * x) / τ
    let f1 : ℝ → ℝ := fun x => -γ * sigmoid (z x)
    let f2 : ℝ → ℝ := fun x => (γ ^ 2 / τ) * sigmoid (z x) * (1 - sigmoid (z x))
    let f3 : ℝ → ℝ := fun x =>
      -(γ ^ 3 / τ ^ 2) * sigmoid (z x) * (1 - sigmoid (z x)) * (1 - 2 * sigmoid (z x))
    HasDerivAt (altSoftplus γ μb τ) (f1 m) m ∧
    HasDerivAt f1 (f2 m) m ∧
    HasDerivAt f2 (f3 m) m ∧
    f3 m / f1 m - (3 / 2 : ℝ) * (f2 m / f1 m) ^ 2 =
      -(γ ^ 2 / (2 * τ ^ 2)) * (1 - sigmoid (z m) ^ 2) ∧
    f3 m / f1 m - (3 / 2 : ℝ) * (f2 m / f1 m) ^ 2 < 0 := by
  intro z f1 f2 f3
  have hγne : γ ≠ 0 := ne_of_gt hγ
  have hτne : τ ≠ 0 := ne_of_gt hτ
  have hz_deriv : ∀ x : ℝ, HasDerivAt z (-γ / τ) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => μb - γ * y) (-γ) x := by
      refine ((hasDerivAt_const x μb).sub ((hasDerivAt_id x).const_mul γ)).congr_deriv ?_
      ring
    exact h1.div_const τ
  have hsig_deriv : ∀ x : ℝ,
      HasDerivAt (fun y => sigmoid (z y))
        ((-γ / τ) * (sigmoid (z x) * (1 - sigmoid (z x)))) x := by
    intro x
    refine ((hasDerivAt_sigmoid (z x)).comp x (hz_deriv x)).congr_deriv ?_
    ring
  have hf1 : HasDerivAt (altSoftplus γ μb τ) (f1 m) m := altSoftplus_hasDerivAt hτ γ μb m
  have hf2 : HasDerivAt f1 (f2 m) m := by
    refine ((hsig_deriv m).const_mul (-γ)).congr_deriv ?_
    dsimp only [f2]
    ring
  have hf3 : HasDerivAt f2 (f3 m) m := by
    have h1 : HasDerivAt (fun y => sigmoid (z y) * (1 - sigmoid (z y)))
        ((-γ / τ) * (sigmoid (z m) * (1 - sigmoid (z m))) * (1 - 2 * sigmoid (z m))) m := by
      have ha := hsig_deriv m
      have hb : HasDerivAt (fun y => 1 - sigmoid (z y))
          (-((-γ / τ) * (sigmoid (z m) * (1 - sigmoid (z m))))) m := by
        refine ((hasDerivAt_const m (1 : ℝ)).sub ha).congr_deriv ?_
        ring
      refine (ha.mul hb).congr_deriv ?_
      ring
    have h2 := h1.const_mul (γ ^ 2 / τ)
    have hf2_eq : f2 = fun y => (γ ^ 2 / τ) * (sigmoid (z y) * (1 - sigmoid (z y))) := by
      funext x; dsimp only [f2]; ring
    rw [hf2_eq]
    refine h2.congr_deriv ?_
    dsimp only [f3]
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ← inv_pow]
    ring
  have hσ_pos : 0 < sigmoid (z m) := sigmoid_pos _
  have hσ_lt1 : sigmoid (z m) < 1 := sigmoid_lt_one _
  have hschw : f3 m / f1 m - (3 / 2 : ℝ) * (f2 m / f1 m) ^ 2 =
      -(γ ^ 2 / (2 * τ ^ 2)) * (1 - sigmoid (z m) ^ 2) := by
    dsimp only [f1, f2, f3]
    have hσ_ne : sigmoid (z m) ≠ 0 := ne_of_gt hσ_pos
    field_simp [hγne, hτne, hσ_ne]
    ring
  have hneg : f3 m / f1 m - (3 / 2 : ℝ) * (f2 m / f1 m) ^ 2 < 0 := by
    rw [hschw]
    have h1 : 0 < γ ^ 2 / (2 * τ ^ 2) := by positivity
    have h2 : 0 < 1 - sigmoid (z m) ^ 2 := by nlinarith
    nlinarith
  exact ⟨hf1, hf2, hf3, hschw, hneg⟩

end RGShapleyBellman
