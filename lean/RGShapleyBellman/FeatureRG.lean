import RGShapleyBellman.Basic
import RGShapleyBellman.StageDecimation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.NormNum

/-!
# Feature-Space RG, Emergent Softplus Regularization, and Monotone Block Envelopes

Formalizes Section 4 of *Renormalization Group and Mean-Field Scaling for the ReLU
and Softplus Shapley–Bellman Equations*:
- Theorem 4.1 (`thm:low-rank`): exact finite-dimensional rank-`R` collective
  order-parameter projection (finite-width empirical and general measure-theoretic
  continuum forms, Eq. (4.2)) and multi-stage spectral UV truncation error bound
  (Eq. (4.3)).
- Theorem 4.2 (`thm:emergent-softplus`):
  (i) exact improper-integral identity `E[ReLU(u + ξ)] = φ_τ(u)` for
      `ξ ~ Logistic(0, τ)` (Eq. (4.4));
  (ii) analytic structure of the Gaussian smoothing `ψ_σ(u) = E[ReLU(u + ξ)]`:
      scale invariance, evenness of `ψ_1(z) - max(0, z)`, Mills' ratio lower/upper
      bounds, uniform tail bound `|ψ_1(z) - φ_κ(z)| ≤ max(φ(z)/z, κ e^{-z/κ})`,
      local cell enclosure on `[a, b]` (used by the interval-arithmetic certificate),
      exact temperature derivative `∂_κ φ_κ(z) = h₂(σ(z/κ)) ∈ [0, log 2]`, and the
      abstract minimax lower bound & minimiser localization bracket.
- Theorem 4.3 (`thm:block-envelopes`):
  (i) coarse-grained monotone upper/lower block-lumping envelopes (Eq. (4.6)),
      pointwise bracketing, and `O(ε)` Lipschitz envelope-gap bound;
  (ii) downward discount renormalization (Eq. (4.7)) in finite-partition form
      (with exact strict-inequality characterization under sign oscillations) and
      in general measure-theoretic integral form.
-/

namespace RGShapleyBellman

open scoped BigOperators Classical
open Filter Topology MeasureTheory

/-! ### Theorem 4.1: Exact low-rank collective projection and spectral UV truncation -/

/-- **Theorem 4.1(i), finite-width empirical form (Eq. (4.2)):**
When `W_{i,j} = N_{in}⁻¹ ∑_{r=1}^R u_r(i) v_r(j)`, the physical-slice Shapley–Bellman
update depends on `V^{l+1}_+` solely through the `R`-dimensional order parameter
`M_r = N_{in}⁻¹ ∑_j v_r(j) V^{l+1}_{j+}`, and the macroscopic order parameters obey
the exact closed finite-dimensional recursion of Eq. (4.2). -/
theorem lowRank_projection_finite {kOut kIn R Rprev : ℕ} (τ : ℝ)
    (u : Fin R → Fin kOut → ℝ) (v : Fin R → Fin kIn → ℝ)
    (vPrev : Fin Rprev → Fin kOut → ℝ)
    (b : Fin kOut → ℝ) (y : Fin kIn → ℝ) :
    let W : Fin kOut → Fin kIn → ℝ :=
      fun i j => (kIn : ℝ)⁻¹ * ∑ r : Fin R, u r i * v r j
    let M : Fin R → ℝ := fun r => (kIn : ℝ)⁻¹ * ∑ j : Fin kIn, v r j * y j
    (∀ i : Fin kOut,
      (shapleyOp τ W b (y, fun j => -y j)).1 i =
        phi τ (b i + ∑ r : Fin R, u r i * M r)) ∧
    (∀ q : Fin Rprev,
      (kOut : ℝ)⁻¹ * ∑ i : Fin kOut, vPrev q i * (shapleyOp τ W b (y, fun j => -y j)).1 i =
        (kOut : ℝ)⁻¹ * ∑ i : Fin kOut,
          vPrev q i * phi τ (b i + ∑ r : Fin R, u r i * M r)) := by
  intro W M
  have hpoint : ∀ i : Fin kOut,
      (shapleyOp τ W b (y, fun j => -y j)).1 i =
        phi τ (b i + ∑ r : Fin R, u r i * M r) := by
    intro i
    rw [(shapleyOp_antisymm τ W b y i).1]
    congr 2
    dsimp only [W, M]
    have h1 : ∑ j : Fin kIn, ((kIn : ℝ)⁻¹ * ∑ r : Fin R, u r i * v r j) * y j =
        ∑ j : Fin kIn, ∑ r : Fin R, (kIn : ℝ)⁻¹ * (u r i * (v r j * y j)) := by
      apply Finset.sum_congr rfl; intro j _
      rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro r _; ring
    rw [h1, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro r _
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _; ring
  refine ⟨hpoint, fun q => ?_⟩
  congr 1
  apply Finset.sum_congr rfl; intro i _
  rw [hpoint i]

/-- **Theorem 4.1(i), continuum measure-theoretic form (Eq. (4.2)):**
For any measure space `(Ω, μ)` and separable rank-`R` kernel
`K(θ, θ') = ∑_{r=1}^R u_r(θ) v_r(θ')`, the continuum integral operator factors
through `M_r = ∫ v_r(θ') V(θ') dμ(θ')`. -/
theorem lowRank_projection_continuum {Ω Ω' : Type*} [MeasurableSpace Ω']
    (μ : Measure Ω') {R : ℕ}
    (u : Fin R → Ω → ℝ) (v : Fin R → Ω' → ℝ) (V : Ω' → ℝ)
    (hint : ∀ r : Fin R, Integrable (fun θ' => v r θ' * V θ') μ) (θ : Ω) :
    ∫ θ', (∑ r : Fin R, u r θ * v r θ') * V θ' ∂μ =
      ∑ r : Fin R, u r θ * ∫ θ', v r θ' * V θ' ∂μ := by
  have heq : (fun θ' => (∑ r : Fin R, u r θ * v r θ') * V θ') =
      fun θ' => ∑ r : Fin R, u r θ * (v r θ' * V θ') := by
    funext θ'
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro r _; ring
  rw [heq]
  have hint' : ∀ r ∈ (Finset.univ : Finset (Fin R)),
      Integrable (fun θ' => u r θ * (v r θ' * V θ')) μ :=
    fun r _ => (hint r).const_mul (u r θ)
  rw [MeasureTheory.integral_finsetSum _ hint']
  apply Finset.sum_congr rfl; intro r _
  exact MeasureTheory.integral_const_mul (u r θ) (fun θ' => v r θ' * V θ')

/-- **Theorem 4.1(ii), single-stage spectral UV truncation step:**
Dropping the UV remainder `W_UV` at stage `l` incurs error bounded by
`γ^IR_l Δ_{l+1} + ε_l B_{l+1}`. -/
theorem uv_truncation_step_finite {kOut kIn : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (W_IR W_UV : Fin kOut → Fin kIn → ℝ) (b : Fin kOut → ℝ)
    (V Vtilde : Fin kIn → ℝ) (γIR ε Δnext Bnext : ℝ)
    (hΔ : 0 ≤ Δnext) (hB : 0 ≤ Bnext)
    (hγIR : ∀ i, rowDiscount W_IR i ≤ γIR)
    (hε : ∀ i, rowDiscount W_UV i ≤ ε)
    (hdiff : ∀ j, |V j - Vtilde j| ≤ Δnext)
    (hbound : ∀ j, |V j| ≤ Bnext) (i : Fin kOut) :
    |phi τ (b i + ∑ j : Fin kIn, (W_IR i j + W_UV i j) * V j) -
     phi τ (b i + ∑ j : Fin kIn, W_IR i j * Vtilde j)| ≤
      γIR * Δnext + ε * Bnext := by
  calc |phi τ (b i + ∑ j : Fin kIn, (W_IR i j + W_UV i j) * V j) -
        phi τ (b i + ∑ j : Fin kIn, W_IR i j * Vtilde j)|
      ≤ |(b i + ∑ j : Fin kIn, (W_IR i j + W_UV i j) * V j) -
         (b i + ∑ j : Fin kIn, W_IR i j * Vtilde j)| :=
        phi_one_lipschitz hτ _ _
    _ = |(∑ j : Fin kIn, W_IR i j * (V j - Vtilde j)) +
         (∑ j : Fin kIn, W_UV i j * V j)| := by
        congr 1
        rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro j _; ring
    _ ≤ |∑ j : Fin kIn, W_IR i j * (V j - Vtilde j)| +
        |∑ j : Fin kIn, W_UV i j * V j| := abs_add_le _ _
    _ ≤ (∑ j : Fin kIn, |W_IR i j * (V j - Vtilde j)|) +
        (∑ j : Fin kIn, |W_UV i j * V j|) :=
        add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
    _ ≤ (∑ j : Fin kIn, |W_IR i j| * Δnext) + (∑ j : Fin kIn, |W_UV i j| * Bnext) := by
        apply add_le_add
        · apply Finset.sum_le_sum; intro j _
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hdiff j) (abs_nonneg _)
        · apply Finset.sum_le_sum; intro j _
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hbound j) (abs_nonneg _)
    _ = rowDiscount W_IR i * Δnext + rowDiscount W_UV i * Bnext := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]; rfl
    _ ≤ γIR * Δnext + ε * Bnext :=
        add_le_add (mul_le_mul_of_nonneg_right (hγIR i) hΔ)
          (mul_le_mul_of_nonneg_right (hε i) hB)

/-- **Theorem 4.1(ii), multi-stage UV truncation product-sum unrolling (Eq. (4.3)):**
Unrolling `Δ_l ≤ γ_l Δ_{l+1} + ε_l B_{l+1}` from `Δ_L = 0` yields the exact product-sum
bound `Δ_l ≤ ∑_{k=0}^{L-l-1} (∏_{j=0}^{k-1} γ_{l+j}) ε_{l+k} B_{l+k+1}`. -/
theorem uv_truncation_unroll (L : ℕ) (Δ γ ε B : ℕ → ℝ)
    (hγ : ∀ q, 0 ≤ γ q) (hL : Δ L = 0)
    (hstep : ∀ l, l < L → Δ l ≤ γ l * Δ (l + 1) + ε l * B (l + 1)) :
    ∀ d l, l + d = L →
      Δ l ≤ ∑ k ∈ Finset.range d,
        (∏ j ∈ Finset.range k, γ (l + j)) * (ε (l + k) * B (l + k + 1)) := by
  intro d
  induction d with
  | zero =>
    intro l hl
    have : l = L := by omega
    subst this
    simp [hL]
  | succ d ih =>
    intro l hl
    have hlt : l < L := by omega
    have hnext : (l + 1) + d = L := by omega
    calc Δ l
        ≤ γ l * Δ (l + 1) + ε l * B (l + 1) := hstep l hlt
      _ ≤ γ l * (∑ k ∈ Finset.range d,
            (∏ j ∈ Finset.range k, γ (l + 1 + j)) * (ε (l + 1 + k) * B (l + 1 + k + 1))) +
          ε l * B (l + 1) :=
          add_le_add (mul_le_mul_of_nonneg_left (ih (l + 1) hnext) (hγ l)) le_rfl
      _ = (∑ k ∈ Finset.range d,
            (∏ j ∈ Finset.range (k + 1), γ (l + j)) * (ε (l + (k + 1)) * B (l + (k + 1) + 1))) +
          (∏ j ∈ Finset.range 0, γ (l + j)) * (ε (l + 0) * B (l + 0 + 1)) := by
          congr 1
          · rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro k _
            rw [Finset.prod_range_succ']
            have hprod : ∏ j ∈ Finset.range k, γ (l + (j + 1)) =
                ∏ j ∈ Finset.range k, γ (l + 1 + j) := by
              apply Finset.prod_congr rfl; intro j _; congr 1; omega
            have hi1 : l + 1 + k = l + (k + 1) := by omega
            rw [hprod, hi1, add_zero]
            ring
          · simp
      _ = ∑ k ∈ Finset.range (d + 1),
            (∏ j ∈ Finset.range k, γ (l + j)) * (ε (l + k) * B (l + k + 1)) := by
          rw [Finset.sum_range_succ', add_comm]

/-! ### Theorem 4.2(i): Exact Logistic/Gumbel emergence of Softplus from ReLU -/

/-- Density of `Logistic(0, τ)`: `f_τ(ξ) = τ⁻¹ e^{-ξ/τ} (1 + e^{-ξ/τ})^{-2}`. -/
noncomputable def logisticDensity (τ ξ : ℝ) : ℝ :=
  Real.exp (-ξ / τ) / (τ * (1 + Real.exp (-ξ / τ)) ^ 2)

/-- CDF of `Logistic(0, τ)`: `F_τ(ξ) = (1 + e^{-ξ/τ})^{-1}`. -/
noncomputable def logisticCDF (τ ξ : ℝ) : ℝ :=
  (1 + Real.exp (-ξ / τ))⁻¹

lemma logisticDensity_continuous {τ : ℝ} (hτ : 0 < τ) : Continuous (logisticDensity τ) := by
  unfold logisticDensity
  refine Continuous.div ?_ ?_ ?_
  · exact Real.continuous_exp.comp (continuous_neg.div_const τ)
  · exact continuous_const.mul
      ((continuous_const.add (Real.continuous_exp.comp (continuous_neg.div_const τ))).pow 2)
  · intro ξ; positivity

lemma hasDerivAt_logisticCDF {τ : ℝ} (_hτ : 0 < τ) (ξ : ℝ) :
    HasDerivAt (logisticCDF τ) (logisticDensity τ ξ) ξ := by
  have hlin : HasDerivAt (fun x : ℝ => -x / τ) (-1 / τ) ξ :=
    (hasDerivAt_id ξ).neg.div_const τ
  have hexp := hlin.exp
  have hden := (hasDerivAt_const ξ (1 : ℝ)).add hexp
  have hne : (1 : ℝ) + Real.exp (-ξ / τ) ≠ 0 := by positivity
  have hinv := hden.inv hne
  refine hinv.congr_deriv ?_
  dsimp only [Pi.add_apply, logisticDensity]
  rw [zero_add, show -(Real.exp (-ξ / τ) * (-1 / τ)) = Real.exp (-ξ / τ) / τ by ring, div_div]

/-- Normalization of `logisticDensity τ`: `lim_{R → ∞} ∫_{-R}^R f_τ(ξ) dξ = 1`. -/
theorem logisticDensity_integral_tendsto_one {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun R : ℝ => ∫ ξ in (-R)..R, logisticDensity τ ξ) atTop (𝓝 1) := by
  have heq : ∀ R : ℝ, ∫ ξ in (-R)..R, logisticDensity τ ξ =
      logisticCDF τ R - logisticCDF τ (-R) := fun R =>
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun ξ _ => hasDerivAt_logisticCDF hτ ξ)
      ((logisticDensity_continuous hτ).intervalIntegrable (-R) R)
  simp_rw [heq]
  have hpos : Tendsto (fun R : ℝ => logisticCDF τ R) atTop (𝓝 1) := by
    have hdiv : Tendsto (fun R : ℝ => R / τ) atTop atTop :=
      tendsto_id.atTop_div_const hτ
    have hexp : Tendsto (fun R : ℝ => Real.exp (-(R / τ))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp hdiv
    have hexp' : Tendsto (fun R : ℝ => Real.exp (-R / τ)) atTop (𝓝 0) := by
      convert hexp using 1; funext R; congr 1; ring
    have hden : Tendsto (fun R : ℝ => 1 + Real.exp (-R / τ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add hexp'
    simpa [logisticCDF] using hden.inv₀ (by norm_num : (1 : ℝ) + 0 ≠ 0)
  have hneg : Tendsto (fun R : ℝ => logisticCDF τ (-R)) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun R : ℝ => R / τ) atTop atTop :=
      tendsto_id.atTop_div_const hτ
    have hexp : Tendsto (fun R : ℝ => Real.exp (R / τ)) atTop atTop :=
      Real.tendsto_exp_atTop.comp hdiv
    have hden : Tendsto (fun R : ℝ => 1 + Real.exp (R / τ)) atTop atTop :=
      Filter.tendsto_atTop_add_const_left atTop 1 hexp
    have hinv : Tendsto (fun R : ℝ => (1 + Real.exp (R / τ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hden
    refine hinv.congr fun R => ?_
    unfold logisticCDF
    rw [neg_neg]
  simpa using hpos.sub hneg

/-- Exact primitive `G(ξ) = -(u + ξ)(1 + e^{ξ/τ})⁻¹ - τ log(1 + e^{-ξ/τ})` of
`(u + ξ) f_τ(ξ)`. -/
noncomputable def logisticReluPrim (τ u ξ : ℝ) : ℝ :=
  -(u + ξ) * (1 + Real.exp (ξ / τ))⁻¹ - τ * Real.log (1 + Real.exp (-ξ / τ))

lemma hasDerivAt_logisticReluPrim {τ : ℝ} (hτ : 0 < τ) (u ξ : ℝ) :
    HasDerivAt (logisticReluPrim τ u) ((u + ξ) * logisticDensity τ ξ) ξ := by
  have h1 : HasDerivAt (fun x : ℝ => -(u + x)) (-1) ξ := by
    refine ((hasDerivAt_const ξ u).add (hasDerivAt_id ξ)).neg.congr_deriv ?_
    ring
  have h2_lin : HasDerivAt (fun x : ℝ => x / τ) (1 / τ) ξ := (hasDerivAt_id ξ).div_const τ
  have h2_exp := h2_lin.exp
  have h2_den := (hasDerivAt_const ξ (1 : ℝ)).add h2_exp
  have h2_ne : (1 : ℝ) + Real.exp (ξ / τ) ≠ 0 := by positivity
  have h2 := h2_den.inv h2_ne
  have hprod := h1.mul h2
  have h3_lin : HasDerivAt (fun x : ℝ => -x / τ) (-1 / τ) ξ :=
    (hasDerivAt_id ξ).neg.div_const τ
  have h3_exp := h3_lin.exp
  have h3_arg := (hasDerivAt_const ξ (1 : ℝ)).add h3_exp
  have h3_ne : (1 : ℝ) + Real.exp (-ξ / τ) ≠ 0 := by positivity
  have h3 := (h3_arg.log h3_ne).const_mul τ
  have hsub := hprod.sub h3
  refine hsub.congr_deriv ?_
  dsimp only [Pi.add_apply, Pi.inv_apply, logisticDensity]
  have hτne : τ ≠ 0 := ne_of_gt hτ
  have hexp_pos : 0 < Real.exp (ξ / τ) := Real.exp_pos (ξ / τ)
  have hexp_neg : Real.exp (-ξ / τ) = (Real.exp (ξ / τ))⁻¹ := by
    rw [neg_div, Real.exp_neg]
  rw [hexp_neg]
  have hden_pos : (1 : ℝ) + (Real.exp (ξ / τ))⁻¹ ≠ 0 := by positivity
  field_simp
  ring

lemma logisticReluPrim_at_neg {τ : ℝ} (hτ : 0 < τ) (u : ℝ) :
    logisticReluPrim τ u (-u) = -phi τ u := by
  unfold logisticReluPrim
  rw [phi_pos hτ]
  have h1 : u + -u = 0 := by ring
  have h2 : -(-u) / τ = u / τ := by ring
  rw [h1, h2]
  ring

/-- Elementary polynomial-vs-exponential decay: `x^n e^{-x} → 0` as `x → ∞`. -/
lemma tendsto_pow_mul_exp_neg_zero (n : ℕ) :
    Tendsto (fun x : ℝ => x ^ n * Real.exp (-x)) atTop (𝓝 0) := by
  have hdom : Tendsto (fun x : ℝ => ((n + 1 : ℝ) ^ (n + 1)) * x⁻¹) atTop (𝓝 0) := by
    simpa [mul_zero] using tendsto_inv_atTop_zero.const_mul ((n + 1 : ℝ) ^ (n + 1))
  refine squeeze_zero' ?_ ?_ hdom
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
    exact mul_nonneg (pow_nonneg (by linarith) n) (le_of_lt (Real.exp_pos (-x)))
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := by linarith
    have hn1 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    have hstep : x / (n + 1 : ℝ) ≤ Real.exp (x / (n + 1 : ℝ)) := by
      linarith [Real.add_one_le_exp (x / (n + 1 : ℝ))]
    have hpow : (x / (n + 1 : ℝ)) ^ (n + 1) ≤ Real.exp x := by
      calc (x / (n + 1 : ℝ)) ^ (n + 1)
          ≤ (Real.exp (x / (n + 1 : ℝ))) ^ (n + 1) :=
            pow_le_pow_left₀ (div_nonneg (le_of_lt hx0) (le_of_lt hn1)) hstep (n + 1)
        _ = Real.exp (((n + 1 : ℕ) : ℝ) * (x / (n + 1 : ℝ))) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp x := by
            congr 1; push_cast; exact mul_div_cancel₀ x (ne_of_gt hn1)
    rw [div_pow] at hpow
    have hmul : x ^ (n + 1) * Real.exp (-x) ≤ (n + 1 : ℝ) ^ (n + 1) := by
      have h1 := mul_le_mul_of_nonneg_right hpow (le_of_lt (Real.exp_pos (-x)))
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h1
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (n + 1 : ℝ) ^ (n + 1))
      have hne : (n + 1 : ℝ) ^ (n + 1) ≠ 0 := by positivity
      have hl : x ^ (n + 1) / (n + 1 : ℝ) ^ (n + 1) * Real.exp (-x) * (n + 1 : ℝ) ^ (n + 1) =
          x ^ (n + 1) * Real.exp (-x) := by field_simp [hne]
      linarith
    have hdiv := mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr (le_of_lt hx0))
    have hl2 : x ^ (n + 1) * Real.exp (-x) * x⁻¹ = x ^ n * Real.exp (-x) := by
      rw [pow_succ]; field_simp [ne_of_gt hx0]
    linarith

lemma logisticReluPrim_tendsto_zero {τ : ℝ} (hτ : 0 < τ) (u : ℝ) :
    Tendsto (logisticReluPrim τ u) atTop (𝓝 0) := by
  have hdiv : Tendsto (fun R : ℝ => R / τ) atTop atTop :=
    tendsto_id.atTop_div_const hτ
  have hexp_zero : Tendsto (fun R : ℝ => Real.exp (-R / τ)) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp hdiv
    convert h using 1; funext R; congr 1; ring
  have hlog_zero : Tendsto (fun R : ℝ => τ * Real.log (1 + Real.exp (-R / τ))) atTop (𝓝 0) := by
    have harg : Tendsto (fun R : ℝ => 1 + Real.exp (-R / τ)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add hexp_zero
    have hlog : Tendsto (fun R : ℝ => Real.log (1 + Real.exp (-R / τ))) atTop (𝓝 (Real.log 1)) :=
      (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp harg
    simpa [Real.log_one] using hlog.const_mul τ
  have hpow1 : Tendsto (fun R : ℝ => (R / τ) * Real.exp (-R / τ)) atTop (𝓝 0) := by
    have h := (tendsto_pow_mul_exp_neg_zero 1).comp hdiv
    convert h using 1; funext R; simp only [Function.comp_apply, pow_one]; congr 2; ring
  have hRexp : Tendsto (fun R : ℝ => R * Real.exp (-R / τ)) atTop (𝓝 0) := by
    have h := hpow1.const_mul τ
    have hτne : τ ≠ 0 := ne_of_gt hτ
    rw [mul_zero] at h
    refine h.congr fun R => ?_
    field_simp
  have hbound_zero : Tendsto (fun R : ℝ => (|u| + R) * Real.exp (-R / τ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun R : ℝ => |u| * Real.exp (-R / τ)) atTop (𝓝 0) := by
      simpa using hexp_zero.const_mul |u|
    have h2 := h1.add hRexp
    rw [add_zero] at h2
    refine h2.congr fun R => ?_
    ring
  have hfirst_zero : Tendsto (fun R : ℝ => -(u + R) * (1 + Real.exp (R / τ))⁻¹) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ hbound_zero
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with R hR
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < (1 + Real.exp (R / τ))⁻¹)]
    have hden : Real.exp (R / τ) ≤ 1 + Real.exp (R / τ) := by linarith
    have hinv : (1 + Real.exp (R / τ))⁻¹ ≤ Real.exp (-R / τ) := by
      rw [neg_div, Real.exp_neg]
      exact inv_anti₀ (Real.exp_pos _) hden
    have habs : |u + R| ≤ |u| + R := by
      calc |u + R| ≤ |u| + |R| := abs_add_le u R
        _ = |u| + R := by rw [abs_of_nonneg hR]
    calc |u + R| * (1 + Real.exp (R / τ))⁻¹
        ≤ (|u| + R) * (1 + Real.exp (R / τ))⁻¹ :=
          mul_le_mul_of_nonneg_right habs (by positivity)
      _ ≤ (|u| + R) * Real.exp (-R / τ) :=
          mul_le_mul_of_nonneg_left hinv (by linarith [abs_nonneg u])
  have hres := hfirst_zero.sub hlog_zero
  rw [sub_zero] at hres
  exact hres

/-- **Theorem 4.2(i) (`eq:logistic-relu-softplus`):**
Coarse-graining a zero-temperature ReLU neuron over `Logistic(0, τ)` bias disorder
recovers the exact Softplus operator `φ_τ(u)` both as the one-sided improper integral
on `[-u, ∞)` and as the symmetric full-line improper integral on `(-∞, ∞)`. -/
theorem logistic_relu_expectation_eq_softplus {τ : ℝ} (hτ : 0 < τ) (u : ℝ) :
    Tendsto (fun R : ℝ => ∫ ξ in (-u)..R, max 0 (u + ξ) * logisticDensity τ ξ) atTop (𝓝 (phi τ u)) ∧
    Tendsto (fun R : ℝ => ∫ ξ in (-R)..R, max 0 (u + ξ) * logisticDensity τ ξ) atTop (𝓝 (phi τ u)) := by
  have hcont_lin : Continuous (fun ξ : ℝ => (u + ξ) * logisticDensity τ ξ) :=
    (continuous_const.add continuous_id).mul (logisticDensity_continuous hτ)
  have hcont_relu : Continuous (fun ξ : ℝ => max 0 (u + ξ) * logisticDensity τ ξ) :=
    (continuous_const.max (continuous_const.add continuous_id)).mul (logisticDensity_continuous hτ)
  have hcut : ∀ R : ℝ, -u ≤ R →
      ∫ ξ in (-u)..R, max 0 (u + ξ) * logisticDensity τ ξ =
        logisticReluPrim τ u R + phi τ u := by
    intro R hR
    have hcongr : ∫ ξ in (-u)..R, max 0 (u + ξ) * logisticDensity τ ξ =
        ∫ ξ in (-u)..R, (u + ξ) * logisticDensity τ ξ := by
      apply intervalIntegral.integral_congr
      intro ξ hξ
      rw [Set.uIcc_of_le hR] at hξ
      have hpos : 0 ≤ u + ξ := by linarith [hξ.1]
      dsimp only
      rw [max_eq_right hpos]
    rw [hcongr]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun ξ _ => hasDerivAt_logisticReluPrim hτ u ξ)
      (hcont_lin.intervalIntegrable (-u) R)
    rw [hftc, logisticReluPrim_at_neg hτ u]
    ring
  have h1 : Tendsto (fun R : ℝ => ∫ ξ in (-u)..R, max 0 (u + ξ) * logisticDensity τ ξ)
      atTop (𝓝 (phi τ u)) := by
    have hlim : Tendsto (fun R : ℝ => logisticReluPrim τ u R + phi τ u) atTop (𝓝 (phi τ u)) := by
      simpa using (logisticReluPrim_tendsto_zero hτ u).add tendsto_const_nhds
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (-u)] with R hR
    exact (hcut R hR).symm
  have h2 : Tendsto (fun R : ℝ => ∫ ξ in (-R)..R, max 0 (u + ξ) * logisticDensity τ ξ)
      atTop (𝓝 (phi τ u)) := by
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop |u|] with R hR
    have hle1 : -R ≤ -u := by linarith [(abs_le.mp hR).2, (abs_le.mp hR).1]
    have hzero : ∫ ξ in (-R)..(-u), max 0 (u + ξ) * logisticDensity τ ξ = 0 := by
      have hcongr : ∫ ξ in (-R)..(-u), max 0 (u + ξ) * logisticDensity τ ξ =
          ∫ _ξ in (-R)..(-u), (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro ξ hξ
        rw [Set.uIcc_of_le hle1] at hξ
        have hnonpos : u + ξ ≤ 0 := by linarith [hξ.2]
        dsimp only
        rw [max_eq_left hnonpos, zero_mul]
      rw [hcongr, intervalIntegral.integral_zero]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcont_relu.intervalIntegrable (-R) (-u))
      (hcont_relu.intervalIntegrable (-u) R)
    linarith
  exact ⟨h1, h2⟩

/-! ### Theorem 4.2(ii): Analytic foundations of Gaussian smoothing vs Softplus -/

/-- Standard normal PDF `φ(z) = (2π)^{-1/2} e^{-z²/2}`. -/
noncomputable def stdNormalPDF (z : ℝ) : ℝ :=
  Real.exp (-(z ^ 2) / 2) / Real.sqrt (2 * Real.pi)

/-- Standard normal CDF `Φ(z) = 1/2 + ∫_0^z φ(t) dt`. -/
noncomputable def stdNormalCDF (z : ℝ) : ℝ :=
  1 / 2 + ∫ t in (0 : ℝ)..z, stdNormalPDF t

/-- Gaussian-smoothed ReLU `ψ_σ(u) = u Φ(u/σ) + σ φ(u/σ)`. -/
noncomputable def gaussRelu (σ u : ℝ) : ℝ :=
  u * stdNormalCDF (u / σ) + σ * stdNormalPDF (u / σ)

lemma stdNormalPDF_pos (z : ℝ) : 0 < stdNormalPDF z := by
  unfold stdNormalPDF
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

lemma stdNormalPDF_neg (z : ℝ) : stdNormalPDF (-z) = stdNormalPDF z := by
  unfold stdNormalPDF
  ring_nf

lemma stdNormalPDF_continuous : Continuous stdNormalPDF := by
  unfold stdNormalPDF
  exact (Real.continuous_exp.comp ((continuous_id.pow 2).neg.div_const 2)).div_const _

lemma hasDerivAt_stdNormalPDF (z : ℝ) :
    HasDerivAt stdNormalPDF (-z * stdNormalPDF z) z := by
  have hsq : HasDerivAt (fun x : ℝ => -(x ^ 2) / 2) (-z) z := by
    refine (((hasDerivAt_pow 2 z).neg).div_const 2).congr_deriv ?_
    push_cast; ring
  have hexp := hsq.exp
  have hdiv := hexp.div_const (Real.sqrt (2 * Real.pi))
  refine hdiv.congr_deriv ?_
  unfold stdNormalPDF
  ring

lemma stdNormalCDF_zero : stdNormalCDF 0 = 1 / 2 := by
  simp [stdNormalCDF]

lemma stdNormalCDF_neg (z : ℝ) : stdNormalCDF (-z) = 1 - stdNormalCDF z := by
  unfold stdNormalCDF
  have h1 : ∫ t in (0 : ℝ)..(-z), stdNormalPDF t = -∫ t in (0 : ℝ)..z, stdNormalPDF t := by
    have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := z) stdNormalPDF
    have heven : ∫ t in (0 : ℝ)..z, stdNormalPDF (-t) = ∫ t in (0 : ℝ)..z, stdNormalPDF t := by
      apply intervalIntegral.integral_congr; intro t _; exact stdNormalPDF_neg t
    rw [heven, neg_zero] at hcomp
    rw [intervalIntegral.integral_symm 0 (-z)] at hcomp
    linarith
  linarith

lemma hasDerivAt_stdNormalCDF (z : ℝ) : HasDerivAt stdNormalCDF (stdNormalPDF z) z := by
  have hint := intervalIntegral.integral_hasDerivAt_right
    (stdNormalPDF_continuous.intervalIntegrable 0 z)
    ⟨Set.univ, Filter.univ_mem, stdNormalPDF_continuous.aestronglyMeasurable⟩
    stdNormalPDF_continuous.continuousAt
  refine ((hasDerivAt_const z (1 / 2 : ℝ)).add hint).congr_deriv ?_
  ring

lemma stdNormalCDF_strictMono : StrictMono stdNormalCDF := by
  intro a b hab
  have hcont : Continuous stdNormalCDF :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_stdNormalCDF x).continuousAt
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope stdNormalCDF stdNormalPDF hab
    hcont.continuousOn (fun x _ => hasDerivAt_stdNormalCDF x)
  have hpos : 0 < stdNormalPDF c := stdNormalPDF_pos c
  have hba : 0 < b - a := sub_pos.mpr hab
  have hmul : 0 < (stdNormalCDF b - stdNormalCDF a) / (b - a) := hc ▸ hpos
  have hdiff : 0 < stdNormalCDF b - stdNormalCDF a := (div_pos_iff_of_pos_right hba).mp hmul
  linarith

lemma stdNormalCDF_tendsto_one : Tendsto stdNormalCDF atTop (𝓝 1) := by
  have hint : Integrable (fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
  have hioi : Tendsto (fun R : ℝ => ∫ x in (0 : ℝ)..R, Real.exp (-(1 / 2 : ℝ) * x ^ 2))
      atTop (𝓝 (∫ x in Set.Ioi (0 : ℝ), Real.exp (-(1 / 2 : ℝ) * x ^ 2))) :=
    intervalIntegral_tendsto_integral_Ioi 0 hint.integrableOn tendsto_id
  rw [integral_gaussian_Ioi] at hioi
  have hlim : Tendsto (fun R : ℝ => ∫ x in (0 : ℝ)..R, stdNormalPDF x)
      atTop (𝓝 (1 / 2 : ℝ)) := by
    have hmul := hioi.const_mul (Real.sqrt (2 * Real.pi))⁻¹
    have hsqrt_ne : Real.sqrt (2 * Real.pi) ≠ 0 := by
      have hpi : 0 < Real.pi := Real.pi_pos
      positivity
    have hval : (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (Real.pi / (1 / 2)) / 2) = 1 / 2 := by
      have h2pi : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
      rw [h2pi]
      field_simp
    rw [hval] at hmul
    convert hmul using 1
    funext R
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr; intro t _
    unfold stdNormalPDF
    rw [div_eq_inv_mul]
    congr 2; ring
  have hadd := (tendsto_const_nhds (x := (1 / 2 : ℝ))).add hlim
  rw [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num] at hadd
  exact hadd

lemma stdNormalCDF_lt_one (z : ℝ) : stdNormalCDF z < 1 := by
  have hle : stdNormalCDF (z + 1) ≤ 1 := by
    refine ge_of_tendsto stdNormalCDF_tendsto_one ?_
    filter_upwards [Filter.eventually_ge_atTop (z + 1)] with R hR
    exact stdNormalCDF_strictMono.monotone hR
  exact lt_of_lt_of_le (stdNormalCDF_strictMono (by linarith)) hle

lemma stdNormalCDF_pos (z : ℝ) : 0 < stdNormalCDF z := by
  have := stdNormalCDF_lt_one (-z)
  rw [stdNormalCDF_neg] at this
  linarith

/-- Scale invariance `ψ_σ(σ z) = σ ψ_1(z)` (Theorem 4.2(ii)). -/
theorem gaussRelu_scale_inv {σ : ℝ} (hσ : 0 < σ) (z : ℝ) :
    gaussRelu σ (σ * z) = σ * gaussRelu 1 z := by
  unfold gaussRelu
  have hσne : σ ≠ 0 := ne_of_gt hσ
  have hdiv : σ * z / σ = z := by field_simp
  rw [hdiv, div_one]
  ring

lemma hasDerivAt_gaussRelu_one (z : ℝ) : HasDerivAt (gaussRelu 1) (stdNormalCDF z) z := by
  have h1 : HasDerivAt (fun x : ℝ => x * stdNormalCDF x)
      (1 * stdNormalCDF z + z * stdNormalPDF z) z :=
    (hasDerivAt_id z).mul (hasDerivAt_stdNormalCDF z)
  have h2 := hasDerivAt_stdNormalPDF z
  have hadd := h1.add h2
  have hfun : gaussRelu 1 = (fun x : ℝ => x * stdNormalCDF x) + stdNormalPDF := by
    funext x; unfold gaussRelu; simp
  rw [hfun]
  refine hadd.congr_deriv ?_
  ring

/-- Evenness of `ψ_1(z) - max(0, z)` on `ℝ` (Theorem 4.2(ii)). -/
theorem gaussRelu_sub_max_even (z : ℝ) :
    gaussRelu 1 (-z) - max 0 (-z) = gaussRelu 1 z - max 0 z := by
  unfold gaussRelu
  rw [div_one, div_one, stdNormalCDF_neg, stdNormalPDF_neg]
  rcases le_total z 0 with hz | hz
  · rw [max_eq_left hz, max_eq_right (neg_nonneg.mpr hz)]; ring
  · rw [max_eq_right hz, max_eq_left (neg_nonpos.mpr hz)]; ring

/-- Mills' ratio lower bound: `1 - Φ(z) ≥ (z / (z² + 1)) φ(z)` for all `z ∈ ℝ`. -/
theorem stdNormal_mills_lower (z : ℝ) :
    z / (z ^ 2 + 1) * stdNormalPDF z ≤ 1 - stdNormalCDF z := by
  let g : ℝ → ℝ := fun t => -(t / (t ^ 2 + 1)) * stdNormalPDF t
  let g' : ℝ → ℝ := fun t => ((t ^ 4 + 2 * t ^ 2 - 1) / (t ^ 2 + 1) ^ 2) * stdNormalPDF t
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := by
    intro t
    have hden_ne : t ^ 2 + 1 ≠ 0 := by positivity
    have hq : HasDerivAt (fun x : ℝ => -(x / (x ^ 2 + 1)))
        (-((1 * (t ^ 2 + 1) - t * (2 * t)) / (t ^ 2 + 1) ^ 2)) t := by
      have hnum : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
      have hden : HasDerivAt (fun x : ℝ => x ^ 2 + 1) (2 * t) t := by
        refine ((hasDerivAt_pow 2 t).add (hasDerivAt_const t (1 : ℝ))).congr_deriv ?_
        push_cast; ring
      exact (hnum.div hden hden_ne).neg
    have hprod := hq.mul (hasDerivAt_stdNormalPDF t)
    refine hprod.congr_deriv ?_
    dsimp only [g']
    field_simp
    ring
  have hg'_cont : Continuous g' := by
    dsimp only [g']
    refine Continuous.mul (Continuous.div ?_ ?_ ?_) stdNormalPDF_continuous
    · exact ((continuous_id.pow 4).add (continuous_const.mul (continuous_id.pow 2))).sub continuous_const
    · exact ((continuous_id.pow 2).add continuous_const).pow 2
    · intro t; positivity
  have hg'_le : ∀ t : ℝ, g' t ≤ stdNormalPDF t := by
    intro t
    dsimp only [g']
    have hfrac : (t ^ 4 + 2 * t ^ 2 - 1) / (t ^ 2 + 1) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity : (0 : ℝ) < (t ^ 2 + 1) ^ 2)]
      nlinarith
    have hmul := mul_le_mul_of_nonneg_right hfrac (le_of_lt (stdNormalPDF_pos t))
    simpa [one_mul] using hmul
  have hbound : ∀ R : ℝ, z ≤ R → g R - g z ≤ stdNormalCDF R - stdNormalCDF z := by
    intro R hR
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hg_deriv t) (hg'_cont.intervalIntegrable z R)
    have h2 : stdNormalCDF R - stdNormalCDF z = ∫ t in z..R, stdNormalPDF t := by
      unfold stdNormalCDF
      have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (stdNormalPDF_continuous.intervalIntegrable 0 z)
        (stdNormalPDF_continuous.intervalIntegrable z R)
      linarith
    rw [← h1, h2]
    exact intervalIntegral.integral_mono_on hR (hg'_cont.intervalIntegrable z R)
      (stdNormalPDF_continuous.intervalIntegrable z R) (fun t _ => hg'_le t)
  have hg_tendsto : Tendsto g atTop (𝓝 0) := by
    have hpow : Tendsto (fun R : ℝ => R * Real.exp (-R)) atTop (𝓝 0) := by
      simpa [pow_one] using tendsto_pow_mul_exp_neg_zero 1
    have hdom : Tendsto (fun R : ℝ => (R * Real.exp (-R)) / Real.sqrt (2 * Real.pi)) atTop (𝓝 0) := by
      simpa [zero_div] using hpow.div_const (Real.sqrt (2 * Real.pi))
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ hdom
    filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with R hR
    dsimp only [g, stdNormalPDF]
    rw [Real.norm_eq_abs, abs_mul, abs_neg,
        abs_of_nonneg (div_nonneg (by linarith) (by positivity)),
        abs_of_pos (by positivity : 0 < Real.exp (-(R ^ 2) / 2) / Real.sqrt (2 * Real.pi))]
    have hfrac : R / (R ^ 2 + 1) ≤ R := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < R ^ 2 + 1)]
      nlinarith
    have hexp : Real.exp (-(R ^ 2) / 2) ≤ Real.exp (-R) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hpdf : Real.exp (-(R ^ 2) / 2) / Real.sqrt (2 * Real.pi) ≤
        Real.exp (-R) / Real.sqrt (2 * Real.pi) :=
      div_le_div_of_nonneg_right hexp (Real.sqrt_nonneg _)
    calc R / (R ^ 2 + 1) * (Real.exp (-(R ^ 2) / 2) / Real.sqrt (2 * Real.pi))
        ≤ R * (Real.exp (-(R ^ 2) / 2) / Real.sqrt (2 * Real.pi)) :=
          mul_le_mul_of_nonneg_right hfrac (by positivity)
      _ ≤ R * (Real.exp (-R) / Real.sqrt (2 * Real.pi)) :=
          mul_le_mul_of_nonneg_left hpdf (by linarith)
      _ = R * Real.exp (-R) / Real.sqrt (2 * Real.pi) := by ring
  have hlim_l : Tendsto (fun R => g R - g z) atTop (𝓝 (0 - g z)) :=
    hg_tendsto.sub tendsto_const_nhds
  have hlim_r : Tendsto (fun R => stdNormalCDF R - stdNormalCDF z) atTop (𝓝 (1 - stdNormalCDF z)) :=
    stdNormalCDF_tendsto_one.sub tendsto_const_nhds
  have hle := le_of_tendsto_of_tendsto hlim_l hlim_r
    (by filter_upwards [Filter.eventually_ge_atTop z] with R hR; exact hbound R hR)
  dsimp only [g] at hle
  linarith

/-- **Theorem 4.2(ii), Gaussian tail bound:**
For every `z > 0`, `0 ≤ ψ_1(z) - z ≤ φ(z) / (z² + 1) ≤ φ(z) / z`. -/
theorem gaussRelu_upper_tail {z : ℝ} (hz : 0 < z) :
    0 ≤ gaussRelu 1 z - z ∧
    gaussRelu 1 z - z ≤ stdNormalPDF z / (z ^ 2 + 1) ∧
    gaussRelu 1 z - z ≤ stdNormalPDF z / z := by
  have hmills_lo := stdNormal_mills_lower z
  have hmills_hi : 1 - stdNormalCDF z ≤ stdNormalPDF z / z := by
    have hstep : ∀ R : ℝ, z ≤ R →
        stdNormalCDF R - stdNormalCDF z ≤ (stdNormalPDF z - stdNormalPDF R) / z := by
      intro R hR
      have h1 : stdNormalCDF R - stdNormalCDF z = ∫ t in z..R, stdNormalPDF t := by
        unfold stdNormalCDF
        have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (stdNormalPDF_continuous.intervalIntegrable 0 z)
          (stdNormalPDF_continuous.intervalIntegrable z R)
        linarith
      have h2 : ∫ t in z..R, (t * stdNormalPDF t) / z = (stdNormalPDF z - stdNormalPDF R) / z := by
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun t => -stdNormalPDF t / z)
          (f' := fun t => (t * stdNormalPDF t) / z)
          (fun t _ => by
            refine ((hasDerivAt_stdNormalPDF t).neg.div_const z).congr_deriv ?_
            ring)
          (((continuous_id.mul stdNormalPDF_continuous).div_const z).intervalIntegrable z R)
        rw [hftc]; ring
      rw [h1, ← h2]
      refine intervalIntegral.integral_mono_on hR
        (stdNormalPDF_continuous.intervalIntegrable z R)
        (((continuous_id.mul stdNormalPDF_continuous).div_const z).intervalIntegrable z R) ?_
      intro t ht
      have htz : 1 ≤ t / z := (one_le_div hz).mpr ht.1
      have hmul := mul_le_mul_of_nonneg_right htz (le_of_lt (stdNormalPDF_pos t))
      have hr : t / z * stdNormalPDF t = t * stdNormalPDF t / z := by ring
      linarith
    have hpdf_zero : Tendsto stdNormalPDF atTop (𝓝 0) := by
      have hdom : Tendsto (fun R : ℝ => Real.exp (-R) / Real.sqrt (2 * Real.pi)) atTop (𝓝 0) := by
        simpa [zero_div] using Real.tendsto_exp_neg_atTop_nhds_zero.div_const (Real.sqrt (2 * Real.pi))
      refine squeeze_zero' (Filter.Eventually.of_forall fun R => le_of_lt (stdNormalPDF_pos R)) ?_ hdom
      filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with R hR
      unfold stdNormalPDF
      exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (Real.sqrt_nonneg _)
    have hlim_l : Tendsto (fun R => stdNormalCDF R - stdNormalCDF z) atTop (𝓝 (1 - stdNormalCDF z)) :=
      stdNormalCDF_tendsto_one.sub tendsto_const_nhds
    have hlim_r : Tendsto (fun R => (stdNormalPDF z - stdNormalPDF R) / z) atTop (𝓝 (stdNormalPDF z / z)) := by
      simpa using (tendsto_const_nhds.sub hpdf_zero).div_const z
    exact le_of_tendsto_of_tendsto hlim_l hlim_r
      (by filter_upwards [Filter.eventually_ge_atTop z] with R hR; exact hstep R hR)
  have hdiff_eq : gaussRelu 1 z - z = stdNormalPDF z - z * (1 - stdNormalCDF z) := by
    unfold gaussRelu; rw [div_one]; ring
  have h1 : 0 ≤ gaussRelu 1 z - z := by
    rw [hdiff_eq]
    have hmul := mul_le_mul_of_nonneg_left hmills_hi (le_of_lt hz)
    have hzne : z ≠ 0 := ne_of_gt hz
    have hr : z * (stdNormalPDF z / z) = stdNormalPDF z := by field_simp
    linarith
  have h2 : gaussRelu 1 z - z ≤ stdNormalPDF z / (z ^ 2 + 1) := by
    rw [hdiff_eq]
    have hmul := mul_le_mul_of_nonneg_left hmills_lo (le_of_lt hz)
    have hden : z ^ 2 + 1 ≠ 0 := by positivity
    have halg : stdNormalPDF z - z * (z / (z ^ 2 + 1) * stdNormalPDF z) =
        stdNormalPDF z / (z ^ 2 + 1) := by field_simp; ring
    linarith
  have h3 : stdNormalPDF z / (z ^ 2 + 1) ≤ stdNormalPDF z / z := by
    have hle : z ≤ z ^ 2 + 1 := by nlinarith [sq_nonneg (z - 1 / 2)]
    exact div_le_div_of_nonneg_left (le_of_lt (stdNormalPDF_pos z)) hz hle
  exact ⟨h1, h2, h2.trans h3⟩

/-- **Theorem 4.2(ii), combined Gaussian–Softplus tail bound:**
For every `κ > 0` and `z > 0`,
`|ψ_1(z) - φ_κ(z)| ≤ max(φ(z)/z, κ e^{-z/κ})`. -/
theorem gauss_softplus_tail_bound {κ z : ℝ} (hκ : 0 < κ) (hz : 0 < z) :
    |gaussRelu 1 z - phi κ z| ≤ max (stdNormalPDF z / z) (κ * Real.exp (-z / κ)) := by
  have hg := gaussRelu_upper_tail hz
  have hsp_lo : 0 ≤ phi κ z - z := by linarith [phi_ge_self (le_of_lt hκ) z]
  have hsp_hi : phi κ z - z ≤ κ * Real.exp (-z / κ) := phi_upper_tail hκ (le_of_lt hz)
  have hdiff : gaussRelu 1 z - phi κ z = (gaussRelu 1 z - z) - (phi κ z - z) := by ring
  rw [hdiff, abs_le]
  constructor
  · have := le_max_right (stdNormalPDF z / z) (κ * Real.exp (-z / κ))
    linarith [hg.1]
  · have := le_max_left (stdNormalPDF z / z) (κ * Real.exp (-z / κ))
    linarith [hg.2.2]

/-- **Theorem 4.2(ii), local interval enclosure on `[a, b]`:**
Because `ψ_1' = Φ` and `φ_κ' = σ(·/κ)` are strictly increasing, for every `z ∈ [a, b]`
`|f(z)| ≤ max(|f(a)|, |f(b)|) + L_{[a,b]} (b - a) / 2` where
`L_{[a,b]} = max(|Φ(a) - σ(b/κ)|, |Φ(b) - σ(a/κ)|)`. -/
theorem gauss_softplus_cell_enclosure {κ a b z : ℝ} (hκ : 0 < κ)
    (haz : a ≤ z) (hzb : z ≤ b) :
    let f : ℝ → ℝ := fun x => gaussRelu 1 x - phi κ x
    let L : ℝ := max |stdNormalCDF a - sigmoid (b / κ)| |stdNormalCDF b - sigmoid (a / κ)|
    |f z| ≤ max |f a| |f b| + L * (b - a) / 2 := by
  intro f L
  have hf_deriv : ∀ x : ℝ, HasDerivAt f (stdNormalCDF x - sigmoid (x / κ)) x := fun x =>
    (hasDerivAt_gaussRelu_one x).sub (hasDerivAt_phi hκ x)
  have hf_cont : Continuous f :=
    continuous_iff_continuousAt.mpr fun x => (hf_deriv x).continuousAt
  have hderiv_bound : ∀ c : ℝ, a ≤ c → c ≤ b →
      |stdNormalCDF c - sigmoid (c / κ)| ≤ L := by
    intro c hac hcb
    have hΦ1 : stdNormalCDF a ≤ stdNormalCDF c := stdNormalCDF_strictMono.monotone hac
    have hΦ2 : stdNormalCDF c ≤ stdNormalCDF b := stdNormalCDF_strictMono.monotone hcb
    have hσ1 : sigmoid (a / κ) ≤ sigmoid (c / κ) :=
      sigmoid_strictMono.monotone (div_le_div_of_nonneg_right hac (le_of_lt hκ))
    have hσ2 : sigmoid (c / κ) ≤ sigmoid (b / κ) :=
      sigmoid_strictMono.monotone (div_le_div_of_nonneg_right hcb (le_of_lt hκ))
    rw [abs_le]
    constructor
    · have h1 : -(stdNormalCDF a - sigmoid (b / κ)) ≤ |stdNormalCDF a - sigmoid (b / κ)| :=
        neg_le_abs _
      have h2 : |stdNormalCDF a - sigmoid (b / κ)| ≤ L := le_max_left _ _
      linarith
    · have h1 : stdNormalCDF b - sigmoid (a / κ) ≤ |stdNormalCDF b - sigmoid (a / κ)| :=
        le_abs_self _
      have h2 : |stdNormalCDF b - sigmoid (a / κ)| ≤ L := le_max_right _ _
      linarith
  have hmvt : ∀ x y : ℝ, a ≤ x → x ≤ y → y ≤ b → |f y - f x| ≤ L * (y - x) := by
    intro x y hax hxy hyb
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · simp
    · obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope f
        (fun t => stdNormalCDF t - sigmoid (t / κ)) hlt hf_cont.continuousOn
        (fun t _ => hf_deriv t)
      have hdiff : f y - f x = (stdNormalCDF c - sigmoid (c / κ)) * (y - x) := by
        have hne : y - x ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt)
        field_simp [hne] at hc_eq
        linarith
      rw [hdiff, abs_mul, abs_of_pos (sub_pos.mpr hlt)]
      exact mul_le_mul_of_nonneg_right
        (hderiv_bound c (le_trans hax (le_of_lt hc.1)) (le_trans (le_of_lt hc.2) hyb))
        (le_of_lt (sub_pos.mpr hlt))
  have hL_nonneg : 0 ≤ L := le_trans (abs_nonneg _) (le_max_left _ _)
  rcases le_total (z - a) (b - z) with hleft | hright
  · have hza_half : z - a ≤ (b - a) / 2 := by linarith
    calc |f z| = |f a + (f z - f a)| := by congr 1; ring
      _ ≤ |f a| + |f z - f a| := abs_add_le _ _
      _ ≤ |f a| + L * (z - a) := add_le_add le_rfl (hmvt a z (le_refl a) haz hzb)
      _ ≤ max |f a| |f b| + L * ((b - a) / 2) :=
          add_le_add (le_max_left _ _) (mul_le_mul_of_nonneg_left hza_half hL_nonneg)
      _ = max |f a| |f b| + L * (b - a) / 2 := by ring
  · have hbz_half : b - z ≤ (b - a) / 2 := by linarith
    calc |f z| = |f b - (f b - f z)| := by congr 1; ring
      _ ≤ |f b| + |f b - f z| := abs_sub _ _
      _ ≤ |f b| + L * (b - z) := add_le_add le_rfl (hmvt z b haz hzb (le_refl b))
      _ ≤ max |f a| |f b| + L * ((b - a) / 2) :=
          add_le_add (le_max_right _ _) (mul_le_mul_of_nonneg_left hbz_half hL_nonneg)
      _ = max |f a| |f b| + L * (b - a) / 2 := by ring

/-- **Theorem 4.2(ii), exact temperature derivative:**
`∂_κ φ_κ(z) = h₂(σ(z / κ)) ∈ [0, log 2]` for every `κ > 0` and `z ∈ ℝ`. -/
theorem hasDerivAt_phi_temp {κ : ℝ} (hκ : 0 < κ) (z : ℝ) :
    HasDerivAt (fun t => phi t z) (binEntropy (sigmoid (z / κ))) κ := by
  have hev : (fun t => phi t z) =ᶠ[𝓝 κ] fun t => t * Real.log (1 + Real.exp (z / t)) := by
    filter_upwards [IsOpen.mem_nhds isOpen_Ioi hκ] with t ht
    exact phi_pos ht z
  refine hev.hasDerivAt_iff.mpr ?_
  have hκne : κ ≠ 0 := ne_of_gt hκ
  have hdiv : HasDerivAt (fun t : ℝ => z / t) (-z / κ ^ 2) κ := by
    refine ((hasDerivAt_const κ z).div (hasDerivAt_id κ) hκne).congr_deriv ?_
    dsimp only [id_eq]
    ring
  have hexp := hdiv.exp
  have harg := (hasDerivAt_const κ (1 : ℝ)).add hexp
  have hne : (1 : ℝ) + Real.exp (z / κ) ≠ 0 := by positivity
  have hlog := harg.log hne
  have hmul := (hasDerivAt_id κ).mul hlog
  refine hmul.congr_deriv ?_
  have hleg := phi_eq_legendre_at_sigmoid hκ z
  rw [phi_pos hκ] at hleg
  have h1 : binEntropy (sigmoid (z / κ)) =
      Real.log (1 + Real.exp (z / κ)) - (z / κ) * sigmoid (z / κ) := by
    have hmul_eq : κ * binEntropy (sigmoid (z / κ)) =
        κ * (Real.log (1 + Real.exp (z / κ)) - (z / κ) * sigmoid (z / κ)) := by
      have : κ * ((z / κ) * sigmoid (z / κ)) = sigmoid (z / κ) * z := by
        rw [← mul_assoc, mul_div_cancel₀ _ hκne, mul_comm]
      linarith
    exact mul_left_cancel₀ hκne hmul_eq
  rw [h1, sigmoid_eq_exp_div]
  dsimp only [Pi.add_apply, id_eq]
  field_simp [hκne, hne]
  ring

theorem phi_mono_and_lipschitz_temp {κ₁ κ₂ : ℝ} (h1 : 0 < κ₁) (hle : κ₁ ≤ κ₂) (z : ℝ) :
    0 ≤ phi κ₂ z - phi κ₁ z ∧ phi κ₂ z - phi κ₁ z ≤ Real.log 2 * (κ₂ - κ₁) := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · simp
  · have hcont : ContinuousOn (fun t => phi t z) (Set.Icc κ₁ κ₂) :=
      fun t ht => (hasDerivAt_phi_temp (lt_of_lt_of_le h1 ht.1) z).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun t => phi t z)
        (fun t => binEntropy (sigmoid (z / t))) hlt hcont
        (fun t ht => hasDerivAt_phi_temp (lt_trans h1 ht.1) z)
    have hdiff : phi κ₂ z - phi κ₁ z = binEntropy (sigmoid (z / c)) * (κ₂ - κ₁) := by
      have hne : κ₂ - κ₁ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt)
      field_simp [hne] at hc_eq
      linarith
    rw [hdiff]
    have h0 := binEntropy_nonneg (sigmoid_nonneg (z / c)) (sigmoid_le_one (z / c))
    have h2 := binEntropy_le_log_two (sigmoid_nonneg (z / c)) (sigmoid_le_one (z / c))
    exact ⟨mul_nonneg h0 (sub_nonneg.mpr hle),
           mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hle)⟩

/-- **Theorem 4.2(ii), abstract minimax lower bound and minimiser localization:**
From monotonicity of `κ ↦ φ_κ(z)`, any uniform-error function `δ(κ) ≥ sup_z |ψ_1(z) - φ_κ(z)|`
satisfies `δ(κ) ≥ min(A(κ_c), B(κ_c))` globally, and every `κ > 0` with `δ(κ) ≤ U`
satisfies `(φ(0) - U)/log 2 ≤ κ` and (whenever `U < B(κ_hi)`) `κ < κ_hi`. -/
theorem minimax_bracket_and_localization (δ : ℝ → ℝ) (κc z1 U κhi : ℝ)
    (hκc : 0 < κc) (hκhi : 0 < κhi)
    (hδ : ∀ κ > 0, ∀ z : ℝ, |gaussRelu 1 z - phi κ z| ≤ δ κ) :
    let A : ℝ → ℝ := fun κ => stdNormalPDF 0 - κ * Real.log 2
    let B : ℝ → ℝ := fun κ => phi κ z1 - gaussRelu 1 z1
    (∀ κ > 0, min (A κc) (B κc) ≤ δ κ) ∧
    (∀ κ > 0, δ κ ≤ U → (stdNormalPDF 0 - U) / Real.log 2 ≤ κ) ∧
    (U < B κhi → ∀ κ > 0, δ κ ≤ U → κ < κhi) := by
  intro A B
  have hA_eq : ∀ κ > 0, A κ = gaussRelu 1 0 - phi κ 0 := by
    intro κ hκ
    dsimp only [A, gaussRelu]
    rw [phi_pos hκ]
    simp only [zero_div, Real.exp_zero, zero_mul, zero_add, one_mul]
    norm_num
  have hA_le : ∀ κ > 0, A κ ≤ δ κ := by
    intro κ hκ
    rw [hA_eq κ hκ]
    exact le_trans (le_abs_self _) (hδ κ hκ 0)
  have hB_le : ∀ κ > 0, B κ ≤ δ κ := by
    intro κ hκ
    have h := hδ κ hκ z1
    have hneg : -(gaussRelu 1 z1 - phi κ z1) ≤ |gaussRelu 1 z1 - phi κ z1| := neg_le_abs _
    dsimp only [B]; linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · intro κ hκ
    rcases le_total κ κc with hle | hge
    · have hA_mono : A κc ≤ A κ := by
        dsimp only [A]; nlinarith
      exact le_trans (min_le_left _ _) (le_trans hA_mono (hA_le κ hκ))
    · have hB_mono : B κc ≤ B κ := by
        dsimp only [B]
        have := (phi_mono_and_lipschitz_temp hκc hge z1).1
        linarith
      exact le_trans (min_le_right _ _) (le_trans hB_mono (hB_le κ hκ))
  · intro κ hκ hU
    have h1 : stdNormalPDF 0 - κ * Real.log 2 ≤ U := le_trans (hA_le κ hκ) hU
    rw [div_le_iff₀ hlog2]
    linarith
  · intro hUhi κ hκ hU
    by_contra hge
    push Not at hge
    have hB_mono : B κhi ≤ B κ := by
      dsimp only [B]
      have := (phi_mono_and_lipschitz_temp hκhi hge z1).1
      linarith
    linarith [hB_le κ hκ]

/-! ### Theorem 4.3: Coarse-grained monotone envelopes and discount renormalization -/

/-- Elementary scalar interval-multiplication upper bound (proof of Theorem 4.3(i)). -/
lemma scalar_interval_upper_bound {cLo c cHi v vHi : ℝ}
    (hc0 : 0 ≤ cLo) (hc1 : cLo ≤ c) (hc2 : c ≤ cHi) (hv : v ≤ vHi) :
    c * v ≤ cHi * posPart vHi - cLo * negPart vHi := by
  have hcv : c * v ≤ c * vHi := mul_le_mul_of_nonneg_left hv (le_trans hc0 hc1)
  have hsplit : c * vHi = c * posPart vHi - c * negPart vHi := by
    rw [← mul_sub, posPart_sub_negPart]
  have hp : c * posPart vHi ≤ cHi * posPart vHi :=
    mul_le_mul_of_nonneg_right hc2 (posPart_nonneg vHi)
  have hn : cLo * negPart vHi ≤ c * negPart vHi :=
    mul_le_mul_of_nonneg_right hc1 (negPart_nonneg vHi)
  linarith

/-- Elementary scalar interval-multiplication lower bound (dual of `scalar_interval_upper_bound`). -/
lemma scalar_interval_lower_bound {cLo c cHi vLo v : ℝ}
    (hc0 : 0 ≤ cLo) (hc1 : cLo ≤ c) (hc2 : c ≤ cHi) (hv : vLo ≤ v) :
    cLo * posPart vLo - cHi * negPart vLo ≤ c * v := by
  have hcv : c * vLo ≤ c * v := mul_le_mul_of_nonneg_left hv (le_trans hc0 hc1)
  have hsplit : c * vLo = c * posPart vLo - c * negPart vLo := by
    rw [← mul_sub, posPart_sub_negPart]
  have hp : cLo * posPart vLo ≤ c * posPart vLo :=
    mul_le_mul_of_nonneg_right hc1 (posPart_nonneg vLo)
  have hn : c * negPart vLo ≤ cHi * negPart vLo :=
    mul_le_mul_of_nonneg_right hc2 (negPart_nonneg vLo)
  linarith

/-- Reduced upper block-envelope operator on `ℝ^{2M}` (Eq. (4.6)). -/
noncomputable def upperBlockOp {Mout Min : ℕ} (τ : ℝ)
    (KpLo KpHi KnLo KnHi : Fin Mout → Fin Min → ℝ)
    (bLo bHi : Fin Mout → ℝ)
    (V : (Fin Min → ℝ) × (Fin Min → ℝ)) : (Fin Mout → ℝ) × (Fin Mout → ℝ) :=
  (fun α => phi τ (bHi α + ∑ β : Fin Min,
      (KpHi α β * posPart (V.1 β) - KpLo α β * negPart (V.1 β) +
       KnHi α β * posPart (V.2 β) - KnLo α β * negPart (V.2 β))),
   fun α => -phi τ (bLo α - ∑ β : Fin Min,
      (KpHi α β * posPart (V.2 β) - KpLo α β * negPart (V.2 β) +
       KnHi α β * posPart (V.1 β) - KnLo α β * negPart (V.1 β))))

/-- Reduced lower block-envelope operator on `ℝ^{2M}` (dual of Eq. (4.6)). -/
noncomputable def lowerBlockOp {Mout Min : ℕ} (τ : ℝ)
    (KpLo KpHi KnLo KnHi : Fin Mout → Fin Min → ℝ)
    (bLo bHi : Fin Mout → ℝ)
    (V : (Fin Min → ℝ) × (Fin Min → ℝ)) : (Fin Mout → ℝ) × (Fin Mout → ℝ) :=
  (fun α => phi τ (bLo α + ∑ β : Fin Min,
      (KpLo α β * posPart (V.1 β) - KpHi α β * negPart (V.1 β) +
       KnLo α β * posPart (V.2 β) - KnHi α β * negPart (V.2 β))),
   fun α => -phi τ (bHi α - ∑ β : Fin Min,
      (KpLo α β * posPart (V.2 β) - KpHi α β * negPart (V.2 β) +
       KnLo α β * posPart (V.1 β) - KnHi α β * negPart (V.1 β))))

/-- **Theorem 4.3(i), single-stage pointwise bracketing:**
Under block-lumping partitions `blockOut : Fin kOut → Fin Mout` and
`blockIn : Fin kIn → Fin Min`, if the block coupling intervals bracket the block row sums
of `W⁺` and `W⁻` and `(bLo, bHi)` bracket `b`, then `lowerBlockOp` and `upperBlockOp`
rigorously bracket `shapleyOp` on every fine neuron `i`. -/
theorem block_envelope_step_bracket {kOut kIn Mout Min : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (blockOut : Fin kOut → Fin Mout) (blockIn : Fin kIn → Fin Min)
    (W : Fin kOut → Fin kIn → ℝ) (b : Fin kOut → ℝ)
    (KpLo KpHi KnLo KnHi : Fin Mout → Fin Min → ℝ) (bLo bHi : Fin Mout → ℝ)
    (hKp0 : ∀ α β, 0 ≤ KpLo α β) (hKn0 : ∀ α β, 0 ≤ KnLo α β)
    (hKp : ∀ i β,
      KpLo (blockOut i) β ≤ (∑ j ∈ Finset.univ.filter (fun j => blockIn j = β), posPart (W i j)) ∧
      (∑ j ∈ Finset.univ.filter (fun j => blockIn j = β), posPart (W i j)) ≤ KpHi (blockOut i) β)
    (hKn : ∀ i β,
      KnLo (blockOut i) β ≤ (∑ j ∈ Finset.univ.filter (fun j => blockIn j = β), negPart (W i j)) ∧
      (∑ j ∈ Finset.univ.filter (fun j => blockIn j = β), negPart (W i j)) ≤ KnHi (blockOut i) β)
    (hb : ∀ i, bLo (blockOut i) ≤ b i ∧ b i ≤ bHi (blockOut i))
    (V : (Fin kIn → ℝ) × (Fin kIn → ℝ))
    (Vlo Vhi : (Fin Min → ℝ) × (Fin Min → ℝ))
    (hV1 : ∀ j, Vlo.1 (blockIn j) ≤ V.1 j ∧ V.1 j ≤ Vhi.1 (blockIn j))
    (hV2 : ∀ j, Vlo.2 (blockIn j) ≤ V.2 j ∧ V.2 j ≤ Vhi.2 (blockIn j))
    (i : Fin kOut) :
    (lowerBlockOp τ KpLo KpHi KnLo KnHi bLo bHi Vlo).1 (blockOut i) ≤ (shapleyOp τ W b V).1 i ∧
    (shapleyOp τ W b V).1 i ≤ (upperBlockOp τ KpLo KpHi KnLo KnHi bLo bHi Vhi).1 (blockOut i) ∧
    (lowerBlockOp τ KpLo KpHi KnLo KnHi bLo bHi Vlo).2 (blockOut i) ≤ (shapleyOp τ W b V).2 i ∧
    (shapleyOp τ W b V).2 i ≤ (upperBlockOp τ KpLo KpHi KnLo KnHi bLo bHi Vhi).2 (blockOut i) := by
  have hpart_sum : ∀ f : Fin kIn → ℝ,
      ∑ j : Fin kIn, f j =
        ∑ β : Fin Min, ∑ j ∈ Finset.univ.filter (fun j => blockIn j = β), f j := by
    intro f
    exact (Finset.sum_fiberwise_of_maps_to (g := blockIn)
      (fun j _ => Finset.mem_univ (blockIn j)) f).symm
  have hblock_up : ∀ (g : Fin kIn → ℝ) (v : Fin kIn → ℝ) (vHi : Fin Min → ℝ)
      (cLo cHi : Fin Min → ℝ)
      (_ : ∀ j, 0 ≤ g j) (_ : ∀ β, 0 ≤ cLo β)
      (_ : ∀ β, cLo β ≤ (∑ j ∈ Finset.univ.filter (fun j => blockIn j = β), g j) ∧
                (∑ j ∈ Finset.univ.filter (fun j => blockIn j = β), g j) ≤ cHi β)
      (_ : ∀ j, v j ≤ vHi (blockIn j)),
      ∑ j : Fin kIn, g j * v j ≤
        ∑ β : Fin Min, (cHi β * posPart (vHi β) - cLo β * negPart (vHi β)) := by
    intro g v vHi cLo cHi hg0 hc0 hc hv
    rw [hpart_sum]
    apply Finset.sum_le_sum; intro β _
    calc ∑ j ∈ Finset.univ.filter (fun j => blockIn j = β), g j * v j
        ≤ ∑ j ∈ Finset.univ.filter (fun j => blockIn j = β), g j * vHi β := by
          apply Finset.sum_le_sum; intro j hj
          have hbj : blockIn j = β := (Finset.mem_filter.mp hj).2
          rw [← hbj]
          exact mul_le_mul_of_nonneg_left (hv j) (hg0 j)
      _ = (∑ j ∈ Finset.univ.filter (fun j => blockIn j = β), g j) * vHi β := by
          rw [Finset.sum_mul]
      _ ≤ cHi β * posPart (vHi β) - cLo β * negPart (vHi β) :=
          scalar_interval_upper_bound (hc0 β) (hc β).1 (hc β).2 (le_refl _)
  have hblock_lo : ∀ (g : Fin kIn → ℝ) (v : Fin kIn → ℝ) (vLo : Fin Min → ℝ)
      (cLo cHi : Fin Min → ℝ)
      (_ : ∀ j, 0 ≤ g j) (_ : ∀ β, 0 ≤ cLo β)
      (_ : ∀ β, cLo β ≤ (∑ j ∈ Finset.univ.filter (fun j => blockIn j = β), g j) ∧
                (∑ j ∈ Finset.univ.filter (fun j => blockIn j = β), g j) ≤ cHi β)
      (_ : ∀ j, vLo (blockIn j) ≤ v j),
      ∑ β : Fin Min, (cLo β * posPart (vLo β) - cHi β * negPart (vLo β)) ≤
        ∑ j : Fin kIn, g j * v j := by
    intro g v vLo cLo cHi hg0 hc0 hc hv
    rw [hpart_sum]
    apply Finset.sum_le_sum; intro β _
    calc cLo β * posPart (vLo β) - cHi β * negPart (vLo β)
        ≤ (∑ j ∈ Finset.univ.filter (fun j => blockIn j = β), g j) * vLo β :=
          scalar_interval_lower_bound (hc0 β) (hc β).1 (hc β).2 (le_refl _)
      _ = ∑ j ∈ Finset.univ.filter (fun j => blockIn j = β), g j * vLo β := by
          rw [Finset.sum_mul]
      _ ≤ ∑ j ∈ Finset.univ.filter (fun j => blockIn j = β), g j * v j := by
          apply Finset.sum_le_sum; intro j hj
          have hbj : blockIn j = β := (Finset.mem_filter.mp hj).2
          rw [← hbj]
          exact mul_le_mul_of_nonneg_left (hv j) (hg0 j)
  have hsplit1 : ∑ j : Fin kIn, (posPart (W i j) * V.1 j + negPart (W i j) * V.2 j) =
      (∑ j : Fin kIn, posPart (W i j) * V.1 j) + (∑ j : Fin kIn, negPart (W i j) * V.2 j) :=
    Finset.sum_add_distrib
  have hsplit2 : ∑ j : Fin kIn, (posPart (W i j) * V.2 j + negPart (W i j) * V.1 j) =
      (∑ j : Fin kIn, posPart (W i j) * V.2 j) + (∑ j : Fin kIn, negPart (W i j) * V.1 j) :=
    Finset.sum_add_distrib
  have h1_lo := hblock_lo (fun j => posPart (W i j)) V.1 Vlo.1
    (KpLo (blockOut i)) (KpHi (blockOut i)) (fun j => posPart_nonneg _)
    (hKp0 (blockOut i)) (hKp i) (fun j => (hV1 j).1)
  have h1_hi := hblock_up (fun j => posPart (W i j)) V.1 Vhi.1
    (KpLo (blockOut i)) (KpHi (blockOut i)) (fun j => posPart_nonneg _)
    (hKp0 (blockOut i)) (hKp i) (fun j => (hV1 j).2)
  have h2_lo := hblock_lo (fun j => negPart (W i j)) V.2 Vlo.2
    (KnLo (blockOut i)) (KnHi (blockOut i)) (fun j => negPart_nonneg _)
    (hKn0 (blockOut i)) (hKn i) (fun j => (hV2 j).1)
  have h2_hi := hblock_up (fun j => negPart (W i j)) V.2 Vhi.2
    (KnLo (blockOut i)) (KnHi (blockOut i)) (fun j => negPart_nonneg _)
    (hKn0 (blockOut i)) (hKn i) (fun j => (hV2 j).2)
  have h3_lo := hblock_lo (fun j => posPart (W i j)) V.2 Vlo.2
    (KpLo (blockOut i)) (KpHi (blockOut i)) (fun j => posPart_nonneg _)
    (hKp0 (blockOut i)) (hKp i) (fun j => (hV2 j).1)
  have h3_hi := hblock_up (fun j => posPart (W i j)) V.2 Vhi.2
    (KpLo (blockOut i)) (KpHi (blockOut i)) (fun j => posPart_nonneg _)
    (hKp0 (blockOut i)) (hKp i) (fun j => (hV2 j).2)
  have h4_lo := hblock_lo (fun j => negPart (W i j)) V.1 Vlo.1
    (KnLo (blockOut i)) (KnHi (blockOut i)) (fun j => negPart_nonneg _)
    (hKn0 (blockOut i)) (hKn i) (fun j => (hV1 j).1)
  have h4_hi := hblock_up (fun j => negPart (W i j)) V.1 Vhi.1
    (KnLo (blockOut i)) (KnHi (blockOut i)) (fun j => negPart_nonneg _)
    (hKn0 (blockOut i)) (hKn i) (fun j => (hV1 j).2)
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [lowerBlockOp, shapleyOp]
    apply phi_mono hτ
    rw [hsplit1]
    have hsum : ∑ β : Fin Min,
        (KpLo (blockOut i) β * posPart (Vlo.1 β) - KpHi (blockOut i) β * negPart (Vlo.1 β) +
         KnLo (blockOut i) β * posPart (Vlo.2 β) - KnHi (blockOut i) β * negPart (Vlo.2 β)) =
        (∑ β : Fin Min, (KpLo (blockOut i) β * posPart (Vlo.1 β) - KpHi (blockOut i) β * negPart (Vlo.1 β))) +
        (∑ β : Fin Min, (KnLo (blockOut i) β * posPart (Vlo.2 β) - KnHi (blockOut i) β * negPart (Vlo.2 β))) := by
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro β _; ring
    linarith [(hb i).1]
  · dsimp only [upperBlockOp, shapleyOp]
    apply phi_mono hτ
    rw [hsplit1]
    have hsum : ∑ β : Fin Min,
        (KpHi (blockOut i) β * posPart (Vhi.1 β) - KpLo (blockOut i) β * negPart (Vhi.1 β) +
         KnHi (blockOut i) β * posPart (Vhi.2 β) - KnLo (blockOut i) β * negPart (Vhi.2 β)) =
        (∑ β : Fin Min, (KpHi (blockOut i) β * posPart (Vhi.1 β) - KpLo (blockOut i) β * negPart (Vhi.1 β))) +
        (∑ β : Fin Min, (KnHi (blockOut i) β * posPart (Vhi.2 β) - KnLo (blockOut i) β * negPart (Vhi.2 β))) := by
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro β _; ring
    linarith [(hb i).2]
  · dsimp only [lowerBlockOp, shapleyOp]
    apply neg_le_neg
    apply phi_mono hτ
    rw [hsplit2]
    have hsum : ∑ β : Fin Min,
        (KpLo (blockOut i) β * posPart (Vlo.2 β) - KpHi (blockOut i) β * negPart (Vlo.2 β) +
         KnLo (blockOut i) β * posPart (Vlo.1 β) - KnHi (blockOut i) β * negPart (Vlo.1 β)) =
        (∑ β : Fin Min, (KpLo (blockOut i) β * posPart (Vlo.2 β) - KpHi (blockOut i) β * negPart (Vlo.2 β))) +
        (∑ β : Fin Min, (KnLo (blockOut i) β * posPart (Vlo.1 β) - KnHi (blockOut i) β * negPart (Vlo.1 β))) := by
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro β _; ring
    linarith [(hb i).2]
  · dsimp only [upperBlockOp, shapleyOp]
    apply neg_le_neg
    apply phi_mono hτ
    rw [hsplit2]
    have hsum : ∑ β : Fin Min,
        (KpHi (blockOut i) β * posPart (Vhi.2 β) - KpLo (blockOut i) β * negPart (Vhi.2 β) +
         KnHi (blockOut i) β * posPart (Vhi.1 β) - KnLo (blockOut i) β * negPart (Vhi.1 β)) =
        (∑ β : Fin Min, (KpHi (blockOut i) β * posPart (Vhi.2 β) - KpLo (blockOut i) β * negPart (Vhi.2 β))) +
        (∑ β : Fin Min, (KnHi (blockOut i) β * posPart (Vhi.1 β) - KnLo (blockOut i) β * negPart (Vhi.1 β))) := by
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro β _; ring
    linarith [(hb i).1]

/-- **Theorem 4.3(i), single-stage `O(ε)` Lipschitz stability of the envelope gap:**
If `bHi - bLo ≤ L ε`, `KpHi - KpLo ≤ L μ_β ε`, `KnHi - KnLo ≤ L μ_β ε`, `∑ μ_β = 1`,
and `|Vlo|, |Vhi| ≤ B`, then the single-stage envelope gap grows linearly:
`gap_out ≤ (L + 2 L B) ε + (∑_β (KpHi + KnHi)) gap_in`. -/
theorem block_envelope_lipschitz_step {Mout Min : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (KpLo KpHi KnLo KnHi : Fin Mout → Fin Min → ℝ) (bLo bHi : Fin Mout → ℝ)
    (Vlo Vhi : (Fin Min → ℝ) × (Fin Min → ℝ))
    (μ : Fin Min → ℝ) (L ε B gapIn : ℝ)
    (hμ_sum : ∑ β : Fin Min, μ β = 1) (hB : 0 ≤ B)
    (hKp0 : ∀ α β, 0 ≤ KpLo α β) (hKn0 : ∀ α β, 0 ≤ KnLo α β)
    (hKp_le : ∀ α β, KpLo α β ≤ KpHi α β) (hKn_le : ∀ α β, KnLo α β ≤ KnHi α β)
    (hKp_lip : ∀ α β, KpHi α β - KpLo α β ≤ L * μ β * ε)
    (hKn_lip : ∀ α β, KnHi α β - KnLo α β ≤ L * μ β * ε)
    (hb_le : ∀ α, bLo α ≤ bHi α)
    (hb_lip : ∀ α, bHi α - bLo α ≤ L * ε)
    (hV_bound : ∀ β, |Vlo.1 β| ≤ B ∧ |Vhi.1 β| ≤ B ∧ |Vlo.2 β| ≤ B ∧ |Vhi.2 β| ≤ B)
    (hV_gap : ∀ β, 0 ≤ Vhi.1 β - Vlo.1 β ∧ Vhi.1 β - Vlo.1 β ≤ gapIn ∧
                   0 ≤ Vhi.2 β - Vlo.2 β ∧ Vhi.2 β - Vlo.2 β ≤ gapIn)
    (α : Fin Mout) :
    (upperBlockOp τ KpLo KpHi KnLo KnHi bLo bHi Vhi).1 α -
      (lowerBlockOp τ KpLo KpHi KnLo KnHi bLo bHi Vlo).1 α ≤
        (L + 2 * L * B) * ε + (∑ β : Fin Min, (KpHi α β + KnHi α β)) * gapIn := by
  have hterm_gap : ∀ (cLo cHi uLo uHi : ℝ),
      0 ≤ cLo → cLo ≤ cHi → 0 ≤ uHi - uLo → uHi - uLo ≤ gapIn → |uLo| ≤ B → |uHi| ≤ B →
      (cHi * posPart uHi - cLo * negPart uHi) - (cLo * posPart uLo - cHi * negPart uLo) ≤
        (cHi - cLo) * B + cHi * gapIn := by
    intro cLo cHi uLo uHi hc0 hcle hug0 hug huLo huHi
    have hrew : (cHi * posPart uHi - cLo * negPart uHi) - (cLo * posPart uLo - cHi * negPart uLo) =
        (cHi - cLo) * (negPart uHi + posPart uLo) + cHi * (uHi - uLo) := by
      calc (cHi * posPart uHi - cLo * negPart uHi) - (cLo * posPart uLo - cHi * negPart uLo)
          = (cHi - cLo) * (negPart uHi + posPart uLo) +
            cHi * ((posPart uHi - negPart uHi) - (posPart uLo - negPart uLo)) := by ring
        _ = (cHi - cLo) * (negPart uHi + posPart uLo) + cHi * (uHi - uLo) := by
            rw [posPart_sub_negPart, posPart_sub_negPart]
    have hnp : negPart uHi + posPart uLo ≤ B := by
      rcases le_total uHi 0 with hh | hh
      · have hl : uLo ≤ 0 := by linarith
        rw [negPart_of_nonpos hh, posPart_of_nonpos hl, add_zero]
        linarith [(abs_le.mp huHi).1]
      · rcases le_total uLo 0 with hl | hl
        · rw [negPart_of_nonneg hh, posPart_of_nonpos hl, add_zero]; exact hB
        · rw [negPart_of_nonneg hh, posPart_of_nonneg hl, zero_add]
          exact le_trans (le_abs_self uLo) huLo
    rw [hrew]
    exact add_le_add (mul_le_mul_of_nonneg_left hnp (sub_nonneg.mpr hcle))
      (mul_le_mul_of_nonneg_left hug (le_trans hc0 hcle))
  dsimp only [upperBlockOp, lowerBlockOp]
  have harg_le :
      (bHi α + ∑ β : Fin Min,
        (KpHi α β * posPart (Vhi.1 β) - KpLo α β * negPart (Vhi.1 β) +
         KnHi α β * posPart (Vhi.2 β) - KnLo α β * negPart (Vhi.2 β))) -
      (bLo α + ∑ β : Fin Min,
        (KpLo α β * posPart (Vlo.1 β) - KpHi α β * negPart (Vlo.1 β) +
         KnLo α β * posPart (Vlo.2 β) - KnHi α β * negPart (Vlo.2 β))) ≤
      (L + 2 * L * B) * ε + (∑ β : Fin Min, (KpHi α β + KnHi α β)) * gapIn := by
    have hdiff_eq :
        (bHi α + ∑ β : Fin Min,
          (KpHi α β * posPart (Vhi.1 β) - KpLo α β * negPart (Vhi.1 β) +
           KnHi α β * posPart (Vhi.2 β) - KnLo α β * negPart (Vhi.2 β))) -
        (bLo α + ∑ β : Fin Min,
          (KpLo α β * posPart (Vlo.1 β) - KpHi α β * negPart (Vlo.1 β) +
           KnLo α β * posPart (Vlo.2 β) - KnHi α β * negPart (Vlo.2 β))) =
        (bHi α - bLo α) + ∑ β : Fin Min,
          (((KpHi α β * posPart (Vhi.1 β) - KpLo α β * negPart (Vhi.1 β)) -
            (KpLo α β * posPart (Vlo.1 β) - KpHi α β * negPart (Vlo.1 β))) +
           ((KnHi α β * posPart (Vhi.2 β) - KnLo α β * negPart (Vhi.2 β)) -
            (KnLo α β * posPart (Vlo.2 β) - KnHi α β * negPart (Vlo.2 β)))) := by
      have hs := (Finset.sum_sub_distrib (s := Finset.univ)
        (f := fun β : Fin Min =>
          KpHi α β * posPart (Vhi.1 β) - KpLo α β * negPart (Vhi.1 β) +
          KnHi α β * posPart (Vhi.2 β) - KnLo α β * negPart (Vhi.2 β))
        (g := fun β : Fin Min =>
          KpLo α β * posPart (Vlo.1 β) - KpHi α β * negPart (Vlo.1 β) +
          KnLo α β * posPart (Vlo.2 β) - KnHi α β * negPart (Vlo.2 β))).symm
      have hc : ∑ β : Fin Min,
          ((KpHi α β * posPart (Vhi.1 β) - KpLo α β * negPart (Vhi.1 β) +
            KnHi α β * posPart (Vhi.2 β) - KnLo α β * negPart (Vhi.2 β)) -
           (KpLo α β * posPart (Vlo.1 β) - KpHi α β * negPart (Vlo.1 β) +
            KnLo α β * posPart (Vlo.2 β) - KnHi α β * negPart (Vlo.2 β))) =
          ∑ β : Fin Min,
            (((KpHi α β * posPart (Vhi.1 β) - KpLo α β * negPart (Vhi.1 β)) -
              (KpLo α β * posPart (Vlo.1 β) - KpHi α β * negPart (Vlo.1 β))) +
             ((KnHi α β * posPart (Vhi.2 β) - KnLo α β * negPart (Vhi.2 β)) -
              (KnLo α β * posPart (Vlo.2 β) - KnHi α β * negPart (Vlo.2 β)))) := by
        apply Finset.sum_congr rfl; intro β _; ring
      linarith
    rw [hdiff_eq]
    have hsum_le : ∑ β : Fin Min,
        (((KpHi α β * posPart (Vhi.1 β) - KpLo α β * negPart (Vhi.1 β)) -
          (KpLo α β * posPart (Vlo.1 β) - KpHi α β * negPart (Vlo.1 β))) +
         ((KnHi α β * posPart (Vhi.2 β) - KnLo α β * negPart (Vhi.2 β)) -
          (KnLo α β * posPart (Vlo.2 β) - KnHi α β * negPart (Vlo.2 β)))) ≤
        2 * L * B * ε + (∑ β : Fin Min, (KpHi α β + KnHi α β)) * gapIn := by
      calc _ ≤ ∑ β : Fin Min,
            (((KpHi α β - KpLo α β) * B + KpHi α β * gapIn) +
             ((KnHi α β - KnLo α β) * B + KnHi α β * gapIn)) := by
            apply Finset.sum_le_sum; intro β _
            exact add_le_add
              (hterm_gap _ _ _ _ (hKp0 α β) (hKp_le α β) (hV_gap β).1 (hV_gap β).2.1
                (hV_bound β).1 (hV_bound β).2.1)
              (hterm_gap _ _ _ _ (hKn0 α β) (hKn_le α β) (hV_gap β).2.2.1 (hV_gap β).2.2.2
                (hV_bound β).2.2.1 (hV_bound β).2.2.2)
        _ ≤ ∑ β : Fin Min,
            ((L * μ β * ε * B + L * μ β * ε * B) + (KpHi α β + KnHi α β) * gapIn) := by
            apply Finset.sum_le_sum; intro β _
            have h1 := mul_le_mul_of_nonneg_right (hKp_lip α β) hB
            have h2 := mul_le_mul_of_nonneg_right (hKn_lip α β) hB
            linarith
        _ = (∑ β : Fin Min, 2 * L * B * ε * μ β) +
            (∑ β : Fin Min, (KpHi α β + KnHi α β) * gapIn) := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro β _; ring
        _ = 2 * L * B * ε + (∑ β : Fin Min, (KpHi α β + KnHi α β)) * gapIn := by
            rw [← Finset.mul_sum, hμ_sum, mul_one, ← Finset.sum_mul]
    linarith [hb_lip α]
  have harg_le_dir :
      bLo α + ∑ β : Fin Min,
        (KpLo α β * posPart (Vlo.1 β) - KpHi α β * negPart (Vlo.1 β) +
         KnLo α β * posPart (Vlo.2 β) - KnHi α β * negPart (Vlo.2 β)) ≤
      bHi α + ∑ β : Fin Min,
        (KpHi α β * posPart (Vhi.1 β) - KpLo α β * negPart (Vhi.1 β) +
         KnHi α β * posPart (Vhi.2 β) - KnLo α β * negPart (Vhi.2 β)) := by
    have hmono : ∀ β : Fin Min,
        (KpLo α β * posPart (Vlo.1 β) - KpHi α β * negPart (Vlo.1 β)) ≤
        (KpHi α β * posPart (Vhi.1 β) - KpLo α β * negPart (Vhi.1 β)) := by
      intro β
      have h1 := scalar_interval_lower_bound (hKp0 α β) (le_refl _) (hKp_le α β) (le_refl (Vlo.1 β))
      have h2 := scalar_interval_upper_bound (hKp0 α β) (le_refl _) (hKp_le α β)
        (by linarith [(hV_gap β).1] : Vlo.1 β ≤ Vhi.1 β)
      linarith
    have hmono2 : ∀ β : Fin Min,
        (KnLo α β * posPart (Vlo.2 β) - KnHi α β * negPart (Vlo.2 β)) ≤
        (KnHi α β * posPart (Vhi.2 β) - KnLo α β * negPart (Vhi.2 β)) := by
      intro β
      have h1 := scalar_interval_lower_bound (hKn0 α β) (le_refl _) (hKn_le α β) (le_refl (Vlo.2 β))
      have h2 := scalar_interval_upper_bound (hKn0 α β) (le_refl _) (hKn_le α β)
        (by linarith [(hV_gap β).2.2.1] : Vlo.2 β ≤ Vhi.2 β)
      linarith
    have hsum_ge :
        ∑ β : Fin Min,
          (KpLo α β * posPart (Vlo.1 β) - KpHi α β * negPart (Vlo.1 β) +
           KnLo α β * posPart (Vlo.2 β) - KnHi α β * negPart (Vlo.2 β)) ≤
        ∑ β : Fin Min,
          (KpHi α β * posPart (Vhi.1 β) - KpLo α β * negPart (Vhi.1 β) +
           KnHi α β * posPart (Vhi.2 β) - KnLo α β * negPart (Vhi.2 β)) := by
      apply Finset.sum_le_sum; intro β _
      linarith [hmono β, hmono2 β]
    linarith [hb_le α]
  exact (phi_sub_le_sub hτ harg_le_dir).trans harg_le

/-- **Theorem 4.3(ii), downward discount renormalization (Eq. (4.7), finite partition + strict iff):**
Block-averaging signed kernels never increases the row discount `γ̃_α ≤ (1/w_α) ∑_{i ∈ B_α} μ_i γ_i`,
with strict inequality iff some block pair `(α, β)` contains both positive and negative
entries with strictly positive weight. -/
theorem downward_discount_renormalization_finite {kOut kIn Mout Min : ℕ}
    (blockOut : Fin kOut → Fin Mout) (blockIn : Fin kIn → Fin Min)
    (μ : Fin kOut → ℝ) (ν : Fin kIn → ℝ) (K : Fin kOut → Fin kIn → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (hν : ∀ j, 0 ≤ ν j)
    (α : Fin Mout)
    (hwα : 0 < ∑ i ∈ Finset.univ.filter (fun i => blockOut i = α), μ i)
    (hwβ : ∀ β : Fin Min, 0 < ∑ j ∈ Finset.univ.filter (fun j => blockIn j = β), ν j) :
    let Bα := Finset.univ.filter (fun i => blockOut i = α)
    let wα := ∑ i ∈ Bα, μ i
    let Bβ : Fin Min → Finset (Fin kIn) := fun β => Finset.univ.filter (fun j => blockIn j = β)
    let wβ : Fin Min → ℝ := fun β => ∑ j ∈ Bβ β, ν j
    let Ktilde : Fin Min → ℝ := fun β =>
      (wα * wβ β)⁻¹ * ∑ i ∈ Bα, ∑ j ∈ Bβ β, μ i * ν j * K i j
    let γtilde : ℝ := ∑ β : Fin Min, wβ β * |Ktilde β|
    let γavg : ℝ := wα⁻¹ * ∑ i ∈ Bα, μ i * ∑ j : Fin kIn, ν j * |K i j|
    γtilde ≤ γavg ∧
    (γtilde < γavg ↔ ∃ β : Fin Min,
      (∃ i₁ ∈ Bα, ∃ j₁ ∈ Bβ β, 0 < μ i₁ * ν j₁ ∧ 0 < K i₁ j₁) ∧
      (∃ i₂ ∈ Bα, ∃ j₂ ∈ Bβ β, 0 < μ i₂ * ν j₂ ∧ K i₂ j₂ < 0)) := by
  intro Bα wα Bβ wβ Ktilde γtilde γavg
  have hterm_eq : ∀ β : Fin Min,
      wβ β * |Ktilde β| = wα⁻¹ * |∑ i ∈ Bα, ∑ j ∈ Bβ β, μ i * ν j * K i j| := by
    intro β
    dsimp only [Ktilde]
    have hpos : 0 < wα * wβ β := mul_pos hwα (hwβ β)
    rw [abs_mul, abs_of_pos (inv_pos.mpr hpos), mul_inv]
    have hne : wβ β ≠ 0 := ne_of_gt (hwβ β)
    field_simp
  have hγavg_eq : γavg =
      wα⁻¹ * ∑ β : Fin Min, ∑ i ∈ Bα, ∑ j ∈ Bβ β, |μ i * ν j * K i j| := by
    dsimp only [γavg]
    congr 1
    have hpart : ∀ i : Fin kOut,
        ∑ j : Fin kIn, ν j * |K i j| = ∑ β : Fin Min, ∑ j ∈ Bβ β, ν j * |K i j| := fun i =>
      (Finset.sum_fiberwise_of_maps_to (g := blockIn)
        (fun j _ => Finset.mem_univ (blockIn j)) (fun j => ν j * |K i j|)).symm
    have h1 : ∑ i ∈ Bα, μ i * ∑ j : Fin kIn, ν j * |K i j| =
        ∑ i ∈ Bα, ∑ β : Fin Min, ∑ j ∈ Bβ β, |μ i * ν j * K i j| := by
      apply Finset.sum_congr rfl; intro i _
      rw [hpart i, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro β _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _
      rw [abs_mul, abs_mul, abs_of_nonneg (hμ i), abs_of_nonneg (hν j)]
      ring
    rw [h1, Finset.sum_comm]
  have hγtilde_eq : γtilde =
      wα⁻¹ * ∑ β : Fin Min, |∑ i ∈ Bα, ∑ j ∈ Bβ β, μ i * ν j * K i j| := by
    dsimp only [γtilde]
    simp_rw [hterm_eq]
    rw [← Finset.mul_sum]
  have hpair_le : ∀ β : Fin Min,
      |∑ i ∈ Bα, ∑ j ∈ Bβ β, μ i * ν j * K i j| ≤
        ∑ i ∈ Bα, ∑ j ∈ Bβ β, |μ i * ν j * K i j| := by
    intro β
    calc |∑ i ∈ Bα, ∑ j ∈ Bβ β, μ i * ν j * K i j|
        ≤ ∑ i ∈ Bα, |∑ j ∈ Bβ β, μ i * ν j * K i j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Bα, ∑ j ∈ Bβ β, |μ i * ν j * K i j| :=
          Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
  have hle : γtilde ≤ γavg := by
    rw [hγtilde_eq, hγavg_eq]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun β _ => hpair_le β)
      (le_of_lt (inv_pos.mpr hwα))
  refine ⟨hle, ?_⟩
  have hpair_lt_iff : ∀ β : Fin Min,
      |∑ i ∈ Bα, ∑ j ∈ Bβ β, μ i * ν j * K i j| <
        ∑ i ∈ Bα, ∑ j ∈ Bβ β, |μ i * ν j * K i j| ↔
      (∃ i₁ ∈ Bα, ∃ j₁ ∈ Bβ β, 0 < μ i₁ * ν j₁ ∧ 0 < K i₁ j₁) ∧
      (∃ i₂ ∈ Bα, ∃ j₂ ∈ Bβ β, 0 < μ i₂ * ν j₂ ∧ K i₂ j₂ < 0) := by
    intro β
    set S := ∑ i ∈ Bα, ∑ j ∈ Bβ β, μ i * ν j * K i j
    set A := ∑ i ∈ Bα, ∑ j ∈ Bβ β, |μ i * ν j * K i j|
    have hprod_eq : S = ∑ p ∈ Bα ×ˢ Bβ β, μ p.1 * ν p.2 * K p.1 p.2 :=
      (Finset.sum_product Bα (Bβ β) (fun p => μ p.1 * ν p.2 * K p.1 p.2)).symm
    have hprod_abs : A = ∑ p ∈ Bα ×ˢ Bβ β, |μ p.1 * ν p.2 * K p.1 p.2| :=
      (Finset.sum_product Bα (Bβ β) (fun p => |μ p.1 * ν p.2 * K p.1 p.2|)).symm
    constructor
    · intro hlt
      constructor
      · by_contra hno
        push Not at hno
        have hall : ∀ p ∈ Bα ×ˢ Bβ β, μ p.1 * ν p.2 * K p.1 p.2 ≤ 0 := by
          intro p hp
          rcases Finset.mem_product.mp hp with ⟨hi, hj⟩
          rcases eq_or_lt_of_le (mul_nonneg (hμ p.1) (hν p.2)) with h0 | hpos
          · rw [← h0, zero_mul]
          · exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hpos) (hno p.1 hi p.2 hj hpos)
        have hS_nonpos : S ≤ 0 := by
          rw [hprod_eq]; exact Finset.sum_nonpos hall
        have hA_eq : A = -S := by
          rw [hprod_abs, hprod_eq, ← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl; intro p hp
          exact abs_of_nonpos (hall p hp)
        rw [abs_of_nonpos hS_nonpos] at hlt
        linarith
      · by_contra hno
        push Not at hno
        have hall : ∀ p ∈ Bα ×ˢ Bβ β, 0 ≤ μ p.1 * ν p.2 * K p.1 p.2 := by
          intro p hp
          rcases Finset.mem_product.mp hp with ⟨hi, hj⟩
          rcases eq_or_lt_of_le (mul_nonneg (hμ p.1) (hν p.2)) with h0 | hpos
          · rw [← h0, zero_mul]
          · exact mul_nonneg (le_of_lt hpos) (hno p.1 hi p.2 hj hpos)
        have hS_nonneg : 0 ≤ S := by
          rw [hprod_eq]; exact Finset.sum_nonneg hall
        have hA_eq : A = S := by
          rw [hprod_abs, hprod_eq]
          apply Finset.sum_congr rfl; intro p hp
          exact abs_of_nonneg (hall p hp)
        rw [abs_of_nonneg hS_nonneg] at hlt
        linarith
    · rintro ⟨⟨i₁, hi₁, j₁, hj₁, hw₁, hK₁⟩, ⟨i₂, hi₂, j₂, hj₂, hw₂, hK₂⟩⟩
      have hpos₁ : 0 < μ i₁ * ν j₁ * K i₁ j₁ := mul_pos hw₁ hK₁
      have hneg₂ : μ i₂ * ν j₂ * K i₂ j₂ < 0 := mul_neg_of_pos_of_neg hw₂ hK₂
      have hlt_plus : S < A := by
        rw [hprod_eq, hprod_abs]
        apply Finset.sum_lt_sum (fun p _ => le_abs_self _)
        refine ⟨(i₂, j₂), Finset.mem_product.mpr ⟨hi₂, hj₂⟩, ?_⟩
        rw [abs_of_neg hneg₂]; linarith
      have hlt_minus : -S < A := by
        rw [hprod_eq, hprod_abs, ← Finset.sum_neg_distrib]
        apply Finset.sum_lt_sum (fun p _ => neg_le_abs _)
        refine ⟨(i₁, j₁), Finset.mem_product.mpr ⟨hi₁, hj₁⟩, ?_⟩
        rw [abs_of_pos hpos₁]; linarith
      exact abs_lt.mpr ⟨by linarith, hlt_plus⟩
  rw [hγtilde_eq, hγavg_eq]
  have hmul_iff : ∀ a b : ℝ, wα⁻¹ * a < wα⁻¹ * b ↔ a < b := fun a b =>
    ⟨fun h => lt_of_mul_lt_mul_left h (le_of_lt (inv_pos.mpr hwα)),
     fun h => mul_lt_mul_of_pos_left h (inv_pos.mpr hwα)⟩
  rw [hmul_iff]
  constructor
  · intro hlt
    by_contra hall
    have heq : ∑ β : Fin Min, |∑ i ∈ Bα, ∑ j ∈ Bβ β, μ i * ν j * K i j| =
        ∑ β : Fin Min, ∑ i ∈ Bα, ∑ j ∈ Bβ β, |μ i * ν j * K i j| := by
      apply Finset.sum_congr rfl; intro β _
      rcases eq_or_lt_of_le (hpair_le β) with h | h
      · exact h
      · exact (hall ⟨β, (hpair_lt_iff β).mp h⟩).elim
    linarith
  · rintro ⟨β0, hβ0⟩
    exact Finset.sum_lt_sum (fun β _ => hpair_le β)
      ⟨β0, Finset.mem_univ β0, (hpair_lt_iff β0).mpr hβ0⟩

/-- **Theorem 4.3(ii), continuum integral form (Eq. (4.7)):**
For any measure space and measurable kernel `K`, `|∫ K| ≤ ∫ |K|` summed over blocks
yields downward discount renormalization. -/
theorem downward_discount_renormalization_integral {Ω : Type*} [MeasurableSpace Ω]
    {M : ℕ} (μ : Fin M → Measure Ω) (K : Ω → ℝ) :
    ∑ β : Fin M, |∫ ω, K ω ∂(μ β)| ≤ ∑ β : Fin M, ∫ ω, |K ω| ∂(μ β) := by
  apply Finset.sum_le_sum; intro β _
  simpa only [Real.norm_eq_abs] using MeasureTheory.norm_integral_le_integral_norm (f := K) (μ := μ β)

end RGShapleyBellman
