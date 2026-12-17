import RGShapleyBellman.Basic
import RGShapleyBellman.FeatureRG
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.NormNum

/-!
# Critical Gaussian Softplus RG Flow and Exact `ζ(3)` Beta Function

Formalizes Theorem 5.3 (`thm:zeta3-rg`) of *Renormalization Group and Mean-Field
Scaling for the ReLU and Softplus Shapley–Bellman Equations*:
- Dirichlet `ζ(s)` and alternating `η(s) = (1 - 2^{1-s}) ζ(s)` series identities.
- Pointwise symmetric decomposition of `φ_{τ̃}(τ̃ w)² + φ_{τ̃}(-τ̃ w)²` and the exact
  Gaussian Softplus integral representation (Eq. (5.4)).
- Exact evaluations `I₁ = ∫₀^∞ w log(1 + e^{-w}) dw = (3/4) ζ(3)`,
  `I₁ + I₂ = ζ(3)`, and `I₂ = ∫₀^∞ [log(1 + e^{-w})]² dw = (1/4) ζ(3)` (Eq. (5.5)).
- Exact two-sided bounds on `C₅ ∈ ((45/8) ζ(5), (45/8) ζ(5) + 1/4)` and on the
  variance recursion `q_{t+1}` (Eq. (5.6)).
- Sharp `t^{2/3}` growth of `q_t` and `t^{-1/3}` algebraic self-cooling of
  `τ̃_t = τ / √q_t` with `O(t^{-2/3})` relative error (Eq. (5.7)).
-/

namespace RGShapleyBellman

open scoped BigOperators
open Filter Topology MeasureTheory

/-! ### Riemann zeta values `ζ(s)` and Dirichlet eta identity -/

/-- Positive-integer Riemann zeta series `ζ(s) = ∑_{n=0}^∞ (n + 1)^{-s}`. -/
noncomputable def zetaReal (s : ℕ) : ℝ :=
  ∑' n : ℕ, (1 : ℝ) / ((n + 1 : ℝ) ^ s)

lemma zetaReal_summable {s : ℕ} (hs : 1 < s) :
    Summable (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℝ) ^ s)) := by
  have h := Real.summable_one_div_nat_pow.mpr hs
  have hshift := (summable_nat_add_iff 1).mpr h
  refine hshift.congr fun n => ?_
  push_cast
  rfl

lemma zetaReal_pos {s : ℕ} (hs : 1 < s) : 0 < zetaReal s := by
  unfold zetaReal
  have hsum := zetaReal_summable hs
  have h0 := hsum.le_tsum 0 (fun n _ => by positivity)
  have hpos : (0 : ℝ) < (1 : ℝ) / (((0 : ℕ) : ℝ) + 1) ^ s := by positivity
  exact lt_of_lt_of_le hpos h0

lemma dirichlet_eta_summable {s : ℕ} (hs : 1 < s) :
    Summable (fun n : ℕ => (-1 : ℝ) ^ n / ((n + 1 : ℝ) ^ s)) := by
  refine Summable.of_norm_bounded (zetaReal_summable hs) fun n => ?_
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos (by positivity : (0 : ℝ) < (n + 1 : ℝ) ^ s)]

/-- Alternating Dirichlet eta identity: `∑_{n=0}^∞ (-1)^n / (n+1)^s = (1 - 2 / 2^s) ζ(s)`. -/
theorem dirichlet_eta_eq_zetaReal {s : ℕ} (hs : 1 < s) :
    ∑' n : ℕ, (-1 : ℝ) ^ n / ((n + 1 : ℝ) ^ s) = (1 - 2 / (2 : ℝ) ^ s) * zetaReal s := by
  let f : ℕ → ℝ := fun n => (1 : ℝ) / ((n + 1 : ℝ) ^ s)
  let g : ℕ → ℝ := fun n => (-1 : ℝ) ^ n / ((n + 1 : ℝ) ^ s)
  have hf : Summable f := zetaReal_summable hs
  have hg : Summable g := dirichlet_eta_summable hs
  have h2_inj : Function.Injective (fun k : ℕ => 2 * k) := fun a b h => by dsimp only at h; omega
  have h21_inj : Function.Injective (fun k : ℕ => 2 * k + 1) := fun a b h => by dsimp only at h; omega
  have hf_even : Summable (fun k => f (2 * k)) := hf.comp_injective h2_inj
  have hf_odd : Summable (fun k => f (2 * k + 1)) := hf.comp_injective h21_inj
  have hg_even : Summable (fun k => g (2 * k)) := hg.comp_injective h2_inj
  have hg_odd : Summable (fun k => g (2 * k + 1)) := hg.comp_injective h21_inj
  have hsf := tsum_even_add_odd hf_even hf_odd
  have hsg := tsum_even_add_odd hg_even hg_odd
  have heven_eq : (∑' k, g (2 * k)) = ∑' k, f (2 * k) := by
    congr 1; funext k
    dsimp only [f, g]
    rw [pow_mul, neg_one_sq, one_pow]
  have hf_odd_eq : (∑' k, f (2 * k + 1)) = (1 / (2 : ℝ) ^ s) * zetaReal s := by
    have hpt : (fun k : ℕ => f (2 * k + 1)) = fun k => (1 / (2 : ℝ) ^ s) * f k := by
      funext k
      dsimp only [f]
      have harg : ((2 * k + 1 : ℕ) : ℝ) + 1 = 2 * ((k : ℝ) + 1) := by push_cast; ring
      rw [harg, mul_pow]
      ring
    rw [hpt, tsum_mul_left]
    rfl
  have hg_odd_eq : (∑' k, g (2 * k + 1)) = -((1 / (2 : ℝ) ^ s) * zetaReal s) := by
    have hpt : (fun k : ℕ => g (2 * k + 1)) = fun k => -f (2 * k + 1) := by
      funext k
      dsimp only [f, g]
      rw [pow_succ, pow_mul, neg_one_sq, one_pow]
      ring
    rw [hpt, tsum_neg, hf_odd_eq]
  change ∑' n, g n = (1 - 2 / (2 : ℝ) ^ s) * ∑' n, f n
  have hzeta : zetaReal s = ∑' n, f n := rfl
  rw [← hsg, heven_eq, hg_odd_eq, hzeta]
  rw [hzeta] at hf_odd_eq
  have hrhs : (1 - 2 / (2 : ℝ) ^ s) * ∑' n, f n =
      (∑' n, f n) - 2 * ((1 / (2 : ℝ) ^ s) * ∑' n, f n) := by ring
  linarith

/-! ### Elementary interval-integral helpers and alternating Mercator remainder -/

private lemma finset_sum_intervalIntegral {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hint : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, (∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    simp_rw [Finset.sum_insert hi]
    have ht_sub : ∀ j ∈ t, IntervalIntegrable (f j) volume a b :=
      fun j hj => hint j (Finset.mem_insert_of_mem hj)
    have ht_int : IntervalIntegrable (fun x => ∑ j ∈ t, f j x) volume a b := by
      clear ih hi hint i
      induction t using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact continuous_const.intervalIntegrable a b
      | @insert j u hj ihu =>
        simp_rw [Finset.sum_insert hj]
        exact (ht_sub j (Finset.mem_insert_self j u)).add
          (ihu fun k hk => ht_sub k (Finset.mem_insert_of_mem hk))
    have hi_int : IntervalIntegrable (f i) volume a b := hint i (Finset.mem_insert_self i t)
    rw [intervalIntegral.integral_add hi_int ht_int, ih ht_sub]

private lemma pow_succ_le_self_of_le_one {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ∀ k : ℕ, a ^ (k + 1) ≤ a
  | 0 => by rw [pow_one]
  | k + 1 => by
    rw [pow_succ]
    calc a ^ (k + 1) * a ≤ a * a := mul_le_mul_of_nonneg_right (pow_succ_le_self_of_le_one ha0 ha1 k) ha0
      _ ≤ a * 1 := mul_le_mul_of_nonneg_left ha1 ha0
      _ = a := mul_one a

private lemma integral_w_exp_neg {a : ℝ} (ha : 0 < a) (R : ℝ) :
    ∫ w in (0 : ℝ)..R, w * Real.exp (-(a * w)) =
      1 / a ^ 2 - (a * R + 1) / a ^ 2 * Real.exp (-(a * R)) := by
  let F : ℝ → ℝ := fun w => -(a * w + 1) / a ^ 2 * Real.exp (-(a * w))
  have hderiv : ∀ w : ℝ, HasDerivAt F (w * Real.exp (-(a * w))) w := by
    intro w
    have h1 : HasDerivAt (fun x : ℝ => -(a * x + 1) / a ^ 2) (-a / a ^ 2) w := by
      have hl : HasDerivAt (fun x : ℝ => a * x + 1) a w := by
        refine (((hasDerivAt_id w).const_mul a).add (hasDerivAt_const w (1 : ℝ))).congr_deriv ?_
        ring
      exact hl.neg.div_const (a ^ 2)
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-(a * x))) (Real.exp (-(a * w)) * (-a)) w := by
      have hl : HasDerivAt (fun x : ℝ => -(a * x)) (-a) w := by
        refine (((hasDerivAt_id w).const_mul a).neg).congr_deriv ?_
        ring
      exact hl.exp
    refine (h1.mul h2).congr_deriv ?_
    have hane : a ≠ 0 := ne_of_gt ha
    field_simp [hane]; ring
  have hcont : Continuous (fun w : ℝ => w * Real.exp (-(a * w))) :=
    continuous_id.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun w _ => hderiv w)
    (hcont.intervalIntegrable 0 R)
  rw [hftc]
  dsimp only [F]
  rw [mul_zero, neg_zero, zero_add, Real.exp_zero, mul_one]
  ring

private lemma integral_w2_exp_neg {a : ℝ} (ha : 0 < a) (R : ℝ) :
    ∫ w in (0 : ℝ)..R, w ^ 2 * Real.exp (-(a * w)) =
      2 / a ^ 3 - (a ^ 2 * R ^ 2 + 2 * a * R + 2) / a ^ 3 * Real.exp (-(a * R)) := by
  let F : ℝ → ℝ := fun w => -(a ^ 2 * w ^ 2 + 2 * a * w + 2) / a ^ 3 * Real.exp (-(a * w))
  have hderiv : ∀ w : ℝ, HasDerivAt F (w ^ 2 * Real.exp (-(a * w))) w := by
    intro w
    have hp : HasDerivAt (fun x : ℝ => a ^ 2 * x ^ 2 + 2 * a * x + 2)
        (2 * a ^ 2 * w + 2 * a) w := by
      have hsq : HasDerivAt (fun x : ℝ => a ^ 2 * x ^ 2) (a ^ 2 * (2 * w)) w := by
        refine ((hasDerivAt_pow 2 w).const_mul (a ^ 2)).congr_deriv ?_
        push_cast; ring
      have hlin : HasDerivAt (fun x : ℝ => 2 * a * x) (2 * a) w := by
        refine ((hasDerivAt_id w).const_mul (2 * a)).congr_deriv ?_
        ring
      refine ((hsq.add hlin).add (hasDerivAt_const w (2 : ℝ))).congr_deriv ?_
      ring
    have h1 : HasDerivAt (fun x : ℝ => -(a ^ 2 * x ^ 2 + 2 * a * x + 2) / a ^ 3)
        (-(2 * a ^ 2 * w + 2 * a) / a ^ 3) w := hp.neg.div_const (a ^ 3)
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-(a * x))) (Real.exp (-(a * w)) * (-a)) w := by
      have hl : HasDerivAt (fun x : ℝ => -(a * x)) (-a) w := by
        refine (((hasDerivAt_id w).const_mul a).neg).congr_deriv ?_
        ring
      exact hl.exp
    refine (h1.mul h2).congr_deriv ?_
    have hane : a ≠ 0 := ne_of_gt ha
    field_simp [hane]; ring
  have hcont : Continuous (fun w : ℝ => w ^ 2 * Real.exp (-(a * w))) :=
    (continuous_id.pow 2).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun w _ => hderiv w)
    (hcont.intervalIntegrable 0 R)
  rw [hftc]
  dsimp only [F]
  simp only [pow_two, mul_zero, neg_zero, add_zero, zero_add, Real.exp_zero, mul_one]
  ring

private lemma integral_w3_exp_neg {a : ℝ} (ha : 0 < a) (R : ℝ) :
    ∫ w in (0 : ℝ)..R, w ^ 3 * Real.exp (-(a * w)) =
      6 / a ^ 4 - (a ^ 3 * R ^ 3 + 3 * a ^ 2 * R ^ 2 + 6 * a * R + 6) / a ^ 4 * Real.exp (-(a * R)) := by
  let F : ℝ → ℝ := fun w =>
    -(a ^ 3 * w ^ 3 + 3 * a ^ 2 * w ^ 2 + 6 * a * w + 6) / a ^ 4 * Real.exp (-(a * w))
  have hderiv : ∀ w : ℝ, HasDerivAt F (w ^ 3 * Real.exp (-(a * w))) w := by
    intro w
    have hp : HasDerivAt (fun x : ℝ => a ^ 3 * x ^ 3 + 3 * a ^ 2 * x ^ 2 + 6 * a * x + 6)
        (3 * a ^ 3 * w ^ 2 + 6 * a ^ 2 * w + 6 * a) w := by
      have h3 : HasDerivAt (fun x : ℝ => a ^ 3 * x ^ 3) (a ^ 3 * (3 * w ^ 2)) w := by
        refine ((hasDerivAt_pow 3 w).const_mul (a ^ 3)).congr_deriv ?_
        push_cast; ring
      have h2 : HasDerivAt (fun x : ℝ => 3 * a ^ 2 * x ^ 2) (3 * a ^ 2 * (2 * w)) w := by
        refine ((hasDerivAt_pow 2 w).const_mul (3 * a ^ 2)).congr_deriv ?_
        push_cast; ring
      have h1 : HasDerivAt (fun x : ℝ => 6 * a * x) (6 * a) w := by
        refine ((hasDerivAt_id w).const_mul (6 * a)).congr_deriv ?_
        ring
      refine (((h3.add h2).add h1).add (hasDerivAt_const w (6 : ℝ))).congr_deriv ?_
      ring
    have h1 : HasDerivAt (fun x : ℝ => -(a ^ 3 * x ^ 3 + 3 * a ^ 2 * x ^ 2 + 6 * a * x + 6) / a ^ 4)
        (-(3 * a ^ 3 * w ^ 2 + 6 * a ^ 2 * w + 6 * a) / a ^ 4) w := hp.neg.div_const (a ^ 4)
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-(a * x))) (Real.exp (-(a * w)) * (-a)) w := by
      have hl : HasDerivAt (fun x : ℝ => -(a * x)) (-a) w := by
        refine (((hasDerivAt_id w).const_mul a).neg).congr_deriv ?_
        ring
      exact hl.exp
    refine (h1.mul h2).congr_deriv ?_
    have hane : a ≠ 0 := ne_of_gt ha
    field_simp [hane]; ring
  have hcont : Continuous (fun w : ℝ => w ^ 3 * Real.exp (-(a * w))) :=
    (continuous_id.pow 3).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun w _ => hderiv w)
    (hcont.intervalIntegrable 0 R)
  rw [hftc]
  dsimp only [F]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, neg_zero, zero_add,
    Real.exp_zero, mul_one]
  ring

private lemma log_one_add_alternating_err {x : ℝ} (hx : 0 ≤ x) (N : ℕ) :
    |Real.log (1 + x) - ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n / (n + 1 : ℝ) * x ^ (n + 1)| ≤
      x ^ (N + 1) / (N + 1 : ℝ) := by
  have hgeom : ∀ t : ℝ, 0 ≤ t →
      (1 + t)⁻¹ - ∑ n ∈ Finset.range N, (-t) ^ n = (-t) ^ N / (1 + t) := by
    intro t ht
    have hne : 1 + t ≠ 0 := by linarith
    induction N with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero]
      field_simp [hne]
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have h1 : (1 + t)⁻¹ - ((∑ n ∈ Finset.range k, (-t) ^ n) + (-t) ^ k) =
          ((1 + t)⁻¹ - ∑ n ∈ Finset.range k, (-t) ^ n) - (-t) ^ k := by ring
      rw [h1, ih, pow_succ]
      field_simp [hne]
      ring
  have hcont_rem : ContinuousOn (fun t : ℝ => (-t) ^ N / (1 + t)) (Set.uIcc 0 x) := by
    refine ContinuousOn.div ((continuous_neg.pow N).continuousOn)
      (continuous_const.add continuous_id).continuousOn ?_
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    linarith [ht.1]
  have hftc_lhs : ∫ t in (0 : ℝ)..x, ((1 + t)⁻¹ - ∑ n ∈ Finset.range N, (-t) ^ n) =
      Real.log (1 + x) - ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n / (n + 1 : ℝ) * x ^ (n + 1) := by
    let G : ℝ → ℝ := fun t =>
      Real.log (1 + t) - ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n / (n + 1 : ℝ) * t ^ (n + 1)
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) x,
        HasDerivAt G ((1 + t)⁻¹ - ∑ n ∈ Finset.range N, (-t) ^ n) t := by
      intro t ht
      rw [Set.uIcc_of_le hx] at ht
      have hlog : HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 + t)⁻¹ t := by
        have h1 : HasDerivAt (fun y : ℝ => 1 + y) 1 t := by
          refine ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).congr_deriv ?_
          ring
        have h2 := h1.log (by linarith [ht.1] : 1 + t ≠ 0)
        refine h2.congr_deriv ?_
        rw [one_div]
      have hsum : HasDerivAt
          (fun y : ℝ => ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n / (n + 1 : ℝ) * y ^ (n + 1))
          (∑ n ∈ Finset.range N, (-t) ^ n) t := by
        have hterm : ∀ n ∈ Finset.range N,
            HasDerivAt (fun y : ℝ => (-1 : ℝ) ^ n / (n + 1 : ℝ) * y ^ (n + 1)) ((-t) ^ n) t := by
          intro n _
          have hp := (hasDerivAt_pow (n + 1) t).const_mul ((-1 : ℝ) ^ n / (n + 1 : ℝ))
          refine hp.congr_deriv ?_
          have hne : (n : ℝ) + 1 ≠ 0 := by positivity
          have hpow : (-t) ^ n = (-1 : ℝ) ^ n * t ^ n := by rw [← mul_pow]; ring_nf
          rw [hpow]
          simp only [Nat.add_one_sub_one]
          push_cast
          rw [← mul_assoc, div_mul_cancel₀ _ hne]
        simpa using HasDerivAt.fun_sum hterm
      exact hlog.sub hsum
    have hint : IntervalIntegrable (fun t : ℝ => (1 + t)⁻¹ - ∑ n ∈ Finset.range N, (-t) ^ n)
        volume 0 x := by
      refine ContinuousOn.intervalIntegrable ?_
      refine ContinuousOn.sub ?_ ?_
      · exact ContinuousOn.inv₀ (continuous_const.add continuous_id).continuousOn
          fun t ht => by rw [Set.uIcc_of_le hx] at ht; linarith [ht.1]
      · exact (continuous_finsetSum _ fun n _ => continuous_neg.pow n).continuousOn
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    rw [h]
    dsimp only [G]
    simp only [add_zero, Real.log_one, zero_pow (Nat.succ_ne_zero _), mul_zero,
      Finset.sum_const_zero, sub_self, sub_zero]
  have heq_int : Real.log (1 + x) - ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n / (n + 1 : ℝ) * x ^ (n + 1) =
      ∫ t in (0 : ℝ)..x, (-t) ^ N / (1 + t) := by
    rw [← hftc_lhs]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    exact hgeom t ht.1
  have hpow_int : ∫ t in (0 : ℝ)..x, t ^ N = x ^ (N + 1) / (N + 1 : ℝ) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => t ^ (N + 1) / (N + 1 : ℝ))
      (f' := fun t : ℝ => t ^ N)
      (fun t _ => by
        have hp := (hasDerivAt_pow (N + 1) t).div_const (N + 1 : ℝ)
        refine hp.congr_deriv ?_
        have hne : (N : ℝ) + 1 ≠ 0 := by positivity
        simp only [Nat.add_one_sub_one]
        push_cast
        rw [mul_div_cancel_left₀ _ hne])
      ((continuous_id.pow N).intervalIntegrable 0 x)
    rw [h, zero_pow (Nat.succ_ne_zero N), zero_div, sub_zero]
  rw [heq_int, abs_le]
  have hint_rem : IntervalIntegrable (fun t : ℝ => (-t) ^ N / (1 + t)) volume 0 x :=
    hcont_rem.intervalIntegrable
  have hint_pow : IntervalIntegrable (fun t : ℝ => t ^ N) volume 0 x :=
    (continuous_id.pow N).intervalIntegrable 0 x
  constructor
  · have hneg_int : ∫ t in (0 : ℝ)..x, (-(t ^ N)) = -(x ^ (N + 1) / (N + 1 : ℝ)) := by
      rw [intervalIntegral.integral_neg, hpow_int]
    rw [← hneg_int]
    refine intervalIntegral.integral_mono_on hx hint_pow.neg hint_rem fun t ht => ?_
    have habs : |(-t) ^ N / (1 + t)| ≤ t ^ N := by
      rw [abs_div, abs_pow, abs_neg, abs_of_nonneg ht.1, abs_of_pos (by linarith [ht.1] : 0 < 1 + t)]
      exact div_le_self (pow_nonneg ht.1 N) (by linarith [ht.1])
    exact (abs_le.mp habs).1
  · rw [← hpow_int]
    refine intervalIntegral.integral_mono_on hx hint_rem hint_pow fun t ht => ?_
    have habs : |(-t) ^ N / (1 + t)| ≤ t ^ N := by
      rw [abs_div, abs_pow, abs_neg, abs_of_nonneg ht.1, abs_of_pos (by linarith [ht.1] : 0 < 1 + t)]
      exact div_le_self (pow_nonneg ht.1 N) (by linarith [ht.1])
    exact (abs_le.mp habs).2

/-! ### Theorem 5.3(i): Exact `ζ(3)` integrals `I₁`, `I₁ + I₂`, `I₂` (Eq. (5.5)) -/

/-- The critical Gaussian Softplus kernel `K(w) = w log(1 + e^{-w}) + [log(1 + e^{-w})]²`. -/
noncomputable def softplusKernel (w : ℝ) : ℝ :=
  w * Real.log (1 + Real.exp (-w)) + (Real.log (1 + Real.exp (-w))) ^ 2

lemma softplusKernel_continuous : Continuous softplusKernel := by
  unfold softplusKernel
  have hlog : Continuous (fun w : ℝ => Real.log (1 + Real.exp (-w))) :=
    Continuous.log (continuous_const.add (Real.continuous_exp.comp continuous_neg))
      fun w => by positivity
  exact (continuous_id.mul hlog).add (hlog.pow 2)

lemma softplusKernel_pos {w : ℝ} (hw : 0 ≤ w) : 0 < softplusKernel w := by
  unfold softplusKernel
  have hlog : 0 < Real.log (1 + Real.exp (-w)) :=
    Real.log_pos (by linarith [Real.exp_pos (-w)])
  have h1 : 0 ≤ w * Real.log (1 + Real.exp (-w)) := mul_nonneg hw (le_of_lt hlog)
  have h2 : 0 < (Real.log (1 + Real.exp (-w))) ^ 2 := sq_pos_of_pos hlog
  linarith

/-- Pointwise symmetric square identity underlying Eq. (5.4):
`φ_{τ̃}(τ̃ w)² + φ_{τ̃}(-τ̃ w)² = (τ̃ w)² + 2 τ̃² K(w)` for `τ̃ > 0, w ≥ 0`. -/
theorem softplus_sq_symm_decomp {t w : ℝ} (ht : 0 < t) (hw : 0 ≤ w) :
    phi t (t * w) ^ 2 + phi t (-(t * w)) ^ 2 = (t * w) ^ 2 + 2 * t ^ 2 * softplusKernel w := by
  have htne : t ≠ 0 := ne_of_gt ht
  have hpos_val : phi t (t * w) = t * w + t * Real.log (1 + Real.exp (-w)) := by
    have h := phi_sub_max_eq ht (t * w)
    have htw : 0 ≤ t * w := mul_nonneg (le_of_lt ht) hw
    rw [max_eq_right htw, abs_of_nonneg htw] at h
    have harg : -(t * w) / t = -w := by field_simp [htne]
    rw [harg] at h
    linarith
  have hneg_val : phi t (-(t * w)) = t * Real.log (1 + Real.exp (-w)) := by
    rw [phi_pos ht]
    have harg : -(t * w) / t = -w := by field_simp [htne]
    rw [harg]
  rw [hpos_val, hneg_val]
  unfold softplusKernel
  ring

/-- **Theorem 5.3(i), first moment `I₁ = ∫₀^∞ w log(1 + e^{-w}) dw = (3/4) ζ(3)` (Eq. (5.5)).** -/
theorem integral_w_log_one_add_exp_neg :
    Tendsto (fun R : ℝ => ∫ w in (0 : ℝ)..R, w * Real.log (1 + Real.exp (-w)))
      atTop (𝓝 ((3 / 4 : ℝ) * zetaReal 3)) := by
  have heta : HasSum (fun n : ℕ => (-1 : ℝ) ^ n / ((n + 1 : ℝ) ^ 3)) ((3 / 4 : ℝ) * zetaReal 3) := by
    have h := (dirichlet_eta_summable (by norm_num : 1 < 3)).hasSum
    rw [dirichlet_eta_eq_zetaReal (by norm_num : 1 < 3)] at h
    convert h using 1
    norm_num
  have hpart_lim := heta.tendsto_sum_nat
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp hpart_lim (ε / 3) (by linarith)
  obtain ⟨N2, hN2⟩ := exists_nat_gt ((3 / ε) : ℝ)
  set N := max N1 N2
  have hN_sum : |∑ n ∈ Finset.range N, (-1 : ℝ) ^ n / ((n + 1 : ℝ) ^ 3) - (3 / 4 : ℝ) * zetaReal 3| < ε / 3 := by
    simpa only [Real.dist_eq] using hN1 N (le_max_left _ _)
  have hN_tail : (1 : ℝ) / ((N + 1 : ℝ) ^ 3) < ε / 3 := by
    have hgt : 3 / ε < (N + 1 : ℝ) := by
      have h1 : (N2 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
      linarith
    have hN1_ge1 : (1 : ℝ) ≤ (N + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) N]
    have hsq : (N + 1 : ℝ) ≤ (N + 1 : ℝ) ^ 2 := by nlinarith
    have hcube : (N + 1 : ℝ) ≤ (N + 1 : ℝ) ^ 3 := by nlinarith
    have hpos : 0 < (N + 1 : ℝ) ^ 3 := by positivity
    rw [div_lt_iff₀ hpos]
    have hmul : 3 < ε * (N + 1 : ℝ) := by
      have := (div_lt_iff₀ hε).mp hgt
      linarith
    nlinarith
  have hR_lim : Tendsto (fun R : ℝ =>
      ∑ n ∈ Finset.range N,
        ((n + 1 : ℝ) * R + 1) / ((n + 1 : ℝ) ^ 3) * Real.exp (-((n + 1 : ℝ) * R)))
      atTop (𝓝 0) := by
    have hterm_lim : ∀ n ∈ Finset.range N,
        Tendsto (fun R : ℝ =>
          ((n + 1 : ℝ) * R + 1) / ((n + 1 : ℝ) ^ 3) * Real.exp (-((n + 1 : ℝ) * R)))
          atTop (𝓝 0) := by
      intro n _
      have han : (0 : ℝ) < (n + 1 : ℝ) := by positivity
      have hmul : Tendsto (fun R : ℝ => (n + 1 : ℝ) * R) atTop atTop :=
        tendsto_id.const_mul_atTop han
      have h1 : Tendsto (fun R : ℝ => ((n + 1 : ℝ) * R) * Real.exp (-((n + 1 : ℝ) * R))) atTop (𝓝 0) :=
        ((tendsto_pow_mul_exp_neg_zero 1).comp hmul).congr fun R => by
          simp only [Function.comp_apply, pow_one]
      have h2 : Tendsto (fun R : ℝ => Real.exp (-((n + 1 : ℝ) * R))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp hmul
      have hsum := (h1.add h2).div_const ((n + 1 : ℝ) ^ 3)
      rw [add_zero, zero_div] at hsum
      refine hsum.congr fun R => ?_
      ring
    have h := tendsto_finsetSum (Finset.range N) hterm_lim
    simpa using h
  obtain ⟨R0, hR0⟩ := Metric.tendsto_atTop.mp hR_lim (ε / 3) (by linarith)
  refine ⟨max 0 R0, fun R hR => ?_⟩
  have hR0' : 0 ≤ R := le_trans (le_max_left _ _) hR
  have hR_err : |∑ n ∈ Finset.range N,
      ((n + 1 : ℝ) * R + 1) / ((n + 1 : ℝ) ^ 3) * Real.exp (-((n + 1 : ℝ) * R))| < ε / 3 := by
    simpa only [Real.dist_eq, sub_zero] using hR0 R (le_trans (le_max_right _ _) hR)
  have hcont_main : Continuous (fun w : ℝ => w * Real.log (1 + Real.exp (-w))) :=
    continuous_id.mul (Continuous.log (continuous_const.add (Real.continuous_exp.comp continuous_neg))
      fun w => by positivity)
  have hcont_term : ∀ n : ℕ,
      Continuous (fun w : ℝ => (-1 : ℝ) ^ n / (n + 1 : ℝ) * (w * Real.exp (-((n + 1 : ℝ) * w)))) :=
    fun n => continuous_const.mul (continuous_id.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg))
  have hsum_int :
      ∫ w in (0 : ℝ)..R, (∑ n ∈ Finset.range N,
        (-1 : ℝ) ^ n / (n + 1 : ℝ) * (w * Real.exp (-((n + 1 : ℝ) * w)))) =
      ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n / (n + 1 : ℝ) *
        (1 / (n + 1 : ℝ) ^ 2 - ((n + 1 : ℝ) * R + 1) / (n + 1 : ℝ) ^ 2 * Real.exp (-((n + 1 : ℝ) * R))) := by
    rw [finset_sum_intervalIntegral _ _ 0 R (fun n _ => (hcont_term n).intervalIntegrable 0 R)]
    apply Finset.sum_congr rfl; intro n _
    rw [intervalIntegral.integral_const_mul, integral_w_exp_neg (by positivity : (0 : ℝ) < (n + 1 : ℝ)) R]
  have htail_bound :
      |(∫ w in (0 : ℝ)..R, w * Real.log (1 + Real.exp (-w))) -
       (∫ w in (0 : ℝ)..R, ∑ n ∈ Finset.range N,
         (-1 : ℝ) ^ n / (n + 1 : ℝ) * (w * Real.exp (-((n + 1 : ℝ) * w))))| ≤
      1 / ((N + 1 : ℝ) ^ 3) := by
    have hsub :
        (∫ w in (0 : ℝ)..R, w * Real.log (1 + Real.exp (-w))) -
        (∫ w in (0 : ℝ)..R, ∑ n ∈ Finset.range N,
          (-1 : ℝ) ^ n / (n + 1 : ℝ) * (w * Real.exp (-((n + 1 : ℝ) * w)))) =
        ∫ w in (0 : ℝ)..R, (w * Real.log (1 + Real.exp (-w)) -
          ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n / (n + 1 : ℝ) * (w * Real.exp (-((n + 1 : ℝ) * w)))) :=
      (intervalIntegral.integral_sub (hcont_main.intervalIntegrable 0 R)
        ((continuous_finsetSum _ fun n _ => hcont_term n).intervalIntegrable 0 R)).symm
    rw [hsub]
    have hpt : ∀ w ∈ Set.Icc (0 : ℝ) R,
        |w * Real.log (1 + Real.exp (-w)) -
          ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n / (n + 1 : ℝ) * (w * Real.exp (-((n + 1 : ℝ) * w)))| ≤
        (1 / (N + 1 : ℝ)) * (w * Real.exp (-((N + 1 : ℝ) * w))) := by
      intro w hw
      have hfactor : w * Real.log (1 + Real.exp (-w)) -
          ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n / (n + 1 : ℝ) * (w * Real.exp (-((n + 1 : ℝ) * w))) =
          w * (Real.log (1 + Real.exp (-w)) -
            ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n / (n + 1 : ℝ) * (Real.exp (-w)) ^ (n + 1)) := by
        rw [mul_sub, Finset.mul_sum]
        congr 1; apply Finset.sum_congr rfl; intro n _
        rw [← Real.exp_nat_mul]
        have harg : ((n + 1 : ℕ) : ℝ) * -w = -((n + 1 : ℝ) * w) := by push_cast; ring
        rw [harg]; ring
      rw [hfactor, abs_mul, abs_of_nonneg hw.1]
      have herr := log_one_add_alternating_err (le_of_lt (Real.exp_pos (-w))) N
      have hexpN : (Real.exp (-w)) ^ (N + 1) = Real.exp (-((N + 1 : ℝ) * w)) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [hexpN] at herr
      exact (mul_le_mul_of_nonneg_left herr hw.1).trans_eq (by ring)
    have hdom_int : ∫ w in (0 : ℝ)..R, (1 / (N + 1 : ℝ)) * (w * Real.exp (-((N + 1 : ℝ) * w))) ≤
        1 / ((N + 1 : ℝ) ^ 3) := by
      rw [intervalIntegral.integral_const_mul, integral_w_exp_neg (by positivity : (0 : ℝ) < (N + 1 : ℝ)) R]
      have hneg : 0 ≤ ((N + 1 : ℝ) * R + 1) / (N + 1 : ℝ) ^ 2 * Real.exp (-((N + 1 : ℝ) * R)) := by
        positivity
      have hle : 1 / (N + 1 : ℝ) ^ 2 -
          ((N + 1 : ℝ) * R + 1) / (N + 1 : ℝ) ^ 2 * Real.exp (-((N + 1 : ℝ) * R)) ≤
          1 / (N + 1 : ℝ) ^ 2 := by linarith
      exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq
        (by rw [div_mul_div_comm, one_mul, ← pow_succ'])
    have hint_diff : IntervalIntegrable (fun w : ℝ => w * Real.log (1 + Real.exp (-w)) -
        ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n / (n + 1 : ℝ) * (w * Real.exp (-((n + 1 : ℝ) * w))))
        volume 0 R :=
      (hcont_main.sub (continuous_finsetSum _ fun n _ => hcont_term n)).intervalIntegrable 0 R
    have hint_dom : IntervalIntegrable
        (fun w : ℝ => (1 / (N + 1 : ℝ)) * (w * Real.exp (-((N + 1 : ℝ) * w)))) volume 0 R :=
      (continuous_const.mul (continuous_id.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg))).intervalIntegrable 0 R
    rw [abs_le]
    constructor
    · have h1 := intervalIntegral.integral_mono_on hR0' hint_dom.neg hint_diff
        (fun w hw => (abs_le.mp (hpt w hw)).1)
      dsimp only [Pi.neg_apply] at h1
      rw [intervalIntegral.integral_neg] at h1
      linarith
    · exact (intervalIntegral.integral_mono_on hR0' hint_diff hint_dom
        (fun w hw => (abs_le.mp (hpt w hw)).2)).trans hdom_int
  have hfinite_diff :
      |(∫ w in (0 : ℝ)..R, ∑ n ∈ Finset.range N,
          (-1 : ℝ) ^ n / (n + 1 : ℝ) * (w * Real.exp (-((n + 1 : ℝ) * w)))) -
       (∑ n ∈ Finset.range N, (-1 : ℝ) ^ n / ((n + 1 : ℝ) ^ 3))| ≤
      ∑ n ∈ Finset.range N,
        ((n + 1 : ℝ) * R + 1) / ((n + 1 : ℝ) ^ 3) * Real.exp (-((n + 1 : ℝ) * R)) := by
    rw [hsum_int, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
    apply Finset.sum_congr rfl; intro n _
    have hne : (n : ℝ) + 1 ≠ 0 := by positivity
    have halg : (-1 : ℝ) ^ n / (n + 1 : ℝ) *
        (1 / (n + 1 : ℝ) ^ 2 - ((n + 1 : ℝ) * R + 1) / (n + 1 : ℝ) ^ 2 * Real.exp (-((n + 1 : ℝ) * R))) -
        (-1 : ℝ) ^ n / (n + 1 : ℝ) ^ 3 =
        -((-1 : ℝ) ^ n * (((n + 1 : ℝ) * R + 1) / (n + 1 : ℝ) ^ 3 * Real.exp (-((n + 1 : ℝ) * R)))) := by
      field_simp [hne]; ring
    rw [halg, abs_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (by positivity)]
  have hsum_nonneg : 0 ≤ ∑ n ∈ Finset.range N,
      ((n + 1 : ℝ) * R + 1) / ((n + 1 : ℝ) ^ 3) * Real.exp (-((n + 1 : ℝ) * R)) :=
    Finset.sum_nonneg fun n _ => by positivity
  rw [abs_of_nonneg hsum_nonneg] at hR_err
  rw [Real.dist_eq]
  have htri : |(∫ w in (0 : ℝ)..R, w * Real.log (1 + Real.exp (-w))) - (3 / 4 : ℝ) * zetaReal 3| ≤
      |(∫ w in (0 : ℝ)..R, w * Real.log (1 + Real.exp (-w))) -
        (∫ w in (0 : ℝ)..R, ∑ n ∈ Finset.range N,
          (-1 : ℝ) ^ n / (n + 1 : ℝ) * (w * Real.exp (-((n + 1 : ℝ) * w))))| +
      |(∫ w in (0 : ℝ)..R, ∑ n ∈ Finset.range N,
          (-1 : ℝ) ^ n / (n + 1 : ℝ) * (w * Real.exp (-((n + 1 : ℝ) * w)))) -
        (∑ n ∈ Finset.range N, (-1 : ℝ) ^ n / ((n + 1 : ℝ) ^ 3))| +
      |(∑ n ∈ Finset.range N, (-1 : ℝ) ^ n / ((n + 1 : ℝ) ^ 3)) - (3 / 4 : ℝ) * zetaReal 3| := by
    have h1 := abs_sub_le (∫ w in (0 : ℝ)..R, w * Real.log (1 + Real.exp (-w)))
      (∫ w in (0 : ℝ)..R, ∑ n ∈ Finset.range N,
        (-1 : ℝ) ^ n / (n + 1 : ℝ) * (w * Real.exp (-((n + 1 : ℝ) * w))))
      ((3 / 4 : ℝ) * zetaReal 3)
    have h2 := abs_sub_le
      (∫ w in (0 : ℝ)..R, ∑ n ∈ Finset.range N,
        (-1 : ℝ) ^ n / (n + 1 : ℝ) * (w * Real.exp (-((n + 1 : ℝ) * w))))
      (∑ n ∈ Finset.range N, (-1 : ℝ) ^ n / ((n + 1 : ℝ) ^ 3))
      ((3 / 4 : ℝ) * zetaReal 3)
    linarith
  linarith

/-- Substitution + symmetry identity for the cutoff integral of `softplusKernel`:
for `R > 0` and `ε = (1 + e^R)⁻¹`,
`∫₀^R K(w) dw = ∫_ε^{1-ε} log(t) log(1 - t) / t dt`. -/
private lemma softplusKernel_cutoff_symm {R : ℝ} (hR : 0 < R) :
    let ε := (1 + Real.exp R)⁻¹
    ∫ w in (0 : ℝ)..R, softplusKernel w =
      ∫ t in ε..(1 - ε), Real.log t * Real.log (1 - t) / t := by
  intro ε
  have hε0 : 0 < ε := by dsimp only [ε]; positivity
  have hεhalf : ε < 1 / 2 := by
    dsimp only [ε]
    have hexp : 1 < Real.exp R := Real.one_lt_exp_iff.mpr hR
    rw [inv_lt_comm₀ (by positivity) (by norm_num)]
    linarith
  let clamp : ℝ → ℝ := fun t => max ε (min (1 / 2) t)
  have hclamp_cont : Continuous clamp :=
    continuous_const.max (continuous_const.min continuous_id)
  have hclamp_lo : ∀ t : ℝ, ε ≤ clamp t := fun t => le_max_left _ _
  have hclamp_hi : ∀ t : ℝ, clamp t ≤ 1 / 2 := fun t =>
    max_le (le_of_lt hεhalf) (min_le_left _ _)
  have hclamp_eq : ∀ t : ℝ, ε ≤ t → t ≤ 1 / 2 → clamp t = t := by
    intro t ht1 ht2
    dsimp only [clamp]
    rw [min_eq_right ht2, max_eq_right ht1]
  let gExt : ℝ → ℝ := fun t =>
    Real.log (clamp t) * Real.log (1 - clamp t) * ((clamp t)⁻¹ + (1 - clamp t)⁻¹)
  have hgExt_cont : Continuous gExt := by
    dsimp only [gExt]
    have hc1 : Continuous (fun t => Real.log (clamp t)) :=
      Continuous.log hclamp_cont fun t => ne_of_gt (lt_of_lt_of_le hε0 (hclamp_lo t))
    have hc2 : Continuous (fun t => Real.log (1 - clamp t)) :=
      Continuous.log (continuous_const.sub hclamp_cont) fun t => by linarith [hclamp_hi t]
    have hc3 : Continuous (fun t => (clamp t)⁻¹) :=
      hclamp_cont.inv₀ fun t => ne_of_gt (lt_of_lt_of_le hε0 (hclamp_lo t))
    have hc4 : Continuous (fun t => (1 - clamp t)⁻¹) :=
      (continuous_const.sub hclamp_cont).inv₀ fun t => by linarith [hclamp_hi t]
    exact (hc1.mul hc2).mul (hc3.add hc4)
  let f : ℝ → ℝ := fun w => (1 + Real.exp w)⁻¹
  let f' : ℝ → ℝ := fun w => -Real.exp w / (1 + Real.exp w) ^ 2
  have hf_deriv : ∀ w ∈ Set.uIcc (0 : ℝ) R, HasDerivAt f (f' w) w := by
    intro w _
    have h1 : HasDerivAt (fun x : ℝ => 1 + Real.exp x) (Real.exp w) w := by
      refine ((hasDerivAt_const w (1 : ℝ)).add (Real.hasDerivAt_exp w)).congr_deriv ?_
      ring
    exact h1.inv (by positivity : (1 : ℝ) + Real.exp w ≠ 0)
  have hf'_cont : ContinuousOn f' (Set.uIcc 0 R) := by
    dsimp only [f']
    exact (Real.continuous_exp.neg.div
      ((continuous_const.add Real.continuous_exp).pow 2)
      fun w => by dsimp only [Pi.add_apply]; positivity).continuousOn
  have hsub := intervalIntegral.integral_comp_mul_deriv hf_deriv hf'_cont hgExt_cont
  have hf0 : f 0 = 1 / 2 := by dsimp only [f]; rw [Real.exp_zero]; norm_num
  have hfR : f R = ε := rfl
  rw [hf0, hfR] at hsub
  have hlhs_eq : ∫ w in (0 : ℝ)..R, (gExt ∘ f) w * f' w = -∫ w in (0 : ℝ)..R, softplusKernel w := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro w hw
    rw [Set.uIcc_of_le (le_of_lt hR)] at hw
    have hfw_lo : ε ≤ f w := by
      dsimp only [ε, f]
      exact inv_anti₀ (by positivity) (by linarith [Real.exp_le_exp.mpr hw.2])
    have hfw_hi : f w ≤ 1 / 2 := by
      dsimp only [f]
      have : (2 : ℝ) ≤ 1 + Real.exp w := by linarith [Real.one_le_exp hw.1]
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      linarith
    dsimp only [Function.comp_apply, gExt]
    rw [hclamp_eq (f w) hfw_lo hfw_hi]
    have h1mf : 1 - f w = (1 + Real.exp (-w))⁻¹ := by
      dsimp only [f]
      rw [Real.exp_neg]
      have he : 0 < Real.exp w := Real.exp_pos w
      have h1 : 1 + Real.exp w ≠ 0 := by positivity
      have h2 : 1 + (Real.exp w)⁻¹ ≠ 0 := by positivity
      field_simp; ring
    have hlog1 : Real.log (f w) = -(w + Real.log (1 + Real.exp (-w))) := by
      dsimp only [f]
      rw [Real.log_inv]
      have hprod : 1 + Real.exp w = Real.exp w * (1 + Real.exp (-w)) := by
        rw [mul_add, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]; ring
      rw [hprod, Real.log_mul (ne_of_gt (Real.exp_pos w)) (by positivity), Real.log_exp]
    have hlog2 : Real.log (1 - f w) = -Real.log (1 + Real.exp (-w)) := by
      rw [h1mf, Real.log_inv]
    have hinv_sum : ((f w)⁻¹ + (1 - f w)⁻¹) * f' w = -1 := by
      dsimp only [f, f']
      have he : 0 < Real.exp w := Real.exp_pos w
      have h1 : 1 + Real.exp w ≠ 0 := by positivity
      have h2 : 1 - (1 + Real.exp w)⁻¹ = Real.exp w / (1 + Real.exp w) := by
        field_simp; ring
      rw [h2, inv_inv]
      field_simp
      ring
    rw [mul_assoc, hinv_sum, hlog1, hlog2]
    unfold softplusKernel
    ring
  rw [hlhs_eq, intervalIntegral.integral_symm ε (1 / 2 : ℝ)] at hsub
  have hhalf_int : ∫ w in (0 : ℝ)..R, softplusKernel w =
      ∫ t in ε..(1 / 2 : ℝ),
        (Real.log t * Real.log (1 - t) / t + Real.log t * Real.log (1 - t) / (1 - t)) := by
    have h1 : ∫ w in (0 : ℝ)..R, softplusKernel w = ∫ t in ε..(1 / 2 : ℝ), gExt t := by linarith
    rw [h1]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (le_of_lt hεhalf)] at ht
    dsimp only [gExt]
    rw [hclamp_eq t ht.1 ht.2]
    ring
  rw [hhalf_int]
  have hint1 : IntervalIntegrable (fun t : ℝ => Real.log t * Real.log (1 - t) / t) volume ε (1 / 2) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (le_of_lt hεhalf)]
    refine ContinuousOn.div (ContinuousOn.mul ?_ ?_) continuousOn_id (fun t ht => by linarith [ht.1])
    · exact ContinuousOn.log continuousOn_id fun t ht => by linarith [ht.1]
    · exact ContinuousOn.log (continuous_const.sub continuous_id).continuousOn
        fun t ht => by linarith [ht.2]
  have hint2 : IntervalIntegrable (fun t : ℝ => Real.log t * Real.log (1 - t) / (1 - t))
      volume ε (1 / 2) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (le_of_lt hεhalf)]
    refine ContinuousOn.div (ContinuousOn.mul ?_ ?_) (continuous_const.sub continuous_id).continuousOn
      (fun t ht => by linarith [ht.2])
    · exact ContinuousOn.log continuousOn_id fun t ht => by linarith [ht.1]
    · exact ContinuousOn.log (continuous_const.sub continuous_id).continuousOn
        fun t ht => by linarith [ht.2]
  rw [intervalIntegral.integral_add hint1 hint2]
  have hsymm : ∫ t in ε..(1 / 2 : ℝ), Real.log t * Real.log (1 - t) / (1 - t) =
      ∫ s in (1 / 2 : ℝ)..(1 - ε), Real.log s * Real.log (1 - s) / s := by
    have h := intervalIntegral.integral_comp_sub_left
      (a := ε) (b := (1 / 2 : ℝ)) (fun s : ℝ => Real.log s * Real.log (1 - s) / s) 1
    have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [h12] at h
    rw [← h]
    apply intervalIntegral.integral_congr; intro t _
    dsimp only
    have h1mt : 1 - (1 - t) = t := by ring
    rw [h1mt]; ring
  rw [hsymm]
  have hint1' : IntervalIntegrable (fun s : ℝ => Real.log s * Real.log (1 - s) / s)
      volume (1 / 2) (1 - ε) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by linarith : (1 / 2 : ℝ) ≤ 1 - ε)]
    refine ContinuousOn.div (ContinuousOn.mul ?_ ?_) continuousOn_id (fun s hs => by linarith [hs.1])
    · exact ContinuousOn.log continuousOn_id fun s hs => by linarith [hs.1]
    · exact ContinuousOn.log (continuous_const.sub continuous_id).continuousOn
        fun s hs => by linarith [hs.2]
  exact intervalIntegral.integral_add_adjacent_intervals hint1 hint1'

private lemma neg_log_one_sub_series_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (N : ℕ) :
    0 ≤ -Real.log (1 - t) - ∑ n ∈ Finset.range N, t ^ (n + 1) / (n + 1 : ℝ) ∧
    -Real.log (1 - t) - ∑ n ∈ Finset.range N, t ^ (n + 1) / (n + 1 : ℝ) ≤
      t ^ (N + 1) / ((1 - t) * (N + 1 : ℝ)) := by
  have hgeom : ∀ s : ℝ, s < 1 →
      (1 - s)⁻¹ - ∑ n ∈ Finset.range N, s ^ n = s ^ N / (1 - s) := by
    intro s hs
    have hne : 1 - s ≠ 0 := by linarith
    induction N with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero]
      field_simp [hne]
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have h1 : (1 - s)⁻¹ - ((∑ n ∈ Finset.range k, s ^ n) + s ^ k) =
          ((1 - s)⁻¹ - ∑ n ∈ Finset.range k, s ^ n) - s ^ k := by ring
      rw [h1, ih, pow_succ]
      field_simp [hne]
      ring
  have hftc : ∫ s in (0 : ℝ)..t, s ^ N / (1 - s) =
      -Real.log (1 - t) - ∑ n ∈ Finset.range N, t ^ (n + 1) / (n + 1 : ℝ) := by
    let G : ℝ → ℝ := fun s => -Real.log (1 - s) - ∑ n ∈ Finset.range N, s ^ (n + 1) / (n + 1 : ℝ)
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt G (s ^ N / (1 - s)) s := by
      intro s hs
      rw [Set.uIcc_of_le ht0] at hs
      have hs1 : s < 1 := lt_of_le_of_lt hs.2 ht1
      have hlog : HasDerivAt (fun y : ℝ => -Real.log (1 - y)) (1 - s)⁻¹ s := by
        have h1 : HasDerivAt (fun y : ℝ => 1 - y) (-1) s := by
          refine ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).congr_deriv ?_
          ring
        have h2 := (h1.log (by linarith : 1 - s ≠ 0)).neg
        refine h2.congr_deriv ?_
        rw [neg_div, neg_neg, one_div]
      have hsum : HasDerivAt
          (fun y : ℝ => ∑ n ∈ Finset.range N, y ^ (n + 1) / (n + 1 : ℝ))
          (∑ n ∈ Finset.range N, s ^ n) s := by
        have hterm : ∀ n ∈ Finset.range N,
            HasDerivAt (fun y : ℝ => y ^ (n + 1) / (n + 1 : ℝ)) (s ^ n) s := by
          intro n _
          have hp := (hasDerivAt_pow (n + 1) s).div_const (n + 1 : ℝ)
          refine hp.congr_deriv ?_
          have hne : (n : ℝ) + 1 ≠ 0 := by positivity
          simp only [Nat.add_one_sub_one]
          push_cast
          rw [mul_div_cancel_left₀ _ hne]
        simpa using HasDerivAt.fun_sum hterm
      refine (hlog.sub hsum).congr_deriv ?_
      rw [hgeom s hs1]
    have hint : IntervalIntegrable (fun s : ℝ => s ^ N / (1 - s)) volume 0 t := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le ht0]
      exact ContinuousOn.div (continuous_id.pow N).continuousOn
        (continuous_const.sub continuous_id).continuousOn
        fun s hs => by linarith [hs.2]
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    rw [h]
    dsimp only [G]
    simp only [sub_zero, Real.log_one, neg_zero, zero_pow (Nat.succ_ne_zero _), zero_div,
      Finset.sum_const_zero]
  rw [← hftc]
  have hint_rem : IntervalIntegrable (fun s : ℝ => s ^ N / (1 - s)) volume 0 t := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le ht0]
    exact ContinuousOn.div (continuous_id.pow N).continuousOn
      (continuous_const.sub continuous_id).continuousOn
      fun s hs => by linarith [hs.2]
  constructor
  · exact intervalIntegral.integral_nonneg ht0 fun s hs =>
      div_nonneg (pow_nonneg hs.1 N) (by linarith [hs.2])
  · have hpow_int : ∫ s in (0 : ℝ)..t, s ^ N / (1 - t) = t ^ (N + 1) / ((1 - t) * (N + 1 : ℝ)) := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s : ℝ => s ^ (N + 1) / ((1 - t) * (N + 1 : ℝ)))
        (f' := fun s : ℝ => s ^ N / (1 - t))
        (fun s _ => by
          have hp := (hasDerivAt_pow (N + 1) s).div_const ((1 - t) * (N + 1 : ℝ))
          refine hp.congr_deriv ?_
          have hne2 : (N : ℝ) + 1 ≠ 0 := by positivity
          simp only [Nat.add_one_sub_one]
          push_cast
          rw [mul_comm (1 - t), mul_div_mul_left _ _ hne2])
        (((continuous_id.pow N).div_const (1 - t)).intervalIntegrable 0 t)
      rw [h, zero_pow (Nat.succ_ne_zero N), zero_div, sub_zero]
    rw [← hpow_int]
    refine intervalIntegral.integral_mono_on ht0 hint_rem
      (((continuous_id.pow N).div_const (1 - t)).intervalIntegrable 0 t) fun s hs => ?_
    exact div_le_div_of_nonneg_left (pow_nonneg hs.1 N) (by linarith) (by linarith [hs.2])

private lemma integral_neg_log_mul_pow {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (n : ℕ) :
    ∫ t in a..b, (-Real.log t) * t ^ n =
      b ^ (n + 1) / (n + 1 : ℝ) ^ 2 * (1 - (n + 1 : ℝ) * Real.log b) -
      a ^ (n + 1) / (n + 1 : ℝ) ^ 2 * (1 - (n + 1 : ℝ) * Real.log a) := by
  let H : ℝ → ℝ := fun t => t ^ (n + 1) / (n + 1 : ℝ) ^ 2 * (1 - (n + 1 : ℝ) * Real.log t)
  have hderiv : ∀ t ∈ Set.uIcc a b, HasDerivAt H ((-Real.log t) * t ^ n) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have htpos : 0 < t := lt_of_lt_of_le ha ht.1
    have htne : t ≠ 0 := ne_of_gt htpos
    have hne : (n : ℝ) + 1 ≠ 0 := by positivity
    have h1 := (hasDerivAt_pow (n + 1) t).div_const ((n + 1 : ℝ) ^ 2)
    have h2 : HasDerivAt (fun x : ℝ => 1 - (n + 1 : ℝ) * Real.log x) (-((n + 1 : ℝ) * t⁻¹)) t := by
      have hl := (Real.hasDerivAt_log htne).const_mul (n + 1 : ℝ)
      refine ((hasDerivAt_const t (1 : ℝ)).sub hl).congr_deriv ?_
      ring
    refine (h1.mul h2).congr_deriv ?_
    simp only [Nat.add_one_sub_one]
    push_cast
    rw [pow_succ]
    field_simp [hne, htne]
    ring
  have hint : IntervalIntegrable (fun t : ℝ => (-Real.log t) * t ^ n) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab]
    exact ((ContinuousOn.log continuousOn_id fun t ht => ne_of_gt (lt_of_lt_of_le ha ht.1)).neg).mul
      (continuous_id.pow n).continuousOn
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

/-- **Theorem 5.3(i), exact sum `C₃ = I₁ + I₂ = ∫₀^∞ K(w) dw = ζ(3)` (Eq. (5.5)).** -/
theorem integral_softplusKernel_eq_zeta3 :
    Tendsto (fun R : ℝ => ∫ w in (0 : ℝ)..R, softplusKernel w) atTop (𝓝 (zetaReal 3)) := by
  have hcut_le : ∀ R : ℝ, 0 < R → ∫ w in (0 : ℝ)..R, softplusKernel w ≤ zetaReal 3 := by
    intro R hR
    rw [softplusKernel_cutoff_symm hR]
    set ε := (1 + Real.exp R)⁻¹
    have hε0 : 0 < ε := by dsimp only [ε]; positivity
    have hεhalf : ε < 1 / 2 := by
      dsimp only [ε]
      rw [inv_lt_comm₀ (by positivity) (by norm_num)]
      linarith [Real.one_lt_exp_iff.mpr hR]
    have hεle : ε ≤ 1 - ε := by linarith
    have hint_main : IntervalIntegrable (fun t : ℝ => Real.log t * Real.log (1 - t) / t)
        volume ε (1 - ε) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hεle]
      refine ContinuousOn.div (ContinuousOn.mul ?_ ?_) continuousOn_id (fun t ht => by linarith [ht.1])
      · exact ContinuousOn.log continuousOn_id fun t ht => by linarith [ht.1]
      · exact ContinuousOn.log (continuous_const.sub continuous_id).continuousOn
          fun t ht => by linarith [ht.2]
    have hC_int : IntervalIntegrable (fun t : ℝ => (-Real.log t) / t) volume ε (1 - ε) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hεle]
      exact (ContinuousOn.log continuousOn_id fun t ht => by dsimp only [id_eq]; linarith [ht.1]).neg.div
        continuousOn_id (fun t ht => by linarith [ht.1])
    set Cε := ∫ t in ε..(1 - ε), (-Real.log t) / t
    have hCε_nonneg : 0 ≤ Cε := intervalIntegral.integral_nonneg hεle fun t ht =>
      div_nonneg (neg_nonneg.mpr (Real.log_nonpos (by linarith [ht.1]) (by linarith [ht.2])))
        (by linarith [ht.1])
    have hboundN : ∀ N : ℕ,
        ∫ t in ε..(1 - ε), Real.log t * Real.log (1 - t) / t ≤
          zetaReal 3 + (1 - ε) ^ (N + 1) / (ε * (N + 1 : ℝ)) * Cε := by
      intro N
      have hterm_int : ∀ n ∈ Finset.range N,
          IntervalIntegrable (fun t : ℝ => (1 / (n + 1 : ℝ)) * ((-Real.log t) * t ^ n))
            volume ε (1 - ε) := by
        intro n _
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hεle]
        exact continuousOn_const.mul
          ((ContinuousOn.log continuousOn_id fun t ht => by dsimp only [id_eq]; linarith [ht.1]).neg.mul
            (continuous_id.pow n).continuousOn)
      have hsum_only : IntervalIntegrable
          (fun t : ℝ => ∑ n ∈ Finset.range N, (1 / (n + 1 : ℝ)) * ((-Real.log t) * t ^ n))
          volume ε (1 - ε) := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hεle]
        exact continuousOn_finsetSum (Finset.range N) fun n _ =>
          continuousOn_const.mul
            ((ContinuousOn.log continuousOn_id fun t ht => by dsimp only [id_eq]; linarith [ht.1]).neg.mul
              (continuous_id.pow n).continuousOn)
      have hsum_int : IntervalIntegrable
          (fun t : ℝ => (∑ n ∈ Finset.range N, (1 / (n + 1 : ℝ)) * ((-Real.log t) * t ^ n)) +
            ((1 - ε) ^ (N + 1) / (ε * (N + 1 : ℝ))) * ((-Real.log t) / t))
          volume ε (1 - ε) :=
        hsum_only.add (hC_int.const_mul _)
      have hpt : ∀ t ∈ Set.Icc ε (1 - ε),
          Real.log t * Real.log (1 - t) / t ≤
            (∑ n ∈ Finset.range N, (1 / (n + 1 : ℝ)) * ((-Real.log t) * t ^ n)) +
            ((1 - ε) ^ (N + 1) / (ε * (N + 1 : ℝ))) * ((-Real.log t) / t) := by
        intro t ht
        have ht0 : 0 < t := lt_of_lt_of_le hε0 ht.1
        have ht1 : t < 1 := by linarith [ht.2]
        have hneg_log : 0 ≤ -Real.log t := neg_nonneg.mpr (Real.log_nonpos (le_of_lt ht0) (le_of_lt ht1))
        have hser := (neg_log_one_sub_series_bounds (le_of_lt ht0) ht1 N).2
        have hrem_le : t ^ (N + 1) / ((1 - t) * (N + 1 : ℝ)) ≤
            (1 - ε) ^ (N + 1) / (ε * (N + 1 : ℝ)) := by
          have hnum : t ^ (N + 1) ≤ (1 - ε) ^ (N + 1) := pow_le_pow_left₀ (le_of_lt ht0) ht.2 (N + 1)
          have hden : ε * (N + 1 : ℝ) ≤ (1 - t) * (N + 1 : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith [ht.2]) (by positivity)
          calc t ^ (N + 1) / ((1 - t) * (N + 1 : ℝ))
              ≤ (1 - ε) ^ (N + 1) / ((1 - t) * (N + 1 : ℝ)) :=
                div_le_div_of_nonneg_right hnum (by positivity)
            _ ≤ (1 - ε) ^ (N + 1) / (ε * (N + 1 : ℝ)) :=
                div_le_div_of_nonneg_left (pow_nonneg (by linarith) _) (by positivity) hden
        have hlog1mt : -Real.log (1 - t) ≤
            (∑ n ∈ Finset.range N, t ^ (n + 1) / (n + 1 : ℝ)) +
            (1 - ε) ^ (N + 1) / (ε * (N + 1 : ℝ)) := by linarith
        have hmul := mul_le_mul_of_nonneg_left hlog1mt (div_nonneg hneg_log (le_of_lt ht0))
        have hlhs : (-Real.log t / t) * (-Real.log (1 - t)) = Real.log t * Real.log (1 - t) / t := by ring
        have hrhs : (-Real.log t / t) *
            ((∑ n ∈ Finset.range N, t ^ (n + 1) / (n + 1 : ℝ)) +
              (1 - ε) ^ (N + 1) / (ε * (N + 1 : ℝ))) =
            (∑ n ∈ Finset.range N, (1 / (n + 1 : ℝ)) * ((-Real.log t) * t ^ n)) +
            ((1 - ε) ^ (N + 1) / (ε * (N + 1 : ℝ))) * ((-Real.log t) / t) := by
          rw [mul_add, Finset.mul_sum]
          congr 1
          · apply Finset.sum_congr rfl; intro n _
            rw [pow_succ]; field_simp [ne_of_gt ht0]
          · ring
        linarith
      have hmono := intervalIntegral.integral_mono_on hεle hint_main hsum_int hpt
      have hsum_eval :
          ∫ t in ε..(1 - ε),
            ((∑ n ∈ Finset.range N, (1 / (n + 1 : ℝ)) * ((-Real.log t) * t ^ n)) +
              ((1 - ε) ^ (N + 1) / (ε * (N + 1 : ℝ))) * ((-Real.log t) / t)) ≤
          (∑ n ∈ Finset.range N, (1 : ℝ) / ((n + 1 : ℝ) ^ 3)) +
            ((1 - ε) ^ (N + 1) / (ε * (N + 1 : ℝ))) * Cε := by
        have hsplit := intervalIntegral.integral_add hsum_only
          (hC_int.const_mul ((1 - ε) ^ (N + 1) / (ε * (N + 1 : ℝ))))
        rw [hsplit, intervalIntegral.integral_const_mul,
            finset_sum_intervalIntegral _ _ ε (1 - ε) hterm_int]
        refine add_le_add (Finset.sum_le_sum fun n _ => ?_) le_rfl
        rw [intervalIntegral.integral_const_mul, integral_neg_log_mul_pow hε0 hεle n]
        have h1 : 0 ≤ ε ^ (n + 1) / (n + 1 : ℝ) ^ 2 * (1 - (n + 1 : ℝ) * Real.log ε) := by
          have hlogε : Real.log ε ≤ 0 := Real.log_nonpos (le_of_lt hε0) (by linarith)
          have hfac : 0 ≤ 1 - (n + 1 : ℝ) * Real.log ε := by nlinarith
          exact mul_nonneg (by positivity) hfac
        have h2 : (1 - ε) ^ (n + 1) / (n + 1 : ℝ) ^ 2 * (1 - (n + 1 : ℝ) * Real.log (1 - ε)) ≤
            1 / (n + 1 : ℝ) ^ 2 := by
          -- H_n(1 - ε) ≤ H_n(1) = 1 / (n + 1)² because H_n'(t) = (-log t) t^n ≥ 0 on [1 - ε, 1]
          have hpos_tail : 0 ≤ ∫ t in (1 - ε)..(1 : ℝ), (-Real.log t) * t ^ n :=
            intervalIntegral.integral_nonneg (by linarith) fun t ht =>
              mul_nonneg (neg_nonneg.mpr (Real.log_nonpos (by linarith [ht.1]) ht.2))
                (pow_nonneg (by linarith [ht.1]) n)
          have htail_eq := integral_neg_log_mul_pow (by linarith : 0 < 1 - ε) (by linarith : 1 - ε ≤ 1) n
          rw [one_pow, Real.log_one, mul_zero, sub_zero, mul_one] at htail_eq
          linarith
        exact (mul_le_mul_of_nonneg_left (by linarith :
          (1 - ε) ^ (n + 1) / (n + 1 : ℝ) ^ 2 * (1 - (n + 1 : ℝ) * Real.log (1 - ε)) -
            ε ^ (n + 1) / (n + 1 : ℝ) ^ 2 * (1 - (n + 1 : ℝ) * Real.log ε) ≤
          1 / (n + 1 : ℝ) ^ 2) (by positivity)).trans_eq
          (by rw [div_mul_div_comm, one_mul, ← pow_succ'])
      have hpart_le_zeta : ∑ n ∈ Finset.range N, (1 : ℝ) / ((n + 1 : ℝ) ^ 3) ≤ zetaReal 3 :=
        (zetaReal_summable (by norm_num : 1 < 3)).sum_le_tsum (Finset.range N)
          (fun n _ => by positivity)
      linarith
    have hrem_zero : Tendsto (fun N : ℕ => (1 - ε) ^ (N + 1) / (ε * (N + 1 : ℝ)) * Cε)
        atTop (𝓝 0) := by
      have h1mε_nn : 0 ≤ 1 - ε := by linarith
      have hpow : Tendsto (fun N : ℕ => (1 - ε) ^ (N + 1)) atTop (𝓝 0) := by
        have h := tendsto_pow_atTop_nhds_zero_of_lt_one h1mε_nn (by linarith : 1 - ε < 1)
        exact h.comp (tendsto_add_atTop_nat 1)
      have hdom : Tendsto (fun N : ℕ => (1 - ε) ^ (N + 1) * (ε⁻¹ * Cε)) atTop (𝓝 0) := by
        simpa using hpow.mul_const (ε⁻¹ * Cε)
      refine squeeze_zero' (Filter.Eventually.of_forall fun N => by positivity) ?_ hdom
      filter_upwards with N
      have hN1 : (1 : ℝ) ≤ (N + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) N]
      have hle : (1 - ε) ^ (N + 1) / (ε * (N + 1 : ℝ)) ≤ (1 - ε) ^ (N + 1) * ε⁻¹ := by
        rw [div_eq_mul_inv, mul_inv]
        have hinv : ((N + 1 : ℝ))⁻¹ ≤ 1 := inv_le_one_iff₀.mpr (Or.inr hN1)
        have h1 : ε⁻¹ * ((N + 1 : ℝ))⁻¹ ≤ ε⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
        have h2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg h1mε_nn (N + 1))
        linarith
      exact (mul_le_mul_of_nonneg_right hle hCε_nonneg).trans_eq (mul_assoc _ _ _)
    have hlim_rhs : Tendsto (fun N : ℕ => zetaReal 3 + (1 - ε) ^ (N + 1) / (ε * (N + 1 : ℝ)) * Cε)
        atTop (𝓝 (zetaReal 3)) := by
      simpa using tendsto_const_nhds.add hrem_zero
    exact ge_of_tendsto' hlim_rhs hboundN
  -- Now prove lower bound: for every N, liminf ≥ ∑_{n<N} 1/(n+1)³
  have hmono_R : ∀ R₁ R₂ : ℝ, 0 ≤ R₁ → R₁ ≤ R₂ →
      ∫ w in (0 : ℝ)..R₁, softplusKernel w ≤ ∫ w in (0 : ℝ)..R₂, softplusKernel w := by
    intro R₁ R₂ hR1 hR12
    have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (softplusKernel_continuous.intervalIntegrable 0 R₁)
      (softplusKernel_continuous.intervalIntegrable R₁ R₂)
    have hnonneg : 0 ≤ ∫ w in R₁..R₂, softplusKernel w :=
      intervalIntegral.integral_nonneg hR12 fun w hw =>
        le_of_lt (softplusKernel_pos (le_trans hR1 hw.1))
    linarith
  have hlower_N : ∀ N : ℕ, ∀ η : ℝ, 0 < η →
      ∃ R0 : ℝ, 0 < R0 ∧
        (∑ n ∈ Finset.range N, (1 : ℝ) / ((n + 1 : ℝ) ^ 3)) - η ≤
          ∫ w in (0 : ℝ)..R0, softplusKernel w := by
    intro N η hη
    have hterm_tendsto : ∀ n ∈ Finset.range N,
        Tendsto (fun R : ℝ =>
          (1 / (n + 1 : ℝ)) *
            ((1 - (1 + Real.exp R)⁻¹) ^ (n + 1) / (n + 1 : ℝ) ^ 2 *
              (1 - (n + 1 : ℝ) * Real.log (1 - (1 + Real.exp R)⁻¹)) -
             ((1 + Real.exp R)⁻¹) ^ (n + 1) / (n + 1 : ℝ) ^ 2 *
              (1 - (n + 1 : ℝ) * Real.log (1 + Real.exp R)⁻¹)))
          atTop (𝓝 ((1 : ℝ) / ((n + 1 : ℝ) ^ 3))) := by
      intro n _
      have hε_zero : Tendsto (fun R : ℝ => (1 + Real.exp R)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (Filter.tendsto_atTop_add_const_left atTop 1 Real.tendsto_exp_atTop)
      have h1mε : Tendsto (fun R : ℝ => 1 - (1 + Real.exp R)⁻¹) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub hε_zero
      have hpart1 : Tendsto (fun R : ℝ =>
          (1 - (1 + Real.exp R)⁻¹) ^ (n + 1) / (n + 1 : ℝ) ^ 2 *
            (1 - (n + 1 : ℝ) * Real.log (1 - (1 + Real.exp R)⁻¹)))
          atTop (𝓝 (1 / (n + 1 : ℝ) ^ 2)) := by
        have hp := (h1mε.pow (n + 1)).div_const ((n + 1 : ℝ) ^ 2)
        have hl : Tendsto (fun R : ℝ => 1 - (n + 1 : ℝ) * Real.log (1 - (1 + Real.exp R)⁻¹))
            atTop (𝓝 1) := by
          have hlog := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp h1mε
          simpa [Real.log_one] using tendsto_const_nhds.sub (hlog.const_mul (n + 1 : ℝ))
        simpa [one_pow, mul_one] using hp.mul hl
      have hεlog_zero : Tendsto (fun R : ℝ =>
          ((1 + Real.exp R)⁻¹) ^ (n + 1) * (-Real.log (1 + Real.exp R)⁻¹)) atTop (𝓝 0) := by
        have hdom : Tendsto (fun R : ℝ => Real.exp (-R) * (R + 1)) atTop (𝓝 0) := by
          have h1 : Tendsto (fun R : ℝ => R * Real.exp (-R)) atTop (𝓝 0) := by
            simpa [pow_one] using tendsto_pow_mul_exp_neg_zero 1
          have h2 := h1.add Real.tendsto_exp_neg_atTop_nhds_zero
          rw [add_zero] at h2
          refine h2.congr fun R => ?_
          ring
        refine squeeze_zero' ?_ ?_ hdom
        · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with R hR
          have h1 : (1 + Real.exp R)⁻¹ ≤ 1 :=
            inv_le_one_iff₀.mpr (Or.inr (by linarith [Real.exp_pos R]))
          have hlog : Real.log (1 + Real.exp R)⁻¹ ≤ 0 :=
            Real.log_nonpos (by positivity) h1
          exact mul_nonneg (by positivity) (neg_nonneg.mpr hlog)
        · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with R hR
          have hε_le : (1 + Real.exp R)⁻¹ ≤ Real.exp (-R) := by
            rw [Real.exp_neg]
            exact inv_anti₀ (Real.exp_pos R) (by linarith)
          have hpow_le : ((1 + Real.exp R)⁻¹) ^ (n + 1) ≤ Real.exp (-R) := by
            have h1 : (1 + Real.exp R)⁻¹ ≤ 1 :=
              inv_le_one_iff₀.mpr (Or.inr (by linarith [Real.exp_pos R]))
            exact (pow_succ_le_self_of_le_one (by positivity) h1 n).trans hε_le
          have hlog_le : -Real.log (1 + Real.exp R)⁻¹ ≤ R + 1 := by
            rw [Real.log_inv, neg_neg]
            have hle : 1 + Real.exp R ≤ Real.exp (R + 1) := by
              rw [Real.exp_add]
              have he1 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
              have heR : 1 ≤ Real.exp R := Real.one_le_exp (by linarith)
              nlinarith
            calc Real.log (1 + Real.exp R)
                ≤ Real.log (Real.exp (R + 1)) := Real.log_le_log (by positivity) hle
              _ = R + 1 := Real.log_exp _
          exact mul_le_mul hpow_le hlog_le
            (by rw [Real.log_inv, neg_neg]; exact Real.log_nonneg (by linarith [Real.exp_pos R]))
            (le_of_lt (Real.exp_pos (-R)))
      have hpart2 : Tendsto (fun R : ℝ =>
          ((1 + Real.exp R)⁻¹) ^ (n + 1) / (n + 1 : ℝ) ^ 2 *
            (1 - (n + 1 : ℝ) * Real.log (1 + Real.exp R)⁻¹)) atTop (𝓝 0) := by
        have h1 := ((hε_zero.pow (n + 1)).div_const ((n + 1 : ℝ) ^ 2))
        have h2 := (hεlog_zero.const_mul (n + 1 : ℝ)).div_const ((n + 1 : ℝ) ^ 2)
        have hsum := h1.add h2
        simp only [zero_pow (Nat.succ_ne_zero _), zero_div, mul_zero, add_zero] at hsum
        refine hsum.congr fun R => ?_
        ring
      have hdiff := (hpart1.sub hpart2).const_mul (1 / (n + 1 : ℝ))
      rw [sub_zero, div_mul_div_comm, one_mul, ← pow_succ'] at hdiff
      exact hdiff
    have hsum_lim := tendsto_finsetSum (Finset.range N) hterm_tendsto
    obtain ⟨R1, hR1⟩ := Metric.tendsto_atTop.mp hsum_lim η hη
    set R0 := max 1 R1
    have hR0_pos : 0 < R0 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    refine ⟨R0, hR0_pos, ?_⟩
    have hdist := hR1 R0 (le_max_right _ _)
    rw [Real.dist_eq] at hdist
    have hsum_ge : (∑ n ∈ Finset.range N, (1 : ℝ) / ((n + 1 : ℝ) ^ 3)) - η ≤
        ∑ n ∈ Finset.range N,
          (1 / (n + 1 : ℝ)) *
            ((1 - (1 + Real.exp R0)⁻¹) ^ (n + 1) / (n + 1 : ℝ) ^ 2 *
              (1 - (n + 1 : ℝ) * Real.log (1 - (1 + Real.exp R0)⁻¹)) -
             ((1 + Real.exp R0)⁻¹) ^ (n + 1) / (n + 1 : ℝ) ^ 2 *
              (1 - (n + 1 : ℝ) * Real.log (1 + Real.exp R0)⁻¹)) := by
      linarith [(abs_le.mp (le_of_lt hdist)).1]
    refine hsum_ge.trans ?_
    rw [softplusKernel_cutoff_symm hR0_pos]
    set ε0 := (1 + Real.exp R0)⁻¹
    have hε0_pos : 0 < ε0 := by dsimp only [ε0]; positivity
    have hε0_le : ε0 ≤ 1 - ε0 := by
      dsimp only [ε0]
      have : (2 : ℝ) ≤ 1 + Real.exp R0 := by linarith [Real.one_le_exp (le_of_lt hR0_pos)]
      have hinv : (1 + Real.exp R0)⁻¹ ≤ 1 / 2 := by
        rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
      linarith
    have hterm_int : ∀ n ∈ Finset.range N,
        IntervalIntegrable (fun t : ℝ => (1 / (n + 1 : ℝ)) * ((-Real.log t) * t ^ n))
          volume ε0 (1 - ε0) := by
      intro n _
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hε0_le]
      exact continuousOn_const.mul
        ((ContinuousOn.log continuousOn_id fun t ht => by dsimp only [id_eq]; linarith [ht.1]).neg.mul
          (continuous_id.pow n).continuousOn)
    have hsum_eq :
        (∑ n ∈ Finset.range N,
          (1 / (n + 1 : ℝ)) *
            ((1 - ε0) ^ (n + 1) / (n + 1 : ℝ) ^ 2 * (1 - (n + 1 : ℝ) * Real.log (1 - ε0)) -
             ε0 ^ (n + 1) / (n + 1 : ℝ) ^ 2 * (1 - (n + 1 : ℝ) * Real.log ε0))) =
        ∫ t in ε0..(1 - ε0), ∑ n ∈ Finset.range N, (1 / (n + 1 : ℝ)) * ((-Real.log t) * t ^ n) := by
      rw [finset_sum_intervalIntegral _ _ ε0 (1 - ε0) hterm_int]
      apply Finset.sum_congr rfl; intro n _
      rw [intervalIntegral.integral_const_mul, integral_neg_log_mul_pow hε0_pos hε0_le n]
    rw [hsum_eq]
    have hint_main : IntervalIntegrable (fun t : ℝ => Real.log t * Real.log (1 - t) / t)
        volume ε0 (1 - ε0) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hε0_le]
      refine ContinuousOn.div (ContinuousOn.mul ?_ ?_) continuousOn_id (fun t ht => by linarith [ht.1])
      · exact ContinuousOn.log continuousOn_id fun t ht => by linarith [ht.1]
      · exact ContinuousOn.log (continuous_const.sub continuous_id).continuousOn
          fun t ht => by linarith [ht.2]
    refine intervalIntegral.integral_mono_on hε0_le
      (ContinuousOn.intervalIntegrable (by
        rw [Set.uIcc_of_le hε0_le]
        exact continuousOn_finsetSum (Finset.range N) fun n _ =>
          continuousOn_const.mul
            ((ContinuousOn.log continuousOn_id fun t ht => by dsimp only [id_eq]; linarith [ht.1]).neg.mul
              (continuous_id.pow n).continuousOn)))
      hint_main fun t ht => ?_
    have ht0 : 0 < t := lt_of_lt_of_le hε0_pos ht.1
    have ht1 : t < 1 := by linarith [ht.2]
    have hneg_log : 0 ≤ -Real.log t := neg_nonneg.mpr (Real.log_nonpos (le_of_lt ht0) (le_of_lt ht1))
    have hser := (neg_log_one_sub_series_bounds (le_of_lt ht0) ht1 N).1
    have hmul := mul_le_mul_of_nonneg_left (show ∑ n ∈ Finset.range N, t ^ (n + 1) / (n + 1 : ℝ) ≤
        -Real.log (1 - t) by linarith) (div_nonneg hneg_log (le_of_lt ht0))
    have hlhs : (-Real.log t / t) * ∑ n ∈ Finset.range N, t ^ (n + 1) / (n + 1 : ℝ) =
        ∑ n ∈ Finset.range N, (1 / (n + 1 : ℝ)) * ((-Real.log t) * t ^ n) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro n _
      rw [pow_succ]; field_simp [ne_of_gt ht0]
    have hrhs : (-Real.log t / t) * (-Real.log (1 - t)) = Real.log t * Real.log (1 - t) / t := by ring
    linarith
  -- Combine monotonicity, upper bound `≤ ζ(3)`, and arbitrary lower bounds `∑_{n<N} 1/(n+1)³ - η`
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hpart := (zetaReal_summable (by norm_num : 1 < 3)).hasSum.tendsto_sum_nat
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hpart (ε / 2) (by linarith)
  have hSN : zetaReal 3 - ε / 2 < ∑ n ∈ Finset.range N, (1 : ℝ) / ((n + 1 : ℝ) ^ 3) := by
    have := hN N (le_refl N)
    rw [Real.dist_eq] at this
    change |∑ i ∈ Finset.range N, (1 : ℝ) / ((i + 1 : ℝ) ^ 3) - zetaReal 3| < ε / 2 at this
    linarith [(abs_lt.mp this).1]
  obtain ⟨R0, hR0_pos, hR0⟩ := hlower_N N (ε / 2) (by linarith)
  refine ⟨R0, fun R hR => ?_⟩
  have hR_pos : 0 < R := lt_of_lt_of_le hR0_pos hR
  have hup := hcut_le R hR_pos
  have hlo := le_trans hR0 (hmono_R R0 R (le_of_lt hR0_pos) hR)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **Theorem 5.3(i), second moment `I₂ = ∫₀^∞ [log(1 + e^{-w})]² dw = (1/4) ζ(3)` (Eq. (5.5)).** -/
theorem integral_sq_log_one_add_exp_neg :
    Tendsto (fun R : ℝ => ∫ w in (0 : ℝ)..R, (Real.log (1 + Real.exp (-w))) ^ 2)
      atTop (𝓝 ((1 / 4 : ℝ) * zetaReal 3)) := by
  have hdiff := integral_softplusKernel_eq_zeta3.sub integral_w_log_one_add_exp_neg
  have hlog : Continuous (fun w : ℝ => Real.log (1 + Real.exp (-w))) :=
    Continuous.log (continuous_const.add (Real.continuous_exp.comp continuous_neg))
      fun w => by positivity
  have hcont1 : Continuous (fun w : ℝ => w * Real.log (1 + Real.exp (-w))) :=
    continuous_id.mul hlog
  have hcont2 : Continuous (fun w : ℝ => (Real.log (1 + Real.exp (-w))) ^ 2) :=
    hlog.pow 2
  rw [show zetaReal 3 - (3 / 4 : ℝ) * zetaReal 3 = (1 / 4 : ℝ) * zetaReal 3 by ring] at hdiff
  refine hdiff.congr fun R => ?_
  have hk : ∫ w in (0 : ℝ)..R, softplusKernel w =
      (∫ w in (0 : ℝ)..R, w * Real.log (1 + Real.exp (-w))) +
      (∫ w in (0 : ℝ)..R, (Real.log (1 + Real.exp (-w))) ^ 2) := by
    unfold softplusKernel
    exact intervalIntegral.integral_add (hcont1.intervalIntegrable 0 R) (hcont2.intervalIntegrable 0 R)
  rw [hk]
  ring

/-! ### Theorem 5.3(i)–(ii): Exact Gaussian integral (Eq. (5.4)), `C₅`, and Eq. (5.6) -/

/-- Exact kernel integral `J(t) = ∫₀^∞ K(w) e^{-t² w² / 2} dw` defined as the monotone supremum
over cutoffs `n : ℕ`. -/
noncomputable def critGaussKernelInt (t : ℝ) : ℝ :=
  ⨆ n : ℕ, ∫ w in (0 : ℝ)..(n : ℝ), softplusKernel w * Real.exp (-(1 / 2 : ℝ) * t ^ 2 * w ^ 2)

lemma critGaussKernelInt_tendsto (t : ℝ) :
    Tendsto (fun S : ℝ => ∫ w in (0 : ℝ)..S,
        softplusKernel w * Real.exp (-(1 / 2 : ℝ) * t ^ 2 * w ^ 2))
      atTop (𝓝 (critGaussKernelInt t)) := by
  have hcont : Continuous (fun w : ℝ => softplusKernel w * Real.exp (-(1 / 2 : ℝ) * t ^ 2 * w ^ 2)) :=
    softplusKernel_continuous.mul
      (Real.continuous_exp.comp ((continuous_const.mul (continuous_id.pow 2))))
  have hmono : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      ∫ w in (0 : ℝ)..a, softplusKernel w * Real.exp (-(1 / 2 : ℝ) * t ^ 2 * w ^ 2) ≤
      ∫ w in (0 : ℝ)..b, softplusKernel w * Real.exp (-(1 / 2 : ℝ) * t ^ 2 * w ^ 2) := by
    intro a b ha hab
    have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcont.intervalIntegrable 0 a) (hcont.intervalIntegrable a b)
    have hnn : 0 ≤ ∫ w in a..b, softplusKernel w * Real.exp (-(1 / 2 : ℝ) * t ^ 2 * w ^ 2) :=
      intervalIntegral.integral_nonneg hab fun w hw =>
        mul_nonneg (le_of_lt (softplusKernel_pos (le_trans ha hw.1))) (le_of_lt (Real.exp_pos _))
    linarith
  have hub : ∀ S : ℝ, 0 ≤ S →
      ∫ w in (0 : ℝ)..S, softplusKernel w * Real.exp (-(1 / 2 : ℝ) * t ^ 2 * w ^ 2) ≤ zetaReal 3 := by
    intro S hS
    have hle1 : ∫ w in (0 : ℝ)..S, softplusKernel w * Real.exp (-(1 / 2 : ℝ) * t ^ 2 * w ^ 2) ≤
        ∫ w in (0 : ℝ)..S, softplusKernel w := by
      refine intervalIntegral.integral_mono_on hS (hcont.intervalIntegrable 0 S)
        (softplusKernel_continuous.intervalIntegrable 0 S) fun w hw => ?_
      have hexp : Real.exp (-(1 / 2 : ℝ) * t ^ 2 * w ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t, sq_nonneg w])
      simpa [mul_one] using mul_le_mul_of_nonneg_left hexp (le_of_lt (softplusKernel_pos hw.1))
    have hle2 : ∫ w in (0 : ℝ)..S, softplusKernel w ≤ zetaReal 3 := by
      refine ge_of_tendsto integral_softplusKernel_eq_zeta3 ?_
      filter_upwards [Filter.eventually_ge_atTop S] with R hR
      have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (softplusKernel_continuous.intervalIntegrable 0 S)
        (softplusKernel_continuous.intervalIntegrable S R)
      have hnn : 0 ≤ ∫ w in S..R, softplusKernel w :=
        intervalIntegral.integral_nonneg hR fun w hw =>
          le_of_lt (softplusKernel_pos (le_trans hS hw.1))
      linarith
    exact hle1.trans hle2
  have hnat_mono : Monotone (fun n : ℕ =>
      ∫ w in (0 : ℝ)..(n : ℝ), softplusKernel w * Real.exp (-(1 / 2 : ℝ) * t ^ 2 * w ^ 2)) :=
    fun m n hmn => hmono m n (Nat.cast_nonneg m) (Nat.cast_le.mpr hmn)
  have hnat_bdd : BddAbove (Set.range fun n : ℕ =>
      ∫ w in (0 : ℝ)..(n : ℝ), softplusKernel w * Real.exp (-(1 / 2 : ℝ) * t ^ 2 * w ^ 2)) :=
    ⟨zetaReal 3, by rintro _ ⟨n, rfl⟩; exact hub n (Nat.cast_nonneg n)⟩
  have hnat_lim : Tendsto (fun n : ℕ =>
      ∫ w in (0 : ℝ)..(n : ℝ), softplusKernel w * Real.exp (-(1 / 2 : ℝ) * t ^ 2 * w ^ 2))
      atTop (𝓝 (critGaussKernelInt t)) :=
    tendsto_atTop_ciSup hnat_mono hnat_bdd
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hnat_lim ε hε
  refine ⟨(N : ℝ), fun S hS => ?_⟩
  have h1 := hmono N S (Nat.cast_nonneg N) hS
  have h2 : ∫ w in (0 : ℝ)..S, softplusKernel w * Real.exp (-(1 / 2 : ℝ) * t ^ 2 * w ^ 2) ≤
      critGaussKernelInt t := by
    obtain ⟨M, hM⟩ := exists_nat_ge S
    exact (hmono S M (le_trans (Nat.cast_nonneg N) hS) hM).trans (le_ciSup hnat_bdd M)
  have h3 := hN N (le_refl N)
  rw [Real.dist_eq] at h3 ⊢
  rw [abs_lt] at h3 ⊢
  constructor <;> linarith

/-- **Theorem 5.3(i), exact Gaussian Softplus integral representation (Eq. (5.4)):**
`E_{z ~ N(0,1)}[φ_{τ̃}(z)²] = 1/2 + √(2/π) τ̃³ J(τ̃)`. -/
theorem critGauss_exact_integral {t : ℝ} (ht : 0 < t) :
    Tendsto (fun R : ℝ => ∫ z in (-R)..R, (phi t z) ^ 2 * stdNormalPDF z) atTop
      (𝓝 (1 / 2 + Real.sqrt (2 / Real.pi) * t ^ 3 * critGaussKernelInt t)) := by
  have hcont_main : Continuous (fun z : ℝ => (phi t z) ^ 2 * stdNormalPDF z) :=
    ((phi_continuous (le_of_lt ht)).pow 2).mul stdNormalPDF_continuous
  have hcont_neg : Continuous (fun z : ℝ => (phi t (-z)) ^ 2 * stdNormalPDF z) :=
    (((phi_continuous (le_of_lt ht)).comp continuous_neg).pow 2).mul stdNormalPDF_continuous
  have hcut : ∀ R : ℝ, 0 ≤ R →
      ∫ z in (-R)..R, (phi t z) ^ 2 * stdNormalPDF z =
        (∫ z in (0 : ℝ)..R, stdNormalPDF z) - R * stdNormalPDF R +
        Real.sqrt (2 / Real.pi) * t ^ 3 *
          ∫ w in (0 : ℝ)..(R / t), softplusKernel w * Real.exp (-(1 / 2 : ℝ) * t ^ 2 * w ^ 2) := by
    intro R hR
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcont_main.intervalIntegrable (-R) 0) (hcont_main.intervalIntegrable 0 R)).symm
    have hneg_side : ∫ z in (-R)..(0 : ℝ), (phi t z) ^ 2 * stdNormalPDF z =
        ∫ z in (0 : ℝ)..R, (phi t (-z)) ^ 2 * stdNormalPDF z := by
      have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := R)
        (fun z => (phi t z) ^ 2 * stdNormalPDF z)
      rw [neg_zero] at h
      rw [← h]
      apply intervalIntegral.integral_congr; intro z _
      dsimp only
      rw [stdNormalPDF_neg]
    rw [hsplit, hneg_side, ← intervalIntegral.integral_add
      (hcont_neg.intervalIntegrable 0 R) (hcont_main.intervalIntegrable 0 R)]
    have hpt : ∫ z in (0 : ℝ)..R,
        ((phi t (-z)) ^ 2 * stdNormalPDF z + (phi t z) ^ 2 * stdNormalPDF z) =
        ∫ z in (0 : ℝ)..R,
          (z ^ 2 * stdNormalPDF z + 2 * t ^ 2 * softplusKernel (z / t) * stdNormalPDF z) := by
      apply intervalIntegral.integral_congr; intro z hz
      rw [Set.uIcc_of_le hR] at hz
      have hdecomp := softplus_sq_symm_decomp ht (div_nonneg hz.1 (le_of_lt ht))
      have htz : t * (z / t) = z := mul_div_cancel₀ z (ne_of_gt ht)
      rw [htz] at hdecomp
      calc (phi t (-z)) ^ 2 * stdNormalPDF z + (phi t z) ^ 2 * stdNormalPDF z
          = (phi t z ^ 2 + phi t (-z) ^ 2) * stdNormalPDF z := by ring
        _ = (z ^ 2 + 2 * t ^ 2 * softplusKernel (z / t)) * stdNormalPDF z := by rw [hdecomp]
        _ = z ^ 2 * stdNormalPDF z + 2 * t ^ 2 * softplusKernel (z / t) * stdNormalPDF z := by ring
    rw [hpt]
    have hint_z2 : IntervalIntegrable (fun z : ℝ => z ^ 2 * stdNormalPDF z) volume 0 R :=
      ((continuous_id.pow 2).mul stdNormalPDF_continuous).intervalIntegrable 0 R
    have hint_k : IntervalIntegrable
        (fun z : ℝ => 2 * t ^ 2 * softplusKernel (z / t) * stdNormalPDF z) volume 0 R :=
      (((continuous_const.mul (softplusKernel_continuous.comp (continuous_id.div_const t))).mul
        stdNormalPDF_continuous)).intervalIntegrable 0 R
    rw [intervalIntegral.integral_add hint_z2 hint_k]
    have hz2_eval : ∫ z in (0 : ℝ)..R, z ^ 2 * stdNormalPDF z =
        (∫ z in (0 : ℝ)..R, stdNormalPDF z) - R * stdNormalPDF R := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun z : ℝ => -z * stdNormalPDF z)
        (f' := fun z : ℝ => (z ^ 2 - 1) * stdNormalPDF z)
        (fun z _ => by
          have h1 : HasDerivAt (fun x : ℝ => -x) (-1) z := (hasDerivAt_id z).neg
          have h := h1.mul (hasDerivAt_stdNormalPDF z)
          refine h.congr_deriv ?_
          ring)
        ((((continuous_id.pow 2).sub continuous_const).mul stdNormalPDF_continuous).intervalIntegrable 0 R)
      have hsub : ∫ z in (0 : ℝ)..R, (z ^ 2 - 1) * stdNormalPDF z =
          (∫ z in (0 : ℝ)..R, z ^ 2 * stdNormalPDF z) - ∫ z in (0 : ℝ)..R, stdNormalPDF z := by
        rw [← intervalIntegral.integral_sub hint_z2 (stdNormalPDF_continuous.intervalIntegrable 0 R)]
        apply intervalIntegral.integral_congr; intro z _; ring
      rw [hsub] at hftc
      simp only [neg_zero, zero_mul, sub_zero] at hftc
      linarith
    have hk_eval : ∫ z in (0 : ℝ)..R, 2 * t ^ 2 * softplusKernel (z / t) * stdNormalPDF z =
        Real.sqrt (2 / Real.pi) * t ^ 3 *
          ∫ w in (0 : ℝ)..(R / t), softplusKernel w * Real.exp (-(1 / 2 : ℝ) * t ^ 2 * w ^ 2) := by
      have hcomp := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := R / t)
        (c := t) (fun z => 2 * t ^ 2 * softplusKernel (z / t) * stdNormalPDF z) (ne_of_gt ht)
      rw [mul_zero, mul_div_cancel₀ R (ne_of_gt ht), smul_eq_mul] at hcomp
      have hmul := congr_arg (fun y => t * y) hcomp
      rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt ht), one_mul] at hmul
      rw [← hmul]
      have hconst : Real.sqrt (2 / Real.pi) = 2 / Real.sqrt (2 * Real.pi) := by
        rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        have hpi_ne : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
        have h2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
        rw [div_eq_div_iff hpi_ne (mul_ne_zero h2_ne hpi_ne)]
        calc Real.sqrt 2 * (Real.sqrt 2 * Real.sqrt Real.pi)
            = (Real.sqrt 2 * Real.sqrt 2) * Real.sqrt Real.pi := by ring
          _ = 2 * Real.sqrt Real.pi := by rw [h2]
      rw [hconst, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr; intro w _
      dsimp only
      unfold stdNormalPDF
      rw [mul_div_cancel_left₀ w (ne_of_gt ht)]
      have harg : -((t * w) ^ 2) / 2 = -(1 / 2 : ℝ) * t ^ 2 * w ^ 2 := by ring
      rw [harg]
      ring
    rw [hz2_eval, hk_eval]
  have hpdf_int_lim : Tendsto (fun R : ℝ => ∫ z in (0 : ℝ)..R, stdNormalPDF z) atTop (𝓝 (1 / 2)) := by
    have h := stdNormalCDF_tendsto_one.sub (tendsto_const_nhds (x := (1 / 2 : ℝ)))
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
    refine h.congr fun R => ?_
    unfold stdNormalCDF; ring
  have hRpdf_lim : Tendsto (fun R : ℝ => R * stdNormalPDF R) atTop (𝓝 0) := by
    have hpow : Tendsto (fun R : ℝ => R * Real.exp (-R)) atTop (𝓝 0) := by
      simpa [pow_one] using tendsto_pow_mul_exp_neg_zero 1
    have hdom : Tendsto (fun R : ℝ => R * Real.exp (-R) / Real.sqrt (2 * Real.pi)) atTop (𝓝 0) := by
      simpa [zero_div] using hpow.div_const (Real.sqrt (2 * Real.pi))
    refine squeeze_zero' ?_ ?_ hdom
    · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with R hR
      exact mul_nonneg hR (le_of_lt (stdNormalPDF_pos R))
    · filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with R hR
      unfold stdNormalPDF
      have hexp : Real.exp (-(R ^ 2) / 2) ≤ Real.exp (-R) := Real.exp_le_exp.mpr (by nlinarith)
      have h1 := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hexp (Real.sqrt_nonneg (2 * Real.pi))) (by linarith : 0 ≤ R)
      exact h1.trans_eq (by ring)
  have hkern_lim : Tendsto (fun R : ℝ =>
      Real.sqrt (2 / Real.pi) * t ^ 3 *
        ∫ w in (0 : ℝ)..(R / t), softplusKernel w * Real.exp (-(1 / 2 : ℝ) * t ^ 2 * w ^ 2))
      atTop (𝓝 (Real.sqrt (2 / Real.pi) * t ^ 3 * critGaussKernelInt t)) :=
    ((critGaussKernelInt_tendsto t).comp (tendsto_id.atTop_div_const ht)).const_mul _
  have hlim := (hpdf_int_lim.sub hRpdf_lim).add hkern_lim
  simp only [sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with R hR
  exact (hcut R hR).symm

/-- Exact fifth-moment integral `∫₀^∞ w³ log(1 + e^{-w}) dw = (45/8) ζ(5)` (Theorem 5.3(ii)). -/
theorem integral_w3_log_one_add_exp_neg :
    Tendsto (fun R : ℝ => ∫ w in (0 : ℝ)..R, w ^ 3 * Real.log (1 + Real.exp (-w)))
      atTop (𝓝 ((45 / 8 : ℝ) * zetaReal 5)) := by
  have heta : HasSum (fun n : ℕ => 6 * ((-1 : ℝ) ^ n / ((n + 1 : ℝ) ^ 5)))
      ((45 / 8 : ℝ) * zetaReal 5) := by
    have h := ((dirichlet_eta_summable (by norm_num : 1 < 5)).hasSum).mul_left 6
    rw [dirichlet_eta_eq_zetaReal (by norm_num : 1 < 5)] at h
    rw [show (6 : ℝ) * ((1 - 2 / (2 : ℝ) ^ 5) * zetaReal 5) = (45 / 8 : ℝ) * zetaReal 5 by ring] at h
    exact h
  have hpart_lim := heta.tendsto_sum_nat
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp hpart_lim (ε / 3) (by linarith)
  obtain ⟨N2, hN2⟩ := exists_nat_gt ((18 / ε) : ℝ)
  set N := max N1 N2
  have hN_sum : |∑ n ∈ Finset.range N, 6 * ((-1 : ℝ) ^ n / ((n + 1 : ℝ) ^ 5)) -
      (45 / 8 : ℝ) * zetaReal 5| < ε / 3 := by
    simpa only [Real.dist_eq] using hN1 N (le_max_left _ _)
  have hN_tail : (6 : ℝ) / ((N + 1 : ℝ) ^ 5) < ε / 3 := by
    have hgt : 18 / ε < (N + 1 : ℝ) := by
      have h1 : (N2 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
      linarith
    have hN1_ge1 : (1 : ℝ) ≤ (N + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) N]
    have hpow : (N + 1 : ℝ) ≤ (N + 1 : ℝ) ^ 5 := by
      have h2 : (N + 1 : ℝ) ≤ (N + 1 : ℝ) ^ 2 := by nlinarith
      have h4 : (N + 1 : ℝ) ^ 2 ≤ (N + 1 : ℝ) ^ 4 := by nlinarith
      nlinarith
    have hpos : 0 < (N + 1 : ℝ) ^ 5 := by positivity
    rw [div_lt_iff₀ hpos]
    have hmul : 18 < ε * (N + 1 : ℝ) := by
      have := (div_lt_iff₀ hε).mp hgt
      linarith
    nlinarith
  have hR_lim : Tendsto (fun R : ℝ =>
      ∑ n ∈ Finset.range N,
        ((n + 1 : ℝ) ^ 3 * R ^ 3 + 3 * (n + 1 : ℝ) ^ 2 * R ^ 2 + 6 * (n + 1 : ℝ) * R + 6) /
          ((n + 1 : ℝ) ^ 5) * Real.exp (-((n + 1 : ℝ) * R)))
      atTop (𝓝 0) := by
    have hterm_lim : ∀ n ∈ Finset.range N,
        Tendsto (fun R : ℝ =>
          ((n + 1 : ℝ) ^ 3 * R ^ 3 + 3 * (n + 1 : ℝ) ^ 2 * R ^ 2 + 6 * (n + 1 : ℝ) * R + 6) /
            ((n + 1 : ℝ) ^ 5) * Real.exp (-((n + 1 : ℝ) * R)))
          atTop (𝓝 0) := by
      intro n _
      have han : (0 : ℝ) < (n + 1 : ℝ) := by positivity
      have hmul : Tendsto (fun R : ℝ => (n + 1 : ℝ) * R) atTop atTop :=
        tendsto_id.const_mul_atTop han
      have h3 := (tendsto_pow_mul_exp_neg_zero 3).comp hmul
      have h2 := ((tendsto_pow_mul_exp_neg_zero 2).comp hmul).const_mul 3
      have h1 := ((tendsto_pow_mul_exp_neg_zero 1).comp hmul).const_mul 6
      have h0 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp hmul).const_mul 6
      have hsum := (((h3.add h2).add h1).add h0).div_const ((n + 1 : ℝ) ^ 5)
      simp only [mul_zero, add_zero, zero_div] at hsum
      refine hsum.congr fun R => ?_
      simp only [Function.comp_apply, pow_one]; ring
    simpa using tendsto_finsetSum (Finset.range N) hterm_lim
  obtain ⟨R0, hR0⟩ := Metric.tendsto_atTop.mp hR_lim (ε / 3) (by linarith)
  refine ⟨max 0 R0, fun R hR => ?_⟩
  have hR0' : 0 ≤ R := le_trans (le_max_left _ _) hR
  have hR_err : |∑ n ∈ Finset.range N,
      ((n + 1 : ℝ) ^ 3 * R ^ 3 + 3 * (n + 1 : ℝ) ^ 2 * R ^ 2 + 6 * (n + 1 : ℝ) * R + 6) /
        ((n + 1 : ℝ) ^ 5) * Real.exp (-((n + 1 : ℝ) * R))| < ε / 3 := by
    simpa only [Real.dist_eq, sub_zero] using hR0 R (le_trans (le_max_right _ _) hR)
  have hcont_main : Continuous (fun w : ℝ => w ^ 3 * Real.log (1 + Real.exp (-w))) :=
    (continuous_id.pow 3).mul (Continuous.log (continuous_const.add (Real.continuous_exp.comp continuous_neg))
      fun w => by positivity)
  have hcont_term : ∀ n : ℕ,
      Continuous (fun w : ℝ => (-1 : ℝ) ^ n / (n + 1 : ℝ) * (w ^ 3 * Real.exp (-((n + 1 : ℝ) * w)))) :=
    fun n => continuous_const.mul ((continuous_id.pow 3).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg))
  have hsum_int :
      ∫ w in (0 : ℝ)..R, (∑ n ∈ Finset.range N,
        (-1 : ℝ) ^ n / (n + 1 : ℝ) * (w ^ 3 * Real.exp (-((n + 1 : ℝ) * w)))) =
      ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n / (n + 1 : ℝ) *
        (6 / (n + 1 : ℝ) ^ 4 -
          ((n + 1 : ℝ) ^ 3 * R ^ 3 + 3 * (n + 1 : ℝ) ^ 2 * R ^ 2 + 6 * (n + 1 : ℝ) * R + 6) /
            (n + 1 : ℝ) ^ 4 * Real.exp (-((n + 1 : ℝ) * R))) := by
    rw [finset_sum_intervalIntegral _ _ 0 R (fun n _ => (hcont_term n).intervalIntegrable 0 R)]
    apply Finset.sum_congr rfl; intro n _
    rw [intervalIntegral.integral_const_mul, integral_w3_exp_neg (by positivity : (0 : ℝ) < (n + 1 : ℝ)) R]
  have htail_bound :
      |(∫ w in (0 : ℝ)..R, w ^ 3 * Real.log (1 + Real.exp (-w))) -
       (∫ w in (0 : ℝ)..R, ∑ n ∈ Finset.range N,
         (-1 : ℝ) ^ n / (n + 1 : ℝ) * (w ^ 3 * Real.exp (-((n + 1 : ℝ) * w))))| ≤
      6 / ((N + 1 : ℝ) ^ 5) := by
    have hsub := (intervalIntegral.integral_sub (μ := volume)
      (hcont_main.intervalIntegrable (μ := volume) 0 R)
      ((continuous_finsetSum (Finset.range N) fun n _ => hcont_term n).intervalIntegrable
        (μ := volume) 0 R)).symm
    rw [hsub]
    have hpt : ∀ w ∈ Set.Icc (0 : ℝ) R,
        |w ^ 3 * Real.log (1 + Real.exp (-w)) -
          ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n / (n + 1 : ℝ) * (w ^ 3 * Real.exp (-((n + 1 : ℝ) * w)))| ≤
        (1 / (N + 1 : ℝ)) * (w ^ 3 * Real.exp (-((N + 1 : ℝ) * w))) := by
      intro w hw
      have hfactor : w ^ 3 * Real.log (1 + Real.exp (-w)) -
          ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n / (n + 1 : ℝ) * (w ^ 3 * Real.exp (-((n + 1 : ℝ) * w))) =
          w ^ 3 * (Real.log (1 + Real.exp (-w)) -
            ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n / (n + 1 : ℝ) * (Real.exp (-w)) ^ (n + 1)) := by
        rw [mul_sub, Finset.mul_sum]
        congr 1; apply Finset.sum_congr rfl; intro n _
        rw [← Real.exp_nat_mul]
        have harg : ((n + 1 : ℕ) : ℝ) * -w = -((n + 1 : ℝ) * w) := by push_cast; ring
        rw [harg]; ring
      rw [hfactor, abs_mul, abs_of_nonneg (pow_nonneg hw.1 3)]
      have herr := log_one_add_alternating_err (le_of_lt (Real.exp_pos (-w))) N
      have hexpN : (Real.exp (-w)) ^ (N + 1) = Real.exp (-((N + 1 : ℝ) * w)) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [hexpN] at herr
      exact (mul_le_mul_of_nonneg_left herr (pow_nonneg hw.1 3)).trans_eq (by ring)
    have hdom_int : ∫ w in (0 : ℝ)..R, (1 / (N + 1 : ℝ)) * (w ^ 3 * Real.exp (-((N + 1 : ℝ) * w))) ≤
        6 / ((N + 1 : ℝ) ^ 5) := by
      rw [intervalIntegral.integral_const_mul, integral_w3_exp_neg (by positivity : (0 : ℝ) < (N + 1 : ℝ)) R]
      have hneg : 0 ≤ ((N + 1 : ℝ) ^ 3 * R ^ 3 + 3 * (N + 1 : ℝ) ^ 2 * R ^ 2 + 6 * (N + 1 : ℝ) * R + 6) /
          (N + 1 : ℝ) ^ 4 * Real.exp (-((N + 1 : ℝ) * R)) := by positivity
      exact (mul_le_mul_of_nonneg_left (by linarith :
        6 / (N + 1 : ℝ) ^ 4 -
          ((N + 1 : ℝ) ^ 3 * R ^ 3 + 3 * (N + 1 : ℝ) ^ 2 * R ^ 2 + 6 * (N + 1 : ℝ) * R + 6) /
            (N + 1 : ℝ) ^ 4 * Real.exp (-((N + 1 : ℝ) * R)) ≤
        6 / (N + 1 : ℝ) ^ 4) (by positivity)).trans_eq
        (by rw [div_mul_div_comm, one_mul, ← pow_succ'])
    have hint_diff : IntervalIntegrable (fun w : ℝ => w ^ 3 * Real.log (1 + Real.exp (-w)) -
        ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n / (n + 1 : ℝ) * (w ^ 3 * Real.exp (-((n + 1 : ℝ) * w))))
        volume 0 R :=
      (hcont_main.sub (continuous_finsetSum _ fun n _ => hcont_term n)).intervalIntegrable 0 R
    have hint_dom : IntervalIntegrable
        (fun w : ℝ => (1 / (N + 1 : ℝ)) * (w ^ 3 * Real.exp (-((N + 1 : ℝ) * w)))) volume 0 R :=
      (continuous_const.mul ((continuous_id.pow 3).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg))).intervalIntegrable 0 R
    rw [abs_le]
    constructor
    · have h1 := intervalIntegral.integral_mono_on hR0' hint_dom.neg hint_diff
        (fun w hw => (abs_le.mp (hpt w hw)).1)
      dsimp only [Pi.neg_apply] at h1
      rw [intervalIntegral.integral_neg] at h1
      linarith
    · exact (intervalIntegral.integral_mono_on hR0' hint_diff hint_dom
        (fun w hw => (abs_le.mp (hpt w hw)).2)).trans hdom_int
  have hfinite_diff :
      |(∫ w in (0 : ℝ)..R, ∑ n ∈ Finset.range N,
          (-1 : ℝ) ^ n / (n + 1 : ℝ) * (w ^ 3 * Real.exp (-((n + 1 : ℝ) * w)))) -
       (∑ n ∈ Finset.range N, 6 * ((-1 : ℝ) ^ n / ((n + 1 : ℝ) ^ 5)))| ≤
      ∑ n ∈ Finset.range N,
        ((n + 1 : ℝ) ^ 3 * R ^ 3 + 3 * (n + 1 : ℝ) ^ 2 * R ^ 2 + 6 * (n + 1 : ℝ) * R + 6) /
          ((n + 1 : ℝ) ^ 5) * Real.exp (-((n + 1 : ℝ) * R)) := by
    rw [hsum_int, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
    apply Finset.sum_congr rfl; intro n _
    have hne : (n : ℝ) + 1 ≠ 0 := by positivity
    have halg : (-1 : ℝ) ^ n / (n + 1 : ℝ) *
        (6 / (n + 1 : ℝ) ^ 4 -
          ((n + 1 : ℝ) ^ 3 * R ^ 3 + 3 * (n + 1 : ℝ) ^ 2 * R ^ 2 + 6 * (n + 1 : ℝ) * R + 6) /
            (n + 1 : ℝ) ^ 4 * Real.exp (-((n + 1 : ℝ) * R))) -
        6 * ((-1 : ℝ) ^ n / (n + 1 : ℝ) ^ 5) =
        -((-1 : ℝ) ^ n *
          (((n + 1 : ℝ) ^ 3 * R ^ 3 + 3 * (n + 1 : ℝ) ^ 2 * R ^ 2 + 6 * (n + 1 : ℝ) * R + 6) /
            (n + 1 : ℝ) ^ 5 * Real.exp (-((n + 1 : ℝ) * R)))) := by
      field_simp [hne]; ring
    rw [halg, abs_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (by positivity)]
  have hsum_nonneg : 0 ≤ ∑ n ∈ Finset.range N,
      ((n + 1 : ℝ) ^ 3 * R ^ 3 + 3 * (n + 1 : ℝ) ^ 2 * R ^ 2 + 6 * (n + 1 : ℝ) * R + 6) /
        ((n + 1 : ℝ) ^ 5) * Real.exp (-((n + 1 : ℝ) * R)) :=
    Finset.sum_nonneg fun n _ => by positivity
  rw [abs_of_nonneg hsum_nonneg] at hR_err
  rw [Real.dist_eq]
  have htri : |(∫ w in (0 : ℝ)..R, w ^ 3 * Real.log (1 + Real.exp (-w))) - (45 / 8 : ℝ) * zetaReal 5| ≤
      |(∫ w in (0 : ℝ)..R, w ^ 3 * Real.log (1 + Real.exp (-w))) -
        (∫ w in (0 : ℝ)..R, ∑ n ∈ Finset.range N,
          (-1 : ℝ) ^ n / (n + 1 : ℝ) * (w ^ 3 * Real.exp (-((n + 1 : ℝ) * w))))| +
      |(∫ w in (0 : ℝ)..R, ∑ n ∈ Finset.range N,
          (-1 : ℝ) ^ n / (n + 1 : ℝ) * (w ^ 3 * Real.exp (-((n + 1 : ℝ) * w)))) -
        (∑ n ∈ Finset.range N, 6 * ((-1 : ℝ) ^ n / ((n + 1 : ℝ) ^ 5)))| +
      |(∑ n ∈ Finset.range N, 6 * ((-1 : ℝ) ^ n / ((n + 1 : ℝ) ^ 5))) - (45 / 8 : ℝ) * zetaReal 5| := by
    have h1 := abs_sub_le (∫ w in (0 : ℝ)..R, w ^ 3 * Real.log (1 + Real.exp (-w)))
      (∫ w in (0 : ℝ)..R, ∑ n ∈ Finset.range N,
        (-1 : ℝ) ^ n / (n + 1 : ℝ) * (w ^ 3 * Real.exp (-((n + 1 : ℝ) * w))))
      ((45 / 8 : ℝ) * zetaReal 5)
    have h2 := abs_sub_le
      (∫ w in (0 : ℝ)..R, ∑ n ∈ Finset.range N,
        (-1 : ℝ) ^ n / (n + 1 : ℝ) * (w ^ 3 * Real.exp (-((n + 1 : ℝ) * w))))
      (∑ n ∈ Finset.range N, 6 * ((-1 : ℝ) ^ n / ((n + 1 : ℝ) ^ 5)))
      ((45 / 8 : ℝ) * zetaReal 5)
    linarith
  linarith

/-- The constant `C₅ = ∫₀^∞ w² K(w) dw` from Theorem 5.3(ii). -/
noncomputable def C5Const : ℝ :=
  ⨆ n : ℕ, ∫ w in (0 : ℝ)..(n : ℝ), w ^ 2 * softplusKernel w

/-- **Theorem 5.3(ii), exact bounds on `C₅`:**
`∫₀^∞ w² K(w) dw = C₅` with `(45/8) ζ(5) < C₅ < (45/8) ζ(5) + 1/4`. -/
theorem C5_tendsto_and_bounds :
    Tendsto (fun S : ℝ => ∫ w in (0 : ℝ)..S, w ^ 2 * softplusKernel w) atTop (𝓝 C5Const) ∧
    (45 / 8 : ℝ) * zetaReal 5 < C5Const ∧
    C5Const < (45 / 8 : ℝ) * zetaReal 5 + 1 / 4 := by
  have hcont_log : Continuous (fun w : ℝ => Real.log (1 + Real.exp (-w))) :=
    Continuous.log (continuous_const.add (Real.continuous_exp.comp continuous_neg))
      fun w => by positivity
  have hcont_c5 : Continuous (fun w : ℝ => w ^ 2 * softplusKernel w) :=
    (continuous_id.pow 2).mul softplusKernel_continuous
  have hcont_a : Continuous (fun w : ℝ => w ^ 3 * Real.log (1 + Real.exp (-w))) :=
    (continuous_id.pow 3).mul hcont_log
  have hcont_b : Continuous (fun w : ℝ => w ^ 2 * (Real.log (1 + Real.exp (-w))) ^ 2) :=
    (continuous_id.pow 2).mul (hcont_log.pow 2)
  have hcont_dom : Continuous (fun w : ℝ => w ^ 2 * Real.exp (-((2 : ℝ) * w))) :=
    (continuous_id.pow 2).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)
  have hsplit : ∀ S : ℝ, ∫ w in (0 : ℝ)..S, w ^ 2 * softplusKernel w =
      (∫ w in (0 : ℝ)..S, w ^ 3 * Real.log (1 + Real.exp (-w))) +
      (∫ w in (0 : ℝ)..S, w ^ 2 * (Real.log (1 + Real.exp (-w))) ^ 2) := by
    intro S
    rw [← intervalIntegral.integral_add (hcont_a.intervalIntegrable 0 S) (hcont_b.intervalIntegrable 0 S)]
    apply intervalIntegral.integral_congr; intro w _; unfold softplusKernel; ring
  have hb_mono : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      ∫ w in (0 : ℝ)..a, w ^ 2 * (Real.log (1 + Real.exp (-w))) ^ 2 ≤
      ∫ w in (0 : ℝ)..b, w ^ 2 * (Real.log (1 + Real.exp (-w))) ^ 2 := by
    intro a b _ hab
    have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcont_b.intervalIntegrable 0 a) (hcont_b.intervalIntegrable a b)
    have hnn : 0 ≤ ∫ w in a..b, w ^ 2 * (Real.log (1 + Real.exp (-w))) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun w _ => by positivity
    linarith
  have hpt_le_dom : ∀ w : ℝ, w ^ 2 * (Real.log (1 + Real.exp (-w))) ^ 2 ≤
      w ^ 2 * Real.exp (-((2 : ℝ) * w)) := by
    intro w
    have hlog : Real.log (1 + Real.exp (-w)) ≤ Real.exp (-w) := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + Real.exp (-w))]
    have hlog_nn : 0 ≤ Real.log (1 + Real.exp (-w)) :=
      Real.log_nonneg (by linarith [Real.exp_pos (-w)])
    have hsq : (Real.log (1 + Real.exp (-w))) ^ 2 ≤ Real.exp (-((2 : ℝ) * w)) := by
      calc (Real.log (1 + Real.exp (-w))) ^ 2
          ≤ (Real.exp (-w)) ^ 2 := pow_le_pow_left₀ hlog_nn hlog 2
        _ = Real.exp (-((2 : ℝ) * w)) := by rw [sq, ← Real.exp_add]; congr 1; ring
    exact mul_le_mul_of_nonneg_left hsq (sq_nonneg w)
  have hdom_le_quarter : ∀ S : ℝ, 0 ≤ S →
      ∫ w in (0 : ℝ)..S, w ^ 2 * Real.exp (-((2 : ℝ) * w)) ≤ 1 / 4 := by
    intro S hS
    have h2 := integral_w2_exp_neg (by norm_num : (0 : ℝ) < 2) S
    have h24 : (2 : ℝ) / (2 : ℝ) ^ 3 = 1 / 4 := by norm_num
    have h3 : 0 ≤ ((2 : ℝ) ^ 2 * S ^ 2 + 2 * 2 * S + 2) / (2 : ℝ) ^ 3 * Real.exp (-((2 : ℝ) * S)) := by
      positivity
    linarith
  have hb_le_quarter : ∀ S : ℝ, 0 ≤ S →
      ∫ w in (0 : ℝ)..S, w ^ 2 * (Real.log (1 + Real.exp (-w))) ^ 2 ≤ 1 / 4 := by
    intro S hS
    have h1 : ∫ w in (0 : ℝ)..S, w ^ 2 * (Real.log (1 + Real.exp (-w))) ^ 2 ≤
        ∫ w in (0 : ℝ)..S, w ^ 2 * Real.exp (-((2 : ℝ) * w)) :=
      intervalIntegral.integral_mono_on hS (hcont_b.intervalIntegrable 0 S)
        (hcont_dom.intervalIntegrable 0 S) fun w _ => hpt_le_dom w
    exact h1.trans (hdom_le_quarter S hS)
  have ha_le : ∀ S : ℝ, 0 ≤ S →
      ∫ w in (0 : ℝ)..S, w ^ 3 * Real.log (1 + Real.exp (-w)) ≤ (45 / 8 : ℝ) * zetaReal 5 := by
    intro S hS
    refine ge_of_tendsto integral_w3_log_one_add_exp_neg ?_
    filter_upwards [Filter.eventually_ge_atTop S] with R hR
    have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcont_a.intervalIntegrable 0 S) (hcont_a.intervalIntegrable S R)
    have hnn : 0 ≤ ∫ w in S..R, w ^ 3 * Real.log (1 + Real.exp (-w)) :=
      intervalIntegral.integral_nonneg hR fun w hw =>
        mul_nonneg (pow_nonneg (le_trans hS hw.1) 3)
          (Real.log_nonneg (by linarith [Real.exp_pos (-w)]))
    linarith
  have hc5_mono : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      ∫ w in (0 : ℝ)..a, w ^ 2 * softplusKernel w ≤ ∫ w in (0 : ℝ)..b, w ^ 2 * softplusKernel w := by
    intro a b ha hab
    have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcont_c5.intervalIntegrable 0 a) (hcont_c5.intervalIntegrable a b)
    have hnn : 0 ≤ ∫ w in a..b, w ^ 2 * softplusKernel w :=
      intervalIntegral.integral_nonneg hab fun w hw =>
        mul_nonneg (sq_nonneg w) (le_of_lt (softplusKernel_pos (le_trans ha hw.1)))
    linarith
  have hc5_bdd : BddAbove (Set.range fun n : ℕ => ∫ w in (0 : ℝ)..(n : ℝ), w ^ 2 * softplusKernel w) :=
    ⟨(45 / 8 : ℝ) * zetaReal 5 + 1 / 4, by
      rintro _ ⟨n, rfl⟩
      dsimp only
      rw [hsplit n]
      linarith [ha_le n (Nat.cast_nonneg n), hb_le_quarter n (Nat.cast_nonneg n)]⟩
  have hnat_lim : Tendsto (fun n : ℕ => ∫ w in (0 : ℝ)..(n : ℝ), w ^ 2 * softplusKernel w)
      atTop (𝓝 C5Const) :=
    tendsto_atTop_ciSup (fun m n hmn => hc5_mono m n (Nat.cast_nonneg m) (Nat.cast_le.mpr hmn)) hc5_bdd
  have hc5_tendsto : Tendsto (fun S : ℝ => ∫ w in (0 : ℝ)..S, w ^ 2 * softplusKernel w)
      atTop (𝓝 C5Const) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hnat_lim ε hε
    refine ⟨(N : ℝ), fun S hS => ?_⟩
    have h1 := hc5_mono N S (Nat.cast_nonneg N) hS
    have h2 : ∫ w in (0 : ℝ)..S, w ^ 2 * softplusKernel w ≤ C5Const := by
      obtain ⟨M, hM⟩ := exists_nat_ge S
      exact (hc5_mono S M (le_trans (Nat.cast_nonneg N) hS) hM).trans (le_ciSup hc5_bdd M)
    have h3 := hN N (le_refl N)
    rw [Real.dist_eq, abs_lt] at h3 ⊢
    constructor <;> linarith
  have hb_tendsto : Tendsto (fun S : ℝ => ∫ w in (0 : ℝ)..S, w ^ 2 * (Real.log (1 + Real.exp (-w))) ^ 2)
      atTop (𝓝 (C5Const - (45 / 8 : ℝ) * zetaReal 5)) := by
    have h := hc5_tendsto.sub integral_w3_log_one_add_exp_neg
    refine h.congr fun S => ?_
    linarith [hsplit S]
  -- Strictly positive lower bound on `I_b` via `[1/2, 1]`
  have hb_pos : 0 < C5Const - (45 / 8 : ℝ) * zetaReal 5 := by
    have hc : 0 < (1 / 2 : ℝ) ^ 2 * (Real.log (1 + Real.exp (-1))) ^ 2 := by
      have hlog : 0 < Real.log (1 + Real.exp (-1)) := Real.log_pos (by linarith [Real.exp_pos (-1)])
      positivity
    have h1 : (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ 2 * (Real.log (1 + Real.exp (-1))) ^ 2) ≤
        ∫ w in (1 / 2 : ℝ)..(1 : ℝ), w ^ 2 * (Real.log (1 + Real.exp (-w))) ^ 2 := by
      have hconst : ∫ _w in (1 / 2 : ℝ)..(1 : ℝ),
          ((1 / 2 : ℝ) ^ 2 * (Real.log (1 + Real.exp (-1))) ^ 2) =
          (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ 2 * (Real.log (1 + Real.exp (-1))) ^ 2) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [← hconst]
      refine intervalIntegral.integral_mono_on (by norm_num) (continuous_const.intervalIntegrable _ _)
        (hcont_b.intervalIntegrable _ _) fun w hw => ?_
      have hw2 : (1 / 2 : ℝ) ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ (by norm_num) hw.1 2
      have hlog : Real.log (1 + Real.exp (-1)) ≤ Real.log (1 + Real.exp (-w)) :=
        Real.log_le_log (by positivity) (by linarith [Real.exp_le_exp.mpr (by linarith [hw.2] : -1 ≤ -w)])
      have hlog_nn : 0 ≤ Real.log (1 + Real.exp (-1)) :=
        Real.log_nonneg (by linarith [Real.exp_pos (-1)])
      exact mul_le_mul hw2 (pow_le_pow_left₀ hlog_nn hlog 2) (sq_nonneg _) (sq_nonneg w)
    have h2 : ∫ w in (1 / 2 : ℝ)..(1 : ℝ), w ^ 2 * (Real.log (1 + Real.exp (-w))) ^ 2 ≤
        ∫ w in (0 : ℝ)..(1 : ℝ), w ^ 2 * (Real.log (1 + Real.exp (-w))) ^ 2 := by
      have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hcont_b.intervalIntegrable 0 (1 / 2)) (hcont_b.intervalIntegrable (1 / 2) 1)
      have hnn : 0 ≤ ∫ w in (0 : ℝ)..(1 / 2 : ℝ), w ^ 2 * (Real.log (1 + Real.exp (-w))) ^ 2 :=
        intervalIntegral.integral_nonneg (by norm_num) fun w _ => by positivity
      linarith
    have h3 : ∫ w in (0 : ℝ)..(1 : ℝ), w ^ 2 * (Real.log (1 + Real.exp (-w))) ^ 2 ≤
        C5Const - (45 / 8 : ℝ) * zetaReal 5 := by
      refine ge_of_tendsto hb_tendsto ?_
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with S hS
      exact hb_mono 1 S (by norm_num) hS
    linarith
  -- Strict upper bound `< 1/4` using the uniform gap on `[1/2, 1]`
  have hb_lt_quarter : C5Const - (45 / 8 : ℝ) * zetaReal 5 < 1 / 4 := by
    have hlog_gap : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → Real.log (1 + u) ≤ u - u ^ 2 / 6 := by
      intro u hu0 hu1
      have h := log_one_add_alternating_err hu0 2
      have hsum : ∑ n ∈ Finset.range 2, (-1 : ℝ) ^ n / (n + 1 : ℝ) * u ^ (n + 1) =
          u - u ^ 2 / 2 := by
        rw [Finset.sum_range_succ, Finset.sum_range_one]; norm_num; ring
      rw [hsum] at h
      have hup := (abs_le.mp h).2
      have hcube : u ^ 3 ≤ u ^ 2 := by nlinarith [sq_nonneg u]
      have hup' : Real.log (1 + u) - (u - u ^ 2 / 2) ≤ u ^ 3 / 3 := by
        calc Real.log (1 + u) - (u - u ^ 2 / 2)
            ≤ u ^ (2 + 1) / ((2 : ℕ) + 1 : ℝ) := hup
          _ = u ^ 3 / 3 := by push_cast; ring
      linarith
    have hsq_gap : ∀ w : ℝ, 1 / 2 ≤ w → w ≤ 1 →
        w ^ 2 * (Real.log (1 + Real.exp (-w))) ^ 2 + Real.exp (-3) / 24 ≤
          w ^ 2 * Real.exp (-((2 : ℝ) * w)) := by
      intro w hw1 hw2
      set u := Real.exp (-w)
      have hu0 : 0 < u := Real.exp_pos (-w)
      have hu1 : u ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hulo : Real.exp (-1) ≤ u := Real.exp_le_exp.mpr (by linarith)
      have hgap := hlog_gap u (le_of_lt hu0) hu1
      have hlog_nn : 0 ≤ Real.log (1 + u) := Real.log_nonneg (by linarith)
      have hdiff_ge : u ^ 3 / 6 ≤ u ^ 2 - (Real.log (1 + u)) ^ 2 := by
        have hfac : u ^ 2 - (Real.log (1 + u)) ^ 2 = (u - Real.log (1 + u)) * (u + Real.log (1 + u)) := by
          ring
        rw [hfac]
        have h1 : u ^ 2 / 6 ≤ u - Real.log (1 + u) := by linarith
        have h2 : u ≤ u + Real.log (1 + u) := by linarith
        have hmul := mul_le_mul h1 h2 (le_of_lt hu0) (le_trans (by positivity) h1)
        linarith [show u ^ 2 / 6 * u = u ^ 3 / 6 by ring]
      have hexp3 : Real.exp (-3) ≤ u ^ 3 := by
        have h3 : (Real.exp (-1)) ^ 3 = Real.exp (-3) := by
          rw [← Real.exp_nat_mul]; congr 1; norm_num
        rw [← h3]
        exact pow_le_pow_left₀ (le_of_lt (Real.exp_pos (-1))) hulo 3
      have hw2_ge : (1 / 4 : ℝ) ≤ w ^ 2 := by nlinarith
      have hgap_u : Real.exp (-3) / 6 ≤ u ^ 2 - (Real.log (1 + u)) ^ 2 := by linarith
      have hmul := mul_le_mul hw2_ge hgap_u (by positivity) (sq_nonneg w)
      have hu2 : u ^ 2 = Real.exp (-((2 : ℝ) * w)) := by
        dsimp only [u]; rw [sq, ← Real.exp_add]; congr 1; ring
      rw [hu2] at hmul
      linarith [show w ^ 2 * (Real.exp (-((2 : ℝ) * w)) - (Real.log (1 + u)) ^ 2) =
          w ^ 2 * Real.exp (-((2 : ℝ) * w)) - w ^ 2 * (Real.log (1 + u)) ^ 2 by ring]
    have hmid_gap :
        (∫ w in (1 / 2 : ℝ)..(1 : ℝ), w ^ 2 * (Real.log (1 + Real.exp (-w))) ^ 2) +
          Real.exp (-3) / 48 ≤
        ∫ w in (1 / 2 : ℝ)..(1 : ℝ), w ^ 2 * Real.exp (-((2 : ℝ) * w)) := by
      have hconst : ∫ _w in (1 / 2 : ℝ)..(1 : ℝ), (Real.exp (-3) / 24) = Real.exp (-3) / 48 := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [← hconst, ← intervalIntegral.integral_add (hcont_b.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _)]
      exact intervalIntegral.integral_mono_on (by norm_num)
        ((hcont_b.add continuous_const).intervalIntegrable _ _)
        (hcont_dom.intervalIntegrable _ _) fun w hw => hsq_gap w hw.1 hw.2
    have hbound_S : ∀ S : ℝ, 1 ≤ S →
        ∫ w in (0 : ℝ)..S, w ^ 2 * (Real.log (1 + Real.exp (-w))) ^ 2 ≤
          1 / 4 - Real.exp (-3) / 48 := by
      intro S hS
      have hsplit_b1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hcont_b.intervalIntegrable 0 (1 / 2)) (hcont_b.intervalIntegrable (1 / 2) 1)
      have hsplit_b2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hcont_b.intervalIntegrable 0 1) (hcont_b.intervalIntegrable 1 S)
      have hsplit_d1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hcont_dom.intervalIntegrable 0 (1 / 2)) (hcont_dom.intervalIntegrable (1 / 2) 1)
      have hsplit_d2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hcont_dom.intervalIntegrable 0 1) (hcont_dom.intervalIntegrable 1 S)
      have h01 : ∫ w in (0 : ℝ)..(1 / 2 : ℝ), w ^ 2 * (Real.log (1 + Real.exp (-w))) ^ 2 ≤
          ∫ w in (0 : ℝ)..(1 / 2 : ℝ), w ^ 2 * Real.exp (-((2 : ℝ) * w)) :=
        intervalIntegral.integral_mono_on (by norm_num) (hcont_b.intervalIntegrable _ _)
          (hcont_dom.intervalIntegrable _ _) fun w _ => hpt_le_dom w
      have h1S : ∫ w in (1 : ℝ)..S, w ^ 2 * (Real.log (1 + Real.exp (-w))) ^ 2 ≤
          ∫ w in (1 : ℝ)..S, w ^ 2 * Real.exp (-((2 : ℝ) * w)) :=
        intervalIntegral.integral_mono_on hS (hcont_b.intervalIntegrable _ _)
          (hcont_dom.intervalIntegrable _ _) fun w _ => hpt_le_dom w
      have hdom := hdom_le_quarter S (by linarith)
      linarith
    have hlim_le : C5Const - (45 / 8 : ℝ) * zetaReal 5 ≤ 1 / 4 - Real.exp (-3) / 48 := by
      refine le_of_tendsto hb_tendsto ?_
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with S hS
      exact hbound_S S hS
    have hpos_gap : 0 < Real.exp (-3) / 48 := by positivity
    linarith
  exact ⟨hc5_tendsto, by linarith, by linarith⟩

/-- Variance map `q_{t+1} = 2 E[φ_τ(√q_t z)²]` expressed via Eq. (5.4). -/
noncomputable def critGaussStep (τ q : ℝ) : ℝ :=
  q * (1 + 2 * Real.sqrt (2 / Real.pi) * (τ / Real.sqrt q) ^ 3 * critGaussKernelInt (τ / Real.sqrt q))

/-- **Theorem 5.3(ii), non-asymptotic two-sided variance bounds (Eq. (5.6)):**
For all `q > 0` and `τ > 0`, `q < critGaussStep τ q` and
`q + 2√(2/π) ζ(3) τ³/√q - √(2/π) C₅ τ⁵ / q^{3/2} ≤ critGaussStep τ q ≤ q + 2√(2/π) ζ(3) τ³/√q`. -/
theorem critGauss_two_sided_bounds {τ q : ℝ} (hτ : 0 < τ) (hq : 0 < q) :
    q < critGaussStep τ q ∧
    q + 2 * Real.sqrt (2 / Real.pi) * zetaReal 3 * (τ ^ 3 / Real.sqrt q) -
      Real.sqrt (2 / Real.pi) * C5Const * (τ ^ 5 / q ^ (3 / 2 : ℝ)) ≤ critGaussStep τ q ∧
    critGaussStep τ q ≤
      q + 2 * Real.sqrt (2 / Real.pi) * zetaReal 3 * (τ ^ 3 / Real.sqrt q) := by
  set t := τ / Real.sqrt q
  have ht : 0 < t := div_pos hτ (Real.sqrt_pos.mpr hq)
  have hcont_k : Continuous (fun w : ℝ => softplusKernel w * Real.exp (-(1 / 2 : ℝ) * t ^ 2 * w ^ 2)) :=
    softplusKernel_continuous.mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2)))
  have hcont_c5 : Continuous (fun w : ℝ => w ^ 2 * softplusKernel w) :=
    (continuous_id.pow 2).mul softplusKernel_continuous
  have hJ_pos : 0 < critGaussKernelInt t := by
    have h1 : 0 < ∫ w in (0 : ℝ)..(1 : ℝ),
        softplusKernel w * Real.exp (-(1 / 2 : ℝ) * t ^ 2 * w ^ 2) := by
      have hmin : 0 < Real.log (1 + Real.exp (-1)) ^ 2 * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
        have hlog : 0 < Real.log (1 + Real.exp (-1)) := Real.log_pos (by linarith [Real.exp_pos (-1)])
        positivity
      have hconst : ∫ _w in (0 : ℝ)..(1 : ℝ),
          (Real.log (1 + Real.exp (-1)) ^ 2 * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) =
          Real.log (1 + Real.exp (-1)) ^ 2 * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      have hle : ∫ _w in (0 : ℝ)..(1 : ℝ),
          (Real.log (1 + Real.exp (-1)) ^ 2 * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) ≤
          ∫ w in (0 : ℝ)..(1 : ℝ), softplusKernel w * Real.exp (-(1 / 2 : ℝ) * t ^ 2 * w ^ 2) := by
        refine intervalIntegral.integral_mono_on (by norm_num) (continuous_const.intervalIntegrable _ _)
          (hcont_k.intervalIntegrable 0 1) fun w hw => ?_
        have hlog : Real.log (1 + Real.exp (-1)) ≤ Real.log (1 + Real.exp (-w)) :=
          Real.log_le_log (by positivity) (by linarith [Real.exp_le_exp.mpr (by linarith [hw.2] : -1 ≤ -w)])
        have hk : Real.log (1 + Real.exp (-1)) ^ 2 ≤ softplusKernel w := by
          unfold softplusKernel
          have h1 : 0 ≤ w * Real.log (1 + Real.exp (-w)) :=
            mul_nonneg hw.1 (Real.log_nonneg (by linarith [Real.exp_pos (-w)]))
          have h2 : Real.log (1 + Real.exp (-1)) ^ 2 ≤ Real.log (1 + Real.exp (-w)) ^ 2 :=
            pow_le_pow_left₀ (Real.log_nonneg (by linarith [Real.exp_pos (-1)])) hlog 2
          linarith
        have hexp : Real.exp (-(1 / 2 : ℝ) * t ^ 2) ≤ Real.exp (-(1 / 2 : ℝ) * t ^ 2 * w ^ 2) := by
          apply Real.exp_le_exp.mpr
          have hw2 : w ^ 2 ≤ 1 := by nlinarith [hw.1, hw.2]
          nlinarith [sq_nonneg t]
        exact mul_le_mul hk hexp (le_of_lt (Real.exp_pos _)) (le_of_lt (softplusKernel_pos hw.1))
      linarith
    have h2 : ∫ w in (0 : ℝ)..(1 : ℝ),
        softplusKernel w * Real.exp (-(1 / 2 : ℝ) * t ^ 2 * w ^ 2) ≤ critGaussKernelInt t := by
      refine ge_of_tendsto (critGaussKernelInt_tendsto t) ?_
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with S hS
      have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hcont_k.intervalIntegrable 0 1) (hcont_k.intervalIntegrable 1 S)
      have hnn : 0 ≤ ∫ w in (1 : ℝ)..S, softplusKernel w * Real.exp (-(1 / 2 : ℝ) * t ^ 2 * w ^ 2) :=
        intervalIntegral.integral_nonneg hS fun w hw =>
          mul_nonneg (le_of_lt (softplusKernel_pos (by linarith [hw.1]))) (le_of_lt (Real.exp_pos _))
      linarith
    linarith
  have hJ_le : critGaussKernelInt t ≤ zetaReal 3 := by
    refine le_of_tendsto_of_tendsto (critGaussKernelInt_tendsto t) integral_softplusKernel_eq_zeta3 ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with S hS
    refine intervalIntegral.integral_mono_on hS (hcont_k.intervalIntegrable 0 S)
      (softplusKernel_continuous.intervalIntegrable 0 S) fun w hw => ?_
    have hexp : Real.exp (-(1 / 2 : ℝ) * t ^ 2 * w ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t, sq_nonneg w])
    simpa [mul_one] using mul_le_mul_of_nonneg_left hexp (le_of_lt (softplusKernel_pos hw.1))
  have hJ_ge : zetaReal 3 - (1 / 2 : ℝ) * t ^ 2 * C5Const ≤ critGaussKernelInt t := by
    have hlim_l : Tendsto (fun S : ℝ =>
        (∫ w in (0 : ℝ)..S, softplusKernel w) -
          (1 / 2 : ℝ) * t ^ 2 * ∫ w in (0 : ℝ)..S, w ^ 2 * softplusKernel w)
        atTop (𝓝 (zetaReal 3 - (1 / 2 : ℝ) * t ^ 2 * C5Const)) :=
      integral_softplusKernel_eq_zeta3.sub (C5_tendsto_and_bounds.1.const_mul _)
    refine le_of_tendsto_of_tendsto hlim_l (critGaussKernelInt_tendsto t) ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with S hS
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      (softplusKernel_continuous.intervalIntegrable 0 S)
      ((hcont_c5.intervalIntegrable 0 S).const_mul ((1 / 2 : ℝ) * t ^ 2))]
    refine intervalIntegral.integral_mono_on hS
      ((softplusKernel_continuous.intervalIntegrable 0 S).sub
        ((hcont_c5.intervalIntegrable 0 S).const_mul ((1 / 2 : ℝ) * t ^ 2)))
      (hcont_k.intervalIntegrable 0 S) fun w hw => ?_
    have hexp : 1 - (1 / 2 : ℝ) * t ^ 2 * w ^ 2 ≤ Real.exp (-(1 / 2 : ℝ) * t ^ 2 * w ^ 2) := by
      have h := Real.add_one_le_exp (-(1 / 2 : ℝ) * t ^ 2 * w ^ 2)
      linarith
    have hmul := mul_le_mul_of_nonneg_left hexp (le_of_lt (softplusKernel_pos hw.1))
    linarith [show softplusKernel w * (1 - (1 / 2 : ℝ) * t ^ 2 * w ^ 2) =
        softplusKernel w - (1 / 2 : ℝ) * t ^ 2 * (w ^ 2 * softplusKernel w) by ring]
  have h2pi_pos : 0 < Real.sqrt (2 / Real.pi) :=
    Real.sqrt_pos.mpr (div_pos (by norm_num) Real.pi_pos)
  have hsqrt_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  have hsqrt_sq : Real.sqrt q ^ 2 = q := Real.sq_sqrt (le_of_lt hq)
  have hq32 : q ^ (3 / 2 : ℝ) = q * Real.sqrt q := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hq, Real.rpow_one, Real.sqrt_eq_rpow]
  have halg1 : q * (2 * Real.sqrt (2 / Real.pi) * t ^ 3) =
      2 * Real.sqrt (2 / Real.pi) * (τ ^ 3 / Real.sqrt q) := by
    dsimp only [t]
    rw [div_pow, show Real.sqrt q ^ 3 = Real.sqrt q ^ 2 * Real.sqrt q by ring, hsqrt_sq]
    field_simp [ne_of_gt hq, ne_of_gt hsqrt_pos]
  have halg2 : q * (2 * Real.sqrt (2 / Real.pi) * t ^ 3 * ((1 / 2 : ℝ) * t ^ 2)) =
      Real.sqrt (2 / Real.pi) * (τ ^ 5 / q ^ (3 / 2 : ℝ)) := by
    rw [hq32]
    dsimp only [t]
    have hsq3 : Real.sqrt q ^ 3 = q * Real.sqrt q := by
      calc Real.sqrt q ^ 3 = Real.sqrt q ^ 2 * Real.sqrt q := by ring
        _ = q * Real.sqrt q := by rw [hsqrt_sq]
    rw [div_pow, div_pow, hsq3, hsqrt_sq]
    field_simp [ne_of_gt hq, ne_of_gt hsqrt_pos]
  refine ⟨?_, ?_, ?_⟩
  · unfold critGaussStep
    have hpos : 0 < q * (2 * Real.sqrt (2 / Real.pi) * t ^ 3 * critGaussKernelInt t) := by
      positivity
    linarith
  · unfold critGaussStep
    have h1 := mul_le_mul_of_nonneg_left hJ_ge (by positivity : 0 ≤ q * (2 * Real.sqrt (2 / Real.pi) * t ^ 3))
    have hstep_eq : q * (1 + 2 * Real.sqrt (2 / Real.pi) * t ^ 3 * critGaussKernelInt t) =
        q + q * (2 * Real.sqrt (2 / Real.pi) * t ^ 3) * critGaussKernelInt t := by ring
    rw [hstep_eq]
    have hlhs_eq :
        q * (2 * Real.sqrt (2 / Real.pi) * t ^ 3) * (zetaReal 3 - (1 / 2 : ℝ) * t ^ 2 * C5Const) =
        2 * Real.sqrt (2 / Real.pi) * zetaReal 3 * (τ ^ 3 / Real.sqrt q) -
          Real.sqrt (2 / Real.pi) * C5Const * (τ ^ 5 / q ^ (3 / 2 : ℝ)) := by
      have hr : q * (2 * Real.sqrt (2 / Real.pi) * t ^ 3) * (zetaReal 3 - (1 / 2 : ℝ) * t ^ 2 * C5Const) =
          (q * (2 * Real.sqrt (2 / Real.pi) * t ^ 3)) * zetaReal 3 -
          (q * (2 * Real.sqrt (2 / Real.pi) * t ^ 3 * ((1 / 2 : ℝ) * t ^ 2))) * C5Const := by ring
      rw [hr, halg1, halg2]; ring
    linarith
  · unfold critGaussStep
    have h1 := mul_le_mul_of_nonneg_left hJ_le (by positivity : 0 ≤ q * (2 * Real.sqrt (2 / Real.pi) * t ^ 3))
    have hstep_eq : q * (1 + 2 * Real.sqrt (2 / Real.pi) * t ^ 3 * critGaussKernelInt t) =
        q + q * (2 * Real.sqrt (2 / Real.pi) * t ^ 3) * critGaussKernelInt t := by ring
    have hrhs_eq : q * (2 * Real.sqrt (2 / Real.pi) * t ^ 3) * zetaReal 3 =
        2 * Real.sqrt (2 / Real.pi) * zetaReal 3 * (τ ^ 3 / Real.sqrt q) := by
      rw [halg1]; ring
    rw [hstep_eq]
    linarith

/-! ### Theorem 5.3(ii): Exact `t^{2/3}` scaling and `t^{-1/3}` algebraic self-cooling (Eq. (5.7)) -/

/-- Critical Gaussian Softplus variance recursion `q_{t+1} = critGaussStep τ q_t`. -/
noncomputable def critGaussIter (τ q0 : ℝ) : ℕ → ℝ
  | 0 => q0
  | t + 1 => critGaussStep τ (critGaussIter τ q0 t)

private lemma rpow_three_halves_bounds {q Δ : ℝ} (hq : 0 < q) (hΔ : 0 ≤ Δ) :
    q ^ (3 / 2 : ℝ) + (3 / 2 : ℝ) * Real.sqrt q * Δ ≤ (q + Δ) ^ (3 / 2 : ℝ) ∧
    (q + Δ) ^ (3 / 2 : ℝ) ≤
      q ^ (3 / 2 : ℝ) + (3 / 2 : ℝ) * Real.sqrt q * Δ + (1 / 2 : ℝ) * (Real.sqrt q)⁻¹ * Δ ^ 2 := by
  have hsq : Real.sqrt q ^ 2 = q := Real.sq_sqrt (le_of_lt hq)
  have hsqrt_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  have hq32 : q ^ (3 / 2 : ℝ) = q * Real.sqrt q := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hq, Real.rpow_one, Real.sqrt_eq_rpow]
  have hqΔ32_sq : ((q + Δ) ^ (3 / 2 : ℝ)) ^ 2 = (q + Δ) ^ 3 := by
    rw [← Real.rpow_natCast ((q + Δ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul (by linarith),
        show (3 / 2 : ℝ) * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hpos_r : 0 ≤ (q + Δ) ^ (3 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
  constructor
  · have hpos_l : 0 ≤ q ^ (3 / 2 : ℝ) + (3 / 2 : ℝ) * Real.sqrt q * Δ := by
      rw [hq32]; positivity
    have hsq_le : (q ^ (3 / 2 : ℝ) + (3 / 2 : ℝ) * Real.sqrt q * Δ) ^ 2 ≤ ((q + Δ) ^ (3 / 2 : ℝ)) ^ 2 := by
      rw [hqΔ32_sq, hq32]
      have hl : (q * Real.sqrt q + (3 / 2 : ℝ) * Real.sqrt q * Δ) ^ 2 =
          Real.sqrt q ^ 2 * (q + (3 / 2 : ℝ) * Δ) ^ 2 := by ring
      rw [hl, hsq]
      nlinarith [sq_nonneg Δ]
    nlinarith [sq_nonneg ((q + Δ) ^ (3 / 2 : ℝ) - (q ^ (3 / 2 : ℝ) + (3 / 2 : ℝ) * Real.sqrt q * Δ))]
  · have hpos_u : 0 ≤ q ^ (3 / 2 : ℝ) + (3 / 2 : ℝ) * Real.sqrt q * Δ +
        (1 / 2 : ℝ) * (Real.sqrt q)⁻¹ * Δ ^ 2 := by
      rw [hq32]; positivity
    have hsq_le : ((q + Δ) ^ (3 / 2 : ℝ)) ^ 2 ≤
        (q ^ (3 / 2 : ℝ) + (3 / 2 : ℝ) * Real.sqrt q * Δ + (1 / 2 : ℝ) * (Real.sqrt q)⁻¹ * Δ ^ 2) ^ 2 := by
      rw [hqΔ32_sq, hq32]
      have hne : Real.sqrt q ≠ 0 := ne_of_gt hsqrt_pos
      have hinv_sq : (Real.sqrt q)⁻¹ ^ 2 = q⁻¹ := by rw [inv_pow, hsq]
      have hdiff :
          (q * Real.sqrt q + (3 / 2 : ℝ) * Real.sqrt q * Δ + (1 / 2 : ℝ) * (Real.sqrt q)⁻¹ * Δ ^ 2) ^ 2 -
            (q + Δ) ^ 3 =
          (1 / 4 : ℝ) * q * Δ ^ 2 + (1 / 2 : ℝ) * Δ ^ 3 + (1 / 4 : ℝ) * q⁻¹ * Δ ^ 4 := by
        have h1 : (q * Real.sqrt q + (3 / 2 : ℝ) * Real.sqrt q * Δ +
            (1 / 2 : ℝ) * (Real.sqrt q)⁻¹ * Δ ^ 2) ^ 2 =
            q ^ 2 * Real.sqrt q ^ 2 + 3 * q * Real.sqrt q ^ 2 * Δ +
            (9 / 4 : ℝ) * Real.sqrt q ^ 2 * Δ ^ 2 +
            q * (Real.sqrt q * (Real.sqrt q)⁻¹) * Δ ^ 2 +
            (3 / 2 : ℝ) * (Real.sqrt q * (Real.sqrt q)⁻¹) * Δ ^ 3 +
            (1 / 4 : ℝ) * (Real.sqrt q)⁻¹ ^ 2 * Δ ^ 4 := by ring
        rw [h1, hsq, mul_inv_cancel₀ hne, hinv_sq]
        ring
      have hnn : 0 ≤ (1 / 4 : ℝ) * q * Δ ^ 2 + (1 / 2 : ℝ) * Δ ^ 3 + (1 / 4 : ℝ) * q⁻¹ * Δ ^ 4 := by
        positivity
      linarith
    nlinarith [sq_nonneg ((q ^ (3 / 2 : ℝ) + (3 / 2 : ℝ) * Real.sqrt q * Δ +
      (1 / 2 : ℝ) * (Real.sqrt q)⁻¹ * Δ ^ 2) - (q + Δ) ^ (3 / 2 : ℝ))]

private lemma sum_rpow_neg_two_thirds_le (t : ℕ) :
    ∑ s ∈ Finset.range t, ((s + 1 : ℕ) : ℝ) ^ (-(2 / 3 : ℝ)) ≤ 3 * (t : ℝ) ^ (1 / 3 : ℝ) := by
  have hstep : ∀ s : ℕ,
      ((s + 1 : ℕ) : ℝ) ^ (-(2 / 3 : ℝ)) ≤
        3 * (((s + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ) - (s : ℝ) ^ (1 / 3 : ℝ)) := by
    intro s
    set a := (s : ℝ) ^ (1 / 3 : ℝ)
    set b := ((s + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ)
    have ha0 : 0 ≤ a := Real.rpow_nonneg (Nat.cast_nonneg s) _
    have hbpos : 0 < b := Real.rpow_pos_of_pos (by positivity) _
    have hab : a ≤ b := Real.rpow_le_rpow (Nat.cast_nonneg s) (by push_cast; linarith) (by norm_num)
    have ha3 : a ^ 3 = (s : ℝ) := by
      dsimp only [a]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg s),
          show (1 / 3 : ℝ) * ((3 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
    have hb3 : b ^ 3 = (s : ℝ) + 1 := by
      dsimp only [b]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          show (1 / 3 : ℝ) * ((3 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
      push_cast; rfl
    have hdiff : (b - a) * (b ^ 2 + b * a + a ^ 2) = 1 := by
      have : (b - a) * (b ^ 2 + b * a + a ^ 2) = b ^ 3 - a ^ 3 := by ring
      linarith
    have hle : b ^ 2 + b * a + a ^ 2 ≤ 3 * b ^ 2 := by nlinarith
    have hba_nn : 0 ≤ b - a := sub_nonneg.mpr hab
    have h1 : 1 ≤ (b - a) * (3 * b ^ 2) := by
      calc 1 = (b - a) * (b ^ 2 + b * a + a ^ 2) := hdiff.symm
        _ ≤ (b - a) * (3 * b ^ 2) := mul_le_mul_of_nonneg_left hle hba_nn
    have hb2_eq : ((s + 1 : ℕ) : ℝ) ^ (-(2 / 3 : ℝ)) = (b ^ 2)⁻¹ := by
      dsimp only [b]
      rw [Real.rpow_neg (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 2; norm_num
    rw [hb2_eq]
    have hb2_pos : 0 < b ^ 2 := sq_pos_of_pos hbpos
    rw [inv_le_iff_one_le_mul₀ hb2_pos]
    linarith
  calc ∑ s ∈ Finset.range t, ((s + 1 : ℕ) : ℝ) ^ (-(2 / 3 : ℝ))
      ≤ ∑ s ∈ Finset.range t, 3 * (((s + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ) - (s : ℝ) ^ (1 / 3 : ℝ)) :=
        Finset.sum_le_sum fun s _ => hstep s
    _ = 3 * ∑ s ∈ Finset.range t, (((s + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ) - (s : ℝ) ^ (1 / 3 : ℝ)) := by
        rw [← Finset.mul_sum]
    _ = 3 * ((t : ℝ) ^ (1 / 3 : ℝ) - (0 : ℝ) ^ (1 / 3 : ℝ)) := by
        rw [Finset.sum_range_sub (fun s : ℕ => (s : ℝ) ^ (1 / 3 : ℝ)) t, Nat.cast_zero]
    _ = 3 * (t : ℝ) ^ (1 / 3 : ℝ) := by
        rw [Real.zero_rpow (by norm_num), sub_zero]

private lemma critGaussIter_pos_and_strictMono {τ q0 : ℝ} (hτ : 0 < τ) (hq0 : 0 < q0) :
    ∀ t : ℕ, 0 < critGaussIter τ q0 t ∧ critGaussIter τ q0 t < critGaussIter τ q0 (t + 1) := by
  intro t
  induction t with
  | zero =>
    exact ⟨hq0, (critGauss_two_sided_bounds hτ hq0).1⟩
  | succ t ih =>
    have hpos : 0 < critGaussIter τ q0 (t + 1) := lt_trans ih.1 ih.2
    exact ⟨hpos, (critGauss_two_sided_bounds hτ hpos).1⟩

private lemma critGaussIter_tendsto_atTop {τ q0 : ℝ} (hτ : 0 < τ) (hq0 : 0 < q0) :
    Tendsto (critGaussIter τ q0) atTop atTop := by
  let q := critGaussIter τ q0
  have hq_pos : ∀ t : ℕ, 0 < q t ∧ q t < q (t + 1) := critGaussIter_pos_and_strictMono hτ hq0
  have hq_mono : Monotone q := monotone_nat_of_le_succ fun t => le_of_lt (hq_pos t).2
  have hq_ge_q0 : ∀ t : ℕ, q0 ≤ q t := fun t => hq_mono (Nat.zero_le t)
  by_contra hnot
  have hbdd : ∃ M : ℝ, ∀ t : ℕ, q t ≤ M := by
    rw [Filter.tendsto_atTop_atTop] at hnot
    push Not at hnot
    obtain ⟨M, hM⟩ := hnot
    refine ⟨M, fun t => ?_⟩
    obtain ⟨n, hn, hqn⟩ := hM t
    exact le_trans (hq_mono hn) (le_of_lt hqn)
  obtain ⟨M, hM⟩ := hbdd
  have hM_pos : 0 < M := lt_of_lt_of_le hq0 (hM 0)
  set tMax := τ / Real.sqrt q0
  have hJ_lb : 0 < critGaussKernelInt tMax := by
    have hstep := (critGauss_two_sided_bounds hτ hq0).1
    unfold critGaussStep at hstep
    have hpos_pref : 0 < q0 * (2 * Real.sqrt (2 / Real.pi) * tMax ^ 3) := by
      dsimp only [tMax]; positivity
    nlinarith
  have hJ_anti : ∀ t₁ t₂ : ℝ, 0 < t₁ → t₁ ≤ t₂ →
      critGaussKernelInt t₂ ≤ critGaussKernelInt t₁ := by
    intro t₁ t₂ ht1 h12
    refine le_of_tendsto_of_tendsto (critGaussKernelInt_tendsto t₂) (critGaussKernelInt_tendsto t₁) ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with S hS
    have hcont1 : Continuous (fun w : ℝ => softplusKernel w * Real.exp (-(1 / 2 : ℝ) * t₁ ^ 2 * w ^ 2)) :=
      softplusKernel_continuous.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2)))
    have hcont2 : Continuous (fun w : ℝ => softplusKernel w * Real.exp (-(1 / 2 : ℝ) * t₂ ^ 2 * w ^ 2)) :=
      softplusKernel_continuous.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2)))
    refine intervalIntegral.integral_mono_on hS (hcont2.intervalIntegrable 0 S)
      (hcont1.intervalIntegrable 0 S) fun w hw => ?_
    have hexp : Real.exp (-(1 / 2 : ℝ) * t₂ ^ 2 * w ^ 2) ≤ Real.exp (-(1 / 2 : ℝ) * t₁ ^ 2 * w ^ 2) := by
      apply Real.exp_le_exp.mpr
      have : t₁ ^ 2 ≤ t₂ ^ 2 := pow_le_pow_left₀ (le_of_lt ht1) h12 2
      nlinarith [sq_nonneg w]
    exact mul_le_mul_of_nonneg_left hexp (le_of_lt (softplusKernel_pos hw.1))
  set cStep := 2 * Real.sqrt (2 / Real.pi) * (τ ^ 3 / Real.sqrt M) * critGaussKernelInt tMax
  have hcStep_pos : 0 < cStep := by dsimp only [cStep]; positivity
  have hstep_ge : ∀ t : ℕ, q t + cStep ≤ q (t + 1) := by
    intro t
    have hqt_pos := (hq_pos t).1
    have hqt_ge := hq_ge_q0 t
    have hqt_le := hM t
    have hτt_le : τ / Real.sqrt (q t) ≤ tMax :=
      div_le_div_of_nonneg_left (le_of_lt hτ) (Real.sqrt_pos.mpr hq0) (Real.sqrt_le_sqrt hqt_ge)
    have hJt := hJ_anti (τ / Real.sqrt (q t)) tMax (div_pos hτ (Real.sqrt_pos.mpr hqt_pos)) hτt_le
    have hsqrt_le : Real.sqrt (q t) ≤ Real.sqrt M := Real.sqrt_le_sqrt hqt_le
    have hdiv_ge : τ ^ 3 / Real.sqrt M ≤ τ ^ 3 / Real.sqrt (q t) :=
      div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hqt_pos) hsqrt_le
    change q t + cStep ≤ critGaussStep τ (q t)
    unfold critGaussStep
    have halg : q t * (2 * Real.sqrt (2 / Real.pi) * (τ / Real.sqrt (q t)) ^ 3) =
        2 * Real.sqrt (2 / Real.pi) * (τ ^ 3 / Real.sqrt (q t)) := by
      rw [div_pow, show Real.sqrt (q t) ^ 3 = Real.sqrt (q t) ^ 2 * Real.sqrt (q t) by ring,
          Real.sq_sqrt (le_of_lt hqt_pos)]
      field_simp [ne_of_gt hqt_pos, ne_of_gt (Real.sqrt_pos.mpr hqt_pos)]
    have h1 : q t * (1 + 2 * Real.sqrt (2 / Real.pi) * (τ / Real.sqrt (q t)) ^ 3 *
        critGaussKernelInt (τ / Real.sqrt (q t))) =
        q t + 2 * Real.sqrt (2 / Real.pi) * (τ ^ 3 / Real.sqrt (q t)) *
        critGaussKernelInt (τ / Real.sqrt (q t)) := by
      rw [mul_add, mul_one, ← mul_assoc, halg]
    rw [h1]
    have h2 : cStep ≤ 2 * Real.sqrt (2 / Real.pi) * (τ ^ 3 / Real.sqrt (q t)) *
        critGaussKernelInt (τ / Real.sqrt (q t)) := by
      dsimp only [cStep]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hdiv_ge (by positivity)) hJt
        (le_of_lt hJ_lb) (by positivity)
    linarith
  have hlin : ∀ t : ℕ, q0 + cStep * (t : ℝ) ≤ q t := by
    intro t
    induction t with
    | zero => simp [q, critGaussIter]
    | succ t ih =>
      have h := hstep_ge t
      push_cast; linarith
  obtain ⟨T, hT⟩ := exists_nat_gt ((M - q0) / cStep)
  have h1 := hlin T
  have h2 := hM T
  have h3 : M - q0 < cStep * (T : ℝ) := by
    have := (div_lt_iff₀ hcStep_pos).mp hT; linarith
  linarith

private lemma abs_sq_sub_one_le_cube {r : ℝ} (hr : 0 ≤ r) : |r ^ 2 - 1| ≤ |r ^ 3 - 1| := by
  have h1 : r ^ 2 - 1 = (r - 1) * (r + 1) := by ring
  have h2 : r ^ 3 - 1 = (r - 1) * (r ^ 2 + r + 1) := by ring
  have hr1 : 0 ≤ r + 1 := by linarith
  have hr2p : 0 ≤ r ^ 2 + r + 1 := by positivity
  rw [h1, h2, abs_mul, abs_mul, abs_of_nonneg hr1, abs_of_nonneg hr2p]
  exact mul_le_mul_of_nonneg_left (by linarith [sq_nonneg r]) (abs_nonneg _)

private lemma abs_inv_sub_one_le_cube {r rMin : ℝ} (hr : 0 < r) (hrMin : 0 < rMin)
    (hge : rMin ≤ r) : |r⁻¹ - 1| ≤ |r ^ 3 - 1| / rMin := by
  have h1 : r⁻¹ - 1 = -(r - 1) / r := by field_simp [ne_of_gt hr]; ring
  have h2 : r ^ 3 - 1 = (r - 1) * (r ^ 2 + r + 1) := by ring
  have hr2p : 0 < r ^ 2 + r + 1 := by positivity
  rw [h1, h2, abs_div, abs_neg, abs_of_pos hr, abs_mul, abs_of_pos hr2p]
  calc |r - 1| / r ≤ |r - 1| / rMin := div_le_div_of_nonneg_left (abs_nonneg _) hrMin hge
    _ ≤ |r - 1| * (r ^ 2 + r + 1) / rMin := by
        apply div_le_div_of_nonneg_right _ (le_of_lt hrMin)
        have hge1 : 1 ≤ r ^ 2 + r + 1 := by linarith [sq_nonneg r]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hge1 (abs_nonneg (r - 1))

private lemma tendsto_nat_rpow_neg_two_thirds :
    Tendsto (fun t : ℕ => (t : ℝ) ^ (-(2 / 3 : ℝ))) atTop (𝓝 0) := by
  have hpos : Tendsto (fun t : ℕ => (t : ℝ) ^ (2 / 3 : ℝ)) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro M
    obtain ⟨N, hN⟩ := exists_nat_ge (max 1 M ^ 2)
    refine ⟨max 1 N, fun t ht => ?_⟩
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast le_trans (le_max_left 1 N) ht
    have htN : max 1 M ^ 2 ≤ (t : ℝ) :=
      le_trans hN (Nat.cast_le.mpr (le_trans (le_max_right 1 N) ht))
    have hm1 : 1 ≤ max 1 M := le_max_left 1 M
    have hm0 : 0 ≤ max 1 M := by linarith
    have hsq : max 1 M ^ (3 : ℕ) ≤ (t : ℝ) ^ (2 : ℕ) := by
      have hm2 : max 1 M ^ 3 ≤ max 1 M ^ 4 := by
        calc max 1 M ^ 3 = max 1 M ^ 3 * 1 := (mul_one _).symm
          _ ≤ max 1 M ^ 3 * max 1 M := mul_le_mul_of_nonneg_left hm1 (pow_nonneg hm0 3)
          _ = max 1 M ^ 4 := by ring
      have h4 : max 1 M ^ 4 ≤ (t : ℝ) ^ 2 := by
        have : (max 1 M ^ 2) ^ 2 ≤ (t : ℝ) ^ 2 :=
          pow_le_pow_left₀ (sq_nonneg _) htN 2
        linarith [show (max 1 M ^ 2) ^ 2 = max 1 M ^ 4 by ring]
      linarith
    have hr : (max 1 M ^ (3 : ℕ)) ^ (1 / 3 : ℝ) ≤ ((t : ℝ) ^ (2 : ℕ)) ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow (pow_nonneg hm0 3) hsq (by norm_num)
    rw [← Real.rpow_natCast (max 1 M) 3, ← Real.rpow_mul hm0,
        show ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one,
        ← Real.rpow_natCast (t : ℝ) 2, ← Real.rpow_mul (by linarith),
        show ((2 : ℕ) : ℝ) * (1 / 3 : ℝ) = (2 / 3 : ℝ) by norm_num] at hr
    exact le_trans (le_max_right 1 M) hr
  have hinv : Tendsto (fun t : ℕ => ((t : ℝ) ^ (2 / 3 : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hpos
  refine hinv.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with t _
  rw [Real.rpow_neg (Nat.cast_nonneg t)]

/-- **Theorem 5.3(ii), exact `t^{2/3}` scaling and `t^{-1/3}` algebraic self-cooling (Eq. (5.7)):**
With `K₀ = 3 √(2/π) ζ(3)`:
1. `|q_t^{3/2} - K₀ τ³ t| ≤ C t^{1/3}` for all `t ≥ 1`;
2. `|q_t / (K₀^{2/3} τ² t^{2/3}) - 1| ≤ C' t^{-2/3}` and `q_t / (K₀^{2/3} τ² t^{2/3}) → 1`;
3. `|(τ / √q_t) / (K₀ t)^{-1/3} - 1| ≤ C'' t^{-2/3}` and `(τ / √q_t) / (K₀ t)^{-1/3} → 1`. -/
theorem critGauss_asymptotic_t23_and_self_cooling {τ q0 : ℝ} (hτ : 0 < τ) (hq0 : 0 < q0) :
    let q := critGaussIter τ q0
    let K0 := 3 * Real.sqrt (2 / Real.pi) * zetaReal 3
    (∃ C > 0, ∀ t : ℕ, 1 ≤ t →
      |(q t) ^ (3 / 2 : ℝ) - K0 * τ ^ 3 * (t : ℝ)| ≤ C * (t : ℝ) ^ (1 / 3 : ℝ)) ∧
    (∃ C > 0, ∀ t : ℕ, 1 ≤ t →
      |q t / (K0 ^ (2 / 3 : ℝ) * τ ^ 2 * (t : ℝ) ^ (2 / 3 : ℝ)) - 1| ≤
        C * (t : ℝ) ^ (-(2 / 3 : ℝ))) ∧
    Tendsto (fun t : ℕ => q t / (K0 ^ (2 / 3 : ℝ) * τ ^ 2 * (t : ℝ) ^ (2 / 3 : ℝ))) atTop (𝓝 1) ∧
    (∃ C > 0, ∀ t : ℕ, 1 ≤ t →
      |(τ / Real.sqrt (q t)) / ((K0 * (t : ℝ)) ^ (-(1 / 3 : ℝ))) - 1| ≤
        C * (t : ℝ) ^ (-(2 / 3 : ℝ))) ∧
    Tendsto (fun t : ℕ => (τ / Real.sqrt (q t)) / ((K0 * (t : ℝ)) ^ (-(1 / 3 : ℝ)))) atTop (𝓝 1) := by
  intro q K0
  have h2pi_pos : 0 < Real.sqrt (2 / Real.pi) :=
    Real.sqrt_pos.mpr (div_pos (by norm_num) Real.pi_pos)
  have hz3 : 0 < zetaReal 3 := zetaReal_pos (by norm_num)
  have hK0_pos : 0 < K0 := by dsimp only [K0]; positivity
  have hC5_pos : 0 < C5Const := by
    have hz5 : 0 < zetaReal 5 := zetaReal_pos (by norm_num)
    linarith [C5_tendsto_and_bounds.2.1]
  set A : ℝ := 2 * Real.sqrt (2 / Real.pi) * zetaReal 3 * τ ^ 3
  set B : ℝ := Real.sqrt (2 / Real.pi) * C5Const * τ ^ 5
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  have h32A : (3 / 2 : ℝ) * A = K0 * τ ^ 3 := by dsimp only [A, K0]; ring
  have hq_pos : ∀ t : ℕ, 0 < q t ∧ q t < q (t + 1) := critGaussIter_pos_and_strictMono hτ hq0
  have hq_mono : Monotone q := monotone_nat_of_le_succ fun t => le_of_lt (hq_pos t).2
  have hq_ge_q0 : ∀ t : ℕ, q0 ≤ q t := fun t => hq_mono (Nat.zero_le t)
  have hq_atTop : Tendsto q atTop atTop := critGaussIter_tendsto_atTop hτ hq0
  -- Step 2: Exact non-asymptotic increment bounds on `u_t = q_t^{3/2}`
  let u : ℕ → ℝ := fun t => (q t) ^ (3 / 2 : ℝ)
  have hu_pos : ∀ t : ℕ, 0 < u t := fun t => Real.rpow_pos_of_pos (hq_pos t).1 _
  have hu_inc_lo : ∀ t : ℕ, (3 / 2 : ℝ) * A - (3 / 2 : ℝ) * B / q t ≤ u (t + 1) - u t := by
    intro t
    have hqt := (hq_pos t).1
    have hΔ := sub_nonneg.mpr (le_of_lt (hq_pos t).2)
    have hlo := (rpow_three_halves_bounds hqt hΔ).1
    rw [show q t + (q (t + 1) - q t) = q (t + 1) by ring] at hlo
    have h2s := (critGauss_two_sided_bounds hτ hqt).2.1
    change q t + 2 * Real.sqrt (2 / Real.pi) * zetaReal 3 * (τ ^ 3 / Real.sqrt (q t)) -
      Real.sqrt (2 / Real.pi) * C5Const * (τ ^ 5 / (q t) ^ (3 / 2 : ℝ)) ≤ q (t + 1) at h2s
    have hq32 : (q t) ^ (3 / 2 : ℝ) = q t * Real.sqrt (q t) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hqt, Real.rpow_one, Real.sqrt_eq_rpow]
    have hΔ_lb : A / Real.sqrt (q t) - B / (q t * Real.sqrt (q t)) ≤ q (t + 1) - q t := by
      dsimp only [A, B]; rw [hq32] at h2s; linarith [
        show 2 * Real.sqrt (2 / Real.pi) * zetaReal 3 * (τ ^ 3 / Real.sqrt (q t)) =
          2 * Real.sqrt (2 / Real.pi) * zetaReal 3 * τ ^ 3 / Real.sqrt (q t) by ring,
        show Real.sqrt (2 / Real.pi) * C5Const * (τ ^ 5 / (q t * Real.sqrt (q t))) =
          Real.sqrt (2 / Real.pi) * C5Const * τ ^ 5 / (q t * Real.sqrt (q t)) by ring]
    have hmul := mul_le_mul_of_nonneg_left hΔ_lb (by positivity : 0 ≤ (3 / 2 : ℝ) * Real.sqrt (q t))
    have hsr : Real.sqrt (q t) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hqt)
    have halg : (3 / 2 : ℝ) * Real.sqrt (q t) * (A / Real.sqrt (q t) - B / (q t * Real.sqrt (q t))) =
        (3 / 2 : ℝ) * A - (3 / 2 : ℝ) * B / q t := by
      field_simp [hsr, ne_of_gt hqt]
    dsimp only [u]; linarith
  have hu_inc_hi : ∀ t : ℕ, u (t + 1) - u t ≤ (3 / 2 : ℝ) * A + A ^ 2 / (2 * u t) := by
    intro t
    have hqt := (hq_pos t).1
    have hΔ := sub_nonneg.mpr (le_of_lt (hq_pos t).2)
    have hhi := (rpow_three_halves_bounds hqt hΔ).2
    rw [show q t + (q (t + 1) - q t) = q (t + 1) by ring] at hhi
    have h2s := (critGauss_two_sided_bounds hτ hqt).2.2
    change q (t + 1) ≤ q t + 2 * Real.sqrt (2 / Real.pi) * zetaReal 3 * (τ ^ 3 / Real.sqrt (q t)) at h2s
    have hΔ_ub : q (t + 1) - q t ≤ A / Real.sqrt (q t) := by
      dsimp only [A]; linarith [
        show 2 * Real.sqrt (2 / Real.pi) * zetaReal 3 * (τ ^ 3 / Real.sqrt (q t)) =
          2 * Real.sqrt (2 / Real.pi) * zetaReal 3 * τ ^ 3 / Real.sqrt (q t) by ring]
    have h1 := mul_le_mul_of_nonneg_left hΔ_ub (by positivity : 0 ≤ (3 / 2 : ℝ) * Real.sqrt (q t))
    have h2 : (q (t + 1) - q t) ^ 2 ≤ (A / Real.sqrt (q t)) ^ 2 :=
      pow_le_pow_left₀ hΔ hΔ_ub 2
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (1 / 2 : ℝ) * (Real.sqrt (q t))⁻¹)
    have hsr : Real.sqrt (q t) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hqt)
    have hu_eq : u t = q t * Real.sqrt (q t) := by
      dsimp only [u]
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hqt, Real.rpow_one, Real.sqrt_eq_rpow]
    have halg1 : (3 / 2 : ℝ) * Real.sqrt (q t) * (A / Real.sqrt (q t)) = (3 / 2 : ℝ) * A := by
      field_simp [hsr]
    have halg2 : (1 / 2 : ℝ) * (Real.sqrt (q t))⁻¹ * (A / Real.sqrt (q t)) ^ 2 = A ^ 2 / (2 * u t) := by
      rw [hu_eq, div_pow, Real.sq_sqrt (le_of_lt hqt)]
      field_simp [hsr, ne_of_gt hqt]
    dsimp only [u]; linarith
  -- Step 3: Linear lower bound `u t ≥ c₁ (t + 1)` for all `t : ℕ`
  obtain ⟨T0, hT0⟩ := Filter.tendsto_atTop_atTop.mp hq_atTop (2 * B / A)
  have hu_lin_tail : ∀ k : ℕ, u T0 + (3 / 4 : ℝ) * A * (k : ℝ) ≤ u (T0 + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hge : 2 * B / A ≤ q (T0 + k) := hT0 (T0 + k) (by omega)
      have hqt_pos := (hq_pos (T0 + k)).1
      have hB_le : (3 / 2 : ℝ) * B / q (T0 + k) ≤ (3 / 4 : ℝ) * A := by
        rw [div_le_iff₀ hqt_pos]
        have hmul := (div_le_iff₀ hA_pos).mp hge
        linarith
      have hinc := hu_inc_lo (T0 + k)
      rw [show T0 + (k + 1) = (T0 + k) + 1 by omega]
      push_cast; linarith
  set c1 : ℝ := min (u 0 / (T0 + 1 : ℝ)) ((3 / 4 : ℝ) * A / (T0 + 1 : ℝ))
  have hc1_pos : 0 < c1 := lt_min (div_pos (hu_pos 0) (by positivity))
    (div_pos (by positivity) (by positivity))
  have hu_ge_lin : ∀ t : ℕ, c1 * ((t + 1 : ℕ) : ℝ) ≤ u t := by
    intro t
    by_cases ht : t < T0
    · have hle : ((t + 1 : ℕ) : ℝ) ≤ (T0 + 1 : ℝ) := by exact_mod_cast (by omega : t + 1 ≤ T0 + 1)
      have hc1_le : c1 ≤ u 0 / (T0 + 1 : ℝ) := min_le_left _ _
      have hu_mono : u 0 ≤ u t := Real.rpow_le_rpow (le_of_lt hq0) (hq_ge_q0 t) (by norm_num)
      calc c1 * ((t + 1 : ℕ) : ℝ)
          ≤ (u 0 / (T0 + 1 : ℝ)) * (T0 + 1 : ℝ) :=
            mul_le_mul hc1_le hle (by positivity) (by positivity)
        _ = u 0 := div_mul_cancel₀ _ (by positivity)
        _ ≤ u t := hu_mono
    · push Not at ht
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
      have htail := hu_lin_tail k
      have huT0 : u 0 ≤ u T0 := Real.rpow_le_rpow (le_of_lt hq0) (hq_ge_q0 T0) (by norm_num)
      have hc1_a : c1 * (T0 + 1 : ℝ) ≤ u 0 := by
        have := mul_le_mul_of_nonneg_right (min_le_left (u 0 / (T0 + 1 : ℝ)) ((3 / 4 : ℝ) * A / (T0 + 1 : ℝ)))
          (by positivity : (0 : ℝ) ≤ (T0 + 1 : ℝ))
        rwa [div_mul_cancel₀ _ (by positivity)] at this
      have hc1_b : c1 ≤ (3 / 4 : ℝ) * A := by
        have h1 : c1 ≤ (3 / 4 : ℝ) * A / (T0 + 1 : ℝ) := min_le_right _ _
        have h2 : (3 / 4 : ℝ) * A / (T0 + 1 : ℝ) ≤ (3 / 4 : ℝ) * A :=
          div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) T0])
        exact h1.trans h2
      have hmul_k : c1 * (k : ℝ) ≤ (3 / 4 : ℝ) * A * (k : ℝ) :=
        mul_le_mul_of_nonneg_right hc1_b (Nat.cast_nonneg k)
      have hcast : ((T0 + k + 1 : ℕ) : ℝ) = (T0 + 1 : ℝ) + (k : ℝ) := by push_cast; ring
      rw [hcast, mul_add]
      linarith
  -- Step 4: Bootstrap `O(t^{1/3})` bound on `|u t - K0 τ³ t|`
  set D : ℝ := max ((3 / 2 : ℝ) * B / (c1 ^ (2 / 3 : ℝ))) (A ^ 2 / (2 * c1))
  have hD_pos : 0 < D := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hinc_err : ∀ s : ℕ, |u (s + 1) - u s - (3 / 2 : ℝ) * A| ≤ D * ((s + 1 : ℕ) : ℝ) ^ (-(2 / 3 : ℝ)) := by
    intro s
    have hs1_pos : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) := by positivity
    have hs1_ge1 : (1 : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le s)
    have hq_from_u : (c1 * ((s + 1 : ℕ) : ℝ)) ^ (2 / 3 : ℝ) ≤ q s := by
      have h1 := Real.rpow_le_rpow (by positivity) (hu_ge_lin s) (by norm_num : (0 : ℝ) ≤ 2 / 3)
      have h2 : (u s) ^ (2 / 3 : ℝ) = q s := by
        dsimp only [u]
        rw [← Real.rpow_mul (le_of_lt (hq_pos s).1),
            show (3 / 2 : ℝ) * (2 / 3 : ℝ) = 1 by norm_num, Real.rpow_one]
      rwa [h2] at h1
    rw [Real.mul_rpow (le_of_lt hc1_pos) (le_of_lt hs1_pos)] at hq_from_u
    have hlo_err : (3 / 2 : ℝ) * B / q s ≤ D * ((s + 1 : ℕ) : ℝ) ^ (-(2 / 3 : ℝ)) := by
      calc (3 / 2 : ℝ) * B / q s
          ≤ (3 / 2 : ℝ) * B / (c1 ^ (2 / 3 : ℝ) * ((s + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hq_from_u
        _ = ((3 / 2 : ℝ) * B / c1 ^ (2 / 3 : ℝ)) * ((s + 1 : ℕ) : ℝ) ^ (-(2 / 3 : ℝ)) := by
            rw [Real.rpow_neg (le_of_lt hs1_pos)]; ring
        _ ≤ D * ((s + 1 : ℕ) : ℝ) ^ (-(2 / 3 : ℝ)) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (le_of_lt hs1_pos) _)
    have hhi_err : A ^ 2 / (2 * u s) ≤ D * ((s + 1 : ℕ) : ℝ) ^ (-(2 / 3 : ℝ)) := by
      have hinv_le : (((s + 1 : ℕ) : ℝ))⁻¹ ≤ ((s + 1 : ℕ) : ℝ) ^ (-(2 / 3 : ℝ)) := by
        rw [Real.rpow_neg (le_of_lt hs1_pos)]
        apply inv_anti₀ (by positivity)
        calc ((s + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ)
            ≤ ((s + 1 : ℕ) : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hs1_ge1 (by norm_num)
          _ = ((s + 1 : ℕ) : ℝ) := Real.rpow_one _
      calc A ^ 2 / (2 * u s)
          ≤ A ^ 2 / (2 * (c1 * ((s + 1 : ℕ) : ℝ))) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (mul_le_mul_of_nonneg_left (hu_ge_lin s) (by norm_num))
        _ = (A ^ 2 / (2 * c1)) * (((s + 1 : ℕ) : ℝ))⁻¹ := by ring
        _ ≤ D * ((s + 1 : ℕ) : ℝ) ^ (-(2 / 3 : ℝ)) :=
            mul_le_mul (le_max_right _ _) hinv_le (by positivity) (le_of_lt hD_pos)
    rw [abs_le]
    exact ⟨by linarith [hu_inc_lo s], by linarith [hu_inc_hi s]⟩
  have hmain_u : ∀ t : ℕ, 1 ≤ t →
      |u t - K0 * τ ^ 3 * (t : ℝ)| ≤ (u 0 + 3 * D) * (t : ℝ) ^ (1 / 3 : ℝ) := by
    intro t ht
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    have ht13 : (1 : ℝ) ≤ (t : ℝ) ^ (1 / 3 : ℝ) := Real.one_le_rpow ht1 (by norm_num)
    have htele : u t - u 0 - (3 / 2 : ℝ) * A * (t : ℝ) =
        ∑ s ∈ Finset.range t, (u (s + 1) - u s - (3 / 2 : ℝ) * A) := by
      rw [Finset.sum_sub_distrib, Finset.sum_range_sub u t, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul]
      ring
    have habs_sum : |u t - u 0 - (3 / 2 : ℝ) * A * (t : ℝ)| ≤ 3 * D * (t : ℝ) ^ (1 / 3 : ℝ) := by
      rw [htele]
      calc |∑ s ∈ Finset.range t, (u (s + 1) - u s - (3 / 2 : ℝ) * A)|
          ≤ ∑ s ∈ Finset.range t, |u (s + 1) - u s - (3 / 2 : ℝ) * A| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ s ∈ Finset.range t, D * ((s + 1 : ℕ) : ℝ) ^ (-(2 / 3 : ℝ)) :=
            Finset.sum_le_sum fun s _ => hinc_err s
        _ = D * ∑ s ∈ Finset.range t, ((s + 1 : ℕ) : ℝ) ^ (-(2 / 3 : ℝ)) := by
            rw [← Finset.mul_sum]
        _ ≤ D * (3 * (t : ℝ) ^ (1 / 3 : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_rpow_neg_two_thirds_le t) (le_of_lt hD_pos)
        _ = 3 * D * (t : ℝ) ^ (1 / 3 : ℝ) := by ring
    rw [← h32A]
    calc |u t - (3 / 2 : ℝ) * A * (t : ℝ)|
        = |(u t - u 0 - (3 / 2 : ℝ) * A * (t : ℝ)) + u 0| := by congr 1; ring
      _ ≤ |u t - u 0 - (3 / 2 : ℝ) * A * (t : ℝ)| + |u 0| := abs_add_le _ _
      _ = |u t - u 0 - (3 / 2 : ℝ) * A * (t : ℝ)| + u 0 := by rw [abs_of_pos (hu_pos 0)]
      _ ≤ 3 * D * (t : ℝ) ^ (1 / 3 : ℝ) + u 0 * (t : ℝ) ^ (1 / 3 : ℝ) := by
          have := mul_le_mul_of_nonneg_left ht13 (le_of_lt (hu_pos 0))
          linarith
      _ = (u 0 + 3 * D) * (t : ℝ) ^ (1 / 3 : ℝ) := by ring
  set C0 := u 0 + 3 * D
  have hC0_pos : 0 < C0 := by dsimp only [C0]; linarith [hu_pos 0]
  set C1 := C0 / (K0 * τ ^ 3)
  have hC1_pos : 0 < C1 := div_pos hC0_pos (by positivity)
  have hrel_u : ∀ t : ℕ, 1 ≤ t →
      |u t / (K0 * τ ^ 3 * (t : ℝ)) - 1| ≤ C1 * (t : ℝ) ^ (-(2 / 3 : ℝ)) := by
    intro t ht
    have htpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one ht)
    have hden_pos : 0 < K0 * τ ^ 3 * (t : ℝ) := by positivity
    have hrew : u t / (K0 * τ ^ 3 * (t : ℝ)) - 1 =
        (u t - K0 * τ ^ 3 * (t : ℝ)) / (K0 * τ ^ 3 * (t : ℝ)) := by
      field_simp [ne_of_gt hden_pos]
    rw [hrew, abs_div, abs_of_pos hden_pos]
    calc |u t - K0 * τ ^ 3 * (t : ℝ)| / (K0 * τ ^ 3 * (t : ℝ))
        ≤ (C0 * (t : ℝ) ^ (1 / 3 : ℝ)) / (K0 * τ ^ 3 * (t : ℝ)) :=
          div_le_div_of_nonneg_right (hmain_u t ht) (le_of_lt hden_pos)
      _ = C1 * (t : ℝ) ^ (-(2 / 3 : ℝ)) := by
          dsimp only [C1]
          have hpow : (t : ℝ) ^ (1 / 3 : ℝ) / (t : ℝ) = (t : ℝ) ^ (-(2 / 3 : ℝ)) := by
            calc (t : ℝ) ^ (1 / 3 : ℝ) / (t : ℝ)
                = (t : ℝ) ^ (1 / 3 : ℝ) / (t : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
              _ = (t : ℝ) ^ ((1 / 3 : ℝ) - 1) := (Real.rpow_sub htpos _ _).symm
              _ = (t : ℝ) ^ (-(2 / 3 : ℝ)) := by norm_num
          rw [show C0 * (t : ℝ) ^ (1 / 3 : ℝ) / (K0 * τ ^ 3 * (t : ℝ)) =
              (C0 / (K0 * τ ^ 3)) * ((t : ℝ) ^ (1 / 3 : ℝ) / (t : ℝ)) by ring, hpow]
  -- Algebraic ratio identities for `q_t` and `τ̃_t`
  have hq_ratio_eq : ∀ t : ℕ, 1 ≤ t →
      q t / (K0 ^ (2 / 3 : ℝ) * τ ^ 2 * (t : ℝ) ^ (2 / 3 : ℝ)) =
        (u t / (K0 * τ ^ 3 * (t : ℝ))) ^ (2 / 3 : ℝ) := by
    intro t ht
    have htpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one ht)
    rw [Real.div_rpow (le_of_lt (hu_pos t)) (by positivity)]
    have hnum : (u t) ^ (2 / 3 : ℝ) = q t := by
      dsimp only [u]
      rw [← Real.rpow_mul (le_of_lt (hq_pos t).1),
          show (3 / 2 : ℝ) * (2 / 3 : ℝ) = 1 by norm_num, Real.rpow_one]
    have hden : (K0 * τ ^ 3 * (t : ℝ)) ^ (2 / 3 : ℝ) =
        K0 ^ (2 / 3 : ℝ) * τ ^ 2 * (t : ℝ) ^ (2 / 3 : ℝ) := by
      rw [Real.mul_rpow (by positivity) (le_of_lt htpos),
          Real.mul_rpow (le_of_lt hK0_pos) (by positivity)]
      congr 2
      rw [← Real.rpow_natCast τ 3, ← Real.rpow_mul (le_of_lt hτ),
          show ((3 : ℕ) : ℝ) * (2 / 3 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hnum, hden]
  have hq_rel : ∀ t : ℕ, 1 ≤ t →
      |q t / (K0 ^ (2 / 3 : ℝ) * τ ^ 2 * (t : ℝ) ^ (2 / 3 : ℝ)) - 1| ≤
        C1 * (t : ℝ) ^ (-(2 / 3 : ℝ)) := by
    intro t ht
    rw [hq_ratio_eq t ht]
    have htpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one ht)
    set y := u t / (K0 * τ ^ 3 * (t : ℝ))
    have hy : 0 < y := div_pos (hu_pos t) (by positivity)
    set r := y ^ (1 / 3 : ℝ)
    have hr : 0 ≤ r := Real.rpow_nonneg (le_of_lt hy) _
    have hr2 : y ^ (2 / 3 : ℝ) = r ^ 2 := by
      dsimp only [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hy)]; congr 1; norm_num
    have hr3 : y = r ^ 3 := by
      dsimp only [r]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hy),
          show (1 / 3 : ℝ) * ((3 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
    rw [hr2]
    exact (abs_sq_sub_one_le_cube hr).trans (by rw [← hr3]; exact hrel_u t ht)
  have htneg23_zero : Tendsto (fun t : ℕ => (t : ℝ) ^ (-(2 / 3 : ℝ))) atTop (𝓝 0) :=
    tendsto_nat_rpow_neg_two_thirds
  have hq_lim : Tendsto (fun t : ℕ => q t / (K0 ^ (2 / 3 : ℝ) * τ ^ 2 * (t : ℝ) ^ (2 / 3 : ℝ)))
      atTop (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
      (by simpa using htneg23_zero.const_mul C1)
    filter_upwards [Filter.eventually_ge_atTop 1] with t ht
    rw [Real.norm_eq_abs]
    exact hq_rel t ht
  -- Self-cooling ratio for `τ̃_t = τ / √q_t`
  have hcool_eq : ∀ t : ℕ, 1 ≤ t →
      (τ / Real.sqrt (q t)) / ((K0 * (t : ℝ)) ^ (-(1 / 3 : ℝ))) =
        ((u t / (K0 * τ ^ 3 * (t : ℝ))) ^ (1 / 3 : ℝ))⁻¹ := by
    intro t ht
    have htpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one ht)
    have hqt := (hq_pos t).1
    rw [Real.div_rpow (le_of_lt (hu_pos t)) (by positivity), inv_div]
    have hnum : (u t) ^ (1 / 3 : ℝ) = Real.sqrt (q t) := by
      dsimp only [u]
      rw [← Real.rpow_mul (le_of_lt hqt), Real.sqrt_eq_rpow]
      congr 1; norm_num
    have hden : (K0 * τ ^ 3 * (t : ℝ)) ^ (1 / 3 : ℝ) = τ * (K0 * (t : ℝ)) ^ (1 / 3 : ℝ) := by
      rw [show K0 * τ ^ 3 * (t : ℝ) = τ ^ 3 * (K0 * (t : ℝ)) by ring,
          Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_natCast τ 3, ← Real.rpow_mul (le_of_lt hτ),
          show ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one]
    rw [hnum, hden, Real.rpow_neg (by positivity), div_inv_eq_mul, div_mul_eq_mul_div]
  -- Bound `r_t ≥ rMin > 0` uniformly for all `t ≥ 1` since `u t ≥ c1 t`
  set rMin : ℝ := (c1 / (K0 * τ ^ 3)) ^ (1 / 3 : ℝ)
  have hrMin_pos : 0 < rMin := Real.rpow_pos_of_pos (div_pos hc1_pos (by positivity)) _
  set C2 := C1 / rMin
  have hC2_pos : 0 < C2 := div_pos hC1_pos hrMin_pos
  have hcool_rel : ∀ t : ℕ, 1 ≤ t →
      |(τ / Real.sqrt (q t)) / ((K0 * (t : ℝ)) ^ (-(1 / 3 : ℝ))) - 1| ≤
        C2 * (t : ℝ) ^ (-(2 / 3 : ℝ)) := by
    intro t ht
    rw [hcool_eq t ht]
    have htpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one ht)
    set y := u t / (K0 * τ ^ 3 * (t : ℝ))
    have hy : 0 < y := div_pos (hu_pos t) (by positivity)
    set r := y ^ (1 / 3 : ℝ)
    have hr_pos : 0 < r := Real.rpow_pos_of_pos hy _
    have hr_ge : rMin ≤ r := by
      dsimp only [rMin, r, y]
      apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
      have hu_t : c1 * (t : ℝ) ≤ u t := by
        have h := hu_ge_lin t
        have h1 : (t : ℝ) ≤ ((t + 1 : ℕ) : ℝ) := by push_cast; linarith
        exact le_trans (mul_le_mul_of_nonneg_left h1 (le_of_lt hc1_pos)) h
      calc c1 / (K0 * τ ^ 3) = (c1 * (t : ℝ)) / (K0 * τ ^ 3 * (t : ℝ)) := by
            field_simp [ne_of_gt htpos, ne_of_gt hK0_pos, ne_of_gt hτ]
        _ ≤ u t / (K0 * τ ^ 3 * (t : ℝ)) := div_le_div_of_nonneg_right hu_t (by positivity)
    have hr3 : y = r ^ 3 := by
      dsimp only [r]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hy),
          show (1 / 3 : ℝ) * ((3 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
    calc |r⁻¹ - 1| ≤ |y - 1| / rMin := by
          rw [hr3]; exact abs_inv_sub_one_le_cube hr_pos hrMin_pos hr_ge
      _ ≤ (C1 * (t : ℝ) ^ (-(2 / 3 : ℝ))) / rMin :=
          div_le_div_of_nonneg_right (hrel_u t ht) (le_of_lt hrMin_pos)
      _ = C2 * (t : ℝ) ^ (-(2 / 3 : ℝ)) := by dsimp only [C2]; ring
  have hcool_lim : Tendsto (fun t : ℕ =>
      (τ / Real.sqrt (q t)) / ((K0 * (t : ℝ)) ^ (-(1 / 3 : ℝ)))) atTop (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
      (by simpa using htneg23_zero.const_mul C2)
    filter_upwards [Filter.eventually_ge_atTop 1] with t ht
    rw [Real.norm_eq_abs]
    exact hcool_rel t ht
  exact ⟨⟨C0, hC0_pos, hmain_u⟩, ⟨C1, hC1_pos, hq_rel⟩, hq_lim, ⟨C2, hC2_pos, hcool_rel⟩, hcool_lim⟩

end RGShapleyBellman
