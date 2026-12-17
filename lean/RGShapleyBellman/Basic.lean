import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
# Core Operators for ReLU and Softplus Shapley–Bellman Games

Formalizes the Gaubert–Vlassopoulos sign-doubled Shapley–Bellman operator `T^l_τ`
(Eqs. (1.1)–(1.4)), the Softplus/ReLU family `φ_τ`, the logistic sigmoid `σ`,
multi-layer network composition, and Proposition 5.1 (scale–temperature RG duality).
-/

namespace RGShapleyBellman

open scoped BigOperators
open Filter Topology

/-! ### Positive and negative parts -/

/-- Positive part `x⁺ = max(x, 0)`. -/
def posPart (x : ℝ) : ℝ := max x 0

/-- Negative part `x⁻ = max(-x, 0)`. -/
def negPart (x : ℝ) : ℝ := max (-x) 0

lemma posPart_nonneg (x : ℝ) : 0 ≤ posPart x := le_max_right x 0

lemma negPart_nonneg (x : ℝ) : 0 ≤ negPart x := le_max_right (-x) 0

lemma posPart_sub_negPart (x : ℝ) : posPart x - negPart x = x := by
  unfold posPart negPart
  rcases le_total x 0 with hx | hx
  · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx)]
    ring
  · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]
    ring

lemma posPart_add_negPart (x : ℝ) : posPart x + negPart x = |x| := by
  unfold posPart negPart
  rcases le_total x 0 with hx | hx
  · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), abs_of_nonpos hx]
    ring
  · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), abs_of_nonneg hx]
    ring

lemma posPart_eq_half_add_abs (x : ℝ) : posPart x = (x + |x|) / 2 := by
  have h1 := posPart_sub_negPart x
  have h2 := posPart_add_negPart x
  linarith

lemma negPart_eq_half_sub_abs (x : ℝ) : negPart x = (|x| - x) / 2 := by
  have h1 := posPart_sub_negPart x
  have h2 := posPart_add_negPart x
  linarith

lemma posPart_of_nonneg {x : ℝ} (hx : 0 ≤ x) : posPart x = x := max_eq_left hx

lemma posPart_of_nonpos {x : ℝ} (hx : x ≤ 0) : posPart x = 0 := max_eq_right hx

lemma negPart_of_nonneg {x : ℝ} (hx : 0 ≤ x) : negPart x = 0 :=
  max_eq_right (neg_nonpos.mpr hx)

lemma negPart_of_nonpos {x : ℝ} (hx : x ≤ 0) : negPart x = -x :=
  max_eq_left (neg_nonneg.mpr hx)

lemma posPart_neg (x : ℝ) : posPart (-x) = negPart x := rfl

lemma negPart_neg (x : ℝ) : negPart (-x) = posPart x := by
  simp only [negPart, posPart, neg_neg]

lemma posPart_mul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (x : ℝ) :
    posPart (c * x) = c * posPart x := by
  unfold posPart
  rw [mul_max_of_nonneg x 0 hc, mul_zero]

lemma negPart_mul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (x : ℝ) :
    negPart (c * x) = c * negPart x := by
  unfold negPart
  rw [mul_max_of_nonneg (-x) 0 hc, mul_zero]
  congr 1
  ring

/-! ### Softplus / ReLU activation family `φ_τ` and logistic sigmoid `σ` -/

/-- The ReLU (`τ = 0`) and entropic Softplus (`τ > 0`) activation family (Eq. (1.4)). -/
noncomputable def phi (τ z : ℝ) : ℝ :=
  if τ = 0 then max 0 z else τ * Real.log (1 + Real.exp (z / τ))

/-- Logistic sigmoid `σ(x) = (1 + e^{-x})^{-1}`. -/
noncomputable def sigmoid (x : ℝ) : ℝ := (1 + Real.exp (-x))⁻¹

lemma phi_zero (z : ℝ) : phi 0 z = max 0 z := if_pos rfl

lemma phi_pos {τ : ℝ} (hτ : 0 < τ) (z : ℝ) :
    phi τ z = τ * Real.log (1 + Real.exp (z / τ)) :=
  if_neg (ne_of_gt hτ)

lemma sigmoid_pos (x : ℝ) : 0 < sigmoid x := by
  unfold sigmoid
  positivity

lemma sigmoid_lt_one (x : ℝ) : sigmoid x < 1 := by
  unfold sigmoid
  have h1 : (1 : ℝ) < 1 + Real.exp (-x) := by
    have he : 0 < Real.exp (-x) := Real.exp_pos (-x)
    linarith
  exact inv_lt_one_of_one_lt₀ h1

lemma sigmoid_nonneg (x : ℝ) : 0 ≤ sigmoid x := le_of_lt (sigmoid_pos x)

lemma sigmoid_le_one (x : ℝ) : sigmoid x ≤ 1 := le_of_lt (sigmoid_lt_one x)

lemma sigmoid_eq_exp_div (x : ℝ) : sigmoid x = Real.exp x / (1 + Real.exp x) := by
  unfold sigmoid
  have he : 0 < Real.exp x := Real.exp_pos x
  have h1 : (1 : ℝ) + Real.exp (-x) ≠ 0 := by positivity
  have h2 : (1 : ℝ) + Real.exp x ≠ 0 := by positivity
  rw [Real.exp_neg]
  field_simp
  ring

lemma one_sub_sigmoid (x : ℝ) : 1 - sigmoid x = sigmoid (-x) := by
  unfold sigmoid
  rw [neg_neg, Real.exp_neg]
  have he : 0 < Real.exp x := Real.exp_pos x
  have h1 : (1 : ℝ) + Real.exp x ≠ 0 := by positivity
  have h2 : (1 : ℝ) + (Real.exp x)⁻¹ ≠ 0 := by positivity
  field_simp
  ring

lemma sigmoid_strictMono : StrictMono sigmoid := by
  intro a b hab
  unfold sigmoid
  have ha : 0 < 1 + Real.exp (-a) := by positivity
  have hb : 0 < 1 + Real.exp (-b) := by positivity
  have hlt : 1 + Real.exp (-b) < 1 + Real.exp (-a) := by
    gcongr
  exact (inv_lt_inv₀ ha hb).mpr hlt

lemma sigmoid_continuous : Continuous sigmoid := by
  unfold sigmoid
  apply Continuous.inv₀
  · exact continuous_const.add (Real.continuous_exp.comp continuous_neg)
  · intro x
    positivity

lemma hasDerivAt_sigmoid (x : ℝ) :
    HasDerivAt sigmoid (sigmoid x * (1 - sigmoid x)) x := by
  have h1 : HasDerivAt (fun y : ℝ => 1 + Real.exp (-y)) (-Real.exp (-x)) x := by
    have hneg : HasDerivAt (fun y : ℝ => -y) (-1) x := (hasDerivAt_id x).neg
    have hexp := hneg.exp
    refine ((hasDerivAt_const x (1 : ℝ)).add hexp).congr_deriv ?_
    ring
  have hne : (1 : ℝ) + Real.exp (-x) ≠ 0 := by positivity
  have hinv := h1.inv hne
  refine hinv.congr_deriv ?_
  unfold sigmoid
  field_simp
  ring

lemma phi_nonneg {τ : ℝ} (hτ : 0 ≤ τ) (z : ℝ) : 0 ≤ phi τ z := by
  rcases eq_or_lt_of_le hτ with rfl | hpos
  · rw [phi_zero]
    exact le_max_left 0 z
  · rw [phi_pos hpos]
    have hge : (1 : ℝ) ≤ 1 + Real.exp (z / τ) := by
      have := Real.exp_pos (z / τ)
      linarith
    exact mul_nonneg hτ (Real.log_nonneg hge)

lemma phi_strictPos {τ : ℝ} (hτ : 0 < τ) (z : ℝ) : 0 < phi τ z := by
  rw [phi_pos hτ]
  have hgt : (1 : ℝ) < 1 + Real.exp (z / τ) := by
    have := Real.exp_pos (z / τ)
    linarith
  exact mul_pos hτ (Real.log_pos hgt)

lemma phi_sub_self_eq {τ : ℝ} (hτ : 0 ≤ τ) (z : ℝ) : phi τ z - z = phi τ (-z) := by
  rcases eq_or_lt_of_le hτ with rfl | hpos
  · rw [phi_zero, phi_zero]
    rcases le_total z 0 with hz | hz
    · rw [max_eq_left hz, max_eq_right (neg_nonneg.mpr hz)]
      ring
    · rw [max_eq_right hz, max_eq_left (neg_nonpos.mpr hz)]
      ring
  · rw [phi_pos hpos, phi_pos hpos]
    have hτne : τ ≠ 0 := ne_of_gt hpos
    have hexp_pos : 0 < Real.exp (z / τ) := Real.exp_pos (z / τ)
    have h1 : 0 < 1 + Real.exp (-z / τ) := by positivity
    have hprod : 1 + Real.exp (z / τ) = Real.exp (z / τ) * (1 + Real.exp (-z / τ)) := by
      rw [mul_add, mul_one, ← Real.exp_add]
      have harg : z / τ + -z / τ = 0 := by ring
      rw [harg, Real.exp_zero]
      ring
    rw [hprod, Real.log_mul (ne_of_gt hexp_pos) (ne_of_gt h1), Real.log_exp]
    field_simp
    ring

lemma phi_ge_self {τ : ℝ} (hτ : 0 ≤ τ) (z : ℝ) : z ≤ phi τ z := by
  have h := phi_nonneg hτ (-z)
  linarith [phi_sub_self_eq hτ z]

lemma max_zero_le_phi {τ : ℝ} (hτ : 0 ≤ τ) (z : ℝ) : max 0 z ≤ phi τ z :=
  max_le (phi_nonneg hτ z) (phi_ge_self hτ z)

lemma phi_sub_max_eq {τ : ℝ} (hτ : 0 < τ) (z : ℝ) :
    phi τ z - max 0 z = τ * Real.log (1 + Real.exp (-|z| / τ)) := by
  rcases le_total z 0 with hz | hz
  · rw [max_eq_left hz, sub_zero, abs_of_nonpos hz, neg_neg, phi_pos hτ]
  · rw [max_eq_right hz, abs_of_nonneg hz, phi_sub_self_eq (le_of_lt hτ) z, phi_pos hτ]

lemma phi_sub_max_even {τ : ℝ} (hτ : 0 ≤ τ) (z : ℝ) :
    phi τ (-z) - max 0 (-z) = phi τ z - max 0 z := by
  rcases eq_or_lt_of_le hτ with rfl | hpos
  · simp only [phi_zero, sub_self]
  · rw [phi_sub_max_eq hpos (-z), phi_sub_max_eq hpos z, abs_neg]

lemma phi_upper_tail {τ : ℝ} (hτ : 0 < τ) {z : ℝ} (hz : 0 ≤ z) :
    phi τ z - z ≤ τ * Real.exp (-z / τ) := by
  have hsub := phi_sub_max_eq hτ z
  rw [max_eq_right hz, abs_of_nonneg hz] at hsub
  rw [hsub]
  have hlog : Real.log (1 + Real.exp (-z / τ)) ≤ Real.exp (-z / τ) := by
    have hpos : 0 < 1 + Real.exp (-z / τ) := by positivity
    linarith [Real.log_le_sub_one_of_pos hpos]
  exact mul_le_mul_of_nonneg_left hlog (le_of_lt hτ)

lemma phi_mono {τ : ℝ} (hτ : 0 ≤ τ) : Monotone (phi τ) := by
  intro a b hab
  rcases eq_or_lt_of_le hτ with rfl | hpos
  · simp only [phi_zero]
    exact max_le_max_left 0 hab
  · rw [phi_pos hpos, phi_pos hpos]
    gcongr

lemma phi_strictMono {τ : ℝ} (hτ : 0 < τ) : StrictMono (phi τ) := by
  intro a b hab
  rw [phi_pos hτ, phi_pos hτ]
  apply mul_lt_mul_of_pos_left _ hτ
  apply Real.log_lt_log (by positivity)
  have hdiv : a / τ < b / τ := div_lt_div_of_pos_right hab hτ
  linarith [Real.exp_lt_exp.mpr hdiv]

lemma phi_sub_le_sub {τ : ℝ} (hτ : 0 ≤ τ) {a b : ℝ} (hab : a ≤ b) :
    phi τ b - phi τ a ≤ b - a := by
  rcases eq_or_lt_of_le hτ with rfl | hpos
  · simp only [phi_zero]
    rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
    · rw [max_eq_left ha, max_eq_left hb]; linarith
    · rw [max_eq_left ha, max_eq_right hb]; linarith
    · rw [max_eq_right ha, max_eq_left hb]; linarith
    · rw [max_eq_right ha, max_eq_right hb]
  · rw [phi_pos hpos, phi_pos hpos]
    have hτne : τ ≠ 0 := ne_of_gt hpos
    have hexp_ge : 1 ≤ Real.exp ((b - a) / τ) :=
      Real.one_le_exp (div_nonneg (sub_nonneg.mpr hab) (le_of_lt hpos))
    have hle : 1 + Real.exp (b / τ) ≤ Real.exp ((b - a) / τ) * (1 + Real.exp (a / τ)) := by
      have hmul : Real.exp ((b - a) / τ) * Real.exp (a / τ) = Real.exp (b / τ) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [mul_add, mul_one, hmul]
      linarith
    have hlog : Real.log (1 + Real.exp (b / τ)) ≤
        (b - a) / τ + Real.log (1 + Real.exp (a / τ)) := by
      calc Real.log (1 + Real.exp (b / τ))
          ≤ Real.log (Real.exp ((b - a) / τ) * (1 + Real.exp (a / τ))) :=
            Real.log_le_log (by positivity) hle
        _ = (b - a) / τ + Real.log (1 + Real.exp (a / τ)) := by
            rw [Real.log_mul (ne_of_gt (Real.exp_pos _)) (by positivity), Real.log_exp]
    have hmul' := mul_le_mul_of_nonneg_left hlog (le_of_lt hpos)
    have hrhs : τ * ((b - a) / τ + Real.log (1 + Real.exp (a / τ))) =
        (b - a) + τ * Real.log (1 + Real.exp (a / τ)) := by
      field_simp
    linarith

lemma phi_sub_lt_sub {τ : ℝ} (hτ : 0 < τ) {a b : ℝ} (hab : a < b) :
    phi τ b - phi τ a < b - a := by
  rw [phi_pos hτ, phi_pos hτ]
  have hτne : τ ≠ 0 := ne_of_gt hτ
  have hexp_gt : 1 < Real.exp ((b - a) / τ) :=
    Real.one_lt_exp_iff.mpr (div_pos (sub_pos.mpr hab) hτ)
  have hlt : 1 + Real.exp (b / τ) < Real.exp ((b - a) / τ) * (1 + Real.exp (a / τ)) := by
    have hmul : Real.exp ((b - a) / τ) * Real.exp (a / τ) = Real.exp (b / τ) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [mul_add, mul_one, hmul]
    linarith
  have hlog : Real.log (1 + Real.exp (b / τ)) <
      (b - a) / τ + Real.log (1 + Real.exp (a / τ)) := by
    calc Real.log (1 + Real.exp (b / τ))
        < Real.log (Real.exp ((b - a) / τ) * (1 + Real.exp (a / τ))) :=
          Real.log_lt_log (by positivity) hlt
      _ = (b - a) / τ + Real.log (1 + Real.exp (a / τ)) := by
          rw [Real.log_mul (ne_of_gt (Real.exp_pos _)) (by positivity), Real.log_exp]
  have hmul' := mul_lt_mul_of_pos_left hlog hτ
  have hrhs : τ * ((b - a) / τ + Real.log (1 + Real.exp (a / τ))) =
      (b - a) + τ * Real.log (1 + Real.exp (a / τ)) := by
    field_simp
  linarith

/-- `φ_τ` is globally `1`-Lipschitz for every `τ ≥ 0`. -/
theorem phi_one_lipschitz {τ : ℝ} (hτ : 0 ≤ τ) (a b : ℝ) :
    |phi τ a - phi τ b| ≤ |a - b| := by
  rcases le_total a b with hab | hba
  · have hmono : phi τ a ≤ phi τ b := phi_mono hτ hab
    rw [abs_of_nonpos (sub_nonpos.mpr hmono), abs_of_nonpos (sub_nonpos.mpr hab)]
    linarith [phi_sub_le_sub hτ hab]
  · have hmono : phi τ b ≤ phi τ a := phi_mono hτ hba
    rw [abs_of_nonneg (sub_nonneg.mpr hmono), abs_of_nonneg (sub_nonneg.mpr hba)]
    exact phi_sub_le_sub hτ hba

/-- For `τ > 0`, `φ_τ` is strictly `1`-contractive: `|φ_τ(a) - φ_τ(b)| < |a - b|` for `a ≠ b`. -/
theorem phi_strict_one_lipschitz {τ : ℝ} (hτ : 0 < τ) {a b : ℝ} (hne : a ≠ b) :
    |phi τ a - phi τ b| < |a - b| := by
  rcases lt_or_gt_of_ne hne with hab | hba
  · have hmono : phi τ a < phi τ b := phi_strictMono hτ hab
    rw [abs_of_neg (sub_neg.mpr hmono), abs_of_neg (sub_neg.mpr hab)]
    linarith [phi_sub_lt_sub hτ hab]
  · have hmono : phi τ b < phi τ a := phi_strictMono hτ hba
    rw [abs_of_pos (sub_pos.mpr hmono), abs_of_pos (sub_pos.mpr hba)]
    exact phi_sub_lt_sub hτ hba

lemma phi_continuous {τ : ℝ} (hτ : 0 ≤ τ) : Continuous (phi τ) := by
  rcases eq_or_lt_of_le hτ with rfl | hpos
  · have heq : phi 0 = fun z => max 0 z := funext phi_zero
    rw [heq]
    exact continuous_const.max continuous_id
  · have heq : phi τ = fun z => τ * Real.log (1 + Real.exp (z / τ)) :=
      funext (phi_pos hpos)
    rw [heq]
    refine continuous_const.mul (Continuous.log ?_ ?_)
    · exact continuous_const.add (Real.continuous_exp.comp (continuous_id.div_const τ))
    · intro z
      positivity

/-- Exact derivative `φ'_τ(z) = σ(z / τ)` for `τ > 0`. -/
theorem hasDerivAt_phi {τ : ℝ} (hτ : 0 < τ) (z : ℝ) :
    HasDerivAt (phi τ) (sigmoid (z / τ)) z := by
  have heq : phi τ = fun y => τ * Real.log (1 + Real.exp (y / τ)) :=
    funext (phi_pos hτ)
  rw [heq]
  have hdiv : HasDerivAt (fun y : ℝ => y / τ) (1 / τ) z := (hasDerivAt_id z).div_const τ
  have hexp := hdiv.exp
  have hadd : HasDerivAt (fun y : ℝ => 1 + Real.exp (y / τ)) (Real.exp (z / τ) * (1 / τ)) z := by
    refine ((hasDerivAt_const z (1 : ℝ)).add hexp).congr_deriv ?_
    ring
  have hne : (1 : ℝ) + Real.exp (z / τ) ≠ 0 := by positivity
  have hlog := hadd.log hne
  have hmul := hlog.const_mul τ
  refine hmul.congr_deriv ?_
  rw [sigmoid_eq_exp_div]
  have hτne : τ ≠ 0 := ne_of_gt hτ
  field_simp

lemma hasDerivAt_phi_zero_of_pos {z : ℝ} (hz : 0 < z) : HasDerivAt (phi 0) 1 z := by
  have hev : phi 0 =ᶠ[𝓝 z] id := by
    filter_upwards [IsOpen.mem_nhds isOpen_Ioi hz] with y hy
    rw [phi_zero, max_eq_right (le_of_lt hy), id]
  exact hev.hasDerivAt_iff.mpr (hasDerivAt_id z)

lemma hasDerivAt_phi_zero_of_neg {z : ℝ} (hz : z < 0) : HasDerivAt (phi 0) 0 z := by
  have hev : phi 0 =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
    filter_upwards [IsOpen.mem_nhds isOpen_Iio hz] with y hy
    rw [phi_zero, max_eq_left (le_of_lt hy)]
  exact hev.hasDerivAt_iff.mpr (hasDerivAt_const z (0 : ℝ))

/-! ### Single-stage and multi-layer Shapley–Bellman operators -/

/-- Row `L₁`-scale ("discount factor") `γ^l_i = ∑_j |W^l_{i,j}|` (Eq. (1.1)). -/
def rowDiscount {kOut kIn : ℕ} (W : Fin kOut → Fin kIn → ℝ) (i : Fin kOut) : ℝ :=
  ∑ j : Fin kIn, |W i j|

lemma rowDiscount_nonneg {kOut kIn : ℕ} (W : Fin kOut → Fin kIn → ℝ) (i : Fin kOut) :
    0 ≤ rowDiscount W i :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- Single-stage sign-doubled Shapley–Bellman operator `T^l_τ : ℝ^{2k_in} → ℝ^{2k_out}`
(Eqs. (1.2)–(1.3)). -/
noncomputable def shapleyOp {kOut kIn : ℕ} (τ : ℝ)
    (W : Fin kOut → Fin kIn → ℝ) (b : Fin kOut → ℝ)
    (V : (Fin kIn → ℝ) × (Fin kIn → ℝ)) : (Fin kOut → ℝ) × (Fin kOut → ℝ) :=
  (fun i => phi τ (b i + ∑ j : Fin kIn, (posPart (W i j) * V.1 j + negPart (W i j) * V.2 j)),
   fun i => -phi τ (b i - ∑ j : Fin kIn, (posPart (W i j) * V.2 j + negPart (W i j) * V.1 j)))

/-- Coordinatewise monotonicity of the Shapley–Bellman operator for every `τ ≥ 0`. -/
theorem shapleyOp_mono {kOut kIn : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (W : Fin kOut → Fin kIn → ℝ) (b : Fin kOut → ℝ)
    {V V' : (Fin kIn → ℝ) × (Fin kIn → ℝ)}
    (h1 : ∀ j, V.1 j ≤ V'.1 j) (h2 : ∀ j, V.2 j ≤ V'.2 j) :
    (∀ i, (shapleyOp τ W b V).1 i ≤ (shapleyOp τ W b V').1 i) ∧
    (∀ i, (shapleyOp τ W b V).2 i ≤ (shapleyOp τ W b V').2 i) := by
  constructor
  · intro i
    apply phi_mono hτ
    have hsum : ∑ j : Fin kIn, (posPart (W i j) * V.1 j + negPart (W i j) * V.2 j) ≤
        ∑ j : Fin kIn, (posPart (W i j) * V'.1 j + negPart (W i j) * V'.2 j) := by
      apply Finset.sum_le_sum
      intro j _
      exact add_le_add
        (mul_le_mul_of_nonneg_left (h1 j) (posPart_nonneg _))
        (mul_le_mul_of_nonneg_left (h2 j) (negPart_nonneg _))
    linarith
  · intro i
    dsimp only [shapleyOp]
    apply neg_le_neg
    apply phi_mono hτ
    have hsum : ∑ j : Fin kIn, (posPart (W i j) * V.2 j + negPart (W i j) * V.1 j) ≤
        ∑ j : Fin kIn, (posPart (W i j) * V'.2 j + negPart (W i j) * V'.1 j) := by
      apply Finset.sum_le_sum
      intro j _
      exact add_le_add
        (mul_le_mul_of_nonneg_left (h2 j) (posPart_nonneg _))
        (mul_le_mul_of_nonneg_left (h1 j) (negPart_nonneg _))
    linarith

/-- On the antisymmetric (physical) slice `V = (y, -y)`, `T^l_τ` computes the neural-network
forward activation `±φ_τ(W y + b)` (Gaubert–Vlassopoulos Theorems 1–2). -/
theorem shapleyOp_antisymm {kOut kIn : ℕ} (τ : ℝ)
    (W : Fin kOut → Fin kIn → ℝ) (b : Fin kOut → ℝ) (y : Fin kIn → ℝ) (i : Fin kOut) :
    (shapleyOp τ W b (y, fun j => -y j)).1 i = phi τ (b i + ∑ j : Fin kIn, W i j * y j) ∧
    (shapleyOp τ W b (y, fun j => -y j)).2 i = -phi τ (b i + ∑ j : Fin kIn, W i j * y j) := by
  have hp : ∑ j : Fin kIn, (posPart (W i j) * y j + negPart (W i j) * (-y j)) =
      ∑ j : Fin kIn, W i j * y j := by
    apply Finset.sum_congr rfl
    intro j _
    have hsub := posPart_sub_negPart (W i j)
    calc posPart (W i j) * y j + negPart (W i j) * -y j
        = (posPart (W i j) - negPart (W i j)) * y j := by ring
      _ = W i j * y j := by rw [hsub]
  have hm : ∑ j : Fin kIn, (posPart (W i j) * (-y j) + negPart (W i j) * y j) =
      -(∑ j : Fin kIn, W i j * y j) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have hsub := posPart_sub_negPart (W i j)
    calc posPart (W i j) * -y j + negPart (W i j) * y j
        = -((posPart (W i j) - negPart (W i j)) * y j) := by ring
      _ = -(W i j * y j) := by rw [hsub]
  constructor
  · dsimp only [shapleyOp]
    rw [hp]
  · dsimp only [shapleyOp]
    rw [hm, sub_neg_eq_add]

/-- Row-wise `∞`-norm Lipschitz bound of `T^l_τ` with constant `γ^l_i = rowDiscount W i`. -/
theorem shapleyOp_lipschitz {kOut kIn : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (W : Fin kOut → Fin kIn → ℝ) (b : Fin kOut → ℝ)
    (V V' : (Fin kIn → ℝ) × (Fin kIn → ℝ)) (Δ : ℝ)
    (h1 : ∀ j, |V.1 j - V'.1 j| ≤ Δ) (h2 : ∀ j, |V.2 j - V'.2 j| ≤ Δ) (i : Fin kOut) :
    |(shapleyOp τ W b V).1 i - (shapleyOp τ W b V').1 i| ≤ rowDiscount W i * Δ ∧
    |(shapleyOp τ W b V).2 i - (shapleyOp τ W b V').2 i| ≤ rowDiscount W i * Δ := by
  constructor
  · calc |(shapleyOp τ W b V).1 i - (shapleyOp τ W b V').1 i|
        ≤ |(b i + ∑ j : Fin kIn, (posPart (W i j) * V.1 j + negPart (W i j) * V.2 j)) -
           (b i + ∑ j : Fin kIn, (posPart (W i j) * V'.1 j + negPart (W i j) * V'.2 j))| :=
          phi_one_lipschitz hτ _ _
      _ = |∑ j : Fin kIn, (posPart (W i j) * (V.1 j - V'.1 j) +
            negPart (W i j) * (V.2 j - V'.2 j))| := by
          congr 1
          rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro j _; ring
      _ ≤ ∑ j : Fin kIn, |posPart (W i j) * (V.1 j - V'.1 j) +
            negPart (W i j) * (V.2 j - V'.2 j)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin kIn, |W i j| * Δ := by
          apply Finset.sum_le_sum
          intro j _
          calc |posPart (W i j) * (V.1 j - V'.1 j) + negPart (W i j) * (V.2 j - V'.2 j)|
              ≤ |posPart (W i j) * (V.1 j - V'.1 j)| + |negPart (W i j) * (V.2 j - V'.2 j)| :=
                abs_add_le _ _
            _ = posPart (W i j) * |V.1 j - V'.1 j| + negPart (W i j) * |V.2 j - V'.2 j| := by
                rw [abs_mul, abs_mul, abs_of_nonneg (posPart_nonneg _),
                    abs_of_nonneg (negPart_nonneg _)]
            _ ≤ posPart (W i j) * Δ + negPart (W i j) * Δ := by
                exact add_le_add
                  (mul_le_mul_of_nonneg_left (h1 j) (posPart_nonneg _))
                  (mul_le_mul_of_nonneg_left (h2 j) (negPart_nonneg _))
            _ = |W i j| * Δ := by
                rw [← add_mul, posPart_add_negPart]
      _ = rowDiscount W i * Δ := by
          rw [← Finset.sum_mul]
          rfl
  · calc |(shapleyOp τ W b V).2 i - (shapleyOp τ W b V').2 i|
        = |phi τ (b i - ∑ j : Fin kIn, (posPart (W i j) * V'.2 j + negPart (W i j) * V'.1 j)) -
           phi τ (b i - ∑ j : Fin kIn, (posPart (W i j) * V.2 j + negPart (W i j) * V.1 j))| := by
          dsimp only [shapleyOp]
          congr 1; ring
      _ ≤ |(b i - ∑ j : Fin kIn, (posPart (W i j) * V'.2 j + negPart (W i j) * V'.1 j)) -
           (b i - ∑ j : Fin kIn, (posPart (W i j) * V.2 j + negPart (W i j) * V.1 j))| :=
          phi_one_lipschitz hτ _ _
      _ = |∑ j : Fin kIn, (posPart (W i j) * (V.2 j - V'.2 j) +
            negPart (W i j) * (V.1 j - V'.1 j))| := by
          congr 1
          have hsub :
              (b i - ∑ j : Fin kIn, (posPart (W i j) * V'.2 j + negPart (W i j) * V'.1 j)) -
              (b i - ∑ j : Fin kIn, (posPart (W i j) * V.2 j + negPart (W i j) * V.1 j)) =
              (∑ j : Fin kIn, (posPart (W i j) * V.2 j + negPart (W i j) * V.1 j)) -
              (∑ j : Fin kIn, (posPart (W i j) * V'.2 j + negPart (W i j) * V'.1 j)) := by ring
          rw [hsub, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro j _; ring
      _ ≤ ∑ j : Fin kIn, |posPart (W i j) * (V.2 j - V'.2 j) +
            negPart (W i j) * (V.1 j - V'.1 j)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin kIn, |W i j| * Δ := by
          apply Finset.sum_le_sum
          intro j _
          calc |posPart (W i j) * (V.2 j - V'.2 j) + negPart (W i j) * (V.1 j - V'.1 j)|
              ≤ |posPart (W i j) * (V.2 j - V'.2 j)| + |negPart (W i j) * (V.1 j - V'.1 j)| :=
                abs_add_le _ _
            _ = posPart (W i j) * |V.2 j - V'.2 j| + negPart (W i j) * |V.1 j - V'.1 j| := by
                rw [abs_mul, abs_mul, abs_of_nonneg (posPart_nonneg _),
                    abs_of_nonneg (negPart_nonneg _)]
            _ ≤ posPart (W i j) * Δ + negPart (W i j) * Δ := by
                exact add_le_add
                  (mul_le_mul_of_nonneg_left (h2 j) (posPart_nonneg _))
                  (mul_le_mul_of_nonneg_left (h1 j) (negPart_nonneg _))
            _ = |W i j| * Δ := by
                rw [← add_mul, posPart_add_negPart]
      _ = rowDiscount W i * Δ := by
          rw [← Finset.sum_mul]
          rfl

/-- Multi-layer feedforward network of affine transitions from output width `kOut` to input
width `kIn`. -/
inductive LayerNet : ℕ → ℕ → Type
  | id (k : ℕ) : LayerNet k k
  | cons {k₁ k₂ k₃ : ℕ} (W : Fin k₁ → Fin k₂ → ℝ) (b : Fin k₁ → ℝ)
      (rest : LayerNet k₂ k₃) : LayerNet k₁ k₃

/-- Multi-stage backward Shapley–Bellman evaluation along a `LayerNet`. -/
noncomputable def evalShapley (τ : ℝ) :
    {kOut kIn : ℕ} → LayerNet kOut kIn →
    (Fin kIn → ℝ) × (Fin kIn → ℝ) → (Fin kOut → ℝ) × (Fin kOut → ℝ)
  | _, _, .id _, V => V
  | _, _, .cons W b rest, V => shapleyOp τ W b (evalShapley τ rest V)

theorem evalShapley_mono {kOut kIn : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (net : LayerNet kOut kIn) {V V' : (Fin kIn → ℝ) × (Fin kIn → ℝ)}
    (h1 : ∀ j, V.1 j ≤ V'.1 j) (h2 : ∀ j, V.2 j ≤ V'.2 j) :
    (∀ i, (evalShapley τ net V).1 i ≤ (evalShapley τ net V').1 i) ∧
    (∀ i, (evalShapley τ net V).2 i ≤ (evalShapley τ net V').2 i) := by
  induction net with
  | id _ => exact ⟨h1, h2⟩
  | cons W b rest ih =>
    obtain ⟨ih1, ih2⟩ := ih h1 h2
    exact shapleyOp_mono hτ W b ih1 ih2

/-! ### Proposition 5.1: Scale–temperature RG duality -/

/-- **Proposition 5.1 (`prop:scale-temp`), scalar identity:**
`φ_τ(γ z) = γ φ_{τ/γ}(z)` for all `τ ≥ 0`, `γ > 0`, and `z ∈ ℝ`. -/
theorem phi_scale_temp {τ γ : ℝ} (hτ : 0 ≤ τ) (hγ : 0 < γ) (z : ℝ) :
    phi τ (γ * z) = γ * phi (τ / γ) z := by
  rcases eq_or_lt_of_le hτ with rfl | hpos
  · rw [zero_div, phi_zero, phi_zero, mul_max_of_nonneg 0 z (le_of_lt hγ), mul_zero]
  · have hdiv : 0 < τ / γ := div_pos hpos hγ
    rw [phi_pos hpos, phi_pos hdiv]
    have hγne : γ ≠ 0 := ne_of_gt hγ
    have hτne : τ ≠ 0 := ne_of_gt hpos
    have harg : γ * z / τ = z / (τ / γ) := by field_simp
    rw [harg]
    field_simp

/-- Operator-level scale–temperature RG duality on a zero-bias homogeneous layer of gain `γ > 0`. -/
theorem shapleyOp_scale_temp {kOut kIn : ℕ} {τ γ : ℝ} (hτ : 0 ≤ τ) (hγ : 0 < γ)
    (W : Fin kOut → Fin kIn → ℝ) (V : (Fin kIn → ℝ) × (Fin kIn → ℝ)) :
    shapleyOp τ (fun i j => γ * W i j) (fun _ => 0) V =
      (fun i => γ * (shapleyOp (τ / γ) W (fun _ => 0) V).1 i,
       fun i => γ * (shapleyOp (τ / γ) W (fun _ => 0) V).2 i) := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · dsimp only [shapleyOp]
    simp only [zero_add]
    have hsum : ∑ j : Fin kIn, (posPart (γ * W i j) * V.1 j + negPart (γ * W i j) * V.2 j) =
        γ * ∑ j : Fin kIn, (posPart (W i j) * V.1 j + negPart (W i j) * V.2 j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [posPart_mul_of_nonneg (le_of_lt hγ), negPart_mul_of_nonneg (le_of_lt hγ)]
      ring
    rw [hsum, phi_scale_temp hτ hγ]
  · dsimp only [shapleyOp]
    simp only [zero_sub]
    have hsum : ∑ j : Fin kIn, (posPart (γ * W i j) * V.2 j + negPart (γ * W i j) * V.1 j) =
        γ * ∑ j : Fin kIn, (posPart (W i j) * V.2 j + negPart (W i j) * V.1 j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [posPart_mul_of_nonneg (le_of_lt hγ), negPart_mul_of_nonneg (le_of_lt hγ)]
      ring
    have hneg : -(γ * ∑ j : Fin kIn, (posPart (W i j) * V.2 j + negPart (W i j) * V.1 j)) =
        γ * -(∑ j : Fin kIn, (posPart (W i j) * V.2 j + negPart (W i j) * V.1 j)) := by ring
    rw [hsum, hneg, phi_scale_temp hτ hγ]
    ring

/-- Running temperature `τ_eff(t) = τ γ^{-t}` under field rescaling `Ṽ_t = γ^{-t} V_t`. -/
noncomputable def runningTemp (τ γ : ℝ) (t : ℕ) : ℝ := τ * (γ⁻¹) ^ t

/-- **Proposition 5.1 (`prop:scale-temp`), field-rescaled recursion:**
Under field rescaling `Ṽ_t = γ^{-t} V_t` on a zero-bias homogeneous layer of gain `γ > 0`,
`Ṽ` satisfies the unit-gain recursion with running temperature `τ_eff(t+1) = τ γ^{-(t+1)}`. -/
theorem field_rescaling_running_temp {k : ℕ} {τ γ : ℝ} (hτ : 0 ≤ τ) (hγ : 0 < γ)
    (W : Fin k → Fin k → ℝ) (V : ℕ → (Fin k → ℝ) × (Fin k → ℝ))
    (hrec : ∀ t, V (t + 1) = shapleyOp τ (fun i j => γ * W i j) (fun _ => 0) (V t)) :
    let Vtilde : ℕ → (Fin k → ℝ) × (Fin k → ℝ) :=
      fun t => (fun i => (γ⁻¹) ^ t * (V t).1 i, fun i => (γ⁻¹) ^ t * (V t).2 i)
    ∀ t, Vtilde (t + 1) = shapleyOp (runningTemp τ γ (t + 1)) W (fun _ => 0) (Vtilde t) := by
  intro Vtilde t
  have hγpow_pos : 0 < γ ^ (t + 1) := pow_pos hγ (t + 1)
  have hγt_pos : 0 < γ ^ t := pow_pos hγ t
  have hγne : γ ≠ 0 := ne_of_gt hγ
  have htemp : runningTemp τ γ (t + 1) = τ / γ ^ (t + 1) := by
    unfold runningTemp
    rw [inv_pow, div_eq_mul_inv]
  have hstep : ∀ i,
      ∑ j : Fin k, (posPart (γ * W i j) * (V t).1 j + negPart (γ * W i j) * (V t).2 j) =
      γ ^ (t + 1) * ∑ j : Fin k,
        (posPart (W i j) * (Vtilde t).1 j + negPart (W i j) * (Vtilde t).2 j) := by
    intro i
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [Vtilde]
    rw [posPart_mul_of_nonneg (le_of_lt hγ), negPart_mul_of_nonneg (le_of_lt hγ), inv_pow,
        pow_succ]
    field_simp
  have hstep' : ∀ i,
      ∑ j : Fin k, (posPart (γ * W i j) * (V t).2 j + negPart (γ * W i j) * (V t).1 j) =
      γ ^ (t + 1) * ∑ j : Fin k,
        (posPart (W i j) * (Vtilde t).2 j + negPart (W i j) * (Vtilde t).1 j) := by
    intro i
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [Vtilde]
    rw [posPart_mul_of_nonneg (le_of_lt hγ), negPart_mul_of_nonneg (le_of_lt hγ), inv_pow,
        pow_succ]
    field_simp
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · change (γ⁻¹) ^ (t + 1) * (V (t + 1)).1 i = _
    rw [hrec t]
    dsimp only [shapleyOp]
    simp only [zero_add]
    rw [hstep i, phi_scale_temp hτ hγpow_pos, ← htemp, inv_pow,
        inv_mul_cancel_left₀ (ne_of_gt hγpow_pos)]
  · change (γ⁻¹) ^ (t + 1) * (V (t + 1)).2 i = _
    rw [hrec t]
    dsimp only [shapleyOp]
    simp only [zero_sub]
    have hneg : -(γ ^ (t + 1) * ∑ j : Fin k,
          (posPart (W i j) * (Vtilde t).2 j + negPart (W i j) * (Vtilde t).1 j)) =
        γ ^ (t + 1) * -(∑ j : Fin k,
          (posPart (W i j) * (Vtilde t).2 j + negPart (W i j) * (Vtilde t).1 j)) := by ring
    rw [hstep' i, hneg, phi_scale_temp hτ hγpow_pos, ← htemp, inv_pow, mul_neg,
        inv_mul_cancel_left₀ (ne_of_gt hγpow_pos)]

/-- **Proposition 5.1 (`prop:scale-temp`), asymptotic temperature regimes:**
`τ_eff(t) → 0` for `γ > 1`, `τ_eff(t) → ∞` for `0 < γ < 1`, and `τ_eff(t) = τ` for `γ = 1`. -/
theorem runningTemp_regimes {τ : ℝ} (hτ : 0 < τ) :
    (∀ γ, 1 < γ → Tendsto (runningTemp τ γ) atTop (𝓝 0)) ∧
    (∀ γ, 0 < γ → γ < 1 → Tendsto (runningTemp τ γ) atTop atTop) ∧
    (∀ t, runningTemp τ 1 t = τ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro γ hγ
    have h0 : 0 ≤ γ⁻¹ := inv_nonneg.mpr (by linarith)
    have h1 : γ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hγ
    have hpow : Tendsto (fun t : ℕ => (γ⁻¹) ^ t) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1
    have h := hpow.const_mul τ
    rw [mul_zero] at h
    exact h
  · intro γ hγ0 hγ1
    have h1 : 1 < γ⁻¹ := one_lt_inv_iff₀.mpr ⟨hγ0, hγ1⟩
    have hpow : Tendsto (fun t : ℕ => (γ⁻¹) ^ t) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt h1
    exact Filter.Tendsto.const_mul_atTop hτ hpow
  · intro t
    simp [runningTemp]

end RGShapleyBellman
