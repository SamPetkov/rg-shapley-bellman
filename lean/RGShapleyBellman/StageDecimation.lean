import RGShapleyBellman.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Powerset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum

/-!
# Stage-Decimation RG: Two-Step "Chapman–Bellman" Closure

Formalizes Section 3 of *Renormalization Group and Mean-Field Scaling for the ReLU
and Softplus Shapley–Bellman Equations*:
- Proposition 3.1 (`prop:nonclosure`): explicit minimal counterexamples to closure
  of single-stage binary turn-based stopping games (width-1 mixed-sign chain with
  uniform error `≥ 1/4`, width-2 purely positive MDP with uniform error
  `≥ (5 - √17)/4 > 0.219`).
- Definition 3.2 (`def:concurrent-class`): separable finite-action `ℤ₂`-equivariant
  monotone concurrent stopping games `G_sep`, including pure-strategy minimax
  commutativity.
- Theorem 3.3 (`thm:concurrent-closure`):
  (i) exact two-step ReLU decimation `T^l_0 ∘ T^{l+1}_0 ∈ G_sep` with subset
      actions `2^{J^+_i} × 2^{J^-_i}` (Eq. (3.4));
  (ii) monotonicity, antisymmetry on `(y, -y)`, inclusion of single-stage ReLU
      games, and failure of iterated closure via the 3-stage counterexample;
  (iii) reduction to linear Chapman–Kolmogorov multiplication on linearity cells.
- Theorem 3.4 (`thm:softplus-decimation`): binary Shannon entropy Legendre duality,
  exact two-stage Softplus variational saddle-point formula (Eq. (3.5)), and exact
  log-partition product identity (Eq. (3.6)).
-/

namespace RGShapleyBellman

open scoped BigOperators Classical

private lemma finset_exists_mem_eq_sup' {ι : Type*} [DecidableEq ι]
    {s : Finset ι} (hs : s.Nonempty) (f : ι → ℝ) :
    ∃ a ∈ s, f a = s.sup' hs f := by
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert x t _ ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · refine ⟨x, Finset.mem_insert_self x ∅, le_antisymm ?_ ?_⟩
      · exact Finset.le_sup' (f := f) (Finset.mem_insert_self x ∅)
      · apply Finset.sup'_le; intro y hy
        rcases Finset.mem_insert.mp hy with rfl | h
        · exact le_refl _
        · simp at h
    · obtain ⟨b, hb, hbf⟩ := ih ht
      have hins : (insert x t).sup' hs f = max (f x) (t.sup' ht f) := by
        apply le_antisymm
        · apply Finset.sup'_le; intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hyt
          · exact le_max_left _ _
          · exact le_trans (Finset.le_sup' (f := f) hyt) (le_max_right _ _)
        · refine max_le (Finset.le_sup' (f := f) (Finset.mem_insert_self x t)) ?_
          apply Finset.sup'_le; intro y hy
          exact Finset.le_sup' (f := f) (Finset.mem_insert_of_mem hy)
      rw [hins]
      rcases le_total (f x) (t.sup' ht f) with hle | hle
      · exact ⟨b, Finset.mem_insert_of_mem hb, hbf.trans (max_eq_right hle).symm⟩
      · exact ⟨x, Finset.mem_insert_self x t, (max_eq_left hle).symm⟩

private lemma finset_exists_mem_eq_inf' {ι : Type*} [DecidableEq ι]
    {s : Finset ι} (hs : s.Nonempty) (f : ι → ℝ) :
    ∃ a ∈ s, f a = s.inf' hs f := by
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert x t _ ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · refine ⟨x, Finset.mem_insert_self x ∅, le_antisymm ?_ ?_⟩
      · apply Finset.le_inf'; intro y hy
        rcases Finset.mem_insert.mp hy with rfl | h
        · exact le_refl _
        · simp at h
      · exact Finset.inf'_le (f := f) (Finset.mem_insert_self x ∅)
    · obtain ⟨b, hb, hbf⟩ := ih ht
      have hins : (insert x t).inf' hs f = min (f x) (t.inf' ht f) := by
        apply le_antisymm
        · refine le_min (Finset.inf'_le (f := f) (Finset.mem_insert_self x t)) ?_
          apply Finset.le_inf'; intro y hy
          exact Finset.inf'_le (f := f) (Finset.mem_insert_of_mem hy)
        · apply Finset.le_inf'; intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hyt
          · exact min_le_left _ _
          · exact le_trans (min_le_right _ _) (Finset.inf'_le (f := f) hyt)
      rw [hins]
      rcases le_total (f x) (t.inf' ht f) with hle | hle
      · exact ⟨x, Finset.mem_insert_self x t, (min_eq_left hle).symm⟩
      · exact ⟨b, Finset.mem_insert_of_mem hb, hbf.trans (min_eq_right hle).symm⟩

/-! ### Proposition 3.1: Non-closure of binary turn-based stopping games -/

/-- Counterexample 3.1(i): width-1 mixed-sign two-stage ReLU network
`W¹ = (-1)`, `b¹ = 1`, `W² = (1)`, `b² = 0`. -/
theorem counterexample_width1_eval (x : ℝ) :
    let W1 : Fin 1 → Fin 1 → ℝ := fun _ _ => -1
    let b1 : Fin 1 → ℝ := fun _ => 1
    let W2 : Fin 1 → Fin 1 → ℝ := fun _ _ => 1
    let b2 : Fin 1 → ℝ := fun _ => 0
    (shapleyOp 0 W1 b1 (shapleyOp 0 W2 b2 (fun _ => x, fun _ => -x))).1 0 =
      max 0 (1 - max 0 x) := by
  intro W1 b1 W2 b2
  have h2 := shapleyOp_antisymm 0 W2 b2 (fun _ => x) 0
  have h2_eq : shapleyOp 0 W2 b2 (fun _ => x, fun _ => -x) =
      (fun _ => max 0 x, fun _ => -max 0 x) := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · rw [Subsingleton.elim i 0, h2.1, phi_zero, Fin.sum_univ_one]
      simp [W2, b2]
    · rw [Subsingleton.elim i 0, h2.2, phi_zero, Fin.sum_univ_one]
      simp [W2, b2]
  rw [h2_eq]
  have h1 := (shapleyOp_antisymm 0 W1 b1 (fun _ => max 0 x) 0).1
  rw [h1, phi_zero, Fin.sum_univ_one]
  simp [W1, b1, sub_eq_add_neg]

/-- **Proposition 3.1(i):** Any single-stage ReLU map `g(x) = max(0, w̃ x + b̃)` incurs
sup-norm error at least `1/4` against `max(0, 1 - max(0, x))` on `[-2, 2]`. -/
theorem counterexample_width1_approx_lower_bound (w b δ : ℝ)
    (h : ∀ x : ℝ, -2 ≤ x → x ≤ 2 → |max 0 (w * x + b) - max 0 (1 - max 0 x)| ≤ δ) :
    (1 / 4 : ℝ) ≤ δ := by
  have hm2 := h (-2) (by norm_num) (by norm_num)
  have h0 := h 0 (by norm_num) (by norm_num)
  have hp2 := h 2 (by norm_num) (by norm_num)
  have hf_m2 : max (0 : ℝ) (1 - max 0 (-2)) = 1 := by norm_num
  have hf_0 : max (0 : ℝ) (1 - max 0 0) = 1 := by norm_num
  have hf_p2 : max (0 : ℝ) (1 - max 0 2) = 0 := by norm_num
  rw [hf_m2] at hm2
  rw [hf_0] at h0
  rw [hf_p2, sub_zero] at hp2
  have hconv : max (0 : ℝ) (w * 0 + b) ≤
      (max 0 (w * (-2) + b) + max 0 (w * 2 + b)) / 2 := by
    have hlin : w * 0 + b = ((w * (-2) + b) + (w * 2 + b)) / 2 := by ring
    rw [hlin]
    apply max_le
    · have ha : (0 : ℝ) ≤ max 0 (w * (-2) + b) := le_max_left _ _
      have hb : (0 : ℝ) ≤ max 0 (w * 2 + b) := le_max_left _ _
      linarith
    · have ha : w * (-2) + b ≤ max 0 (w * (-2) + b) := le_max_right _ _
      have hb : w * 2 + b ≤ max 0 (w * 2 + b) := le_max_right _ _
      linarith
  have hm2_ub : max 0 (w * (-2) + b) ≤ 1 + δ := by linarith [(abs_le.mp hm2).2]
  have h0_lb : 1 - δ ≤ max 0 (w * 0 + b) := by linarith [(abs_le.mp h0).1]
  have hp2_ub : max 0 (w * 2 + b) ≤ δ := by linarith [(abs_le.mp hp2).2]
  linarith

theorem counterexample_width1_no_single_stage :
    ¬ ∃ w b : ℝ, ∀ x : ℝ, max 0 (w * x + b) = max 0 (1 - max 0 x) := by
  rintro ⟨w, b, h⟩
  have h0 : (1 / 4 : ℝ) ≤ 0 := counterexample_width1_approx_lower_bound w b 0 fun x _ _ => by
    rw [h x, sub_self, abs_zero]
  norm_num at h0

/-- Counterexample 3.1(ii): width-2 purely positive two-stage MDP
`W¹ = (1, 1)`, `b¹ = 0`, `W² = (1, 1)ᵀ`, `b² = (0, -1)ᵀ`. -/
theorem counterexample_width2_mdp_eval (x : ℝ) :
    let W1 : Fin 1 → Fin 2 → ℝ := fun _ _ => 1
    let b1 : Fin 1 → ℝ := fun _ => 0
    let W2 : Fin 2 → Fin 1 → ℝ := fun _ _ => 1
    let b2 : Fin 2 → ℝ := fun j => if j = 0 then 0 else -1
    (shapleyOp 0 W1 b1 (shapleyOp 0 W2 b2 (fun _ => x, fun _ => -x))).1 0 =
      max 0 x + max 0 (x - 1) := by
  intro W1 b1 W2 b2
  let y2 : Fin 2 → ℝ := fun j => if j = 0 then max 0 x else max 0 (x - 1)
  have h2_eq : shapleyOp 0 W2 b2 (fun _ => x, fun _ => -x) = (y2, fun j => -y2 j) := by
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
    · have hj := (shapleyOp_antisymm 0 W2 b2 (fun _ => x) j).1
      rw [hj, phi_zero, Fin.sum_univ_one]
      fin_cases j <;> simp [W2, b2, y2, sub_eq_add_neg, add_comm]
    · have hj := (shapleyOp_antisymm 0 W2 b2 (fun _ => x) j).2
      rw [hj, phi_zero, Fin.sum_univ_one]
      fin_cases j <;> simp [W2, b2, y2, sub_eq_add_neg, add_comm]
  rw [h2_eq]
  have h1 := (shapleyOp_antisymm 0 W1 b1 y2 0).1
  rw [h1, phi_zero, Fin.sum_univ_two]
  have hnonneg : (0 : ℝ) ≤ max 0 x + max 0 (x - 1) :=
    add_nonneg (le_max_left _ _) (le_max_left _ _)
  simp [W1, b1, y2, max_eq_right hnonneg]

/-- **Proposition 3.1(ii):** Any single-stage ReLU map `g(x) = max(0, w̃ x + b̃)` incurs
sup-norm error at least `(5 - √17) / 4` against `max(0, x) + max(0, x - 1)` on `[0, 2]`. -/
theorem counterexample_width2_mdp_approx_lower_bound (w b δ : ℝ)
    (h : ∀ x : ℝ, 0 ≤ x → x ≤ 2 →
      |max 0 (w * x + b) - (max 0 x + max 0 (x - 1))| ≤ δ) :
    (5 - Real.sqrt 17) / 4 ≤ δ := by
  have hsqrt_ge4 : (4 : ℝ) ≤ Real.sqrt 17 := by
    have : (4 : ℝ) = Real.sqrt (4 ^ 2) := by rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
    rw [this]
    exact Real.sqrt_le_sqrt (by norm_num)
  by_cases hδ1 : 1 ≤ δ
  · linarith
  · push Not at hδ1
    have h0 := h 0 (by norm_num) (by norm_num)
    have h1 := h 1 (by norm_num) (by norm_num)
    have h2 := h 2 (by norm_num) (by norm_num)
    have hf0 : max (0 : ℝ) 0 + max 0 (0 - 1) = 0 := by norm_num
    have hf1 : max (0 : ℝ) 1 + max 0 (1 - 1) = 1 := by norm_num
    have hf2 : max (0 : ℝ) 2 + max 0 (2 - 1) = 3 := by norm_num
    rw [hf0, sub_zero] at h0
    rw [hf1] at h1
    rw [hf2] at h2
    have hg0_ub : max 0 (w * 0 + b) ≤ δ := (abs_le.mp h0).2
    have hg0_lb : -δ ≤ max 0 (w * 0 + b) := (abs_le.mp h0).1
    have hg1_ub : max 0 (w * 1 + b) ≤ 1 + δ := by linarith [(abs_le.mp h1).2]
    have hg1_lb : 1 - δ ≤ max 0 (w * 1 + b) := by linarith [(abs_le.mp h1).1]
    have hg2_lb : 3 - δ ≤ max 0 (w * 2 + b) := by linarith [(abs_le.mp h2).1]
    by_cases hw : w ≤ 0
    · have hle : max 0 (w * 2 + b) ≤ max 0 (w * 0 + b) :=
        max_le_max_left 0 (by linarith)
      linarith
    · push Not at hw
      set x0 : ℝ := -b / w
      have hx0_mul : w * x0 + b = 0 := by
        dsimp only [x0]
        have hwne : w ≠ 0 := ne_of_gt hw
        field_simp
        ring
      by_cases hx0_le : x0 ≤ 0
      · have hb_nonneg : 0 ≤ b := by
          have : 0 ≤ -x0 := by linarith
          have := mul_nonneg (le_of_lt hw) this
          have hbx : w * (-x0) = b := by linarith [hx0_mul]
          linarith
        have g0_eq : max 0 (w * 0 + b) = b := by
          rw [mul_zero, zero_add, max_eq_right hb_nonneg]
        have g1_eq : max 0 (w * 1 + b) = w + b := by
          rw [mul_one, max_eq_right (by linarith)]
        have g2_eq : max 0 (w * 2 + b) = 2 * w + b := by
          rw [max_eq_right (by linarith)]
          ring
        rw [g0_eq] at hg0_lb
        rw [g1_eq] at hg1_ub
        rw [g2_eq] at hg2_lb
        linarith
      · push Not at hx0_le
        by_cases hx0_gt1 : 1 < x0
        · have hwb_neg : w * 1 + b ≤ 0 := by
            have : w * 1 < w * x0 := mul_lt_mul_of_pos_left hx0_gt1 hw
            linarith [hx0_mul]
          rw [max_eq_left hwb_neg] at hg1_lb
          linarith
        · push Not at hx0_gt1
          have hx0_eval := h x0 (le_of_lt hx0_le) (by linarith)
          have hfx0 : max 0 x0 + max 0 (x0 - 1) = x0 := by
            rw [max_eq_right (le_of_lt hx0_le), max_eq_left (by linarith), add_zero]
          rw [hx0_mul, max_self, hfx0, zero_sub, abs_neg, abs_of_pos hx0_le] at hx0_eval
          have hwb1_nonneg : 0 ≤ w * 1 + b := by
            have : w * x0 ≤ w * 1 := mul_le_mul_of_nonneg_left hx0_gt1 (le_of_lt hw)
            linarith [hx0_mul]
          have hwb2_nonneg : 0 ≤ w * 2 + b := by linarith
          rw [max_eq_right hwb1_nonneg] at hg1_ub
          rw [max_eq_right hwb2_nonneg] at hg2_lb
          have hw_lb : 2 - 2 * δ ≤ w := by linarith
          have h1x0 : 1 - δ ≤ 1 - x0 := by linarith
          have hg1_eq : w * 1 + b = w * (1 - x0) := by linarith [hx0_mul]
          have hquad : (2 - 2 * δ) * (1 - δ) ≤ 1 + δ := by
            calc (2 - 2 * δ) * (1 - δ)
                ≤ w * (1 - δ) := mul_le_mul_of_nonneg_right hw_lb (by linarith)
              _ ≤ w * (1 - x0) := mul_le_mul_of_nonneg_left h1x0 (le_of_lt hw)
              _ = w * 1 + b := hg1_eq.symm
              _ ≤ 1 + δ := hg1_ub
          have hsq : (5 - 4 * δ) ^ 2 ≤ 17 := by nlinarith
          have h54_nonneg : 0 ≤ 5 - 4 * δ := by linarith
          have hrt : 5 - 4 * δ ≤ Real.sqrt 17 := by
            calc 5 - 4 * δ = Real.sqrt ((5 - 4 * δ) ^ 2) := (Real.sqrt_sq h54_nonneg).symm
              _ ≤ Real.sqrt 17 := Real.sqrt_le_sqrt hsq
          linarith

/-- Numerical lower bound `(5 - √17) / 4 > 0.219` from Proposition 3.1(ii). -/
theorem five_sub_sqrt17_div_four_gt : (219 / 1000 : ℝ) < (5 - Real.sqrt 17) / 4 := by
  have hrt : Real.sqrt 17 < 4124 / 1000 := by
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 4124 / 1000)]
    norm_num
  linarith

theorem counterexample_width2_mdp_no_single_stage :
    ¬ ∃ w b : ℝ, ∀ x : ℝ, max 0 (w * x + b) = max 0 x + max 0 (x - 1) := by
  rintro ⟨w, b, h⟩
  have h0 : (5 - Real.sqrt 17) / 4 ≤ 0 :=
    counterexample_width2_mdp_approx_lower_bound w b 0 fun x _ _ => by
      rw [h x, sub_self, abs_zero]
  linarith [five_sub_sqrt17_div_four_gt]

/-! ### Definition 3.2: Separable `ℤ₂`-equivariant monotone concurrent stopping games -/

/-- **Definition 3.2 (`def:concurrent-class`):** Class `G_sep(kOut, kIn)` of separable
finite-action `ℤ₂`-equivariant monotone concurrent stopping games. -/
structure SepConcurrentGame (kOut kIn : ℕ) where
  CPlus : Fin kOut → Type
  AMinus : Fin kOut → Type
  fintypeCPlus : ∀ i, Fintype (CPlus i)
  fintypeAMinus : ∀ i, Fintype (AMinus i)
  nonemptyCPlus : ∀ i, Nonempty (CPlus i)
  nonemptyAMinus : ∀ i, Nonempty (AMinus i)
  b0 : Fin kOut → ℝ
  RPlus : ∀ i, CPlus i → ℝ
  RMinus : ∀ i, AMinus i → ℝ
  GammaPP_Plus : ∀ i, CPlus i → Fin kIn → ℝ
  GammaPP_Minus : ∀ i, AMinus i → Fin kIn → ℝ
  GammaPM_Plus : ∀ i, CPlus i → Fin kIn → ℝ
  GammaPM_Minus : ∀ i, AMinus i → Fin kIn → ℝ
  GammaPP_Plus_nonneg : ∀ i a j, 0 ≤ GammaPP_Plus i a j
  GammaPP_Minus_nonneg : ∀ i a j, 0 ≤ GammaPP_Minus i a j
  GammaPM_Plus_nonneg : ∀ i a j, 0 ≤ GammaPM_Plus i a j
  GammaPM_Minus_nonneg : ∀ i a j, 0 ≤ GammaPM_Minus i a j

namespace SepConcurrentGame

variable {kOut kIn : ℕ} (G : SepConcurrentGame kOut kIn)

/-- Combined continuation payoff for `(a⁺, a⁻) ∈ C⁺_i × A⁻_i` in the `+`-state. -/
def payoffPlus (i : Fin kOut) (aP : G.CPlus i) (aM : G.AMinus i)
    (V : (Fin kIn → ℝ) × (Fin kIn → ℝ)) : ℝ :=
  (G.b0 i + G.RPlus i aP + G.RMinus i aM) +
    (∑ j : Fin kIn, (G.GammaPP_Plus i aP j + G.GammaPP_Minus i aM j) * V.1 j) +
    (∑ j : Fin kIn, (G.GammaPM_Plus i aP j + G.GammaPM_Minus i aM j) * V.2 j)

/-- Combined continuation payoff for `(a⁺, a⁻) ∈ C⁺_i × A⁻_i` in the `-`-state. -/
def payoffMinus (i : Fin kOut) (aP : G.CPlus i) (aM : G.AMinus i)
    (V : (Fin kIn → ℝ) × (Fin kIn → ℝ)) : ℝ :=
  -(G.b0 i + G.RPlus i aP + G.RMinus i aM) +
    (∑ j : Fin kIn, (G.GammaPP_Plus i aP j + G.GammaPP_Minus i aM j) * V.2 j) +
    (∑ j : Fin kIn, (G.GammaPM_Plus i aP j + G.GammaPM_Minus i aM j) * V.1 j)

/-- Additive `a⁺`-part of `payoffPlus`. -/
def partPlus (i : Fin kOut) (aP : G.CPlus i) (V : (Fin kIn → ℝ) × (Fin kIn → ℝ)) : ℝ :=
  G.b0 i + G.RPlus i aP +
    (∑ j : Fin kIn, G.GammaPP_Plus i aP j * V.1 j) +
    (∑ j : Fin kIn, G.GammaPM_Plus i aP j * V.2 j)

/-- Additive `a⁻`-part of `payoffPlus`. -/
def partMinus (i : Fin kOut) (aM : G.AMinus i) (V : (Fin kIn → ℝ) × (Fin kIn → ℝ)) : ℝ :=
  G.RMinus i aM +
    (∑ j : Fin kIn, G.GammaPP_Minus i aM j * V.1 j) +
    (∑ j : Fin kIn, G.GammaPM_Minus i aM j * V.2 j)

lemma payoffPlus_eq_add (i : Fin kOut) (aP : G.CPlus i) (aM : G.AMinus i)
    (V : (Fin kIn → ℝ) × (Fin kIn → ℝ)) :
    G.payoffPlus i aP aM V = G.partPlus i aP V + G.partMinus i aM V := by
  unfold payoffPlus partPlus partMinus
  have h1 : ∑ j : Fin kIn, (G.GammaPP_Plus i aP j + G.GammaPP_Minus i aM j) * V.1 j =
      (∑ j : Fin kIn, G.GammaPP_Plus i aP j * V.1 j) +
      (∑ j : Fin kIn, G.GammaPP_Minus i aM j * V.1 j) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _; ring
  have h2 : ∑ j : Fin kIn, (G.GammaPM_Plus i aP j + G.GammaPM_Minus i aM j) * V.2 j =
      (∑ j : Fin kIn, G.GammaPM_Plus i aP j * V.2 j) +
      (∑ j : Fin kIn, G.GammaPM_Minus i aM j * V.2 j) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _; ring
  rw [h1, h2]; ring

/-- Single-stage concurrent Shapley–Bellman operator `T : ℝ^{2k_in} → ℝ^{2k_out}` (Eq. (3.3)). -/
noncomputable def eval (V : (Fin kIn → ℝ) × (Fin kIn → ℝ)) :
    (Fin kOut → ℝ) × (Fin kOut → ℝ) :=
  (fun i =>
    letI := G.fintypeCPlus i
    letI := G.fintypeAMinus i
    letI := G.nonemptyCPlus i
    letI := G.nonemptyAMinus i
    max 0 (Finset.univ.sup' Finset.univ_nonempty fun aP : G.CPlus i =>
      Finset.univ.inf' Finset.univ_nonempty fun aM : G.AMinus i =>
        G.payoffPlus i aP aM V),
   fun i =>
    letI := G.fintypeCPlus i
    letI := G.fintypeAMinus i
    letI := G.nonemptyCPlus i
    letI := G.nonemptyAMinus i
    min 0 (Finset.univ.inf' Finset.univ_nonempty fun aP : G.CPlus i =>
      Finset.univ.sup' Finset.univ_nonempty fun aM : G.AMinus i =>
        G.payoffMinus i aP aM V))

/-- Separable decomposition `(T V)_{i+} = max(0, P_i(V) + Q_i(V))` and pure-strategy
minimax commutativity (Definition 3.2). -/
theorem evalPlus_sep_and_minimax_comm (i : Fin kOut)
    (V : (Fin kIn → ℝ) × (Fin kIn → ℝ)) :
    letI := G.fintypeCPlus i
    letI := G.fintypeAMinus i
    letI := G.nonemptyCPlus i
    letI := G.nonemptyAMinus i
    let P := Finset.univ.sup' Finset.univ_nonempty fun aP : G.CPlus i => G.partPlus i aP V
    let Q := Finset.univ.inf' Finset.univ_nonempty fun aM : G.AMinus i => G.partMinus i aM V
    (G.eval V).1 i = max 0 (P + Q) ∧
    (G.eval V).1 i =
      Finset.univ.inf' Finset.univ_nonempty (fun aM : G.AMinus i =>
        max 0 (Finset.univ.sup' Finset.univ_nonempty fun aP : G.CPlus i =>
          G.payoffPlus i aP aM V)) := by
  letI := G.fintypeCPlus i
  letI := G.fintypeAMinus i
  letI := G.nonemptyCPlus i
  letI := G.nonemptyAMinus i
  set P := Finset.univ.sup' Finset.univ_nonempty fun aP : G.CPlus i => G.partPlus i aP V
  set Q := Finset.univ.inf' Finset.univ_nonempty fun aM : G.AMinus i => G.partMinus i aM V
  have hinner : ∀ aP : G.CPlus i,
      (Finset.univ.inf' Finset.univ_nonempty fun aM : G.AMinus i =>
        G.payoffPlus i aP aM V) = G.partPlus i aP V + Q := by
    intro aP
    apply le_antisymm
    · obtain ⟨aM0, _, haM0⟩ := finset_exists_mem_eq_inf' Finset.univ_nonempty
        (fun aM : G.AMinus i => G.partMinus i aM V)
      calc (Finset.univ.inf' Finset.univ_nonempty fun aM => G.payoffPlus i aP aM V)
          ≤ G.payoffPlus i aP aM0 V :=
            Finset.inf'_le (f := fun aM => G.payoffPlus i aP aM V) (Finset.mem_univ aM0)
        _ = G.partPlus i aP V + G.partMinus i aM0 V := G.payoffPlus_eq_add i aP aM0 V
        _ = G.partPlus i aP V + Q := by rw [haM0]
    · apply Finset.le_inf'
      intro aM _
      rw [G.payoffPlus_eq_add i aP aM V]
      have hQ : Q ≤ G.partMinus i aM V :=
        Finset.inf'_le (f := fun aM => G.partMinus i aM V) (Finset.mem_univ aM)
      linarith
  have houter :
      (Finset.univ.sup' Finset.univ_nonempty fun aP : G.CPlus i =>
        Finset.univ.inf' Finset.univ_nonempty fun aM : G.AMinus i =>
          G.payoffPlus i aP aM V) = P + Q := by
    apply le_antisymm
    · apply Finset.sup'_le
      intro aP _
      rw [hinner aP]
      have hP : G.partPlus i aP V ≤ P :=
        Finset.le_sup' (f := fun aP => G.partPlus i aP V) (Finset.mem_univ aP)
      linarith
    · obtain ⟨aP0, _, haP0⟩ := finset_exists_mem_eq_sup' Finset.univ_nonempty
        (fun aP : G.CPlus i => G.partPlus i aP V)
      calc P + Q = G.partPlus i aP0 V + Q := by rw [haP0]
        _ = Finset.univ.inf' Finset.univ_nonempty (fun aM => G.payoffPlus i aP0 aM V) :=
            (hinner aP0).symm
        _ ≤ Finset.univ.sup' Finset.univ_nonempty (fun aP =>
              Finset.univ.inf' Finset.univ_nonempty fun aM => G.payoffPlus i aP aM V) :=
            Finset.le_sup'
              (f := fun aP => Finset.univ.inf' Finset.univ_nonempty fun aM => G.payoffPlus i aP aM V)
              (Finset.mem_univ aP0)
  have hmaxmin : (G.eval V).1 i = max 0 (P + Q) := by
    dsimp only [eval]
    rw [houter]
  have hinner_sw : ∀ aM : G.AMinus i,
      (Finset.univ.sup' Finset.univ_nonempty fun aP : G.CPlus i =>
        G.payoffPlus i aP aM V) = P + G.partMinus i aM V := by
    intro aM
    apply le_antisymm
    · apply Finset.sup'_le
      intro aP _
      rw [G.payoffPlus_eq_add i aP aM V]
      have hP : G.partPlus i aP V ≤ P :=
        Finset.le_sup' (f := fun aP => G.partPlus i aP V) (Finset.mem_univ aP)
      linarith
    · obtain ⟨aP0, _, haP0⟩ := finset_exists_mem_eq_sup' Finset.univ_nonempty
        (fun aP : G.CPlus i => G.partPlus i aP V)
      calc P + G.partMinus i aM V
          = G.partPlus i aP0 V + G.partMinus i aM V := by rw [haP0]
        _ = G.payoffPlus i aP0 aM V := (G.payoffPlus_eq_add i aP0 aM V).symm
        _ ≤ Finset.univ.sup' Finset.univ_nonempty (fun aP => G.payoffPlus i aP aM V) :=
            Finset.le_sup' (f := fun aP => G.payoffPlus i aP aM V) (Finset.mem_univ aP0)
  have hminmax :
      (Finset.univ.inf' Finset.univ_nonempty fun aM : G.AMinus i =>
        max 0 (Finset.univ.sup' Finset.univ_nonempty fun aP : G.CPlus i =>
          G.payoffPlus i aP aM V)) = max 0 (P + Q) := by
    apply le_antisymm
    · obtain ⟨aM0, _, haM0⟩ := finset_exists_mem_eq_inf' Finset.univ_nonempty
        (fun aM : G.AMinus i => G.partMinus i aM V)
      calc (Finset.univ.inf' Finset.univ_nonempty fun aM =>
              max 0 (Finset.univ.sup' Finset.univ_nonempty fun aP => G.payoffPlus i aP aM V))
          ≤ max 0 (Finset.univ.sup' Finset.univ_nonempty fun aP => G.payoffPlus i aP aM0 V) :=
            Finset.inf'_le
              (f := fun aM => max 0 (Finset.univ.sup' Finset.univ_nonempty fun aP =>
                G.payoffPlus i aP aM V))
              (Finset.mem_univ aM0)
        _ = max 0 (P + G.partMinus i aM0 V) := by rw [hinner_sw aM0]
        _ = max 0 (P + Q) := by rw [haM0]
    · apply Finset.le_inf'
      intro aM _
      rw [hinner_sw aM]
      have hQ : Q ≤ G.partMinus i aM V :=
        Finset.inf'_le (f := fun aM => G.partMinus i aM V) (Finset.mem_univ aM)
      exact max_le_max_left 0 (by linarith)
  exact ⟨hmaxmin, hmaxmin.trans hminmax.symm⟩

/-- **Theorem 3.3(ii), monotonicity:** Every `T ∈ G_sep` is coordinatewise order-preserving. -/
theorem mono {V V' : (Fin kIn → ℝ) × (Fin kIn → ℝ)}
    (h1 : ∀ j, V.1 j ≤ V'.1 j) (h2 : ∀ j, V.2 j ≤ V'.2 j) :
    (∀ i, (G.eval V).1 i ≤ (G.eval V').1 i) ∧
    (∀ i, (G.eval V).2 i ≤ (G.eval V').2 i) := by
  have hpp : ∀ i aP aM, G.payoffPlus i aP aM V ≤ G.payoffPlus i aP aM V' := by
    intro i aP aM
    unfold payoffPlus
    have hs1 : ∑ j : Fin kIn, (G.GammaPP_Plus i aP j + G.GammaPP_Minus i aM j) * V.1 j ≤
        ∑ j : Fin kIn, (G.GammaPP_Plus i aP j + G.GammaPP_Minus i aM j) * V'.1 j :=
      Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (h1 j)
          (add_nonneg (G.GammaPP_Plus_nonneg i aP j) (G.GammaPP_Minus_nonneg i aM j))
    have hs2 : ∑ j : Fin kIn, (G.GammaPM_Plus i aP j + G.GammaPM_Minus i aM j) * V.2 j ≤
        ∑ j : Fin kIn, (G.GammaPM_Plus i aP j + G.GammaPM_Minus i aM j) * V'.2 j :=
      Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (h2 j)
          (add_nonneg (G.GammaPM_Plus_nonneg i aP j) (G.GammaPM_Minus_nonneg i aM j))
    linarith
  have hpm : ∀ i aP aM, G.payoffMinus i aP aM V ≤ G.payoffMinus i aP aM V' := by
    intro i aP aM
    unfold payoffMinus
    have hs1 : ∑ j : Fin kIn, (G.GammaPP_Plus i aP j + G.GammaPP_Minus i aM j) * V.2 j ≤
        ∑ j : Fin kIn, (G.GammaPP_Plus i aP j + G.GammaPP_Minus i aM j) * V'.2 j :=
      Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (h2 j)
          (add_nonneg (G.GammaPP_Plus_nonneg i aP j) (G.GammaPP_Minus_nonneg i aM j))
    have hs2 : ∑ j : Fin kIn, (G.GammaPM_Plus i aP j + G.GammaPM_Minus i aM j) * V.1 j ≤
        ∑ j : Fin kIn, (G.GammaPM_Plus i aP j + G.GammaPM_Minus i aM j) * V'.1 j :=
      Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (h1 j)
          (add_nonneg (G.GammaPM_Plus_nonneg i aP j) (G.GammaPM_Minus_nonneg i aM j))
    linarith
  constructor
  · intro i
    letI := G.fintypeCPlus i
    letI := G.fintypeAMinus i
    letI := G.nonemptyCPlus i
    letI := G.nonemptyAMinus i
    dsimp only [eval]
    apply max_le_max_left 0
    apply Finset.sup'_le
    intro aP _
    refine le_trans ?_ (Finset.le_sup' (f := fun aP =>
      Finset.univ.inf' Finset.univ_nonempty fun aM => G.payoffPlus i aP aM V') (Finset.mem_univ aP))
    apply Finset.le_inf'
    intro aM _
    exact le_trans (Finset.inf'_le (f := fun aM => G.payoffPlus i aP aM V) (Finset.mem_univ aM))
      (hpp i aP aM)
  · intro i
    letI := G.fintypeCPlus i
    letI := G.fintypeAMinus i
    letI := G.nonemptyCPlus i
    letI := G.nonemptyAMinus i
    dsimp only [eval]
    apply min_le_min_left 0
    apply Finset.le_inf'
    intro aP _
    refine le_trans (Finset.inf'_le (f := fun aP =>
      Finset.univ.sup' Finset.univ_nonempty fun aM => G.payoffMinus i aP aM V) (Finset.mem_univ aP)) ?_
    apply Finset.sup'_le
    intro aM _
    exact le_trans (hpm i aP aM)
      (Finset.le_sup' (f := fun aM => G.payoffMinus i aP aM V') (Finset.mem_univ aM))

/-- **Theorem 3.3(ii), antisymmetry on physical slice:**
Every `T ∈ G_sep` satisfies `(T(y, -y))_{i-} = -(T(y, -y))_{i+}`. -/
theorem eval_antisymm (y : Fin kIn → ℝ) (i : Fin kOut) :
    (G.eval (y, fun j => -y j)).2 i = -(G.eval (y, fun j => -y j)).1 i := by
  letI := G.fintypeCPlus i
  letI := G.fintypeAMinus i
  letI := G.nonemptyCPlus i
  letI := G.nonemptyAMinus i
  have hneg : ∀ aP aM, G.payoffMinus i aP aM (y, fun j => -y j) =
      -G.payoffPlus i aP aM (y, fun j => -y j) := by
    intro aP aM
    unfold payoffMinus payoffPlus
    have h1 : ∑ j : Fin kIn, (G.GammaPP_Plus i aP j + G.GammaPP_Minus i aM j) * (-y j) =
        -(∑ j : Fin kIn, (G.GammaPP_Plus i aP j + G.GammaPP_Minus i aM j) * y j) := by
      rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro j _; ring
    have h2 : ∑ j : Fin kIn, (G.GammaPM_Plus i aP j + G.GammaPM_Minus i aM j) * (-y j) =
        -(∑ j : Fin kIn, (G.GammaPM_Plus i aP j + G.GammaPM_Minus i aM j) * y j) := by
      rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro j _; ring
    rw [h1, h2]; ring
  have hsup_neg : ∀ {α : Type} [Fintype α] [Nonempty α] (f : α → ℝ),
      Finset.univ.sup' Finset.univ_nonempty (fun a => -f a) =
        -(Finset.univ.inf' Finset.univ_nonempty f) := by
    intro α _ _ f
    apply le_antisymm
    · apply Finset.sup'_le; intro a _
      exact neg_le_neg (Finset.inf'_le (f := f) (Finset.mem_univ a))
    · rw [neg_le]
      apply Finset.le_inf'; intro a _
      rw [neg_le]
      exact Finset.le_sup' (f := fun a => -f a) (Finset.mem_univ a)
  have hinf_neg : ∀ {α : Type} [Fintype α] [Nonempty α] (f : α → ℝ),
      Finset.univ.inf' Finset.univ_nonempty (fun a => -f a) =
        -(Finset.univ.sup' Finset.univ_nonempty f) := by
    intro α _ _ f
    have h := hsup_neg (fun a => -f a)
    simp only [neg_neg] at h
    linarith
  dsimp only [eval]
  have hinner : (fun aP : G.CPlus i =>
      Finset.univ.sup' Finset.univ_nonempty fun aM : G.AMinus i =>
        G.payoffMinus i aP aM (y, fun j => -y j)) =
      (fun aP : G.CPlus i =>
        -(Finset.univ.inf' Finset.univ_nonempty fun aM : G.AMinus i =>
          G.payoffPlus i aP aM (y, fun j => -y j))) := by
    funext aP
    simp_rw [hneg aP]
    exact hsup_neg _
  rw [hinner, hinf_neg]
  rcases le_total 0 (Finset.univ.sup' Finset.univ_nonempty fun aP : G.CPlus i =>
      Finset.univ.inf' Finset.univ_nonempty fun aM : G.AMinus i =>
        G.payoffPlus i aP aM (y, fun j => -y j)) with h | h
  · rw [max_eq_right h, min_eq_right (neg_nonpos.mpr h)]
  · rw [max_eq_left h, min_eq_left (neg_nonneg.mpr h), neg_zero]

end SepConcurrentGame

/-- Every single-stage ReLU stopping game belongs to `G_sep` (taking singleton action sets). -/
def singleStageReLUAsSep {kOut kIn : ℕ}
    (W : Fin kOut → Fin kIn → ℝ) (b : Fin kOut → ℝ) : SepConcurrentGame kOut kIn where
  CPlus _ := Unit
  AMinus _ := Unit
  fintypeCPlus _ := inferInstance
  fintypeAMinus _ := inferInstance
  nonemptyCPlus _ := ⟨()⟩
  nonemptyAMinus _ := ⟨()⟩
  b0 := b
  RPlus _ _ := 0
  RMinus _ _ := 0
  GammaPP_Plus i _ j := posPart (W i j)
  GammaPP_Minus _ _ _ := 0
  GammaPM_Plus i _ j := negPart (W i j)
  GammaPM_Minus _ _ _ := 0
  GammaPP_Plus_nonneg _ _ _ := posPart_nonneg _
  GammaPP_Minus_nonneg _ _ _ := le_refl 0
  GammaPM_Plus_nonneg _ _ _ := negPart_nonneg _
  GammaPM_Minus_nonneg _ _ _ := le_refl 0

theorem singleStageReLUAsSep_eval {kOut kIn : ℕ}
    (W : Fin kOut → Fin kIn → ℝ) (b : Fin kOut → ℝ)
    (V : (Fin kIn → ℝ) × (Fin kIn → ℝ)) :
    (singleStageReLUAsSep W b).eval V = shapleyOp 0 W b V := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · dsimp only [SepConcurrentGame.eval, SepConcurrentGame.payoffPlus, singleStageReLUAsSep,
      shapleyOp]
    rw [phi_zero]
    have hsup : (Finset.univ.sup' Finset.univ_nonempty fun _ : Unit =>
        Finset.univ.inf' Finset.univ_nonempty fun _ : Unit =>
          (b i + 0 + 0) + (∑ j : Fin kIn, (posPart (W i j) + 0) * V.1 j) +
            (∑ j : Fin kIn, (negPart (W i j) + 0) * V.2 j)) =
        b i + ∑ j : Fin kIn, (posPart (W i j) * V.1 j + negPart (W i j) * V.2 j) := by
      apply le_antisymm
      · apply Finset.sup'_le; intro _ _
        refine le_trans (Finset.inf'_le (f := fun _ : Unit => _) (Finset.mem_univ ())) ?_
        simp only [add_zero, Finset.sum_add_distrib]
        linarith
      · refine le_trans ?_ (Finset.le_sup' (f := fun _ : Unit => _) (Finset.mem_univ ()))
        apply Finset.le_inf'; intro _ _
        simp only [add_zero, Finset.sum_add_distrib]
        linarith
    rw [hsup]
  · dsimp only [SepConcurrentGame.eval, SepConcurrentGame.payoffMinus, singleStageReLUAsSep,
      shapleyOp]
    rw [phi_zero]
    have hinf : (Finset.univ.inf' Finset.univ_nonempty fun _ : Unit =>
        Finset.univ.sup' Finset.univ_nonempty fun _ : Unit =>
          -(b i + 0 + 0) + (∑ j : Fin kIn, (posPart (W i j) + 0) * V.2 j) +
            (∑ j : Fin kIn, (negPart (W i j) + 0) * V.1 j)) =
        -(b i - ∑ j : Fin kIn, (posPart (W i j) * V.2 j + negPart (W i j) * V.1 j)) := by
      apply le_antisymm
      · refine le_trans (Finset.inf'_le (f := fun _ : Unit => _) (Finset.mem_univ ())) ?_
        apply Finset.sup'_le; intro _ _
        simp only [add_zero, Finset.sum_add_distrib]
        linarith
      · apply Finset.le_inf'; intro _ _
        refine le_trans ?_ (Finset.le_sup' (f := fun _ : Unit => _) (Finset.mem_univ ()))
        simp only [add_zero, Finset.sum_add_distrib]
        linarith
    rw [hinf]
    set z := b i - ∑ j : Fin kIn, (posPart (W i j) * V.2 j + negPart (W i j) * V.1 j)
    rcases le_total 0 z with hz | hz
    · rw [max_eq_right hz, min_eq_right (neg_nonpos.mpr hz)]
    · rw [max_eq_left hz, min_eq_left (neg_nonneg.mpr hz), neg_zero]

/-! ### Theorem 3.3(i): Exact two-step ReLU decimation into `G_sep` -/

private lemma sum_mul_max_zero_eq_sup'_powerset {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (w q : ι → ℝ) (hw : ∀ j ∈ s, 0 ≤ w j) :
    ∑ j ∈ s, w j * max 0 (q j) =
      s.powerset.sup' ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset s)⟩
        (fun I => ∑ j ∈ I, w j * q j) := by
  apply le_antisymm
  · let Istar : Finset ι := s.filter (fun j => 0 < q j)
    have hIstar : Istar ∈ s.powerset := Finset.mem_powerset.mpr (Finset.filter_subset _ _)
    have heq : ∑ j ∈ s, w j * max 0 (q j) = ∑ j ∈ Istar, w j * q j := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      split_ifs with hq
      · rw [max_eq_right (le_of_lt hq)]
      · rw [max_eq_left (not_lt.mp hq), mul_zero]
    rw [heq]
    exact Finset.le_sup' (f := fun I => ∑ j ∈ I, w j * q j) hIstar
  · apply Finset.sup'_le
    intro I hI
    have hsub : I ⊆ s := Finset.mem_powerset.mp hI
    calc ∑ j ∈ I, w j * q j
        ≤ ∑ j ∈ I, w j * max 0 (q j) := by
          apply Finset.sum_le_sum
          intro j hj
          exact mul_le_mul_of_nonneg_left (le_max_right 0 (q j)) (hw j (hsub hj))
      _ ≤ ∑ j ∈ s, w j * max 0 (q j) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun j hj _ =>
            mul_nonneg (hw j hj) (le_max_left 0 (q j))

private lemma sum_mul_min_zero_eq_inf'_powerset {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (w q : ι → ℝ) (hw : ∀ j ∈ s, 0 ≤ w j) :
    ∑ j ∈ s, w j * min 0 (q j) =
      s.powerset.inf' ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset s)⟩
        (fun I => ∑ j ∈ I, w j * q j) := by
  apply le_antisymm
  · apply Finset.le_inf'
    intro I hI
    have hsub : I ⊆ s := Finset.mem_powerset.mp hI
    have hneg_sum : ∑ j ∈ s, w j * min 0 (q j) ≤ ∑ j ∈ I, w j * min 0 (q j) := by
      have hsub_nonneg : ∑ j ∈ I, w j * (-min 0 (q j)) ≤ ∑ j ∈ s, w j * (-min 0 (q j)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun j hj _ =>
          mul_nonneg (hw j hj) (neg_nonneg.mpr (min_le_left 0 (q j)))
      have h1 : ∑ j ∈ I, w j * (-min 0 (q j)) = -(∑ j ∈ I, w j * min 0 (q j)) := by
        rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro j _; ring
      have h2 : ∑ j ∈ s, w j * (-min 0 (q j)) = -(∑ j ∈ s, w j * min 0 (q j)) := by
        rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro j _; ring
      linarith
    calc ∑ j ∈ s, w j * min 0 (q j)
        ≤ ∑ j ∈ I, w j * min 0 (q j) := hneg_sum
      _ ≤ ∑ j ∈ I, w j * q j := by
          apply Finset.sum_le_sum
          intro j hj
          exact mul_le_mul_of_nonneg_left (min_le_right 0 (q j)) (hw j (hsub hj))
  · let Istar : Finset ι := s.filter (fun j => q j < 0)
    have hIstar : Istar ∈ s.powerset := Finset.mem_powerset.mpr (Finset.filter_subset _ _)
    have heq : ∑ j ∈ s, w j * min 0 (q j) = ∑ j ∈ Istar, w j * q j := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      split_ifs with hq
      · rw [min_eq_right (le_of_lt hq)]
      · rw [min_eq_left (not_lt.mp hq), mul_zero]
    rw [heq]
    exact Finset.inf'_le (f := fun I => ∑ j ∈ I, w j * q j) hIstar

/-- Positive-weight support `J⁺_i = {j : W¹_{i,j} > 0}`. -/
noncomputable def JPlus {k1 k2 : ℕ} (W1 : Fin k1 → Fin k2 → ℝ) (i : Fin k1) : Finset (Fin k2) :=
  Finset.univ.filter fun j => 0 < W1 i j

/-- Negative-weight support `J⁻_i = {j : W¹_{i,j} < 0}`. -/
noncomputable def JMinus {k1 k2 : ℕ} (W1 : Fin k1 → Fin k2 → ℝ) (i : Fin k1) : Finset (Fin k2) :=
  Finset.univ.filter fun j => W1 i j < 0

/-- **Theorem 3.3(i), explicit two-step decimated game (Eq. (3.4)):**
`T¹_0 ∘ T²_0` realized as a `SepConcurrentGame k1 k3` with subset action sets
`C⁺_i = 2^{J⁺_i}` and `A⁻_i = 2^{J⁻_i}`. -/
noncomputable def decimateTwoStepReLU {k1 k2 k3 : ℕ}
    (W1 : Fin k1 → Fin k2 → ℝ) (b1 : Fin k1 → ℝ)
    (W2 : Fin k2 → Fin k3 → ℝ) (b2 : Fin k2 → ℝ) : SepConcurrentGame k1 k3 where
  CPlus i := { I : Finset (Fin k2) // I ∈ (JPlus W1 i).powerset }
  AMinus i := { I : Finset (Fin k2) // I ∈ (JMinus W1 i).powerset }
  fintypeCPlus i := inferInstance
  fintypeAMinus i := inferInstance
  nonemptyCPlus i := ⟨⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩⟩
  nonemptyAMinus i := ⟨⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩⟩
  b0 := b1
  RPlus i I := ∑ j ∈ I.1, W1 i j * b2 j
  RMinus i I := -∑ j ∈ I.1, |W1 i j| * b2 j
  GammaPP_Plus i I k := ∑ j ∈ I.1, W1 i j * posPart (W2 j k)
  GammaPP_Minus i I k := ∑ j ∈ I.1, |W1 i j| * negPart (W2 j k)
  GammaPM_Plus i I k := ∑ j ∈ I.1, W1 i j * negPart (W2 j k)
  GammaPM_Minus i I k := ∑ j ∈ I.1, |W1 i j| * posPart (W2 j k)
  GammaPP_Plus_nonneg i I k := by
    apply Finset.sum_nonneg
    intro j hj
    have hj_pos : 0 < W1 i j := (Finset.mem_filter.mp (Finset.mem_powerset.mp I.2 hj)).2
    exact mul_nonneg (le_of_lt hj_pos) (posPart_nonneg _)
  GammaPP_Minus_nonneg i I k :=
    Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (negPart_nonneg _)
  GammaPM_Plus_nonneg i I k := by
    apply Finset.sum_nonneg
    intro j hj
    have hj_pos : 0 < W1 i j := (Finset.mem_filter.mp (Finset.mem_powerset.mp I.2 hj)).2
    exact mul_nonneg (le_of_lt hj_pos) (negPart_nonneg _)
  GammaPM_Minus_nonneg i I k :=
    Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (posPart_nonneg _)

/-- **Theorem 3.3(i):** Exact equality of `decimateTwoStepReLU` and the two-stage ReLU
composition `T¹_0 ∘ T²_0` on the entire doubled space `ℝ^{2k₃}`. -/
theorem decimateTwoStepReLU_eq {k1 k2 k3 : ℕ}
    (W1 : Fin k1 → Fin k2 → ℝ) (b1 : Fin k1 → ℝ)
    (W2 : Fin k2 → Fin k3 → ℝ) (b2 : Fin k2 → ℝ)
    (V : (Fin k3 → ℝ) × (Fin k3 → ℝ)) :
    (decimateTwoStepReLU W1 b1 W2 b2).eval V =
      shapleyOp 0 W1 b1 (shapleyOp 0 W2 b2 V) := by
  let G := decimateTwoStepReLU W1 b1 W2 b2
  let Q2p : Fin k2 → ℝ := fun j =>
    b2 j + ∑ k : Fin k3, (posPart (W2 j k) * V.1 k + negPart (W2 j k) * V.2 k)
  let Q2m : Fin k2 → ℝ := fun j =>
    -b2 j + ∑ k : Fin k3, (posPart (W2 j k) * V.2 k + negPart (W2 j k) * V.1 k)
  have hpartPlus : ∀ (i : Fin k1) (I : G.CPlus i),
      G.partPlus i I V = b1 i + ∑ j ∈ I.1, W1 i j * Q2p j := by
    intro i I
    dsimp only [SepConcurrentGame.partPlus, G, decimateTwoStepReLU, Q2p]
    have hswap1 : ∑ k : Fin k3, (∑ j ∈ I.1, W1 i j * posPart (W2 j k)) * V.1 k =
        ∑ j ∈ I.1, W1 i j * ∑ k : Fin k3, posPart (W2 j k) * V.1 k := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _
      apply Finset.sum_congr rfl; intro k _; ring
    have hswap2 : ∑ k : Fin k3, (∑ j ∈ I.1, W1 i j * negPart (W2 j k)) * V.2 k =
        ∑ j ∈ I.1, W1 i j * ∑ k : Fin k3, negPart (W2 j k) * V.2 k := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _
      apply Finset.sum_congr rfl; intro k _; ring
    rw [hswap1, hswap2]
    have hcomb : ∑ j ∈ I.1, W1 i j *
        (b2 j + ∑ k : Fin k3, (posPart (W2 j k) * V.1 k + negPart (W2 j k) * V.2 k)) =
        (∑ j ∈ I.1, W1 i j * b2 j) +
        (∑ j ∈ I.1, W1 i j * ∑ k : Fin k3, posPart (W2 j k) * V.1 k) +
        (∑ j ∈ I.1, W1 i j * ∑ k : Fin k3, negPart (W2 j k) * V.2 k) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _
      rw [Finset.sum_add_distrib]; ring
    linarith
  have hpartMinus : ∀ (i : Fin k1) (I : G.AMinus i),
      G.partMinus i I V = ∑ j ∈ I.1, |W1 i j| * Q2m j := by
    intro i I
    dsimp only [SepConcurrentGame.partMinus, G, decimateTwoStepReLU, Q2m]
    have hswap1 : ∑ k : Fin k3, (∑ j ∈ I.1, |W1 i j| * negPart (W2 j k)) * V.1 k =
        ∑ j ∈ I.1, |W1 i j| * ∑ k : Fin k3, negPart (W2 j k) * V.1 k := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _
      apply Finset.sum_congr rfl; intro k _; ring
    have hswap2 : ∑ k : Fin k3, (∑ j ∈ I.1, |W1 i j| * posPart (W2 j k)) * V.2 k =
        ∑ j ∈ I.1, |W1 i j| * ∑ k : Fin k3, posPart (W2 j k) * V.2 k := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _
      apply Finset.sum_congr rfl; intro k _; ring
    rw [hswap1, hswap2]
    have hcomb : ∑ j ∈ I.1, |W1 i j| *
        (-b2 j + ∑ k : Fin k3, (posPart (W2 j k) * V.2 k + negPart (W2 j k) * V.1 k)) =
        -(∑ j ∈ I.1, |W1 i j| * b2 j) +
        (∑ j ∈ I.1, |W1 i j| * ∑ k : Fin k3, negPart (W2 j k) * V.1 k) +
        (∑ j ∈ I.1, |W1 i j| * ∑ k : Fin k3, posPart (W2 j k) * V.2 k) := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _
      rw [Finset.sum_add_distrib]; ring
    linarith
  have hinf_sub : ∀ {α : Type} (s : Finset α) (hs : s.Nonempty) (f : α → ℝ),
      letI : Nonempty { x // x ∈ s } := ⟨⟨hs.choose, hs.choose_spec⟩⟩
      Finset.univ.inf' Finset.univ_nonempty (fun x : { x // x ∈ s } => f x.1) = s.inf' hs f := by
    intro α s hs f
    apply le_antisymm
    · apply Finset.le_inf'; intro x hx
      exact Finset.inf'_le (f := fun y : { y // y ∈ s } => f y.1) (Finset.mem_univ ⟨x, hx⟩)
    · apply Finset.le_inf'; intro x _
      exact Finset.inf'_le (f := f) x.2
  have hneg_max_eq_min : ∀ z : ℝ, -max 0 (-z) = min 0 z := by
    intro z
    rcases le_total 0 z with hz | hz
    · rw [max_eq_left (neg_nonpos.mpr hz), min_eq_left hz, neg_zero]
    · rw [max_eq_right (neg_nonneg.mpr hz), min_eq_right hz, neg_neg]
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · rw [(G.evalPlus_sep_and_minimax_comm i V).1]
    have hP : (letI := G.fintypeCPlus i; letI := G.nonemptyCPlus i;
        Finset.univ.sup' Finset.univ_nonempty fun aP : G.CPlus i => G.partPlus i aP V) =
        b1 i + ∑ j ∈ JPlus W1 i, W1 i j * max 0 (Q2p j) := by
      have h1 : ∀ aP : G.CPlus i, G.partPlus i aP V = b1 i + ∑ j ∈ aP.1, W1 i j * Q2p j :=
        hpartPlus i
      letI := G.fintypeCPlus i
      letI := G.nonemptyCPlus i
      have hne : (JPlus W1 i).powerset.Nonempty :=
        ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
      have hadd : (Finset.univ.sup' Finset.univ_nonempty fun aP : G.CPlus i =>
            G.partPlus i aP V) =
          b1 i + (JPlus W1 i).powerset.sup' hne (fun I => ∑ j ∈ I, W1 i j * Q2p j) := by
        apply le_antisymm
        · apply Finset.sup'_le; intro aP _
          rw [h1 aP]
          have := Finset.le_sup' (f := fun I => ∑ j ∈ I, W1 i j * Q2p j) aP.2
          linarith
        · obtain ⟨I0, hI0, hI0eq⟩ := finset_exists_mem_eq_sup' hne (fun I => ∑ j ∈ I, W1 i j * Q2p j)
          rw [← hI0eq, ← h1 ⟨I0, hI0⟩]
          exact Finset.le_sup' (f := fun aP => G.partPlus i aP V) (Finset.mem_univ ⟨I0, hI0⟩)
      rw [hadd, ← sum_mul_max_zero_eq_sup'_powerset (JPlus W1 i) (W1 i) Q2p]
      intro j hj
      exact le_of_lt (Finset.mem_filter.mp hj).2
    have hQ : (letI := G.fintypeAMinus i; letI := G.nonemptyAMinus i;
        Finset.univ.inf' Finset.univ_nonempty fun aM : G.AMinus i => G.partMinus i aM V) =
        ∑ j ∈ JMinus W1 i, |W1 i j| * min 0 (Q2m j) := by
      letI := G.fintypeAMinus i
      letI := G.nonemptyAMinus i
      have hne : (JMinus W1 i).powerset.Nonempty :=
        ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
      have hsub := hinf_sub (JMinus W1 i).powerset hne (fun I => ∑ j ∈ I, |W1 i j| * Q2m j)
      have hcongr : (Finset.univ.inf' Finset.univ_nonempty fun aM : G.AMinus i =>
            G.partMinus i aM V) =
          (JMinus W1 i).powerset.inf' hne (fun I => ∑ j ∈ I, |W1 i j| * Q2m j) := by
        rw [← hsub]
        congr 1; funext aM; exact hpartMinus i aM
      rw [hcongr, ← sum_mul_min_zero_eq_inf'_powerset (JMinus W1 i) (fun j => |W1 i j|) Q2m]
      intro j _; exact abs_nonneg _
    rw [hP, hQ]
    dsimp only [shapleyOp]
    rw [phi_zero]
    congr 1
    have hsum_pos : ∑ j : Fin k2, posPart (W1 i j) * (phi 0 (Q2p j)) =
        ∑ j ∈ JPlus W1 i, W1 i j * max 0 (Q2p j) := by
      rw [JPlus, Finset.sum_filter]
      apply Finset.sum_congr rfl; intro j _
      rw [phi_zero]
      split_ifs with hj
      · rw [posPart_of_nonneg (le_of_lt hj)]
      · rw [posPart_of_nonpos (not_lt.mp hj), zero_mul]
    have hsum_neg : ∑ j : Fin k2, negPart (W1 i j) * (-phi 0 (-Q2m j)) =
        ∑ j ∈ JMinus W1 i, |W1 i j| * min 0 (Q2m j) := by
      rw [JMinus, Finset.sum_filter]
      apply Finset.sum_congr rfl; intro j _
      rw [phi_zero, hneg_max_eq_min]
      split_ifs with hj
      · rw [negPart_of_nonpos (le_of_lt hj), abs_of_neg hj]
      · rw [negPart_of_nonneg (not_lt.mp hj), zero_mul]
    have hrhs : ∑ j : Fin k2,
        (posPart (W1 i j) * phi 0 (b2 j + ∑ k : Fin k3, (posPart (W2 j k) * V.1 k + negPart (W2 j k) * V.2 k)) +
         negPart (W1 i j) * (-phi 0 (b2 j - ∑ k : Fin k3, (posPart (W2 j k) * V.2 k + negPart (W2 j k) * V.1 k)))) =
        (∑ j : Fin k2, posPart (W1 i j) * phi 0 (Q2p j)) +
        (∑ j : Fin k2, negPart (W1 i j) * (-phi 0 (-Q2m j))) := by
      rw [Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl; intro j _
      have hq : b2 j - ∑ k : Fin k3, (posPart (W2 j k) * V.2 k + negPart (W2 j k) * V.1 k) = -Q2m j := by
        dsimp only [Q2m]; ring
      rw [hq]
    rw [hrhs, hsum_pos, hsum_neg]; ring
  · -- Dual `-`-coordinate: exchange `(V.1, V.2)` via `payoffMinus`
    letI := G.fintypeCPlus i
    letI := G.fintypeAMinus i
    letI := G.nonemptyCPlus i
    letI := G.nonemptyAMinus i
    have hpm_split : ∀ (aP : G.CPlus i) (aM : G.AMinus i),
        G.payoffMinus i aP aM V =
          (-b1 i + ∑ j ∈ aP.1, W1 i j * Q2m j) + (∑ j ∈ aM.1, |W1 i j| * Q2p j) := by
      intro aP aM
      dsimp only [SepConcurrentGame.payoffMinus, G, decimateTwoStepReLU, Q2p, Q2m]
      have hs1 : ∑ k : Fin k3,
          ((∑ j ∈ aP.1, W1 i j * posPart (W2 j k)) + (∑ j ∈ aM.1, |W1 i j| * negPart (W2 j k))) * V.2 k =
          (∑ j ∈ aP.1, W1 i j * ∑ k : Fin k3, posPart (W2 j k) * V.2 k) +
          (∑ j ∈ aM.1, |W1 i j| * ∑ k : Fin k3, negPart (W2 j k) * V.2 k) := by
        simp_rw [add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
        congr 1
        · rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _
          apply Finset.sum_congr rfl; intro k _; ring
        · rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _
          apply Finset.sum_congr rfl; intro k _; ring
      have hs2 : ∑ k : Fin k3,
          ((∑ j ∈ aP.1, W1 i j * negPart (W2 j k)) + (∑ j ∈ aM.1, |W1 i j| * posPart (W2 j k))) * V.1 k =
          (∑ j ∈ aP.1, W1 i j * ∑ k : Fin k3, negPart (W2 j k) * V.1 k) +
          (∑ j ∈ aM.1, |W1 i j| * ∑ k : Fin k3, posPart (W2 j k) * V.1 k) := by
        simp_rw [add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
        congr 1
        · rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _
          apply Finset.sum_congr rfl; intro k _; ring
        · rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _
          apply Finset.sum_congr rfl; intro k _; ring
      have hc1 : ∑ j ∈ aP.1, W1 i j *
          (-b2 j + ∑ k : Fin k3, (posPart (W2 j k) * V.2 k + negPart (W2 j k) * V.1 k)) =
          -(∑ j ∈ aP.1, W1 i j * b2 j) +
          (∑ j ∈ aP.1, W1 i j * ∑ k : Fin k3, posPart (W2 j k) * V.2 k) +
          (∑ j ∈ aP.1, W1 i j * ∑ k : Fin k3, negPart (W2 j k) * V.1 k) := by
        rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro j _; rw [Finset.sum_add_distrib]; ring
      have hc2 : ∑ j ∈ aM.1, |W1 i j| *
          (b2 j + ∑ k : Fin k3, (posPart (W2 j k) * V.1 k + negPart (W2 j k) * V.2 k)) =
          (∑ j ∈ aM.1, |W1 i j| * b2 j) +
          (∑ j ∈ aM.1, |W1 i j| * ∑ k : Fin k3, negPart (W2 j k) * V.2 k) +
          (∑ j ∈ aM.1, |W1 i j| * ∑ k : Fin k3, posPart (W2 j k) * V.1 k) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro j _; rw [Finset.sum_add_distrib]; ring
      rw [hs1, hs2, hc1, hc2]; ring
    have hneP : (JPlus W1 i).powerset.Nonempty :=
      ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
    have hneM : (JMinus W1 i).powerset.Nonempty :=
      ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
    set S_M := (JMinus W1 i).powerset.sup' hneM (fun I => ∑ j ∈ I, |W1 i j| * Q2p j)
    set I_P := (JPlus W1 i).powerset.inf' hneP (fun I => ∑ j ∈ I, W1 i j * Q2m j)
    have hinner : ∀ aP : G.CPlus i,
        (Finset.univ.sup' Finset.univ_nonempty fun aM : G.AMinus i =>
          G.payoffMinus i aP aM V) = (-b1 i + ∑ j ∈ aP.1, W1 i j * Q2m j) + S_M := by
      intro aP
      apply le_antisymm
      · apply Finset.sup'_le; intro aM _
        rw [hpm_split aP aM]
        have := Finset.le_sup' (f := fun I => ∑ j ∈ I, |W1 i j| * Q2p j) aM.2
        linarith
      · obtain ⟨I0, hI0, hI0eq⟩ := finset_exists_mem_eq_sup' hneM (fun I => ∑ j ∈ I, |W1 i j| * Q2p j)
        have hS : S_M = ∑ j ∈ I0, |W1 i j| * Q2p j := hI0eq.symm
        let aM0 : G.AMinus i := ⟨I0, hI0⟩
        have hval : (-b1 i + ∑ j ∈ aP.1, W1 i j * Q2m j) + S_M = G.payoffMinus i aP aM0 V := by
          rw [hS, hpm_split aP aM0]
        rw [hval]
        exact Finset.le_sup' (f := fun aM => G.payoffMinus i aP aM V) (Finset.mem_univ aM0)
    have houter :
        (Finset.univ.inf' Finset.univ_nonempty fun aP : G.CPlus i =>
          Finset.univ.sup' Finset.univ_nonempty fun aM : G.AMinus i =>
            G.payoffMinus i aP aM V) = (-b1 i + I_P) + S_M := by
      apply le_antisymm
      · obtain ⟨I0, hI0, hI0eq⟩ := finset_exists_mem_eq_inf' hneP (fun I => ∑ j ∈ I, W1 i j * Q2m j)
        have hI : I_P = ∑ j ∈ I0, W1 i j * Q2m j := hI0eq.symm
        let aP0 : G.CPlus i := ⟨I0, hI0⟩
        have hval : (-b1 i + I_P) + S_M =
            Finset.univ.sup' Finset.univ_nonempty fun aM : G.AMinus i => G.payoffMinus i aP0 aM V := by
          rw [hI, hinner aP0]
        rw [hval]
        exact Finset.inf'_le
          (f := fun aP => Finset.univ.sup' Finset.univ_nonempty fun aM => G.payoffMinus i aP aM V)
          (Finset.mem_univ aP0)
      · apply Finset.le_inf'; intro aP _
        rw [hinner aP]
        have := Finset.inf'_le (f := fun I => ∑ j ∈ I, W1 i j * Q2m j) aP.2
        linarith
    have hIP_eq : I_P = ∑ j ∈ JPlus W1 i, W1 i j * min 0 (Q2m j) := by
      dsimp only [I_P]
      rw [← sum_mul_min_zero_eq_inf'_powerset (JPlus W1 i) (W1 i) Q2m]
      intro j hj; exact le_of_lt (Finset.mem_filter.mp hj).2
    have hSM_eq : S_M = ∑ j ∈ JMinus W1 i, |W1 i j| * max 0 (Q2p j) := by
      dsimp only [S_M]
      rw [← sum_mul_max_zero_eq_sup'_powerset (JMinus W1 i) (fun j => |W1 i j|) Q2p]
      intro j _; exact abs_nonneg _
    dsimp only [SepConcurrentGame.eval, shapleyOp]
    rw [houter, hIP_eq, hSM_eq, phi_zero]
    have hsum_pos : ∑ j : Fin k2, posPart (W1 i j) * (-phi 0 (-Q2m j)) =
        ∑ j ∈ JPlus W1 i, W1 i j * min 0 (Q2m j) := by
      rw [JPlus, Finset.sum_filter]
      apply Finset.sum_congr rfl; intro j _
      rw [phi_zero, hneg_max_eq_min]
      split_ifs with hj
      · rw [posPart_of_nonneg (le_of_lt hj)]
      · rw [posPart_of_nonpos (not_lt.mp hj), zero_mul]
    have hsum_neg : ∑ j : Fin k2, negPart (W1 i j) * phi 0 (Q2p j) =
        ∑ j ∈ JMinus W1 i, |W1 i j| * max 0 (Q2p j) := by
      rw [JMinus, Finset.sum_filter]
      apply Finset.sum_congr rfl; intro j _
      rw [phi_zero]
      split_ifs with hj
      · rw [negPart_of_nonpos (le_of_lt hj), abs_of_neg hj]
      · rw [negPart_of_nonneg (not_lt.mp hj), zero_mul]
    have hrhs_arg :
        b1 i - ∑ j : Fin k2,
          (posPart (W1 i j) * (-phi 0 (b2 j - ∑ k : Fin k3, (posPart (W2 j k) * V.2 k + negPart (W2 j k) * V.1 k))) +
           negPart (W1 i j) * phi 0 (b2 j + ∑ k : Fin k3, (posPart (W2 j k) * V.1 k + negPart (W2 j k) * V.2 k))) =
        -((-b1 i + ∑ j ∈ JPlus W1 i, W1 i j * min 0 (Q2m j)) +
          ∑ j ∈ JMinus W1 i, |W1 i j| * max 0 (Q2p j)) := by
      have hsplit : ∑ j : Fin k2,
          (posPart (W1 i j) * (-phi 0 (b2 j - ∑ k : Fin k3, (posPart (W2 j k) * V.2 k + negPart (W2 j k) * V.1 k))) +
           negPart (W1 i j) * phi 0 (b2 j + ∑ k : Fin k3, (posPart (W2 j k) * V.1 k + negPart (W2 j k) * V.2 k))) =
          (∑ j : Fin k2, posPart (W1 i j) * (-phi 0 (-Q2m j))) +
          (∑ j : Fin k2, negPart (W1 i j) * phi 0 (Q2p j)) := by
        rw [Finset.sum_add_distrib]
        congr 1
        apply Finset.sum_congr rfl; intro j _
        have hq : b2 j - ∑ k : Fin k3, (posPart (W2 j k) * V.2 k + negPart (W2 j k) * V.1 k) = -Q2m j := by
          dsimp only [Q2m]; ring
        rw [hq]
      rw [hsplit, hsum_pos, hsum_neg]; ring
    rw [hrhs_arg, hneg_max_eq_min]

/-! ### Theorem 3.3(ii): Failure of iterated closure of `G_sep` (3-stage ReLU counterexample) -/

/-- Direct formula for the 3-stage ReLU counterexample of Theorem 3.3(ii):
`W³ = I₂, b³ = 0`, `W² = diag(-1, 1), b² = (1, 0)ᵀ`, `W¹ = (1, 1), b¹ = 0`. -/
theorem threeStage_counterexample_eval (V : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    let W3 : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 1 else 0
    let b3 : Fin 2 → ℝ := fun _ => 0
    let W2 : Fin 2 → Fin 2 → ℝ := fun i j =>
      if i = 0 ∧ j = 0 then -1 else if i = 1 ∧ j = 1 then 1 else 0
    let b2 : Fin 2 → ℝ := fun i => if i = 0 then 1 else 0
    let W1 : Fin 1 → Fin 2 → ℝ := fun _ _ => 1
    let b1 : Fin 1 → ℝ := fun _ => 0
    (shapleyOp 0 W1 b1 (shapleyOp 0 W2 b2 (shapleyOp 0 W3 b3 V))).1 0 =
      min 1 (max 0 (1 + V.2 0)) + max 0 (V.1 1) := by
  intro W3 b3 W2 b2 W1 b1
  have hneg_max : ∀ z : ℝ, -max 0 (-z) = min 0 z := by
    intro z
    rcases le_total 0 z with hz | hz
    · rw [max_eq_left (neg_nonpos.mpr hz), min_eq_left hz, neg_zero]
    · rw [max_eq_right (neg_nonneg.mpr hz), min_eq_right hz, neg_neg]
  have hp1 : posPart (1 : ℝ) = 1 := by unfold posPart; norm_num
  have hn1 : negPart (1 : ℝ) = 0 := by unfold negPart; norm_num
  have hpm1 : posPart (-1 : ℝ) = 0 := by unfold posPart; norm_num
  have hnm1 : negPart (-1 : ℝ) = 1 := by unfold negPart; norm_num
  have hp0 : posPart (0 : ℝ) = 0 := by unfold posPart; norm_num
  have hn0 : negPart (0 : ℝ) = 0 := by unfold negPart; norm_num
  have h3p1 : (shapleyOp 0 W3 b3 V).1 1 = max 0 (V.1 1) := by
    dsimp only [shapleyOp]
    rw [phi_zero, Fin.sum_univ_two]
    simp [W3, b3, hp1, hn1, hp0, hn0]
  have h3m0 : (shapleyOp 0 W3 b3 V).2 0 = min 0 (V.2 0) := by
    dsimp only [shapleyOp]
    rw [phi_zero, Fin.sum_univ_two]
    simp [W3, b3, hp1, hn1, hp0, hn0, hneg_max]
  have h2p0 : (shapleyOp 0 W2 b2 (shapleyOp 0 W3 b3 V)).1 0 = min 1 (max 0 (1 + V.2 0)) := by
    change phi 0 (b2 0 + ∑ j : Fin 2, (posPart (W2 0 j) * (shapleyOp 0 W3 b3 V).1 j +
        negPart (W2 0 j) * (shapleyOp 0 W3 b3 V).2 j)) = _
    rw [phi_zero, Fin.sum_univ_two]
    have hval : b2 0 + (posPart (W2 0 0) * (shapleyOp 0 W3 b3 V).1 0 +
          negPart (W2 0 0) * (shapleyOp 0 W3 b3 V).2 0 +
          (posPart (W2 0 1) * (shapleyOp 0 W3 b3 V).1 1 +
           negPart (W2 0 1) * (shapleyOp 0 W3 b3 V).2 1)) = 1 + min 0 (V.2 0) := by
      rw [h3m0]
      simp [W2, b2, hpm1, hnm1, hp0, hn0]
    rw [hval]
    rcases le_total (V.2 0) (-1) with hle | hge
    · have h0 : V.2 0 ≤ 0 := by linarith
      rw [min_eq_right h0, max_eq_left (by linarith), min_eq_right (by norm_num : (0 : ℝ) ≤ 1)]
    · rcases le_total (V.2 0) 0 with hle0 | hge0
      · rw [min_eq_right hle0, max_eq_right (by linarith), min_eq_right (by linarith)]
      · rw [min_eq_left hge0, add_zero, max_eq_right (by norm_num : (0 : ℝ) ≤ 1),
            max_eq_right (by linarith), min_eq_left (by linarith)]
  have h2p1 : (shapleyOp 0 W2 b2 (shapleyOp 0 W3 b3 V)).1 1 = max 0 (V.1 1) := by
    change phi 0 (b2 1 + ∑ j : Fin 2, (posPart (W2 1 j) * (shapleyOp 0 W3 b3 V).1 j +
        negPart (W2 1 j) * (shapleyOp 0 W3 b3 V).2 j)) = _
    rw [phi_zero, Fin.sum_univ_two]
    have hval : b2 1 + (posPart (W2 1 0) * (shapleyOp 0 W3 b3 V).1 0 +
          negPart (W2 1 0) * (shapleyOp 0 W3 b3 V).2 0 +
          (posPart (W2 1 1) * (shapleyOp 0 W3 b3 V).1 1 +
           negPart (W2 1 1) * (shapleyOp 0 W3 b3 V).2 1)) = max 0 (V.1 1) := by
      rw [h3p1]
      simp [W2, b2, hp1, hn1, hp0, hn0]
    rw [hval, max_eq_right (le_max_left 0 _)]
  change phi 0 (b1 0 + ∑ j : Fin 2, (posPart (W1 0 j) * (shapleyOp 0 W2 b2 (shapleyOp 0 W3 b3 V)).1 j +
      negPart (W1 0 j) * (shapleyOp 0 W2 b2 (shapleyOp 0 W3 b3 V)).2 j)) = _
  rw [phi_zero, Fin.sum_univ_two]
  have hval : b1 0 + (posPart (W1 0 0) * (shapleyOp 0 W2 b2 (shapleyOp 0 W3 b3 V)).1 0 +
        negPart (W1 0 0) * (shapleyOp 0 W2 b2 (shapleyOp 0 W3 b3 V)).2 0 +
        (posPart (W1 0 1) * (shapleyOp 0 W2 b2 (shapleyOp 0 W3 b3 V)).1 1 +
         negPart (W1 0 1) * (shapleyOp 0 W2 b2 (shapleyOp 0 W3 b3 V)).2 1)) =
      min 1 (max 0 (1 + V.2 0)) + max 0 (V.1 1) := by
    rw [h2p0, h2p1]
    simp [W1, b1, hp1, hn1]
  rw [hval]
  have hnonneg : 0 ≤ min 1 (max 0 (1 + V.2 0)) + max 0 (V.1 1) :=
    add_nonneg (le_min (by norm_num) (le_max_left _ _)) (le_max_left _ _)
  exact max_eq_right hnonneg

/-- **Theorem 3.3(ii), failure of iterated closure:**
The three-stage ReLU composition `T¹_0 ∘ T²_0 ∘ T³_0` cannot be represented by any
game `G ∈ G_sep(1, 2)`. -/
theorem threeStage_not_sepConcurrent :
    ¬ ∃ G : SepConcurrentGame 1 2, ∀ V : (Fin 2 → ℝ) × (Fin 2 → ℝ),
      (G.eval V).1 0 = min 1 (max 0 (1 + V.2 0)) + max 0 (V.1 1) := by
  rintro ⟨G, hG⟩
  letI := G.fintypeCPlus 0
  letI := G.fintypeAMinus 0
  letI := G.nonemptyCPlus 0
  letI := G.nonemptyAMinus 0
  let line : ℝ → (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
    fun Y => (fun j => if j = 1 then 1 else 0, fun j => if j = 0 then Y else 0)
  let P : ℝ → ℝ := fun Y =>
    Finset.univ.sup' Finset.univ_nonempty fun aP : G.CPlus 0 => G.partPlus 0 aP (line Y)
  let Q : ℝ → ℝ := fun Y =>
    Finset.univ.inf' Finset.univ_nonempty fun aM : G.AMinus 0 => G.partMinus 0 aM (line Y)
  have hF_eq : ∀ Y : ℝ, max 0 (P Y + Q Y) = min 1 (max 0 (1 + Y)) + 1 := by
    intro Y
    have hsep := (G.evalPlus_sep_and_minimax_comm 0 (line Y)).1
    have hval := hG (line Y)
    dsimp only [line] at hval
    have h1 : max (0 : ℝ) (if (1 : Fin 2) = 1 then (1 : ℝ) else 0) = 1 := by norm_num
    have h0 : (if (0 : Fin 2) = 0 then Y else (0 : ℝ)) = Y := by simp
    rw [h1, h0] at hval
    rw [← hsep, hval]
  have hPQ_eq : ∀ Y : ℝ, P Y + Q Y = min 1 (max 0 (1 + Y)) + 1 := by
    intro Y
    have hpos : 0 < min 1 (max 0 (1 + Y)) + 1 := by
      have : 0 ≤ min (1 : ℝ) (max 0 (1 + Y)) := le_min (by norm_num) (le_max_left _ _)
      linarith
    have hm := hF_eq Y
    rcases le_total 0 (P Y + Q Y) with hle | hlt
    · rwa [max_eq_right hle] at hm
    · rw [max_eq_left hlt] at hm
      linarith
  have hpartP_aff : ∀ (aP : G.CPlus 0) (Y : ℝ),
      G.partPlus 0 aP (line Y) =
        (G.b0 0 + G.RPlus 0 aP + G.GammaPP_Plus 0 aP 1) + G.GammaPM_Plus 0 aP 0 * Y := by
    intro aP Y
    dsimp only [SepConcurrentGame.partPlus, line]
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    simp
  have hpartQ_aff : ∀ (aM : G.AMinus 0) (Y : ℝ),
      G.partMinus 0 aM (line Y) =
        (G.RMinus 0 aM + G.GammaPP_Minus 0 aM 1) + G.GammaPM_Minus 0 aM 0 * Y := by
    intro aM Y
    dsimp only [SepConcurrentGame.partMinus, line]
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    simp
  have hP_mono : Monotone P := by
    intro Y1 Y2 hY
    apply Finset.sup'_le; intro aP _
    refine le_trans ?_ (Finset.le_sup' (f := fun a => G.partPlus 0 a (line Y2)) (Finset.mem_univ aP))
    rw [hpartP_aff, hpartP_aff]
    have := mul_le_mul_of_nonneg_left hY (G.GammaPM_Plus_nonneg 0 aP 0)
    linarith
  have hQ_mono : Monotone Q := by
    intro Y1 Y2 hY
    apply Finset.le_inf'; intro aM _
    refine le_trans (Finset.inf'_le (f := fun a => G.partMinus 0 a (line Y1)) (Finset.mem_univ aM)) ?_
    rw [hpartQ_aff, hpartQ_aff]
    have := mul_le_mul_of_nonneg_left hY (G.GammaPM_Minus_nonneg 0 aM 0)
    linarith
  have hP_mid : ∀ Y1 Y2 : ℝ, P ((Y1 + Y2) / 2) ≤ (P Y1 + P Y2) / 2 := by
    intro Y1 Y2
    apply Finset.sup'_le; intro aP _
    have h1 := Finset.le_sup' (f := fun a => G.partPlus 0 a (line Y1)) (Finset.mem_univ aP)
    have h2 := Finset.le_sup' (f := fun a => G.partPlus 0 a (line Y2)) (Finset.mem_univ aP)
    rw [hpartP_aff] at h1 h2 ⊢
    linarith
  have hQ_mid : ∀ Y1 Y2 : ℝ, (Q Y1 + Q Y2) / 2 ≤ Q ((Y1 + Y2) / 2) := by
    intro Y1 Y2
    apply Finset.le_inf'; intro aM _
    have h1 := Finset.inf'_le (f := fun a => G.partMinus 0 a (line Y1)) (Finset.mem_univ aM)
    have h2 := Finset.inf'_le (f := fun a => G.partMinus 0 a (line Y2)) (Finset.mem_univ aM)
    rw [hpartQ_aff] at h1 h2 ⊢
    linarith
  have h0 : P 0 + Q 0 = 2 := by
    have := hPQ_eq 0
    have hmin : min (1 : ℝ) (max 0 (1 + 0)) + 1 = 2 := by norm_num
    linarith
  have h1 : P 1 + Q 1 = 2 := by
    have := hPQ_eq 1
    have hmin : min (1 : ℝ) (max 0 (1 + 1)) + 1 = 2 := by norm_num
    linarith
  have hm1 : P (-1) + Q (-1) = 1 := by
    have := hPQ_eq (-1)
    have hmin : min (1 : ℝ) (max 0 (1 + (-1))) + 1 = 1 := by norm_num
    linarith
  have hm2 : P (-2) + Q (-2) = 1 := by
    have := hPQ_eq (-2)
    have hmin : min (1 : ℝ) (max 0 (1 + (-2))) + 1 = 1 := by norm_num
    linarith
  have hP01 : P 0 = P 1 := by
    have hp := hP_mono (by norm_num : (0 : ℝ) ≤ 1)
    have hq := hQ_mono (by norm_num : (0 : ℝ) ≤ 1)
    linarith
  have hPm1 : P (-1) = P 0 := by
    have hle := hP_mono (by norm_num : (-1 : ℝ) ≤ 0)
    have hmid := hP_mid (-1) 1
    have harg : ((-1 : ℝ) + 1) / 2 = 0 := by norm_num
    rw [harg] at hmid
    linarith
  have hPm2 : P (-2) = P 0 := by
    have hle := hP_mono (by norm_num : (-2 : ℝ) ≤ -1)
    have hmid := hP_mid (-2) 0
    have harg : ((-2 : ℝ) + 0) / 2 = -1 := by norm_num
    rw [harg] at hmid
    linarith
  have hQconc := hQ_mid (-2) 0
  have harg : ((-2 : ℝ) + 0) / 2 = -1 := by norm_num
  rw [harg] at hQconc
  linarith

/-! ### Theorem 3.3(iii): Reduction to Chapman–Kolmogorov multiplication on linearity cells -/

/-- **Theorem 3.3(iii):** On a linearity cell where optimal ReLU continuation policies
`π₁ ∈ {0, 1}^{k₁}` and `π₂ ∈ {0, 1}^{k₂}` match the pre-activation signs, two-step ReLU
decimation reduces to linear Chapman–Kolmogorov multiplication with effective weight
`W^pre_eff = W¹ diag(π₂) W²` and post-activation weight `W_eff = diag(π₁) W¹ diag(π₂) W²`. -/
theorem twoStepReLU_chapman_kolmogorov {k1 k2 k3 : ℕ}
    (W1 : Fin k1 → Fin k2 → ℝ) (b1 : Fin k1 → ℝ)
    (W2 : Fin k2 → Fin k3 → ℝ) (b2 : Fin k2 → ℝ)
    (x : Fin k3 → ℝ) (π1 : Fin k1 → ℝ) (π2 : Fin k2 → ℝ)
    (hπ2 : ∀ j : Fin k2,
      max 0 (b2 j + ∑ k : Fin k3, W2 j k * x k) =
        π2 j * (b2 j + ∑ k : Fin k3, W2 j k * x k))
    (hπ1 : ∀ i : Fin k1,
      max 0 (b1 i + ∑ j : Fin k2, W1 i j * max 0 (b2 j + ∑ k : Fin k3, W2 j k * x k)) =
        π1 i * (b1 i + ∑ j : Fin k2, W1 i j * max 0 (b2 j + ∑ k : Fin k3, W2 j k * x k)))
    (i : Fin k1) :
    let Wpre : Fin k1 → Fin k3 → ℝ := fun r k => ∑ j : Fin k2, W1 r j * π2 j * W2 j k
    let Weff : Fin k1 → Fin k3 → ℝ := fun r k => ∑ j : Fin k2, π1 r * W1 r j * π2 j * W2 j k
    (b1 i + ∑ j : Fin k2, W1 i j * max 0 (b2 j + ∑ k : Fin k3, W2 j k * x k) =
      b1 i + (∑ j : Fin k2, W1 i j * π2 j * b2 j) + ∑ k : Fin k3, Wpre i k * x k) ∧
    ((shapleyOp 0 W1 b1 (shapleyOp 0 W2 b2 (x, fun k => -x k))).1 i =
      π1 i * b1 i + (∑ j : Fin k2, π1 i * W1 i j * π2 j * b2 j) +
        ∑ k : Fin k3, Weff i k * x k) := by
  intro Wpre Weff
  have hpre : b1 i + ∑ j : Fin k2, W1 i j * max 0 (b2 j + ∑ k : Fin k3, W2 j k * x k) =
      b1 i + (∑ j : Fin k2, W1 i j * π2 j * b2 j) + ∑ k : Fin k3, Wpre i k * x k := by
    have hsum : ∑ j : Fin k2, W1 i j * max 0 (b2 j + ∑ k : Fin k3, W2 j k * x k) =
        (∑ j : Fin k2, W1 i j * π2 j * b2 j) + ∑ k : Fin k3, Wpre i k * x k := by
      have h1 : ∑ j : Fin k2, W1 i j * max 0 (b2 j + ∑ k : Fin k3, W2 j k * x k) =
          ∑ j : Fin k2, (W1 i j * π2 j * b2 j +
            ∑ k : Fin k3, W1 i j * π2 j * W2 j k * x k) := by
        apply Finset.sum_congr rfl; intro j _
        rw [hπ2 j, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
        congr 1
        · ring
        · apply Finset.sum_congr rfl; intro k _; ring
      rw [h1, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro k _
      dsimp only [Wpre]
      rw [Finset.sum_mul]
    linarith
  have h2_eq : shapleyOp 0 W2 b2 (x, fun k => -x k) =
      (fun j => max 0 (b2 j + ∑ k : Fin k3, W2 j k * x k),
       fun j => -max 0 (b2 j + ∑ k : Fin k3, W2 j k * x k)) := by
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
    · rw [(shapleyOp_antisymm 0 W2 b2 x j).1, phi_zero]
    · rw [(shapleyOp_antisymm 0 W2 b2 x j).2, phi_zero]
  refine ⟨hpre, ?_⟩
  rw [h2_eq, (shapleyOp_antisymm 0 W1 b1 _ i).1, phi_zero, hπ1 i, hpre]
  have hmul_b : π1 i * ∑ j : Fin k2, W1 i j * π2 j * b2 j =
      ∑ j : Fin k2, π1 i * W1 i j * π2 j * b2 j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _; ring
  have hmul_x : π1 i * ∑ k : Fin k3, Wpre i k * x k = ∑ k : Fin k3, Weff i k * x k := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _
    dsimp only [Wpre, Weff]
    rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro j _; ring
  rw [mul_add, mul_add, hmul_b, hmul_x]

/-! ### Theorem 3.4: Two-stage Softplus variational decimation and log-partition form -/

/-- Binary Shannon entropy `h₂(p) = -p log p - (1 - p) log(1 - p)` (with `0 log 0 = 0`
automatically from `Real.log 0 = 0`). -/
noncomputable def binEntropy (p : ℝ) : ℝ :=
  -(p * Real.log p + (1 - p) * Real.log (1 - p))

lemma binEntropy_zero : binEntropy 0 = 0 := by
  simp [binEntropy]

lemma binEntropy_one : binEntropy 1 = 0 := by
  simp [binEntropy]

lemma binEntropy_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ binEntropy p := by
  rcases eq_or_lt_of_le hp0 with rfl | hp0'
  · rw [binEntropy_zero]
  · rcases eq_or_lt_of_le hp1 with rfl | hp1'
    · rw [binEntropy_one]
    · unfold binEntropy
      have h1 : p * Real.log p ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hp0 (Real.log_nonpos hp0 hp1)
      have h2 : (1 - p) * Real.log (1 - p) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) (Real.log_nonpos (by linarith) (by linarith))
      linarith

/-- Nonnegativity of binary KL divergence `D_KL(p ‖ q) ≥ 0`. -/
lemma binary_kl_nonneg {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    0 ≤ p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q)) := by
  have h1 : Real.log (q / p) ≤ q / p - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hq0 hp0)
  have h2 : Real.log ((1 - q) / (1 - p)) ≤ (1 - q) / (1 - p) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))
  have hlog1 : Real.log (p / q) = -Real.log (q / p) := by
    rw [Real.log_div (ne_of_gt hp0) (ne_of_gt hq0),
        Real.log_div (ne_of_gt hq0) (ne_of_gt hp0)]
    ring
  have hlog2 : Real.log ((1 - p) / (1 - q)) = -Real.log ((1 - q) / (1 - p)) := by
    rw [Real.log_div (by linarith) (by linarith),
        Real.log_div (by linarith) (by linarith)]
    ring
  have hm1 : p * Real.log (q / p) ≤ q - p := by
    have := mul_le_mul_of_nonneg_left h1 (le_of_lt hp0)
    have hne : p ≠ 0 := ne_of_gt hp0
    have hr : p * (q / p - 1) = q - p := by field_simp
    linarith
  have hm2 : (1 - p) * Real.log ((1 - q) / (1 - p)) ≤ (1 - q) - (1 - p) := by
    have := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 1 - p)
    have hne : (1 - p) ≠ 0 := by linarith
    have hr : (1 - p) * ((1 - q) / (1 - p) - 1) = (1 - q) - (1 - p) := by field_simp
    linarith
  rw [hlog1, hlog2]
  linarith

lemma binEntropy_le_log_two {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binEntropy p ≤ Real.log 2 := by
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rcases eq_or_lt_of_le hp0 with rfl | hp0'
  · rw [binEntropy_zero]; exact hlog2
  · rcases eq_or_lt_of_le hp1 with rfl | hp1'
    · rw [binEntropy_one]; exact hlog2
    · have hkl := binary_kl_nonneg hp0' hp1' (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)
      have hsub : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      rw [hsub] at hkl
      have h1 : Real.log (p / (1 / 2)) = Real.log p + Real.log 2 := by
        have harg : p / (1 / 2 : ℝ) = p * 2 := by ring
        rw [harg, Real.log_mul (ne_of_gt hp0') (by norm_num)]
      have h2 : Real.log ((1 - p) / (1 / 2)) = Real.log (1 - p) + Real.log 2 := by
        have harg : (1 - p) / (1 / 2 : ℝ) = (1 - p) * 2 := by ring
        rw [harg, Real.log_mul (ne_of_gt (sub_pos.mpr hp1')) (by norm_num)]
      rw [h1, h2] at hkl
      unfold binEntropy
      linarith

/-- Legendre duality of binary Shannon entropy: `p z + τ h₂(p) ≤ φ_τ(z)` for all `p ∈ [0, 1]`. -/
theorem phi_ge_legendre {τ : ℝ} (hτ : 0 < τ) (z : ℝ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p * z + τ * binEntropy p ≤ phi τ z := by
  rcases eq_or_lt_of_le hp0 with rfl | hp0'
  · rw [zero_mul, binEntropy_zero, mul_zero, add_zero]
    exact phi_nonneg (le_of_lt hτ) z
  · rcases eq_or_lt_of_le hp1 with rfl | hp1'
    · rw [one_mul, binEntropy_one, mul_zero, add_zero]
      exact phi_ge_self (le_of_lt hτ) z
    · set q := sigmoid (z / τ)
      have hq0 : 0 < q := sigmoid_pos _
      have hq1 : q < 1 := sigmoid_lt_one _
      have hkl := binary_kl_nonneg hp0' hp1' hq0 hq1
      have h1q : 1 - q = (1 + Real.exp (z / τ))⁻¹ := by
        dsimp only [q]
        rw [one_sub_sigmoid, sigmoid, neg_neg]
      have hq_div : q / (1 - q) = Real.exp (z / τ) := by
        rw [h1q]
        dsimp only [q]
        rw [sigmoid_eq_exp_div]
        have hpos : (1 : ℝ) + Real.exp (z / τ) ≠ 0 := by positivity
        field_simp
      have hz_eq : z = τ * (Real.log q - Real.log (1 - q)) := by
        have hlog : Real.log (q / (1 - q)) = z / τ := by
          rw [hq_div, Real.log_exp]
        rw [Real.log_div (ne_of_gt hq0) (by linarith)] at hlog
        have hτne : τ ≠ 0 := ne_of_gt hτ
        field_simp [hτne] at hlog ⊢
        linarith
      have hphi_eq : phi τ z = -τ * Real.log (1 - q) := by
        rw [phi_pos hτ, h1q, Real.log_inv]
        ring
      have hkl_exp : p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q)) =
          (p * Real.log p + (1 - p) * Real.log (1 - p)) -
          p * (Real.log q - Real.log (1 - q)) - Real.log (1 - q) := by
        rw [Real.log_div (ne_of_gt hp0') (ne_of_gt hq0),
            Real.log_div (by linarith) (by linarith)]
        ring
      rw [hkl_exp] at hkl
      have hmul := mul_nonneg (le_of_lt hτ) hkl
      rw [hphi_eq, hz_eq]
      unfold binEntropy
      linarith

/-- Exact attainment of the Softplus Legendre dual at `p* = σ(z / τ)`. -/
theorem phi_eq_legendre_at_sigmoid {τ : ℝ} (hτ : 0 < τ) (z : ℝ) :
    sigmoid (z / τ) * z + τ * binEntropy (sigmoid (z / τ)) = phi τ z := by
  set q := sigmoid (z / τ)
  have hq0 : 0 < q := sigmoid_pos _
  have hq1 : q < 1 := sigmoid_lt_one _
  have h1q : 1 - q = (1 + Real.exp (z / τ))⁻¹ := by
    dsimp only [q]
    rw [one_sub_sigmoid, sigmoid, neg_neg]
  have hq_div : q / (1 - q) = Real.exp (z / τ) := by
    rw [h1q]
    dsimp only [q]
    rw [sigmoid_eq_exp_div]
    have hpos : (1 : ℝ) + Real.exp (z / τ) ≠ 0 := by positivity
    field_simp
  have hz_eq : z = τ * (Real.log q - Real.log (1 - q)) := by
    have hlog : Real.log (q / (1 - q)) = z / τ := by
      rw [hq_div, Real.log_exp]
    rw [Real.log_div (ne_of_gt hq0) (by linarith)] at hlog
    have hτne : τ ≠ 0 := ne_of_gt hτ
    field_simp [hτne] at hlog ⊢
    linarith
  have hphi_eq : phi τ z = -τ * Real.log (1 - q) := by
    rw [phi_pos hτ, h1q, Real.log_inv]
    ring
  rw [hphi_eq, hz_eq]
  unfold binEntropy
  ring

lemma neg_phi_neg_le_legendre {τ : ℝ} (hτ : 0 < τ) (z : ℝ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    -phi τ (-z) ≤ q * z - τ * binEntropy q := by
  have h := phi_ge_legendre hτ (-z) hq0 hq1
  linarith

lemma neg_phi_neg_eq_legendre_at_sigmoid {τ : ℝ} (hτ : 0 < τ) (z : ℝ) :
    sigmoid (-z / τ) * z - τ * binEntropy (sigmoid (-z / τ)) = -phi τ (-z) := by
  have h := phi_eq_legendre_at_sigmoid hτ (-z)
  linarith

/-- Two-stage Softplus variational objective inside the `max_{p₀} max_p min_q` of Eq. (3.5). -/
noncomputable def softplusTwoStepVarObj {k1 k2 k3 : ℕ} (τ : ℝ)
    (W1 : Fin k1 → Fin k2 → ℝ) (b1 : Fin k1 → ℝ)
    (W2 : Fin k2 → Fin k3 → ℝ) (b2 : Fin k2 → ℝ)
    (V : (Fin k3 → ℝ) × (Fin k3 → ℝ)) (i : Fin k1)
    (p0 : ℝ) (p q : Fin k2 → ℝ) : ℝ :=
  let Q2p : Fin k2 → ℝ := fun j =>
    b2 j + ∑ k : Fin k3, (posPart (W2 j k) * V.1 k + negPart (W2 j k) * V.2 k)
  let Q2m : Fin k2 → ℝ := fun j =>
    -b2 j + ∑ k : Fin k3, (posPart (W2 j k) * V.2 k + negPart (W2 j k) * V.1 k)
  p0 * b1 i
    + p0 * (∑ j ∈ JPlus W1 i, W1 i j * p j * Q2p j)
    + p0 * (∑ j ∈ JMinus W1 i, |W1 i j| * q j * Q2m j)
    + τ * binEntropy p0
    + τ * p0 * ((∑ j ∈ JPlus W1 i, W1 i j * binEntropy (p j))
              - (∑ j ∈ JMinus W1 i, |W1 i j| * binEntropy (q j)))

/-- **Theorem 3.4, Eq. (3.5) — Exact two-stage Softplus variational saddle-point theorem:**
At the explicit optimal policies `p*`, `q*`, `p0* ∈ (0, 1)`, the variational objective
attains `(T^l_τ ∘ T^{l+1}_τ)(V)_{i+}` and satisfies the full saddle-point optimality
inequalities over all `(p₀, p, q) ∈ [0, 1] × [0, 1]^{k₂} × [0, 1]^{k₂}`. -/
theorem softplus_twoStep_variational_saddle {k1 k2 k3 : ℕ} {τ : ℝ} (hτ : 0 < τ)
    (W1 : Fin k1 → Fin k2 → ℝ) (b1 : Fin k1 → ℝ)
    (W2 : Fin k2 → Fin k3 → ℝ) (b2 : Fin k2 → ℝ)
    (V : (Fin k3 → ℝ) × (Fin k3 → ℝ)) (i : Fin k1) :
    let Q2p : Fin k2 → ℝ := fun j =>
      b2 j + ∑ k : Fin k3, (posPart (W2 j k) * V.1 k + negPart (W2 j k) * V.2 k)
    let Q2m : Fin k2 → ℝ := fun j =>
      -b2 j + ∑ k : Fin k3, (posPart (W2 j k) * V.2 k + negPart (W2 j k) * V.1 k)
    let pStar : Fin k2 → ℝ := fun j => sigmoid (Q2p j / τ)
    let qStar : Fin k2 → ℝ := fun j => sigmoid (-Q2m j / τ)
    let Z : ℝ := b1 i + ∑ j : Fin k2,
      (posPart (W1 i j) * phi τ (Q2p j) + negPart (W1 i j) * (-phi τ (-Q2m j)))
    let p0Star : ℝ := sigmoid (Z / τ)
    (0 < p0Star ∧ p0Star < 1) ∧
    (∀ j, 0 < pStar j ∧ pStar j < 1) ∧
    (∀ j, 0 < qStar j ∧ qStar j < 1) ∧
    softplusTwoStepVarObj τ W1 b1 W2 b2 V i p0Star pStar qStar =
      (shapleyOp τ W1 b1 (shapleyOp τ W2 b2 V)).1 i ∧
    (∀ p0 : ℝ, 0 ≤ p0 → p0 ≤ 1 → ∀ p : Fin k2 → ℝ, (∀ j, 0 ≤ p j ∧ p j ≤ 1) →
      softplusTwoStepVarObj τ W1 b1 W2 b2 V i p0 p qStar ≤
        (shapleyOp τ W1 b1 (shapleyOp τ W2 b2 V)).1 i) ∧
    (∀ p0 : ℝ, 0 ≤ p0 → p0 ≤ 1 → ∀ p q : Fin k2 → ℝ, (∀ j, 0 ≤ q j ∧ q j ≤ 1) →
      softplusTwoStepVarObj τ W1 b1 W2 b2 V i p0 p qStar ≤
        softplusTwoStepVarObj τ W1 b1 W2 b2 V i p0 p q) := by
  intro Q2p Q2m pStar qStar Z p0Star
  have hval_eq : (shapleyOp τ W1 b1 (shapleyOp τ W2 b2 V)).1 i = phi τ Z := by
    dsimp only [shapleyOp, Z, Q2p, Q2m]
    congr 2
    apply Finset.sum_congr rfl; intro j _
    congr 2
    have : -(b2 j - ∑ k : Fin k3, (posPart (W2 j k) * V.2 k + negPart (W2 j k) * V.1 k)) =
        -b2 j + ∑ k : Fin k3, (posPart (W2 j k) * V.2 k + negPart (W2 j k) * V.1 k) := by ring
    rw [← this, neg_neg]
  have hZ_split : Z = b1 i + (∑ j ∈ JPlus W1 i, W1 i j * phi τ (Q2p j)) +
      (∑ j ∈ JMinus W1 i, |W1 i j| * (-phi τ (-Q2m j))) := by
    dsimp only [Z]
    rw [Finset.sum_add_distrib]
    have hp : ∑ j : Fin k2, posPart (W1 i j) * phi τ (Q2p j) =
        ∑ j ∈ JPlus W1 i, W1 i j * phi τ (Q2p j) := by
      rw [JPlus, Finset.sum_filter]
      apply Finset.sum_congr rfl; intro j _
      split_ifs with hj
      · rw [posPart_of_nonneg (le_of_lt hj)]
      · rw [posPart_of_nonpos (not_lt.mp hj), zero_mul]
    have hm : ∑ j : Fin k2, negPart (W1 i j) * (-phi τ (-Q2m j)) =
        ∑ j ∈ JMinus W1 i, |W1 i j| * (-phi τ (-Q2m j)) := by
      rw [JMinus, Finset.sum_filter]
      apply Finset.sum_congr rfl; intro j _
      split_ifs with hj
      · rw [negPart_of_nonpos (le_of_lt hj), abs_of_neg hj]
      · rw [negPart_of_nonneg (not_lt.mp hj), zero_mul]
    rw [hp, hm]; ring
  have hobj_rewrite : ∀ p0 p q,
      softplusTwoStepVarObj τ W1 b1 W2 b2 V i p0 p q =
        p0 * (b1 i + (∑ j ∈ JPlus W1 i, W1 i j * (p j * Q2p j + τ * binEntropy (p j))) +
                     (∑ j ∈ JMinus W1 i, |W1 i j| * (q j * Q2m j - τ * binEntropy (q j)))) +
        τ * binEntropy p0 := by
    intro p0 p q
    dsimp only [softplusTwoStepVarObj, Q2p, Q2m]
    have h1 : ∑ j ∈ JPlus W1 i, W1 i j * (p j * Q2p j + τ * binEntropy (p j)) =
        (∑ j ∈ JPlus W1 i, W1 i j * p j * Q2p j) +
        τ * (∑ j ∈ JPlus W1 i, W1 i j * binEntropy (p j)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _; ring
    have h2 : ∑ j ∈ JMinus W1 i, |W1 i j| * (q j * Q2m j - τ * binEntropy (q j)) =
        (∑ j ∈ JMinus W1 i, |W1 i j| * q j * Q2m j) -
        τ * (∑ j ∈ JMinus W1 i, |W1 i j| * binEntropy (q j)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro j _; ring
    rw [h1, h2]; ring
  have hqStar_eq : ∑ j ∈ JMinus W1 i, |W1 i j| * (qStar j * Q2m j - τ * binEntropy (qStar j)) =
      ∑ j ∈ JMinus W1 i, |W1 i j| * (-phi τ (-Q2m j)) := by
    apply Finset.sum_congr rfl; intro j _
    rw [neg_phi_neg_eq_legendre_at_sigmoid hτ (Q2m j)]
  have hpStar_eq : ∑ j ∈ JPlus W1 i, W1 i j * (pStar j * Q2p j + τ * binEntropy (pStar j)) =
      ∑ j ∈ JPlus W1 i, W1 i j * phi τ (Q2p j) := by
    apply Finset.sum_congr rfl; intro j _
    rw [phi_eq_legendre_at_sigmoid hτ (Q2p j)]
  refine ⟨⟨sigmoid_pos _, sigmoid_lt_one _⟩,
          fun j => ⟨sigmoid_pos _, sigmoid_lt_one _⟩,
          fun j => ⟨sigmoid_pos _, sigmoid_lt_one _⟩, ?_, ?_, ?_⟩
  · rw [hobj_rewrite, hpStar_eq, hqStar_eq, ← hZ_split, hval_eq]
    exact phi_eq_legendre_at_sigmoid hτ Z
  · intro p0 hp00 hp01 p hp
    rw [hobj_rewrite, hqStar_eq, hval_eq]
    have hsum_le : ∑ j ∈ JPlus W1 i, W1 i j * (p j * Q2p j + τ * binEntropy (p j)) ≤
        ∑ j ∈ JPlus W1 i, W1 i j * phi τ (Q2p j) := by
      apply Finset.sum_le_sum; intro j hj
      have hjpos : 0 ≤ W1 i j := le_of_lt (Finset.mem_filter.mp hj).2
      exact mul_le_mul_of_nonneg_left (phi_ge_legendre hτ (Q2p j) (hp j).1 (hp j).2) hjpos
    have hinner_le :
        b1 i + (∑ j ∈ JPlus W1 i, W1 i j * (p j * Q2p j + τ * binEntropy (p j))) +
          (∑ j ∈ JMinus W1 i, |W1 i j| * (-phi τ (-Q2m j))) ≤ Z := by
      rw [hZ_split]; linarith
    calc p0 * (b1 i + (∑ j ∈ JPlus W1 i, W1 i j * (p j * Q2p j + τ * binEntropy (p j))) +
            (∑ j ∈ JMinus W1 i, |W1 i j| * (-phi τ (-Q2m j)))) + τ * binEntropy p0
        ≤ p0 * Z + τ * binEntropy p0 := by
          linarith [mul_le_mul_of_nonneg_left hinner_le hp00]
      _ ≤ phi τ Z := phi_ge_legendre hτ Z hp00 hp01
  · intro p0 hp00 _ p q hq
    rw [hobj_rewrite, hobj_rewrite, hqStar_eq]
    have hsum_le : ∑ j ∈ JMinus W1 i, |W1 i j| * (-phi τ (-Q2m j)) ≤
        ∑ j ∈ JMinus W1 i, |W1 i j| * (q j * Q2m j - τ * binEntropy (q j)) := by
      apply Finset.sum_le_sum; intro j _
      exact mul_le_mul_of_nonneg_left
        (neg_phi_neg_le_legendre hτ (Q2m j) (hq j).1 (hq j).2) (abs_nonneg _)
    have hinner_le :
        b1 i + (∑ j ∈ JPlus W1 i, W1 i j * (p j * Q2p j + τ * binEntropy (p j))) +
          (∑ j ∈ JMinus W1 i, |W1 i j| * (-phi τ (-Q2m j))) ≤
        b1 i + (∑ j ∈ JPlus W1 i, W1 i j * (p j * Q2p j + τ * binEntropy (p j))) +
          (∑ j ∈ JMinus W1 i, |W1 i j| * (q j * Q2m j - τ * binEntropy (q j))) := by
      linarith
    linarith [mul_le_mul_of_nonneg_left hinner_le hp00]

/-- **Theorem 3.4, Eq. (3.6) — Exact two-stage Softplus log-partition product identity:**
`(T^l_τ ∘ T^{l+1}_τ)(V)_{i+} = τ log(1 + e^{b^l_i / τ} ∏_j (1 + e^{Q^{l+1}_{j,+,eff}/τ})^{W^l_{i,j}})`. -/
theorem softplus_twoStep_log_partition {k1 k2 k3 : ℕ} {τ : ℝ} (hτ : 0 < τ)
    (W1 : Fin k1 → Fin k2 → ℝ) (b1 : Fin k1 → ℝ)
    (W2 : Fin k2 → Fin k3 → ℝ) (b2 : Fin k2 → ℝ)
    (V : (Fin k3 → ℝ) × (Fin k3 → ℝ)) (i : Fin k1) :
    let Q2p : Fin k2 → ℝ := fun j =>
      b2 j + ∑ k : Fin k3, (posPart (W2 j k) * V.1 k + negPart (W2 j k) * V.2 k)
    let Q2m : Fin k2 → ℝ := fun j =>
      -b2 j + ∑ k : Fin k3, (posPart (W2 j k) * V.2 k + negPart (W2 j k) * V.1 k)
    let Q2Eff : Fin k2 → ℝ := fun j => if 0 < W1 i j then Q2p j else -Q2m j
    (shapleyOp τ W1 b1 (shapleyOp τ W2 b2 V)).1 i =
      τ * Real.log (1 + Real.exp (b1 i / τ) *
        ∏ j : Fin k2, (1 + Real.exp (Q2Eff j / τ)) ^ (W1 i j)) := by
  intro Q2p Q2m Q2Eff
  dsimp only [shapleyOp]
  rw [phi_pos hτ]
  congr 2
  have hτne : τ ≠ 0 := ne_of_gt hτ
  have hterm : ∀ j : Fin k2,
      (posPart (W1 i j) * phi τ (Q2p j) +
       negPart (W1 i j) * (-phi τ (b2 j - ∑ k : Fin k3, (posPart (W2 j k) * V.2 k + negPart (W2 j k) * V.1 k)))) / τ =
      Real.log (1 + Real.exp (Q2Eff j / τ)) * W1 i j := by
    intro j
    have hQm_eq : b2 j - ∑ k : Fin k3, (posPart (W2 j k) * V.2 k + negPart (W2 j k) * V.1 k) = -Q2m j := by
      dsimp only [Q2m]; ring
    rw [hQm_eq, phi_pos hτ, phi_pos hτ]
    by_cases hw : 0 < W1 i j
    · dsimp only [Q2Eff]
      rw [if_pos hw, posPart_of_nonneg (le_of_lt hw), negPart_of_nonneg (le_of_lt hw)]
      field_simp
      ring
    · rcases eq_or_lt_of_le (not_lt.mp hw) with h0 | hlt
      · rw [h0, posPart_of_nonneg (le_refl 0), negPart_of_nonneg (le_refl 0)]
        simp
      · dsimp only [Q2Eff]
        rw [if_neg hw, posPart_of_nonpos (le_of_lt hlt), negPart_of_nonpos (le_of_lt hlt)]
        field_simp
        ring
  have harg : (b1 i + ∑ j : Fin k2,
      (posPart (W1 i j) * phi τ (Q2p j) +
       negPart (W1 i j) * (-phi τ (b2 j - ∑ k : Fin k3, (posPart (W2 j k) * V.2 k + negPart (W2 j k) * V.1 k))))) / τ =
      b1 i / τ + ∑ j : Fin k2, Real.log (1 + Real.exp (Q2Eff j / τ)) * W1 i j := by
    rw [add_div]
    congr 1
    rw [div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [← div_eq_mul_inv]
    exact hterm j
  rw [harg, Real.exp_add, Real.exp_sum]
  congr 2
  apply Finset.prod_congr rfl
  intro j _
  exact (Real.rpow_def_of_pos (by positivity : 0 < 1 + Real.exp (Q2Eff j / τ)) (W1 i j)).symm

end RGShapleyBellman
