import RGShapleyBellman.Basic
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# `ℤ₂` Sector Decomposition, Mean-Field Stability, and Transverse Blowup

Formalizes Section 2 of *Renormalization Group and Mean-Field Scaling for the ReLU
and Softplus Shapley–Bellman Equations*:
- Proposition 2.1 (`prop:z2-decomp`): exact `(m, s)` midpoint–radius coordinates,
  invariance of the physical slice `{s = 0}` and nonnegative cone `{s ≥ 0}`,
  block-diagonal Fréchet derivative / Jacobians at physical points (Eq. (2.3)),
  and multi-layer single-run interval duality (Eq. (2.4)).
- Theorem 2.2 (`thm:mf-limit`), deterministic core: `O(1)` row discounts under
  `1/N` mean-field scaling, single-stage 1-Lipschitz error propagation, and
  multi-stage unrolling to Eq. (2.6).
- Theorem 2.3 (`thm:z2-anomaly`), deterministic core: symmetric square identity,
  exact ReLU saturation `δ ≥ |u| ⟹ m = s = (u + δ)/2` (Eq. (2.9)), persistence
  `m^l = s^l = (W^l)⁺ s^{l+1}`, Remark 2.4 (`V_+ = 2s, V_- = 0`), and the
  exponential-in-depth transverse radius lower bound (Eq. (2.8)).
-/

namespace RGShapleyBellman

open scoped BigOperators

/-! ### Proposition 2.1: `ℤ₂` player-swap involution and `(m, s)` coordinates -/

/-- Player-swap involution `J_k(V_+, V_-) = (V_-, V_+)`. -/
def playerSwap {k : ℕ} (V : (Fin k → ℝ) × (Fin k → ℝ)) : (Fin k → ℝ) × (Fin k → ℝ) :=
  (V.2, V.1)

lemma playerSwap_involution {k : ℕ} (V : (Fin k → ℝ) × (Fin k → ℝ)) :
    playerSwap (playerSwap V) = V := rfl

/-- Linear change of coordinates from `(V_+, V_-)` to midpoint–radius `(m, s)` (Eq. (2.1)). -/
noncomputable def toMS {k : ℕ} (V : (Fin k → ℝ) × (Fin k → ℝ)) : (Fin k → ℝ) × (Fin k → ℝ) :=
  (fun j => (V.1 j - V.2 j) / 2, fun j => (V.1 j + V.2 j) / 2)

/-- Inverse coordinate map `(m, s) ↦ (m + s, -m + s)` (Eq. (2.1)). -/
def ofMS {k : ℕ} (ms : (Fin k → ℝ) × (Fin k → ℝ)) : (Fin k → ℝ) × (Fin k → ℝ) :=
  (fun j => ms.1 j + ms.2 j, fun j => -ms.1 j + ms.2 j)

lemma toMS_ofMS {k : ℕ} (ms : (Fin k → ℝ) × (Fin k → ℝ)) : toMS (ofMS ms) = ms := by
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
  · dsimp only [toMS, ofMS]; ring
  · dsimp only [toMS, ofMS]; ring

lemma ofMS_toMS {k : ℕ} (V : (Fin k → ℝ) × (Fin k → ℝ)) : ofMS (toMS V) = V := by
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
  · dsimp only [toMS, ofMS]; ring
  · dsimp only [toMS, ofMS]; ring

lemma playerSwap_antisymm_eigenspace {k : ℕ} (m : Fin k → ℝ) :
    playerSwap (ofMS (m, fun _ => 0)) = (fun j => -(ofMS (m, fun _ => 0)).1 j,
      fun j => -(ofMS (m, fun _ => 0)).2 j) := by
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
  · dsimp only [playerSwap, ofMS]; ring
  · dsimp only [playerSwap, ofMS]; ring

lemma playerSwap_symm_eigenspace {k : ℕ} (s : Fin k → ℝ) :
    playerSwap (ofMS (fun _ => 0, s)) = ofMS (fun _ => 0, s) := by
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
  · dsimp only [playerSwap, ofMS]; ring
  · dsimp only [playerSwap, ofMS]; ring

/-- Single-stage Shapley–Bellman operator in `(m, s)` coordinates (Eq. (2.2)). -/
noncomputable def msOp {kOut kIn : ℕ} (τ : ℝ)
    (W : Fin kOut → Fin kIn → ℝ) (b : Fin kOut → ℝ)
    (ms : (Fin kIn → ℝ) × (Fin kIn → ℝ)) : (Fin kOut → ℝ) × (Fin kOut → ℝ) :=
  let u : Fin kOut → ℝ := fun i => (∑ j : Fin kIn, W i j * ms.1 j) + b i
  let δ : Fin kOut → ℝ := fun i => ∑ j : Fin kIn, |W i j| * ms.2 j
  (fun i => (phi τ (u i + δ i) + phi τ (u i - δ i)) / 2,
   fun i => (phi τ (u i + δ i) - phi τ (u i - δ i)) / 2)

/-- **Proposition 2.1 (`prop:z2-decomp`), core identity (Eq. (2.2)):**
In `(m, s)` coordinates, `T^l_τ` reduces identically to `msOp`. -/
theorem toMS_shapleyOp {kOut kIn : ℕ} (τ : ℝ)
    (W : Fin kOut → Fin kIn → ℝ) (b : Fin kOut → ℝ)
    (V : (Fin kIn → ℝ) × (Fin kIn → ℝ)) :
    toMS (shapleyOp τ W b V) = msOp τ W b (toMS V) := by
  have hplus : ∀ i : Fin kOut,
      b i + ∑ j : Fin kIn, (posPart (W i j) * V.1 j + negPart (W i j) * V.2 j) =
      ((∑ j : Fin kIn, W i j * (toMS V).1 j) + b i) +
      (∑ j : Fin kIn, |W i j| * (toMS V).2 j) := by
    intro i
    have hsum : ∑ j : Fin kIn, (posPart (W i j) * V.1 j + negPart (W i j) * V.2 j) =
        (∑ j : Fin kIn, W i j * (toMS V).1 j) + (∑ j : Fin kIn, |W i j| * (toMS V).2 j) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [toMS]
      rw [posPart_eq_half_add_abs, negPart_eq_half_sub_abs]
      ring
    linarith
  have hminus : ∀ i : Fin kOut,
      b i - ∑ j : Fin kIn, (posPart (W i j) * V.2 j + negPart (W i j) * V.1 j) =
      ((∑ j : Fin kIn, W i j * (toMS V).1 j) + b i) -
      (∑ j : Fin kIn, |W i j| * (toMS V).2 j) := by
    intro i
    have hsum : ∑ j : Fin kIn, (posPart (W i j) * V.2 j + negPart (W i j) * V.1 j) =
        -(∑ j : Fin kIn, W i j * (toMS V).1 j) + (∑ j : Fin kIn, |W i j| * (toMS V).2 j) := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [toMS]
      rw [posPart_eq_half_add_abs, negPart_eq_half_sub_abs]
      ring
    linarith
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · change ((shapleyOp τ W b V).1 i - (shapleyOp τ W b V).2 i) / 2 = (msOp τ W b (toMS V)).1 i
    dsimp only [shapleyOp, msOp]
    rw [hplus i, hminus i]
    ring
  · change ((shapleyOp τ W b V).1 i + (shapleyOp τ W b V).2 i) / 2 = (msOp τ W b (toMS V)).2 i
    dsimp only [shapleyOp, msOp]
    rw [hplus i, hminus i]
    ring

lemma shapleyOp_ofMS {kOut kIn : ℕ} (τ : ℝ)
    (W : Fin kOut → Fin kIn → ℝ) (b : Fin kOut → ℝ)
    (ms : (Fin kIn → ℝ) × (Fin kIn → ℝ)) :
    shapleyOp τ W b (ofMS ms) = ofMS (msOp τ W b ms) := by
  rw [← ofMS_toMS (shapleyOp τ W b (ofMS ms)), toMS_shapleyOp, toMS_ofMS]

/-- **Proposition 2.1(i):** Positive invariance of the physical subspace `{s = 0}`
and the nonnegative radius cone `{s ≥ 0}`. -/
theorem msOp_physical {kOut kIn : ℕ} (τ : ℝ)
    (W : Fin kOut → Fin kIn → ℝ) (b : Fin kOut → ℝ) (m : Fin kIn → ℝ) :
    msOp τ W b (m, fun _ => 0) =
      (fun i => phi τ ((∑ j : Fin kIn, W i j * m j) + b i), fun _ => 0) := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · dsimp only [msOp]
    have hδ : ∑ j : Fin kIn, |W i j| * (0 : ℝ) = 0 := by simp
    rw [hδ, add_zero, sub_zero]
    ring
  · dsimp only [msOp]
    have hδ : ∑ j : Fin kIn, |W i j| * (0 : ℝ) = 0 := by simp
    rw [hδ, add_zero, sub_zero]
    ring

theorem msOp_nonneg_cone {kOut kIn : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (W : Fin kOut → Fin kIn → ℝ) (b : Fin kOut → ℝ)
    (m s : Fin kIn → ℝ) (hs : ∀ j, 0 ≤ s j) (i : Fin kOut) :
    0 ≤ (msOp τ W b (m, s)).2 i := by
  dsimp only [msOp]
  have hδ : 0 ≤ ∑ j : Fin kIn, |W i j| * s j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (hs j)
  have hle : ((∑ j : Fin kIn, W i j * m j) + b i) - (∑ j : Fin kIn, |W i j| * s j) ≤
      ((∑ j : Fin kIn, W i j * m j) + b i) + (∑ j : Fin kIn, |W i j| * s j) := by
    linarith
  have hphi := phi_mono hτ hle
  linarith

/-! ### Proposition 2.1(ii): Block-diagonal Fréchet derivative at physical points `(m, 0)` -/

/-- The midpoint continuous linear map `(dm, ds) ↦ ∑_j W_{i,j} dm_j`. -/
def midpointCLM {kOut kIn : ℕ} (W : Fin kOut → Fin kIn → ℝ) (i : Fin kOut) :
    ((Fin kIn → ℝ) × (Fin kIn → ℝ)) →L[ℝ] ℝ :=
  ∑ j : Fin kIn, W i j •
    (((ContinuousLinearMap.proj j : (Fin kIn → ℝ) →L[ℝ] ℝ)).comp
      (ContinuousLinearMap.fst ℝ (Fin kIn → ℝ) (Fin kIn → ℝ)))

lemma midpointCLM_apply {kOut kIn : ℕ} (W : Fin kOut → Fin kIn → ℝ) (i : Fin kOut)
    (ms : (Fin kIn → ℝ) × (Fin kIn → ℝ)) :
    midpointCLM W i ms = ∑ j : Fin kIn, W i j * ms.1 j := by
  simp [midpointCLM]

/-- The radius continuous linear map `(dm, ds) ↦ ∑_j |W_{i,j}| ds_j`. -/
def radiusCLM {kOut kIn : ℕ} (W : Fin kOut → Fin kIn → ℝ) (i : Fin kOut) :
    ((Fin kIn → ℝ) × (Fin kIn → ℝ)) →L[ℝ] ℝ :=
  ∑ j : Fin kIn, |W i j| •
    (((ContinuousLinearMap.proj j : (Fin kIn → ℝ) →L[ℝ] ℝ)).comp
      (ContinuousLinearMap.snd ℝ (Fin kIn → ℝ) (Fin kIn → ℝ)))

lemma radiusCLM_apply {kOut kIn : ℕ} (W : Fin kOut → Fin kIn → ℝ) (i : Fin kOut)
    (ms : (Fin kIn → ℝ) × (Fin kIn → ℝ)) :
    radiusCLM W i ms = ∑ j : Fin kIn, |W i j| * ms.2 j := by
  simp [radiusCLM]

/-- The block-diagonal Jacobian `(dm, ds) ↦ (diag(π) W dm, diag(π) |W| ds)` (Eq. (2.3)). -/
def blockDiagJacobianCLM {kOut kIn : ℕ} (W : Fin kOut → Fin kIn → ℝ) (π : Fin kOut → ℝ) :
    ((Fin kIn → ℝ) × (Fin kIn → ℝ)) →L[ℝ] ((Fin kOut → ℝ) × (Fin kOut → ℝ)) :=
  (ContinuousLinearMap.pi fun i => π i • midpointCLM W i).prod
    (ContinuousLinearMap.pi fun i => π i • radiusCLM W i)

@[simp]
lemma blockDiagJacobianCLM_apply {kOut kIn : ℕ} (W : Fin kOut → Fin kIn → ℝ)
    (π : Fin kOut → ℝ) (dms : (Fin kIn → ℝ) × (Fin kIn → ℝ)) :
    blockDiagJacobianCLM W π dms =
      (fun i => π i * ∑ j : Fin kIn, W i j * dms.1 j,
       fun i => π i * ∑ j : Fin kIn, |W i j| * dms.2 j) := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · simp [blockDiagJacobianCLM, midpointCLM_apply]
  · simp [blockDiagJacobianCLM, radiusCLM_apply]

/-- **Proposition 2.1(ii), coordinate-wise and full Fréchet derivative (Eq. (2.3)):**
Whenever `φ_τ` has derivative `π i` at `u_i = (W m + b)_i` for every `i` (which holds
unconditionally for `τ > 0` with `π i = σ(u_i / τ)` and for `τ = 0` whenever `u_i ≠ 0`),
the Fréchet derivative of `msOp τ W b` at `(m, 0)` is block-diagonal:
`∂m^l / ∂m^{l+1} = diag(π) W`, `∂m^l / ∂s^{l+1} = 0`, `∂s^l / ∂m^{l+1} = 0`,
`∂s^l / ∂s^{l+1} = diag(π) |W|`. -/
theorem msOp_hasFDerivAt_physical {kOut kIn : ℕ} (τ : ℝ)
    (W : Fin kOut → Fin kIn → ℝ) (b : Fin kOut → ℝ)
    (m : Fin kIn → ℝ) (π : Fin kOut → ℝ)
    (hφ : ∀ i : Fin kOut, HasDerivAt (phi τ) (π i) ((∑ j : Fin kIn, W i j * m j) + b i)) :
    HasFDerivAt (msOp τ W b) (blockDiagJacobianCLM W π) (m, fun _ => 0) := by
  let p0 : (Fin kIn → ℝ) × (Fin kIn → ℝ) := (m, fun _ => 0)
  have hm_coord : ∀ i : Fin kOut,
      HasFDerivAt (fun ms => (msOp τ W b ms).1 i) (π i • midpointCLM W i) p0 := by
    intro i
    let Lu := midpointCLM W i
    let Lδ := radiusCLM W i
    have hLu : ∀ ms, Lu ms = ∑ j : Fin kIn, W i j * ms.1 j := midpointCLM_apply W i
    have hLδ : ∀ ms, Lδ ms = ∑ j : Fin kIn, |W i j| * ms.2 j := radiusCLM_apply W i
    have hδ0 : Lδ p0 = 0 := by
      rw [hLδ]; simp [p0]
    have hplus_val : (Lu p0 + b i) + Lδ p0 = (∑ j : Fin kIn, W i j * m j) + b i := by
      rw [hLu, hδ0, add_zero]
    have hminus_val : (Lu p0 + b i) - Lδ p0 = (∑ j : Fin kIn, W i j * m j) + b i := by
      rw [hLu, hδ0, sub_zero]
    have hplus_arg : HasFDerivAt (fun ms => (Lu ms + b i) + Lδ ms) (Lu + Lδ) p0 :=
      (Lu.hasFDerivAt.add_const (b i)).add Lδ.hasFDerivAt
    have hminus_arg : HasFDerivAt (fun ms => (Lu ms + b i) - Lδ ms) (Lu - Lδ) p0 :=
      (Lu.hasFDerivAt.add_const (b i)).sub Lδ.hasFDerivAt
    have hφp : HasFDerivAt (phi τ)
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (π i)) ((Lu p0 + b i) + Lδ p0) := by
      rw [hplus_val]; exact (hφ i).hasFDerivAt
    have hφm : HasFDerivAt (phi τ)
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (π i)) ((Lu p0 + b i) - Lδ p0) := by
      rw [hminus_val]; exact (hφ i).hasFDerivAt
    have h1 := hφp.comp p0 hplus_arg
    have h2 := hφm.comp p0 hminus_arg
    have hsum := (h1.add h2).const_smul ((2 : ℝ)⁻¹)
    have hfun : (fun ms => (msOp τ W b ms).1 i) =
        (2 : ℝ)⁻¹ • ((phi τ ∘ fun ms => (Lu ms + b i) + Lδ ms) +
          (phi τ ∘ fun ms => (Lu ms + b i) - Lδ ms)) := by
      funext ms
      dsimp only [msOp, Pi.smul_apply, Pi.add_apply, Function.comp_apply]
      rw [hLu, hLδ, smul_eq_mul, div_eq_inv_mul]
    have hderiv : (2 : ℝ)⁻¹ •
        ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (π i)).comp (Lu + Lδ) +
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (π i)).comp (Lu - Lδ)) =
        π i • midpointCLM W i := by
      refine ContinuousLinearMap.ext fun dms => ?_
      simp only [smul_apply, add_apply, sub_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul]
      rw [hLu, hLδ]
      ring
    rw [hfun, ← hderiv]
    exact hsum
  have hs_coord : ∀ i : Fin kOut,
      HasFDerivAt (fun ms => (msOp τ W b ms).2 i) (π i • radiusCLM W i) p0 := by
    intro i
    let Lu := midpointCLM W i
    let Lδ := radiusCLM W i
    have hLu : ∀ ms, Lu ms = ∑ j : Fin kIn, W i j * ms.1 j := midpointCLM_apply W i
    have hLδ : ∀ ms, Lδ ms = ∑ j : Fin kIn, |W i j| * ms.2 j := radiusCLM_apply W i
    have hδ0 : Lδ p0 = 0 := by
      rw [hLδ]; simp [p0]
    have hplus_val : (Lu p0 + b i) + Lδ p0 = (∑ j : Fin kIn, W i j * m j) + b i := by
      rw [hLu, hδ0, add_zero]
    have hminus_val : (Lu p0 + b i) - Lδ p0 = (∑ j : Fin kIn, W i j * m j) + b i := by
      rw [hLu, hδ0, sub_zero]
    have hplus_arg : HasFDerivAt (fun ms => (Lu ms + b i) + Lδ ms) (Lu + Lδ) p0 :=
      (Lu.hasFDerivAt.add_const (b i)).add Lδ.hasFDerivAt
    have hminus_arg : HasFDerivAt (fun ms => (Lu ms + b i) - Lδ ms) (Lu - Lδ) p0 :=
      (Lu.hasFDerivAt.add_const (b i)).sub Lδ.hasFDerivAt
    have hφp : HasFDerivAt (phi τ)
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (π i)) ((Lu p0 + b i) + Lδ p0) := by
      rw [hplus_val]; exact (hφ i).hasFDerivAt
    have hφm : HasFDerivAt (phi τ)
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (π i)) ((Lu p0 + b i) - Lδ p0) := by
      rw [hminus_val]; exact (hφ i).hasFDerivAt
    have h1 := hφp.comp p0 hplus_arg
    have h2 := hφm.comp p0 hminus_arg
    have hdiff := (h1.sub h2).const_smul ((2 : ℝ)⁻¹)
    have hfun : (fun ms => (msOp τ W b ms).2 i) =
        (2 : ℝ)⁻¹ • ((phi τ ∘ fun ms => (Lu ms + b i) + Lδ ms) -
          (phi τ ∘ fun ms => (Lu ms + b i) - Lδ ms)) := by
      funext ms
      dsimp only [msOp, Pi.smul_apply, Pi.sub_apply, Function.comp_apply]
      rw [hLu, hLδ, smul_eq_mul, div_eq_inv_mul]
    have hderiv : (2 : ℝ)⁻¹ •
        ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (π i)).comp (Lu + Lδ) -
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (π i)).comp (Lu - Lδ)) =
        π i • radiusCLM W i := by
      refine ContinuousLinearMap.ext fun dms => ?_
      simp only [smul_apply, add_apply, sub_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul]
      rw [hLu, hLδ]
      ring
    rw [hfun, ← hderiv]
    exact hdiff
  have hm_all : HasFDerivAt (fun ms => (msOp τ W b ms).1)
      (ContinuousLinearMap.pi fun i => π i • midpointCLM W i) p0 :=
    hasFDerivAt_pi.mpr hm_coord
  have hs_all : HasFDerivAt (fun ms => (msOp τ W b ms).2)
      (ContinuousLinearMap.pi fun i => π i • radiusCLM W i) p0 :=
    hasFDerivAt_pi.mpr hs_coord
  exact hm_all.prodMk hs_all

/-- Specialization of Proposition 2.1(ii) to Softplus (`τ > 0`), where
`π^{l,*}_τ(i+) = σ((W m + b)_i / τ)`. -/
theorem msOp_hasFDerivAt_physical_softplus {kOut kIn : ℕ} {τ : ℝ} (hτ : 0 < τ)
    (W : Fin kOut → Fin kIn → ℝ) (b : Fin kOut → ℝ) (m : Fin kIn → ℝ) :
    HasFDerivAt (msOp τ W b)
      (blockDiagJacobianCLM W (fun i => sigmoid (((∑ j : Fin kIn, W i j * m j) + b i) / τ)))
      (m, fun _ => 0) :=
  msOp_hasFDerivAt_physical τ W b m _ fun _ => hasDerivAt_phi hτ _

/-- Specialization of Proposition 2.1(ii) to ReLU (`τ = 0`) off the kink hyperplanes
`(W m + b)_i ≠ 0`. -/
theorem msOp_hasFDerivAt_physical_relu {kOut kIn : ℕ}
    (W : Fin kOut → Fin kIn → ℝ) (b : Fin kOut → ℝ) (m : Fin kIn → ℝ)
    (hnonzero : ∀ i : Fin kOut, (∑ j : Fin kIn, W i j * m j) + b i ≠ 0) :
    HasFDerivAt (msOp 0 W b)
      (blockDiagJacobianCLM W
        (fun i => if 0 < (∑ j : Fin kIn, W i j * m j) + b i then 1 else 0))
      (m, fun _ => 0) := by
  apply msOp_hasFDerivAt_physical 0 W b m
  intro i
  rcases lt_or_gt_of_ne (hnonzero i) with hlt | hgt
  · rw [if_neg (not_lt.mpr (le_of_lt hlt))]
    exact hasDerivAt_phi_zero_of_neg hlt
  · rw [if_pos hgt]
    exact hasDerivAt_phi_zero_of_pos hgt

/-! ### Proposition 2.1(iii): Multi-layer single-run interval duality -/

/-- Multi-layer backward recursion in `(m, s)` coordinates. -/
noncomputable def evalMS (τ : ℝ) :
    {kOut kIn : ℕ} → LayerNet kOut kIn →
    (Fin kIn → ℝ) × (Fin kIn → ℝ) → (Fin kOut → ℝ) × (Fin kOut → ℝ)
  | _, _, .id _, ms => ms
  | _, _, .cons W b rest, ms => msOp τ W b (evalMS τ rest ms)

theorem toMS_evalShapley {kOut kIn : ℕ} (τ : ℝ) (net : LayerNet kOut kIn)
    (V : (Fin kIn → ℝ) × (Fin kIn → ℝ)) :
    toMS (evalShapley τ net V) = evalMS τ net (toMS V) := by
  induction net with
  | id _ => rfl
  | cons W b rest ih =>
    dsimp only [evalShapley, evalMS]
    rw [toMS_shapleyOp, ih]

theorem evalShapley_ofMS {kOut kIn : ℕ} (τ : ℝ) (net : LayerNet kOut kIn)
    (ms : (Fin kIn → ℝ) × (Fin kIn → ℝ)) :
    evalShapley τ net (ofMS ms) = ofMS (evalMS τ net ms) := by
  rw [← ofMS_toMS (evalShapley τ net (ofMS ms)), toMS_evalShapley, toMS_ofMS]

lemma msOp_neg_s {kOut kIn : ℕ} (τ : ℝ)
    (W : Fin kOut → Fin kIn → ℝ) (b : Fin kOut → ℝ) (m s : Fin kIn → ℝ) :
    msOp τ W b (m, fun j => -s j) =
      ((msOp τ W b (m, s)).1, fun i => -(msOp τ W b (m, s)).2 i) := by
  have hδ : ∀ i : Fin kOut,
      ∑ j : Fin kIn, |W i j| * (-s j) = -(∑ j : Fin kIn, |W i j| * s j) := by
    intro i
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _; ring
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · dsimp only [msOp]
    rw [hδ i]
    have h1 : ((∑ j : Fin kIn, W i j * m j) + b i) + -(∑ j : Fin kIn, |W i j| * s j) =
        ((∑ j : Fin kIn, W i j * m j) + b i) - (∑ j : Fin kIn, |W i j| * s j) := by ring
    have h2 : ((∑ j : Fin kIn, W i j * m j) + b i) - -(∑ j : Fin kIn, |W i j| * s j) =
        ((∑ j : Fin kIn, W i j * m j) + b i) + (∑ j : Fin kIn, |W i j| * s j) := by ring
    rw [h1, h2]; ring
  · dsimp only [msOp]
    rw [hδ i]
    have h1 : ((∑ j : Fin kIn, W i j * m j) + b i) + -(∑ j : Fin kIn, |W i j| * s j) =
        ((∑ j : Fin kIn, W i j * m j) + b i) - (∑ j : Fin kIn, |W i j| * s j) := by ring
    have h2 : ((∑ j : Fin kIn, W i j * m j) + b i) - -(∑ j : Fin kIn, |W i j| * s j) =
        ((∑ j : Fin kIn, W i j * m j) + b i) + (∑ j : Fin kIn, |W i j| * s j) := by ring
    rw [h1, h2]; ring

/-- Evenness of `m^l` and oddness of `s^l` under negating the input radius `s^L`. -/
theorem evalMS_neg_s {kOut kIn : ℕ} (τ : ℝ) (net : LayerNet kOut kIn)
    (m s : Fin kIn → ℝ) :
    evalMS τ net (m, fun j => -s j) =
      ((evalMS τ net (m, s)).1, fun i => -(evalMS τ net (m, s)).2 i) := by
  induction net with
  | id _ => rfl
  | cons W b rest ih =>
    dsimp only [evalMS]
    rw [ih, msOp_neg_s]

/-- **Proposition 2.1(iii), Single-run interval duality (Eq. (2.4)):**
A single evaluation of the lifted game from `(xHi, -xLo)` yields both the upper and lower
monotone interval bounds of Gaubert–Vlassopoulos Proposition 6 via `m^l ± s^l`. -/
theorem single_run_interval_duality {kOut kIn : ℕ} (τ : ℝ) (net : LayerNet kOut kIn)
    (xLo xHi : Fin kIn → ℝ) (i : Fin kOut) :
    let mL : Fin kIn → ℝ := fun j => (xHi j + xLo j) / 2
    let sL : Fin kIn → ℝ := fun j => (xHi j - xLo j) / 2
    let msOut := evalMS τ net (mL, sL)
    (evalShapley τ net (xLo, fun j => -xHi j)).1 i =
      -(evalShapley τ net (xHi, fun j => -xLo j)).2 i ∧
    (evalShapley τ net (xLo, fun j => -xHi j)).1 i = msOut.1 i - msOut.2 i ∧
    (evalShapley τ net (xHi, fun j => -xLo j)).1 i = msOut.1 i + msOut.2 i := by
  intro mL sL msOut
  have hup_in : (xHi, fun j => -xLo j) = ofMS (mL, sL) := by
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
    · dsimp only [ofMS, mL, sL]; ring
    · dsimp only [ofMS, mL, sL]; ring
  have hlo_in : (xLo, fun j => -xHi j) = ofMS (mL, fun j => -sL j) := by
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
    · dsimp only [ofMS, mL, sL]; ring
    · dsimp only [ofMS, mL, sL]; ring
  have hup : evalShapley τ net (xHi, fun j => -xLo j) = ofMS msOut := by
    rw [hup_in, evalShapley_ofMS]
  have hlo : evalShapley τ net (xLo, fun j => -xHi j) = ofMS (msOut.1, fun i => -msOut.2 i) := by
    rw [hlo_in, evalShapley_ofMS, evalMS_neg_s]
  rw [hup, hlo]
  dsimp only [ofMS]
  exact ⟨by ring, by ring, by ring⟩

/-- Soundness of the single-run interval enclosure for every input `x ∈ [xLo, xHi]`. -/
theorem single_run_interval_soundness {kOut kIn : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (net : LayerNet kOut kIn) (xLo x xHi : Fin kIn → ℝ)
    (hlo : ∀ j, xLo j ≤ x j) (hhi : ∀ j, x j ≤ xHi j) (i : Fin kOut) :
    let mL : Fin kIn → ℝ := fun j => (xHi j + xLo j) / 2
    let sL : Fin kIn → ℝ := fun j => (xHi j - xLo j) / 2
    let msOut := evalMS τ net (mL, sL)
    msOut.1 i - msOut.2 i ≤ (evalShapley τ net (x, fun j => -x j)).1 i ∧
    (evalShapley τ net (x, fun j => -x j)).1 i ≤ msOut.1 i + msOut.2 i := by
  intro mL sL msOut
  obtain ⟨_, hlo_eq, hhi_eq⟩ := single_run_interval_duality τ net xLo xHi i
  rw [← hlo_eq, ← hhi_eq]
  have h1 := (evalShapley_mono hτ net (V := (xLo, fun j => -xHi j)) (V' := (x, fun j => -x j))
    hlo (fun j => neg_le_neg (hhi j))).1 i
  have h2 := (evalShapley_mono hτ net (V := (x, fun j => -x j)) (V' := (xHi, fun j => -xLo j))
    hhi (fun j => neg_le_neg (hlo j))).1 i
  exact ⟨h1, h2⟩

/-! ### Theorem 2.2 (deterministic core): `1/N` mean-field discounts and error unrolling -/

/-- Under `1/N` mean-field scaling `W_{i,j} = N⁻¹ K(θ_i, θ'_j)` with `|K| ≤ M_K`,
every row discount factor satisfies `γ^{l,(N)}_i ≤ M_K`. -/
theorem meanField_rowDiscount_le {kOut kIn : ℕ} (hk : 0 < kIn)
    (K : Fin kOut → Fin kIn → ℝ) (MK : ℝ) (hK : ∀ i j, |K i j| ≤ MK) (i : Fin kOut) :
    rowDiscount (fun r c => (kIn : ℝ)⁻¹ * K r c) i ≤ MK := by
  have hkpos : (0 : ℝ) < (kIn : ℝ) := Nat.cast_pos.mpr hk
  unfold rowDiscount
  calc ∑ j : Fin kIn, |(kIn : ℝ)⁻¹ * K i j|
      = ∑ j : Fin kIn, (kIn : ℝ)⁻¹ * |K i j| := by
        apply Finset.sum_congr rfl
        intro j _
        rw [abs_mul, abs_of_pos (inv_pos.mpr hkpos)]
    _ ≤ ∑ _j : Fin kIn, (kIn : ℝ)⁻¹ * MK := by
        apply Finset.sum_le_sum
        intro j _
        exact mul_le_mul_of_nonneg_left (hK i j) (le_of_lt (inv_pos.mpr hkpos))
    _ = (kIn : ℝ) * ((kIn : ℝ)⁻¹ * MK) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = MK := by
        have hkne : (kIn : ℝ) ≠ 0 := ne_of_gt hkpos
        field_simp

/-- Single-stage 1-Lipschitz error propagation in Theorem 2.2:
`Δ_l ≤ E_l + M_K Δ_{l+1}` whenever `γ^{l,(N)}_i ≤ M_K`. -/
theorem meanField_step_error {kOut kIn : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (W : Fin kOut → Fin kIn → ℝ) (b : Fin kOut → ℝ)
    (Vemp Vref : (Fin kIn → ℝ) × (Fin kIn → ℝ))
    (VmfOut : (Fin kOut → ℝ) × (Fin kOut → ℝ))
    (MK Δnext E : ℝ) (hΔ : 0 ≤ Δnext)
    (hγ : ∀ i, rowDiscount W i ≤ MK)
    (hnext1 : ∀ j, |Vemp.1 j - Vref.1 j| ≤ Δnext)
    (hnext2 : ∀ j, |Vemp.2 j - Vref.2 j| ≤ Δnext)
    (hE1 : ∀ i, |(shapleyOp τ W b Vref).1 i - VmfOut.1 i| ≤ E)
    (hE2 : ∀ i, |(shapleyOp τ W b Vref).2 i - VmfOut.2 i| ≤ E) (i : Fin kOut) :
    |(shapleyOp τ W b Vemp).1 i - VmfOut.1 i| ≤ E + MK * Δnext ∧
    |(shapleyOp τ W b Vemp).2 i - VmfOut.2 i| ≤ E + MK * Δnext := by
  obtain ⟨hlip1, hlip2⟩ := shapleyOp_lipschitz hτ W b Vemp Vref Δnext hnext1 hnext2 i
  constructor
  · calc |(shapleyOp τ W b Vemp).1 i - VmfOut.1 i|
        = |((shapleyOp τ W b Vemp).1 i - (shapleyOp τ W b Vref).1 i) +
           ((shapleyOp τ W b Vref).1 i - VmfOut.1 i)| := by congr 1; ring
      _ ≤ |(shapleyOp τ W b Vemp).1 i - (shapleyOp τ W b Vref).1 i| +
          |(shapleyOp τ W b Vref).1 i - VmfOut.1 i| := abs_add_le _ _
      _ ≤ rowDiscount W i * Δnext + E := add_le_add hlip1 (hE1 i)
      _ ≤ MK * Δnext + E := add_le_add (mul_le_mul_of_nonneg_right (hγ i) hΔ) le_rfl
      _ = E + MK * Δnext := add_comm _ _
  · calc |(shapleyOp τ W b Vemp).2 i - VmfOut.2 i|
        = |((shapleyOp τ W b Vemp).2 i - (shapleyOp τ W b Vref).2 i) +
           ((shapleyOp τ W b Vref).2 i - VmfOut.2 i)| := by congr 1; ring
      _ ≤ |(shapleyOp τ W b Vemp).2 i - (shapleyOp τ W b Vref).2 i| +
          |(shapleyOp τ W b Vref).2 i - VmfOut.2 i| := abs_add_le _ _
      _ ≤ rowDiscount W i * Δnext + E := add_le_add hlip2 (hE2 i)
      _ ≤ MK * Δnext + E := add_le_add (mul_le_mul_of_nonneg_right (hγ i) hΔ) le_rfl
      _ = E + MK * Δnext := add_comm _ _

/-- Multi-stage backward unrolling of `Δ_l ≤ E_l + M_K Δ_{l+1}` from `Δ_L = 0`
(deterministic recursion yielding Eq. (2.6) in Theorem 2.2). -/
theorem meanField_error_unroll (L : ℕ) (MK : ℝ) (hMK : 0 ≤ MK)
    (Δ E : ℕ → ℝ) (hL : Δ L = 0)
    (hstep : ∀ l, l < L → Δ l ≤ E l + MK * Δ (l + 1)) :
    ∀ d l, l + d = L → Δ l ≤ ∑ k ∈ Finset.range d, MK ^ k * E (l + k) := by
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
        ≤ E l + MK * Δ (l + 1) := hstep l hlt
      _ ≤ E l + MK * ∑ k ∈ Finset.range d, MK ^ k * E (l + 1 + k) := by
          gcongr
          exact ih (l + 1) hnext
      _ = E l + ∑ k ∈ Finset.range d, MK ^ (k + 1) * E (l + (k + 1)) := by
          congr 1
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          have hidx : l + 1 + k = l + (k + 1) := by omega
          rw [hidx, pow_succ']
          ring
      _ = ∑ k ∈ Finset.range (d + 1), MK ^ k * E (l + k) := by
          rw [Finset.sum_range_succ']
          simp [add_comm]

/-- Specialization of `meanField_error_unroll` to per-stage Hoeffding sampling bounds
`E_r ≤ M_K B_{r+1} S_r`, reproducing the exact algebraic structure of Eq. (2.6). -/
theorem meanField_rate_from_sampling_bounds (L : ℕ) (MK : ℝ) (hMK : 0 ≤ MK)
    (Δ E B S : ℕ → ℝ) (hL : Δ L = 0)
    (hstep : ∀ l, l < L → Δ l ≤ E l + MK * Δ (l + 1))
    (hsamp : ∀ r, r < L → E r ≤ MK * B (r + 1) * S r)
    (l : ℕ) (hl : l ≤ L) :
    Δ l ≤ ∑ k ∈ Finset.range (L - l), MK ^ (k + 1) * B (l + k + 1) * S (l + k) := by
  have hsum := meanField_error_unroll L MK hMK Δ E hL hstep (L - l) l (by omega)
  refine hsum.trans ?_
  apply Finset.sum_le_sum
  intro k hk
  have hk_lt : k < L - l := Finset.mem_range.mp hk
  have hr_lt : l + k < L := by omega
  have h1 := mul_le_mul_of_nonneg_left (hsamp (l + k) hr_lt) (pow_nonneg hMK k)
  calc MK ^ k * E (l + k)
      ≤ MK ^ k * (MK * B (l + k + 1) * S (l + k)) := h1
    _ = MK ^ (k + 1) * B (l + k + 1) * S (l + k) := by
        rw [pow_succ]; ring

/-! ### Theorem 2.3 (deterministic core): `ℤ₂` saturation and transverse blowup -/

/-- Exact pointwise ReLU square symmetry identity underlying the factor `1/2` in
Theorem 2.3(i): `max(0, h)² + max(0, -h)² = h²`. -/
theorem relu_sq_symm_identity (h : ℝ) :
    (max 0 h) ^ 2 + (max 0 (-h)) ^ 2 = h ^ 2 := by
  rcases le_total h 0 with hh | hh
  · rw [max_eq_left hh, max_eq_right (neg_nonneg.mpr hh)]
    ring
  · rw [max_eq_right hh, max_eq_left (neg_nonpos.mpr hh)]
    ring

/-- **Theorem 2.3(ii), exact ReLU saturation identity (Eq. (2.9)):**
At `τ = 0`, whenever `δ ≥ |u|`, both the midpoint and radius collapse to `(u + δ) / 2`. -/
theorem exact_saturation {u δ : ℝ} (h : |u| ≤ δ) :
    (phi 0 (u + δ) + phi 0 (u - δ)) / 2 = (u + δ) / 2 ∧
    (phi 0 (u + δ) - phi 0 (u - δ)) / 2 = (u + δ) / 2 := by
  have ⟨h1, h2⟩ := abs_le.mp h
  have hpos : 0 ≤ u + δ := by linarith
  have hneg : u - δ ≤ 0 := by linarith
  simp only [phi_zero, max_eq_right hpos, max_eq_left hneg]
  exact ⟨by ring, by ring⟩

/-- **Remark 2.4:** Once `m = s`, the lifted game values satisfy `V_+ = 2s` and `V_- = 0`
(the lower-bound trajectory stops immediately at the cemetery floor `0`). -/
theorem saturation_game_values {k : ℕ} (s : Fin k → ℝ) (i : Fin k) :
    (ofMS (s, s)).1 i = 2 * s i ∧ (ofMS (s, s)).2 i = 0 := by
  dsimp only [ofMS]
  exact ⟨by ring, by ring⟩

/-- **Theorem 2.3(ii), deterministic persistence of saturation:**
At `τ = 0` and zero bias `b = 0`, once `m = s ≥ 0` at a stage, the next stage
deterministically satisfies `|u_i| ≤ δ_i` and `m' = s' = W⁺ s`. -/
theorem saturation_persistence {kOut kIn : ℕ} (W : Fin kOut → Fin kIn → ℝ)
    (s : Fin kIn → ℝ) (hs : ∀ j, 0 ≤ s j) :
    msOp 0 W (fun _ => 0) (s, s) =
      (fun i => ∑ j : Fin kIn, posPart (W i j) * s j,
       fun i => ∑ j : Fin kIn, posPart (W i j) * s j) := by
  have hle : ∀ i : Fin kOut,
      |((∑ j : Fin kIn, W i j * s j) + 0)| ≤ ∑ j : Fin kIn, |W i j| * s j := by
    intro i
    rw [add_zero]
    calc |∑ j : Fin kIn, W i j * s j|
        ≤ ∑ j : Fin kIn, |W i j * s j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin kIn, |W i j| * s j := by
          apply Finset.sum_congr rfl
          intro j _
          rw [abs_mul, abs_of_nonneg (hs j)]
  have hhalf : ∀ i : Fin kOut,
      (((∑ j : Fin kIn, W i j * s j) + 0) + ∑ j : Fin kIn, |W i j| * s j) / 2 =
      ∑ j : Fin kIn, posPart (W i j) * s j := by
    intro i
    rw [add_zero, ← Finset.sum_add_distrib, div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [posPart_eq_half_add_abs]
    ring
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · dsimp only [msOp]
    rw [(exact_saturation (hle i)).1, hhalf i]
  · dsimp only [msOp]
    rw [(exact_saturation (hle i)).2, hhalf i]

/-- Multi-stage zero-bias `N`-wide ReLU cascade in `(m, s)` coordinates. -/
noncomputable def evalZeroBiasCascade {N : ℕ} :
    {d : ℕ} → (Fin d → Fin N → Fin N → ℝ) →
    (Fin N → ℝ) × (Fin N → ℝ) → (Fin N → ℝ) × (Fin N → ℝ)
  | 0, _, ms => ms
  | d + 1, W, ms =>
      msOp 0 (W ⟨d, Nat.lt_succ_self d⟩) (fun _ => 0)
        (evalZeroBiasCascade (fun t => W ⟨t.1, Nat.lt_succ_of_lt t.2⟩) ms)

/-- Multi-stage zero-bias `N`-wide ReLU cascade starting from a saturated state `(s, s)`. -/
theorem saturated_cascade_lower_bound {N : ℕ} (d : ℕ)
    (W : Fin d → Fin N → Fin N → ℝ) (c r : ℝ) (hc : 0 ≤ c) (hr : 0 ≤ r)
    (hrow : ∀ (t : Fin d) (i : Fin N), c ≤ ∑ j : Fin N, posPart (W t i j)) :
    ∀ (s : Fin N → ℝ), (∀ j, r ≤ s j) →
      ∃ sOut : Fin N → ℝ,
        (∀ i, r * c ^ d ≤ sOut i) ∧
        evalZeroBiasCascade W (s, s) = (sOut, sOut) := by
  induction d with
  | zero =>
    intro s hs
    refine ⟨s, ?_, rfl⟩
    intro i
    simpa [pow_zero] using hs i
  | succ d ih =>
    intro s hs
    let Winit : Fin d → Fin N → Fin N → ℝ := fun t => W ⟨t.1, Nat.lt_succ_of_lt t.2⟩
    have hrow_init : ∀ (t : Fin d) (i : Fin N), c ≤ ∑ j : Fin N, posPart (Winit t i j) :=
      fun t i => hrow ⟨t.1, Nat.lt_succ_of_lt t.2⟩ i
    obtain ⟨sMid, hsMid_lb, hsMid_eq⟩ := ih Winit hrow_init s hs
    have hsMid_nonneg : ∀ j, 0 ≤ sMid j := fun j =>
      le_trans (mul_nonneg hr (pow_nonneg hc d)) (hsMid_lb j)
    let sOut : Fin N → ℝ := fun i => ∑ j : Fin N, posPart (W ⟨d, Nat.lt_succ_self d⟩ i j) * sMid j
    refine ⟨sOut, ?_, ?_⟩
    · intro i
      calc r * c ^ (d + 1)
          = c * (r * c ^ d) := by rw [pow_succ]; ring
        _ ≤ (∑ j : Fin N, posPart (W ⟨d, Nat.lt_succ_self d⟩ i j)) * (r * c ^ d) :=
            mul_le_mul_of_nonneg_right (hrow ⟨d, Nat.lt_succ_self d⟩ i)
              (mul_nonneg hr (pow_nonneg hc d))
        _ = ∑ j : Fin N, posPart (W ⟨d, Nat.lt_succ_self d⟩ i j) * (r * c ^ d) := by
            rw [Finset.sum_mul]
        _ ≤ ∑ j : Fin N, posPart (W ⟨d, Nat.lt_succ_self d⟩ i j) * sMid j := by
            apply Finset.sum_le_sum
            intro j _
            exact mul_le_mul_of_nonneg_left (hsMid_lb j) (posPart_nonneg _)
    · dsimp only [evalZeroBiasCascade]
      rw [hsMid_eq, saturation_persistence (W ⟨d, Nat.lt_succ_self d⟩) sMid hsMid_nonneg]

/-- **Theorem 2.3(ii), deterministic transverse blowup engine (Eq. (2.8)):**
Starting from box `(m = x, s = ε · 1)` across `L - 1 = d + 1` zero-bias ReLU transitions,
if the first transition saturates with `(u_i + δ_i)/2 ≥ ε c` and each of the remaining `d`
transitions has positive-part row sums `∑_j (W^l_{i,j})⁺ ≥ c ≥ 0`, then at the output
`m^1 = s^1` and `s^1_i ≥ ε c^{d+1}` for every `i`. Taking `c = ((1 - η)/2) σ_w μ_1 √N`
recovers Eq. (2.8). -/
theorem transverse_blowup_cascade {N : ℕ} (d : ℕ)
    (Wfirst : Fin N → Fin N → ℝ) (Wrest : Fin d → Fin N → Fin N → ℝ)
    (x : Fin N → ℝ) (ε c : ℝ) (hε : 0 ≤ ε) (hc : 0 ≤ c)
    (hsat : ∀ i : Fin N,
      |∑ j : Fin N, Wfirst i j * x j| ≤ ∑ j : Fin N, |Wfirst i j| * ε)
    (hfirst_lb : ∀ i : Fin N,
      ε * c ≤ ((∑ j : Fin N, Wfirst i j * x j) + ∑ j : Fin N, |Wfirst i j| * ε) / 2)
    (hrow : ∀ (t : Fin d) (i : Fin N), c ≤ ∑ j : Fin N, posPart (Wrest t i j)) :
    let ms1 := msOp 0 Wfirst (fun _ => 0) (x, fun _ => ε)
    ∃ sOut : Fin N → ℝ,
      (∀ i, ε * c ^ (d + 1) ≤ sOut i) ∧
      evalZeroBiasCascade Wrest ms1 = (sOut, sOut) := by
  intro ms1
  let s1 : Fin N → ℝ :=
    fun i => ((∑ j : Fin N, Wfirst i j * x j) + ∑ j : Fin N, |Wfirst i j| * ε) / 2
  have hms1 : ms1 = (s1, s1) := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · dsimp only [ms1, msOp, s1]
      have hsat' : |(∑ j : Fin N, Wfirst i j * x j) + 0| ≤ ∑ j : Fin N, |Wfirst i j| * ε := by
        simpa [add_zero] using hsat i
      rw [(exact_saturation hsat').1, add_zero]
    · dsimp only [ms1, msOp, s1]
      have hsat' : |(∑ j : Fin N, Wfirst i j * x j) + 0| ≤ ∑ j : Fin N, |Wfirst i j| * ε := by
        simpa [add_zero] using hsat i
      rw [(exact_saturation hsat').2, add_zero]
  rw [hms1]
  obtain ⟨sOut, hsOut_lb, hsOut_eq⟩ :=
    saturated_cascade_lower_bound d Wrest c (ε * c) hc (mul_nonneg hε hc) hrow s1 hfirst_lb
  refine ⟨sOut, ?_, hsOut_eq⟩
  intro i
  calc ε * c ^ (d + 1) = (ε * c) * c ^ d := by rw [pow_succ']; ring
    _ ≤ sOut i := hsOut_lb i

end RGShapleyBellman
