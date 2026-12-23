-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEchoes.HalfLine

@[expose] public section

/-!
# Theorem 3.3 (3b): the spectrum of the closed form
-/

namespace PlasmaEchoes

open Filter Set MeasureTheory Asymptotics
open scoped Topology

section Analysis
variable {ω₀ γ D Q : ℝ}

private lemma spectrum_halfMoment_ratio_pos {l : ℝ} (hl : 0 ≤ l) (m : ℕ) :
    0 < halfMoment l (2 * m) / (m.factorial : ℝ) := by
  apply div_pos (halfMoment_pos hl (2 * m))
  exact_mod_cast Nat.factorial_pos m

/-- Completing the square in the limiting Gaussian. -/
private lemma spectrum_limit_gaussian (l y : ℝ) :
    Real.exp (-2 * y ^ 2 - l * y) =
      Real.exp (l ^ 2 / 8) * Real.exp (-2 * (y + l / 4) ^ 2) := by
  rw [← Real.exp_add]
  congr 1
  ring

/-- Completing the square in the proposed dominating Gaussian. -/
private lemma spectrum_dominating_gaussian (l y : ℝ) :
    Real.exp (-y ^ 2 - l * y) =
      Real.exp (l ^ 2 / 4) * Real.exp (-(y + l / 2) ^ 2) := by
  rw [← Real.exp_add]
  congr 1
  ring

/-- Evaluation of the integral of the limiting Gaussian. -/
private lemma spectrum_limit_gaussian_integral (l : ℝ) :
    (∫ y : ℝ, Real.exp (-2 * y ^ 2 - l * y)) =
      Real.exp (l ^ 2 / 8) * Real.sqrt (Real.pi / 2) := by
  simp_rw [spectrum_limit_gaussian]
  rw [integral_const_mul]
  congr 1
  calc
    (∫ y : ℝ, Real.exp (-2 * (y + l / 4) ^ 2)) =
        ∫ y : ℝ, Real.exp (-2 * y ^ 2) :=
      integral_add_right_eq_self
        (fun y : ℝ => Real.exp (-2 * y ^ 2)) (l / 4)
    _ = Real.sqrt (Real.pi / 2) := integral_gaussian 2

/-- The algebraic identity behind the translation by `√m`. -/
private lemma spectrum_shift_factorization (l y : ℝ) (m : ℕ) (hm : 0 < m) :
    (Real.sqrt (m : ℝ) + y) ^ (2 * m) *
        Real.exp (-l * (Real.sqrt (m : ℝ) + y) -
          (Real.sqrt (m : ℝ) + y) ^ 2) =
      (m : ℝ) ^ m * Real.exp (-(m : ℝ)) *
        Real.exp (-l * Real.sqrt (m : ℝ)) *
        ((1 + y / Real.sqrt (m : ℝ)) ^ (2 * m) *
          Real.exp (-2 * Real.sqrt (m : ℝ) * y - y ^ 2 - l * y)) := by
  have hs : 0 < Real.sqrt (m : ℝ) :=
    Real.sqrt_pos.2 (Nat.cast_pos.2 hm)
  have hbase :
      Real.sqrt (m : ℝ) + y =
        Real.sqrt (m : ℝ) * (1 + y / Real.sqrt (m : ℝ)) := by
    field_simp [ne_of_gt hs]
    <;> ring
  have hpow :
      Real.sqrt (m : ℝ) ^ (2 * m) = (m : ℝ) ^ m := by
    rw [pow_mul, Real.sq_sqrt (Nat.cast_nonneg m)]
  have hpower :
      (Real.sqrt (m : ℝ) + y) ^ (2 * m) =
        (m : ℝ) ^ m * (1 + y / Real.sqrt (m : ℝ)) ^ (2 * m) := by
    rw [hbase, mul_pow, hpow]
  have hexp :
      -l * (Real.sqrt (m : ℝ) + y) -
          (Real.sqrt (m : ℝ) + y) ^ 2 =
        -(m : ℝ) + (-l * Real.sqrt (m : ℝ)) +
          (-2 * Real.sqrt (m : ℝ) * y - y ^ 2 - l * y) := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg m)]
  rw [hpower, hexp, Real.exp_add, Real.exp_add]
  ring

/-- The centered integrand is dominated independently of the shell number. -/
private lemma spectrum_centered_bound
    (l s y : ℝ) (m : ℕ) (hs : 0 < s) (hsq : s ^ 2 = (m : ℝ))
    (hy : -s < y) :
    0 ≤ (1 + y / s) ^ (2 * m) *
        Real.exp (-2 * s * y - y ^ 2 - l * y) ∧
      (1 + y / s) ^ (2 * m) *
          Real.exp (-2 * s * y - y ^ 2 - l * y) ≤
        Real.exp (-y ^ 2 - l * y) := by
  have hbase : 0 ≤ 1 + y / s := by
    have ht : (-1 : ℝ) < y / s :=
      (lt_div_iff₀ hs).2 (by linarith)
    linarith
  have hlin : 1 + y / s ≤ Real.exp (y / s) := by
    simpa only [add_comm] using Real.add_one_le_exp (y / s)
  have hpow :
      (1 + y / s) ^ (2 * m) ≤ Real.exp (y / s) ^ (2 * m) :=
    pow_le_pow_left₀ hbase hlin (2 * m)
  constructor
  · exact mul_nonneg (pow_nonneg hbase _) (Real.exp_pos _).le
  · calc
      (1 + y / s) ^ (2 * m) *
          Real.exp (-2 * s * y - y ^ 2 - l * y) ≤
          Real.exp (y / s) ^ (2 * m) *
            Real.exp (-2 * s * y - y ^ 2 - l * y) :=
        mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
      _ = Real.exp (-y ^ 2 - l * y) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        push_cast
        rw [← hsq]
        field_simp [ne_of_gt hs]
        <;> ring

/-- A quadratic Taylor approximation to the logarithm, with a cubic error bound. -/
private lemma spectrum_log_remainder_bound (u : ℝ)
    (hu : |u| ≤ (1 : ℝ) / 2) :
    |Real.log (1 + u) - u + u ^ 2 / 2| ≤ 2 * |u| ^ 3 := by
  have hu' : |-u| < 1 := by
    rw [abs_neg]
    linarith
  have h := Real.abs_log_sub_add_sum_range_le hu' 2
  have h' :
      |Real.log (1 + u) - u + u ^ 2 / 2| ≤
        |u| ^ 3 / (1 - |u|) := by
    convert h using 1 <;>
      norm_num [Finset.sum_range_succ] <;>
      congr 1 <;> ring
  refine h'.trans ((div_le_iff₀ (by linarith : 0 < 1 - |u|)).2 ?_)
  have hp : 0 ≤ |u| ^ 3 := pow_nonneg (abs_nonneg u) _
  nlinarith [mul_nonneg hp (show 0 ≤ (1 : ℝ) / 2 - |u| by linarith)]

/-- The logarithmic exponent differs from its limit by at most a constant over `s`. -/
private lemma spectrum_log_exponent_error
    (s y : ℝ) (m : ℕ) (hs : 0 < s) (hsq : s ^ 2 = (m : ℝ))
    (hy : |y / s| ≤ (1 : ℝ) / 2) :
    |2 * (m : ℝ) * Real.log (1 + y / s) - 2 * s * y + y ^ 2| ≤
      4 * |y| ^ 3 / s := by
  have heq :
      2 * (m : ℝ) * Real.log (1 + y / s) - 2 * s * y + y ^ 2 =
        (2 * s ^ 2) *
          (Real.log (1 + y / s) - y / s + (y / s) ^ 2 / 2) := by
    rw [← hsq]
    field_simp [ne_of_gt hs]
    <;> ring
  rw [heq, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 2 * s ^ 2)]
  calc
    (2 * s ^ 2) *
        |Real.log (1 + y / s) - y / s + (y / s) ^ 2 / 2| ≤
        (2 * s ^ 2) * (2 * |y / s| ^ 3) :=
      mul_le_mul_of_nonneg_left
        (spectrum_log_remainder_bound (y / s) hy) (by positivity)
    _ = 4 * |y| ^ 3 / s := by
      rw [abs_div, abs_of_pos hs]
      field_simp [ne_of_gt hs]
      <;> ring

/-- Extend the translated integrand by zero outside its translated half line. -/
private noncomputable def spectrum_centered (l : ℝ) (m : ℕ) : ℝ → ℝ :=
  (Ioi (-Real.sqrt (m : ℝ))).indicator fun y =>
    (1 + y / Real.sqrt (m : ℝ)) ^ (2 * m) *
      Real.exp (-2 * Real.sqrt (m : ℝ) * y - y ^ 2 - l * y)

private lemma spectrum_centered_measurable (l : ℝ) (m : ℕ) :
    Measurable (spectrum_centered l m) := by
  unfold spectrum_centered
  apply Measurable.indicator ?_ measurableSet_Ioi
  fun_prop

private lemma spectrum_centered_bounds
    (l : ℝ) (m : ℕ) (hm : 0 < m) (y : ℝ) :
    0 ≤ spectrum_centered l m y ∧
      spectrum_centered l m y ≤ Real.exp (-y ^ 2 - l * y) := by
  have hs : 0 < Real.sqrt (m : ℝ) :=
    Real.sqrt_pos.2 (Nat.cast_pos.2 hm)
  unfold spectrum_centered
  by_cases hy : -Real.sqrt (m : ℝ) < y
  · have hym : y ∈ Ioi (-Real.sqrt (m : ℝ)) := hy
    rw [Set.indicator_of_mem hym]
    exact spectrum_centered_bound l (Real.sqrt (m : ℝ)) y m hs
      (Real.sq_sqrt (Nat.cast_nonneg m)) hy
  · have hym : y ∉ Ioi (-Real.sqrt (m : ℝ)) := hy
    rw [Set.indicator_of_notMem hym]
    exact ⟨le_rfl, (Real.exp_pos _).le⟩

private lemma spectrum_centered_norm_le
    (l : ℝ) (m : ℕ) (hm : 0 < m) (y : ℝ) :
    ‖spectrum_centered l m y‖ ≤ Real.exp (-y ^ 2 - l * y) := by
  have hb := spectrum_centered_bounds l m hm y
  simpa only [Real.norm_eq_abs, abs_of_nonneg hb.1] using hb.2

/-- The domination also holds at shell zero, as needed by sequential DCT. -/
private lemma spectrum_centered_norm_le_all
    (l : ℝ) (m : ℕ) (y : ℝ) :
    ‖spectrum_centered l m y‖ ≤ Real.exp (-y ^ 2 - l * y) := by
  by_cases hm : 0 < m
  · exact spectrum_centered_norm_le l m hm y
  · have hm0 : m = 0 := Nat.eq_zero_of_not_pos hm
    subst m
    have hz :
        spectrum_centered l 0 =
          (Ioi (0 : ℝ)).indicator
            (fun z : ℝ => Real.exp (-z ^ 2 - l * z)) := by
      funext z
      simp [spectrum_centered]
    rw [hz]
    by_cases hy : y ∈ Ioi (0 : ℝ)
    · rw [Set.indicator_of_mem hy, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
    · rw [Set.indicator_of_notMem hy, norm_zero]
      exact (Real.exp_pos _).le

/-- On the translated half line, write the centered integrand as one exponential. -/
private lemma spectrum_centered_eq_exp
    (l : ℝ) (m : ℕ) (hm : 0 < m) (y : ℝ)
    (hy : -Real.sqrt (m : ℝ) < y) :
    spectrum_centered l m y =
      Real.exp
        (2 * (m : ℝ) * Real.log (1 + y / Real.sqrt (m : ℝ)) -
          2 * Real.sqrt (m : ℝ) * y - y ^ 2 - l * y) := by
  have hs : 0 < Real.sqrt (m : ℝ) :=
    Real.sqrt_pos.2 (Nat.cast_pos.2 hm)
  have hbase : 0 < 1 + y / Real.sqrt (m : ℝ) := by
    have ht : (-1 : ℝ) < y / Real.sqrt (m : ℝ) :=
      (lt_div_iff₀ hs).2 (by linarith)
    linarith
  have hpow :
      (1 + y / Real.sqrt (m : ℝ)) ^ (2 * m) =
        Real.exp
          (((2 * m : ℕ) : ℝ) *
            Real.log (1 + y / Real.sqrt (m : ℝ))) := by
    rw [Real.exp_nat_mul, Real.exp_log hbase]
  have hym : y ∈ Ioi (-Real.sqrt (m : ℝ)) := hy
  unfold spectrum_centered
  rw [Set.indicator_of_mem hym, hpow, ← Real.exp_add]
  congr 1
  push_cast <;> ring

private lemma spectrum_sqrt_nat_atTop :
    Tendsto (fun m : ℕ => Real.sqrt (m : ℝ)) atTop atTop := by
  have hcast :
      Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards
    [hcast.eventually (eventually_ge_atTop ((max b 0) ^ 2))] with m hm
  calc
    b ≤ max b 0 := le_max_left _ _
    _ = Real.sqrt ((max b 0) ^ 2) :=
      (Real.sqrt_sq (le_max_right b 0)).symm
    _ ≤ Real.sqrt (m : ℝ) := Real.sqrt_le_sqrt hm

/-- Pointwise convergence of the extended centered integrands. -/
private lemma spectrum_centered_tendsto (l y : ℝ) :
    Tendsto (fun m : ℕ => spectrum_centered l m y) atTop
      (𝓝 (Real.exp (-2 * y ^ 2 - l * y))) := by
  have hs := spectrum_sqrt_nat_atTop
  have hinv :
      Tendsto (fun m : ℕ => (Real.sqrt (m : ℝ))⁻¹)
        atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp hs
  have hy0 :
      Tendsto (fun m : ℕ => y / Real.sqrt (m : ℝ))
        atTop (𝓝 (0 : ℝ)) := by
    simpa only [div_eq_mul_inv, mul_zero] using hinv.const_mul y
  have hySmall :
      ∀ᶠ m : ℕ in atTop,
        |y / Real.sqrt (m : ℝ)| ≤ (1 : ℝ) / 2 := by
    have ha :
        Tendsto (fun m : ℕ => |y / Real.sqrt (m : ℝ)|)
          atTop (𝓝 (0 : ℝ)) := by
      simpa only [abs_zero] using hy0.abs
    filter_upwards
      [ha.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
      with m hm
    exact hm.le
  have hupper :
      Tendsto
        (fun m : ℕ => 4 * |y| ^ 3 / Real.sqrt (m : ℝ))
        atTop (𝓝 (0 : ℝ)) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      hinv.const_mul (4 * |y| ^ 3)
  have herr_abs :
      Tendsto
        (fun m : ℕ =>
          |2 * (m : ℝ) *
              Real.log (1 + y / Real.sqrt (m : ℝ)) -
            2 * Real.sqrt (m : ℝ) * y + y ^ 2|)
        atTop (𝓝 (0 : ℝ)) := by
    refine squeeze_zero'
      (Filter.Eventually.of_forall fun m => abs_nonneg _) ?_ hupper
    filter_upwards [eventually_gt_atTop (0 : ℕ), hySmall] with m hm hym
    exact spectrum_log_exponent_error
      (Real.sqrt (m : ℝ)) y m
      (Real.sqrt_pos.2 (Nat.cast_pos.2 hm))
      (Real.sq_sqrt (Nat.cast_nonneg m)) hym
  have herr :
      Tendsto
        (fun m : ℕ =>
          2 * (m : ℝ) *
              Real.log (1 + y / Real.sqrt (m : ℝ)) -
            2 * Real.sqrt (m : ℝ) * y + y ^ 2)
        atTop (𝓝 (0 : ℝ)) := by
    apply tendsto_zero_iff_norm_tendsto_zero.2
    simpa only [Real.norm_eq_abs] using herr_abs
  have hevent :
      (fun m : ℕ => spectrum_centered l m y) =ᶠ[atTop]
        (fun m : ℕ =>
          Real.exp
            ((2 * (m : ℝ) *
                  Real.log (1 + y / Real.sqrt (m : ℝ)) -
                2 * Real.sqrt (m : ℝ) * y + y ^ 2) -
              (2 * y ^ 2 + l * y))) := by
    filter_upwards
      [eventually_gt_atTop (0 : ℕ),
        hs.eventually (eventually_gt_atTop (-y))] with m hm hmy
    rw [spectrum_centered_eq_exp l m hm y (by linarith)]
    congr 1
    ring
  have hlim :=
    (Real.continuous_exp.tendsto
      ((0 : ℝ) - (2 * y ^ 2 + l * y))).comp
        (herr.sub_const (2 * y ^ 2 + l * y))
  have hconst :
      (0 : ℝ) - (2 * y ^ 2 + l * y) = -2 * y ^ 2 - l * y := by
    ring
  rw [hconst] at hlim
  exact hlim.congr' hevent.symm

/-- Translation of the half moment to the centered integral on the whole line. -/
private lemma spectrum_halfMoment_translate
    (l : ℝ) (m : ℕ) (hm : 0 < m) :
    halfMoment l (2 * m) =
      ((m : ℝ) ^ m * Real.exp (-(m : ℝ)) *
        Real.exp (-l * Real.sqrt (m : ℝ))) *
        ∫ y : ℝ, spectrum_centered l m y := by
  calc
    halfMoment l (2 * m) =
        ∫ y : ℝ, (Ioi (0 : ℝ)).indicator
          (fun x : ℝ => x ^ (2 * m) * Real.exp (-l * x - x ^ 2))
          (y + Real.sqrt (m : ℝ)) := by
      rw [integral_add_right_eq_self, integral_indicator measurableSet_Ioi]
      rfl
    _ = ∫ y : ℝ,
        ((m : ℝ) ^ m * Real.exp (-(m : ℝ)) *
          Real.exp (-l * Real.sqrt (m : ℝ))) *
          spectrum_centered l m y := by
      apply integral_congr_ae
      filter_upwards [] with y
      by_cases hy : -Real.sqrt (m : ℝ) < y
      · have hx : y + Real.sqrt (m : ℝ) ∈ Ioi (0 : ℝ) := by
          change 0 < y + Real.sqrt (m : ℝ)
          linarith
        have hym : y ∈ Ioi (-Real.sqrt (m : ℝ)) := hy
        rw [Set.indicator_of_mem hx, spectrum_centered,
          Set.indicator_of_mem hym]
        simpa only [add_comm y (Real.sqrt (m : ℝ))] using
          spectrum_shift_factorization l y m hm
      · have hx : y + Real.sqrt (m : ℝ) ∉ Ioi (0 : ℝ) := by
          change ¬ 0 < y + Real.sqrt (m : ℝ)
          linarith
        have hym : y ∉ Ioi (-Real.sqrt (m : ℝ)) := hy
        rw [Set.indicator_of_notMem hx, spectrum_centered,
          Set.indicator_of_notMem hym, mul_zero]
    _ = _ := by
      rw [integral_const_mul]

/-- An integrable Gaussian majorant, obtained without translating the measure. -/
private lemma spectrum_dominating_integrable (l : ℝ) :
    Integrable (fun y : ℝ => Real.exp (-y ^ 2 - l * y)) := by
  have hg :
      Integrable (fun y : ℝ =>
        Real.exp (-(1 / 2 : ℝ) * y ^ 2)) :=
    integrable_exp_neg_mul_sq (by norm_num)
  refine (hg.const_mul (Real.exp (l ^ 2 / 2))).mono' ?_ ?_
  · apply Measurable.aestronglyMeasurable
    fun_prop
  · filter_upwards [] with y
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    calc
      Real.exp (-y ^ 2 - l * y) ≤
          Real.exp (l ^ 2 / 2 + (-(1 / 2 : ℝ) * y ^ 2)) := by
        apply Real.exp_le_exp.mpr
        nlinarith [sq_nonneg (y + l)]
      _ = Real.exp (l ^ 2 / 2) *
          Real.exp (-(1 / 2 : ℝ) * y ^ 2) :=
        Real.exp_add _ _

/-- Dominated convergence evaluates the limit of the centered integrals. -/
private lemma spectrum_centered_integral_tendsto (l : ℝ) :
    Tendsto (fun m : ℕ => ∫ y : ℝ, spectrum_centered l m y) atTop
      (𝓝 (Real.exp (l ^ 2 / 8) * Real.sqrt (Real.pi / 2))) := by
  have h :
      Tendsto (fun m : ℕ => ∫ y : ℝ, spectrum_centered l m y) atTop
        (𝓝 (∫ y : ℝ, Real.exp (-2 * y ^ 2 - l * y))) := by
    apply tendsto_integral_of_dominated_convergence
      (fun y : ℝ => Real.exp (-y ^ 2 - l * y))
    · intro m
      exact (spectrum_centered_measurable l m).aestronglyMeasurable
    · exact spectrum_dominating_integrable l
    · intro m
      exact Filter.Eventually.of_forall
        (fun y => spectrum_centered_norm_le_all l m y)
    · exact Filter.Eventually.of_forall
        (fun y => spectrum_centered_tendsto l y)
  rwa [spectrum_limit_gaussian_integral] at h

/-- The centered integrals are equivalent to their nonzero Gaussian limit. -/
private lemma spectrum_centered_integral_isEquivalent (l : ℝ) :
    (fun m : ℕ => ∫ y : ℝ, spectrum_centered l m y) ~[atTop]
      (fun _ : ℕ => Real.exp (l ^ 2 / 8) * Real.sqrt (Real.pi / 2)) := by
  have hne :
      Real.exp (l ^ 2 / 8) * Real.sqrt (Real.pi / 2) ≠ 0 := by
    apply ne_of_gt
    positivity
  exact (isEquivalent_const_iff_tendsto hne).2
    (spectrum_centered_integral_tendsto l)

/-- The power appearing in Stirling is the unnormalized Laplace prefactor. -/
private lemma spectrum_stirling_power (m : ℕ) :
    ((m : ℝ) / Real.exp 1) ^ m =
      (m : ℝ) ^ m * Real.exp (-(m : ℝ)) := by
  rw [div_pow, ← Real.exp_nat_mul]
  simp only [mul_one, div_eq_mul_inv, ← Real.exp_neg]

/-- The Gaussian normalization cancels the square-root constant in Stirling. -/
private lemma spectrum_stirling_sqrt (m : ℕ) :
    Real.sqrt (2 * (m : ℝ) * Real.pi) =
      2 * Real.sqrt (m : ℝ) * Real.sqrt (Real.pi / 2) := by
  have hsq :
      (2 * Real.sqrt (m : ℝ) * Real.sqrt (Real.pi / 2)) ^ 2 =
        2 * (m : ℝ) * Real.pi := by
    rw [mul_pow, mul_pow,
      Real.sq_sqrt (by positivity : 0 ≤ Real.pi / 2),
      Real.sq_sqrt (Nat.cast_nonneg m)]
    ring
  rw [← hsq,
    Real.sqrt_sq
      (by positivity :
        0 ≤ 2 * Real.sqrt (m : ℝ) * Real.sqrt (Real.pi / 2))]

/-- The remaining step combines the centered-integral limit with Stirling. -/
private lemma spectrum_halfMoment_even_asymptotics {l : ℝ} (hl : 0 < l) :
    (fun m : ℕ => halfMoment l (2 * m) / (m.factorial : ℝ)) ~[atTop]
      fun m : ℕ =>
        Real.exp (l ^ 2 / 8) / (2 * Real.sqrt (m : ℝ)) *
          Real.exp (-l * Real.sqrt (m : ℝ)) := by
  let a : ℕ → ℝ := fun m => (m : ℝ) ^ m * Real.exp (-(m : ℝ))
  let b : ℕ → ℝ := fun m => Real.exp (-l * Real.sqrt (m : ℝ))
  let c : ℝ := Real.sqrt (Real.pi / 2)
  let e : ℝ := Real.exp (l ^ 2 / 8)
  have hab :
      (fun m : ℕ => a m * b m) ~[atTop]
        (fun m : ℕ => a m * b m) :=
    IsEquivalent.refl
  have hnum :
      (fun m : ℕ =>
        a m * b m * (∫ y : ℝ, spectrum_centered l m y)) ~[atTop]
      (fun m : ℕ => a m * b m * (e * c)) :=
    hab.mul (spectrum_centered_integral_isEquivalent l)
  have h := hnum.div Stirling.factorial_isEquivalent_stirling
  refine (h.congr_left ?_).congr_right ?_
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
    exact
      (congrArg (fun t : ℝ => t / (m.factorial : ℝ))
        (spectrum_halfMoment_translate l m hm)).symm
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
    change
      (a m * b m * (e * c)) /
          (Real.sqrt (2 * (m : ℝ) * Real.pi) *
            ((m : ℝ) / Real.exp 1) ^ m) =
        e / (2 * Real.sqrt (m : ℝ)) * b m
    rw [spectrum_stirling_power, spectrum_stirling_sqrt]
    change
      (a m * b m * (e * c)) /
          ((2 * Real.sqrt (m : ℝ) * c) * a m) =
        e / (2 * Real.sqrt (m : ℝ)) * b m
    have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
    have ha : a m ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (ne_of_gt hmR)) (Real.exp_ne_zero _)
    have hs : Real.sqrt (m : ℝ) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.2 hmR)
    have hc : c ≠ 0 := by
      dsimp [c]
      positivity
    field_simp [ha, hs, hc] <;> ring

private lemma spectrum_diag_factor
    (hω : 0 < ω₀) (hγ : 0 < γ) (hD : 0 ≤ D) (Q : ℝ) (m : ℕ) :
    closedForm ω₀ γ D Q m m / 2 =
      (Q * (Real.sqrt (1 + 2 * D / γ) / ω₀)) *
        (halfMoment (decayRate ω₀ γ D) (2 * m) / (m.factorial : ℝ)) := by
  rw [closedForm_diag hω hγ hD Q m]
  ring

/-- **Theorem 3.3 (3b), the spectrum.** `E_m = C_{mm} / 2 ∼ Q₀ / (2 ω₀) √(1 + 2 D / γ) e^(λ²/8) m^(-1/2) e^(-λ √m)`. -/
theorem spectrum_asymptotics (hω : 0 < ω₀) (hγ : 0 < γ) (hD : 0 ≤ D) (hQ : 0 < Q) :
    (fun m : ℕ => closedForm ω₀ γ D Q m m / 2) ~[atTop] fun m : ℕ =>
      Q / (2 * ω₀) * √(1 + 2 * D / γ) * (Real.exp (decayRate ω₀ γ D ^ 2 / 8) / √(m : ℝ)) * Real.exp (-decayRate ω₀ γ D * √(m : ℝ)) := by
  let c : ℝ := Q * (Real.sqrt (1 + 2 * D / γ) / ω₀)
  have hc :
      (fun _ : ℕ => c) ~[atTop] (fun _ : ℕ => c) :=
    IsEquivalent.refl
  have hmoment :=
    spectrum_halfMoment_even_asymptotics (decayRate_pos hω hγ hD)
  have h := hc.mul hmoment
  convert h using 1
  · funext m
    exact spectrum_diag_factor hω hγ hD Q m
  · funext m
    dsimp [c]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring

end Analysis

end PlasmaEchoes
