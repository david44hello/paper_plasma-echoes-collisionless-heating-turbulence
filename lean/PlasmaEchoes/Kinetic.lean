-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEchoes.Defs

@[expose] public section

/-!
# Theorem 3.3 (3): the kinetic equation has one integrable solution
-/

namespace PlasmaEchoes

open Filter Set MeasureTheory Asymptotics
open scoped Topology ComplexConjugate ComplexOrder

section Analysis
variable {ω₀ γ D Q : ℝ}

private lemma kinetic_sqrt_pos (hγ : 0 < γ) (hD : 0 ≤ D) :
    0 < √(γ * (γ + 2 * D)) := by
  apply Real.sqrt_pos.2
  exact mul_pos hγ (by linarith)

private lemma kinetic_reflection_bounds (hγ : 0 < γ) (hD : 0 ≤ D) :
    0 ≤ limitReflection γ D ∧ limitReflection γ D < 1 := by
  have hq := kinetic_sqrt_pos hγ hD
  have hden : 0 < γ + D + √(γ * (γ + 2 * D)) := by
    linarith
  unfold limitReflection
  constructor
  · exact div_nonneg hD (le_of_lt hden)
  · exact (div_lt_one hden).2 (by linarith)

private lemma kinetic_decay_pos
    (hω : 0 < ω₀) (hγ : 0 < γ) (hD : 0 ≤ D) :
    0 < decayRate ω₀ γ D := by
  unfold decayRate
  exact div_pos
    (mul_pos (by norm_num) (kinetic_sqrt_pos hγ hD)) hω

private lemma kinetic_decay_identity (hω : 0 < ω₀) :
    ω₀ * decayRate ω₀ γ D = 2 * √(γ * (γ + 2 * D)) := by
  unfold decayRate
  field_simp [ne_of_gt hω] <;> ring

private lemma kinetic_reflection_balance (hγ : 0 < γ) (hD : 0 ≤ D) :
    (2 * γ + 2 * D - 2 * √(γ * (γ + 2 * D))) =
        2 * D * limitReflection γ D ∧
      (2 * γ + 2 * D + 2 * √(γ * (γ + 2 * D))) *
        limitReflection γ D = 2 * D := by
  have hq := kinetic_sqrt_pos hγ hD
  have hden : 0 < γ + D + √(γ * (γ + 2 * D)) := by
    linarith
  have hrad : 0 ≤ γ * (γ + 2 * D) :=
    le_of_lt (mul_pos hγ (by linarith))
  have hsq : (√(γ * (γ + 2 * D))) ^ 2 = γ * (γ + 2 * D) :=
    Real.sq_sqrt hrad
  constructor
  · unfold limitReflection
    field_simp [ne_of_gt hden] <;> nlinarith [hsq]
  · unfold limitReflection
    field_simp [ne_of_gt hden] <;> ring

private lemma kinetic_amplitude_bounds
    (hω : 0 < ω₀) (hγ : 0 < γ) (hD : 0 ≤ D) :
    0 < 1 / (ω₀ * (1 - limitReflection γ D)) ∧
      0 ≤ limitReflection γ D / (ω₀ * (1 - limitReflection γ D)) := by
  have hR := kinetic_reflection_bounds hγ hD
  have hden : 0 < ω₀ * (1 - limitReflection γ D) :=
    mul_pos hω (sub_pos.mpr hR.2)
  exact ⟨one_div_pos.mpr hden, div_nonneg hR.1 (le_of_lt hden)⟩

private lemma kinetic_jump_identity
    (hω : 0 < ω₀) (hγ : 0 < γ) (hD : 0 ≤ D) :
    ω₀ * (1 / (ω₀ * (1 - limitReflection γ D)) -
      limitReflection γ D / (ω₀ * (1 - limitReflection γ D))) = 1 := by
  let r := limitReflection γ D
  have hr : r < 1 := (kinetic_reflection_bounds hγ hD).2
  have hden : 0 < ω₀ * (1 - r) := mul_pos hω (sub_pos.mpr hr)
  change ω₀ * (1 / (ω₀ * (1 - r)) - r / (ω₀ * (1 - r))) = 1
  calc
    ω₀ * (1 / (ω₀ * (1 - r)) - r / (ω₀ * (1 - r))) =
        (ω₀ * (1 - r)) / (ω₀ * (1 - r)) := by ring
    _ = 1 := div_self (ne_of_gt hden)

private lemma kinetic_amplitude_balance (hγ : 0 < γ) (hD : 0 ≤ D) :
    (2 * γ + 2 * D - 2 * √(γ * (γ + 2 * D))) *
        (1 / (ω₀ * (1 - limitReflection γ D))) =
      2 * D *
        (limitReflection γ D / (ω₀ * (1 - limitReflection γ D))) ∧
      (2 * γ + 2 * D + 2 * √(γ * (γ + 2 * D))) *
        (limitReflection γ D / (ω₀ * (1 - limitReflection γ D))) =
      2 * D * (1 / (ω₀ * (1 - limitReflection γ D))) := by
  have hb := kinetic_reflection_balance hγ hD
  constructor
  · rw [hb.1]
    ring
  · calc
      (2 * γ + 2 * D + 2 * √(γ * (γ + 2 * D))) *
          (limitReflection γ D / (ω₀ * (1 - limitReflection γ D))) =
          ((2 * γ + 2 * D + 2 * √(γ * (γ + 2 * D))) *
            limitReflection γ D) *
            (1 / (ω₀ * (1 - limitReflection γ D))) := by ring
      _ = 2 * D * (1 / (ω₀ * (1 - limitReflection γ D))) := by
        rw [hb.2]

private lemma kinetic_density_nonneg
    (hω : 0 < ω₀) (hγ : 0 < γ) (hD : 0 ≤ D) (x : ℝ) :
    0 ≤ kineticDensity ω₀ γ D x := by
  have ha := kinetic_amplitude_bounds hω hγ hD
  unfold kineticDensity
  split_ifs
  · exact mul_nonneg (le_of_lt ha.1) (le_of_lt (Real.exp_pos _))
  · exact mul_nonneg ha.2 (le_of_lt (Real.exp_pos _))

/-- Integrability follows by treating the two exponential half-lines separately. -/
private lemma kinetic_piecewise_exp_integrable
    {a b rate : ℝ} (hrate : 0 < rate) :
    Integrable (fun x : ℝ =>
      if 0 < x then a * Real.exp (-rate * x)
      else b * Real.exp (rate * x)) := by
  have hp :
      IntegrableOn (fun x : ℝ => a * Real.exp (-rate * x)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hrate) 0).const_mul a
  have hm :
      IntegrableOn (fun x : ℝ => b * Real.exp (rate * x)) (Iic 0) :=
    (integrableOn_exp_mul_Iic hrate 0).const_mul b
  have hp' :
      IntegrableOn (fun x : ℝ =>
        if 0 < x then a * Real.exp (-rate * x)
        else b * Real.exp (rate * x)) (Ioi 0) := by
    apply hp.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simp only [mem_Ioi] at hx
    simp only [if_pos hx]
  have hm' :
      IntegrableOn (fun x : ℝ =>
        if 0 < x then a * Real.exp (-rate * x)
        else b * Real.exp (rate * x)) (Iic 0) := by
    apply hm.congr
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
    simp only [mem_Iic] at hx
    simp only [if_neg (not_lt.mpr hx)]
  have hcover : Ioi (0 : ℝ) ∪ Iic 0 = univ := by
    ext x
    simp only [mem_union, mem_Ioi, mem_Iic, mem_univ, iff_true]
    exact lt_or_ge 0 x
  rw [← integrableOn_univ, ← hcover, integrableOn_union]
  exact ⟨hp', hm'⟩

private lemma kinetic_exp_test_deriv
    {c : ℝ} {ψ : ℝ → ℝ} (hψ : Differentiable ℝ ψ) (x : ℝ) :
    deriv (fun y : ℝ => Real.exp (c * y) * ψ y) x =
      Real.exp (c * x) * (deriv ψ x + c * ψ x) := by
  have he :
      HasDerivAt (fun y : ℝ => Real.exp (c * y))
        (Real.exp (c * x) * c) x := by
    simpa using (((hasDerivAt_id x).const_mul c).exp)
  calc
    deriv (fun y : ℝ => Real.exp (c * y) * ψ y) x =
        (Real.exp (c * x) * c) * ψ x +
          Real.exp (c * x) * deriv ψ x :=
      (he.mul (hψ x).hasDerivAt).deriv
    _ = Real.exp (c * x) * (deriv ψ x + c * ψ x) := by ring

/-- Both half-line integrations by parts, with no restriction on the exponent:
the test function supplies compact support. -/
private lemma kinetic_exp_test_integrals
    {c : ℝ} {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hsupport : HasCompactSupport ψ) :
    Integrable (fun x : ℝ =>
      Real.exp (c * x) * (deriv ψ x + c * ψ x)) ∧
      (∫ x in Ioi (0 : ℝ),
        Real.exp (c * x) * (deriv ψ x + c * ψ x)) = -ψ 0 ∧
      (∫ x in Iic (0 : ℝ),
        Real.exp (c * x) * (deriv ψ x + c * ψ x)) = ψ 0 := by
  let F : ℝ → ℝ := fun x => Real.exp (c * x) * ψ x
  have hF : ContDiff ℝ 1 F := by
    dsimp [F]
    exact ((contDiff_const.mul contDiff_id).exp).mul hψ
  have hFs : HasCompactSupport F := by
    have hcompact : IsCompact (closure (Function.support ψ)) := hsupport
    change IsCompact (closure (Function.support F))
    apply hcompact.of_isClosed_subset isClosed_closure
    apply closure_mono
    intro x hx
    change F x ≠ 0 at hx
    change ψ x ≠ 0
    intro hzero
    exact hx (by simp [F, hzero])
  have hd :
      deriv F = fun x : ℝ =>
        Real.exp (c * x) * (deriv ψ x + c * ψ x) := by
    funext x
    exact kinetic_exp_test_deriv (hψ.differentiable one_ne_zero) x
  have hi : Integrable (deriv F) :=
    (hF.continuous_deriv le_rfl).integrable_of_hasCompactSupport hFs.deriv
  refine ⟨?_, ?_, ?_⟩
  · simpa only [hd] using hi
  · have h := HasCompactSupport.integral_Ioi_deriv_eq hF hFs (0 : ℝ)
    rw [hd] at h
    simpa [F] using h
  · have h := HasCompactSupport.integral_Iic_deriv_eq hF hFs (0 : ℝ)
    rw [hd] at h
    simpa [F] using h

private lemma kinetic_weighted_compact_integrable
    {c : ℝ} {f : ℝ → ℝ}
    (hf : Continuous f) (hsupport : HasCompactSupport f) :
    Integrable (fun x : ℝ => Real.exp (c * x) * f x) := by
  have he : Continuous (fun x : ℝ => Real.exp (c * x)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  exact (he.mul hf).integrable_of_hasCompactSupport hsupport.mul_left

private lemma kinetic_integral_piecewise
    {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) :
    (∫ x : ℝ, if 0 < x then f x else g x) =
      (∫ x in Ioi (0 : ℝ), f x) + ∫ x in Iic (0 : ℝ), g x := by
  have heq :
      (fun x : ℝ => if 0 < x then f x else g x) =
        (fun x : ℝ =>
          (Ioi (0 : ℝ)).indicator f x + (Iic (0 : ℝ)).indicator g x) := by
    funext x
    by_cases hx : 0 < x
    · simp [Set.indicator, hx, not_le.mpr hx]
    · simp [Set.indicator, hx, le_of_not_gt hx]
  rw [heq,
    integral_add (hf.indicator measurableSet_Ioi)
      (hg.indicator measurableSet_Iic),
    integral_indicator measurableSet_Ioi,
    integral_indicator measurableSet_Iic]

private lemma kinetic_weighted_deriv_integral
    {μ : Measure ℝ} {c : ℝ} {ψ : ℝ → ℝ}
    (hd : Integrable (fun x : ℝ => Real.exp (c * x) * deriv ψ x) μ)
    (hv : Integrable (fun x : ℝ => Real.exp (c * x) * ψ x) μ) :
    (∫ x, Real.exp (c * x) * (deriv ψ x + c * ψ x) ∂μ) =
      (∫ x, Real.exp (c * x) * deriv ψ x ∂μ) +
        c * (∫ x, Real.exp (c * x) * ψ x ∂μ) := by
  have heq :
      (fun x : ℝ => Real.exp (c * x) * (deriv ψ x + c * ψ x)) =
        (fun x : ℝ =>
          Real.exp (c * x) * deriv ψ x +
            c * (Real.exp (c * x) * ψ x)) := by
    funext x
    ring
  rw [heq, integral_add hd (hv.const_mul c), integral_const_mul]

private lemma kinetic_weighted_operator_integrals
    {μ : Measure ℝ} {c : ℝ} {ψ : ℝ → ℝ}
    (hd : Integrable (fun x : ℝ => Real.exp (c * x) * deriv ψ x) μ)
    (hv : Integrable (fun x : ℝ => Real.exp (c * x) * ψ x) μ)
    (hn : Integrable (fun x : ℝ => Real.exp (c * x) * ψ (-x)) μ) :
    Integrable (fun x : ℝ =>
      Real.exp (c * x) *
        (-ω₀ * deriv ψ x + 2 * γ * ψ x +
          2 * D * (ψ x - ψ (-x)))) μ ∧
      (∫ x, Real.exp (c * x) *
        (-ω₀ * deriv ψ x + 2 * γ * ψ x +
          2 * D * (ψ x - ψ (-x))) ∂μ) =
        -ω₀ * (∫ x, Real.exp (c * x) * deriv ψ x ∂μ) +
          2 * γ * (∫ x, Real.exp (c * x) * ψ x ∂μ) +
          2 * D * ((∫ x, Real.exp (c * x) * ψ x ∂μ) -
            (∫ x, Real.exp (c * x) * ψ (-x) ∂μ)) := by
  have heq :
      (fun x : ℝ => Real.exp (c * x) *
        (-ω₀ * deriv ψ x + 2 * γ * ψ x +
          2 * D * (ψ x - ψ (-x)))) =
        (fun x : ℝ =>
          -ω₀ * (Real.exp (c * x) * deriv ψ x) +
            2 * γ * (Real.exp (c * x) * ψ x) +
            2 * D * (Real.exp (c * x) * ψ x -
              Real.exp (c * x) * ψ (-x))) := by
    funext x
    ring
  have h₁ := hd.const_mul (-ω₀)
  have h₂ := hv.const_mul (2 * γ)
  have h₃ := (hv.sub hn).const_mul (2 * D)
  constructor
  · rw [heq]
    exact (h₁.add h₂).add h₃
  · rw [heq]
    calc
      _ =
          (∫ x, -ω₀ * (Real.exp (c * x) * deriv ψ x) +
            2 * γ * (Real.exp (c * x) * ψ x) ∂μ) +
          (∫ x, 2 * D * (Real.exp (c * x) * ψ x -
            Real.exp (c * x) * ψ (-x)) ∂μ) :=
        integral_add (h₁.add h₂) h₃
      _ = _ := by
        rw [integral_add h₁ h₂,
          integral_const_mul, integral_const_mul, integral_const_mul]
        have hs :
            (∫ x, Real.exp (c * x) * ψ x -
              Real.exp (c * x) * ψ (-x) ∂μ) =
              (∫ x, Real.exp (c * x) * ψ x ∂μ) -
                (∫ x, Real.exp (c * x) * ψ (-x) ∂μ) :=
          integral_sub hv hn
        rw [hs]

/-- The algebra after pairing the contributions at `x` and `-x`. -/
private lemma kinetic_pairing_algebra
    {a b rate e u v p q : ℝ}
    (hplus : (2 * γ + 2 * D - ω₀ * rate) * a = 2 * D * b)
    (hminus : (2 * γ + 2 * D + ω₀ * rate) * b = 2 * D * a) :
    a * e * (-ω₀ * p + 2 * γ * u + 2 * D * (u - v)) +
        b * e * (-ω₀ * q + 2 * γ * v + 2 * D * (v - u)) =
      -ω₀ * e * (a * (p - rate * u) + b * (q + rate * v)) := by
  linear_combination (e * u) * hplus + (e * v) * hminus

/-- Split the integral at zero and reflect the nonlocal terms.
The remaining integrals are derivatives of exponentially weighted test functions. -/
private lemma kinetic_piecewise_exp_pairing
    {a b rate : ℝ} {ψ : ℝ → ℝ}
    (hplus : (2 * γ + 2 * D - ω₀ * rate) * a = 2 * D * b)
    (hminus : (2 * γ + 2 * D + ω₀ * rate) * b = 2 * D * a)
    (hψ : ContDiff ℝ 1 ψ) (hsupport : HasCompactSupport ψ) :
    (∫ x : ℝ,
      (if 0 < x then a * Real.exp (-rate * x)
        else b * Real.exp (rate * x)) *
      (-ω₀ * deriv ψ x + 2 * γ * ψ x +
        2 * D * (ψ x - ψ (-x)))) =
      -ω₀ *
        (a * (∫ x in Ioi (0 : ℝ),
          Real.exp (-rate * x) * (deriv ψ x + (-rate) * ψ x)) +
        b * (∫ x in Iic (0 : ℝ),
          Real.exp (rate * x) * (deriv ψ x + rate * ψ x))) := by
  have hncont : Continuous (fun x : ℝ => ψ (-x)) :=
    hψ.continuous.comp continuous_neg
  have hnsupport : HasCompactSupport (fun x : ℝ => ψ (-x)) :=
    hsupport.comp_homeomorph (Homeomorph.neg ℝ)
  have hpv := kinetic_weighted_compact_integrable
    (c := -rate) hψ.continuous hsupport
  have hmv := kinetic_weighted_compact_integrable
    (c := rate) hψ.continuous hsupport
  have hpd := kinetic_weighted_compact_integrable
    (c := -rate) (hψ.continuous_deriv le_rfl) hsupport.deriv
  have hmd := kinetic_weighted_compact_integrable
    (c := rate) (hψ.continuous_deriv le_rfl) hsupport.deriv
  have hpn := kinetic_weighted_compact_integrable
    (c := -rate) hncont hnsupport
  have hmn := kinetic_weighted_compact_integrable
    (c := rate) hncont hnsupport
  have hp := kinetic_weighted_operator_integrals
    (ω₀ := ω₀) (γ := γ) (D := D) hpd hpv hpn
  have hm := kinetic_weighted_operator_integrals
    (ω₀ := ω₀) (γ := γ) (D := D) hmd hmv hmn
  have hpI := kinetic_weighted_operator_integrals
    (ω₀ := ω₀) (γ := γ) (D := D)
    (μ := volume.restrict (Ioi (0 : ℝ)))
    hpd.integrableOn hpv.integrableOn hpn.integrableOn
  have hmI := kinetic_weighted_operator_integrals
    (ω₀ := ω₀) (γ := γ) (D := D)
    (μ := volume.restrict (Iic (0 : ℝ)))
    hmd.integrableOn hmv.integrableOn hmn.integrableOn
  have hpr :
      (∫ x in Ioi (0 : ℝ), Real.exp (-rate * x) * ψ (-x)) =
        ∫ x in Iic (0 : ℝ), Real.exp (rate * x) * ψ x := by
    simpa only [mul_neg, neg_mul, neg_neg, neg_zero] using
      (integral_comp_neg_Ioi (0 : ℝ)
        (fun x : ℝ => Real.exp (rate * x) * ψ x))
  have hmr :
      (∫ x in Iic (0 : ℝ), Real.exp (rate * x) * ψ (-x)) =
        ∫ x in Ioi (0 : ℝ), Real.exp (-rate * x) * ψ x := by
    simpa only [mul_neg, neg_mul, neg_neg, neg_zero] using
      (integral_comp_neg_Iic (0 : ℝ)
        (fun x : ℝ => Real.exp (-rate * x) * ψ x))
  rw [kinetic_weighted_deriv_integral
      (μ := volume.restrict (Ioi (0 : ℝ))) hpd.integrableOn hpv.integrableOn,
    kinetic_weighted_deriv_integral
      (μ := volume.restrict (Iic (0 : ℝ))) hmd.integrableOn hmv.integrableOn]
  calc
    _ = ∫ x : ℝ,
        if 0 < x then
          a * (Real.exp (-rate * x) *
            (-ω₀ * deriv ψ x + 2 * γ * ψ x +
              2 * D * (ψ x - ψ (-x))))
        else
          b * (Real.exp (rate * x) *
            (-ω₀ * deriv ψ x + 2 * γ * ψ x +
              2 * D * (ψ x - ψ (-x)))) := by
      apply integral_congr_ae
      filter_upwards [] with x
      by_cases hx : 0 < x
      · simp only [if_pos hx]
        ring
      · simp only [if_neg hx]
        ring
    _ = a * (∫ x in Ioi (0 : ℝ), Real.exp (-rate * x) *
          (-ω₀ * deriv ψ x + 2 * γ * ψ x +
            2 * D * (ψ x - ψ (-x)))) +
        b * (∫ x in Iic (0 : ℝ), Real.exp (rate * x) *
          (-ω₀ * deriv ψ x + 2 * γ * ψ x +
            2 * D * (ψ x - ψ (-x)))) := by
      rw [kinetic_integral_piecewise (hp.1.const_mul a) (hm.1.const_mul b),
        integral_const_mul, integral_const_mul]
    _ = _ := by
      rw [hpI.2, hmI.2, hpr, hmr]
      linear_combination
        (∫ x in Ioi (0 : ℝ), Real.exp (-rate * x) * ψ x) * hplus +
        (∫ x in Iic (0 : ℝ), Real.exp (rate * x) * ψ x) * hminus

/-- Integration by parts on the two half-lines, with the jump at zero. -/
private lemma kinetic_piecewise_exp_equation
    {a b rate : ℝ}
    (hjump : ω₀ * (a - b) = 1)
    (hplus : (2 * γ + 2 * D - ω₀ * rate) * a = 2 * D * b)
    (hminus : (2 * γ + 2 * D + ω₀ * rate) * b = 2 * D * a) :
    KineticEquation ω₀ γ D (fun x : ℝ =>
      if 0 < x then a * Real.exp (-rate * x)
      else b * Real.exp (rate * x)) := by
  intro ψ hψ hsupport
  have hψ₁ : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
  have hp := kinetic_exp_test_integrals (c := -rate) hψ₁ hsupport
  have hm := kinetic_exp_test_integrals (c := rate) hψ₁ hsupport
  rw [kinetic_piecewise_exp_pairing hplus hminus hψ₁ hsupport]
  rw [hp.2.1, hm.2.2]
  linear_combination (ψ 0) * hjump

/-- The determinant of the two Fourier equations is strictly positive. -/
private lemma kinetic_fourier_determinant_pos
    (hγ : 0 < γ) (hD : 0 ≤ D) (ξ : ℝ) :
    0 < (2 * γ + 2 * D) ^ 2 + (ω₀ * ξ) ^ 2 - (2 * D) ^ 2 := by
  have hγsq : 0 < γ ^ 2 := sq_pos_of_pos hγ
  have hγD : 0 ≤ γ * D := mul_nonneg (le_of_lt hγ) hD
  nlinarith [sq_nonneg (ω₀ * ξ)]

/-- Elimination in a homogeneous two-by-two complex system. -/
private lemma kinetic_complex_system_zero
    {a b c z w : ℂ}
    (hdet : a * b - c ^ 2 ≠ 0)
    (hz : a * z = c * w)
    (hw : b * w = c * z) :
    z = 0 ∧ w = 0 := by
  have hz0 : (a * b - c ^ 2) * z = 0 := by
    linear_combination b * hz + c * hw
  have hw0 : (a * b - c ^ 2) * w = 0 := by
    linear_combination a * hw + c * hz
  exact ⟨(mul_eq_zero.mp hz0).resolve_left hdet,
    (mul_eq_zero.mp hw0).resolve_left hdet⟩

/-- The Fourier relation for a homogeneous solution forces its transform to vanish.
This is purely algebraic; the cutoff argument establishing the relation is separate. -/
private lemma kinetic_fourier_system_zero
    (hγ : 0 < γ) (hD : 0 ≤ D)
    {H : ℝ → ℂ}
    (hH : ∀ ξ : ℝ,
      (((2 * γ + 2 * D : ℝ) : ℂ) -
          Complex.I * ((ω₀ * ξ : ℝ) : ℂ)) * H ξ =
        ((2 * D : ℝ) : ℂ) * H (-ξ))
    (ξ : ℝ) :
    H ξ = 0 := by
  let a : ℝ := 2 * γ + 2 * D
  let b : ℝ := ω₀ * ξ
  let c : ℝ := 2 * D
  have hd : 0 < a ^ 2 + b ^ 2 - c ^ 2 :=
    kinetic_fourier_determinant_pos (ω₀ := ω₀) hγ hD ξ
  have hidentity :
      ((a : ℂ) - Complex.I * (b : ℂ)) *
          ((a : ℂ) + Complex.I * (b : ℂ)) - (c : ℂ) ^ 2 =
        ((a ^ 2 + b ^ 2 - c ^ 2 : ℝ) : ℂ) := by
    calc
      _ = (a : ℂ) ^ 2 - Complex.I ^ 2 * (b : ℂ) ^ 2 -
          (c : ℂ) ^ 2 := by ring
      _ = _ := by
        rw [Complex.I_sq]
        push_cast
        ring
  have hdet :
      ((a : ℂ) - Complex.I * (b : ℂ)) *
          ((a : ℂ) + Complex.I * (b : ℂ)) - (c : ℂ) ^ 2 ≠ 0 := by
    rw [hidentity]
    exact_mod_cast (ne_of_gt hd)
  have hp :
      ((a : ℂ) - Complex.I * (b : ℂ)) * H ξ =
        (c : ℂ) * H (-ξ) :=
    hH ξ
  have hm :
      ((a : ℂ) + Complex.I * (b : ℂ)) * H (-ξ) =
        (c : ℂ) * H ξ := by
    dsimp [a, b, c]
    simpa only [mul_neg, Complex.ofReal_neg, neg_neg, sub_neg_eq_add] using
      hH (-ξ)
  exact (kinetic_complex_system_zero hdet hp hm).1

/-- Multiplication by a continuous compactly supported test function preserves
integrability. -/
private lemma kinetic_mul_compact_integrable
    {h f : ℝ → ℝ} (hh : Integrable h)
    (hf : Continuous f) (hsupport : HasCompactSupport f) :
    Integrable (fun x : ℝ => h x * f x) := by
  have hi : Integrable (fun x : ℝ => f x • h x) :=
    hh.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hf hsupport
  simpa only [smul_eq_mul, mul_comm] using hi

/-- All terms in the weak equation are integrable separately, so the weak
equation can be expanded into three scalar integrals. -/
private lemma kinetic_test_operator_integral
    {h ψ : ℝ → ℝ} (hh : Integrable h)
    (hψ : ContDiff ℝ 1 ψ) (hsupport : HasCompactSupport ψ) :
    Integrable (fun x : ℝ =>
      h x * (-ω₀ * deriv ψ x + 2 * γ * ψ x +
        2 * D * (ψ x - ψ (-x)))) ∧
      (∫ x : ℝ, h x *
        (-ω₀ * deriv ψ x + 2 * γ * ψ x +
          2 * D * (ψ x - ψ (-x)))) =
        -ω₀ * (∫ x : ℝ, h x * deriv ψ x) +
          2 * γ * (∫ x : ℝ, h x * ψ x) +
          2 * D * ((∫ x : ℝ, h x * ψ x) -
            (∫ x : ℝ, h x * ψ (-x))) := by
  have hd := kinetic_mul_compact_integrable hh
    (hψ.continuous_deriv le_rfl) hsupport.deriv
  have hv := kinetic_mul_compact_integrable hh hψ.continuous hsupport
  have hn := kinetic_mul_compact_integrable hh
    (hψ.continuous.comp continuous_neg)
    (hsupport.comp_homeomorph (Homeomorph.neg ℝ))
  have heq :
      (fun x : ℝ => h x *
        (-ω₀ * deriv ψ x + 2 * γ * ψ x +
          2 * D * (ψ x - ψ (-x)))) =
        (fun x : ℝ =>
          -ω₀ * (h x * deriv ψ x) +
            2 * γ * (h x * ψ x) +
            2 * D * (h x * ψ x - h x * ψ (-x))) := by
    funext x
    ring
  have h₁ := hd.const_mul (-ω₀)
  have h₂ := hv.const_mul (2 * γ)
  have h₃ := (hv.sub hn).const_mul (2 * D)
  constructor
  · rw [heq]
    exact (h₁.add h₂).add h₃
  · rw [heq]
    calc
      _ =
          (∫ x : ℝ, -ω₀ * (h x * deriv ψ x) +
            2 * γ * (h x * ψ x)) +
          (∫ x : ℝ, 2 * D * (h x * ψ x - h x * ψ (-x))) :=
        integral_add (h₁.add h₂) h₃
      _ = _ := by
        rw [integral_add h₁ h₂,
          integral_const_mul, integral_const_mul, integral_const_mul]
        have hs :
            (∫ x : ℝ, h x * ψ x - h x * ψ (-x)) =
              (∫ x : ℝ, h x * ψ x) -
                (∫ x : ℝ, h x * ψ (-x)) :=
          integral_sub hv hn
        rw [hs]

/-- The homogeneous weak equation satisfied by a difference of solutions. -/
private def kineticHomogeneousEquation
    (ω₀ γ D : ℝ) (h : ℝ → ℝ) : Prop :=
  ∀ ψ : ℝ → ℝ,
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ →
    HasCompactSupport ψ →
      (∫ x : ℝ, h x *
        (-ω₀ * deriv ψ x + 2 * γ * ψ x +
          2 * D * (ψ x - ψ (-x)))) = 0

private lemma kinetic_equation_sub
    {ρ σ : ℝ → ℝ}
    (hρ : Integrable ρ) (hσ : Integrable σ)
    (heqρ : KineticEquation ω₀ γ D ρ)
    (heqσ : KineticEquation ω₀ γ D σ) :
    kineticHomogeneousEquation ω₀ γ D (fun x => ρ x - σ x) := by
  intro ψ hψ hsupport
  have hψ₁ : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
  have hρi := (kinetic_test_operator_integral
    (ω₀ := ω₀) (γ := γ) (D := D) hρ hψ₁ hsupport).1
  have hσi := (kinetic_test_operator_integral
    (ω₀ := ω₀) (γ := γ) (D := D) hσ hψ₁ hsupport).1
  calc
    _ = (∫ x : ℝ, ρ x *
          (-ω₀ * deriv ψ x + 2 * γ * ψ x +
            2 * D * (ψ x - ψ (-x)))) -
        (∫ x : ℝ, σ x *
          (-ω₀ * deriv ψ x + 2 * γ * ψ x +
            2 * D * (ψ x - ψ (-x)))) := by
      simpa only [sub_mul] using integral_sub hρi hσi
    _ = 0 := by
      rw [heqρ ψ hψ hsupport, heqσ ψ hψ hsupport, sub_self]

/-- Isolate the weak derivative term before introducing Fourier cutoffs. -/
private lemma kinetic_homogeneous_weak_deriv
    {h : ℝ → ℝ} (hh : Integrable h)
    (heq : kineticHomogeneousEquation ω₀ γ D h)
    (ψ : ℝ → ℝ)
    (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ)
    (hsupport : HasCompactSupport ψ) :
    ω₀ * (∫ x : ℝ, h x * deriv ψ x) =
      (2 * γ + 2 * D) * (∫ x : ℝ, h x * ψ x) -
        2 * D * (∫ x : ℝ, h x * ψ (-x)) := by
  have hψ₁ : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
  have hi := kinetic_test_operator_integral
    (ω₀ := ω₀) (γ := γ) (D := D) hh hψ₁ hsupport
  have hz :
      -ω₀ * (∫ x : ℝ, h x * deriv ψ x) +
        2 * γ * (∫ x : ℝ, h x * ψ x) +
        2 * D * ((∫ x : ℝ, h x * ψ x) -
          (∫ x : ℝ, h x * ψ (-x))) = 0 := by
    rw [← hi.2]
    exact heq ψ hψ hsupport
  linear_combination -hz

/-- Eliminate reflection by using the weak equation for `ψ`, `ψ'`,
and `ψ ∘ Neg.neg`. The resulting equation is local and scalar. -/
private lemma kinetic_weak_second_deriv
    {h : ℝ → ℝ}
    (hweak : ∀ ψ : ℝ → ℝ,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ →
      HasCompactSupport ψ →
        ω₀ * (∫ x : ℝ, h x * deriv ψ x) =
          (2 * γ + 2 * D) * (∫ x : ℝ, h x * ψ x) -
            2 * D * (∫ x : ℝ, h x * ψ (-x)))
    (ψ : ℝ → ℝ)
    (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ)
    (hsupport : HasCompactSupport ψ)
    (hdψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (deriv ψ)) :
    ω₀ ^ 2 * (∫ x : ℝ, h x * deriv (deriv ψ) x) =
      (4 * γ * (γ + 2 * D)) * (∫ x : ℝ, h x * ψ x) := by
  have hψ₁ : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
  have hψn :
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun x : ℝ => ψ (-x)) :=
    hψ.comp (contDiff_id.neg)
  have hnsupport : HasCompactSupport (fun x : ℝ => ψ (-x)) :=
    hsupport.comp_homeomorph (Homeomorph.neg ℝ)
  have hdneg :
      deriv (fun y : ℝ => ψ (-y)) =
        fun x : ℝ => -deriv ψ (-x) := by
    funext x
    have hd :=
      (((hψ₁.differentiable one_ne_zero) (-x)).hasDerivAt).comp x
        ((hasDerivAt_id x).neg)
    simpa only [Function.comp_def, mul_neg, mul_one] using hd.deriv
  have hnr :
      (∫ x : ℝ, h x * deriv (fun y : ℝ => ψ (-y)) x) =
        -(∫ x : ℝ, h x * deriv ψ (-x)) := by
    simp only [hdneg, mul_neg, integral_neg]
  have h₀ := hweak ψ hψ hsupport
  have h₁ := hweak (deriv ψ) hdψ hsupport.deriv
  have hn := hweak (fun x : ℝ => ψ (-x)) hψn hnsupport
  rw [hnr] at hn
  simp only [neg_neg] at hn
  linear_combination
    ω₀ * h₁ + (2 * γ + 2 * D) * h₀ + (2 * D) * hn

/-- A nonzero multiple of an increasing exponential cannot be bounded
on the whole real line. -/
private lemma kinetic_bounded_exp_coefficient_zero
    {c rate C : ℝ} (hrate : 0 < rate)
    (hbound : ∀ x : ℝ, |c * Real.exp (rate * x)| ≤ C) :
    c = 0 := by
  by_contra hc
  have hcpos : 0 < |c| := abs_pos.mpr hc
  let x : ℝ := ((C + 1) / |c|) / rate
  have harg : rate * x = (C + 1) / |c| := by
    dsimp [x]
    field_simp [ne_of_gt hrate, ne_of_gt hcpos] <;> ring
  have he : (C + 1) / |c| ≤ Real.exp (rate * x) := by
    rw [harg]
    linarith [Real.add_one_le_exp ((C + 1) / |c|)]
  have hmul := mul_le_mul_of_nonneg_left he (le_of_lt hcpos)
  have hcancel : |c| * ((C + 1) / |c|) = C + 1 := by
    field_simp [ne_of_gt hcpos]
  rw [hcancel] at hmul
  have hb := hbound x
  rw [abs_mul, abs_of_pos (Real.exp_pos _)] at hb
  linarith

/-- A bounded classical solution of `f' = rate * f`, with positive
`rate`, vanishes. The integrating factor avoids any ODE library. -/
private lemma kinetic_bounded_first_order_zero
    {rate C : ℝ} (hrate : 0 < rate)
    {f : ℝ → ℝ}
    (hf : ∀ x : ℝ, HasDerivAt f (rate * f x) x)
    (hbound : ∀ x : ℝ, |f x| ≤ C) :
    ∀ x : ℝ, f x = 0 := by
  let F : ℝ → ℝ := fun x => Real.exp (-rate * x) * f x
  have hF (x : ℝ) : HasDerivAt F 0 x := by
    have he :
        HasDerivAt (fun y : ℝ => Real.exp (-rate * y))
          (Real.exp (-rate * x) * (-rate)) x := by
      simpa using (((hasDerivAt_id x).const_mul (-rate)).exp)
    convert! (he.mul (hf x)) using 1 <;> (try dsimp [F]) <;> ring
  have hconst (x : ℝ) : F x = F 0 := by
    exact is_const_of_deriv_eq_zero
      (fun y => (hF y).differentiableAt)
      (fun y => (hF y).deriv) x 0
  have hrepr (x : ℝ) : f x = F 0 * Real.exp (rate * x) := by
    have he :
        Real.exp (-rate * x) * Real.exp (rate * x) = 1 := by
      rw [← Real.exp_add]
      have hz : -rate * x + rate * x = 0 := by ring
      rw [hz, Real.exp_zero]
    calc
      f x =
          (Real.exp (-rate * x) * Real.exp (rate * x)) * f x := by
        rw [he, one_mul]
      _ = F x * Real.exp (rate * x) := by
        dsimp [F]
        ring
      _ = F 0 * Real.exp (rate * x) := by rw [hconst]
  have hz : F 0 = 0 := by
    apply kinetic_bounded_exp_coefficient_zero hrate
    intro x
    rw [← hrepr x]
    exact hbound x
  intro x
  rw [hrepr x, hz, zero_mul]

/-- A bounded classical solution of `u'' = rate² * u` whose first
derivative is bounded vanishes.

First apply the first-order result to `v + rate * u`; then apply it
to the reflected function `u ∘ Neg.neg`. -/
private lemma kinetic_bounded_second_order_zero
    {rate : ℝ} (hrate : 0 < rate)
    {u v : ℝ → ℝ}
    (hu : ∀ x : ℝ, HasDerivAt u (v x) x)
    (hv : ∀ x : ℝ, HasDerivAt v (rate ^ 2 * u x) x)
    (hbound : ∃ C : ℝ, ∀ x : ℝ, |v x| + rate * |u x| ≤ C) :
    ∀ x : ℝ, u x = 0 := by
  obtain ⟨C, hC⟩ := hbound
  let g : ℝ → ℝ := fun x => v x + rate * u x
  have hg (x : ℝ) : HasDerivAt g (rate * g x) x := by
    convert (hv x).add ((hu x).const_mul rate) using 1 <;>
      dsimp [g] <;> ring
  have hgb (x : ℝ) : |g x| ≤ C := by
    calc
      |g x| ≤ |v x| + |rate * u x| := by
        dsimp [g]
        simpa only [Real.norm_eq_abs] using
          (norm_add_le (v x) (rate * u x))
      _ = |v x| + rate * |u x| := by
        rw [abs_mul, abs_of_pos hrate]
      _ ≤ C := hC x
  have hgz : ∀ x : ℝ, g x = 0 :=
    kinetic_bounded_first_order_zero hrate hg hgb
  have hvu (x : ℝ) : v x = -rate * u x := by
    have hx := hgz x
    dsimp [g] at hx
    linarith
  have hur (x : ℝ) :
      HasDerivAt (fun y : ℝ => u (-y)) (rate * u (-x)) x := by
    have hdu : HasDerivAt u (-rate * u (-x)) (-x) := by
      rw [← hvu (-x)]
      exact hu (-x)
    simpa only [Function.comp_def, mul_neg, mul_one, neg_mul, neg_neg] using
      (hdu.comp x ((hasDerivAt_id x).neg))
  have hub (x : ℝ) : |u (-x)| ≤ C / rate := by
    apply (le_div_iff₀ hrate).2
    have hb := hC (-x)
    nlinarith [abs_nonneg (v (-x))]
  have huz : ∀ x : ℝ, u (-x) = 0 :=
    kinetic_bounded_first_order_zero hrate hur hub
  intro x
  simpa only [neg_neg] using huz (-x)

/-- Scalar coercivity on the whole line: an integrable weak solution of
`a h'' = b h`, with positive constants, vanishes.

The test class explicitly retains smoothness of the first derivative, so
the preceding reduction does not require an additional regularity lemma. -/
private lemma kinetic_scalar_weak_second_deriv_ae_zero
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {h : ℝ → ℝ} (hh : Integrable h)
    (hweak : ∀ ψ : ℝ → ℝ,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ →
      HasCompactSupport ψ →
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (deriv ψ) →
        a * (∫ x : ℝ, h x * deriv (deriv ψ) x) =
          b * (∫ x : ℝ, h x * ψ x)) :
    ∀ᵐ x ∂volume, h x = 0 := by
  have hratio : 0 < b / a := div_pos hb ha
  have hrate : 0 < √(b / a) := Real.sqrt_pos.2 hratio
  have hsquare : (√(b / a)) ^ 2 = b / a := Real.sq_sqrt (le_of_lt hratio)
  -- the convolution of `h` with a test function is a bounded solution of `u'' = (b / a) u`
  have conv : ∀ {χ : ℝ → ℝ}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ → HasCompactSupport χ → ∀ x,
      HasDerivAt (fun x => ∫ y, h y * χ (x - y)) (∫ y, h y * deriv χ (x - y)) x := fun hχ hs x =>
    hs.hasDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hh.locallyIntegrable (hχ.of_le (by simp)) x
  have bound : ∀ {χ : ℝ → ℝ}, Continuous χ → HasCompactSupport χ → ∃ C, ∀ x, |∫ y, h y * χ (x - y)| ≤ C := by
    intro χ hc hs
    obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous hc
    refine ⟨(∫ y, |h y|) * C, fun x => ?_⟩
    rw [← Real.norm_eq_abs, ← integral_mul_const]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) (hh.abs.mul_const C)
      (Filter.Eventually.of_forall fun y => ?_)
    simp only [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hC _) (abs_nonneg _)
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hh.locallyIntegrable fun g hg hgs => ?_
  set φ : ℝ → ℝ := fun y => g (-y) with hφ
  have hφc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ := hg.comp contDiff_neg
  have hφs : HasCompactSupport φ := hgs.comp_homeomorph (Homeomorph.neg ℝ)
  have hφ1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (deriv φ) := (contDiff_infty_iff_deriv.1 hφc).2
  have hsecond : ∀ x, ∫ y, h y * deriv (deriv φ) (x - y) = b / a * ∫ y, h y * φ (x - y) := by
    intro x
    have d1 : deriv (fun y => φ (x - y)) = fun y => -deriv φ (x - y) := by
      ext y; exact deriv_comp_const_sub ..
    have d2 : deriv (fun y => -deriv φ (x - y)) = fun y => deriv (deriv φ) (x - y) := by
      ext y
      rw [deriv.fun_neg, deriv_comp_const_sub, neg_neg]
    have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => φ (x - y)) := hφc.comp (contDiff_const.sub contDiff_id)
    have h2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (deriv fun y => φ (x - y)) := (contDiff_infty_iff_deriv.1 h1).2
    have h3 := hweak (fun y => φ (x - y)) h1 (hφs.comp_homeomorph (Homeomorph.subLeft x)) h2
    rw [d1, d2] at h3
    rw [div_mul_eq_mul_div, eq_div_iff ha.ne', mul_comm]
    exact h3
  obtain ⟨C₁, hC₁⟩ := bound hφ1.continuous hφs.deriv
  obtain ⟨C₂, hC₂⟩ := bound hφc.continuous hφs
  have hzero := kinetic_bounded_second_order_zero hrate (conv hφc hφs)
    (fun x => by rw [hsquare, ← hsecond x]; exact conv hφ1 hφs.deriv x)
    ⟨C₁ + √(b / a) * C₂, fun x => add_le_add (hC₁ x) (mul_le_mul_of_nonneg_left (hC₂ x) hrate.le)⟩ 0
  rw [← hzero]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp [hφ, mul_comm]

/-- The remaining analytic step: an integrable function satisfying the
homogeneous weak derivative relation vanishes almost everywhere. -/
private lemma kinetic_weak_deriv_ae_zero
    (hω : 0 < ω₀) (hγ : 0 < γ) (hD : 0 ≤ D)
    {h : ℝ → ℝ} (hh : Integrable h)
    (hweak : ∀ ψ : ℝ → ℝ,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ →
      HasCompactSupport ψ →
        ω₀ * (∫ x : ℝ, h x * deriv ψ x) =
          (2 * γ + 2 * D) * (∫ x : ℝ, h x * ψ x) -
            2 * D * (∫ x : ℝ, h x * ψ (-x))) :
    ∀ᵐ x ∂volume, h x = 0 := by
  have hcoeff : 0 < 4 * γ * (γ + 2 * D) :=
    mul_pos (mul_pos (by norm_num) hγ) (by linarith)
  refine kinetic_scalar_weak_second_deriv_ae_zero
    (a := ω₀ ^ 2) (b := 4 * γ * (γ + 2 * D))
    (sq_pos_of_pos hω) hcoeff hh ?_
  intro ψ hψ hsupport hdψ
  exact kinetic_weak_second_deriv hweak ψ hψ hsupport hdψ

/-- Uniqueness is separated from the explicit formula for the solution. -/
private lemma kinetic_equation_ae_unique
    (hω : 0 < ω₀) (hγ : 0 < γ) (hD : 0 ≤ D)
    {ρ σ : ℝ → ℝ}
    (hρ : Integrable ρ) (hσ : Integrable σ)
    (heqρ : KineticEquation ω₀ γ D ρ)
    (heqσ : KineticEquation ω₀ γ D σ) :
    ρ =ᵐ[volume] σ := by
  have hh : Integrable (fun x => ρ x - σ x) := hρ.sub hσ
  have heq := kinetic_equation_sub hρ hσ heqρ heqσ
  have hz := kinetic_weak_deriv_ae_zero hω hγ hD hh
    (kinetic_homogeneous_weak_deriv hh heq)
  filter_upwards [hz] with x hx
  exact sub_eq_zero.mp hx

/-- **Theorem 3.3 (3), the kinetic equation.** For `γ_⊥ > 0`, `ρ` is the only integrable solution. -/
theorem kineticDensity_unique (hω : 0 < ω₀) (hγ : 0 < γ) (hD : 0 ≤ D) :
    Integrable (kineticDensity ω₀ γ D) ∧ KineticEquation ω₀ γ D (kineticDensity ω₀ γ D) ∧
      ∀ ρ : ℝ → ℝ, Integrable ρ → KineticEquation ω₀ γ D ρ → ρ =ᵐ[volume] kineticDensity ω₀ γ D := by
  have hi : Integrable (kineticDensity ω₀ γ D) := by
    unfold kineticDensity
    exact kinetic_piecewise_exp_integrable (kinetic_decay_pos hω hγ hD)
  have heq : KineticEquation ω₀ γ D (kineticDensity ω₀ γ D) := by
    unfold kineticDensity
    apply kinetic_piecewise_exp_equation
    · exact kinetic_jump_identity hω hγ hD
    · rw [kinetic_decay_identity hω]
      exact (kinetic_amplitude_balance (ω₀ := ω₀) hγ hD).1
    · rw [kinetic_decay_identity hω]
      exact (kinetic_amplitude_balance (ω₀ := ω₀) hγ hD).2
  refine ⟨hi, heq, ?_⟩
  intro ρ hρ heqρ
  exact kinetic_equation_ae_unique hω hγ hD hρ hi heqρ heq

end Analysis

end PlasmaEchoes
