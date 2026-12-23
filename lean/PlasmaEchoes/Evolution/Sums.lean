-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEchoes.Flute.Column

@[expose] public section

/-!
# Sums of covariances over a column

For fields of finite mean energy the covariances of the modes are summable, and the sum over the modes can be exchanged with an
integral over time.
-/

namespace PlasmaEchoes

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology ComplexConjugate

section Fields
variable {α : Type*} [MeasurableSpace α] {κ : Measure α} {g h : α → Mode → ℂ}

lemma memLp_mode (hg : ∀ k, Measurable fun x => g x k) (h1 : ∫⁻ x, ∑' k, ‖g x k‖ₑ ^ 2 ∂κ < ∞) (k : Mode) :
    MemLp (fun x => g x k) 2 κ :=
  memLp_two_of_lintegral (hg k).aestronglyMeasurable
    (lt_of_le_of_lt (lintegral_mono fun x => ENNReal.le_tsum (f := fun k => ‖g x k‖ₑ ^ 2) k) h1)

lemma summable_mean_sq (hg : ∀ k, Measurable fun x => g x k) (h1 : ∫⁻ x, ∑' k, ‖g x k‖ₑ ^ 2 ∂κ < ∞) :
    Summable fun k => ∫ x, ‖g x k‖ ^ 2 ∂κ := by
  rw [lintegral_tsum fun k => ((hg k).enorm.pow_const 2).aemeasurable] at h1
  refine (ENNReal.summable_toReal h1.ne).congr fun k => ?_
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => by positivity) ((hg k).norm.pow_const 2).aestronglyMeasurable]
  simp only [enorm_sq_eq]

/-- the sum of the mean absolute products of two fields of finite energy -/
lemma summable_integral_norm_mul (hg : ∀ k, Measurable fun x => g x k) (hh : ∀ k, Measurable fun x => h x k)
    (h1 : ∫⁻ x, ∑' k, ‖g x k‖ₑ ^ 2 ∂κ < ∞) (h2 : ∫⁻ x, ∑' k, ‖h x k‖ₑ ^ 2 ∂κ < ∞) :
    Summable fun k => ∫ x, ‖g x k * conj (h x k)‖ ∂κ := by
  refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun x => norm_nonneg _) (fun k => ?_)
    ((summable_mean_sq hg h1).add (summable_mean_sq hh h2))
  have i1 := (memLp_mode hg h1 k).norm.integrable_sq
  have i2 := (memLp_mode hh h2 k).norm.integrable_sq
  rw [← integral_add i1 i2]
  refine integral_mono (integrable_mul_star (memLp_mode hg h1 k) (memLp_mode hh h2 k)).norm (i1.add i2) fun x => ?_
  simp only [norm_mul, RCLike.norm_conj]
  nlinarith [sq_nonneg (‖g x k‖ - ‖h x k‖), sq_nonneg (‖g x k‖), sq_nonneg (‖h x k‖)]

/-- the covariances of the modes are summable -/
lemma summable_integral_mul (hg : ∀ k, Measurable fun x => g x k) (hh : ∀ k, Measurable fun x => h x k)
    (h1 : ∫⁻ x, ∑' k, ‖g x k‖ₑ ^ 2 ∂κ < ∞) (h2 : ∫⁻ x, ∑' k, ‖h x k‖ₑ ^ 2 ∂κ < ∞) :
    Summable fun k => ∫ x, g x k * conj (h x k) ∂κ :=
  Summable.of_norm_bounded (summable_integral_norm_mul hg hh h1 h2) fun _ => norm_integral_le_integral_norm _

end Fields

/-- The sum over the modes of a column and the integral over time can be exchanged. -/
theorem hasSum_column_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ] {τ : Measure ℝ} [SFinite τ]
    {g h : ℝ × Ω → Mode → ℂ} (hg : ∀ k, Measurable fun x => g x k) (hh : ∀ k, Measurable fun x => h x k)
    (h1 : ∫⁻ x, ∑' k, ‖g x k‖ₑ ^ 2 ∂(τ.prod μ) < ∞) (h2 : ∫⁻ x, ∑' k, ‖h x k‖ₑ ^ 2 ∂(τ.prod μ) < ∞) (z : ℤ) :
    Integrable (fun t => ∑' j : ℤ × ℤ, ∫ ω, g (t, ω) (j.1, j.2, z) * conj (h (t, ω) (j.1, j.2, z)) ∂μ) τ ∧
    HasSum (fun j : ℤ × ℤ => ∫ x, g x (j.1, j.2, z) * conj (h x (j.1, j.2, z)) ∂(τ.prod μ))
      (∫ t, ∑' j : ℤ × ℤ, ∫ ω, g (t, ω) (j.1, j.2, z) * conj (h (t, ω) (j.1, j.2, z)) ∂μ ∂τ) := by
  have hi : ∀ k, Integrable (fun x => g x k * conj (h x k)) (τ.prod μ) := fun k =>
    integrable_mul_star (memLp_mode hg h1 k) (memLp_mode hh h2 k)
  set F : ℤ × ℤ → ℝ → ℂ := fun j t => ∫ ω, g (t, ω) (j.1, j.2, z) * conj (h (t, ω) (j.1, j.2, z)) ∂μ with hF
  have iF : ∀ j, Integrable (F j) τ := fun j => (hi (j.1, j.2, z)).integral_prod_left
  have sF : Summable fun j => ∫ t, ‖F j t‖ ∂τ := by
    refine Summable.of_nonneg_of_le (fun j => integral_nonneg fun t => norm_nonneg _) (fun j => ?_)
      (summable_column (summable_integral_norm_mul hg hh h1 h2) z)
    rw [integral_prod _ (hi (j.1, j.2, z)).norm]
    exact integral_mono (iF j).norm (hi (j.1, j.2, z)).integral_norm_prod_left fun t => norm_integral_le_integral_norm _
  have h3 := hasSum_integral_of_summable_integral_norm iF sF
  constructor
  · have hfin : ∑' j, ∫⁻ t, ‖F j t‖ₑ ∂τ ≠ ∞ := by
      have h4 : ∀ j, ∫⁻ t, ‖F j t‖ₑ ∂τ = ENNReal.ofReal (∫ t, ‖F j t‖ ∂τ) := fun j =>
        (ofReal_integral_norm_eq_lintegral_enorm (iF j)).symm
      simp only [h4]
      exact sF.tsum_ofReal_ne_top
    have hb : ∫⁻ t, ∑' j, ‖F j t‖ₑ ∂τ ≠ ∞ := by rwa [lintegral_tsum fun j => (iF j).aestronglyMeasurable.enorm]
    refine ⟨aestronglyMeasurable_tsum (fun j => (iF j).aestronglyMeasurable) ?_,
      lt_of_le_of_lt (lintegral_mono fun t => enorm_tsum_le_tsum_enorm) hb.lt_top⟩
    filter_upwards [ae_lt_top' (AEMeasurable.tsum fun j => (iF j).aestronglyMeasurable.enorm) hb] with t ht
    exact Summable.of_enorm ht.ne
  · refine h3.congr_fun fun j => ?_
    exact integral_prod _ (hi (j.1, j.2, z))

/-- a covariance is bounded by the two variances -/
lemma variances_of_covariance {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {u v : Ω → ℂ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ)
    {a b c : ℂ} (h1 : ∫ ω, u ω * conj (u ω) ∂μ = 2 * a) (h2 : ∫ ω, v ω * conj (v ω) ∂μ = 2 * b)
    (h3 : ∫ ω, u ω * conj (v ω) ∂μ = 2 * c) : 2 * ‖c‖ ≤ a.re + b.re := by
  have hd : ∀ {w : Ω → ℂ} {d : ℂ}, ∫ ω, w ω * conj (w ω) ∂μ = 2 * d → ∫ ω, ‖w ω‖ ^ 2 ∂μ = 2 * d.re := by
    intro w d hw
    have h4 : ∫ ω, w ω * conj (w ω) ∂μ = ((∫ ω, ‖w ω‖ ^ 2 ∂μ : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      simp only
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [h4] at hw
    have h5 := congrArg Complex.re hw
    simpa using h5
  have h4 := two_mul_norm_integral_le hu hv zero_le_one
  rw [h3, hd h1, hd h2, norm_mul] at h4
  norm_num at h4
  linarith

end PlasmaEchoes
