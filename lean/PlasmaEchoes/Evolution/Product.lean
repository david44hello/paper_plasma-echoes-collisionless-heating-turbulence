-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEchoes.Noise.Rate

@[expose] public section

/-!
# The product rule in the average for paths driven by white noise, on `[0, T]`

Each path is an integral in time plus a noise. Shift it by the noise that is still to come up to the time `T`. The shifted path is an
integral in time, so the ordinary product rule holds, and the future noise is independent of the past. No stationarity is used.
-/

namespace PlasmaEchoes

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology ComplexConjugate

/-- time in `[0, T]` and probability together -/
noncomputable def strip {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (T : ℝ) : Measure (ℝ × Ω) :=
  (volume.restrict (Icc (0 : ℝ) T)).prod μ

instance {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (T : ℝ) : IsFiniteMeasure (strip μ T) := by
  unfold strip; infer_instance

/-- Random paths `x i` with the rates `a i` and a noise `w i` that is white in time with the covariance `2 q δ(t - t')`, on `[0, T]`.
The past up to the time `t` is `𝓕 t`. -/
structure Driven {Ω ι : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) (T : ℝ) (𝓕 : ℝ → MeasurableSpace Ω)
    (x w : ι → ℝ → Ω → ℂ) (a : ι → ℝ × Ω → ℂ) (q : ι → ι → ℂ) : Prop where
  measurable_w : ∀ i, Measurable fun z : ℝ × Ω => w i z.1 z.2
  measurable_a : ∀ i, Measurable (a i)
  path : ∀ i, ∀ᵐ ω ∂μ, ∀ t, 0 ≤ t →
    IntervalIntegrable (fun s => a i (s, ω)) volume 0 t ∧ x i t ω = x i 0 ω + (∫ s in (0 : ℝ)..t, a i (s, ω)) + w i t ω
  integrable_a : ∀ i, Integrable (a i) (strip μ T)
  integrable_ax : ∀ i j, Integrable (fun z => a i z * conj (x j z.1 z.2)) (strip μ T)
  memLp_x : ∀ i t, 0 ≤ t → t ≤ T → MemLp (x i t) 2 μ
  adapted_a : ∀ i t, Measurable[𝓕 t] fun ω => a i (t, ω)
  adapted_x : ∀ i, Measurable[𝓕 0] (x i 0)
  noise_indep : ∀ i t, 0 ≤ t → t ≤ T → Indep (MeasurableSpace.comap (fun ω => w i T ω - w i t ω) inferInstance) (𝓕 t) μ
  noise_memLp : ∀ i t, 0 ≤ t → t ≤ T → MemLp (fun ω => w i T ω - w i t ω) 2 μ
  noise_mean : ∀ i t, 0 ≤ t → t ≤ T → ∫ ω, (w i T ω - w i t ω) ∂μ = 0
  noise_cov : ∀ i j t, 0 ≤ t → t ≤ T →
    ∫ ω, (w i T ω - w i t ω) * conj (w j T ω - w j t ω) ∂μ = (2 * (T - t) : ℝ) * q i j

namespace Driven

variable {Ω ι : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {T : ℝ} {𝓕 : ℝ → MeasurableSpace Ω}
  {x w : ι → ℝ → Ω → ℂ} {a : ι → ℝ × Ω → ℂ} {q : ι → ι → ℂ} (D : Driven μ T 𝓕 x w a q)
include D

omit [IsProbabilityMeasure μ] in
lemma noise_zero (i : ι) : ∀ᵐ ω ∂μ, w i 0 ω = 0 := by
  filter_upwards [D.path i] with ω hω
  have := (hω 0 le_rfl).2
  rw [intervalIntegral.integral_same, add_zero] at this
  linear_combination -this

omit [IsProbabilityMeasure μ] in
/-- the path shifted by the noise that is still to come is an integral in time -/
lemma shifted (hT : 0 ≤ T) (i : ι) : ∀ᵐ ω ∂μ, IntervalIntegrable (fun t => a i (t, ω)) volume 0 T ∧
    ∀ t, 0 ≤ t → t ≤ T → x i t ω + (w i T ω - w i t ω) =
      (x i 0 ω + (w i T ω - w i 0 ω)) + ∫ s in (0 : ℝ)..t, a i (s, ω) := by
  filter_upwards [D.path i, D.noise_zero i] with ω hω h0
  refine ⟨(hω T hT).1, fun t ht _ => ?_⟩
  rw [(hω t ht).2, h0]; ring

omit [IsProbabilityMeasure μ] in
lemma measurable_future (i : ι) : Measurable fun z : ℝ × Ω => w i T z.2 - w i z.1 z.2 :=
  ((D.measurable_w i).comp (measurable_const.prodMk measurable_snd)).sub (D.measurable_w i)

lemma integral_norm_future_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ T) (i : ι) :
    ∫ ω, ‖w i T ω - w i t ω‖ ∂μ ≤ 1 + 2 * T * ‖q i i‖ := by
  have h2 := D.noise_memLp i t h0 h1
  have h3 : ((∫ ω, ‖w i T ω - w i t ω‖ ^ 2 ∂μ : ℝ) : ℂ) = (2 * (T - t) : ℝ) * q i i := by
    rw [← D.noise_cov i i t h0 h1, ← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h4 : ∫ ω, ‖w i T ω - w i t ω‖ ^ 2 ∂μ ≤ 2 * T * ‖q i i‖ := by
    calc _ ≤ ‖((∫ ω, ‖w i T ω - w i t ω‖ ^ 2 ∂μ : ℝ) : ℂ)‖ := by rw [Complex.norm_real]; exact le_abs_self _
      _ = 2 * (T - t) * ‖q i i‖ := by
        rw [h3, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      _ ≤ _ := by gcongr; linarith
  have i2 : Integrable (fun ω => ‖w i T ω - w i t ω‖ ^ 2) μ := h2.norm.integrable_sq
  calc _ ≤ ∫ ω, (1 + ‖w i T ω - w i t ω‖ ^ 2) ∂μ := by
        refine integral_mono (h2.integrable (by norm_num)).norm ((integrable_const _).add i2) fun ω => ?_
        simp only
        nlinarith [sq_nonneg (‖w i T ω - w i t ω‖ - 1), norm_nonneg (w i T ω - w i t ω)]
    _ = 1 + ∫ ω, ‖w i T ω - w i t ω‖ ^ 2 ∂μ := by rw [integral_add (integrable_const _) i2]; simp
    _ ≤ _ := by gcongr

omit [IsProbabilityMeasure μ] in
lemma indepFun_future {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ T) {Z : Ω → ℂ} (hZ : Measurable[𝓕 t] Z) (i : ι) :
    IndepFun Z (fun ω => w i T ω - w i t ω) μ := by
  rw [IndepFun_iff_Indep]
  exact indep_of_indep_of_le_left (D.noise_indep i t h0 h1).symm hZ.comap_le

/-- a variable of the past times the future noise has the average zero -/
lemma averages_mul_future {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ T) {Z : Ω → ℂ} (hZ : Measurable[𝓕 t] Z) (hZi : Integrable Z μ) (i : ι) :
    Averages μ (fun ω => Z ω * conj (w i T ω - w i t ω)) 0 := by
  have hind : IndepFun Z (fun ω => conj (w i T ω - w i t ω)) μ :=
    (D.indepFun_future h0 h1 hZ i).comp measurable_id Complex.continuous_conj.measurable
  have hi : Integrable (fun ω => conj (w i T ω - w i t ω)) μ := integrable_conj ((D.noise_memLp i t h0 h1).integrable (by norm_num))
  refine ⟨hind.integrable_mul hZi hi, ?_⟩
  rw [hind.integral_fun_mul_eq_mul_integral hZi.1 hi.1, integral_conj, D.noise_mean i t h0 h1, map_zero, mul_zero]

/-- the rate of a path times the future noise has the average zero over time and probability -/
lemma averages_rate_future (i j : ι) : Averages (strip μ T) (fun z => a i z * conj (w j T z.2 - w j z.1 z.2)) 0 := by
  have hr := D.integrable_a i
  have hsec : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) T)), t ∈ Icc (0 : ℝ) T ∧ Integrable (fun ω => a i (t, ω)) μ :=
    (ae_restrict_mem measurableSet_Icc).and (Integrable.prod_right_ae hr)
  have hav : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) T)), Averages μ (fun ω => a i (t, ω) * conj (w j T ω - w j t ω)) 0 := by
    filter_upwards [hsec] with t ht using D.averages_mul_future ht.1.1 ht.1.2 (D.adapted_a i t) ht.2 j
  have hm : AEStronglyMeasurable (fun z => a i z * conj (w j T z.2 - w j z.1 z.2)) (strip μ T) :=
    ((D.measurable_a i).mul (Complex.continuous_conj.measurable.comp (D.measurable_future j))).aestronglyMeasurable
  have hi : Integrable (fun z => a i z * conj (w j T z.2 - w j z.1 z.2)) (strip μ T) := by
    refine (integrable_prod_iff hm).2 ⟨hav.mono fun t ht => ht.1, ?_⟩
    have hb : Integrable (fun t => ∫ ω, ‖a i (t, ω)‖ ∂μ) (volume.restrict (Icc (0 : ℝ) T)) := hr.integral_norm_prod_left
    refine (hb.mul_const (1 + 2 * T * ‖q j j‖)).mono' hm.norm.integral_prod_right' ?_
    filter_upwards [hsec] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun ω => norm_nonneg _)]
    simp only [norm_mul, RCLike.norm_conj]
    have hind := (D.indepFun_future ht.1.1 ht.1.2 (D.adapted_a i t) j).comp measurable_norm measurable_norm
    have he := hind.integral_fun_mul_eq_mul_integral ht.2.norm.1 ((D.noise_memLp j t ht.1.1 ht.1.2).integrable (by norm_num)).norm.1
    simp only [Function.comp_apply] at he
    rw [he]
    gcongr
    exact D.integral_norm_future_le ht.1.1 ht.1.2 j
  refine ⟨hi, ?_⟩
  have h1 : ∫ z, a i z * conj (w j T z.2 - w j z.1 z.2) ∂(strip μ T) =
      ∫ t in Icc (0 : ℝ) T, ∫ ω, a i (t, ω) * conj (w j T ω - w j t ω) ∂μ := integral_prod _ hi
  rw [h1, integral_congr_ae (hav.mono fun t ht => ht.2)]
  simp

/-- the product of the shifted paths at the time `0` -/
lemma averages_start (hT : 0 ≤ T) (i j : ι) :
    Averages μ (fun ω => (x i 0 ω + (w i T ω - w i 0 ω)) * conj (x j 0 ω + (w j T ω - w j 0 ω)))
      ((∫ ω, x i 0 ω * conj (x j 0 ω) ∂μ) + 2 * T * q i j) := by
  have hx := fun j => D.memLp_x j 0 le_rfl hT
  have hu := fun j => D.noise_memLp j 0 le_rfl hT
  have e1 := D.averages_mul_future le_rfl hT (D.adapted_x i) ((hx i).integrable (by norm_num)) j
  have e2 := (D.averages_mul_future le_rfl hT (D.adapted_x j) ((hx j).integrable (by norm_num)) i).star
  have e0 : Averages μ (fun ω => x i 0 ω * conj (x j 0 ω)) _ := ⟨integrable_mul_star (hx i) (hx j), rfl⟩
  have e3 : Averages μ (fun ω => (w i T ω - w i 0 ω) * conj (w j T ω - w j 0 ω)) (2 * T * q i j) := by
    refine ⟨integrable_mul_star (hu i) (hu j), ?_⟩
    rw [D.noise_cov i j 0 le_rfl hT]; push_cast; ring
  refine ((e0.add e1).add (e2.add e3)).congr (fun ω => ?_) ?_
  · simp only [map_add, map_mul, Complex.conj_conj]; ring
  · simp

/-- **The product rule in the average**: the covariance changes by the averages of the rates and by the noise. -/
theorem covariance (hT : 0 ≤ T) (i j : ι) :
    ∫ ω, x i T ω * conj (x j T ω) ∂μ = (∫ ω, x i 0 ω * conj (x j 0 ω) ∂μ) + 2 * T * q i j +
      ((∫ z, a i z * conj (x j z.1 z.2) ∂(strip μ T)) + conj (∫ z, a j z * conj (x i z.1 z.2) ∂(strip μ T))) := by
  set X : ι → ℝ × Ω → ℂ := fun j z => x j z.1 z.2 + (w j T z.2 - w j z.1 z.2) with hX
  set H : ℝ × Ω → ℂ := fun z => conj (a j z) * X i z + conj (X j z) * a i z with hH
  have a1 : Averages (strip μ T) (fun z => a i z * conj (x j z.1 z.2)) _ := ⟨D.integrable_ax i j, rfl⟩
  have a2 : Averages (strip μ T) (fun z => a j z * conj (x i z.1 z.2)) _ := ⟨D.integrable_ax j i, rfl⟩
  have aH : Averages (strip μ T) H ((∫ z, a i z * conj (x j z.1 z.2) ∂(strip μ T)) +
      conj (∫ z, a j z * conj (x i z.1 z.2) ∂(strip μ T))) := by
    refine ((a1.add a2.star).add ((D.averages_rate_future i j).add (D.averages_rate_future j i).star)).congr (fun z => ?_) ?_
    · simp only [hH, hX, map_add, map_mul, Complex.conj_conj]; ring
    · simp
  -- the product rule, path by path
  have path : ∀ᵐ ω ∂μ, ∫ t in Icc (0 : ℝ) T, H (t, ω) = x i T ω * conj (x j T ω) - X i (0, ω) * conj (X j (0, ω)) := by
    filter_upwards [D.shifted hT i, D.shifted hT j] with ω h1 h2
    have h3 := (integral_conj_mul_primitive (a := fun t => a j (t, ω)) (b := fun t => a i (t, ω))
      (u := fun t => X j (t, ω)) (v := fun t => X i (t, ω)) hT h2.1 h1.1 (fun t h0 h1' => h2.2 t h0 h1')
      (fun t h0 h1' => h1.2 t h0 h1')).2
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT, h3]
    simp only [hX, sub_self, add_zero]
    ring
  have iend := integrable_mul_star (D.memLp_x i T hT le_rfl) (D.memLp_x j T hT le_rfl)
  have hs := D.averages_start hT i j
  have hprod : ∫ z, H z ∂(strip μ T) = ∫ ω, (∫ t in Icc (0 : ℝ) T, H (t, ω)) ∂μ := integral_prod_symm _ aH.1
  rw [← aH.2, hprod, integral_congr_ae path, integral_sub iend hs.1, hs.2]
  ring

end Driven

end PlasmaEchoes
