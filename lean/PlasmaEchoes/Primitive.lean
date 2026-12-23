-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

@[expose] public section

/-!
# The product rule for integrals of integrable functions
-/

namespace PlasmaEchoes

open MeasureTheory Set
open scoped ComplexConjugate Interval

lemma integral_mul_primitive_real {a b : ℝ → ℝ} {T : ℝ} (ha : IntervalIntegrable a volume 0 T)
    (hb : IntervalIntegrable b volume 0 T) (u₀ v₀ : ℝ) :
    ∫ t in (0 : ℝ)..T, (a t * (v₀ + ∫ s in (0 : ℝ)..t, b s) + (u₀ + ∫ s in (0 : ℝ)..t, a s) * b t) =
      (u₀ + ∫ s in (0 : ℝ)..T, a s) * (v₀ + ∫ s in (0 : ℝ)..T, b s) - u₀ * v₀ := by
  have hc : ∀ c : ℝ, AbsolutelyContinuousOnInterval (fun _ : ℝ => c) 0 T := fun c =>
    (contDiff_const (n := 1)).contDiffOn.absolutelyContinuousOnInterval
  have hU := (hc u₀).fun_add (ha.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp))
  have hV := (hc v₀).fun_add (hb.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp))
  have h := hU.integral_deriv_mul_eq_sub hV
  simp only [intervalIntegral.integral_same, add_zero] at h
  rw [← h]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [ha.ae_hasDerivAt_integral, hb.ae_hasDerivAt_integral] with x h1 h2 hx
  have hx' := uIoc_subset_uIcc hx
  rw [((h1 hx' 0 left_mem_uIcc).const_add u₀).deriv, ((h2 hx' 0 left_mem_uIcc).const_add v₀).deriv]

/-- If `u' = a` and `v' = b` in the integrated sense on `[0, T]`, then `(ū v)' = ā v + ū b` in the integrated sense. -/
lemma integral_conj_mul_primitive {a b u v : ℝ → ℂ} {T : ℝ} (hT : 0 ≤ T) (ha : IntervalIntegrable a volume 0 T)
    (hb : IntervalIntegrable b volume 0 T) (hu : ∀ t, 0 ≤ t → t ≤ T → u t = u 0 + ∫ s in (0 : ℝ)..t, a s)
    (hv : ∀ t, 0 ≤ t → t ≤ T → v t = v 0 + ∫ s in (0 : ℝ)..t, b s) :
    IntervalIntegrable (fun t => conj (a t) * v t + conj (u t) * b t) volume 0 T ∧
    ∫ t in (0 : ℝ)..T, (conj (a t) * v t + conj (u t) * b t) = conj (u T) * v T - conj (u 0) * v 0 := by
  have cont : ∀ {c w : ℝ → ℂ}, IntervalIntegrable c volume 0 T →
      (∀ t, 0 ≤ t → t ≤ T → w t = w 0 + ∫ s in (0 : ℝ)..t, c s) → ContinuousOn w [[0, T]] := by
    intro c w hc hw
    have h1 : ContinuousOn (fun t => w 0 + ∫ s in (0 : ℝ)..t, c s) [[0, T]] :=
      continuousOn_const.add (intervalIntegral.continuousOn_primitive_interval' hc left_mem_uIcc)
    refine h1.congr fun t ht => ?_
    rw [uIcc_of_le hT] at ht
    exact hw t ht.1 ht.2
  have hacj : IntervalIntegrable (fun t => conj (a t)) volume 0 T :=
    ⟨(Complex.conjCLE.toContinuousLinearMap.integrable_comp ha.1), (Complex.conjCLE.toContinuousLinearMap.integrable_comp ha.2)⟩
  have hint : IntervalIntegrable (fun t => conj (a t) * v t + conj (u t) * b t) volume 0 T :=
    (hacj.mul_continuousOn (cont hb hv)).add (hb.continuousOn_mul (Complex.continuous_conj.comp_continuousOn (cont ha hu)))
  refine ⟨hint, ?_⟩
  have re_int : ∀ {c : ℝ → ℂ}, IntervalIntegrable c volume 0 T → IntervalIntegrable (fun t => (c t).re) volume 0 T :=
    fun hc => ⟨hc.1.re, hc.2.re⟩
  have im_int : ∀ {c : ℝ → ℂ}, IntervalIntegrable c volume 0 T → IntervalIntegrable (fun t => (c t).im) volume 0 T :=
    fun hc => ⟨hc.1.im, hc.2.im⟩
  have sub_int : ∀ {c : ℝ → ℂ}, IntervalIntegrable c volume 0 T → ∀ t, 0 ≤ t → t ≤ T → IntervalIntegrable c volume 0 t :=
    fun hc t h0 h1 => hc.mono_set (by rw [uIcc_of_le hT, uIcc_of_le h0]; exact Icc_subset_Icc_right h1)
  have re_eq : ∀ {c w : ℝ → ℂ}, IntervalIntegrable c volume 0 T → (∀ t, 0 ≤ t → t ≤ T → w t = w 0 + ∫ s in (0 : ℝ)..t, c s) →
      ∀ t, 0 ≤ t → t ≤ T → (w t).re = (w 0).re + ∫ s in (0 : ℝ)..t, (c s).re := by
    intro c w hc hw t h0 h1
    have := Complex.reCLM.intervalIntegral_comp_comm (sub_int hc t h0 h1)
    simp only [Complex.reCLM_apply] at this
    rw [hw t h0 h1, Complex.add_re, this]
  have im_eq : ∀ {c w : ℝ → ℂ}, IntervalIntegrable c volume 0 T → (∀ t, 0 ≤ t → t ≤ T → w t = w 0 + ∫ s in (0 : ℝ)..t, c s) →
      ∀ t, 0 ≤ t → t ≤ T → (w t).im = (w 0).im + ∫ s in (0 : ℝ)..t, (c s).im := by
    intro c w hc hw t h0 h1
    have := Complex.imCLM.intervalIntegral_comp_comm (sub_int hc t h0 h1)
    simp only [Complex.imCLM_apply] at this
    rw [hw t h0 h1, Complex.add_im, this]
  -- the real product rule in the form that is used four times
  have real_rule : ∀ {a' b' u' v' : ℝ → ℝ}, IntervalIntegrable a' volume 0 T → IntervalIntegrable b' volume 0 T →
      (∀ t, 0 ≤ t → t ≤ T → u' t = u' 0 + ∫ s in (0 : ℝ)..t, a' s) → (∀ t, 0 ≤ t → t ≤ T → v' t = v' 0 + ∫ s in (0 : ℝ)..t, b' s) →
      IntervalIntegrable (fun t => a' t * v' t + u' t * b' t) volume 0 T ∧
      ∫ t in (0 : ℝ)..T, (a' t * v' t + u' t * b' t) = u' T * v' T - u' 0 * v' 0 := by
    intro a' b' u' v' ha' hb' hu' hv'
    have cont' : ∀ {c w : ℝ → ℝ}, IntervalIntegrable c volume 0 T →
        (∀ t, 0 ≤ t → t ≤ T → w t = w 0 + ∫ s in (0 : ℝ)..t, c s) → ContinuousOn w [[0, T]] := by
      intro c w hc hw
      have h1 : ContinuousOn (fun t => w 0 + ∫ s in (0 : ℝ)..t, c s) [[0, T]] :=
        continuousOn_const.add (intervalIntegral.continuousOn_primitive_interval' hc left_mem_uIcc)
      refine h1.congr fun t ht => ?_
      rw [uIcc_of_le hT] at ht
      exact hw t ht.1 ht.2
    refine ⟨(ha'.mul_continuousOn (cont' hb' hv')).add (hb'.continuousOn_mul (cont' ha' hu')), ?_⟩
    rw [hu' T hT le_rfl, hv' T hT le_rfl, ← integral_mul_primitive_real ha' hb']
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hT] at ht
    simp only
    rw [hu' t ht.1 ht.2, hv' t ht.1 ht.2]
  obtain ⟨i1, r1⟩ := real_rule (re_int ha) (re_int hb) (re_eq ha hu) (re_eq hb hv)
  obtain ⟨i2, r2⟩ := real_rule (im_int ha) (im_int hb) (im_eq ha hu) (im_eq hb hv)
  obtain ⟨i3, r3⟩ := real_rule (re_int ha) (im_int hb) (re_eq ha hu) (im_eq hb hv)
  obtain ⟨i4, r4⟩ := real_rule (im_int ha) (re_int hb) (im_eq ha hu) (re_eq hb hv)
  apply Complex.ext
  · have h := Complex.reCLM.intervalIntegral_comp_comm hint
    simp only [Complex.reCLM_apply] at h
    rw [← h]
    have : ∀ t, (conj (a t) * v t + conj (u t) * b t).re =
        ((a t).re * (v t).re + (u t).re * (b t).re) + ((a t).im * (v t).im + (u t).im * (b t).im) := by
      intro t; simp; ring
    simp only [this]
    rw [intervalIntegral.integral_add i1 i2, r1, r2]
    simp; ring
  · have h := Complex.imCLM.intervalIntegral_comp_comm hint
    simp only [Complex.imCLM_apply] at h
    rw [← h]
    have : ∀ t, (conj (a t) * v t + conj (u t) * b t).im =
        ((a t).re * (v t).im + (u t).re * (b t).im) - ((a t).im * (v t).re + (u t).im * (b t).re) := by
      intro t; simp; ring
    simp only [this]
    rw [intervalIntegral.integral_sub i3 i4, r3, r4]
    simp; ring

end PlasmaEchoes
