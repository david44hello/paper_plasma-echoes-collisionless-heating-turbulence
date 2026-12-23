-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEchoes.Defs

@[expose] public section

/-!
# Integrals over the half line, and the closed form in terms of them
-/

namespace PlasmaEchoes

open Filter Set MeasureTheory
open scoped Topology

/-- `∫₀^∞ x^k e^(-l x - x²) dx` -/
noncomputable def halfMoment (l : ℝ) (k : ℕ) : ℝ := ∫ x in Ioi (0 : ℝ), x ^ k * Real.exp (-l * x - x ^ 2)

lemma integrableOn_halfMoment {l : ℝ} (hl : 0 ≤ l) (k : ℕ) :
    IntegrableOn (fun x : ℝ => x ^ k * Real.exp (-l * x - x ^ 2)) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_sq (b := 1) one_pos (s := (k : ℝ)) (by have := Nat.cast_nonneg (α := ℝ) k; linarith)
  refine Integrable.mono' h (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx' : (0 : ℝ) < x := hx
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.rpow_natCast]
  have : Real.exp (-l * x - x ^ 2) ≤ Real.exp (-1 * x ^ 2) := Real.exp_le_exp.2 (by nlinarith [mul_nonneg hl hx'.le])
  gcongr

lemma halfMoment_pos {l : ℝ} (hl : 0 ≤ l) (k : ℕ) : 0 < halfMoment l k := by
  unfold halfMoment
  rw [setIntegral_pos_iff_support_of_nonneg_ae]
  · have : Function.support (fun x : ℝ => x ^ k * Real.exp (-l * x - x ^ 2)) ∩ Ioi 0 = Ioi 0 := by
      ext x
      simp only [mem_inter_iff, Function.mem_support, mem_Ioi, and_iff_right_iff_imp]
      intro hx; positivity
    rw [this]; simp
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx' : (0 : ℝ) < x := hx
    simp only [Pi.zero_apply]; positivity
  · exact integrableOn_halfMoment hl k

lemma tendsto_pow_mul_gauss {l : ℝ} (hl : 0 ≤ l) (k : ℕ) :
    Tendsto (fun x : ℝ => x ^ k * Real.exp (-l * x - x ^ 2)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k) ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx using by positivity
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have : Real.exp (-l * x - x ^ 2) ≤ Real.exp (-x) :=
      Real.exp_le_exp.2 (by nlinarith [mul_nonneg hl (zero_le_one.trans hx)])
    have hx0 : (0 : ℝ) ≤ x := zero_le_one.trans hx
    gcongr

lemma hasDerivAt_gauss (l x : ℝ) :
    HasDerivAt (fun x : ℝ => Real.exp (-l * x - x ^ 2)) (-(l + 2 * x) * Real.exp (-l * x - x ^ 2)) x := by
  have h1 : HasDerivAt (fun x : ℝ => -l * x - x ^ 2) (-l * 1 - 2 * x) x := by
    have := ((hasDerivAt_id x).const_mul (-l)).fun_sub (hasDerivAt_pow 2 x)
    simpa using this
  convert h1.exp using 1
  ring

/-- `1 = l J₀ + 2 J₁` -/
lemma halfMoment_zero {l : ℝ} (hl : 0 ≤ l) : l * halfMoment l 0 + 2 * halfMoment l 1 = 1 := by
  have h0 := integrableOn_halfMoment hl 0
  have h1 := integrableOn_halfMoment hl 1
  have hF := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (f := fun x : ℝ => Real.exp (-l * x - x ^ 2))
    (f' := fun x => -(l * (x ^ 0 * Real.exp (-l * x - x ^ 2)) + 2 * (x ^ 1 * Real.exp (-l * x - x ^ 2)))) (m := 0)
    (fun x _ => by convert hasDerivAt_gauss l x using 1; ring)
    (((h0.const_mul l).fun_add (h1.const_mul 2)).fun_neg) (by simpa using tendsto_pow_mul_gauss hl 0)
  rw [integral_neg, integral_add (h0.const_mul l) (h1.const_mul 2), integral_const_mul, integral_const_mul] at hF
  simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, Real.exp_zero, zero_sub] at hF
  unfold halfMoment
  linarith

/-- `(k + 1) J_k = l J_{k+1} + 2 J_{k+2}` -/
lemma halfMoment_succ {l : ℝ} (hl : 0 ≤ l) (k : ℕ) :
    ((k : ℝ) + 1) * halfMoment l k = l * halfMoment l (k + 1) + 2 * halfMoment l (k + 2) := by
  have h0 := integrableOn_halfMoment hl k
  have h1 := integrableOn_halfMoment hl (k + 1)
  have h2 := integrableOn_halfMoment hl (k + 2)
  have hF := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (f := fun x : ℝ => x ^ (k + 1) * Real.exp (-l * x - x ^ 2))
    (f' := fun x => ((k : ℝ) + 1) * (x ^ k * Real.exp (-l * x - x ^ 2)) - (l * (x ^ (k + 1) * Real.exp (-l * x - x ^ 2)) +
      2 * (x ^ (k + 2) * Real.exp (-l * x - x ^ 2)))) (m := 0)
    (fun x _ => by
      have := (hasDerivAt_pow (k + 1) x).mul (hasDerivAt_gauss l x)
      convert this using 1
      rw [Nat.add_sub_cancel]; push_cast; ring)
    ((h0.const_mul _).sub ((h1.const_mul l).add (h2.const_mul 2))) (tendsto_pow_mul_gauss hl (k + 1))
  rw [integral_sub (h0.const_mul _) ((h1.const_mul l).fun_add (h2.const_mul 2)), integral_add (h1.const_mul l) (h2.const_mul 2),
    integral_const_mul, integral_const_mul, integral_const_mul] at hF
  simp only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, zero_pow, zero_mul, sub_zero] at hF
  unfold halfMoment
  linarith

/-! ### The constants -/

section Constants
variable {ω₀ γ D : ℝ}

/-- `A₊` -/
noncomputable def ampPlus (ω₀ γ D : ℝ) : ℝ := 1 / (ω₀ * (1 - limitReflection γ D))
/-- `A₋` -/
noncomputable def ampMinus (ω₀ γ D : ℝ) : ℝ := limitReflection γ D / (ω₀ * (1 - limitReflection γ D))

lemma root_pos (hγ : 0 < γ) (hD : 0 ≤ D) : 0 < √(γ * (γ + 2 * D)) ∧ √(γ * (γ + 2 * D)) ^ 2 = γ * (γ + 2 * D) :=
  ⟨by positivity, Real.sq_sqrt (by positivity)⟩

lemma limitReflection_mem (hγ : 0 < γ) (hD : 0 ≤ D) : 0 ≤ limitReflection γ D ∧ limitReflection γ D < 1 := by
  have hq := (root_pos hγ hD).1
  unfold limitReflection
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one (by positivity)]; linarith

lemma amp_formula (hω : 0 < ω₀) (hγ : 0 < γ) (hD : 0 ≤ D) :
    ampPlus ω₀ γ D = (γ + D + √(γ * (γ + 2 * D))) / (ω₀ * (γ + √(γ * (γ + 2 * D)))) ∧
      ampMinus ω₀ γ D = D / (ω₀ * (γ + √(γ * (γ + 2 * D)))) := by
  have hq := (root_pos hγ hD).1
  have h1 : 1 - limitReflection γ D = (γ + √(γ * (γ + 2 * D))) / (γ + D + √(γ * (γ + 2 * D))) := by
    unfold limitReflection; field_simp; ring
  unfold ampPlus ampMinus
  rw [h1]
  unfold limitReflection
  constructor <;> field_simp

lemma decayRate_pos (hω : 0 < ω₀) (hγ : 0 < γ) (hD : 0 ≤ D) : 0 < decayRate ω₀ γ D := by
  have hq := (root_pos hγ hD).1
  unfold decayRate; positivity

lemma omega_mul_decayRate (hω : 0 < ω₀) : ω₀ * decayRate ω₀ γ D = 2 * √(γ * (γ + 2 * D)) := by
  unfold decayRate; field_simp

lemma amp_pos' (hω : 0 < ω₀) (hγ : 0 < γ) (hD : 0 ≤ D) : 0 < ampPlus ω₀ γ D ∧ 0 ≤ ampMinus ω₀ γ D := by
  have hq := (root_pos hγ hD).1
  rw [(amp_formula hω hγ hD).1, (amp_formula hω hγ hD).2]
  constructor <;> positivity

/-- the jump at `0` -/
lemma amp_jump (hω : 0 < ω₀) (hγ : 0 < γ) (hD : 0 ≤ D) : ω₀ * (ampPlus ω₀ γ D - ampMinus ω₀ γ D) = 1 := by
  have hq := (root_pos hγ hD).1
  rw [(amp_formula hω hγ hD).1, (amp_formula hω hγ hD).2]
  field_simp; ring

/-- the two linear relations of the amplitudes -/
lemma amp_relations (hω : 0 < ω₀) (hγ : 0 < γ) (hD : 0 ≤ D) :
    (2 * γ + 2 * D - ω₀ * decayRate ω₀ γ D) * ampPlus ω₀ γ D = 2 * D * ampMinus ω₀ γ D ∧
      (2 * γ + 2 * D + ω₀ * decayRate ω₀ γ D) * ampMinus ω₀ γ D = 2 * D * ampPlus ω₀ γ D := by
  obtain ⟨hq, hq2⟩ := root_pos hγ hD
  rw [omega_mul_decayRate hω, (amp_formula hω hγ hD).1, (amp_formula hω hγ hD).2]
  set q := √(γ * (γ + 2 * D))
  constructor
  · rw [mul_div_assoc', mul_div_assoc']
    congr 1
    linear_combination (-2) * hq2
  · rw [mul_div_assoc', mul_div_assoc']
    congr 1
    ring

lemma amp_sum (hω : 0 < ω₀) (hγ : 0 < γ) (hD : 0 ≤ D) : ampPlus ω₀ γ D + ampMinus ω₀ γ D = √(1 + 2 * D / γ) / ω₀ := by
  obtain ⟨hq, hq2⟩ := root_pos hγ hD
  have h1 : √(1 + 2 * D / γ) = √(γ * (γ + 2 * D)) / γ := by
    rw [eq_div_iff hγ.ne', ← Real.sqrt_sq hγ.le, ← Real.sqrt_mul (by positivity), Real.sqrt_sq hγ.le]
    congr 1; field_simp
  rw [h1, (amp_formula hω hγ hD).1, (amp_formula hω hγ hD).2]
  set q := √(γ * (γ + 2 * D))
  field_simp
  linear_combination -hq2

end Constants

/-! ### The closed form -/

lemma hermiteWave_mul (m n : ℕ) (x : ℝ) : hermiteWave m x * hermiteWave n x =
    x ^ (m + n) * Real.exp (-x ^ 2) / (√(m.factorial : ℝ) * √(n.factorial : ℝ)) := by
  unfold hermiteWave
  have : Real.exp (-x ^ 2) = Real.exp (-x ^ 2 / 2) * Real.exp (-x ^ 2 / 2) := by rw [← Real.exp_add]; ring_nf
  rw [this, pow_add]; field_simp

section
variable {ω₀ γ D : ℝ}

lemma density_right (m n : ℕ) {x : ℝ} (hx : 0 < x) : kineticDensity ω₀ γ D x * hermiteWave m x * hermiteWave n x =
    ampPlus ω₀ γ D / (√(m.factorial : ℝ) * √(n.factorial : ℝ)) * (x ^ (m + n) * Real.exp (-decayRate ω₀ γ D * x - x ^ 2)) := by
  rw [mul_assoc, hermiteWave_mul, kineticDensity, if_pos hx,
    show -decayRate ω₀ γ D * x - x ^ 2 = -decayRate ω₀ γ D * x + -x ^ 2 by ring, Real.exp_add]; unfold ampPlus; ring

lemma density_left (m n : ℕ) {x : ℝ} (hx : 0 < x) : kineticDensity ω₀ γ D (-x) * hermiteWave m (-x) * hermiteWave n (-x) =
    (-1) ^ (m + n) * ampMinus ω₀ γ D / (√(m.factorial : ℝ) * √(n.factorial : ℝ)) * (x ^ (m + n) * Real.exp (-decayRate ω₀ γ D * x - x ^ 2)) := by
  rw [mul_assoc, hermiteWave_mul, kineticDensity, if_neg (by linarith),
    show -decayRate ω₀ γ D * x - x ^ 2 = -decayRate ω₀ γ D * x + -x ^ 2 by ring, Real.exp_add, neg_pow x, neg_sq,
    show decayRate ω₀ γ D * -x = -decayRate ω₀ γ D * x by ring]
  unfold ampMinus; ring

lemma integrable_density_mul (hω : 0 < ω₀) (hγ : 0 < γ) (hD : 0 ≤ D) (m n : ℕ) :
    IntegrableOn (fun x => kineticDensity ω₀ γ D x * hermiteWave m x * hermiteWave n x) (Ioi 0) ∧
      IntegrableOn (fun x => kineticDensity ω₀ γ D (-x) * hermiteWave m (-x) * hermiteWave n (-x)) (Ioi 0) := by
  have h := integrableOn_halfMoment (decayRate_pos hω hγ hD).le (m + n)
  exact ⟨IntegrableOn.congr_fun (h.const_mul _) (fun x hx => (density_right m n hx).symm) measurableSet_Ioi,
    IntegrableOn.congr_fun (h.const_mul _) (fun x hx => (density_left m n hx).symm) measurableSet_Ioi⟩

lemma integral_split {F : ℝ → ℝ} (h1 : IntegrableOn F (Ioi 0)) (h2 : IntegrableOn (fun x => F (-x)) (Ioi 0)) :
    Integrable F ∧ ∫ x, F x = (∫ x in Ioi (0 : ℝ), F x) + ∫ x in Ioi (0 : ℝ), F (-x) := by
  have h3 : IntegrableOn F (Iic 0) := by
    have h4 : IntegrableOn (fun x => F (-x)) (Ici 0) := (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).2 h2
    have h5 := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding (f := fun x => F (-x)) (s := Ici 0)
    have h6 := h5.2 h4
    have h7 : (Neg.neg ⁻¹' Ici (0 : ℝ)) = Iic 0 := by ext x; simp
    rw [h7] at h6
    refine h6.congr (Eventually.of_forall fun x => ?_)
    simp
  refine ⟨?_, ?_⟩
  · rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]; exact h3.union h1
  · have h8 := integral_comp_neg_Ioi (0 : ℝ) F
    rw [neg_zero] at h8
    rw [h8, add_comm, intervalIntegral.integral_Iic_add_Ioi h3 h1]

lemma closedForm_eq (hω : 0 < ω₀) (hγ : 0 < γ) (hD : 0 ≤ D) (Q : ℝ) (m n : ℕ) : closedForm ω₀ γ D Q m n =
    2 * Q * (ampPlus ω₀ γ D + (-1) ^ (m + n) * ampMinus ω₀ γ D) * halfMoment (decayRate ω₀ γ D) (m + n) /
      (√(m.factorial : ℝ) * √(n.factorial : ℝ)) := by
  obtain ⟨h1, h2⟩ := integrable_density_mul hω hγ hD m n
  unfold closedForm
  rw [(integral_split (F := fun x => kineticDensity ω₀ γ D x * hermiteWave m x * hermiteWave n x) h1 h2).2,
    setIntegral_congr_fun measurableSet_Ioi (fun x hx => density_right m n hx),
    setIntegral_congr_fun measurableSet_Ioi (fun x hx => density_left m n hx), integral_const_mul, integral_const_mul]
  unfold halfMoment; ring

lemma closedForm_diag (hω : 0 < ω₀) (hγ : 0 < γ) (hD : 0 ≤ D) (Q : ℝ) (m : ℕ) : closedForm ω₀ γ D Q m m =
    2 * Q * (√(1 + 2 * D / γ) / ω₀) * (halfMoment (decayRate ω₀ γ D) (2 * m) / (m.factorial : ℝ)) := by
  rw [closedForm_eq hω hγ hD, ← amp_sum hω hγ hD, Real.mul_self_sqrt (by positivity), ← two_mul, (even_two_mul m).neg_one_pow]
  ring

end

end PlasmaEchoes
