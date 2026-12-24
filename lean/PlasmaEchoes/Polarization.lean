-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEchoes.Defs

@[expose] public section

/-!
# The polarization identities for the Hermite flux
-/

namespace PlasmaEchoes

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology ComplexConjugate

lemma enorm_sq_eq (z : ℂ) : ‖z‖ₑ ^ 2 = ENNReal.ofReal (‖z‖ ^ 2) := by
  rw [← ofReal_norm_eq_enorm, ENNReal.ofReal_pow (norm_nonneg _)]

/-- finite variance as an `L²` statement -/
lemma memLp_two_of_lintegral {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ} (hf : AEStronglyMeasurable f μ)
    (h : ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ < ∞) : MemLp f 2 μ := by
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num) hf]
  simpa using h

lemma toReal_lintegral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ} (hf : AEStronglyMeasurable f μ) :
    (∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ).toReal = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [integral_eq_lintegral_of_nonneg_ae (f := fun x => ‖f x‖ ^ 2) (Eventually.of_forall fun x => by positivity) (hf.norm.pow 2)]
  simp only [enorm_sq_eq]

lemma integrable_conj_mul {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => conj (f x) * g x) μ :=
  MemLp.integrable_mul (p := 2) (q := 2) hf.star hg

namespace Plasma

variable (P : Plasma) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {u : Ω → ℕ → Mode → ℂ}

lemma sign_sq {k : Mode} (hk : P.kpar k ≠ 0) : ((SignType.sign (P.kpar k) : ℝ)) ^ 2 = 1 := by
  rcases lt_or_gt_of_ne hk with h | h
  · simp [sign_neg h]
  · simp [sign_pos h]

lemma norm_rotated {k : Mode} (hk : P.kpar k ≠ 0) (w : ℕ → Mode → ℂ) (m : ℕ) : ‖P.rotated w m k‖ = ‖w m k‖ := by
  have h1 : |(SignType.sign (P.kpar k) : ℝ)| = 1 := by
    rcases lt_or_gt_of_ne hk with h | h
    · simp [sign_neg h]
    · simp [sign_pos h]
  simp only [rotated, norm_mul, norm_pow, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, h1, one_pow]

lemma parallelogram {k : Mode} (hk : P.kpar k ≠ 0) (w : ℕ → Mode → ℂ) (m : ℕ) :
    ‖P.polarized 1 w m k‖ ^ 2 + ‖P.polarized (-1) w m k‖ ^ 2 = 1 / 2 * (‖w m k‖ ^ 2 + ‖w (m + 1) k‖ ^ 2) := by
  rw [← P.norm_rotated hk w m, ← P.norm_rotated hk w (m + 1)]
  simp only [polarized, Units.val_one, Int.cast_one, one_mul, Units.val_neg, Int.cast_neg, neg_mul]
  set a := P.rotated w m k
  set b := P.rotated w (m + 1) k
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_div, Complex.normSq_add, map_neg, Complex.normSq_neg]
  simp [Complex.normSq_ofNat]; ring

lemma polarization_diff {k : Mode} (hk : P.kpar k ≠ 0) (w : ℕ → Mode → ℂ) (m : ℕ) :
    |P.kpar k| * (‖P.polarized 1 w m k‖ ^ 2 - ‖P.polarized (-1) w m k‖ ^ 2) =
      - P.kpar k * (conj (w m k) * w (m + 1) k).im := by
  have h2 := P.sign_sq hk
  have habs : |P.kpar k| = (SignType.sign (P.kpar k) : ℝ) * P.kpar k := by rw [sign_mul_self]
  have h3 : ‖P.polarized 1 w m k‖ ^ 2 - ‖P.polarized (-1) w m k‖ ^ 2 =
      (P.rotated w m k * conj (P.rotated w (m + 1) k)).re := by
    simp only [polarized, Units.val_one, Int.cast_one, one_mul, Units.val_neg, Int.cast_neg, neg_mul]
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_div, Complex.normSq_add, map_neg, Complex.normSq_neg]
    simp [Complex.normSq_ofNat]; ring
  set s : ℝ := (SignType.sign (P.kpar k) : ℝ)
  have h4 : P.rotated w m k * conj (P.rotated w (m + 1) k) = -(Complex.I * s) * (w m k * conj (w (m + 1) k)) := by
    simp only [rotated]
    rw [map_mul, map_pow, map_mul, Complex.conj_I, Complex.conj_ofReal]
    have h5 : (Complex.I * (s : ℂ)) ^ m * (-Complex.I * (s : ℂ)) ^ m = 1 := by
      rw [← mul_pow]
      have : Complex.I * (s : ℂ) * (-Complex.I * (s : ℂ)) = ((s ^ 2 : ℝ) : ℂ) := by
        push_cast; linear_combination (-(s : ℂ) ^ 2) * Complex.I_mul_I
      rw [this, h2]; simp
    rw [pow_succ (-Complex.I * (s : ℂ))]
    linear_combination (w m k * conj (w (m + 1) k) * (-Complex.I * s)) * h5
  rw [h3, h4, habs]
  have h6 : (-(Complex.I * (s : ℂ)) * (w m k * conj (w (m + 1) k))).re = - s * (conj (w m k) * w (m + 1) k).im := by
    simp; ring
  rw [h6]
  linear_combination (-P.kpar k * (conj (w m k) * w (m + 1) k).im) * h2

lemma measurable_polarized (hu : ∀ m k, Measurable fun ω => u ω m k) (s : ℤˣ) (m : ℕ) (k : Mode) :
    Measurable fun ω => P.polarized s (u ω) m k := by
  unfold polarized rotated
  have := hu m k
  have := hu (m + 1) k
  fun_prop

lemma lintegral_polarized_add (hu : ∀ m k, Measurable fun ω => u ω m k) (m : ℕ) {k : Mode} (hk : P.kpar k ≠ 0) :
    ∫⁻ ω, ‖P.polarized 1 (u ω) m k‖ₑ ^ 2 ∂μ + ∫⁻ ω, ‖P.polarized (-1) (u ω) m k‖ₑ ^ 2 ∂μ =
      ENNReal.ofReal (1 / 2) * (∫⁻ ω, ‖u ω m k‖ₑ ^ 2 ∂μ + ∫⁻ ω, ‖u ω (m + 1) k‖ₑ ^ 2 ∂μ) := by
  have h1 := P.measurable_polarized hu 1 m k
  have h2 := hu m k
  rw [← lintegral_add_left (by fun_prop), ← lintegral_add_left (by fun_prop), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun ω => ?_
  simp only [enorm_sq_eq]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), P.parallelogram hk, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by norm_num)]

/-- **Theorem 3.1 (1), first half.** The parallelogram sum of the forward and backward fluxes holds in `[0, ∞]`. -/
theorem channel_add_channel (hu : ∀ m k, Measurable fun ω => u ω m k) (m : ℕ) :
    P.channel μ u 1 m + P.channel μ u (-1) m =
      ENNReal.ofReal (1 / 2 * P.vth * √(m + 1 : ℝ)) * (P.parallelVariance μ u m + P.parallelVariance μ u (m + 1)) := by
  have hv := P.vth_pos
  unfold channel parallelVariance
  rw [← ENNReal.tsum_add, ← ENNReal.tsum_add, ← ENNReal.tsum_mul_left,
    ← tsum_subtype_eq_of_support_subset (s := {k : Mode | P.kpar k ≠ 0})]
  · refine tsum_congr fun ⟨k, hk⟩ => ?_
    simp only
    rw [← mul_add, P.lintegral_polarized_add hu m hk, ← mul_add, ← mul_assoc, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 2; ring
  · intro k hk
    by_contra h
    simp only [mem_setOf_eq, not_not] at h
    simp [h] at hk

/-- **Theorem 3.1 (1), second half.** If the adjacent variances weighted with `|k_∥|` are finite, both channels are finite, the
flux sum converges absolutely, and the flux is the difference of the channels. -/
theorem flux_eq_channel_sub (hu : ∀ m k, Measurable fun ω => u ω m k) (m : ℕ)
    (hfin : P.parallelVariance μ u m + P.parallelVariance μ u (m + 1) < ∞) :
    P.channel μ u 1 m < ∞ ∧ P.channel μ u (-1) m < ∞ ∧ Summable (P.fluxMode μ u m) ∧
      P.flux μ u m = (P.channel μ u 1 m).toReal - (P.channel μ u (-1) m).toReal := by
  have hv := P.vth_pos
  have hsum : P.channel μ u 1 m + P.channel μ u (-1) m < ∞ := by
    rw [P.channel_add_channel hu]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin
  have hc1 : P.channel μ u 1 m < ∞ := lt_of_le_of_lt le_self_add hsum
  have hc2 : P.channel μ u (-1) m < ∞ := lt_of_le_of_lt le_add_self hsum
  have var_fin : ∀ n, P.parallelVariance μ u n < ∞ → ∀ k, P.kpar k ≠ 0 → ∫⁻ ω, ‖u ω n k‖ₑ ^ 2 ∂μ < ∞ := by
    intro n hn k hk
    have h1 := lt_of_le_of_lt (ENNReal.le_tsum k) hn
    by_contra h
    rw [not_lt, top_le_iff] at h
    rw [h, ENNReal.mul_top (by simpa using hk)] at h1
    exact lt_irrefl _ h1
  have hm := var_fin m (lt_of_le_of_lt le_self_add hfin)
  have hm1 := var_fin (m + 1) (lt_of_le_of_lt le_add_self hfin)
  -- one mode
  have mode : ∀ k : {k : Mode // P.kpar k ≠ 0}, P.fluxMode μ u m k =
      (ENNReal.ofReal (|P.kpar k| * P.vth * √(m + 1 : ℝ)) * ∫⁻ ω, ‖P.polarized 1 (u ω) m k‖ₑ ^ 2 ∂μ).toReal -
      (ENNReal.ofReal (|P.kpar k| * P.vth * √(m + 1 : ℝ)) * ∫⁻ ω, ‖P.polarized (-1) (u ω) m k‖ₑ ^ 2 ∂μ).toReal := by
    rintro ⟨k, hk⟩
    simp only
    have hL : ∀ s : ℤˣ, (s = 1 ∨ s = -1) → MemLp (fun ω => P.polarized s (u ω) m k) 2 μ := by
      intro s hs
      refine memLp_two_of_lintegral (P.measurable_polarized hu s m k).aestronglyMeasurable ?_
      have h1 : ∫⁻ ω, ‖P.polarized 1 (u ω) m k‖ₑ ^ 2 ∂μ + ∫⁻ ω, ‖P.polarized (-1) (u ω) m k‖ₑ ^ 2 ∂μ < ∞ := by
        rw [P.lintegral_polarized_add hu m hk]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2 ⟨hm k hk, hm1 k hk⟩)
      rcases hs with rfl | rfl
      · exact lt_of_le_of_lt le_self_add h1
      · exact lt_of_le_of_lt le_add_self h1
    have hi : Integrable (fun ω => conj (u ω m k) * u ω (m + 1) k) μ :=
      integrable_conj_mul (memLp_two_of_lintegral (hu m k).aestronglyMeasurable (hm k hk))
        (memLp_two_of_lintegral (hu (m + 1) k).aestronglyMeasurable (hm1 k hk))
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      toReal_lintegral_sq (hL 1 (Or.inl rfl)).aestronglyMeasurable,
      toReal_lintegral_sq (hL (-1) (Or.inr rfl)).aestronglyMeasurable, ← mul_sub,
      ← integral_sub ((hL 1 (Or.inl rfl)).norm.integrable_sq) ((hL (-1) (Or.inr rfl)).norm.integrable_sq)]
    have him : (∫ ω, conj (u ω m k) * u ω (m + 1) k ∂μ).im = ∫ ω, (conj (u ω m k) * u ω (m + 1) k).im ∂μ := by
      have := Complex.imCLM.integral_comp_comm hi
      simpa using this.symm
    rw [fluxMode, him]
    have hd : ∀ ω, |P.kpar k| * (‖P.polarized 1 (u ω) m k‖ ^ 2 - ‖P.polarized (-1) (u ω) m k‖ ^ 2) =
        - P.kpar k * (conj (u ω m k) * u ω (m + 1) k).im := fun ω => P.polarization_diff hk (u ω) m
    calc _ = P.vth * √(m + 1 : ℝ) * ∫ ω, - P.kpar k * (conj (u ω m k) * u ω (m + 1) k).im ∂μ := by
          rw [integral_const_mul]; ring
      _ = P.vth * √(m + 1 : ℝ) * ∫ ω, |P.kpar k| * (‖P.polarized 1 (u ω) m k‖ ^ 2 - ‖P.polarized (-1) (u ω) m k‖ ^ 2) ∂μ := by
          simp only [hd]
      _ = _ := by rw [integral_const_mul]; ring
  have hsupp : Function.support (P.fluxMode μ u m) ⊆ {k : Mode | P.kpar k ≠ 0} := by
    intro k hk h
    simp only [Function.mem_support, fluxMode, h] at hk
    simp at hk
  have s1 := ENNReal.summable_toReal hc1.ne
  have s2 := ENNReal.summable_toReal hc2.ne
  have hs : Summable fun k : {k : Mode // P.kpar k ≠ 0} => P.fluxMode μ u m k := by
    simp only [mode]; exact s1.sub s2
  refine ⟨hc1, hc2, ?_, ?_⟩
  · rw [← (Subtype.val_injective (p := fun k : Mode => P.kpar k ≠ 0)).summable_iff (f := P.fluxMode μ u m)]
    · exact hs
    · intro k hk
      by_contra h
      exact hk ⟨⟨k, hsupp h⟩, rfl⟩
  · unfold flux
    rw [← tsum_subtype_eq_of_support_subset hsupp]
    have hne : ∀ s : ℤˣ, P.channel μ u s m < ∞ → ∀ k : {k : Mode // P.kpar k ≠ 0},
        ENNReal.ofReal (|P.kpar k| * P.vth * √(m + 1 : ℝ)) * ∫⁻ ω, ‖P.polarized s (u ω) m k‖ₑ ^ 2 ∂μ ≠ ∞ :=
      fun s h => ENNReal.ne_top_of_tsum_ne_top h.ne
    unfold channel
    rw [ENNReal.tsum_toReal_eq (hne 1 hc1), ENNReal.tsum_toReal_eq (hne (-1) hc2), ← s1.tsum_sub s2]
    exact tsum_congr mode

end Plasma

end PlasmaEchoes
