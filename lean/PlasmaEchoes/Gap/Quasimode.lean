-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEchoes.Defs

@[expose] public section

/-!
# Quasimodes of the streaming operator on a parity sector

The formal zero modes of `S` have the squares `w` with `(m + 2) w (m + 2) = (m + 1) w m`. They are not summable, but only
logarithmically. Cut off by a tent of length `N = 4 K` they give vectors `x` with `‖S x‖ ≤ ε ‖x‖`. The two starting values of `w`
choose the parity: `w` vanishes on the other one, so both parities are treated at once.
-/

namespace PlasmaEchoes

open Filter Set
open scoped Topology ComplexConjugate ENNReal

namespace Ladder

namespace Quasimode

/-! ### The weight -/

/-- the squares of the formal zero mode with the starting values `a` and `1 - a` -/
noncomputable def weight (a : ℝ) : ℕ → ℝ
  | 0 => a
  | 1 => 1 - a
  | (m + 2) => ((m : ℝ) + 1) / ((m : ℝ) + 2) * weight a m

theorem weight_zero (a : ℝ) : weight a 0 = a := by rw [weight]

theorem weight_one (a : ℝ) : weight a 1 = 1 - a := by rw [weight]

theorem weight_add_two (a : ℝ) (m : ℕ) :
    weight a (m + 2) = ((m : ℝ) + 1) / ((m : ℝ) + 2) * weight a m := by rw [weight]

theorem weight_step (a : ℝ) (m : ℕ) :
    ((m : ℝ) + 2) * weight a (m + 2) = ((m : ℝ) + 1) * weight a m := by
  have hm : (m : ℝ) + 2 ≠ 0 := by positivity
  rw [weight_add_two]
  field_simp

theorem weight_nonneg {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) : ∀ m, 0 ≤ weight a m
  | 0 => by rw [weight_zero]; exact h0
  | 1 => by rw [weight_one]; linarith
  | (m + 2) => by
      rw [weight_add_two]
      exact mul_nonneg (by positivity) (weight_nonneg h0 h1 m)

theorem weight_add_two_le {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) (m : ℕ) :
    weight a (m + 2) ≤ weight a m := by
  have hw := weight_nonneg h0 h1 (m + 2)
  have hs := weight_step a m
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  by_contra h
  have h' : weight a m < weight a (m + 2) := lt_of_not_ge h
  nlinarith [mul_lt_mul_of_pos_left h' (by linarith : (0 : ℝ) < (m : ℝ) + 1)]

theorem weight_shift_le {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) (K m : ℕ) :
    weight a (2 * K + m) ≤ weight a m := by
  induction K with
  | zero => simp
  | succ K ih =>
      have he : 2 * (K + 1) + m = (2 * K + m) + 2 := by ring
      rw [he]
      exact (weight_add_two_le h0 h1 _).trans ih

/-- the weight decays not faster than `1 / m` on two neighbours together -/
theorem one_le_weight {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    ∀ m : ℕ, 1 ≤ ((m : ℝ) + 1) * (weight a m + weight a (m + 1))
  | 0 => by
      rw [weight_zero, zero_add, weight_one]
      norm_num
  | 1 => by
      have hs := weight_step a 0
      rw [weight_zero] at hs
      norm_num at hs
      rw [weight_one]
      norm_num
      linarith
  | (m + 2) => by
      have ih := one_le_weight h0 h1 m
      have hs := weight_step a m
      have hs' := weight_step a (m + 1)
      have hw := weight_nonneg h0 h1 (m + 2)
      have hw' := weight_nonneg h0 h1 (m + 1)
      have he : m + 2 + 1 = m + 1 + 2 := by ring
      rw [he]
      push_cast at hs' ⊢
      nlinarith

theorem not_summable_weight {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) : ¬ Summable (weight a) := by
  intro h
  have h' : Summable fun m => weight a m + weight a (m + 1) := h.add ((summable_nat_add_iff 1).2 h)
  have hs : Summable fun m : ℕ => 1 / ((m : ℝ) + 1) := by
    refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) h'
    rw [div_le_iff₀ (by positivity)]
    have := one_le_weight h0 h1 m
    linarith
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ)) 1).1
  simpa only [Nat.cast_add, Nat.cast_one] using hs

/-- the partial sums of the weight -/
noncomputable def mass (a : ℝ) (n : ℕ) : ℝ := ∑ m ∈ Finset.range n, weight a m

theorem tendsto_mass {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) : Tendsto (mass a) atTop atTop :=
  (not_summable_iff_tendsto_nat_atTop_of_nonneg (weight_nonneg h0 h1)).1 (not_summable_weight h0 h1)

/-- doubling an even length at most doubles the partial sum -/
theorem mass_double_le {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) (K : ℕ) :
    mass a (2 * K + 2 * K) ≤ 2 * mass a (2 * K) := by
  have h : ∑ m ∈ Finset.range (2 * K), weight a (2 * K + m) ≤ ∑ m ∈ Finset.range (2 * K), weight a m :=
    Finset.sum_le_sum fun m _ => weight_shift_le h0 h1 K m
  unfold mass
  rw [Finset.sum_range_add]
  linarith

/-- the starting value for the parity of `b` -/
noncomputable def start (b : ℕ) : ℝ := by
  classical exact if Even b then 1 else 0

theorem start_nonneg (b : ℕ) : 0 ≤ start b := by
  unfold start; split_ifs <;> norm_num

theorem start_le_one (b : ℕ) : start b ≤ 1 := by
  unfold start; split_ifs <;> norm_num

/-- the weight lives on the parity of `b` only -/
theorem weight_parity (b : ℕ) : ∀ m : ℕ, weight (start b) m = 0 ∨ (-1 : ℂ) ^ m = (-1) ^ b
  | 0 => by
      rw [weight_zero]
      by_cases hb : Even b
      · right; rw [hb.neg_one_pow, pow_zero]
      · left; simp [start, hb]
  | 1 => by
      rw [weight_one]
      by_cases hb : Even b
      · left; simp [start, hb]
      · right; rw [(Nat.not_even_iff_odd.1 hb).neg_one_pow, pow_one]
  | (m + 2) => by
      rcases weight_parity b m with h | h
      · left; rw [weight_add_two, h, mul_zero]
      · right; rw [pow_add, h]; norm_num

/-! ### The tent -/

/-- the tent `max 0 (1 - m / N)` -/
noncomputable def tent (N m : ℕ) : ℝ := max 0 (1 - (m : ℝ) / N)

theorem tent_nonneg (N m : ℕ) : 0 ≤ tent N m := le_max_left _ _

theorem tent_le_one (N m : ℕ) : tent N m ≤ 1 :=
  max_le zero_le_one (sub_le_self _ (by positivity))

theorem tent_eq_zero {N m : ℕ} (hN : 0 < N) (hm : N ≤ m) : tent N m = 0 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h : 1 ≤ (m : ℝ) / N := by
    rw [le_div_iff₀ hN', one_mul]
    exact_mod_cast hm
  exact max_eq_left (by linarith)

theorem half_le_tent {N m : ℕ} (hN : 0 < N) (hm : 2 * m ≤ N) : 1 / 2 ≤ tent N m := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h : (m : ℝ) / N ≤ 1 / 2 := by
    rw [div_le_iff₀ hN']
    have : (2 : ℝ) * m ≤ N := by exact_mod_cast hm
    linarith
  exact le_trans (by linarith) (le_max_right _ _)

theorem abs_tent_sub_le (N m : ℕ) : |tent N (m + 2) - tent N m| ≤ 2 / N := by
  have h := abs_max_sub_max_le_abs (1 - ((m + 2 : ℕ) : ℝ) / N) (1 - (m : ℝ) / N) 0
  have he : (1 - ((m + 2 : ℕ) : ℝ) / N) - (1 - (m : ℝ) / N) = -(2 / N) := by
    push_cast
    ring
  rw [he, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / N)] at h
  simpa only [tent, max_comm] using h

/-! ### The trial vector -/

/-- the trial vector -/
noncomputable def trial (a : ℝ) (N m : ℕ) : ℝ := tent N m * √(weight a m)

theorem trial_sq {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) (N m : ℕ) :
    trial a N m ^ 2 = tent N m ^ 2 * weight a m := by
  rw [trial, mul_pow, Real.sq_sqrt (weight_nonneg h0 h1 m)]

theorem trial_eq_zero (a : ℝ) {N m : ℕ} (hN : 0 < N) (hm : N ≤ m) : trial a N m = 0 := by
  rw [trial, tent_eq_zero hN hm, zero_mul]

/-- the image of the trial vector under streaming -/
noncomputable def image (L : Ladder) (a : ℝ) (N m : ℕ) : ℝ :=
  L.link (m + 1) * trial a N (m + 1) - L.link m * trial a N (m - 1)

theorem stream_trial (L : Ladder) (a : ℝ) (N m : ℕ) :
    L.stream (fun j => (trial a N j : ℂ)) m = (image L a N m : ℂ) := by
  simp only [stream, image]
  push_cast
  ring

variable {L : Ladder}

theorem link_eq (hM : L.M = ⊤) (m : ℕ) : L.link m = L.omega * √(m : ℝ) := by
  simp [link, hM]

theorem image_zero_sq_le (hM : L.M = ⊤) {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) (N : ℕ) :
    image L a N 0 ^ 2 ≤ L.omega ^ 2 := by
  have he : image L a N 0 = L.omega * trial a N 1 := by
    simp [image, link_eq hM]
  have ht : trial a N 1 ^ 2 ≤ 1 := by
    rw [trial_sq h0 h1, weight_one]
    have h2 : tent N 1 ^ 2 ≤ 1 := pow_le_one₀ (tent_nonneg N 1) (tent_le_one N 1)
    nlinarith [sq_nonneg (tent N 1)]
  rw [he, mul_pow]
  exact mul_le_of_le_one_right (sq_nonneg _) ht

/-- the zero mode cancels, only the slope of the tent is left -/
theorem image_succ (hM : L.M = ⊤) (a : ℝ) (N m : ℕ) :
    image L a N (m + 1) =
      L.omega * √(((m : ℝ) + 1) * weight a m) * (tent N (m + 2) - tent N m) := by
  have h1 : √((m : ℝ) + 2) * √(weight a (m + 2)) = √(((m : ℝ) + 1) * weight a m) := by
    rw [← Real.sqrt_mul (by positivity), weight_step]
  have h2 : √((m : ℝ) + 1) * √(weight a m) = √(((m : ℝ) + 1) * weight a m) := by
    rw [← Real.sqrt_mul (by positivity)]
  have hc : ((m + 1 + 1 : ℕ) : ℝ) = (m : ℝ) + 2 := by push_cast; ring
  have hc' : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  simp only [image, link_eq hM, trial, Nat.add_sub_cancel, hc, hc']
  linear_combination L.omega * tent N (m + 2) * h1 - L.omega * tent N m * h2

theorem image_succ_eq_zero (hM : L.M = ⊤) (a : ℝ) {N m : ℕ} (hN : 0 < N) (hm : N ≤ m) :
    image L a N (m + 1) = 0 := by
  rw [image_succ hM, tent_eq_zero hN hm, tent_eq_zero hN (by omega), sub_zero, mul_zero]

theorem image_succ_sq_le (hM : L.M = ⊤) {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) {N m : ℕ} (hm : m < N) :
    image L a N (m + 1) ^ 2 ≤ L.omega ^ 2 * (4 / N) * weight a m := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_le m).trans_lt hm
  have hw := weight_nonneg h0 h1 m
  have hm' : (m : ℝ) + 1 ≤ N := by exact_mod_cast hm
  have hd : (tent N (m + 2) - tent N m) ^ 2 ≤ (2 / N) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_tent_sub_le N m) 2
  have hs : ((m : ℝ) + 1) * (2 / N) ^ 2 ≤ 4 / N := by
    calc ((m : ℝ) + 1) * (2 / N) ^ 2 ≤ (N : ℝ) * (2 / N) ^ 2 :=
          mul_le_mul_of_nonneg_right hm' (sq_nonneg _)
      _ = 4 / (N : ℝ) := by field_simp; norm_num
  rw [image_succ hM, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  calc L.omega ^ 2 * (((m : ℝ) + 1) * weight a m) * (tent N (m + 2) - tent N m) ^ 2
      ≤ L.omega ^ 2 * (((m : ℝ) + 1) * weight a m) * (2 / N) ^ 2 := by gcongr
    _ = L.omega ^ 2 * weight a m * (((m : ℝ) + 1) * (2 / N) ^ 2) := by ring
    _ ≤ L.omega ^ 2 * weight a m * (4 / N) := by gcongr
    _ = _ := by ring

/-! ### The norms -/

/-- a real sequence that vanishes from `n` on, as a vector of `ℓ²` -/
noncomputable def toLp (f : ℕ → ℝ) (n : ℕ) (hf : ∀ m, n ≤ m → f m = 0) : lp (fun _ : ℕ => ℂ) 2 :=
  ⟨fun m => (f m : ℂ), by
    apply memℓp_gen
    refine summable_of_ne_finset_zero (s := Finset.range n) fun m hm => ?_
    rw [hf m (by simpa using hm)]
    simp⟩

theorem toLp_apply (f : ℕ → ℝ) (n : ℕ) (hf : ∀ m, n ≤ m → f m = 0) (m : ℕ) :
    toLp f n hf m = (f m : ℂ) := rfl

theorem norm_toLp_sq (f : ℕ → ℝ) (n : ℕ) (hf : ∀ m, n ≤ m → f m = 0) :
    ‖toLp f n hf‖ ^ 2 = ∑ m ∈ Finset.range n, f m ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (toLp f n hf)
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat, toLp_apply, Complex.norm_real, Real.norm_eq_abs,
    sq_abs] at h
  rw [h]
  refine tsum_eq_sum fun m hm => ?_
  rw [hf m (by simpa using hm)]
  norm_num

/-- the trial vector is large -/
theorem mass_le_sum_trial {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) {K : ℕ} (hK : 0 < K) :
    mass a (2 * K) / 4 ≤ ∑ m ∈ Finset.range (2 * K + 2 * K), trial a (2 * K + 2 * K) m ^ 2 := by
  calc mass a (2 * K) / 4 = ∑ m ∈ Finset.range (2 * K), weight a m / 4 := by
        rw [mass, Finset.sum_div]
    _ ≤ ∑ m ∈ Finset.range (2 * K), trial a (2 * K + 2 * K) m ^ 2 := by
        refine Finset.sum_le_sum fun m hm => ?_
        have hm' : m < 2 * K := Finset.mem_range.1 hm
        have ht := half_le_tent (N := 2 * K + 2 * K) (m := m) (by omega) (by omega)
        have hw := weight_nonneg h0 h1 m
        rw [trial_sq h0 h1]
        have h2 : (1 / 2 : ℝ) ^ 2 ≤ tent (2 * K + 2 * K) m ^ 2 := pow_le_pow_left₀ (by norm_num) ht 2
        nlinarith [mul_le_mul_of_nonneg_right h2 hw]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (by omega)) fun m _ _ => sq_nonneg _

/-- the image is small -/
theorem sum_image_le (hM : L.M = ⊤) {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) (N : ℕ) :
    ∑ m ∈ Finset.range (N + 1), image L a N m ^ 2 ≤ L.omega ^ 2 + L.omega ^ 2 * (4 / N) * mass a N := by
  rw [Finset.sum_range_succ', mass, Finset.mul_sum, add_comm]
  exact add_le_add (image_zero_sq_le hM h0 h1 N)
    (Finset.sum_le_sum fun m hm => image_succ_sq_le hM h0 h1 (Finset.mem_range.1 hm))

end Quasimode

open Quasimode in
/-- Streaming has arbitrarily small relative residuals on either parity eigenspace. -/
theorem stream_parity_quasimode {L : Ladder} (hM : L.M = ⊤) (b : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ x y : lp (fun _ : ℕ => ℂ) 2,
      x ≠ 0 ∧
      (∀ m, (-1) ^ m * x m = (-1) ^ b * x m) ∧
      (∀ m, L.stream x m = y m) ∧
      ‖y‖ ≤ ε * ‖x‖ := by
  have h0 := start_nonneg b
  have h1 := start_le_one b
  set a := start b with ha
  have hε2 : 0 < ε ^ 2 := by positivity
  have htwo : Tendsto (fun K : ℕ => 2 * K) atTop atTop :=
    tendsto_atTop_mono (fun K => show K ≤ 2 * K by omega) tendsto_id
  obtain ⟨K, hK1, hKω, hmass1, hmass⟩ :=
    ((eventually_ge_atTop 1).and
      ((tendsto_natCast_atTop_atTop.eventually_ge_atTop (16 * L.omega ^ 2 / ε ^ 2)).and
        ((((tendsto_mass h0 h1).comp htwo).eventually_ge_atTop 1).and
          (((tendsto_mass h0 h1).comp htwo).eventually_ge_atTop (8 * L.omega ^ 2 / ε ^ 2))))).exists
  simp only [Function.comp_apply] at hmass1 hmass
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK1
  have hN : 0 < 2 * K + 2 * K := by omega
  let x := toLp (trial a (2 * K + 2 * K)) (2 * K + 2 * K) fun m hm => trial_eq_zero a hN hm
  let y := toLp (image L a (2 * K + 2 * K)) (2 * K + 2 * K + 1) fun m hm => by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    exact image_succ_eq_zero hM a hN (by omega)
  have hx : mass a (2 * K) / 4 ≤ ‖x‖ ^ 2 := by
    rw [norm_toLp_sq]
    exact mass_le_sum_trial h0 h1 hK1
  have hy : ‖y‖ ^ 2 ≤ L.omega ^ 2 + 2 * L.omega ^ 2 / K * mass a (2 * K) := by
    rw [norm_toLp_sq]
    refine (sum_image_le hM h0 h1 _).trans ?_
    have hd := mass_double_le h0 h1 K
    have hc : L.omega ^ 2 * (4 / ((2 * K + 2 * K : ℕ) : ℝ)) = L.omega ^ 2 / K := by
      push_cast
      field_simp
      ring
    rw [hc]
    have := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ L.omega ^ 2 / K)
    calc _ ≤ L.omega ^ 2 + L.omega ^ 2 / K * (2 * mass a (2 * K)) := by linarith
      _ = _ := by ring
  refine ⟨x, y, ?_, fun m => ?_, fun m => ?_, ?_⟩
  · intro h
    rw [h, norm_zero] at hx
    linarith
  · change (-1 : ℂ) ^ m * ((trial a (2 * K + 2 * K) m : ℝ) : ℂ) = (-1) ^ b * ((trial a (2 * K + 2 * K) m : ℝ) : ℂ)
    rcases weight_parity b m with h | h
    · rw [trial, ha, h]
      simp
    · rw [h]
  · exact stream_trial L a _ m
  · refine le_of_sq_le_sq ?_ (by positivity)
    have e1 : 8 * L.omega ^ 2 ≤ mass a (2 * K) * ε ^ 2 := (div_le_iff₀ hε2).1 hmass
    have e2 : 16 * L.omega ^ 2 ≤ K * ε ^ 2 := (div_le_iff₀ hε2).1 hKω
    have e3 : 2 * L.omega ^ 2 / K ≤ ε ^ 2 / 8 := by
      rw [div_le_iff₀ hK0]
      linarith
    have e4 := mul_le_mul_of_nonneg_right e3 (by linarith : 0 ≤ mass a (2 * K))
    rw [mul_pow]
    nlinarith [mul_le_mul_of_nonneg_left hx hε2.le]

end Ladder

end PlasmaEchoes
