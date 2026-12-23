-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEchoes.AllShells

@[expose] public section

/-!
# The tails of the diagonal

`T_m = ∑_{n ≥ m} C_nn` satisfies `(1 + 2 γ / (ω₀ √m)) T_{m+1} ≤ T_{m-1}`. The iteration gives a stretched exponential.
-/

namespace PlasmaEchoes

open Filter Set
open scoped Topology ComplexConjugate ComplexOrder

namespace Ladder.Envelope

/-- the tail `T_m = ∑_{n ≥ m} C_nn` -/
noncomputable def tail (C : ℕ → ℕ → ℂ) (m : ℕ) : ℝ := ∑' j, (C (m + j) (m + j)).re

variable {L : Ladder} {C : ℕ → ℕ → ℂ}

theorem summable_tail (hC : L.IsCovariance C) (m : ℕ) : Summable fun j => (C (m + j) (m + j)).re :=
  ((summable_nat_add_iff m).2 hC.finite_trace).congr fun j => by rw [add_comm]

theorem tail_nonneg (hC : L.IsCovariance C) (m : ℕ) : 0 ≤ tail C m := tsum_nonneg fun _ => hC.diag_nonneg _

theorem tail_eq (hC : L.IsCovariance C) (m : ℕ) : tail C m = (C m m).re + tail C (m + 1) := by
  rw [tail, (summable_tail hC m).tsum_eq_zero_add, tail]
  simp only [add_zero, add_assoc, add_comm 1]

theorem diag_le_tail (hC : L.IsCovariance C) (m : ℕ) : (C m m).re ≤ tail C m := by
  rw [tail_eq hC]; linarith [tail_nonneg hC (m + 1)]

theorem tail_succ_le (hC : L.IsCovariance C) (m : ℕ) : tail C (m + 1) ≤ tail C m := by
  rw [tail_eq hC m]; linarith [hC.diag_nonneg m]

/-- the balance above one shell: the drainage of the tail is at most the flux into it -/
theorem gamma_tail_le (hL : L.Admissible) (hC : L.IsCovariance C) {D : ℝ} (hK : L.Kraichnan D C) (m : ℕ) :
    L.gamma * tail C (m + 1) ≤ L.omega * √((m + 1 : ℕ) : ℝ) * (((C m m).re + (C (m + 1) (m + 1)).re) / 2) := by
  have hω := hL.omega_pos
  have h0 : 0 ≤ L.omega * √((m + 1 : ℕ) : ℝ) * (((C m m).re + (C (m + 1) (m + 1)).re) / 2) := by
    have := hC.diag_nonneg m
    have := hC.diag_nonneg (m + 1)
    positivity
  rcases hL.gamma_nonneg.eq_or_lt with hγ | hγ
  · rw [← hγ, zero_mul]; exact h0
  rw [← le_div_iff₀' hγ]
  refine Real.tsum_le_of_sum_range_le (fun j => hC.diag_nonneg _) fun N => ?_
  rw [le_div_iff₀' hγ]
  have h1 := AllShells.tail_le hω.le hγ hL.nu_nonneg hC hK m (m + 1 + N)
  rwa [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left] at h1

/-- the contraction, for the pair of shells `m` and `m + 1` -/
theorem contraction (hL : L.Admissible) (hC : L.IsCovariance C) {D : ℝ} (hK : L.Kraichnan D C) (m : ℕ) :
    (1 + 2 * L.gamma / (L.omega * √((m + 1 : ℕ) : ℝ))) * tail C (m + 2) ≤ tail C m := by
  have hω := hL.omega_pos
  have hs : 0 < L.omega * √((m + 1 : ℕ) : ℝ) := by positivity
  have h1 := gamma_tail_le hL hC hK m
  have h2 := mul_le_mul_of_nonneg_left (tail_succ_le hC (m + 1)) hL.gamma_nonneg
  have h3 := tail_eq hC m
  have h4 := tail_eq hC (m + 1)
  have h5 : (C m m).re + (C (m + 1) (m + 1)).re = tail C m - tail C (m + 2) := by
    rw [h3, h4]; ring
  rw [h5] at h1
  have h6 : 2 * L.gamma / (L.omega * √((m + 1 : ℕ) : ℝ)) * tail C (m + 2) ≤ tail C m - tail C (m + 2) := by
    rw [div_mul_eq_mul_div, div_le_iff₀' hs]
    linarith
  linarith

/-- the total trace is at most `Q₀ / γ_⊥` -/
theorem tail_zero_le (hL : L.Admissible) (hγ : 0 < L.gamma) (hC : L.IsCovariance C) {D : ℝ} (hK : L.Kraichnan D C) :
    tail C 0 ≤ L.Q / L.gamma := by
  refine Real.tsum_le_of_sum_range_le (fun j => hC.diag_nonneg _) fun N => ?_
  simpa using AllShells.trace_le hL.omega_pos.le hγ hL.nu_nonneg hC hK N

/-! ### The iteration -/

/-- `√(m+2) - √m ≤ 2 / √(m+1)` -/
theorem sqrt_step (m : ℕ) : √((m + 2 : ℕ) : ℝ) - √(m : ℝ) ≤ 2 / √((m + 1 : ℕ) : ℝ) := by
  have h1 : 0 < √((m + 1 : ℕ) : ℝ) := by positivity
  have h2 : √((m + 1 : ℕ) : ℝ) ≤ √((m + 2 : ℕ) : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ _)
  have h3 : 0 ≤ √(m : ℝ) := Real.sqrt_nonneg _
  have h4 : √((m + 2 : ℕ) : ℝ) ^ 2 = m + 2 := by rw [Real.sq_sqrt (Nat.cast_nonneg _)]; push_cast; ring
  have h5 : √(m : ℝ) ^ 2 = m := Real.sq_sqrt (Nat.cast_nonneg _)
  have h6 : 0 ≤ √((m + 2 : ℕ) : ℝ) - √(m : ℝ) := sub_nonneg.2 (Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_add_right m 2))
  rw [le_div_iff₀ h1]
  nlinarith

/-- the rate of the envelope -/
noncomputable def rate (ω γ : ℝ) : ℝ := min (1 / 2) (γ / (2 * ω))

theorem rate_pos {ω γ : ℝ} (hω : 0 < ω) (hγ : 0 < γ) : 0 < rate ω γ := lt_min (by norm_num) (by positivity)

/-- `e^x ≤ 1 + 2 x` on `[0, 1]` -/
theorem exp_le_one_add_two_mul {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : Real.exp x ≤ 1 + 2 * x := by
  have h2 := Real.abs_exp_sub_one_le (x := x) (by rwa [abs_of_nonneg h0])
  rw [abs_of_nonneg h0] at h2
  linarith [le_abs_self (Real.exp x - 1)]

/-- the growth of the envelope over two shells is at most the contraction factor -/
theorem exp_step {ω γ : ℝ} (hω : 0 < ω) (hγ : 0 < γ) (m : ℕ) :
    Real.exp (rate ω γ * (√((m + 2 : ℕ) : ℝ) - √(m : ℝ))) ≤ 1 + 2 * γ / (ω * √((m + 1 : ℕ) : ℝ)) := by
  have hc := rate_pos hω hγ
  have hs : 1 ≤ √((m + 1 : ℕ) : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m))
  set s : ℝ := √((m + 1 : ℕ) : ℝ)
  have hs0 : 0 < s := by linarith
  have h1 : rate ω γ * (√((m + 2 : ℕ) : ℝ) - √(m : ℝ)) ≤ rate ω γ * (2 / s) := mul_le_mul_of_nonneg_left (sqrt_step m) hc.le
  have h2 : rate ω γ ≤ 1 / 2 := min_le_left _ _
  have h3 : rate ω γ ≤ γ / (2 * ω) := min_le_right _ _
  have h4 : rate ω γ * (2 / s) ≤ 1 := by
    rw [mul_div_assoc', div_le_one hs0]; linarith
  refine (Real.exp_le_exp.2 h1).trans ((exp_le_one_add_two_mul (by positivity) h4).trans ?_)
  have h5 : rate ω γ * (2 / s) ≤ γ / (2 * ω) * (2 / s) := mul_le_mul_of_nonneg_right h3 (by positivity)
  have h6 : 2 * (γ / (2 * ω) * (2 / s)) = 2 * γ / (ω * s) := by field_simp
  linarith

/-- **The envelope of the tails.** -/
theorem tail_le_exp (hL : L.Admissible) (hγ : 0 < L.gamma) (hC : L.IsCovariance C) {D : ℝ} (hK : L.Kraichnan D C) (m : ℕ) :
    tail C m ≤ L.Q / L.gamma * Real.exp (-rate L.omega L.gamma * √(m : ℝ) + rate L.omega L.gamma) := by
  have hω := hL.omega_pos
  have hc := rate_pos hω hγ
  have hB : 0 < L.Q / L.gamma := div_pos hL.Q_pos hγ
  have h0 := tail_zero_le hL hγ hC hK
  induction m using Nat.twoStepInduction with
  | zero =>
    refine h0.trans (le_mul_of_one_le_right hB.le (Real.one_le_exp ?_))
    simp [hc.le]
  | one =>
    refine ((tail_succ_le hC 0).trans h0).trans (le_mul_of_one_le_right hB.le (Real.one_le_exp ?_))
    simp
  | more m ih _ =>
    have h1 := contraction hL hC hK m
    have h2 := exp_step hω hγ m
    set c := rate L.omega L.gamma
    set f : ℝ := 1 + 2 * L.gamma / (L.omega * √((m + 1 : ℕ) : ℝ))
    have hf : 0 < f := lt_of_lt_of_le (Real.exp_pos _) h2
    have h3 : Real.exp (-c * √(m : ℝ) + c) =
        Real.exp (c * (√((m + 2 : ℕ) : ℝ) - √(m : ℝ))) * Real.exp (-c * √((m + 2 : ℕ) : ℝ) + c) := by
      rw [← Real.exp_add]; congr 1; ring
    have h4 : f * tail C (m + 2) ≤ f * (L.Q / L.gamma * Real.exp (-c * √((m + 2 : ℕ) : ℝ) + c)) := by
      refine h1.trans (ih.trans ?_)
      rw [h3]
      have h5 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ L.Q / L.gamma * Real.exp (-c * √((m + 2 : ℕ) : ℝ) + c))
      calc _ = _ := by ring
        _ ≤ _ := h5
    exact le_of_mul_le_mul_left h4 hf

end Ladder.Envelope

end PlasmaEchoes
