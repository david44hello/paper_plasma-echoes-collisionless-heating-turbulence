-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEchoes.Closure

@[expose] public section

/-!
# Theorem 3.3 (4): the covariance of the frozen eddy
-/

namespace PlasmaEchoes

open Filter Set
open scoped Topology ComplexConjugate ComplexOrder ENNReal

namespace Ladder

variable {L : Ladder}

/-- an equation with nonnegative damping and an arbitrary rotation of each entry has only the zero solution -/
theorem rotated_zero (hL : L.Admissible) {r : ℝ} (hr : 0 ≤ r) (θ : ℕ → ℕ → ℝ) {X : ℕ → ℕ → ℂ} (sX : SqSummable X)
    (h : ∀ m n, L.lyapunov X m n + (r + Complex.I * θ m n) * X m n = 0) : X = 0 := by
  have hω := hL.omega_pos.le
  set F : ℕ → ℕ → ℝ := fun m n => (L.damping m + L.damping n + r) * ‖X m n‖ ^ 2 with hF
  have hF0 : ∀ m n, 0 ≤ F m n := fun m n => by
    have := damping_nonneg hL m; have := damping_nonneg hL n; simp only [hF]; positivity
  have entry : ∀ m n, F m n = -(conj (X m n) * (L.stream (fun j => X j n) m + L.stream (fun j => X m j) n)).re := by
    intro m n
    have h1 := congrArg (fun z => (conj (X m n) * z).re) (h m n)
    simp only [lyapunov, mul_zero, Complex.zero_re] at h1
    simp only [hF]
    generalize L.stream (fun j => X j n) m + L.stream (fun j => X m j) n = s at h1 ⊢
    generalize X m n = x at h1 ⊢
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, sub_zero, zero_sub, add_zero, zero_add] at h1 ⊢
    linear_combination h1
  obtain ⟨tX, nX, -⟩ := edge_facts sX
  have hzero := density_eq_zero (L := L) hω hF0 nX tX (fun N => by
    have h1 : ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N, F m n = -(∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
        conj (X m n) * (L.stream (fun j => X j n) m + L.stream (fun j => X m j) n)).re := by
      rw [Complex.re_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Complex.re_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun n _ => entry m n
    rw [h1]
    have := (abs_le.1 (bulk_le hω sX N)).1
    linarith)
  have hentry : ∀ m n, (¬ (m = 0 ∧ n = 0) ∨ 0 < L.gamma) → X m n = 0 := by
    intro m n h
    have h1 := damping_add_pos hL h
    have h2 := hzero m n
    simp only [hF] at h2
    rcases mul_eq_zero.1 h2 with h3 | h3
    · linarith
    · simpa using h3
  ext m n
  by_cases h0 : ¬ (m = 0 ∧ n = 0) ∨ 0 < L.gamma
  · exact hentry m n h0
  · rw [not_or, not_not] at h0
    have hγ0 : L.gamma = 0 := le_antisymm (not_lt.1 h0.2) hL.gamma_nonneg
    have hl : L.link 1 ≠ 0 := by
      have : ((1 : ℕ) : ℕ∞) < L.M := lt_of_lt_of_le (by norm_num) (hL.size.2 hγ0)
      unfold link; rw [if_pos this]
      have := hL.omega_pos
      simp; exact this.ne'
    have g := h 0 1
    simp only [lyapunov, stream, link_zero, hentry 0 1 (Or.inl (by simp)), hentry 1 1 (Or.inl (by simp)), hentry 0 2 (Or.inl (by simp)), zero_add,
      Nat.reduceAdd, Nat.sub_self, mul_zero, zero_mul, sub_zero, add_zero, zero_sub, neg_eq_zero, mul_eq_zero, Complex.ofReal_eq_zero, hl,
      false_or, Complex.ofReal_zero] at g
    rw [h0.1.1, h0.1.2]; exact g

/-- **Theorem 3.3 (4), the frozen covariance.** For a frozen eddy (`r = 0`, `τ_c = ∞`) without sweeping the covariance is the real part
of the solution `C₊` of `(L + i γ₁ P) C₊ + C₊ (L + i γ₁ P)† = 2 Q`, which is unique among the square-summable matrices inside the
truncation. -/
theorem frozen_covariance (hL : L.Admissible) {γ₁ : ℝ} (T : L.TwoMode γ₁ 0 0) :
    ∃ C : ℕ → ℕ → ℂ, (∀ m n, L.lyapunov C m n + Complex.I * γ₁ * ((-1) ^ m * C m n - C m n * (-1) ^ n) = L.source m n) ∧
      (∀ m n, T.covariance 1 m n = (C m n).re) ∧ (Summable fun x : ℕ × ℕ => ‖C x.1 x.2‖ ^ 2) ∧ L.Inside C ∧
      ∀ C' : ℕ → ℕ → ℂ, L.Inside C' → (Summable fun x : ℕ × ℕ => ‖C' x.1 x.2‖ ^ 2) →
        (∀ m n, L.lyapunov C' m n + Complex.I * γ₁ * ((-1) ^ m * C' m n - C' m n * (-1) ^ n) = L.source m n) → C' = C := by
  obtain ⟨hcov, -, hSL, hK, -, -, -, hreal⟩ := shapiroLoginov_closure hL le_rfl T
  obtain ⟨rA, rK, -⟩ := hreal rfl
  have sA : SqSummable (T.covariance 1) := T.sqSummable_mom 1 1
  have sK : SqSummable T.cross := (T.sqSummable_momξ 1 (-1)).const_mul Complex.I
  have iA : L.Inside (T.covariance 1) := T.mom_inside 1 1
  have iK : L.Inside T.cross := fun m n h => by
    change Complex.I * T.momξ 1 (-1) m n = 0
    rw [T.momξ_inside 1 (-1) m n h, mul_zero]
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  generalize T.covariance 1 = A at *
  generalize T.cross = K at *
  have symA : ∀ m n, A n m = A m n := fun m n => by
    have h1 := hcov.posSemidef.isHermitian.apply m n
    simp only [Matrix.of_apply, RCLike.star_def] at h1
    rw [← h1, rA]
  have hAsymm : ∀ m n, conj (K n m) = -K m n := fun m n => by rw [rK, hK m n]
  have heq : ∀ m n, L.lyapunov (fun m n => A m n - Complex.I * K m n) m n +
      Complex.I * γ₁ * ((-1) ^ m * (A m n - Complex.I * K m n) - (A m n - Complex.I * K m n) * (-1) ^ n) =
      L.source m n := by
    intro m n
    have h1 := hSL.1 m n
    have h2 := hSL.2 m n
    rw [hAsymm] at h1
    rw [symA] at h2
    have h3 : L.lyapunov (fun m n => A m n - Complex.I * K m n) m n = L.lyapunov A m n - Complex.I * L.lyapunov K m n := by
      unfold lyapunov stream; ring
    rw [h3]
    push_cast at h2
    linear_combination h1 - Complex.I * h2 - γ₁ * ((-1) ^ m * K m n - K m n * (-1) ^ n) * hI
  have sC : SqSummable fun m n => A m n - Complex.I * K m n := sA.sub (sK.const_mul Complex.I)
  refine ⟨fun m n => A m n - Complex.I * K m n, heq, fun m n => ?_, sC, fun m n h => by simp only; rw [iA m n h, iK m n h]; simp, ?_⟩
  · have h1 := Complex.conj_eq_iff_im.1 (rA m n)
    have h2 := Complex.conj_eq_iff_im.1 (rK m n)
    apply Complex.ext
    · simp [h2]
    · simp [h1]
  · intro C' _ sC' hC'
    have hz := rotated_zero hL le_rfl (fun m n => γ₁ * ((-1) ^ m - (-1) ^ n)) (X := fun m n => C' m n - (A m n - Complex.I * K m n))
      (SqSummable.sub sC' sC) (fun m n => by
        have h1 : L.lyapunov (fun m n => C' m n - (A m n - Complex.I * K m n)) m n =
            L.lyapunov C' m n - L.lyapunov (fun m n => A m n - Complex.I * K m n) m n := by unfold lyapunov stream; ring
        rw [h1]
        push_cast
        linear_combination hC' m n - heq m n)
    ext m n
    have := congrFun (congrFun hz m) n
    simp only [Pi.zero_apply] at this
    linear_combination this

end Ladder

end PlasmaEchoes
