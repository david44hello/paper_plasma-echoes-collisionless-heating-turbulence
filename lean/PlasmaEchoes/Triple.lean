-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEchoes.Skew

@[expose] public section

/-!
# Uniqueness for the closed equations of the two branches
-/

namespace PlasmaEchoes

open Filter Set
open scoped Topology ComplexConjugate

namespace Ladder

variable {L : Ladder} {γ₁ r ωp : ℝ}

lemma neg_one_pow_real (m : ℕ) : ((-1 : ℂ)) ^ m = (((-1 : ℝ) ^ m : ℝ) : ℂ) := by push_cast; rfl

lemma lyapunov_swap (X : ℕ → ℕ → ℂ) (m n : ℕ) : L.lyapunov (fun i j => X j i) m n = L.lyapunov X n m := by
  unfold lyapunov; push_cast; ring

lemma re_conj_mul_self (z : ℂ) (d : ℝ) : (conj z * ((d : ℂ) * z)).re = d * ‖z‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring

/-- The homogeneous equations for the covariances `A`, `B` of the two branches and `J = ⟨ξ ĝ₊ ĝ₋†⟩` have only the zero solution. -/
theorem triple_zero (hL : L.Admissible) (hr : 0 ≤ r) {A B J : ℕ → ℕ → ℂ} (iA : L.Inside A) (iB : L.Inside B) (iJ : L.Inside J)
    (sA : SqSummable A) (sB : SqSummable B) (sJ : SqSummable J)
    (hA : ∀ m n, A n m = conj (A m n)) (hB : ∀ m n, B n m = conj (B m n))
    (e1 : ∀ m n, L.lyapunov A m n + Complex.I * γ₁ * ((-1) ^ m * conj (J n m) - J m n * (-1) ^ n) = 0)
    (e2 : ∀ m n, L.lyapunov B m n + Complex.I * γ₁ * ((-1) ^ m * J m n - conj (J n m) * (-1) ^ n) = 0)
    (e3 : ∀ m n, L.lyapunov J m n + (r - Complex.I * ωp) * J m n + Complex.I * γ₁ * ((-1) ^ m * B m n - A m n * (-1) ^ n) = 0) :
    A = 0 ∧ B = 0 ∧ J = 0 := by
  have hω := hL.omega_pos.le
  set F : ℕ → ℕ → ℝ := fun m n => (L.damping m + L.damping n) * (‖A m n‖ ^ 2 + ‖B m n‖ ^ 2 + 2 * ‖J m n‖ ^ 2) + 2 * r * ‖J m n‖ ^ 2 with hF
  have hF0 : ∀ m n, 0 ≤ F m n := fun m n => by
    have := damping_nonneg hL m; have := damping_nonneg hL n; simp only [hF]; positivity
  set st : (ℕ → ℕ → ℂ) → ℕ → ℕ → ℂ := fun X m n => L.stream (fun j => X j n) m + L.stream (fun j => X m j) n with hst
  -- the part of the coupling that changes sign under `m ↔ n`
  set p : ℕ → ℕ → ℝ := fun m n => γ₁ * ((conj (A m n) * (Complex.I * ((-1) ^ m * conj (J n m)))).re -
    (conj (B m n) * (Complex.I * (conj (J n m) * (-1) ^ n))).re) with hp
  have entry : ∀ m n, F m n = -((conj (A m n) * st A m n).re + (conj (B m n) * st B m n).re + 2 * (conj (J m n) * st J m n).re) - (p m n - p n m) := by
    intro m n
    have h1 := congrArg (fun z => (conj (A m n) * z).re) (e1 m n)
    have h2 := congrArg (fun z => (conj (B m n) * z).re) (e2 m n)
    have h3 := congrArg (fun z => (conj (J m n) * z).re) (e3 m n)
    simp only [lyapunov, mul_zero, Complex.zero_re] at h1 h2 h3
    have hAn := hA m n
    have hBn := hB m n
    simp only [hF, hp, hst, hAn, hBn, neg_one_pow_real] at h1 h2 h3 ⊢
    generalize L.stream (fun j => A j n) m + L.stream (fun j => A m j) n = sa at h1 ⊢
    generalize L.stream (fun j => B j n) m + L.stream (fun j => B m j) n = sb at h2 ⊢
    generalize L.stream (fun j => J j n) m + L.stream (fun j => J m j) n = sj at h3 ⊢
    generalize ((-1 : ℝ) ^ m) = σm at h1 h2 h3 ⊢
    generalize ((-1 : ℝ) ^ n) = σn at h1 h2 h3 ⊢
    generalize A m n = x at h1 h3 ⊢
    generalize B m n = y at h2 h3 ⊢
    generalize J m n = z at h1 h2 h3 ⊢
    generalize J n m = w at h1 h2 ⊢
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, mul_zero, one_mul, mul_one, sub_zero, zero_sub, add_zero, zero_add] at h1 h2 h3 ⊢
    linear_combination h1 + h2 + 2 * h3
  have hsum : ∀ N, ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N, F m n ≤
      L.link N * ((edge A (N - 1) + edge B (N - 1) + 2 * edge J (N - 1)) + (edge A N + edge B N + 2 * edge J N)) := by
    intro N
    have h0 : ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N, (p m n - p n m) = 0 := by
      simp only [Finset.sum_sub_distrib]
      rw [Finset.sum_comm (f := fun m n => p n m), sub_self]
    have hre : ∀ X : ℕ → ℕ → ℂ, ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N, (conj (X m n) * st X m n).re =
        (∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N, conj (X m n) * st X m n).re := fun X => by
      rw [Complex.re_sum]; exact Finset.sum_congr rfl fun m _ => (Complex.re_sum _ _).symm
    have h1 : ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N, F m n =
        -((∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N, conj (A m n) * st A m n).re +
          (∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N, conj (B m n) * st B m n).re +
          2 * (∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N, conj (J m n) * st J m n).re) := by
      rw [← hre, ← hre, ← hre]
      simp only [entry, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at h0 ⊢
      linarith
    rw [h1]
    have bA := (abs_le.1 (bulk_le hω sA N)).1
    have bB := (abs_le.1 (bulk_le hω sB N)).1
    have bJ := (abs_le.1 (bulk_le hω sJ N)).1
    simp only [hst]
    linarith
  obtain ⟨tA, nA, -⟩ := edge_facts sA
  obtain ⟨tB, nB, -⟩ := edge_facts sB
  obtain ⟨tJ, nJ, -⟩ := edge_facts sJ
  have hzero := density_eq_zero (L := L) hω hF0 (t := fun k => edge A k + edge B k + 2 * edge J k)
    (fun k => by have := nA k; have := nB k; have := nJ k; positivity) ((tA.add tB).add (tJ.mul_left 2)) hsum
  have hentry : ∀ m n, (¬ (m = 0 ∧ n = 0) ∨ 0 < L.gamma) → A m n = 0 ∧ B m n = 0 ∧ J m n = 0 := by
    intro m n h
    have h1 := damping_add_pos hL h
    have h2 := hzero m n
    simp only [hF] at h2
    have h3 : 0 ≤ 2 * r * ‖J m n‖ ^ 2 := by positivity
    have h4 : 0 ≤ ‖A m n‖ ^ 2 + ‖B m n‖ ^ 2 + 2 * ‖J m n‖ ^ 2 := by positivity
    have h5 : ‖A m n‖ ^ 2 + ‖B m n‖ ^ 2 + 2 * ‖J m n‖ ^ 2 = 0 := by
      by_contra hne
      have := mul_pos h1 (lt_of_le_of_ne h4 (Ne.symm hne))
      linarith
    have a := sq_nonneg ‖A m n‖; have b := sq_nonneg ‖B m n‖; have c := sq_nonneg ‖J m n‖
    refine ⟨?_, ?_, ?_⟩ <;> rw [← norm_eq_zero, ← sq_eq_zero_iff (a := ‖_‖)] <;> linarith
  have h00 : A 0 0 = 0 ∧ B 0 0 = 0 ∧ J 0 0 = 0 := by
    by_cases hγ : 0 < L.gamma
    · exact hentry 0 0 (Or.inr hγ)
    · have hγ0 : L.gamma = 0 := le_antisymm (not_lt.1 hγ) hL.gamma_nonneg
      have hM := hL.size.2 hγ0
      have hl : L.link 1 ≠ 0 := by
        have : ((1 : ℕ) : ℕ∞) < L.M := lt_of_lt_of_le (by norm_num) hM
        unfold link; rw [if_pos this]
        have := hL.omega_pos
        simp; exact this.ne'
      have a01 := hentry 0 1 (Or.inl (by simp))
      have a10 := hentry 1 0 (Or.inl (by simp))
      have a11 := hentry 1 1 (Or.inl (by simp))
      have a02 := hentry 0 2 (Or.inl (by simp))
      have g1 := e1 0 1
      have g2 := e2 0 1
      have g3 := e3 0 1
      simp only [lyapunov, stream, link_zero, a01.1, a01.2.1, a01.2.2, a10.1, a10.2.1, a10.2.2, a11.1, a11.2.1, a11.2.2, zero_add, Nat.reduceAdd,
        a02.1, a02.2.1, a02.2.2, Nat.sub_self, map_zero, mul_zero, zero_mul, sub_zero, add_zero, zero_sub, neg_eq_zero, mul_eq_zero,
        Complex.ofReal_eq_zero, hl, false_or] at g1 g2 g3
      exact ⟨g1, g2, g3⟩
  refine ⟨?_, ?_, ?_⟩ <;> ext m n <;> by_cases h : m = 0 ∧ n = 0
  · rw [h.1, h.2]; exact h00.1
  · exact (hentry m n (Or.inl h)).1
  · rw [h.1, h.2]; exact h00.2.1
  · exact (hentry m n (Or.inl h)).2.1
  · rw [h.1, h.2]; exact h00.2.2
  · exact (hentry m n (Or.inl h)).2.2

lemma inside_zero : L.Inside 0 := fun _ _ _ => rfl
lemma sqSummable_zero : SqSummable (0 : ℕ → ℕ → ℂ) := by simp [SqSummable, summable_zero]

lemma SqSummable.sub {X Y : ℕ → ℕ → ℂ} (hX : SqSummable X) (hY : SqSummable Y) : SqSummable fun m n => X m n - Y m n := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun x => ?_) ((hX.mul_left 2).add (hY.mul_left 2))
  have h1 := norm_sub_le (X x.1 x.2) (Y x.1 x.2)
  nlinarith [norm_nonneg (X x.1 x.2 - Y x.1 x.2), sq_nonneg (‖X x.1 x.2‖ - ‖Y x.1 x.2‖)]

lemma SqSummable.add {X Y : ℕ → ℕ → ℂ} (hX : SqSummable X) (hY : SqSummable Y) : SqSummable fun m n => X m n + Y m n := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun x => ?_) ((hX.mul_left 2).add (hY.mul_left 2))
  have h1 := norm_add_le (X x.1 x.2) (Y x.1 x.2)
  nlinarith [norm_nonneg (X x.1 x.2 + Y x.1 x.2), sq_nonneg (‖X x.1 x.2‖ - ‖Y x.1 x.2‖)]

lemma SqSummable.const_mul {X : ℕ → ℕ → ℂ} (hX : SqSummable X) (c : ℂ) : SqSummable fun m n => c * X m n := by
  refine (Summable.mul_left (‖c‖ ^ 2) hX).congr fun x => ?_
  rw [norm_mul, mul_pow]

/-- the shifted equation has only the zero solution -/
theorem shifted_zero (hL : L.Admissible) (hr : 0 ≤ r) {X : ℕ → ℕ → ℂ} (iX : L.Inside X) (sX : SqSummable X)
    (h : ∀ m n, L.lyapunov X m n + (r - Complex.I * ωp) * X m n = 0) : X = 0 :=
  (triple_zero (γ₁ := 0) hL hr inside_zero inside_zero iX sqSummable_zero sqSummable_zero sX (by simp) (by simp)
    (fun m n => by simp [lyapunov, stream]) (fun m n => by simp [lyapunov, stream])
    (fun m n => by simpa using h m n)).2.2

/-- In a solution of the closed system with a Hermitian covariance the matrix `K` is skew-symmetric. -/
theorem cross_skew (hL : L.Admissible) (hr : 0 ≤ r) {C K : ℕ → ℕ → ℂ} (iK : L.Inside K) (sK : SqSummable K)
    (h : L.ShapiroLoginov γ₁ r ωp C K) (m n : ℕ) : K n m = -K m n := by
  have h1 := shifted_zero (ωp := ωp) hL hr (X := fun m n => K m n + K n m)
    (fun m n hmn => by simp only; rw [iK m n hmn, iK n m (fun h => hmn ⟨h.2, h.1⟩), add_zero]) (sK.add sK.swap) (fun m n => by
      have a := h.2 m n
      have b := h.2 n m
      have c : L.lyapunov (fun m n => K m n + K n m) m n = L.lyapunov K m n + L.lyapunov K n m := by
        unfold lyapunov stream; push_cast; ring
      rw [c]
      linear_combination a + b)
  have h2 := congrFun (congrFun h1 m) n
  simp only [Pi.zero_apply] at h2
  linear_combination h2

/-- The closed system has at most one solution of finite energy with a Hermitian covariance. -/
theorem shapiroLoginov_unique (hL : L.Admissible) (hr : 0 ≤ r) {C C' K K' : ℕ → ℕ → ℂ}
    (hC : L.Inside C ∧ (∀ m n, C n m = conj (C m n)) ∧ Summable fun x : ℕ × ℕ => ‖C x.1 x.2‖ ^ 2)
    (hC' : L.Inside C' ∧ (∀ m n, C' n m = conj (C' m n)) ∧ Summable fun x : ℕ × ℕ => ‖C' x.1 x.2‖ ^ 2)
    (hK : L.Inside K ∧ Summable fun x : ℕ × ℕ => ‖K x.1 x.2‖ ^ 2) (hK' : L.Inside K' ∧ Summable fun x : ℕ × ℕ => ‖K' x.1 x.2‖ ^ 2)
    (h : L.ShapiroLoginov γ₁ r ωp C K) (h' : L.ShapiroLoginov γ₁ r ωp C' K') : C = C' ∧ K = K' := by
  have k1 := cross_skew hL hr hK.1 hK.2 h
  have k2 := cross_skew hL hr hK'.1 hK'.2 h'
  set A : ℕ → ℕ → ℂ := fun m n => C m n - C' m n with hA
  set J : ℕ → ℕ → ℂ := fun m n => -Complex.I * (K m n - K' m n) with hJ
  have iA : L.Inside A := fun m n hmn => by simp only [hA]; rw [hC.1 m n hmn, hC'.1 m n hmn, sub_zero]
  have iJ : L.Inside J := fun m n hmn => by simp only [hJ]; rw [hK.1 m n hmn, hK'.1 m n hmn, sub_zero, mul_zero]
  have sA : SqSummable A := SqSummable.sub hC.2.2 hC'.2.2
  have sJ : SqSummable J := (SqSummable.sub hK.2 hK'.2).const_mul _
  have lA : ∀ m n, L.lyapunov A m n = L.lyapunov C m n - L.lyapunov C' m n := fun m n => by
    simp only [hA]; unfold lyapunov stream; push_cast; ring
  have lJ : ∀ m n, L.lyapunov J m n = -Complex.I * (L.lyapunov K m n - L.lyapunov K' m n) := fun m n => by
    simp only [hJ]; unfold lyapunov stream; push_cast; ring
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have cJ : ∀ m n, conj (J n m) = Complex.I * (conj (K n m) - conj (K' n m)) := fun m n => by
    simp only [hJ, map_mul, map_neg, Complex.conj_I, neg_neg, map_sub]
  obtain ⟨z1, -, z3⟩ := triple_zero (γ₁ := γ₁) (ωp := ωp) hL hr (A := A) (B := fun m n => A n m) (J := J) iA
    (fun m n hmn => iA n m fun h => hmn ⟨h.2, h.1⟩) iJ sA sA.swap sJ
    (fun m n => by simp only [hA, map_sub]; rw [hC.2.1 m n, hC'.2.1 m n]) (fun m n => by simp only [hA, map_sub]; rw [hC.2.1 n m, hC'.2.1 n m])
    (fun m n => by
      rw [lA, cJ]; simp only [hJ]
      linear_combination h.1 m n - h'.1 m n + (γ₁ * ((-1) ^ m * (conj (K n m) - conj (K' n m)) + (K m n - K' m n) * (-1) ^ n)) * hI)
    (fun m n => by
      rw [lyapunov_swap, lA, cJ]; simp only [hJ]
      have e1 := h.1 n m
      have e2 := h'.1 n m
      rw [k1 m n] at e1
      rw [k2 m n] at e2
      rw [k1 m n, k2 m n, map_neg, map_neg]
      linear_combination e1 - e2 - (γ₁ * ((-1) ^ m * (K m n - K' m n) - (conj (K m n) - conj (K' m n)) * (-1) ^ n)) * hI)
    (fun m n => by
      rw [lJ]; simp only [hA, hJ]
      linear_combination (-Complex.I) * (h.2 m n - h'.2 m n))
  refine ⟨?_, ?_⟩ <;> ext m n
  · have := congrFun (congrFun z1 m) n
    simp only [hA, Pi.zero_apply] at this
    linear_combination this
  · have := congrFun (congrFun z3 m) n
    simp only [hJ, Pi.zero_apply] at this
    linear_combination Complex.I * this + (K m n - K' m n) * hI

end Ladder

end PlasmaEchoes
