-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEchoes.AllShells.Energy

@[expose] public section

/-!
# The diagonal balance and the uniform tail moments

For a covariance solution of the white-noise equation, with any number of shells, the diagonal equations give
`∑ (γ_⊥ + ν m^p) C_mm = Q₀`, and for the tail `γ_⊥ ∑_{n ≥ m} C_nn ≤ ω₀ √m (C_{m-1,m-1} + C_mm) / 2`. From this every moment
`∑ m^s C_mm` is bounded by a constant that depends on `ω₀`, `γ_⊥`, `Q₀`, `s` only.
-/

namespace PlasmaEchoes

open Filter Set
open scoped Topology ComplexConjugate ComplexOrder

namespace Ladder

variable {L : Ladder} {C : ℕ → ℕ → ℂ}

namespace IsCovariance

theorem diag_nonneg (hC : L.IsCovariance C) (m : ℕ) : 0 ≤ (C m m).re := by
  have h := hC.posSemidef.diag_nonneg (i := m)
  exact (Complex.le_def.1 h).1

theorem hermitian (hC : L.IsCovariance C) (m n : ℕ) : C n m = conj (C m n) :=
  (hC.posSemidef.isHermitian.apply n m).symm

theorem diag_im (hC : L.IsCovariance C) (m : ℕ) : (C m m).im = 0 :=
  Complex.conj_eq_iff_im.1 (hC.hermitian m m).symm

/-- the `2 × 2` minors of a positive semidefinite matrix -/
theorem norm_sq_le (hC : L.IsCovariance C) (m n : ℕ) : ‖C m n‖ ^ 2 ≤ (C m m).re * (C n n).re := by
  have h := (hC.posSemidef.submatrix ![m, n]).det_nonneg
  rw [Matrix.det_fin_two] at h
  simp only [Matrix.submatrix_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  have h1 := (Complex.le_def.1 h).1
  rw [hC.hermitian m n, Complex.mul_conj, Complex.zero_re, Complex.sub_re, Complex.mul_re, hC.diag_im m, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq] at h1
  linarith

theorem abs_re_le (hC : L.IsCovariance C) (m n : ℕ) : |(C m n).re| ≤ ((C m m).re + (C n n).re) / 2 := by
  have h1 := hC.norm_sq_le m n
  have h2 := hC.diag_nonneg m
  have h3 := hC.diag_nonneg n
  have h4 : ‖C m n‖ ≤ ((C m m).re + (C n n).re) / 2 :=
    abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg ((C m m).re - (C n n).re)]) (by positivity) |>.2
  exact (Complex.abs_re_le_norm _).trans h4

/-- A covariance matrix of finite trace is square-summable. -/
theorem summable_norm_sq (hC : L.IsCovariance C) : Summable fun x : ℕ × ℕ => ‖C x.1 x.2‖ ^ 2 :=
  Summable.of_nonneg_of_le (fun _ => by positivity) (fun x => hC.norm_sq_le x.1 x.2)
    (hC.finite_trace.mul_of_nonneg hC.finite_trace hC.diag_nonneg hC.diag_nonneg)

end IsCovariance

/-- the constant of the uniform moment bound -/
noncomputable def momentBound (ω γ Q : ℝ) : ℕ → ℝ
  | 0 => Q / γ
  | s + 1 => 2 * (1 + ω * (s + 1) / γ * (ω * (s + 1) / γ * 2 ^ (s + 2)) ^ (2 * s + 1)) * (Q / γ)

namespace AllShells

/-- the free-energy flux `ω₀ √m Re C_{m-1,m}` from shell `m - 1` to shell `m` -/
noncomputable def flux (L : Ladder) (C : ℕ → ℕ → ℂ) (m : ℕ) : ℝ := L.link m * (C (m - 1) m).re

/-- The diagonal equation. The echo term does not enter. -/
theorem diagonal_balance (hC : L.IsCovariance C) {D : ℝ} (hK : L.Kraichnan D C) (m : ℕ) :
    flux L C (m + 1) - flux L C m + L.damping m * (C m m).re = if m = 0 then L.Q else 0 := by
  have h := congrArg Complex.re (hK m m)
  have hecho : 2 * (D : ℂ) * (C m m - (-1) ^ m * C m m * (-1) ^ m) = 0 := by
    rcases neg_one_pow_eq_or ℂ m with hm | hm <;> rw [hm] <;> ring
  rw [hecho, add_zero, lyapunov, stream, stream, source] at h
  have e1 : (C (m + 1) m).re = (C m (m + 1)).re := by rw [hC.hermitian m (m + 1), Complex.conj_re]
  have e2 : (C m (m - 1)).re = (C (m - 1) m).re := by rw [hC.hermitian (m - 1) m, Complex.conj_re]
  have h' : 2 * (L.link (m + 1) * (C m (m + 1)).re) - 2 * (L.link m * (C (m - 1) m).re) + 2 * (L.damping m * (C m m).re) =
      if m = 0 then 2 * L.Q else 0 := by
    have h2 : (if m = 0 ∧ m = 0 then ((2 * L.Q : ℝ) : ℂ) else 0).re = if m = 0 then 2 * L.Q else 0 := by
      split_ifs <;> simp_all
    rw [h2] at h
    rw [← h]
    simp only [Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul, e1, e2]
    ring
  simp only [flux, Nat.add_sub_cancel]
  split_ifs at h' ⊢ <;> linarith

theorem partial_balance (hC : L.IsCovariance C) {D : ℝ} (hK : L.Kraichnan D C) (N : ℕ) :
    ∑ m ∈ Finset.range (N + 1), L.damping m * (C m m).re = L.Q - flux L C (N + 1) := by
  induction N with
  | zero =>
    have h := diagonal_balance hC hK 0
    have h0 : flux L C 0 = 0 := by simp [flux]
    simp only [zero_add, ite_true, h0, sub_zero] at h
    rw [zero_add, Finset.sum_range_one]
    linarith
  | succ N ih =>
    have h := diagonal_balance hC hK (N + 1)
    rw [ite_eq_right (Nat.succ_ne_zero N)] at h
    rw [Finset.sum_range_succ, ih]
    linarith

theorem abs_flux_le (hω : 0 ≤ L.omega) (hC : L.IsCovariance C) (m : ℕ) :
    |flux L C (m + 1)| ≤ L.omega * √((m + 1 : ℕ) : ℝ) * (((C m m).re + (C (m + 1) (m + 1)).re) / 2) := by
  rw [flux, abs_mul, abs_of_nonneg (link_nonneg hω _), Nat.add_sub_cancel]
  exact mul_le_mul (link_le hω _) (hC.abs_re_le m (m + 1)) (abs_nonneg _) (by positivity)

/-- **The balance of the injected power**, for any number of shells and any drainage: `∑ (γ_⊥ + ν m^p) C_mm = Q₀`. -/
theorem hasSum_damping (hω : 0 ≤ L.omega) (hγ : 0 ≤ L.gamma) (hν : 0 ≤ L.nu) (hC : L.IsCovariance C) {D : ℝ}
    (hK : L.Kraichnan D C) : HasSum (fun m => L.damping m * (C m m).re) L.Q := by
  have hnn : ∀ m, 0 ≤ L.damping m * (C m m).re := fun m => mul_nonneg (hγ.trans (damping_ge hν m)) (hC.diag_nonneg m)
  have hmono : Monotone fun N => ∑ m ∈ Finset.range N, L.damping m * (C m m).re :=
    fun _ _ h => Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun m _ _ => hnn m
  have near : ∀ ε > 0, ∀ K : ℕ, ∃ N ≥ K, |∑ m ∈ Finset.range (N + 1), L.damping m * (C m m).re - L.Q| < ε := by
    intro ε hε K
    obtain ⟨N, hN, hNε⟩ := (frequently_flux_small hC.finite_trace hC.diag_nonneg hω hε).forall_exists_of_atTop K
    refine ⟨N, hN, ?_⟩
    have h1 := abs_flux_le hω hC N
    have h2 : 0 ≤ L.omega * √((N + 1 : ℕ) : ℝ) * ((C N N).re + (C (N + 1) (N + 1)).re) :=
      mul_nonneg (by positivity) (add_nonneg (hC.diag_nonneg _) (hC.diag_nonneg _))
    rw [partial_balance hC hK, sub_sub_cancel_left, abs_neg]
    linarith
  rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, -, hN⟩ := near ε hε 0
  refine ⟨N + 1, fun K hK' => ?_⟩
  have lower := hmono hK'
  have upper : ∑ m ∈ Finset.range K, L.damping m * (C m m).re ≤ L.Q := by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    obtain ⟨N', hN', hNδ⟩ := near δ hδ K
    have h1 := hmono (hN'.le.trans (Nat.le_succ N'))
    have h2 := (abs_lt.1 hNδ).2
    simp only at h1
    linarith
  rw [Real.dist_eq, abs_lt]
  have h3 := (abs_lt.1 hN).1
  simp only at lower
  constructor <;> linarith

/-- The trace of a covariance solution. -/
theorem trace_le (hω : 0 ≤ L.omega) (hγ : 0 < L.gamma) (hν : 0 ≤ L.nu) (hC : L.IsCovariance C) {D : ℝ}
    (hK : L.Kraichnan D C) (N : ℕ) : ∑ m ∈ Finset.range N, (C m m).re ≤ L.Q / L.gamma := by
  have h := hasSum_damping hω hγ.le hν hC hK
  rw [le_div_iff₀' hγ, Finset.mul_sum]
  refine (Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_right (damping_ge hν m) (hC.diag_nonneg m)).trans ?_
  exact sum_le_hasSum _ (fun m _ => mul_nonneg (hγ.le.trans (damping_ge hν m)) (hC.diag_nonneg m)) h

/-- The tail inequality `γ_⊥ ∑_{m < n < N} C_nn ≤ ω₀ √(m+1) (C_mm + C_{m+1,m+1}) / 2`. -/
theorem tail_le (hω : 0 ≤ L.omega) (hγ : 0 < L.gamma) (hν : 0 ≤ L.nu) (hC : L.IsCovariance C) {D : ℝ}
    (hK : L.Kraichnan D C) (m N : ℕ) :
    L.gamma * ∑ n ∈ Finset.Ico (m + 1) N, (C n n).re ≤
      L.omega * √((m + 1 : ℕ) : ℝ) * (((C m m).re + (C (m + 1) (m + 1)).re) / 2) := by
  have hnn : ∀ m, 0 ≤ L.damping m * (C m m).re := fun m => mul_nonneg (hγ.le.trans (damping_ge hν m)) (hC.diag_nonneg m)
  refine le_trans ?_ ((le_abs_self _).trans (abs_flux_le hω hC m))
  rcases le_total N (m + 1) with hN | hN
  · rw [Finset.Ico_eq_empty_of_le hN, Finset.sum_empty, mul_zero]
    have h1 := sum_le_hasSum (Finset.range (m + 1)) (fun m _ => hnn m) (hasSum_damping hω hγ.le hν hC hK)
    rw [partial_balance hC hK] at h1
    linarith
  · have h1 := sum_le_hasSum (Finset.range N) (fun m _ => hnn m) (hasSum_damping hω hγ.le hν hC hK)
    rw [← Finset.sum_range_add_sum_Ico _ hN, partial_balance hC hK] at h1
    have h2 : L.gamma * ∑ n ∈ Finset.Ico (m + 1) N, (C n n).re ≤ ∑ n ∈ Finset.Ico (m + 1) N, L.damping n * (C n n).re := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_right (damping_ge hν n) (hC.diag_nonneg n)
    linarith

/-! ### The moments -/

theorem succ_pow_sub_pow_le (s m : ℕ) : ((m + 1 : ℕ) : ℝ) ^ (s + 1) - (m : ℝ) ^ (s + 1) ≤ (s + 1) * ((m + 1 : ℕ) : ℝ) ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
    have h1 : (m : ℝ) ^ (s + 1) ≤ ((m + 1 : ℕ) : ℝ) ^ (s + 1) := by
      gcongr
      exact Nat.le_succ m
    have h2 := mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg (α := ℝ) (m + 1))
    have h3 : ((m + 1 : ℕ) : ℝ) ^ (s + 1 + 1) - (m : ℝ) ^ (s + 1 + 1) =
        ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) ^ (s + 1) - (m : ℝ) ^ (s + 1)) + (m : ℝ) ^ (s + 1) := by
      push_cast
      ring
    have h4 : ((m + 1 : ℕ) : ℝ) * ((s + 1) * ((m + 1 : ℕ) : ℝ) ^ s) = (s + 1) * ((m + 1 : ℕ) : ℝ) ^ (s + 1) := by ring
    rw [h3]
    push_cast at *
    linarith

/-- The half power that is gained is absorbed, up to a constant, by a small multiple of the full power. -/
theorem half_power_absorb (s : ℕ) {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    a * (((n + 1 : ℕ) : ℝ) ^ s * √((n + 1 : ℕ) : ℝ)) ≤ (n : ℝ) ^ (s + 1) / 2 + (1 + a * (a * 2 ^ (s + 2)) ^ (2 * s + 1)) := by
  set t : ℝ := a * 2 ^ (s + 2) with ht
  have ht0 : 0 ≤ t := by positivity
  set x : ℝ := √((n + 1 : ℕ) : ℝ) with hx
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hxx : ((n + 1 : ℕ) : ℝ) = x ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg _)).symm
  rcases le_total t x with h | h
  · have h1 : (((n + 1 : ℕ) : ℝ)) ^ (s + 1) ≤ 2 ^ (s + 1) * (n : ℝ) ^ (s + 1) + 1 := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have h2 : ((n + 1 : ℕ) : ℝ) ≤ 2 * n := by exact_mod_cast (by omega : n + 1 ≤ 2 * n)
        have h3 := pow_le_pow_left₀ (Nat.cast_nonneg _) h2 (s + 1)
        rw [mul_pow] at h3
        linarith
    have h4 : 2 ^ (s + 2) * (a * (((n + 1 : ℕ) : ℝ) ^ s * x)) ≤ ((n + 1 : ℕ) : ℝ) ^ (s + 1) := by
      calc _ = t * x * ((n + 1 : ℕ) : ℝ) ^ s := by rw [ht]; ring
        _ ≤ x * x * ((n + 1 : ℕ) : ℝ) ^ s := by gcongr
        _ = _ := by rw [pow_succ _ s, hxx]; ring
    have h5 : (0 : ℝ) < 2 ^ (s + 2) := by positivity
    have h6 : (1 : ℝ) ≤ 2 ^ (s + 2) := one_le_pow₀ (by norm_num)
    have h7 : 2 ^ (s + 2) * (a * (((n + 1 : ℕ) : ℝ) ^ s * x)) ≤ 2 ^ (s + 2) * ((n : ℝ) ^ (s + 1) / 2 + 1) := by
      have : (2 : ℝ) ^ (s + 2) * ((n : ℝ) ^ (s + 1) / 2 + 1) = 2 ^ (s + 1) * (n : ℝ) ^ (s + 1) + 2 ^ (s + 2) := by ring
      linarith
    have h8 := le_of_mul_le_mul_left h7 h5
    have h9 : 0 ≤ a * t ^ (2 * s + 1) := by positivity
    linarith
  · have h1 : ((n + 1 : ℕ) : ℝ) ^ s * x ≤ t ^ (2 * s + 1) := by
      rw [hxx, ← pow_mul, ← pow_succ]
      exact pow_le_pow_left₀ hx0 h _
    have h2 := mul_le_mul_of_nonneg_left h1 ha
    have h3 : 0 ≤ (n : ℝ) ^ (s + 1) := by positivity
    linarith

/-- Summation by parts: from the tail inequality to the moments, for finite sums. -/
theorem moment_of_tail {c : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n) {ω γ B : ℝ} (hω : 0 ≤ ω) (hγ : 0 < γ)
    (hB : ∀ N, ∑ n ∈ Finset.range N, c n ≤ B)
    (htail : ∀ m N, γ * ∑ n ∈ Finset.Ico (m + 1) N, c n ≤ ω * √((m + 1 : ℕ) : ℝ) * ((c m + c (m + 1)) / 2)) (s N : ℕ) :
    ∑ n ∈ Finset.range N, (n : ℝ) ^ (s + 1) * c n ≤
      2 * (1 + ω * (s + 1) / γ * (ω * (s + 1) / γ * 2 ^ (s + 2)) ^ (2 * s + 1)) * B := by
  set a : ℝ := ω * (s + 1) / γ with ha
  have ha0 : 0 ≤ a := by positivity
  set K : ℝ := 1 + a * (a * 2 ^ (s + 2)) ^ (2 * s + 1) with hK
  have hK0 : 0 ≤ K := by positivity
  set w : ℕ → ℝ := fun m => ((m + 1 : ℕ) : ℝ) ^ (s + 1) - (m : ℝ) ^ (s + 1) with hw
  have hw0 : ∀ m, 0 ≤ w m := fun m => by
    simp only [hw, sub_nonneg]
    gcongr
    exact Nat.le_succ m
  -- the weights add up to the power
  have hwsum : ∀ n : ℕ, ∑ m ∈ Finset.range n, w m = (n : ℝ) ^ (s + 1) := fun n => by
    rw [hw, Finset.sum_range_sub (fun m : ℕ => (m : ℝ) ^ (s + 1))]
    simp
  -- the left side
  have hleft : ∑ m ∈ Finset.range N, w m * ∑ n ∈ Finset.Ico (m + 1) N, c n = ∑ n ∈ Finset.range N, (n : ℝ) ^ (s + 1) * c n := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm' (t' := Finset.range N) (s' := fun n => Finset.range n)
      (by intro m n; simp only [Finset.mem_range, Finset.mem_Ico]; omega)]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← Finset.sum_mul, hwsum]
  -- the right side
  have hterm : ∀ m, w m * (ω * √((m + 1 : ℕ) : ℝ) * ((c m + c (m + 1)) / 2)) ≤
      γ * a / 2 * (((m + 1 : ℕ) : ℝ) ^ s * √((m + 1 : ℕ) : ℝ) * c m) +
      γ * a / 2 * (((m + 1 : ℕ) : ℝ) ^ s * √((m + 1 : ℕ) : ℝ) * c (m + 1)) := fun m => by
    have h1 : 0 ≤ ω * √((m + 1 : ℕ) : ℝ) * ((c m + c (m + 1)) / 2) :=
      mul_nonneg (by positivity) (by linarith [hc m, hc (m + 1)])
    have h2 := mul_le_mul_of_nonneg_right (succ_pow_sub_pow_le s m) h1
    have h3 : γ * a = ω * (s + 1) := by rw [ha]; field_simp
    calc _ ≤ _ := h2
      _ = _ := by rw [h3]; ring
  set g : ℕ → ℝ := fun n => ((n + 1 : ℕ) : ℝ) ^ s * √((n + 1 : ℕ) : ℝ) * c n with hg
  have hg0 : ∀ n, 0 ≤ g n := fun n => mul_nonneg (by positivity) (hc n)
  -- only the shells below `N` enter: the tail of the last one is empty
  have hN : ∀ N : ℕ, γ * ∑ m ∈ Finset.range N, w m * ∑ n ∈ Finset.Ico (m + 1) N, c n ≤ γ * a * ∑ n ∈ Finset.range N, g n := by
    intro N
    rcases Nat.eq_zero_or_pos N with rfl | hNpos
    · simp
    obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hNpos.ne'
    rw [Nat.succ_eq_add_one, Finset.sum_range_succ, Finset.Ico_self, Finset.sum_empty, mul_zero, add_zero, Finset.mul_sum]
    have h1 : ∀ m ∈ Finset.range N, γ * (w m * ∑ n ∈ Finset.Ico (m + 1) (N + 1), c n) ≤
        γ * a / 2 * g m + γ * a / 2 * g (m + 1) := fun m _ => by
      have h2 := mul_le_mul_of_nonneg_left (htail m (N + 1)) (hw0 m)
      have h3 : ((m + 1 : ℕ) : ℝ) ^ s * √((m + 1 : ℕ) : ℝ) * c (m + 1) ≤ g (m + 1) := by
        have h4 : ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
        exact mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) h4 s) (Real.sqrt_le_sqrt h4)
          (Real.sqrt_nonneg _) (by positivity)) (hc _)
      have h5 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ γ * a / 2)
      have h6 := hterm m
      calc γ * (w m * ∑ n ∈ Finset.Ico (m + 1) (N + 1), c n) = w m * (γ * ∑ n ∈ Finset.Ico (m + 1) (N + 1), c n) := by ring
        _ ≤ _ := h2.trans (h6.trans (by linarith))
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h7 : ∑ m ∈ Finset.range N, g m ≤ ∑ m ∈ Finset.range (N + 1), g m := by
      rw [Finset.sum_range_succ]
      linarith [hg0 N]
    have h8 : ∑ m ∈ Finset.range N, g (m + 1) ≤ ∑ m ∈ Finset.range (N + 1), g m := by
      rw [Finset.sum_range_succ']
      linarith [hg0 0]
    have h9 : 0 ≤ γ * a / 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h7 h9, mul_le_mul_of_nonneg_left h8 h9]
  have h1 := hN N
  rw [hleft, mul_assoc] at h1
  have h2 := le_of_mul_le_mul_left h1 hγ
  have h3 : a * ∑ n ∈ Finset.range N, g n ≤ (∑ n ∈ Finset.range N, (n : ℝ) ^ (s + 1) * c n) / 2 +
      K * ∑ n ∈ Finset.range N, c n := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun n _ => ?_
    have h4 := mul_le_mul_of_nonneg_right (half_power_absorb s ha0 n) (hc n)
    calc a * g n = a * (((n + 1 : ℕ) : ℝ) ^ s * √((n + 1 : ℕ) : ℝ)) * c n := by rw [hg]; ring
      _ ≤ _ := h4
      _ = _ := by rw [hK]; ring
  have h5 := mul_le_mul_of_nonneg_left (hB N) hK0
  linarith

theorem sum_moment_le (hω : 0 ≤ L.omega) (hγ : 0 < L.gamma) (hν : 0 ≤ L.nu) (hC : L.IsCovariance C) {D : ℝ}
    (hK : L.Kraichnan D C) (s N : ℕ) :
    ∑ m ∈ Finset.range N, (m : ℝ) ^ s * (C m m).re ≤ momentBound L.omega L.gamma L.Q s := by
  cases s with
  | zero => simpa [momentBound] using trace_le hω hγ hν hC hK N
  | succ s =>
    exact moment_of_tail hC.diag_nonneg hω hγ (trace_le hω hγ hν hC hK) (tail_le hω hγ hν hC hK) s N

end AllShells

open AllShells

/-- **Uniform tail moments.** For every ladder with drainage, with any number of shells and any collision frequency, every moment of
the diagonal of a covariance solution is finite, and it is bounded by a constant that depends on `ω₀`, `γ_⊥`, `Q₀` and `s` only. -/
theorem tail_moment (hω : 0 ≤ L.omega) (hγ : 0 < L.gamma) (hν : 0 ≤ L.nu) (hC : L.IsCovariance C) {D : ℝ}
    (hK : L.Kraichnan D C) (s : ℕ) :
    (Summable fun m : ℕ => (m : ℝ) ^ s * (C m m).re) ∧
      ∑' m : ℕ, (m : ℝ) ^ s * (C m m).re ≤ momentBound L.omega L.gamma L.Q s := by
  have hnn : ∀ m : ℕ, 0 ≤ (m : ℝ) ^ s * (C m m).re := fun m => mul_nonneg (by positivity) (hC.diag_nonneg m)
  exact ⟨summable_of_sum_range_le hnn (sum_moment_le hω hγ hν hC hK s),
    Real.tsum_le_of_sum_range_le hnn (sum_moment_le hω hγ hν hC hK s)⟩

/-- the same bound for one entry: `m^s C_mm ≤ K_s` -/
theorem diag_moment_le (hω : 0 ≤ L.omega) (hγ : 0 < L.gamma) (hν : 0 ≤ L.nu) (hC : L.IsCovariance C) {D : ℝ}
    (hK : L.Kraichnan D C) (s m : ℕ) : (m : ℝ) ^ s * (C m m).re ≤ momentBound L.omega L.gamma L.Q s := by
  refine le_trans ?_ (sum_moment_le hω hγ hν hC hK s (m + 1))
  exact Finset.single_le_sum (f := fun m : ℕ => (m : ℝ) ^ s * (C m m).re)
    (fun m _ => mul_nonneg (by positivity) (hC.diag_nonneg m)) (Finset.self_mem_range_succ m)

end Ladder

end PlasmaEchoes
