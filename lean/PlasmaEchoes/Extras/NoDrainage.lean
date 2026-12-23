-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEchoes.AllShells
public import PlasmaEchoes.Skew

@[expose] public section

/-!
# The white-noise equation on all shells without drainage

Collisions alone bound the trace above shell `0`. The equation at the entry `(0, 1)` bounds the energy of shell `0` by a quadratic
inequality, uniformly in the truncation. Then the truncations converge entry by entry as with drainage.
-/

namespace PlasmaEchoes

open Filter Set
open scoped Topology ComplexConjugate ComplexOrder

namespace Ladder.NoDrainage

variable {L : Ladder}

/-- An equation with nonnegative damping and a nonnegative extra rate for each entry has only the zero solution among the
square-summable matrices, also without drainage. -/
theorem damped_zero (hL : L.Admissible) {ρ : ℕ → ℕ → ℝ} (hρ : ∀ m n, 0 ≤ ρ m n) {X : ℕ → ℕ → ℂ} (sX : SqSummable X)
    (h : ∀ m n, L.lyapunov X m n + ρ m n * X m n = 0) : X = 0 := by
  have hω := hL.omega_pos.le
  set F : ℕ → ℕ → ℝ := fun m n => (L.damping m + L.damping n + ρ m n) * ‖X m n‖ ^ 2 with hF
  have hd : ∀ m n, 0 ≤ L.damping m + L.damping n := fun m n =>
    add_nonneg (Ladder.damping_nonneg hL m) (Ladder.damping_nonneg hL n)
  have hF0 : ∀ m n, 0 ≤ F m n := fun m n => mul_nonneg (add_nonneg (hd m n) (hρ m n)) (by positivity)
  have entry : ∀ m n, F m n = -(conj (X m n) * (L.stream (fun j => X j n) m + L.stream (fun j => X m j) n)).re := by
    intro m n
    have h1 := congrArg (fun z => (conj (X m n) * z).re) (h m n)
    simp only [lyapunov, mul_zero, Complex.zero_re] at h1
    simp only [hF]
    generalize L.stream (fun j => X j n) m + L.stream (fun j => X m j) n = s at h1 ⊢
    generalize X m n = x at h1 ⊢
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] at h1 ⊢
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
  have hentry : ∀ m n, (¬ (m = 0 ∧ n = 0) ∨ 0 < L.gamma) → X m n = 0 := fun m n h => by
    have h1 := damping_add_pos hL h
    rcases mul_eq_zero.1 (hzero m n) with h3 | h3
    · linarith [hρ m n]
    · simpa using h3
  ext m n
  by_cases h0 : ¬ (m = 0 ∧ n = 0) ∨ 0 < L.gamma
  · exact hentry m n h0
  · rw [not_or, not_not] at h0
    have hγ0 : L.gamma = 0 := le_antisymm (not_lt.1 h0.2) hL.gamma_nonneg
    have hl : L.link 1 ≠ 0 := by
      have : ((1 : ℕ) : ℕ∞) < L.M := lt_of_lt_of_le (by norm_num) (hL.size.2 hγ0)
      unfold link; rw [ite_eq_left this]
      have := hL.omega_pos
      simp; exact this.ne'
    have g := h 0 1
    simp only [lyapunov, stream, Ladder.link_zero, hentry 0 1 (Or.inl (by simp)), hentry 1 1 (Or.inl (by simp)),
      hentry 0 2 (Or.inl (by simp)), zero_add, Nat.reduceAdd, Nat.sub_self, mul_zero, sub_zero, add_zero, zero_sub,
      neg_eq_zero, mul_eq_zero, Complex.ofReal_eq_zero, hl, false_or, Complex.ofReal_zero] at g
    rw [h0.1.1, h0.1.2]; exact g

/-- the rate of the echo term at one entry -/
noncomputable def echoRate (D : ℝ) (m n : ℕ) : ℝ := 2 * D * (1 - (-1) ^ m * (-1) ^ n)

theorem echoRate_nonneg {D : ℝ} (hD : 0 ≤ D) (m n : ℕ) : 0 ≤ echoRate D m n := by
  unfold echoRate
  rcases neg_one_pow_eq_or ℝ m with h | h <;> rcases neg_one_pow_eq_or ℝ n with h' | h' <;> rw [h, h'] <;> norm_num <;> linarith

/-- Two square-summable solutions agree, with or without drainage. -/
theorem kraichnan_unique (hL : L.Admissible) {D : ℝ} (hD : 0 ≤ D) {X Y : ℕ → ℕ → ℂ} (hX : SqSummable X) (hY : SqSummable Y)
    (hKX : L.Kraichnan D X) (hKY : L.Kraichnan D Y) : X = Y := by
  have hs : SqSummable fun m n => X m n - Y m n := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun x => ?_) ((hX.mul_left 2).add (hY.mul_left 2))
    have h1 := norm_sub_le (X x.1 x.2) (Y x.1 x.2)
    nlinarith [norm_nonneg (X x.1 x.2 - Y x.1 x.2), sq_nonneg (‖X x.1 x.2‖ - ‖Y x.1 x.2‖)]
  have h0 := damped_zero hL (echoRate_nonneg hD) hs fun m n => by
    have h1 := hKX m n
    have h2 := hKY m n
    rw [AllShells.lyapunov_sub, echoRate]
    push_cast
    linear_combination h1 - h2
  funext m n
  exact sub_eq_zero.1 (congrFun (congrFun h0 m) n)

/-! ### The uniform trace bound without drainage -/

/-- Without drainage the collisions bound the trace above shell `0`. -/
theorem upper_trace_le (hL : L.Admissible) (hγ : L.gamma = 0) {C : ℕ → ℕ → ℂ} (hC : L.IsCovariance C) {D : ℝ}
    (hK : L.Kraichnan D C) (N : ℕ) : ∑ m ∈ Finset.range N, (C (m + 1) (m + 1)).re ≤ L.Q / L.nu := by
  have hν : 0 < L.nu := by have := hL.sink; rwa [hγ, zero_add] at this
  have h := AllShells.hasSum_damping hL.omega_pos.le hL.gamma_nonneg hL.nu_nonneg hC hK
  have hnn : ∀ m, 0 ≤ L.damping m * (C m m).re := fun m => mul_nonneg (Ladder.damping_nonneg hL m) (hC.diag_nonneg m)
  rw [le_div_iff₀' hν, Finset.mul_sum]
  have h1 : ∑ m ∈ Finset.range N, L.nu * (C (m + 1) (m + 1)).re ≤
      ∑ m ∈ Finset.range N, L.damping (m + 1) * (C (m + 1) (m + 1)).re := by
    refine Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_right ?_ (hC.diag_nonneg _)
    have h2 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ L.p := one_le_pow₀ (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m))
    rw [damping, hγ, zero_add]
    nlinarith
  have h3 := sum_le_hasSum (Finset.range (N + 1)) (fun m _ => hnn m) h
  rw [Finset.sum_range_succ'] at h3
  linarith [hnn 0]

/-- the real part of the equation at the entry `(0, 1)` -/
theorem entry_zero_one (hL : L.Admissible) (hγ : L.gamma = 0) {C : ℕ → ℕ → ℂ} {D : ℝ} (hK : L.Kraichnan D C) :
    L.omega * (C 0 0).re = L.omega * (C 1 1).re + L.link 2 * (C 0 2).re + (L.nu + 4 * D) * (C 0 1).re := by
  have hl : L.link 1 = L.omega := by
    have : ((1 : ℕ) : ℕ∞) < L.M := lt_of_lt_of_le (by norm_num) (hL.size.2 hγ)
    unfold link; rw [ite_eq_left this]; simp
  have hd : L.damping 0 + L.damping 1 = L.nu := by
    simp [damping, hγ, zero_pow hL.p_pos.ne']
  have h := congrArg Complex.re (hK 0 1)
  have hs : L.source 0 1 = 0 := by simp [source]
  have he : 2 * (D : ℂ) * (C 0 1 - (-1) ^ 0 * C 0 1 * (-1) ^ 1) = ((4 * D : ℝ) : ℂ) * C 0 1 := by push_cast; ring
  rw [hs, he, lyapunov, hd] at h
  simp only [stream, Ladder.link_zero, zero_add, Nat.reduceAdd, Nat.sub_self, Complex.ofReal_zero, zero_mul, sub_zero, hl,
    Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.zero_re] at h
  linarith

/-- the bound of the trace without drainage -/
noncomputable def traceBound (ω ν D Q : ℝ) : ℝ := (3 + (2 * ω + ν + 4 * D) ^ 2 / ω ^ 2) * (Q / ν)

/-- **The trace bound without drainage.** It does not depend on the truncation. -/
theorem trace_le (hL : L.Admissible) (hγ : L.gamma = 0) {C : ℕ → ℕ → ℂ} (hC : L.IsCovariance C) {D : ℝ} (hD : 0 ≤ D)
    (hK : L.Kraichnan D C) (N : ℕ) : ∑ m ∈ Finset.range N, (C m m).re ≤ traceBound L.omega L.nu D L.Q := by
  have hω := hL.omega_pos
  have hν := hL.nu_nonneg
  set b : ℝ := L.Q / L.nu with hb
  set c : ℝ := 2 * L.omega + L.nu + 4 * D with hc
  have hc0 : 0 ≤ c := by positivity
  have hup := upper_trace_le hL hγ hC hK
  have hb0 : 0 ≤ b := by simpa using hup 0
  have h1 : (C 1 1).re ≤ b := by simpa using hup 1
  have h2 : (C 2 2).re ≤ b := by
    have := hup 2
    rw [Finset.sum_range_succ, Finset.sum_range_one] at this
    linarith [hC.diag_nonneg 1, this]
  set a : ℝ := (C 0 0).re with ha
  have ha0 : 0 ≤ a := hC.diag_nonneg 0
  -- both off-diagonal entries are bounded by `√(a b)`
  have hoff : ∀ n, (C n n).re ≤ b → (C 0 n).re ≤ √(a * b) := fun n hn => by
    refine (Complex.re_le_norm _).trans (Real.le_sqrt_of_sq_le ((hC.norm_sq_le 0 n).trans ?_))
    exact mul_le_mul_of_nonneg_left hn ha0
  set s : ℝ := √(a * b) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s ^ 2 = a * b := Real.sq_sqrt (by positivity)
  have hl0 : 0 ≤ L.link 2 := Ladder.link_nonneg hω.le 2
  have hl2 : L.link 2 ≤ 2 * L.omega := by
    refine (Ladder.link_le hω.le 2).trans ?_
    have : √((2 : ℕ) : ℝ) ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    nlinarith
  have hentry := entry_zero_one hL hγ hK
  have h3 : L.link 2 * (C 0 2).re ≤ 2 * L.omega * s :=
    (mul_le_mul_of_nonneg_left (hoff 2 h2) hl0).trans (mul_le_mul_of_nonneg_right hl2 hs0)
  have h4 : (L.nu + 4 * D) * (C 0 1).re ≤ (L.nu + 4 * D) * s := mul_le_mul_of_nonneg_left (hoff 1 h1) (by positivity)
  have h5 : L.omega * a ≤ L.omega * b + c * s := by
    have := mul_le_mul_of_nonneg_left h1 hω.le
    rw [hc]; linarith
  -- the quadratic inequality
  have h6 : a ≤ (2 + c ^ 2 / L.omega ^ 2) * b := by
    have h7 : 2 * L.omega * (c * s) ≤ L.omega ^ 2 * a + c ^ 2 * b := by
      have h8 : (2 * L.omega * (c * s)) ^ 2 ≤ (L.omega ^ 2 * a + c ^ 2 * b) ^ 2 := by
        have : (2 * L.omega * (c * s)) ^ 2 = 4 * (L.omega ^ 2 * a) * (c ^ 2 * b) := by
          rw [show (2 * L.omega * (c * s)) ^ 2 = 4 * L.omega ^ 2 * c ^ 2 * s ^ 2 by ring, hss]; ring
        rw [this]
        nlinarith [sq_nonneg (L.omega ^ 2 * a - c ^ 2 * b)]
      exact (sq_le_sq₀ (by positivity) (by positivity)).1 h8
    have h9 : L.omega ^ 2 * a ≤ 2 * L.omega ^ 2 * b + c ^ 2 * b := by nlinarith
    have h10 : (2 + c ^ 2 / L.omega ^ 2) * b = (2 * L.omega ^ 2 * b + c ^ 2 * b) / L.omega ^ 2 := by field_simp
    rw [h10, le_div_iff₀ (by positivity)]
    linarith
  have h11 : ∑ m ∈ Finset.range N, (C m m).re ≤ ∑ m ∈ Finset.range (N + 1), (C m m).re := by
    rw [Finset.sum_range_succ]; linarith [hC.diag_nonneg N]
  refine h11.trans ?_
  rw [Finset.sum_range_succ', traceBound, ← hb, ← hc]
  have h12 : (3 + c ^ 2 / L.omega ^ 2) * b = (2 + c ^ 2 / L.omega ^ 2) * b + b := by ring
  rw [h12]
  linarith [hup N]

/-! ### Existence by compactness -/

/-- **Existence from a uniform trace bound.** If the traces of the solutions on the truncations have a common bound, then a
subsequence converges to a solution on all shells. -/
theorem exists_covariance_of_trace_le (hL : L.Admissible) (hM : L.M = ⊤) {D : ℝ} (hD : 0 ≤ D) {B : ℝ}
    (hB : ∀ (N : ℕ) (C : ℕ → ℕ → ℂ), (AllShells.truncate L N).IsCovariance C → (AllShells.truncate L N).Kraichnan D C →
      ∀ K, ∑ m ∈ Finset.range K, (C m m).re ≤ B) :
    ∃ C, L.IsCovariance C ∧ L.Kraichnan D C ∧ ∀ m n, conj (C m n) = C m n := by
  choose Y hYC hYK hYr _ using fun N =>
    kraichnan_finite (AllShells.truncate_admissible hL N) (ENat.natCast_ne_top (N + 2)) hD
  have hB0 : 0 ≤ B := by simpa using hB 0 _ (hYC 0) (hYK 0) 0
  have hbound : ∀ N m n, ‖Y N m n‖ ≤ B := fun N m n => by
    have hd : ∀ k, (Y N k k).re ≤ B := fun k => by
      refine le_trans ?_ (hB N _ (hYC N) (hYK N) (k + 1))
      exact Finset.single_le_sum (f := fun m : ℕ => (Y N m m).re) (fun m _ => (hYC N).diag_nonneg m) (Finset.self_mem_range_succ k)
    refine (sq_le_sq₀ (norm_nonneg _) hB0).1 (((hYC N).norm_sq_le m n).trans ?_)
    rw [sq]
    exact mul_le_mul (hd m) (hd n) ((hYC N).diag_nonneg n) hB0
  have hcomp : IsCompact (Set.univ.pi fun _ : ℕ => Set.univ.pi fun _ : ℕ => Metric.closedBall (0 : ℂ) B) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  obtain ⟨X, -, φ, hφ, hlim⟩ := hcomp.tendsto_subseq (x := Y) fun N => by
    simp only [Set.mem_univ_pi, mem_closedBall_zero_iff]
    exact hbound N
  have h : ∀ m n, Tendsto (fun i => Y (φ i) m n) atTop (𝓝 (X m n)) := fun m n =>
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hlim m) n
  have hpsd := AllShells.posSemidef_of_tendsto h fun i => (hYC (φ i)).posSemidef
  refine ⟨X, ⟨hpsd, ?_, fun m n hmn => ?_⟩, fun m n => ?_, fun m n => ?_⟩
  · have hnn : ∀ m, 0 ≤ (X m m).re := fun m => (Complex.le_def.1 (hpsd.diag_nonneg (i := m))).1
    refine summable_of_sum_range_le (c := B) hnn fun N => ?_
    refine le_of_tendsto' (tendsto_finsetSum (Finset.range N) fun m _ => (Complex.continuous_re.tendsto _).comp (h m m)) fun i => ?_
    exact hB (φ i) _ (hYC _) (hYK _) N
  · exact absurd ⟨hM ▸ ENat.natCast_lt_top m, hM ▸ ENat.natCast_lt_top n⟩ hmn
  · refine tendsto_nhds_unique (f := fun i => L.lyapunov (Y (φ i)) m n +
      2 * D * (Y (φ i) m n - (-1) ^ m * Y (φ i) m n * (-1) ^ n)) (l := atTop) ?_ ?_
    · exact (AllShells.tendsto_lyapunov L h m n).add (((h m n).sub (((h m n).const_mul _).mul_const _)).const_mul _)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (max m n)] with i hi
      have h1 : max m n ≤ φ i := hi.trans (hφ.id_le i)
      have h2 := hYK (φ i) m n
      rw [AllShells.truncate_lyapunov hM _ ((le_max_left m n).trans h1) ((le_max_right m n).trans h1)] at h2
      rw [h2]
      rfl
  · exact tendsto_nhds_unique ((Complex.continuous_conj.tendsto _).comp (h m n)) ((h m n).congr fun i => (hYr (φ i) m n).symm)

/-- Existence without drainage. -/
theorem exists_covariance (hL : L.Admissible) (hM : L.M = ⊤) (hγ : L.gamma = 0) {D : ℝ} (hD : 0 ≤ D) :
    ∃ C, L.IsCovariance C ∧ L.Kraichnan D C ∧ ∀ m n, conj (C m n) = C m n :=
  exists_covariance_of_trace_le hL hM hD (B := traceBound L.omega L.nu D L.Q) fun N _ hC hK K =>
    trace_le (L := AllShells.truncate L N) (AllShells.truncate_admissible hL N) hγ hC hD hK K

end Ladder.NoDrainage

end PlasmaEchoes
