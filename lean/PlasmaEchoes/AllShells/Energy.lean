-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEchoes.Defs

@[expose] public section

/-!
# The energy identity for square-summable matrices

The streaming term is skew, so on the box `m, n < N` only the flux through the boundary remains. For a square-summable matrix this
flux is small for arbitrarily large `N`. With drainage `γ_⊥ > 0` the left side of the white-noise equation is bounded below:
`2 γ_⊥ ‖X‖ ≤ ‖R‖` in the Hilbert--Schmidt norm.
-/

namespace PlasmaEchoes

open Filter Set
open scoped Topology ComplexConjugate ComplexOrder

namespace Ladder.AllShells

variable {L : Ladder}

/-- A summable nonnegative sequence is smaller than `ε / √N` for arbitrarily large `N`. -/
theorem frequently_flux_small {a : ℕ → ℝ} (ha : Summable a) (h0 : ∀ n, 0 ≤ a n) {w : ℝ} (hw : 0 ≤ w) {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ N : ℕ in atTop, w * √((N + 1 : ℕ) : ℝ) * (a N + a (N + 1)) < ε := by
  intro h
  have hs : Summable fun N : ℕ => (w + 1) / ε * (a N + a (N + 1)) :=
    (ha.add ((summable_nat_add_iff 1).2 ha)).mul_left _
  have key : Summable fun N : ℕ => 1 / ((N + 1 : ℕ) : ℝ) := by
    refine Summable.of_norm_bounded_eventually_nat hs ?_
    filter_upwards [h] with N hN
    have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have hone : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le N)
    have hA : 0 ≤ a N + a (N + 1) := add_nonneg (h0 _) (h0 _)
    have hsq : √((N + 1 : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by
      rw [Real.sqrt_le_left hpos.le]
      nlinarith
    have h1 : w * √((N + 1 : ℕ) : ℝ) * (a N + a (N + 1)) ≤ (w + 1) * ((N + 1 : ℕ) : ℝ) * (a N + a (N + 1)) := by
      refine mul_le_mul_of_nonneg_right ?_ hA
      exact mul_le_mul (by linarith) hsq (Real.sqrt_nonneg _) (by linarith)
    have h2 : ε ≤ (w + 1) * ((N + 1 : ℕ) : ℝ) * (a N + a (N + 1)) := (not_lt.1 hN).trans h1
    rw [Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_div_iff₀ hpos hε]
    linarith
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).1 key)

@[simp] theorem link_zero (L : Ladder) : L.link 0 = 0 := by simp [link]

theorem link_nonneg (hω : 0 ≤ L.omega) (m : ℕ) : 0 ≤ L.link m := by
  unfold link
  split_ifs
  · positivity
  · exact le_rfl

theorem link_le (hω : 0 ≤ L.omega) (m : ℕ) : L.link m ≤ L.omega * √(m : ℝ) := by
  unfold link
  split_ifs
  · exact le_rfl
  · positivity

theorem damping_ge (hν : 0 ≤ L.nu) (m : ℕ) : L.gamma ≤ L.damping m := by
  unfold damping
  have : 0 ≤ L.nu * (m : ℝ) ^ L.p := by positivity
  linarith

/-- Streaming is skew: only the boundary term is left. -/
theorem sum_stream (L : Ladder) (ψ : ℕ → ℂ) (N : ℕ) :
    ∑ m ∈ Finset.range N, (conj (ψ m) * L.stream ψ m).re = L.link N * (conj (ψ (N - 1)) * ψ N).re := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [stream, Nat.add_sub_cancel, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
    ring

/-- The skew identity on the box `m, n < N`. -/
theorem box_identity (L : Ladder) (X : ℕ → ℕ → ℂ) (N : ℕ) :
    ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
      (conj (X m n) * (L.stream (fun j => X j n) m + L.stream (fun j => X m j) n)).re =
    L.link N * (∑ n ∈ Finset.range N, (conj (X (N - 1) n) * X N n).re +
      ∑ m ∈ Finset.range N, (conj (X m (N - 1)) * X m N).re) := by
  simp only [mul_add, Complex.add_re, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => sum_stream L (fun j => X j n) N
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => sum_stream L (fun j => X m j) N

/-- the square norm of the row and the column with index `k` -/
noncomputable def shell (X : ℕ → ℕ → ℂ) (k : ℕ) : ℝ := ∑' n, ‖X k n‖ ^ 2 + ∑' n, ‖X n k‖ ^ 2

theorem shell_nonneg (X : ℕ → ℕ → ℂ) (k : ℕ) : 0 ≤ shell X k :=
  add_nonneg (tsum_nonneg fun _ => by positivity) (tsum_nonneg fun _ => by positivity)

theorem summable_shell {X : ℕ → ℕ → ℂ} (hX : Summable fun x : ℕ × ℕ => ‖X x.1 x.2‖ ^ 2) : Summable (shell X) :=
  hX.prod.add (hX.prod_symm.prod)

theorem neg_re_conj_mul_le (z w : ℂ) : -(conj z * w).re ≤ (‖z‖ ^ 2 + ‖w‖ ^ 2) / 2 := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply, Complex.mul_re,
    Complex.conj_re, Complex.conj_im]
  nlinarith [sq_nonneg (z.re + w.re), sq_nonneg (z.im + w.im)]

theorem re_conj_mul_le (z w : ℂ) {c : ℝ} (hc : 0 < c) : (conj z * w).re ≤ c * ‖z‖ ^ 2 + ‖w‖ ^ 2 / (4 * c) := by
  have h1 : (conj z * w).re ≤ ‖z‖ * ‖w‖ := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_conj]
  have h2 : c * ‖z‖ ^ 2 + ‖w‖ ^ 2 / (4 * c) - ‖z‖ * ‖w‖ = (2 * c * ‖z‖ - ‖w‖) ^ 2 / (4 * c) := by
    field_simp
    ring
  have h3 : 0 ≤ (2 * c * ‖z‖ - ‖w‖) ^ 2 / (4 * c) := by positivity
  linarith

/-- The boundary flux of a square-summable matrix. -/
theorem neg_boundary_le (hω : 0 ≤ L.omega) {X : ℕ → ℕ → ℂ} (hX : Summable fun x : ℕ × ℕ => ‖X x.1 x.2‖ ^ 2) (N : ℕ) :
    -(L.link (N + 1) * (∑ n ∈ Finset.range (N + 1), (conj (X (N + 1 - 1) n) * X (N + 1) n).re +
      ∑ m ∈ Finset.range (N + 1), (conj (X m (N + 1 - 1)) * X m (N + 1)).re)) ≤
    L.omega * √((N + 1 : ℕ) : ℝ) * (shell X N + shell X (N + 1)) := by
  have hrow : ∀ k, Summable fun n => ‖X k n‖ ^ 2 := fun k => hX.prod_factor k
  have hcol : ∀ k, Summable fun n => ‖X n k‖ ^ 2 := fun k => hX.prod_symm.prod_factor k
  have hr : ∀ k, ∑ n ∈ Finset.range (N + 1), ‖X k n‖ ^ 2 ≤ ∑' n, ‖X k n‖ ^ 2 := fun k =>
    (hrow k).sum_le_tsum _ fun _ _ => by positivity
  have hc : ∀ k, ∑ n ∈ Finset.range (N + 1), ‖X n k‖ ^ 2 ≤ ∑' n, ‖X n k‖ ^ 2 := fun k =>
    (hcol k).sum_le_tsum _ fun _ _ => by positivity
  have h1 : -∑ n ∈ Finset.range (N + 1), (conj (X N n) * X (N + 1) n).re ≤
      (∑' n, ‖X N n‖ ^ 2 + ∑' n, ‖X (N + 1) n‖ ^ 2) / 2 := by
    calc _ = ∑ n ∈ Finset.range (N + 1), -(conj (X N n) * X (N + 1) n).re := by rw [Finset.sum_neg_distrib]
      _ ≤ ∑ n ∈ Finset.range (N + 1), (‖X N n‖ ^ 2 + ‖X (N + 1) n‖ ^ 2) / 2 :=
        Finset.sum_le_sum fun n _ => neg_re_conj_mul_le _ _
      _ = (∑ n ∈ Finset.range (N + 1), ‖X N n‖ ^ 2 + ∑ n ∈ Finset.range (N + 1), ‖X (N + 1) n‖ ^ 2) / 2 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib]
      _ ≤ _ := by linarith [hr N, hr (N + 1)]
  have h2 : -∑ m ∈ Finset.range (N + 1), (conj (X m N) * X m (N + 1)).re ≤
      (∑' n, ‖X n N‖ ^ 2 + ∑' n, ‖X n (N + 1)‖ ^ 2) / 2 := by
    calc _ = ∑ m ∈ Finset.range (N + 1), -(conj (X m N) * X m (N + 1)).re := by rw [Finset.sum_neg_distrib]
      _ ≤ ∑ m ∈ Finset.range (N + 1), (‖X m N‖ ^ 2 + ‖X m (N + 1)‖ ^ 2) / 2 :=
        Finset.sum_le_sum fun n _ => neg_re_conj_mul_le _ _
      _ = (∑ m ∈ Finset.range (N + 1), ‖X m N‖ ^ 2 + ∑ m ∈ Finset.range (N + 1), ‖X m (N + 1)‖ ^ 2) / 2 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib]
      _ ≤ _ := by linarith [hc N, hc (N + 1)]
  have hs : 0 ≤ shell X N + shell X (N + 1) := add_nonneg (shell_nonneg _ _) (shell_nonneg _ _)
  have h3 : -(∑ n ∈ Finset.range (N + 1), (conj (X N n) * X (N + 1) n).re +
      ∑ m ∈ Finset.range (N + 1), (conj (X m N) * X m (N + 1)).re) ≤ shell X N + shell X (N + 1) := by
    have e : shell X N + shell X (N + 1) = (∑' n, ‖X N n‖ ^ 2 + ∑' n, ‖X (N + 1) n‖ ^ 2) +
      (∑' n, ‖X n N‖ ^ 2 + ∑' n, ‖X n (N + 1)‖ ^ 2) := by
      unfold shell
      ring
    linarith
  calc _ = L.link (N + 1) * -(∑ n ∈ Finset.range (N + 1), (conj (X N n) * X (N + 1) n).re +
      ∑ m ∈ Finset.range (N + 1), (conj (X m N) * X m (N + 1)).re) := by simp only [Nat.add_sub_cancel]; ring
    _ ≤ L.link (N + 1) * (shell X N + shell X (N + 1)) := mul_le_mul_of_nonneg_left h3 (link_nonneg hω _)
    _ ≤ _ := mul_le_mul_of_nonneg_right (link_le hω _) hs

/-- the echo term is dissipative -/
theorem echo_re_nonneg {D : ℝ} (hD : 0 ≤ D) (z : ℂ) (m n : ℕ) :
    0 ≤ (conj z * (2 * D * (z - (-1) ^ m * z * (-1) ^ n))).re := by
  have hz : 0 ≤ z.re * z.re + z.im * z.im := by nlinarith [mul_self_nonneg z.re, mul_self_nonneg z.im]
  rcases neg_one_pow_eq_or ℂ m with hm | hm <;> rcases neg_one_pow_eq_or ℂ n with hn | hn <;> rw [hm, hn]
  · simp
  · have e : conj z * (2 * D * (z - 1 * z * -1)) = ((4 * D * (z.re * z.re + z.im * z.im) : ℝ) : ℂ) := by
      rw [← Complex.normSq_apply]
      push_cast
      rw [Complex.normSq_eq_conj_mul_self]
      ring
    rw [e, Complex.ofReal_re]
    positivity
  · have e : conj z * (2 * D * (z - -1 * z * 1)) = ((4 * D * (z.re * z.re + z.im * z.im) : ℝ) : ℂ) := by
      rw [← Complex.normSq_apply]
      push_cast
      rw [Complex.normSq_eq_conj_mul_self]
      ring
    rw [e, Complex.ofReal_re]
    positivity
  · simp

/-- One entry of the energy balance. -/
theorem entry_energy (hγ : 0 < L.gamma) (hν : 0 ≤ L.nu) {D : ℝ} (hD : 0 ≤ D) {X R : ℕ → ℕ → ℂ}
    (h : ∀ m n, L.lyapunov X m n + 2 * D * (X m n - (-1) ^ m * X m n * (-1) ^ n) = R m n) (m n : ℕ) :
    L.gamma * ‖X m n‖ ^ 2 ≤ ‖R m n‖ ^ 2 / (4 * L.gamma) -
      (conj (X m n) * (L.stream (fun j => X j n) m + L.stream (fun j => X m j) n)).re := by
  have h1 := re_conj_mul_le (X m n) (R m n) hγ
  have h2 := echo_re_nonneg hD (X m n) m n
  have h3 : (conj (X m n) * ((L.damping m + L.damping n : ℝ) * X m n)).re = (L.damping m + L.damping n) * ‖X m n‖ ^ 2 := by
    have e : conj (X m n) * ((L.damping m + L.damping n : ℝ) * X m n) =
        (((L.damping m + L.damping n) * ‖X m n‖ ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self]
      ring
    rw [e, Complex.ofReal_re]
  have h4 : 2 * L.gamma * ‖X m n‖ ^ 2 ≤ (L.damping m + L.damping n) * ‖X m n‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith [damping_ge hν m, damping_ge hν n]) (by positivity)
  have h5 : (conj (X m n) * R m n).re =
      (conj (X m n) * (L.stream (fun j => X j n) m + L.stream (fun j => X m j) n)).re +
      (conj (X m n) * ((L.damping m + L.damping n : ℝ) * X m n)).re +
      (conj (X m n) * (2 * D * (X m n - (-1) ^ m * X m n * (-1) ^ n))).re := by
    rw [← h m n, lyapunov, ← Complex.add_re, ← Complex.add_re]
    congr 1
    ring
  linarith

/-- **The energy estimate.** If `L X + X Lᵀ + 2 D (X - P X P) = R` with square-summable `X` and `R`, then `2 γ_⊥ ‖X‖ ≤ ‖R‖`. -/
theorem energy_estimate (hω : 0 ≤ L.omega) (hγ : 0 < L.gamma) (hν : 0 ≤ L.nu) {D : ℝ} (hD : 0 ≤ D) {X R : ℕ → ℕ → ℂ}
    (hX : Summable fun x : ℕ × ℕ => ‖X x.1 x.2‖ ^ 2) (hR : Summable fun x : ℕ × ℕ => ‖R x.1 x.2‖ ^ 2)
    (h : ∀ m n, L.lyapunov X m n + 2 * D * (X m n - (-1) ^ m * X m n * (-1) ^ n) = R m n) :
    (2 * L.gamma) ^ 2 * ∑' x : ℕ × ℕ, ‖X x.1 x.2‖ ^ 2 ≤ ∑' x : ℕ × ℕ, ‖R x.1 x.2‖ ^ 2 := by
  set B : ℝ := ∑' x : ℕ × ℕ, ‖R x.1 x.2‖ ^ 2 with hB
  have box : ∀ N : ℕ, L.gamma * ∑ x ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1), ‖X x.1 x.2‖ ^ 2 ≤
      B / (4 * L.gamma) + L.omega * √((N + 1 : ℕ) : ℝ) * (shell X N + shell X (N + 1)) := by
    intro N
    have h1 : ∑ x ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1), L.gamma * ‖X x.1 x.2‖ ^ 2 ≤
        ∑ x ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1), (‖R x.1 x.2‖ ^ 2 / (4 * L.gamma) -
          (conj (X x.1 x.2) * (L.stream (fun j => X j x.2) x.1 + L.stream (fun j => X x.1 j) x.2)).re) :=
      Finset.sum_le_sum fun x _ => entry_energy hγ hν hD h x.1 x.2
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_product
      (f := fun x : ℕ × ℕ => (conj (X x.1 x.2) * (L.stream (fun j => X j x.2) x.1 + L.stream (fun j => X x.1 j) x.2)).re),
      box_identity] at h1
    have h2 := neg_boundary_le hω hX N
    have h3 : (∑ x ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1), ‖R x.1 x.2‖ ^ 2) / (4 * L.gamma) ≤ B / (4 * L.gamma) := by
      gcongr
      exact hR.sum_le_tsum _ fun _ _ => by positivity
    linarith
  have fin : ∀ s : Finset (ℕ × ℕ), ∑ x ∈ s, ‖X x.1 x.2‖ ^ 2 ≤ B / (4 * L.gamma) / L.gamma := by
    intro s
    rw [le_div_iff₀ hγ]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨K₁, hK₁⟩ := (s.image Prod.fst).exists_nat_subset_range
    obtain ⟨K₂, hK₂⟩ := (s.image Prod.snd).exists_nat_subset_range
    obtain ⟨N, hN, hNε⟩ := ((frequently_flux_small (summable_shell hX) (shell_nonneg X) hω hε).forall_exists_of_atTop
      (max K₁ K₂))
    have hsub : s ⊆ Finset.range (N + 1) ×ˢ Finset.range (N + 1) := by
      intro x hx
      have h1 := Finset.mem_range.1 (hK₁ (Finset.mem_image_of_mem Prod.fst hx))
      have h2 := Finset.mem_range.1 (hK₂ (Finset.mem_image_of_mem Prod.snd hx))
      have h3 := le_max_left K₁ K₂
      have h4 := le_max_right K₁ K₂
      simp only [Finset.mem_product, Finset.mem_range]
      omega
    have h5 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x : ℕ × ℕ => ‖X x.1 x.2‖ ^ 2) hsub
      fun _ _ _ => by positivity
    have h6 := mul_le_mul_of_nonneg_left h5 hγ.le
    have h7 := box N
    linarith
  have h8 : ∑' x : ℕ × ℕ, ‖X x.1 x.2‖ ^ 2 ≤ B / (4 * L.gamma) / L.gamma := hX.tsum_le_of_sum_le fin
  calc _ ≤ (2 * L.gamma) ^ 2 * (B / (4 * L.gamma) / L.gamma) := by gcongr
    _ = B := by field_simp; ring

/-- With drainage the homogeneous equation has only the zero solution among the square-summable matrices. -/
theorem eq_zero_of_homogeneous (hω : 0 ≤ L.omega) (hγ : 0 < L.gamma) (hν : 0 ≤ L.nu) {D : ℝ} (hD : 0 ≤ D) {X : ℕ → ℕ → ℂ}
    (hX : Summable fun x : ℕ × ℕ => ‖X x.1 x.2‖ ^ 2)
    (h : ∀ m n, L.lyapunov X m n + 2 * D * (X m n - (-1) ^ m * X m n * (-1) ^ n) = 0) : X = 0 := by
  have h1 := energy_estimate (R := fun _ _ => 0) hω hγ hν hD hX (by simp [summable_zero]) h
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, tsum_zero] at h1
  have h2 : ∑' x : ℕ × ℕ, ‖X x.1 x.2‖ ^ 2 ≤ 0 := by
    have : 0 < (2 * L.gamma) ^ 2 := by positivity
    exact nonpos_of_mul_nonpos_right h1 this
  funext m n
  have h3 := hX.le_tsum (m, n) fun _ _ => by positivity
  have h4 : ‖X m n‖ ^ 2 ≤ 0 := h3.trans h2
  simpa using le_antisymm h4 (by positivity)

/-- the left side of the white-noise equation is linear -/
theorem lyapunov_sub (L : Ladder) (X Y : ℕ → ℕ → ℂ) (m n : ℕ) :
    L.lyapunov (fun i j => X i j - Y i j) m n = L.lyapunov X m n - L.lyapunov Y m n := by
  simp only [lyapunov, stream]
  ring

/-- Two square-summable solutions agree. -/
theorem kraichnan_unique (hω : 0 ≤ L.omega) (hγ : 0 < L.gamma) (hν : 0 ≤ L.nu) {D : ℝ} (hD : 0 ≤ D) {X Y : ℕ → ℕ → ℂ}
    (hX : Summable fun x : ℕ × ℕ => ‖X x.1 x.2‖ ^ 2) (hY : Summable fun x : ℕ × ℕ => ‖Y x.1 x.2‖ ^ 2)
    (hKX : L.Kraichnan D X) (hKY : L.Kraichnan D Y) : X = Y := by
  have hs : Summable fun x : ℕ × ℕ => ‖X x.1 x.2 - Y x.1 x.2‖ ^ 2 := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun x => ?_) ((hX.mul_left 2).add (hY.mul_left 2))
    have h1 := norm_sub_le (X x.1 x.2) (Y x.1 x.2)
    have h2 := norm_nonneg (X x.1 x.2 - Y x.1 x.2)
    nlinarith [sq_nonneg (‖X x.1 x.2‖ - ‖Y x.1 x.2‖)]
  have h0 := eq_zero_of_homogeneous (X := fun i j => X i j - Y i j) hω hγ hν hD hs (fun m n => by
    have h1 := hKX m n
    have h2 := hKY m n
    rw [lyapunov_sub]
    linear_combination h1 - h2)
  funext m n
  exact sub_eq_zero.1 (congrFun (congrFun h0 m) n)

end Ladder.AllShells

end PlasmaEchoes
