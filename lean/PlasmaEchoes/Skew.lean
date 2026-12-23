-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEchoes.Defs

@[expose] public section

/-!
# The energy method for square-summable matrices

Streaming is skew-symmetric. On a square `m, n < N` only the terms at the edge remain, and for square-summable matrices they are
small for arbitrarily large `N`, because `∑ 1 / N` diverges.
-/

namespace PlasmaEchoes

open Filter Set
open scoped Topology ComplexConjugate

namespace Ladder

variable {L : Ladder}

lemma link_zero : L.link 0 = 0 := by simp [link]

lemma link_nonneg (hω : 0 ≤ L.omega) (m : ℕ) : 0 ≤ L.link m := by unfold link; split_ifs <;> positivity

lemma link_le (hω : 0 ≤ L.omega) (m : ℕ) : L.link m ≤ L.omega * √(m : ℝ) := by unfold link; split_ifs <;> [exact le_rfl; positivity]

lemma damping_nonneg (hL : L.Admissible) (m : ℕ) : 0 ≤ L.damping m := by
  have := hL.gamma_nonneg; have := hL.nu_nonneg; unfold damping; positivity

/-- the damping rates of two shells vanish together only for `m = n = 0` without drainage -/
lemma damping_add_pos (hL : L.Admissible) {m n : ℕ} (h : ¬ (m = 0 ∧ n = 0) ∨ 0 < L.gamma) : 0 < L.damping m + L.damping n := by
  have h1 := damping_nonneg hL m
  have h2 := damping_nonneg hL n
  rcases h with h | h
  · have key : ∀ k : ℕ, k ≠ 0 → 0 < L.damping k := by
      intro k hk
      have h3 : (1 : ℝ) ≤ (k : ℝ) ^ L.p := one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk)
      have h4 := hL.sink
      have h5 := hL.nu_nonneg
      unfold damping; nlinarith
    rcases not_and_or.1 h with h' | h'
    · linarith [key m h']
    · linarith [key n h']
  · have h5 := hL.nu_nonneg
    have : L.gamma ≤ L.damping m := by unfold damping; nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) m) L.p]
    linarith

/-- the inner terms cancel in pairs -/
lemma stream_energy (ψ : ℕ → ℂ) (N : ℕ) :
    (∑ m ∈ Finset.range N, conj (ψ m) * L.stream ψ m).re = L.link N * (conj (ψ (N - 1)) * ψ N).re := by
  induction N with
  | zero => simp [link_zero]
  | succ N ih =>
    rw [Finset.sum_range_succ, Complex.add_re, ih, Nat.add_sub_cancel]
    simp only [stream, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im]
    ring

/-- the edge sum `∑_n (|X_{kn}|² + |X_{nk}|²)` -/
noncomputable def edge (X : ℕ → ℕ → ℂ) (k : ℕ) : ℝ := ∑' n, (‖X k n‖ ^ 2 + ‖X n k‖ ^ 2)

/-- a matrix with square-summable entries -/
abbrev SqSummable (X : ℕ → ℕ → ℂ) : Prop := Summable fun x : ℕ × ℕ => ‖X x.1 x.2‖ ^ 2

lemma SqSummable.swap {X : ℕ → ℕ → ℂ} (h : SqSummable X) : SqSummable fun m n => X n m :=
  ((Equiv.prodComm ℕ ℕ).summable_iff (f := fun x : ℕ × ℕ => ‖X x.1 x.2‖ ^ 2)).2 h

lemma edge_facts {X : ℕ → ℕ → ℂ} (h : SqSummable X) :
    Summable (edge X) ∧ (∀ k, 0 ≤ edge X k) ∧ ∀ k, Summable fun n => ‖X k n‖ ^ 2 + ‖X n k‖ ^ 2 := by
  have h1 := h.prod_factor
  have h2 := h.swap.prod_factor
  refine ⟨?_, fun k => tsum_nonneg fun n => by positivity, fun k => (h1 k).add (h2 k)⟩
  refine (h.prod.add h.swap.prod).congr fun k => ?_
  exact ((h1 k).tsum_add (h2 k)).symm

lemma mul_re_le (a b : ℂ) : |(conj a * b).re| ≤ (‖a‖ ^ 2 + ‖b‖ ^ 2) / 2 := by
  have h1 := Complex.abs_re_le_norm (conj a * b)
  rw [norm_mul, RCLike.norm_conj] at h1
  nlinarith [two_mul_le_add_sq ‖a‖ ‖b‖]

/-- the streaming terms on a square are bounded by the edge -/
lemma bulk_le (hω : 0 ≤ L.omega) {X : ℕ → ℕ → ℂ} (h : SqSummable X) (N : ℕ) :
    |(∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
      conj (X m n) * (L.stream (fun j => X j n) m + L.stream (fun j => X m j) n)).re| ≤ L.link N * (edge X (N - 1) + edge X N) := by
  obtain ⟨-, -, hs⟩ := edge_facts h
  have hl := link_nonneg hω N
  have e1 : (∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
      conj (X m n) * (L.stream (fun j => X j n) m + L.stream (fun j => X m j) n)).re =
      L.link N * ∑ n ∈ Finset.range N, ((conj (X (N - 1) n) * X N n).re + (conj (X n (N - 1)) * X n N).re) := by
    simp only [mul_add, Finset.sum_add_distrib, Complex.add_re]
    congr 1
    · rw [Finset.sum_comm, Complex.re_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ => stream_energy (fun j => X j n) N
    · rw [Complex.re_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => stream_energy (fun j => X m j) N
  rw [e1, abs_mul, abs_of_nonneg hl]
  gcongr
  calc |∑ n ∈ Finset.range N, ((conj (X (N - 1) n) * X N n).re + (conj (X n (N - 1)) * X n N).re)|
      ≤ ∑ n ∈ Finset.range N, |(conj (X (N - 1) n) * X N n).re + (conj (X n (N - 1)) * X n N).re| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Finset.range N, ((‖X (N - 1) n‖ ^ 2 + ‖X n (N - 1)‖ ^ 2) + (‖X N n‖ ^ 2 + ‖X n N‖ ^ 2)) := by
        refine Finset.sum_le_sum fun n _ => ?_
        have h1 := mul_re_le (X (N - 1) n) (X N n)
        have h2 := mul_re_le (X n (N - 1)) (X n N)
        have h3 := abs_add_le (conj (X (N - 1) n) * X N n).re (conj (X n (N - 1)) * X n N).re
        nlinarith [sq_nonneg ‖X (N - 1) n‖, sq_nonneg ‖X N n‖, sq_nonneg ‖X n (N - 1)‖, sq_nonneg ‖X n N‖]
    _ ≤ edge X (N - 1) + edge X N := by
        rw [Finset.sum_add_distrib]
        exact add_le_add ((hs _).sum_le_tsum _ fun _ _ => by positivity) ((hs _).sum_le_tsum _ fun _ _ => by positivity)

/-- for a summable sequence the edge terms are small for arbitrarily large `N` -/
lemma exists_small_edge (hω : 0 ≤ L.omega) {t : ℕ → ℝ} (h0 : ∀ k, 0 ≤ t k) (ht : Summable t) {ε : ℝ} (hε : 0 < ε) (N₀ : ℕ) :
    ∃ N, N₀ ≤ N ∧ 1 ≤ N ∧ L.link N * (t (N - 1) + t N) < ε := by
  by_contra hc
  push Not at hc
  set K := max N₀ 1
  have h1 : ∀ j : ℕ, ε / (L.omega + 1) * (1 / ((j + K : ℕ) : ℝ)) ≤ t (j + K - 1) + t (j + K) := by
    intro j
    have hK : 1 ≤ j + K := le_trans (le_max_right _ _) (Nat.le_add_left _ _)
    have h2 := hc (j + K) (le_trans (le_max_left _ _) (Nat.le_add_left _ _)) hK
    have hN : (1 : ℝ) ≤ ((j + K : ℕ) : ℝ) := by exact_mod_cast hK
    set x : ℝ := ((j + K : ℕ) : ℝ)
    set y : ℝ := t (j + K - 1) + t (j + K)
    have hy : 0 ≤ y := add_nonneg (h0 _) (h0 _)
    have h3 : √x ≤ x := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    have h4 : L.link (j + K) ≤ (L.omega + 1) * x := (link_le hω _).trans (by nlinarith [Real.sqrt_nonneg x])
    rw [div_mul_div_comm, mul_one, div_le_iff₀ (by positivity)]
    calc ε ≤ L.link (j + K) * y := h2
      _ ≤ (L.omega + 1) * x * y := by gcongr
      _ = _ := by ring
  have h2 : Summable fun j : ℕ => t (j + K - 1) + t (j + K) := by
    have hK : 1 ≤ K := le_max_right _ _
    refine Summable.add ?_ ((summable_nat_add_iff K).2 ht)
    refine ((summable_nat_add_iff (K - 1)).2 ht).congr fun j => ?_
    rw [Nat.add_sub_assoc hK]
  have h3 : Summable fun j : ℕ => ε / (L.omega + 1) * (1 / ((j + K : ℕ) : ℝ)) :=
    Summable.of_nonneg_of_le (fun j => by positivity) h1 h2
  have h4 : Summable fun j : ℕ => 1 / ((j + K : ℕ) : ℝ) := by
    refine (h3.mul_left ((L.omega + 1) / ε)).congr fun j => ?_
    have : L.omega + 1 ≠ 0 := by positivity
    field_simp
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff (f := fun j : ℕ => 1 / (j : ℝ)) K).1 h4)

/-- a nonnegative density whose sums over squares are bounded by the edge terms of a summable sequence vanishes -/
lemma density_eq_zero (hω : 0 ≤ L.omega) {F : ℕ → ℕ → ℝ} (hF : ∀ m n, 0 ≤ F m n) {t : ℕ → ℝ} (h0 : ∀ k, 0 ≤ t k) (ht : Summable t)
    (h : ∀ N, ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N, F m n ≤ L.link N * (t (N - 1) + t N)) (m n : ℕ) : F m n = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (hF m n)
  rw [zero_add]
  obtain ⟨N, hN, -, hsmall⟩ := exists_small_edge (L := L) hω h0 ht hε (max (m + 1) (n + 1))
  have hm : m ∈ Finset.range N := Finset.mem_range.2 (by omega)
  have hn : n ∈ Finset.range N := Finset.mem_range.2 (by omega)
  calc F m n ≤ ∑ j ∈ Finset.range N, F m j := Finset.single_le_sum (fun j _ => hF m j) hn
    _ ≤ ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, F i j :=
        Finset.single_le_sum (f := fun i => ∑ j ∈ Finset.range N, F i j) (fun i _ => Finset.sum_nonneg fun j _ => hF i j) hm
    _ ≤ ε := (h N).trans hsmall.le

end Ladder

end PlasmaEchoes
