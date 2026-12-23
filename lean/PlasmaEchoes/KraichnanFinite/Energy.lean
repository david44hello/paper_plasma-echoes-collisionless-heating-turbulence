-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEchoes.Defs

@[expose] public section

/-!
# The energy identity on a finite truncation

The streaming part of the Lyapunov operator is skew. So a matrix that is not damped vanishes.
-/

namespace PlasmaEchoes

open Filter Set
open scoped Topology ComplexConjugate ComplexOrder

namespace Ladder

variable {L : Ladder}

/-! The lemmas are in the namespace `Truncated`, so that their short names stay free for other files. -/
namespace Truncated

/-- the streaming part `S X + X Sᵀ` -/
noncomputable def _root_.PlasmaEchoes.Ladder.flow (L : Ladder) (X : ℕ → ℕ → ℂ) (m n : ℕ) : ℂ :=
  L.stream (fun j => X j n) m + L.stream (fun j => X m j) n

/-- the scalar product `∑ conj X_mn Y_mn` over the first `N` rows and columns -/
noncomputable def ip (N : ℕ) (X Y : ℕ → ℕ → ℂ) : ℂ := ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N, conj (X m n) * Y m n

lemma lyapunov_eq (X : ℕ → ℕ → ℂ) (m n : ℕ) :
    L.lyapunov X m n = L.flow X m n + ((L.damping m + L.damping n : ℝ) : ℂ) * X m n := rfl

/-! ### The streaming operator -/

lemma link_at_zero : L.link 0 = 0 := by simp [link]

lemma link_of_le {m : ℕ} (h : ¬ (m : ℕ∞) < L.M) : L.link m = 0 := by simp [link, h]

lemma zero_lt_link (hL : L.Admissible) {m : ℕ} (hm : 0 < m) (h : (m : ℕ∞) < L.M) : 0 < L.link m := by
  have : (0 : ℝ) < m := by exact_mod_cast hm
  have := hL.omega_pos
  simp only [link, h, ite_true]
  positivity

lemma stream_congr {ψ φ : ℕ → ℂ} {m : ℕ} (h1 : ψ (m + 1) = φ (m + 1)) (h2 : 1 ≤ m → ψ (m - 1) = φ (m - 1)) :
    L.stream ψ m = L.stream φ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [stream, link_at_zero, h1]
  · simp [stream, h1, h2 hm]

lemma stream_zero (m : ℕ) : L.stream (fun _ => 0) m = 0 := by simp [stream]

lemma stream_add (ψ φ : ℕ → ℂ) (m : ℕ) : L.stream (fun j => ψ j + φ j) m = L.stream ψ m + L.stream φ m := by
  simp only [stream]; ring

lemma stream_mul (c : ℂ) (ψ : ℕ → ℂ) (m : ℕ) : L.stream (fun j => c * ψ j) m = c * L.stream ψ m := by
  simp only [stream]; ring

lemma conj_stream (ψ : ℕ → ℂ) (m : ℕ) : conj (L.stream ψ m) = L.stream (fun j => conj (ψ j)) m := by
  simp [stream]

lemma stream_sum (s : Finset ℕ) (ψ : ℕ → ℕ → ℂ) (m : ℕ) :
    L.stream (fun j => ∑ n ∈ s, ψ n j) m = ∑ n ∈ s, L.stream (ψ n) m := by
  simp only [stream, Finset.mul_sum, Finset.sum_sub_distrib]

lemma stream_outside {ψ : ℕ → ℂ} {m : ℕ} (h : ¬ (m : ℕ∞) < L.M) : L.stream ψ m = 0 := by
  have h1 : ¬ ((m + 1 : ℕ) : ℕ∞) < L.M := fun h2 => h (lt_of_le_of_lt (by exact_mod_cast Nat.le_succ m) h2)
  simp [stream, link_of_le h, link_of_le h1]

/-- the sum telescopes -/
lemma sum_stream (a b : ℕ → ℂ) (N : ℕ) :
    ∑ m ∈ Finset.range N, (a m * L.stream b m + L.stream a m * b m) = L.link N * (a (N - 1) * b N + a N * b (N - 1)) := by
  induction N with
  | zero => simp [link_at_zero]
  | succ N ih => rw [Finset.sum_range_succ, ih]; simp only [stream, Nat.add_sub_cancel]; ring

lemma sum_mul_stream {M : ℕ} (hM : L.M = M) (a b : ℕ → ℂ) :
    ∑ m ∈ Finset.range M, a m * L.stream b m = -∑ m ∈ Finset.range M, L.stream a m * b m := by
  have h := sum_stream (L := L) a b M
  rw [link_of_le (by simp [hM]), Finset.sum_add_distrib, Complex.ofReal_zero, zero_mul] at h
  linear_combination h

/-! ### The flow -/

lemma flow_inside {X : ℕ → ℕ → ℂ} (hX : L.Inside X) : L.Inside (L.flow X) := by
  intro m n h
  have key : ∀ (ψ : ℕ → ℂ) (k : ℕ), (¬ (k : ℕ∞) < L.M ∨ ∀ j, ψ j = 0) → L.stream ψ k = 0 := by
    rintro ψ k (h | h)
    · exact stream_outside h
    · simp [stream, h]
  rw [flow, key, key, add_zero]
  · by_cases hn : (n : ℕ∞) < L.M
    · exact Or.inr fun j => hX m j fun h' => h ⟨h'.1, hn⟩
    · exact Or.inl hn
  · by_cases hm : (m : ℕ∞) < L.M
    · exact Or.inr fun j => hX j n fun h' => h ⟨hm, h'.2⟩
    · exact Or.inl hm

lemma lyapunov_inside {X : ℕ → ℕ → ℂ} (hX : L.Inside X) : L.Inside (L.lyapunov X) := by
  intro m n h
  rw [lyapunov_eq, flow_inside hX m n h, hX m n h]; simp

lemma source_inside (hL : L.Admissible) : L.Inside L.source := by
  intro m n h
  simp only [source, ite_eq_right_iff]
  rintro ⟨rfl, rfl⟩
  have : (0 : ℕ∞) < L.M := lt_of_lt_of_le (by simp) hL.size.1
  exact absurd ⟨by simpa using this, by simpa using this⟩ h

/-- the streaming part is skew -/
lemma ip_flow {M : ℕ} (hM : L.M = M) (X Y : ℕ → ℕ → ℂ) : ip M X (L.flow Y) = -ip M (L.flow X) Y := by
  have h1 : ∀ n, ∑ m ∈ Finset.range M, conj (X m n) * L.stream (fun j => Y j n) m =
      -∑ m ∈ Finset.range M, conj (L.stream (fun j => X j n) m) * Y m n := fun n => by
    simp only [conj_stream]
    exact sum_mul_stream hM (fun m => conj (X m n)) fun m => Y m n
  have h2 : ∀ m, ∑ n ∈ Finset.range M, conj (X m n) * L.stream (fun j => Y m j) n =
      -∑ n ∈ Finset.range M, conj (L.stream (fun j => X m j) n) * Y m n := fun m => by
    simp only [conj_stream]
    exact sum_mul_stream hM (fun n => conj (X m n)) fun n => Y m n
  simp only [ip, flow, mul_add, map_add, add_mul, Finset.sum_add_distrib, h2, Finset.sum_neg_distrib, neg_add]
  rw [Finset.sum_comm]
  simp only [h1, Finset.sum_neg_distrib]
  rw [Finset.sum_comm (s := Finset.range M) (t := Finset.range M) (f := fun m n => conj (L.stream (fun j => X j n) m) * Y m n)]

/-! ### The scalar product -/

lemma ip_add (N : ℕ) (X Y Z : ℕ → ℕ → ℂ) : ip N X (fun m n => Y m n + Z m n) = ip N X Y + ip N X Z := by
  simp only [ip, mul_add, Finset.sum_add_distrib]

lemma conj_ip (N : ℕ) (X Y : ℕ → ℕ → ℂ) : conj (ip N X Y) = ip N Y X := by
  simp only [ip, map_sum, map_mul, Complex.conj_conj, mul_comm]

lemma ip_transpose (N : ℕ) (X Y : ℕ → ℕ → ℂ) : ip N (fun m n => X n m) (fun m n => Y n m) = ip N X Y := by
  rw [ip, Finset.sum_comm]; rfl

lemma re_ip_flow {M : ℕ} (hM : L.M = M) (X : ℕ → ℕ → ℂ) : (ip M X (L.flow X)).re = 0 := by
  have h := congrArg Complex.re (ip_flow hM X X)
  have h' := congrArg Complex.re (conj_ip M (L.flow X) X)
  rw [Complex.conj_re] at h'
  rw [Complex.neg_re] at h
  linarith

lemma re_ip_diag (N : ℕ) (X : ℕ → ℕ → ℂ) (w : ℕ → ℕ → ℂ) :
    (ip N X fun m n => w m n * X m n).re = ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N, (w m n).re * ‖X m n‖ ^ 2 := by
  simp only [ip, Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
  have : conj (X m n) * (w m n * X m n) = w m n * ((‖X m n‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_left_comm, mul_comm (conj _), Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [this, Complex.re_mul_ofReal]

/-- **The energy identity.** -/
lemma re_ip_lyapunov {M : ℕ} (hM : L.M = M) (X : ℕ → ℕ → ℂ) :
    (ip M X (L.lyapunov X)).re = ∑ m ∈ Finset.range M, ∑ n ∈ Finset.range M, (L.damping m + L.damping n) * ‖X m n‖ ^ 2 := by
  have h : L.lyapunov X = fun m n => L.flow X m n + ((L.damping m + L.damping n : ℝ) : ℂ) * X m n := rfl
  rw [h, ip_add, Complex.add_re, re_ip_flow hM, zero_add, re_ip_diag]
  simp only [Complex.ofReal_re]

/-! ### Undamped matrices vanish -/

lemma zero_le_damping (hL : L.Admissible) (m : ℕ) : 0 ≤ L.damping m := by
  have := hL.gamma_nonneg
  have := hL.nu_nonneg
  unfold damping; positivity

lemma zero_lt_damping (hL : L.Admissible) {m : ℕ} (hm : 1 ≤ m) : 0 < L.damping m := by
  have h1 := hL.gamma_nonneg
  have h2 := hL.nu_nonneg
  have h3 := hL.sink
  have h4 : (1 : ℝ) ≤ (m : ℝ) ^ L.p := one_le_pow₀ (by exact_mod_cast hm)
  unfold damping; nlinarith

lemma zero_lt_damping_add (hL : L.Admissible) {m n : ℕ} (h : ¬ (m = 0 ∧ n = 0)) : 0 < L.damping m + L.damping n := by
  have h1 := zero_le_damping hL m
  have h2 := zero_le_damping hL n
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have := zero_lt_damping hL (m := n) (by omega)
    linarith
  · have := zero_lt_damping hL hm
    linarith

/-- A matrix without damped entries whose flow at `(0, 1)` is a multiple of its entry there is zero. -/
lemma eq_zero_of_damped (hL : L.Admissible) {X : ℕ → ℕ → ℂ} (h : ∀ m n, (L.damping m + L.damping n) * ‖X m n‖ ^ 2 = 0) {c : ℂ}
    (hc : L.flow X 0 1 = c * X 0 1) (m n : ℕ) : X m n = 0 := by
  have h1 : ∀ m n, ¬ (m = 0 ∧ n = 0) → X m n = 0 := fun m n hmn => by
    simpa [(zero_lt_damping_add hL hmn).ne'] using h m n
  by_cases hmn : m = 0 ∧ n = 0
  swap
  · exact h1 m n hmn
  obtain ⟨rfl, rfl⟩ := hmn
  rcases hL.gamma_nonneg.eq_or_lt with hγ | hγ
  · have hl : 0 < L.link 1 := zero_lt_link hL one_pos (lt_of_lt_of_le (by exact_mod_cast one_lt_two) (hL.size.2 hγ.symm))
    rw [h1 0 1 (by simp), mul_zero, flow, stream, stream, h1 _ _ (by simp), h1 _ _ (by simp), h1 _ _ (by simp)] at hc
    simpa [hl.ne'] using hc
  · have h2 : 0 < L.damping 0 := by
      have := hL.nu_nonneg
      unfold damping; positivity
    simpa [h2.ne'] using h 0 0

/-- a vanishing sum of nonnegative terms, for a matrix inside the truncation -/
lemma terms_eq_zero {M : ℕ} (hM : L.M = M) {X : ℕ → ℕ → ℂ} (hX : L.Inside X) {w : ℕ → ℕ → ℝ} (hw : ∀ m n, 0 ≤ w m n)
    (h : ∑ m ∈ Finset.range M, ∑ n ∈ Finset.range M, w m n * ‖X m n‖ ^ 2 ≤ 0) (m n : ℕ) : w m n * ‖X m n‖ ^ 2 = 0 := by
  have h0 : ∀ m n, 0 ≤ w m n * ‖X m n‖ ^ 2 := fun m n => mul_nonneg (hw m n) (by positivity)
  by_cases hmn : m < M ∧ n < M
  · have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun m _ => Finset.sum_nonneg fun n _ => h0 m n).1
      (le_antisymm h (Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun n _ => h0 m n)) m (Finset.mem_range.2 hmn.1)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun n _ => h0 m n).1 h1 n (Finset.mem_range.2 hmn.2)
  · rw [hX m n (by simpa [hM] using hmn)]; simp

end Truncated

end Ladder

end PlasmaEchoes
