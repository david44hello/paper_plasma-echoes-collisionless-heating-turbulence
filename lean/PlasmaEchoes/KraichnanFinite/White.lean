-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEchoes.KraichnanFinite.Linear
public import PlasmaEchoes.KraichnanFinite.Lowest

@[expose] public section

/-!
# The white-noise equation on a finite truncation

Uniqueness by the energy identity, existence by linear algebra, and positivity by a test with the lowest eigenvector.
-/

namespace PlasmaEchoes

open Filter Set
open scoped Topology ComplexConjugate ComplexOrder

namespace Ladder

variable {L : Ladder}

namespace Truncated

/-! ### Symmetries -/

lemma lyapunov_transpose (X : ℕ → ℕ → ℂ) (m n : ℕ) : L.lyapunov (fun i j => X j i) m n = L.lyapunov X n m := by
  simp only [lyapunov]; rw [add_comm (L.damping m)]; ring

lemma lyapunov_conj (X : ℕ → ℕ → ℂ) (m n : ℕ) : L.lyapunov (fun i j => conj (X i j)) m n = conj (L.lyapunov X m n) := by
  simp only [lyapunov, map_add, map_mul, conj_stream, Complex.conj_ofReal]

lemma source_symm (m n : ℕ) : L.source n m = L.source m n := by simp only [source, and_comm]

lemma conj_source (m n : ℕ) : conj (L.source m n) = L.source m n := by
  unfold source; split_ifs <;> simp only [Complex.conj_ofReal, map_zero]

lemma inside_transpose {X : ℕ → ℕ → ℂ} (hX : L.Inside X) : L.Inside fun m n => X n m := fun m n h => hX n m fun h' => h h'.symm

lemma inside_conj {X : ℕ → ℕ → ℂ} (hX : L.Inside X) : L.Inside fun m n => conj (X m n) := fun m n h => by
  simp only [hX m n h, map_zero]

lemma _root_.PlasmaEchoes.Ladder.Kraichnan.transpose {D : ℝ} {C : ℕ → ℕ → ℂ} (h : L.Kraichnan D C) : L.Kraichnan D fun m n => C n m := fun m n => by
  have := h n m
  rw [lyapunov_transpose, ← source_symm, ← this]; ring

lemma _root_.PlasmaEchoes.Ladder.Kraichnan.conj {D : ℝ} {C : ℕ → ℕ → ℂ} (h : L.Kraichnan D C) : L.Kraichnan D fun m n => conj (C m n) := fun m n => by
  have := congrArg conj (h m n)
  rw [conj_source] at this
  rw [lyapunov_conj, ← this]
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat, Complex.conj_ofReal]

/-! ### Uniqueness and existence -/

/-- A matrix that solves a homogeneous Lyapunov equation with a dissipative diagonal term vanishes. -/
lemma eq_zero_of_dissipative (hL : L.Admissible) (hM : L.M ≠ ⊤) {X : ℕ → ℕ → ℂ} (hX : L.Inside X) {w : ℕ → ℕ → ℂ}
    (hw : ∀ m n, 0 ≤ (w m n).re) (h : ∀ m n, L.lyapunov X m n + w m n * X m n = 0) : X = 0 := by
  obtain ⟨M, hM⟩ := ENat.ne_top_iff_exists.1 hM
  have h1 : (ip M X fun m n => L.lyapunov X m n + w m n * X m n).re = 0 := by simp only [h]; simp [ip]
  rw [ip_add, Complex.add_re, re_ip_lyapunov hM.symm, re_ip_diag, ← Finset.sum_add_distrib] at h1
  simp only [← Finset.sum_add_distrib, ← add_mul] at h1
  have h2 := terms_eq_zero hM.symm hX (w := fun m n => L.damping m + L.damping n + (w m n).re)
    (fun m n => add_nonneg (add_nonneg (zero_le_damping hL m) (zero_le_damping hL n)) (hw m n)) h1.le
  funext m n
  refine eq_zero_of_damped hL (fun m n => ?_) (c := -((L.damping 0 + L.damping 1 : ℝ) + w 0 1)) ?_ m n
  · have h3 : 0 ≤ (L.damping m + L.damping n) * ‖X m n‖ ^ 2 :=
      mul_nonneg (add_nonneg (zero_le_damping hL m) (zero_le_damping hL n)) (by positivity)
    have h4 : 0 ≤ (w m n).re * ‖X m n‖ ^ 2 := mul_nonneg (hw m n) (by positivity)
    have h5 := h2 m n
    rw [add_mul] at h5
    linarith
  · have h3 := h 0 1
    rw [lyapunov_eq] at h3
    linear_combination h3

lemma re_echo_nonneg {D : ℝ} (hD : 0 ≤ D) (m n : ℕ) : 0 ≤ (2 * D * (1 - (-1) ^ m * (-1) ^ n) : ℂ).re := by
  rcases neg_one_pow_eq_or ℂ m with h | h <;> rcases neg_one_pow_eq_or ℂ n with h' | h' <;> rw [h, h'] <;> norm_num <;> linarith

lemma kraichnan_unique (hL : L.Admissible) (hM : L.M ≠ ⊤) {D : ℝ} (hD : 0 ≤ D) {C C' : ℕ → ℕ → ℂ} (hC : L.Inside C)
    (hC' : L.Inside C') (h : L.Kraichnan D C) (h' : L.Kraichnan D C') : C' = C := by
  refine sub_eq_zero.1 (eq_zero_of_dissipative hL hM (X := C' - C) (L.insideSub.sub_mem hC' hC)
    (w := fun m n => 2 * D * (1 - (-1) ^ m * (-1) ^ n)) (fun m n => re_echo_nonneg hD m n) fun m n => ?_)
  have h1 : L.lyapunov (C' - C) = L.lyapunov C' - L.lyapunov C := map_sub L.lyapunovMap C' C
  rw [h1]
  simp only [Pi.sub_apply]
  linear_combination h' m n - h m n

/-- the white-noise operator as a linear map -/
noncomputable def _root_.PlasmaEchoes.Ladder.whiteMap (L : Ladder) (D : ℝ) : (ℕ → ℕ → ℂ) →ₗ[ℝ] (ℕ → ℕ → ℂ) where
  toFun X m n := L.lyapunov X m n + 2 * D * (X m n - (-1) ^ m * X m n * (-1) ^ n)
  map_add' X Y := by funext m n; simp only [lyapunov, stream, Pi.add_apply]; ring
  map_smul' c X := by funext m n; simp only [lyapunov, stream, Pi.smul_apply, Complex.real_smul, RingHom.id_apply]; ring

lemma exists_kraichnan (hL : L.Admissible) (hM : L.M ≠ ⊤) {D : ℝ} (hD : 0 ≤ D) : ∃ C, L.Inside C ∧ L.Kraichnan D C := by
  have := finite_insideSub hM
  obtain ⟨C, hC, h⟩ := exists_of_injective (U := L.insideSub) (F := L.whiteMap D) (y := L.source)
    (fun X hX m n h => by
      change L.lyapunov X m n + 2 * D * (X m n - (-1) ^ m * X m n * (-1) ^ n) = 0
      rw [lyapunov_inside hX m n h, hX m n h]; simp)
    (fun X hX h => by
      refine eq_zero_of_dissipative hL hM (X := X) hX (w := fun m n => 2 * D * (1 - (-1) ^ m * (-1) ^ n))
        (fun m n => re_echo_nonneg hD m n) fun m n => ?_
      have h1 : L.lyapunov X m n + 2 * D * (X m n - (-1) ^ m * X m n * (-1) ^ n) = 0 := congrFun (congrFun h m) n
      linear_combination h1)
    (source_inside hL)
  exact ⟨C, hC, fun m n => congrFun (congrFun h m) n⟩

/-! ### Positivity -/

/-- **The lowest eigenvector.** The test of the equation with an eigenvector of the lowest eigenvalue, if this is negative, shows
that the eigenvector vanishes. -/
lemma lowest_eq_zero (hL : L.Admissible) {M : ℕ} (hM : L.M = M) {D : ℝ} (hD : 0 ≤ D) {C : ℕ → ℕ → ℂ} (hC : L.Kraichnan D C)
    (hH : ∀ m n, C n m = conj (C m n)) {l : ℝ} (hl : l < 0) {v : ℕ → ℂ} (hv : ∀ m, ∑ n ∈ Finset.range M, C m n * v n = l * v m)
    (hmin : ∀ w : ℕ → ℂ, l * ∑ m ∈ Finset.range M, ‖w m‖ ^ 2 ≤
      (∑ m ∈ Finset.range M, conj (w m) * ∑ n ∈ Finset.range M, C m n * w n).re) {m : ℕ} (hm : m < M) : v m = 0 := by
  have hv' : ∀ n, ∑ m ∈ Finset.range M, conj (v m) * C m n = l * conj (v n) := fun n => by
    have h1 := congrArg conj (hv n)
    rw [map_sum, map_mul, Complex.conj_ofReal] at h1
    rw [← h1]
    exact Finset.sum_congr rfl fun m _ => by rw [map_mul, ← hH n m, mul_comm]
  have hsq : ∀ m, conj (v m) * v m = ((‖v m‖ ^ 2 : ℝ) : ℂ) := fun m => by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  let q : (ℕ → ℕ → ℂ) → ℂ := fun E => ∑ m ∈ Finset.range M, ∑ n ∈ Finset.range M, conj (v m) * E m n * v n
  have q_left : ∀ a : ℕ → ℂ, (q fun m n => a m * C m n) = l * ∑ m ∈ Finset.range M, a m * (conj (v m) * v m) := fun a => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    calc _ = conj (v m) * a m * ∑ n ∈ Finset.range M, C m n * v n := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ => by ring
      _ = _ := by rw [hv]; ring
  have q_right : ∀ a : ℕ → ℂ, (q fun m n => a n * C m n) = l * ∑ m ∈ Finset.range M, a m * (conj (v m) * v m) := fun a => by
    change ∑ m ∈ Finset.range M, ∑ n ∈ Finset.range M, conj (v m) * (a n * C m n) * v n = _
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    calc _ = (∑ m ∈ Finset.range M, conj (v m) * C m n) * (a n * v n) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun m _ => by ring
      _ = _ := by rw [hv']; ring
  have q_flow : q (L.flow C) = 0 := by
    have h1 : ∀ m, ∑ n ∈ Finset.range M, conj (v m) * L.stream (fun j => C j n) m * v n = l * (conj (v m) * L.stream v m) := fun m => by
      calc _ = conj (v m) * ∑ n ∈ Finset.range M, L.stream (fun j => v n * C j n) m := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ => by rw [stream_mul]; ring
        _ = conj (v m) * L.stream (fun j => l * v j) m := by
            rw [← stream_sum]; congr 2; funext j; rw [← hv j]; exact Finset.sum_congr rfl fun n _ => mul_comm _ _
        _ = _ := by rw [stream_mul]; ring
    have h2 : ∀ n, ∑ m ∈ Finset.range M, conj (v m) * L.stream (fun j => C m j) n * v n =
        l * (L.stream (fun j => conj (v j)) n * v n) := fun n => by
      calc _ = (∑ m ∈ Finset.range M, L.stream (fun j => conj (v m) * C m j) n) * v n := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun m _ => by rw [stream_mul]
        _ = L.stream (fun j => l * conj (v j)) n * v n := by rw [← stream_sum]; congr 2; funext j; exact hv' j
        _ = _ := by rw [stream_mul]; ring
    change ∑ m ∈ Finset.range M, ∑ n ∈ Finset.range M, conj (v m) * (L.stream (fun j => C j n) m + L.stream (fun j => C m j) n) * v n = 0
    simp only [mul_add, add_mul, Finset.sum_add_distrib, h1]
    rw [Finset.sum_comm (f := fun m n => conj (v m) * L.stream (fun j => C m j) n * v n)]
    simp only [h2, ← Finset.mul_sum]
    rw [sum_mul_stream hM]; ring
  have q_echo : (q fun m n => (-1) ^ m * C m n * (-1) ^ n) = ∑ m ∈ Finset.range M, conj ((-1) ^ m * v m) *
      ∑ n ∈ Finset.range M, C m n * ((-1) ^ n * v n) :=
    Finset.sum_congr rfl fun m _ => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ => by simp only [map_mul, map_pow, map_neg, map_one]; ring
  have q_source : q L.source = ((2 * L.Q * ‖v 0‖ ^ 2 : ℝ) : ℂ) := by
    change ∑ m ∈ Finset.range M, ∑ n ∈ Finset.range M, conj (v m) * L.source m n * v n = _
    rw [Finset.sum_eq_single 0, Finset.sum_eq_single 0]
    · simp only [source, and_self, ite_true]
      rw [mul_right_comm, hsq]; push_cast; ring
    · intro n _ hn; simp [source, hn]
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
    · intro m _ hm; simp [source, hm]
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  have key : q L.source = q (L.flow C) + ((q fun m n => (L.damping m : ℂ) * C m n) + (q fun m n => (L.damping n : ℂ) * C m n)) +
      2 * D * ((q fun m n => 1 * C m n) - q fun m n => (-1) ^ m * C m n * (-1) ^ n) := by
    simp only [q, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    rw [← hC m n, lyapunov_eq]; push_cast; ring
  rw [q_source, q_flow, q_left (fun m => (L.damping m : ℂ)), q_right (fun m => (L.damping m : ℂ)), q_left (fun _ => 1), q_echo] at key
  have hw := hmin fun m => (-1) ^ m * v m
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] at hw
  simp only [hsq, one_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sum, ← Complex.ofReal_add] at key
  have key' := congrArg Complex.re key
  simp only [Complex.add_re, Complex.ofReal_re, zero_add] at key'
  rw [show (2 * D : ℂ) = ((2 * D : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul, Complex.sub_re, Complex.ofReal_re] at key'
  have h1 : 2 * D * (l * ∑ m ∈ Finset.range M, ‖v m‖ ^ 2 - (∑ m ∈ Finset.range M, conj ((-1) ^ m * v m) *
      ∑ n ∈ Finset.range M, C m n * ((-1) ^ n * v n)).re) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have h2 : 0 ≤ ∑ m ∈ Finset.range M, L.damping m * ‖v m‖ ^ 2 :=
    Finset.sum_nonneg fun m _ => mul_nonneg (zero_le_damping hL m) (by positivity)
  have h3 : 0 ≤ 2 * L.Q * ‖v 0‖ ^ 2 := by have := hL.Q_pos; positivity
  have h4 : ∑ m ∈ Finset.range M, L.damping m * ‖v m‖ ^ 2 = 0 := by nlinarith
  have h5 : 2 * L.Q * ‖v 0‖ ^ 2 = 0 := by rw [h4] at key'; linarith
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · simpa [hL.Q_pos.ne'] using h5
  · have h6 := (Finset.sum_eq_zero_iff_of_nonneg fun m _ => mul_nonneg (zero_le_damping hL m) (by positivity)).1 h4 m (Finset.mem_range.2 hm)
    simpa [(zero_lt_damping hL hm0).ne'] using h6

/-- the solution is positive semidefinite -/
lemma _root_.PlasmaEchoes.Ladder.Kraichnan.posSemidef (hL : L.Admissible) (hM : L.M ≠ ⊤) {D : ℝ} (hD : 0 ≤ D) {C : ℕ → ℕ → ℂ} (hI : L.Inside C)
    (hC : L.Kraichnan D C) (hH : ∀ m n, C n m = conj (C m n)) : (Matrix.of C).PosSemidef := by
  obtain ⟨M, hM⟩ := ENat.ne_top_iff_exists.1 hM
  have hI' : ∀ m n, ¬ (m < M ∧ n < M) → C m n = 0 := fun m n h => hI m n (by simpa [← hM] using h)
  refine posSemidef_of_block hI' hH ?_
  by_contra hn
  obtain ⟨l, v, hl, hv0, hv, hmin⟩ := exists_lowest (Matrix.IsHermitian.ext fun i j => (hH _ _).symm) hn
  let u : ℕ → ℂ := fun m => if h : m < M then v ⟨m, h⟩ else 0
  have hu : ∀ i : Fin M, u i = v i := fun i => by simp [u]
  refine hv0 (funext fun i => ?_)
  rw [← hu]
  refine lowest_eq_zero hL hM.symm hD hC hH hl (v := u) (fun m => ?_) (fun w => ?_) i.2
  · by_cases hm : m < M
    · have h1 := congrFun hv ⟨m, hm⟩
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, ← hu] at h1
      rw [Finset.sum_range]; exact h1
    · rw [Finset.sum_eq_zero fun n _ => by rw [hI' m n fun h => hm h.1, zero_mul]]
      simp [u, hm]
  · have h1 := hmin fun i => w i
    simp only [Matrix.mulVec, dotProduct, Pi.star_apply, RCLike.star_def] at h1
    simp only [Finset.sum_range]; exact h1

/-- On a finite truncation the white-noise equation has exactly one solution, and it is a real covariance matrix. -/
lemma kraichnan_solution (hL : L.Admissible) (hM : L.M ≠ ⊤) {D : ℝ} (hD : 0 ≤ D) :
    ∃ C, L.IsCovariance C ∧ L.Kraichnan D C ∧ (∀ m n, conj (C m n) = C m n) ∧ ∀ C', L.Inside C' → L.Kraichnan D C' → C' = C := by
  obtain ⟨C, hI, hC⟩ := exists_kraichnan hL hM hD
  have hreal : ∀ m n, conj (C m n) = C m n := fun m n =>
    congrFun (congrFun (kraichnan_unique hL hM hD hI (inside_conj hI) hC hC.conj) m) n
  have hsymm : ∀ m n, C n m = C m n := fun m n =>
    congrFun (congrFun (kraichnan_unique hL hM hD hI (inside_transpose hI) hC hC.transpose) m) n
  refine ⟨C, ⟨hC.posSemidef hL hM hD hI fun m n => by rw [hreal, hsymm], ?_, hI⟩, hC, hreal, fun C' hI' hC' =>
    kraichnan_unique hL hM hD hI hI' hC hC'⟩
  obtain ⟨M, hM⟩ := ENat.ne_top_iff_exists.1 hM
  refine summable_of_ne_finset_zero (s := Finset.range M) fun m hm => ?_
  rw [hI m m (by simpa [← hM] using hm)]; rfl

end Truncated

end Ladder

end PlasmaEchoes
