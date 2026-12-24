-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEchoes.Dirac

@[expose] public section

/-!
# Theorem 3.3 (4): the resolvent that gives the cross-covariance
-/

namespace PlasmaEchoes

open Filter Set
open scoped Topology ComplexConjugate

namespace Ladder

variable {L : Ladder}

/-- Uniqueness does not require an inside hypothesis. -/
private lemma resolvent_unique_aux (hL : L.Admissible) {r ωp : ℝ}
    (hr : 0 ≤ r) {B X Y : ℕ → ℕ → ℂ}
    (sX : SqSummable X) (sY : SqSummable Y)
    (hX : ∀ m n, L.lyapunov X m n + (r - Complex.I * ωp) * X m n = B m n)
    (hY : ∀ m n, L.lyapunov Y m n + (r - Complex.I * ωp) * Y m n = B m n) :
    Y = X := by
  have hzero : (fun m n => Y m n - X m n) = 0 := by
    apply rotated_zero hL hr (fun _ _ => -ωp) (sY.sub sX)
    intro m n
    calc
      L.lyapunov (fun i j => Y i j - X i j) m n +
          ((r : ℂ) + Complex.I * ((-ωp : ℝ) : ℂ)) * (Y m n - X m n) =
          (L.lyapunov Y m n + (r - Complex.I * ωp) * Y m n) -
            (L.lyapunov X m n + (r - Complex.I * ωp) * X m n) := by
              simp only [lyapunov, stream, Complex.ofReal_neg]
              ring
      _ = 0 := by
        rw [hY m n, hX m n]
        exact sub_self _
  funext m n
  exact sub_eq_zero.mp (congrFun (congrFun hzero m) n)

/-- A truncation retaining at most `N` shells. -/
private noncomputable def resolvent_trunc (L : Ladder) (N : ℕ) : Ladder :=
  { L with M := min L.M (N : ℕ∞) }

/-- Extend a finite square matrix by zero. -/
private noncomputable def resolvent_extend (N : ℕ)
    (X : Fin N → Fin N → ℂ) : ℕ → ℕ → ℂ :=
  fun m n =>
    if hm : m < N then
      if hn : n < N then X ⟨m, hm⟩ ⟨n, hn⟩ else 0
    else 0

private lemma resolvent_trunc_admissible (hL : L.Admissible)
    {N : ℕ} (hN : 2 ≤ N) : (resolvent_trunc L N).Admissible := by
  refine
    { omega_pos := hL.omega_pos
      gamma_nonneg := hL.gamma_nonneg
      nu_nonneg := hL.nu_nonneg
      sink := hL.sink
      p_pos := hL.p_pos
      Q_pos := hL.Q_pos
      size := ?_ }
  constructor
  · change (1 : ℕ∞) ≤ min L.M (N : ℕ∞)
    apply le_min hL.size.1
    exact_mod_cast (show 1 ≤ N by omega)
  · intro hγ
    change (2 : ℕ∞) ≤ min L.M (N : ℕ∞)
    apply le_min (hL.size.2 hγ)
    exact_mod_cast hN

private lemma resolvent_trunc_link_zero (L : Ladder) (N m : ℕ)
    (hm : N ≤ m) : (resolvent_trunc L N).link m = 0 := by
  have hm' : (N : ℕ∞) ≤ (m : ℕ∞) := by exact_mod_cast hm
  have h : ¬ (m : ℕ∞) < min L.M (N : ℕ∞) := by
    intro h
    exact (not_lt_of_ge hm') (lt_of_lt_of_le h (min_le_right _ _))
  change
    (if (m : ℕ∞) < min L.M (N : ℕ∞) then
      L.omega * √(m : ℝ) else 0) = 0
  rw [if_neg h]

private lemma resolvent_extend_add (N : ℕ)
    (X Y : Fin N → Fin N → ℂ) :
    resolvent_extend N (X + Y) =
      fun m n => resolvent_extend N X m n + resolvent_extend N Y m n := by
  funext m n
  by_cases hm : m < N <;> by_cases hn : n < N <;>
    simp [resolvent_extend, hm, hn]

private lemma resolvent_extend_smul (N : ℕ) (c : ℂ)
    (X : Fin N → Fin N → ℂ) :
    resolvent_extend N (c • X) =
      fun m n => c * resolvent_extend N X m n := by
  funext m n
  by_cases hm : m < N <;> by_cases hn : n < N <;>
    simp [resolvent_extend, hm, hn, smul_eq_mul]

private lemma resolvent_extend_zero_left (N : ℕ)
    (X : Fin N → Fin N → ℂ) {m : ℕ} (hm : N ≤ m) (n : ℕ) :
    resolvent_extend N X m n = 0 := by
  simp [resolvent_extend, not_lt_of_ge hm]

private lemma resolvent_extend_zero_right (N : ℕ)
    (X : Fin N → Fin N → ℂ) (m : ℕ) {n : ℕ} (hn : N ≤ n) :
    resolvent_extend N X m n = 0 := by
  by_cases hm : m < N <;>
    simp [resolvent_extend, hm, not_lt_of_ge hn]

private lemma resolvent_extend_sqSummable (N : ℕ)
    (X : Fin N → Fin N → ℂ) : SqSummable (resolvent_extend N X) := by
  classical
  apply summable_of_ne_finset_zero
    (s := (Finset.range N).product (Finset.range N))
  intro x hx
  have hx' : ¬ (x.1 < N ∧ x.2 < N) := by
    rintro ⟨hm, hn⟩
    exact hx (Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr hm, Finset.mem_range.mpr hn⟩)
  by_cases hm : x.1 < N
  · have hn : ¬ x.2 < N := fun hn => hx' ⟨hm, hn⟩
    simp [resolvent_extend, hm, hn]
  · simp [resolvent_extend, hm]

/-- The finite-dimensional shifted Lyapunov map. -/
private noncomputable def resolvent_finite_op (L : Ladder) (N : ℕ)
    (r ωp : ℝ) :
    (Fin N → Fin N → ℂ) →ₗ[ℂ] (Fin N → Fin N → ℂ) where
  toFun X m n :=
    (resolvent_trunc L N).lyapunov (resolvent_extend N X) m n +
      (r - Complex.I * ωp) * resolvent_extend N X m n
  map_add' X Y := by
    funext m n
    simp only [resolvent_extend_add, lyapunov, stream, Pi.add_apply]
    ring
  map_smul' c X := by
    funext m n
    simp only [resolvent_extend_smul, lyapunov, stream, Pi.smul_apply,
      smul_eq_mul, RingHom.id_apply]
    ring

private lemma resolvent_finite_lyapunov_zero_left (L : Ladder) (N : ℕ)
    (X : Fin N → Fin N → ℂ) {m : ℕ} (hm : N ≤ m) (n : ℕ) :
    (resolvent_trunc L N).lyapunov (resolvent_extend N X) m n = 0 := by
  have h0 : ∀ j, resolvent_extend N X m j = 0 :=
    resolvent_extend_zero_left N X hm
  have h1 : ∀ j, resolvent_extend N X (m + 1) j = 0 :=
    resolvent_extend_zero_left N X (m := m + 1) (by omega)
  simp only [lyapunov, stream, h0, h1,
    resolvent_trunc_link_zero L N m hm, Complex.ofReal_zero,
    mul_zero, zero_mul, sub_zero, zero_add, add_zero]

private lemma resolvent_finite_lyapunov_zero_right (L : Ladder) (N : ℕ)
    (X : Fin N → Fin N → ℂ) (m : ℕ) {n : ℕ} (hn : N ≤ n) :
    (resolvent_trunc L N).lyapunov (resolvent_extend N X) m n = 0 := by
  have h0 : ∀ i, resolvent_extend N X i n = 0 :=
    fun i => resolvent_extend_zero_right N X i hn
  have h1 : ∀ i, resolvent_extend N X i (n + 1) = 0 :=
    fun i => resolvent_extend_zero_right N X i (n := n + 1) (by omega)
  simp only [lyapunov, stream, h0, h1,
    resolvent_trunc_link_zero L N n hn, Complex.ofReal_zero,
    mul_zero, zero_mul, sub_zero, zero_add, add_zero]

/-- A finite homogeneous equation extends to the whole matrix. -/
private lemma resolvent_finite_homogeneous (L : Ladder) (N : ℕ)
    (r ωp : ℝ) (X : Fin N → Fin N → ℂ)
    (hX : resolvent_finite_op L N r ωp X = 0) :
    ∀ m n,
      (resolvent_trunc L N).lyapunov (resolvent_extend N X) m n +
        (r - Complex.I * ωp) * resolvent_extend N X m n = 0 := by
  intro m n
  by_cases hm : m < N
  · by_cases hn : n < N
    · exact congrFun (congrFun hX ⟨m, hm⟩) ⟨n, hn⟩
    · rw [resolvent_finite_lyapunov_zero_right L N X m (Nat.le_of_not_gt hn),
        resolvent_extend_zero_right N X m (Nat.le_of_not_gt hn)]
      simp
  · rw [resolvent_finite_lyapunov_zero_left L N X (Nat.le_of_not_gt hm) n,
      resolvent_extend_zero_left N X (Nat.le_of_not_gt hm) n]
    simp

/-- Injectivity follows from the already proved whole-space uniqueness theorem. -/
private lemma resolvent_finite_op_injective (hL : L.Admissible)
    {N : ℕ} (hN : 2 ≤ N) {r ωp : ℝ} (hr : 0 ≤ r) :
    Function.Injective (resolvent_finite_op L N r ωp) := by
  intro X Y hXY
  have hsub : resolvent_finite_op L N r ωp (X - Y) = 0 := by
    rw [map_sub, hXY, sub_self]
  have heq := resolvent_finite_homogeneous L N r ωp (X - Y) hsub
  have hz : resolvent_extend N (X - Y) = 0 := by
    apply rotated_zero (resolvent_trunc_admissible hL hN) hr
      (fun _ _ => -ωp) (resolvent_extend_sqSummable N (X - Y))
    intro m n
    simpa only [Complex.ofReal_neg, mul_neg, sub_eq_add_neg] using heq m n
  funext i j
  have hij := congrFun (congrFun hz (i : ℕ)) (j : ℕ)
  have hij' : X i j - Y i j = 0 := by
    simpa only [resolvent_extend, dif_pos i.isLt, dif_pos j.isLt,
      Pi.sub_apply, Pi.zero_apply] using hij
  exact sub_eq_zero.mp hij'

/-- Every finite square has a solution, without any assumption on the source. -/
private lemma resolvent_finite_solve (hL : L.Admissible)
    {r ωp : ℝ} (hr : 0 ≤ r) (N : ℕ) (hN : 2 ≤ N)
    (B : ℕ → ℕ → ℂ) :
    ∃ X : Fin N → Fin N → ℂ, ∀ m n : Fin N,
      (resolvent_trunc L N).lyapunov (resolvent_extend N X) m n +
        (r - Complex.I * ωp) * resolvent_extend N X m n = B m n := by
  have hs : Function.Surjective (resolvent_finite_op L N r ωp) :=
    LinearMap.injective_iff_surjective.mp
      (resolvent_finite_op_injective hL hN hr)
  obtain ⟨X, hX⟩ := hs (fun m n => B m n)
  refine ⟨X, ?_⟩
  intro m n
  exact congrFun (congrFun hX m) n

private lemma resolvent_re_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  change Complex.reCLM (∑ i ∈ s, f i) =
    ∑ i ∈ s, Complex.reCLM (f i)
  exact map_sum Complex.reCLM f s

/-- Both streaming contributions vanish on a square whose outgoing link is zero. -/
private lemma resolvent_stream_square_zero (K : Ladder) (N : ℕ)
    (X : ℕ → ℕ → ℂ) (hN : K.link N = 0) :
    (∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
      (conj (X m n) *
        (K.stream (fun j => X j n) m + K.stream (fun j => X m j) n)).re) = 0 := by
  have hrow (n : ℕ) :
      (∑ m ∈ Finset.range N,
        (conj (X m n) * K.stream (fun j => X j n) m).re) = 0 := by
    rw [← resolvent_re_sum, stream_energy, hN, zero_mul]
  have hcol (m : ℕ) :
      (∑ n ∈ Finset.range N,
        (conj (X m n) * K.stream (fun j => X m j) n).re) = 0 := by
    rw [← resolvent_re_sum, stream_energy, hN, zero_mul]
  have hs1 :
      (∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
        (conj (X m n) * K.stream (fun j => X j n) m).re) = 0 := by
    rw [Finset.sum_comm]
    simp only [hrow, Finset.sum_const_zero]
  have hs2 :
      (∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
        (conj (X m n) * K.stream (fun j => X m j) n).re) = 0 := by
    simp only [hcol, Finset.sum_const_zero]
  simp only [mul_add, Complex.add_re, Finset.sum_add_distrib]
  rw [hs1, hs2, add_zero]

/-- The imaginary part of the shift contributes no real energy. -/
private lemma resolvent_re_shift (z : ℂ) (r ωp : ℝ) :
    (conj z * ((r - Complex.I * ωp) * z)).re = r * ‖z‖ ^ 2 := by
  calc
    _ = (conj z * ((r : ℂ) * z)).re := by
      simp [Complex.mul_re, Complex.mul_im] <;> ring
    _ = _ := re_conj_mul_self z r

/-- The exact finite-square energy identity. -/
private lemma resolvent_square_energy (K : Ladder) (N : ℕ)
    (X : ℕ → ℕ → ℂ) (r ωp : ℝ) (hN : K.link N = 0) :
    (∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
      (conj (X m n) *
        (K.lyapunov X m n + (r - Complex.I * ωp) * X m n)).re) =
      ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
        (K.damping m + K.damping n + r) * ‖X m n‖ ^ 2 := by
  have hp (m n : ℕ) :
      (conj (X m n) *
        (K.lyapunov X m n + (r - Complex.I * ωp) * X m n)).re =
        (conj (X m n) *
          (K.stream (fun j => X j n) m + K.stream (fun j => X m j) n)).re +
          (K.damping m + K.damping n + r) * ‖X m n‖ ^ 2 := by
    simp only [lyapunov, mul_add, Complex.add_re,
      re_conj_mul_self, resolvent_re_shift]
    ring
  calc
    _ =
        (∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
          (conj (X m n) *
            (K.stream (fun j => X j n) m + K.stream (fun j => X m j) n)).re) +
        ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
          (K.damping m + K.damping n + r) * ‖X m n‖ ^ 2 := by
      simp only [hp, Finset.sum_add_distrib]
    _ = _ := by
      rw [resolvent_stream_square_zero K N X hN, zero_add]

/-- Nonnegative damping gives coercivity with constant `r`. -/
private lemma resolvent_finite_coercive (hL : L.Admissible)
    (N : ℕ) (r ωp : ℝ) (X : Fin N → Fin N → ℂ) :
    r * (∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
      ‖resolvent_extend N X m n‖ ^ 2) ≤
      ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
        (conj (resolvent_extend N X m n) *
          ((resolvent_trunc L N).lyapunov (resolvent_extend N X) m n +
            (r - Complex.I * ωp) * resolvent_extend N X m n)).re := by
  rw [resolvent_square_energy (resolvent_trunc L N) N
    (resolvent_extend N X) r ωp
    (resolvent_trunc_link_zero L N N (le_refl N))]
  simp only [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro m hm
  apply Finset.sum_le_sum
  intro n hn
  have hm0 : 0 ≤ (resolvent_trunc L N).damping m :=
    damping_nonneg hL m
  have hn0 : 0 ≤ (resolvent_trunc L N).damping n :=
    damping_nonneg hL n
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  linarith

/-- Young's inequality with the factor `r` absorbed into the first argument. -/
private lemma resolvent_scaled_mul_re_le {r : ℝ} (hr : 0 < r)
    (x y : ℂ) :
    r * (conj x * y).re ≤ (r ^ 2 * ‖x‖ ^ 2 + ‖y‖ ^ 2) / 2 := by
  have heq :
      (conj ((r : ℂ) * x) * y).re = r * (conj x * y).re := by
    simp [map_mul, Complex.mul_re, Complex.mul_im] <;> ring
  have h :=
    (le_abs_self (conj ((r : ℂ) * x) * y).re).trans
      (mul_re_le ((r : ℂ) * x) y)
  simpa only [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hr, mul_pow] using h

/-- The finite-square resolvent estimate, uniform in the truncation size. -/
private lemma resolvent_finite_bound (hL : L.Admissible)
    {r ωp : ℝ} (hr : 0 < r) (N : ℕ)
    (X : Fin N → Fin N → ℂ) (B : ℕ → ℕ → ℂ)
    (hX : ∀ m n : Fin N,
      (resolvent_trunc L N).lyapunov (resolvent_extend N X) m n +
        (r - Complex.I * ωp) * resolvent_extend N X m n = B m n) :
    r ^ 2 * (∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
      ‖resolvent_extend N X m n‖ ^ 2) ≤
      ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N, ‖B m n‖ ^ 2 := by
  have hcoerc := resolvent_finite_coercive hL N r ωp X
  have heq :
      (∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
        (conj (resolvent_extend N X m n) *
          ((resolvent_trunc L N).lyapunov (resolvent_extend N X) m n +
            (r - Complex.I * ωp) * resolvent_extend N X m n)).re) =
      ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
        (conj (resolvent_extend N X m n) * B m n).re := by
    apply Finset.sum_congr rfl
    intro m hm
    apply Finset.sum_congr rfl
    intro n hn
    exact congrArg
      (fun z : ℂ => (conj (resolvent_extend N X m n) * z).re)
      (hX ⟨m, Finset.mem_range.mp hm⟩ ⟨n, Finset.mem_range.mp hn⟩)
  rw [heq] at hcoerc
  have hyoung :
      r * (∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
        (conj (resolvent_extend N X m n) * B m n).re) ≤
      (r ^ 2 * (∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
        ‖resolvent_extend N X m n‖ ^ 2) +
        ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N, ‖B m n‖ ^ 2) / 2 := by
    calc
      _ = ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
          r * (conj (resolvent_extend N X m n) * B m n).re := by
        simp only [Finset.mul_sum]
      _ ≤ ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
          (r ^ 2 * ‖resolvent_extend N X m n‖ ^ 2 + ‖B m n‖ ^ 2) / 2 := by
        apply Finset.sum_le_sum
        intro m hm
        apply Finset.sum_le_sum
        intro n hn
        exact resolvent_scaled_mul_re_le hr _ _
      _ = _ := by
        simp only [← Finset.sum_div, Finset.sum_add_distrib, Finset.mul_sum]
  have hh := mul_le_mul_of_nonneg_left hcoerc hr.le
  nlinarith only [hh, hyoung]

/-- Bounds on every finite set imply square summability and the full estimate. -/
private lemma resolvent_summable_of_finset_bound {r β : ℝ}
    (hr : 0 < r) {X : ℕ → ℕ → ℂ}
    (hbound : ∀ F : Finset (ℕ × ℕ),
      r ^ 2 * (∑ x ∈ F, ‖X x.1 x.2‖ ^ 2) ≤ β) :
    SqSummable X ∧
      r ^ 2 * (∑' x : ℕ × ℕ, ‖X x.1 x.2‖ ^ 2) ≤ β := by
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hsum (F : Finset (ℕ × ℕ)) :
      (∑ x ∈ F, ‖X x.1 x.2‖ ^ 2) ≤ β / r ^ 2 := by
    apply (le_div_iff₀ hr2).2
    simpa only [mul_comm] using hbound F
  have hs : SqSummable X :=
    summable_of_sum_le (fun x => sq_nonneg ‖X x.1 x.2‖) hsum
  refine ⟨hs, ?_⟩
  have ht : (∑' x : ℕ × ℕ, ‖X x.1 x.2‖ ^ 2) ≤ β / r ^ 2 :=
    Real.tsum_le_of_sum_le (fun x => sq_nonneg ‖X x.1 x.2‖) hsum
  have hb := (le_div_iff₀ hr2).1 ht
  simpa only [mul_comm] using hb

/-- A uniform finite-set estimate is preserved by pointwise convergence. -/
private lemma resolvent_finset_bound_of_tendsto
    {ι : Type*} {u : Filter ι} [u.NeBot]
    {r β : ℝ} {Z : ι → ℕ → ℕ → ℂ} {X : ℕ → ℕ → ℂ}
    (hZ : ∀ k, ∀ F : Finset (ℕ × ℕ),
      r ^ 2 * (∑ x ∈ F, ‖Z k x.1 x.2‖ ^ 2) ≤ β)
    (hlim : ∀ m n, Tendsto (fun k => Z k m n) u (𝓝 (X m n))) :
    ∀ F : Finset (ℕ × ℕ),
      r ^ 2 * (∑ x ∈ F, ‖X x.1 x.2‖ ^ 2) ≤ β := by
  intro F
  have ht :
      Tendsto
        (fun k => r ^ 2 * (∑ x ∈ F, ‖Z k x.1 x.2‖ ^ 2))
        u (𝓝 (r ^ 2 * (∑ x ∈ F, ‖X x.1 x.2‖ ^ 2))) := by
    exact tendsto_const_nhds.mul
      (tendsto_finset_sum F fun x _ => (hlim x.1 x.2).norm.pow 2)
  exact le_of_tendsto ht (Filter.Eventually.of_forall fun k => hZ k F)

/-- Remaining compactness step, formulated using only finite-set estimates. -/
private lemma resolvent_pointwise_limit_aux (hL : L.Admissible) {r ωp : ℝ}
    (hr : 0 < r) {B : ℕ → ℕ → ℂ} (iB : L.Inside B)
    (sB : Summable fun x : ℕ × ℕ => ‖B x.1 x.2‖ ^ 2)
    (hfinite : ∀ N : ℕ, 2 ≤ N →
      ∃ X : Fin N → Fin N → ℂ,
        (∀ m n : Fin N,
          (resolvent_trunc L N).lyapunov (resolvent_extend N X) m n +
            (r - Complex.I * ωp) * resolvent_extend N X m n = B m n) ∧
        r ^ 2 * (∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
          ‖resolvent_extend N X m n‖ ^ 2) ≤
          ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N, ‖B m n‖ ^ 2) :
    ∃ X : ℕ → ℕ → ℂ, L.Inside X ∧
      (∀ m n, L.lyapunov X m n + (r - Complex.I * ωp) * X m n = B m n) ∧
      ∀ F : Finset (ℕ × ℕ),
        r ^ 2 * (∑ x ∈ F, ‖X x.1 x.2‖ ^ 2) ≤
          ∑' x : ℕ × ℕ, ‖B x.1 x.2‖ ^ 2 := by
  classical
  choose Y hYeq hYb using fun N => hfinite (N + 2) (by omega)
  set Z : ℕ → ℕ → ℕ → ℂ := fun N => resolvent_extend (N + 2) (Y N) with hZ
  set β : ℝ := ∑' x : ℕ × ℕ, ‖B x.1 x.2‖ ^ 2 with hβ
  have hbound : ∀ N, ∀ F : Finset (ℕ × ℕ), r ^ 2 * (∑ x ∈ F, ‖Z N x.1 x.2‖ ^ 2) ≤ β := by
    intro N F
    have h1 : ∑ x ∈ F, ‖Z N x.1 x.2‖ ^ 2 ≤ ∑ x ∈ Finset.range (N + 2) ×ˢ Finset.range (N + 2), ‖Z N x.1 x.2‖ ^ 2 := by
      have h2 : ∑ x ∈ F, ‖Z N x.1 x.2‖ ^ 2 = ∑ x ∈ F ∩ (Finset.range (N + 2) ×ˢ Finset.range (N + 2)), ‖Z N x.1 x.2‖ ^ 2 := by
        refine (Finset.sum_subset Finset.inter_subset_left fun x hx hx' => ?_).symm
        have h3 : ¬ (x.1 < N + 2 ∧ x.2 < N + 2) := fun h4 => hx' (Finset.mem_inter.2 ⟨hx, by simpa using h4⟩)
        have h5 : Z N x.1 x.2 = 0 := by
          rcases not_and_or.1 h3 with h6 | h6
          · exact resolvent_extend_zero_left _ _ (not_lt.1 h6) _
          · exact resolvent_extend_zero_right _ _ _ (not_lt.1 h6)
        simp [h5]
      rw [h2]
      exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ => by positivity
    have h3 : ∑ m ∈ Finset.range (N + 2), ∑ n ∈ Finset.range (N + 2), ‖B m n‖ ^ 2 ≤ β := by
      rw [← Finset.sum_product']
      exact sB.sum_le_tsum _ fun _ _ => by positivity
    refine le_trans ?_ ((hYb N).trans h3)
    rw [← Finset.sum_product']
    gcongr
  have hentry : ∀ N m n, ‖Z N m n‖ ≤ √(β / r ^ 2) := by
    intro N m n
    have h1 := hbound N {(m, n)}
    rw [Finset.sum_singleton] at h1
    exact Real.le_sqrt_of_sq_le ((le_div_iff₀ (by positivity)).2 (by rw [mul_comm]; exact h1))
  have hcomp : IsCompact (Set.univ.pi fun _ : ℕ => Set.univ.pi fun _ : ℕ => Metric.closedBall (0 : ℂ) (√(β / r ^ 2))) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  obtain ⟨X, -, φ, hφ, hlim⟩ := hcomp.tendsto_subseq (x := Z) fun N => by
    simp only [Set.mem_univ_pi, mem_closedBall_zero_iff]
    exact hentry N
  have h : ∀ m n, Tendsto (fun i => Z (φ i) m n) atTop (𝓝 (X m n)) := fun m n =>
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hlim m) n
  have hXb := resolvent_finset_bound_of_tendsto (fun i => hbound (φ i)) h
  have hlink : ∀ {N m : ℕ}, m < N + 2 → (resolvent_trunc L (N + 2)).link m = L.link m := by
    intro N m hm
    have h1 : (m : ℕ∞) < ((N + 2 : ℕ) : ℕ∞) := by exact_mod_cast hm
    unfold link
    change (if (m : ℕ∞) < min L.M ((N + 2 : ℕ) : ℕ∞) then L.omega * √(m : ℝ) else 0) = _
    simp only [lt_min_iff, h1, and_true]
  have hXeq : ∀ m n, L.lyapunov X m n + (r - Complex.I * ωp) * X m n = B m n := by
    intro m n
    have hc : Tendsto (fun i => L.lyapunov (Z (φ i)) m n + (r - Complex.I * ωp) * Z (φ i) m n) atTop
        (𝓝 (L.lyapunov X m n + (r - Complex.I * ωp) * X m n)) := by
      simp only [lyapunov, stream]
      exact ((((h _ _).const_mul _).sub ((h _ _).const_mul _)).add (((h _ _).const_mul _).sub ((h _ _).const_mul _))).add
        ((h _ _).const_mul _) |>.add ((h _ _).const_mul _)
    refine tendsto_nhds_unique hc (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop (max m n)] with i hi
    have h1 : max m n ≤ φ i := hi.trans (hφ.id_le i)
    have hm := (le_max_left m n).trans h1
    have hn := (le_max_right m n).trans h1
    have h2 := hYeq (φ i) ⟨m, by omega⟩ ⟨n, by omega⟩
    rw [← h2]
    simp only [lyapunov, stream, hlink (show m < φ i + 2 by omega), hlink (show m + 1 < φ i + 2 by omega),
      hlink (show n < φ i + 2 by omega), hlink (show n + 1 < φ i + 2 by omega)]
    rfl
  -- keep the entries inside the truncation only
  refine ⟨fun m n => if (m : ℕ∞) < L.M ∧ (n : ℕ∞) < L.M then X m n else 0, fun m n hmn => if_neg hmn, fun m n => ?_, fun F => ?_⟩
  · have hl : ∀ {j : ℕ}, ¬ (j : ℕ∞) < L.M → L.link j = 0 := fun hj => if_neg hj
    have hs : ∀ {j : ℕ}, ¬ (j : ℕ∞) < L.M → ¬ ((j + 1 : ℕ) : ℕ∞) < L.M := fun {j} hj h' =>
      hj (lt_of_le_of_lt (by exact_mod_cast Nat.le_succ j) h')
    have hp : ∀ {j : ℕ}, (j : ℕ∞) < L.M → ((j - 1 : ℕ) : ℕ∞) < L.M := fun {j} hj =>
      lt_of_le_of_lt (by exact_mod_cast Nat.sub_le j 1) hj
    by_cases hm : (m : ℕ∞) < L.M
    · by_cases hn : (n : ℕ∞) < L.M
      · rw [← hXeq m n]
        have e1 : (L.link (m + 1) : ℂ) * (if ((m + 1 : ℕ) : ℕ∞) < L.M ∧ (n : ℕ∞) < L.M then X (m + 1) n else 0) = L.link (m + 1) * X (m + 1) n := by
          by_cases h1 : ((m + 1 : ℕ) : ℕ∞) < L.M
          · rw [if_pos ⟨h1, hn⟩]
          · rw [hl h1]; simp
        have e2 : (L.link (n + 1) : ℂ) * (if (m : ℕ∞) < L.M ∧ ((n + 1 : ℕ) : ℕ∞) < L.M then X m (n + 1) else 0) = L.link (n + 1) * X m (n + 1) := by
          by_cases h1 : ((n + 1 : ℕ) : ℕ∞) < L.M
          · rw [if_pos ⟨hm, h1⟩]
          · rw [hl h1]; simp
        simp only [lyapunov, stream]
        rw [e1, e2, if_pos ⟨hp hm, hn⟩, if_pos ⟨hm, hp hn⟩, if_pos ⟨hm, hn⟩]
      · rw [iB m n fun h' => hn h'.2]
        simp only [lyapunov, stream, hn, hs hn, hl hn, and_false, if_false]
        simp
    · rw [iB m n fun h' => hm h'.1]
      simp only [lyapunov, stream, hm, hs hm, hl hm, false_and, if_false]
      simp
  · refine le_trans ?_ (hXb F)
    gcongr with x _
    dsimp only
    split_ifs
    · exact le_rfl
    · simp

/-- Take a limit of the uniformly bounded finite solutions. -/
private lemma resolvent_compact_limit_aux (hL : L.Admissible) {r ωp : ℝ}
    (hr : 0 < r) {B : ℕ → ℕ → ℂ} (iB : L.Inside B)
    (sB : Summable fun x : ℕ × ℕ => ‖B x.1 x.2‖ ^ 2)
    (hfinite : ∀ N : ℕ, 2 ≤ N →
      ∃ X : Fin N → Fin N → ℂ,
        (∀ m n : Fin N,
          (resolvent_trunc L N).lyapunov (resolvent_extend N X) m n +
            (r - Complex.I * ωp) * resolvent_extend N X m n = B m n) ∧
        r ^ 2 * (∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
          ‖resolvent_extend N X m n‖ ^ 2) ≤
          ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N, ‖B m n‖ ^ 2) :
    ∃ X : ℕ → ℕ → ℂ, L.Inside X ∧
      (Summable fun x : ℕ × ℕ => ‖X x.1 x.2‖ ^ 2) ∧
      (∀ m n, L.lyapunov X m n + (r - Complex.I * ωp) * X m n = B m n) ∧
      r ^ 2 * ∑' x : ℕ × ℕ, ‖X x.1 x.2‖ ^ 2 ≤
        ∑' x : ℕ × ℕ, ‖B x.1 x.2‖ ^ 2 := by
  obtain ⟨X, iX, hX, hbound⟩ :=
    resolvent_pointwise_limit_aux hL hr iB sB hfinite
  obtain ⟨sX, hestimate⟩ := resolvent_summable_of_finset_bound hr hbound
  exact ⟨X, iX, sX, hX, hestimate⟩

/-- Estimate the finite solutions and pass to a square-summable limit. -/
private lemma resolvent_limit_aux (hL : L.Admissible) {r ωp : ℝ}
    (hr : 0 < r) {B : ℕ → ℕ → ℂ} (iB : L.Inside B)
    (sB : Summable fun x : ℕ × ℕ => ‖B x.1 x.2‖ ^ 2)
    (hfinite : ∀ N : ℕ, 2 ≤ N →
      ∃ X : Fin N → Fin N → ℂ, ∀ m n : Fin N,
        (resolvent_trunc L N).lyapunov (resolvent_extend N X) m n +
          (r - Complex.I * ωp) * resolvent_extend N X m n = B m n) :
    ∃ X : ℕ → ℕ → ℂ, L.Inside X ∧
      (Summable fun x : ℕ × ℕ => ‖X x.1 x.2‖ ^ 2) ∧
      (∀ m n, L.lyapunov X m n + (r - Complex.I * ωp) * X m n = B m n) ∧
      r ^ 2 * ∑' x : ℕ × ℕ, ‖X x.1 x.2‖ ^ 2 ≤
        ∑' x : ℕ × ℕ, ‖B x.1 x.2‖ ^ 2 := by
  apply resolvent_compact_limit_aux hL hr iB sB
  intro N hN
  obtain ⟨X, hX⟩ := hfinite N hN
  exact ⟨X, hX, resolvent_finite_bound hL hr N X B hX⟩

/-- Remaining existence and norm-estimate step. -/
private lemma resolvent_exists_aux (hL : L.Admissible) {r ωp : ℝ} (hr : 0 < r)
    {B : ℕ → ℕ → ℂ} (iB : L.Inside B)
    (sB : Summable fun x : ℕ × ℕ => ‖B x.1 x.2‖ ^ 2) :
    ∃ X : ℕ → ℕ → ℂ, L.Inside X ∧
      (Summable fun x : ℕ × ℕ => ‖X x.1 x.2‖ ^ 2) ∧
      (∀ m n, L.lyapunov X m n + (r - Complex.I * ωp) * X m n = B m n) ∧
      r ^ 2 * ∑' x : ℕ × ℕ, ‖X x.1 x.2‖ ^ 2 ≤
        ∑' x : ℕ × ℕ, ‖B x.1 x.2‖ ^ 2 := by
  apply resolvent_limit_aux hL hr iB sB
  intro N hN
  exact resolvent_finite_solve hL hr.le N hN B

/-- **Theorem 3.3 (4), the resolvent.** For a finite correlation time `1 / r` the operator `X ↦ L X + X Lᵀ + (r - i ω_p) X` has a bounded
inverse on the square-summable matrices, with norm at most `1 / r`. With `B = γ₁ (P Cᵀ - C P)` its value is the cross-covariance `K`. -/
theorem resolvent (hL : L.Admissible) {r ωp : ℝ} (hr : 0 < r) {B : ℕ → ℕ → ℂ} (iB : L.Inside B)
    (sB : Summable fun x : ℕ × ℕ => ‖B x.1 x.2‖ ^ 2) :
    ∃ X : ℕ → ℕ → ℂ, L.Inside X ∧ (Summable fun x : ℕ × ℕ => ‖X x.1 x.2‖ ^ 2) ∧
      (∀ m n, L.lyapunov X m n + (r - Complex.I * ωp) * X m n = B m n) ∧
      r ^ 2 * ∑' x : ℕ × ℕ, ‖X x.1 x.2‖ ^ 2 ≤ ∑' x : ℕ × ℕ, ‖B x.1 x.2‖ ^ 2 ∧
      ∀ X' : ℕ → ℕ → ℂ, L.Inside X' → (Summable fun x : ℕ × ℕ => ‖X' x.1 x.2‖ ^ 2) →
        (∀ m n, L.lyapunov X' m n + (r - Complex.I * ωp) * X' m n = B m n) → X' = X := by
  obtain ⟨X, iX, sX, hX, hbound⟩ := resolvent_exists_aux hL hr iB sB
  refine ⟨X, iX, sX, hX, hbound, ?_⟩
  intro X' _ sX' hX'
  exact resolvent_unique_aux hL hr.le sX sX' hX hX'

/-- **Theorem 3.3 (4), the cross-covariance.** At a finite correlation time the noise-weighted cross-covariance `K` of the random system is
the value of the resolvent of `X ↦ L X + X Lᵀ` at `γ₁ (P Cᵀ - C P)`: it is the only square-summable solution. -/
theorem cross_eq_resolvent (hL : L.Admissible) {γ₁ r ωp : ℝ} (hr : 0 < r) (T : L.TwoMode γ₁ r ωp) :
    (Summable fun x : ℕ × ℕ => ‖T.cross x.1 x.2‖ ^ 2) ∧
    (∀ m n, L.lyapunov T.cross m n + (r - Complex.I * ωp) * T.cross m n =
      γ₁ * ((-1) ^ m * T.covariance 1 n m - T.covariance 1 m n * (-1) ^ n)) ∧
    ∀ X : ℕ → ℕ → ℂ, (Summable fun x : ℕ × ℕ => ‖X x.1 x.2‖ ^ 2) →
      (∀ m n, L.lyapunov X m n + (r - Complex.I * ωp) * X m n =
        γ₁ * ((-1) ^ m * T.covariance 1 n m - T.covariance 1 m n * (-1) ^ n)) → X = T.cross := by
  have h1 := (shapiroLoginov_closure hL hr.le T).2.2.1.2
  have h2 : SqSummable T.cross := (T.sqSummable_momξ 1 (-1)).const_mul Complex.I
  exact ⟨h2, h1, fun X sX hX => resolvent_unique_aux hL hr.le h2 sX h1 hX⟩

end Ladder

end PlasmaEchoes
