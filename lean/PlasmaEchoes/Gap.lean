-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEchoes.Defs
public import PlasmaEchoes.Gap.Quasimode

@[expose] public section

/-!
# Theorem 3.3 (4): the square identities and the spectral gap of the frozen eddy
-/

namespace PlasmaEchoes

open Filter Set
open scoped Topology ComplexConjugate ComplexOrder ENNReal

namespace Ladder

variable (L : Ladder)

variable {L}

private theorem gap_link_zero : L.link 0 = 0 := by
  simp [link]

private theorem gap_stream_add (ψ χ : ℕ → ℂ) (m : ℕ) :
    L.stream (fun j => ψ j + χ j) m =
      L.stream ψ m + L.stream χ m := by
  simp only [stream]
  ring

private theorem gap_stream_sub (ψ χ : ℕ → ℂ) (m : ℕ) :
    L.stream (fun j => ψ j - χ j) m =
      L.stream ψ m - L.stream χ m := by
  simp only [stream]
  ring

private theorem gap_stream_mul (a : ℂ) (ψ : ℕ → ℂ) (m : ℕ) :
    L.stream (fun j => a * ψ j) m = a * L.stream ψ m := by
  simp only [stream]
  ring

private theorem gap_parity_sq (m : ℕ) :
    ((-1 : ℂ) ^ m) ^ 2 = 1 := by
  rw [← pow_mul, Nat.mul_comm m 2, pow_mul]
  norm_num

private theorem gap_stream_parity (ψ : ℕ → ℂ) (m : ℕ) :
    L.stream (fun j => (-1) ^ j * ψ j) m =
      -((-1) ^ m * L.stream ψ m) := by
  cases m with
  | zero =>
      simp [stream, gap_link_zero]
  | succ m =>
      simp only [stream, Nat.succ_eq_add_one, Nat.add_sub_cancel, pow_succ]
      ring

private theorem gap_doubledStream_add (ωp : ℝ)
    (ψ χ : ℤˣ → ℕ → ℂ) (s : ℤˣ) (m : ℕ) :
    L.doubledStream ωp (fun t j => ψ t j + χ t j) s m =
      L.doubledStream ωp ψ s m + L.doubledStream ωp χ s m := by
  simp only [doubledStream, gap_stream_add]
  ring

private theorem gap_doubledStream_mul (ωp : ℝ) (a : ℂ)
    (ψ : ℤˣ → ℕ → ℂ) (s : ℤˣ) (m : ℕ) :
    L.doubledStream ωp (fun t j => a * ψ t j) s m =
      a * L.doubledStream ωp ψ s m := by
  simp only [doubledStream, gap_stream_mul]
  ring

private theorem gap_doubledStream_parity (ωp : ℝ)
    (ψ : ℤˣ → ℕ → ℂ) (s : ℤˣ) (m : ℕ) :
    L.doubledStream ωp (fun t j => (-1) ^ j * ψ (-t) j) s m =
      -((-1) ^ m * L.doubledStream ωp ψ (-s) m) := by
  have hs : (((-s : ℤˣ) : ℤ) : ℂ) = -((s : ℤ) : ℂ) := by
    simp
  simp only [doubledStream, gap_stream_parity, hs]
  ring

/-- **Theorem 3.3 (4), the square identities** `(S + i γ₁ P)² = S² - γ₁²` and `G² = A² - γ₁²`, on all sequences. -/
theorem generator_sq (γ₁ ωp : ℝ) :
    (∀ (ψ : ℕ → ℂ) (m : ℕ), L.generator γ₁ (L.generator γ₁ ψ) m = L.stream (L.stream ψ) m - (γ₁ : ℂ) ^ 2 * ψ m) ∧
    ∀ (ψ : ℤˣ → ℕ → ℂ) (s : ℤˣ) (m : ℕ), L.doubledGenerator γ₁ ωp (L.doubledGenerator γ₁ ωp ψ) s m =
      L.doubledStream ωp (L.doubledStream ωp ψ) s m - (γ₁ : ℂ) ^ 2 * ψ s m := by
  constructor
  · intro ψ m
    change
      L.stream
          (fun j => L.stream ψ j +
            Complex.I * γ₁ * ((-1) ^ j * ψ j)) m +
        Complex.I * γ₁ *
          ((-1) ^ m *
            (L.stream ψ m + Complex.I * γ₁ * ((-1) ^ m * ψ m))) =
        _
    simp only [gap_stream_add, gap_stream_mul, gap_stream_parity]
    linear_combination
      (γ₁ : ℂ) ^ 2 * ((-1 : ℂ) ^ m) ^ 2 * ψ m * Complex.I_sq -
        (γ₁ : ℂ) ^ 2 * ψ m * (gap_parity_sq m)
  · intro ψ s m
    change
      L.doubledStream ωp
          (fun t j => L.doubledStream ωp ψ t j +
            Complex.I * γ₁ * ((-1) ^ j * ψ (-t) j)) s m +
        Complex.I * γ₁ *
          ((-1) ^ m *
            (L.doubledStream ωp ψ (-s) m +
              Complex.I * γ₁ * ((-1) ^ m * ψ (- -s) m))) =
        _
    simp only [gap_doubledStream_add, gap_doubledStream_mul,
      gap_doubledStream_parity, neg_neg]
    linear_combination
      (γ₁ : ℂ) ^ 2 * ((-1 : ℂ) ^ m) ^ 2 * ψ s m * Complex.I_sq -
        (γ₁ : ℂ) ^ 2 * ψ s m * (gap_parity_sq m)

/-- The finite-cutoff skew identity, with its explicit boundary term. -/
private theorem gap_finite_skew (γ₁ : ℝ) (ψ χ : ℕ → ℂ) (N : ℕ) :
    (∑ m ∈ Finset.range N,
      (conj (L.generator γ₁ ψ m) * χ m +
        conj (ψ m) * L.generator γ₁ χ m)) =
      (L.link N : ℂ) *
        (conj (ψ N) * χ (N - 1) + conj (ψ (N - 1)) * χ N) := by
  induction N with
  | zero =>
      simp [gap_link_zero]
  | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [generator, stream, Nat.succ_eq_add_one, Nat.add_sub_cancel,
        map_add, map_sub, map_mul, map_pow, map_neg, map_one,
        Complex.conj_I, Complex.conj_ofReal]
      ring

private theorem gap_summable_conj_mul
    (ψ χ : lp (fun _ : ℕ => ℂ) 2) :
    Summable (fun n => conj (ψ n) * χ n) := by
  simpa only [RCLike.inner_apply'] using
    (lp.summable_inner (𝕜 := ℂ) ψ χ)

private theorem gap_summable_sq (ψ : lp (fun _ : ℕ => ℂ) 2) :
    Summable (fun n => ‖ψ n‖ ^ 2) := by
  have h : Summable (fun n => ‖ψ n‖ * ‖ψ n‖) :=
    lp.summable_mul
      (by rw [Real.holderConjugate_iff]; norm_num) ψ ψ
  simpa only [pow_two] using h

private theorem gap_summable_pred {f : ℕ → ℝ} (hf : Summable f) :
    Summable (fun n => f (n - 1)) := by
  apply (summable_nat_add_iff 1).mp
  simpa only [Nat.add_sub_cancel] using hf

/-- A convergent sequence bounded by a linear weight times a summable sequence
has zero limit. The only divergent comparison series needed is harmonic. -/
private theorem gap_limit_zero_of_linear_bound
    {f : ℕ → ℂ} {g : ℕ → ℝ} {a : ℂ} {C : ℝ}
    (hg : Summable g)
    (hb : ∀ n, ‖f n‖ ≤ C * ((n : ℝ) + 1) * g n)
    (ha : Tendsto f atTop (𝓝 a)) :
    a = 0 := by
  by_contra hne
  have ha0 : 0 < ‖a‖ := norm_pos_iff.mpr hne
  have he : ∀ᶠ n in atTop, ‖a‖ / 2 < ‖f n‖ :=
    ha.norm.eventually
      (Ioi_mem_nhds (by linarith : ‖a‖ / 2 < ‖a‖))
  obtain ⟨N, hN⟩ := eventually_atTop.1 he
  have hgN :
      Summable (fun n : ℕ => (2 * C / ‖a‖) * g (n + N)) :=
    ((summable_nat_add_iff (f := g) N).2 hg).mul_left _
  have hs :
      Summable (fun n : ℕ => 1 / (((n + N : ℕ) : ℝ) + 1)) := by
    refine Summable.of_norm_bounded hgN ?_
    intro n
    have hden : 0 < (((n + N : ℕ) : ℝ) + 1) := by
      positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    apply (div_le_iff₀ hden).2
    have hh :
        ‖a‖ / 2 ≤ C * (((n + N : ℕ) : ℝ) + 1) * g (n + N) :=
      (hN (n + N) (by omega)).le.trans (hb (n + N))
    calc
      1 = (2 / ‖a‖) * (‖a‖ / 2) := by
        field_simp [ne_of_gt ha0] <;> ring
      _ ≤ (2 / ‖a‖) *
          (C * (((n + N : ℕ) : ℝ) + 1) * g (n + N)) :=
        mul_le_mul_of_nonneg_left hh (by positivity)
      _ = ((2 * C / ‖a‖) * g (n + N)) *
          (((n + N : ℕ) : ℝ) + 1) := by
        ring
  have hs' : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1)) :=
    (summable_nat_add_iff
      (f := fun n : ℕ => 1 / ((n : ℝ) + 1)) N).1 hs
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff
    (f := fun n : ℕ => 1 / (n : ℝ)) 1).1
  simpa only [Nat.cast_add, Nat.cast_one] using hs'

private theorem gap_boundary_bound
    (hω : 0 < L.omega) (hM : L.M = ⊤)
    (ψ χ : ℕ → ℂ) (n : ℕ) :
    ‖(L.link n : ℂ) *
        (conj (ψ n) * χ (n - 1) + conj (ψ (n - 1)) * χ n)‖ ≤
      L.omega * ((n : ℝ) + 1) *
        (‖ψ n‖ ^ 2 + ‖ψ (n - 1)‖ ^ 2 +
          ‖χ n‖ ^ 2 + ‖χ (n - 1)‖ ^ 2) := by
  have hl : L.link n = L.omega * Real.sqrt (n : ℝ) := by
    simp [link, hM]
  have hs : Real.sqrt (n : ℝ) ≤ (n : ℝ) + 1 := by
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith [Real.sq_sqrt hn,
      sq_nonneg (Real.sqrt (n : ℝ) - 1)]
  have hl0 : 0 ≤ L.link n := by
    rw [hl]
    positivity
  have hln : L.link n ≤ L.omega * ((n : ℝ) + 1) := by
    rw [hl]
    exact mul_le_mul_of_nonneg_left hs hω.le
  have hp :
      ‖conj (ψ n) * χ (n - 1) + conj (ψ (n - 1)) * χ n‖ ≤
        ‖ψ n‖ ^ 2 + ‖ψ (n - 1)‖ ^ 2 +
          ‖χ n‖ ^ 2 + ‖χ (n - 1)‖ ^ 2 := by
    calc
      _ ≤ ‖conj (ψ n) * χ (n - 1)‖ +
          ‖conj (ψ (n - 1)) * χ n‖ :=
        norm_add_le _ _
      _ = ‖ψ n‖ * ‖χ (n - 1)‖ +
          ‖ψ (n - 1)‖ * ‖χ n‖ := by
        simp
      _ ≤ _ := by
        nlinarith [
          sq_nonneg (‖ψ n‖ - ‖χ (n - 1)‖),
          sq_nonneg (‖ψ (n - 1)‖ - ‖χ n‖),
          sq_nonneg ‖ψ n‖,
          sq_nonneg ‖ψ (n - 1)‖,
          sq_nonneg ‖χ n‖,
          sq_nonneg ‖χ (n - 1)‖]
  calc
    ‖(L.link n : ℂ) *
        (conj (ψ n) * χ (n - 1) + conj (ψ (n - 1)) * χ n)‖ =
        L.link n *
          ‖conj (ψ n) * χ (n - 1) + conj (ψ (n - 1)) * χ n‖ := by
      rw [norm_mul]
      simp [abs_of_nonneg hl0]
    _ ≤ _ :=
      mul_le_mul hln hp (norm_nonneg _) (by positivity)

private theorem gap_maximal_skew
    (hω : 0 < L.omega) (hM : L.M = ⊤) (γ₁ : ℝ)
    (ψ χ : lp (fun _ : ℕ => ℂ) 2)
    (hψ : Memℓp (L.generator γ₁ ψ) 2)
    (hχ : Memℓp (L.generator γ₁ χ) 2) :
    ∑' m, conj (L.generator γ₁ ψ m) * χ m =
      -∑' m, conj (ψ m) * L.generator γ₁ χ m := by
  let Hψ : lp (fun _ : ℕ => ℂ) 2 := ⟨L.generator γ₁ ψ, hψ⟩
  let Hχ : lp (fun _ : ℕ => ℂ) 2 := ⟨L.generator γ₁ χ, hχ⟩
  have ha :
      Summable (fun m => conj (L.generator γ₁ ψ m) * χ m) :=
    gap_summable_conj_mul Hψ χ
  have hb :
      Summable (fun m => conj (ψ m) * L.generator γ₁ χ m) :=
    gap_summable_conj_mul ψ Hχ
  have hψsq := gap_summable_sq ψ
  have hχsq := gap_summable_sq χ
  have hg :
      Summable (fun n =>
        ‖ψ n‖ ^ 2 + ‖ψ (n - 1)‖ ^ 2 +
          ‖χ n‖ ^ 2 + ‖χ (n - 1)‖ ^ 2) :=
    ((hψsq.add (gap_summable_pred hψsq)).add hχsq).add
      (gap_summable_pred hχsq)
  have hlim := (ha.add hb).hasSum.tendsto_sum_nat
  rw [ha.tsum_add hb] at hlim
  simp_rw [gap_finite_skew] at hlim
  have hz :
      (∑' m, conj (L.generator γ₁ ψ m) * χ m) +
        (∑' m, conj (ψ m) * L.generator γ₁ χ m) = 0 :=
    gap_limit_zero_of_linear_bound hg
      (gap_boundary_bound hω hM ψ χ) hlim
  linear_combination hz

private theorem gap_generator_sub (γ₁ : ℝ)
    (ψ χ : ℕ → ℂ) (m : ℕ) :
    L.generator γ₁ (fun j => ψ j - χ j) m =
      L.generator γ₁ ψ m - L.generator γ₁ χ m := by
  simp only [generator, gap_stream_sub]
  ring

private theorem gap_generator_parity (γ₁ : ℝ)
    (ψ : ℕ → ℂ) (m : ℕ) :
    L.generator γ₁ (fun j => (-1) ^ j * ψ j) m =
      -((-1) ^ m * L.generator γ₁ ψ m) +
        (2 * Complex.I * γ₁) * ψ m := by
  simp only [generator, gap_stream_parity]
  linear_combination
    (2 * Complex.I * (γ₁ : ℂ) * ψ m) * (gap_parity_sq m)

private theorem gap_lp_inner
    (x y : lp (fun _ : ℕ => ℂ) 2) :
    inner ℂ x y = ∑' m, conj (x m) * y m := by
  change (∑' m, inner ℂ (x m) (y m)) = _
  simp only [RCLike.inner_apply']

/-- The maximal-domain skew identity, expressed in the Hilbert space. -/
private theorem gap_inner_skew
    (hω : 0 < L.omega) (hM : L.M = ⊤) (γ₁ : ℝ)
    (x y Hx Hy : lp (fun _ : ℕ => ℂ) 2)
    (hx : ∀ m, L.generator γ₁ x m = Hx m)
    (hy : ∀ m, L.generator γ₁ y m = Hy m) :
    inner ℂ Hx y = -inner ℂ x Hy := by
  have hxm : Memℓp (L.generator γ₁ x) 2 := by
    have hf : L.generator γ₁ x = (Hx : ℕ → ℂ) := funext hx
    rw [hf]
    exact Hx.2
  have hym : Memℓp (L.generator γ₁ y) 2 := by
    have hf : L.generator γ₁ y = (Hy : ℕ → ℂ) := funext hy
    rw [hf]
    exact Hy.2
  have hs := gap_maximal_skew hω hM γ₁ x y hxm hym
  simpa only [gap_lp_inner, hx, hy] using hs

private theorem gap_generator_inner_re
    (hω : 0 < L.omega) (hM : L.M = ⊤) (γ₁ : ℝ)
    (x Hx : lp (fun _ : ℕ => ℂ) 2)
    (hx : ∀ m, L.generator γ₁ x m = Hx m) :
    (inner ℂ x Hx).re = 0 := by
  have hs := gap_inner_skew hω hM γ₁ x x Hx Hx hx hx
  have hc : inner ℂ Hx x = conj (inner ℂ x Hx) := by
    first
    | exact inner_conj_symm _ _
    | exact (inner_conj_symm _ _).symm
  have hh := congrArg Complex.re hs
  rw [hc] at hh
  simp only [Complex.conj_re, Complex.neg_re] at hh
  linarith

/-- Parity multiplication preserves square summability. -/
private noncomputable def gap_parity_lp
    (x : lp (fun _ : ℕ => ℂ) 2) :
    lp (fun _ : ℕ => ℂ) 2 :=
  ⟨fun m => (-1) ^ m * x m, by
    apply memℓp_gen
    simpa [norm_mul] using gap_summable_sq x⟩

private theorem gap_parity_lp_apply
    (x : lp (fun _ : ℕ => ℂ) 2) (m : ℕ) :
    gap_parity_lp x m = (-1) ^ m * x m := by
  rfl

private theorem gap_parity_lp_inner
    (x y : lp (fun _ : ℕ => ℂ) 2) :
    inner ℂ x (gap_parity_lp y) =
      inner ℂ (gap_parity_lp x) y := by
  rw [gap_lp_inner, gap_lp_inner]
  apply tsum_congr
  intro m
  simp only [gap_parity_lp_apply, map_mul, map_pow, map_neg, map_one]
  ring

private theorem gap_parity_lp_norm
    (x : lp (fun _ : ℕ => ℂ) 2) :
    ‖gap_parity_lp x‖ = ‖x‖ := by
  have hi :
      inner ℂ (gap_parity_lp x) (gap_parity_lp x) =
        inner ℂ x x := by
    rw [gap_lp_inner, gap_lp_inner]
    apply tsum_congr
    intro m
    simp only [gap_parity_lp_apply, map_mul, map_pow, map_neg, map_one]
    linear_combination
      (conj (x m) * x m) * (gap_parity_sq m)
  have hs : ‖gap_parity_lp x‖ ^ 2 = ‖x‖ ^ 2 := by
    simpa [inner_self_eq_norm_sq_to_K, pow_two, Complex.mul_re] using
      congrArg Complex.re hi
  nlinarith [norm_nonneg (gap_parity_lp x), norm_nonneg x]

/-- Testing skew symmetry against `Px` gives the mass lower bound directly. -/
private theorem gap_mass_lower
    (hω : 0 < L.omega) (hM : L.M = ⊤) (γ₁ : ℝ)
    (x Hx : lp (fun _ : ℕ => ℂ) 2)
    (hx : ∀ m, L.generator γ₁ x m = Hx m) :
    γ₁ * ‖x‖ ≤ ‖Hx‖ := by
  let Px := gap_parity_lp x
  let HPx : lp (fun _ : ℕ => ℂ) 2 :=
    -(gap_parity_lp Hx) + (2 * Complex.I * γ₁) • x
  have hPx : ∀ m, L.generator γ₁ Px m = HPx m := by
    intro m
    change
      L.generator γ₁ (fun j => (-1) ^ j * x j) m =
        -((-1) ^ m * Hx m) + (2 * Complex.I * γ₁) * x m
    rw [gap_generator_parity, hx m]
  have hs := gap_inner_skew hω hM γ₁ x Px Hx HPx hx hPx
  have hc : inner ℂ Px Hx = conj (inner ℂ Hx Px) := by
    first
    | exact inner_conj_symm _ _
    | exact (inner_conj_symm _ _).symm
  have hp :
      inner ℂ Hx Px =
        conj (inner ℂ Hx Px) -
          (2 * Complex.I * γ₁) * inner ℂ x x := by
    change
      inner ℂ Hx (gap_parity_lp x) =
        -inner ℂ x
          (-(gap_parity_lp Hx) + (2 * Complex.I * γ₁) • x) at hs
    rw [inner_add_right, inner_neg_right, inner_smul_right] at hs
    have hpair :
        inner ℂ x (gap_parity_lp Hx) =
          conj (inner ℂ Hx Px) := by
      calc
        inner ℂ x (gap_parity_lp Hx) =
            inner ℂ (gap_parity_lp x) Hx :=
          gap_parity_lp_inner x Hx
        _ = conj (inner ℂ Hx Px) := hc
    rw [hpair] at hs
    linear_combination hs
  have him : -(inner ℂ Hx Px).im = γ₁ * ‖x‖ ^ 2 := by
    have hh := congrArg Complex.im hp
    rw [Complex.sub_im, Complex.conj_im] at hh
    simp [inner_self_eq_norm_sq_to_K, Complex.mul_re,
      Complex.mul_im, pow_two] at hh
    nlinarith only [hh]
  have hb : γ₁ * ‖x‖ ^ 2 ≤ ‖Hx‖ * ‖x‖ := by
    calc
      γ₁ * ‖x‖ ^ 2 = -(inner ℂ Hx Px).im := him.symm
      _ ≤ |(inner ℂ Hx Px).im| := neg_le_abs _
      _ ≤ ‖inner ℂ Hx Px‖ := Complex.abs_im_le_norm _
      _ ≤ ‖Hx‖ * ‖Px‖ := norm_inner_le_norm _ _
      _ = ‖Hx‖ * ‖x‖ := by
        rw [show ‖Px‖ = ‖x‖ from gap_parity_lp_norm x]
  by_cases hx0 : ‖x‖ = 0
  · simp [hx0]
  · have hxpos : 0 < ‖x‖ :=
      lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
    by_contra h
    have hlt : ‖Hx‖ < γ₁ * ‖x‖ := lt_of_not_ge h
    have hprod := mul_lt_mul_of_pos_right hlt hxpos
    nlinarith only [hb, hprod]

private theorem gap_real_coercivity
    (hω : 0 < L.omega) (hM : L.M = ⊤)
    (γ₁ : ℝ) (z : ℂ)
    (x y : lp (fun _ : ℕ => ℂ) 2)
    (hxy : ∀ m, L.generator γ₁ x m - z * x m = y m) :
    |z.re| * ‖x‖ ≤ ‖y‖ := by
  let Hx : lp (fun _ : ℕ => ℂ) 2 := y + z • x
  have hx : ∀ m, L.generator γ₁ x m = Hx m := by
    intro m
    change L.generator γ₁ x m = y m + z * x m
    linear_combination hxy m
  have hr := gap_generator_inner_re hω hM γ₁ x Hx hx
  change (inner ℂ x (y + z • x)).re = 0 at hr
  simp [inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K,
    Complex.mul_re, pow_two] at hr
  have hre : (inner ℂ x y).re = -z.re * ‖x‖ ^ 2 := by
    nlinarith only [hr]
  have hb : |z.re| * ‖x‖ ^ 2 ≤ ‖x‖ * ‖y‖ := by
    calc
      |z.re| * ‖x‖ ^ 2 = |(inner ℂ x y).re| := by
        rw [hre, abs_mul, abs_neg,
          abs_of_nonneg (sq_nonneg ‖x‖)]
      _ ≤ ‖inner ℂ x y‖ := Complex.abs_re_le_norm _
      _ ≤ ‖x‖ * ‖y‖ := norm_inner_le_norm _ _
  by_cases hx0 : ‖x‖ = 0
  · simp [hx0]
  · have hxpos : 0 < ‖x‖ :=
      lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
    by_contra h
    have hlt : ‖y‖ < |z.re| * ‖x‖ := lt_of_not_ge h
    have hprod := mul_lt_mul_of_pos_left hlt hxpos
    nlinarith only [hb, hprod]

private theorem gap_imag_coercivity
    (hω : 0 < L.omega) (hM : L.M = ⊤)
    (γ₁ : ℝ) (z : ℂ) (hzre : z.re = 0)
    (x y : lp (fun _ : ℕ => ℂ) 2)
    (hxy : ∀ m, L.generator γ₁ x m - z * x m = y m) :
    (γ₁ - |z.im|) * ‖x‖ ≤ ‖y‖ := by
  let Hx : lp (fun _ : ℕ => ℂ) 2 := y + z • x
  have hx : ∀ m, L.generator γ₁ x m = Hx m := by
    intro m
    change L.generator γ₁ x m = y m + z * x m
    linear_combination hxy m
  have hb := gap_mass_lower hω hM γ₁ x Hx hx
  have hnz : ‖z‖ = |z.im| := by
    have he : z = Complex.I * (z.im : ℂ) := by
      apply Complex.ext <;>
        simp [hzre, Complex.mul_re, Complex.mul_im]
    rw [he, norm_mul]
    simp
  have ht : ‖Hx‖ ≤ ‖y‖ + |z.im| * ‖x‖ := by
    calc
      ‖Hx‖ ≤ ‖y‖ + ‖z • x‖ := norm_add_le _ _
      _ = ‖y‖ + |z.im| * ‖x‖ := by
        rw [norm_smul, hnz]
  nlinarith only [hb, ht]

/-- A uniform inverse estimate, independent of existence of solutions. -/
private theorem gap_coercive
    (hω : 0 < L.omega) (hM : L.M = ⊤)
    (γ₁ : ℝ) (z : ℂ) (hz : z.re ≠ 0 ∨ |z.im| < γ₁) :
    ∃ c : ℝ, 0 < c ∧
      ∀ x y : lp (fun _ : ℕ => ℂ) 2,
        (∀ m, L.generator γ₁ x m - z * x m = y m) →
          ‖x‖ ≤ c * ‖y‖ := by
  by_cases hr : z.re = 0
  · have hi : |z.im| < γ₁ := hz.resolve_left (fun h => h hr)
    have hp : 0 < γ₁ - |z.im| := sub_pos.mpr hi
    refine ⟨(γ₁ - |z.im|)⁻¹, inv_pos.mpr hp, ?_⟩
    intro x y hxy
    have hb := gap_imag_coercivity hω hM γ₁ z hr x y hxy
    have hh := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hp.le)
    simpa [← mul_assoc, ne_of_gt hp] using hh
  · have hp : 0 < |z.re| := abs_pos.mpr hr
    refine ⟨|z.re|⁻¹, inv_pos.mpr hp, ?_⟩
    intro x y hxy
    have hb := gap_real_coercivity hω hM γ₁ z x y hxy
    have hh := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hp.le)
    simpa [← mul_assoc, ne_of_gt hp] using hh

private theorem gap_generator_add (γ₁ : ℝ)
    (ψ χ : ℕ → ℂ) (m : ℕ) :
    L.generator γ₁ (fun j => ψ j + χ j) m =
      L.generator γ₁ ψ m + L.generator γ₁ χ m := by
  simp only [generator, gap_stream_add]
  ring

private theorem gap_generator_mul (γ₁ : ℝ) (a : ℂ)
    (ψ : ℕ → ℂ) (m : ℕ) :
    L.generator γ₁ (fun j => a * ψ j) m =
      a * L.generator γ₁ ψ m := by
  simp only [generator, gap_stream_mul]
  ring

/-- The range of the maximal-domain operator `H - z`. -/
private def gap_range (L : Ladder) (γ₁ : ℝ) (z : ℂ) :
    Submodule ℂ (lp (fun _ : ℕ => ℂ) 2) where
  carrier := {y | ∃ x : lp (fun _ : ℕ => ℂ) 2,
    ∀ m, L.generator γ₁ x m - z * x m = y m}
  zero_mem' := by
    refine ⟨0, ?_⟩
    intro m
    change L.generator γ₁ (fun _ => 0) m - z * 0 = 0
    simp [generator, stream]
  add_mem' := by
    rintro y v ⟨x, hx⟩ ⟨w, hw⟩
    refine ⟨x + w, ?_⟩
    intro m
    change
      L.generator γ₁ (fun j => x j + w j) m -
        z * (x m + w m) = y m + v m
    rw [gap_generator_add]
    linear_combination hx m + hw m
  smul_mem' := by
    intro a y
    rintro ⟨x, hx⟩
    refine ⟨a • x, ?_⟩
    intro m
    change
      L.generator γ₁ (fun j => a * x j) m -
        z * (a * x m) = a * y m
    rw [gap_generator_mul]
    linear_combination a * (hx m)

/-- Coercivity makes the maximal-domain range closed. -/
private theorem gap_range_closed
    (hω : 0 < L.omega) (hM : L.M = ⊤)
    (γ₁ : ℝ) (z : ℂ) (hz : z.re ≠ 0 ∨ |z.im| < γ₁) :
    IsClosed (gap_range L γ₁ z : Set (lp (fun _ : ℕ => ℂ) 2)) := by
  classical
  obtain ⟨c, hcpos, hc⟩ := gap_coercive hω hM γ₁ z hz
  apply isSeqClosed_iff_isClosed.mp
  intro u y hu hy
  change ∀ n, ∃ x : lp (fun _ : ℕ => ℂ) 2,
    ∀ m, L.generator γ₁ x m - z * x m = u n m at hu
  choose x hx using hu
  have huC : CauchySeq u := hy.cauchySeq
  have hxC : CauchySeq x := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ :=
      Metric.cauchySeq_iff.mp huC (ε / c) (div_pos hε hcpos)
    refine ⟨N, ?_⟩
    intro i hi j hj
    have hd :
        ∀ m, L.generator γ₁ (x i - x j) m -
          z * (x i - x j) m = (u i - u j) m := by
      intro m
      change
        L.generator γ₁ (fun k => x i k - x j k) m -
          z * (x i m - x j m) = u i m - u j m
      rw [gap_generator_sub]
      linear_combination hx i m - hx j m
    have hb := hc (x i - x j) (u i - u j) hd
    have huij : ‖u i - u j‖ < ε / c := by
      simpa only [dist_eq_norm] using hN i hi j hj
    calc
      dist (x i) (x j) = ‖x i - x j‖ := dist_eq_norm _ _
      _ ≤ c * ‖u i - u j‖ := hb
      _ < c * (ε / c) := mul_lt_mul_of_pos_left huij hcpos
      _ = ε := by
        field_simp [ne_of_gt hcpos] <;> ring
  obtain ⟨xlim, hxlim⟩ := cauchySeq_tendsto_of_complete hxC
  have hev (m : ℕ) :
      Continuous (fun v : lp (fun _ : ℕ => ℂ) 2 => v m) :=
    (lp.lipschitzWith_one_eval (2 : ℝ≥0∞) m).continuous
  have hcoord (m : ℕ) :
      Continuous
        (fun v : lp (fun _ : ℕ => ℂ) 2 =>
          L.generator γ₁ v m - z * v m) := by
    simp only [generator, stream]
    exact
      (((continuous_const.mul (hev (m + 1))).sub
          (continuous_const.mul (hev (m - 1)))).add
        (continuous_const.mul (continuous_const.mul (hev m)))).sub
        (continuous_const.mul (hev m))
  change ∃ x : lp (fun _ : ℕ => ℂ) 2,
    ∀ m, L.generator γ₁ x m - z * x m = y m
  refine ⟨xlim, ?_⟩
  intro m
  have hleft :
      Tendsto
        (fun n => L.generator γ₁ (x n) m - z * x n m)
        atTop (𝓝 (L.generator γ₁ xlim m - z * xlim m)) :=
    ((hcoord m).tendsto xlim).comp hxlim
  have hright :
      Tendsto
        (fun n => L.generator γ₁ (x n) m - z * x n m)
        atTop (𝓝 (y m)) := by
    simpa only [hx, Function.comp_def] using
      ((hev m).tendsto y).comp hy
  exact tendsto_nhds_unique hleft hright

private theorem gap_single_apply (k j : ℕ) :
    (lp.single 2 k (1 : ℂ) : lp (fun _ : ℕ => ℂ) 2) j =
      if j = k then 1 else 0 := by
  split_ifs with h
  · subst j
    exact lp.single_apply_self 2 k 1
  · exact lp.single_apply_ne 2 k 1 h

/-- Streaming a coordinate vector has only its two adjacent coordinates. -/
private theorem gap_stream_single (k j : ℕ) :
    L.stream (lp.single 2 k (1 : ℂ) : lp (fun _ : ℕ => ℂ) 2) j =
      (L.link k : ℂ) *
          (lp.single 2 (k - 1) (1 : ℂ) : lp (fun _ : ℕ => ℂ) 2) j -
        (L.link (k + 1) : ℂ) *
          (lp.single 2 (k + 1) (1 : ℂ) : lp (fun _ : ℕ => ℂ) 2) j := by
  cases k with
  | zero =>
      cases j with
      | zero =>
          simp [stream, gap_link_zero, gap_single_apply]
      | succ j =>
          cases j with
          | zero =>
              simp [stream, gap_link_zero, gap_single_apply]
          | succ j =>
              simp [stream, gap_link_zero, gap_single_apply,
                Nat.succ_eq_add_one]
  | succ k =>
      simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
      by_cases hj : j = k
      · subst j
        have hprev : k - 1 ≠ k + 1 := by omega
        have hnext : k ≠ k + 1 + 1 := by omega
        simp [stream, gap_single_apply, hprev, hnext]
      · by_cases hj' : j = k + 1 + 1
        · subst j
          have hforward : k + 1 + 1 + 1 ≠ k + 1 := by omega
          have hback : k + 1 + 1 - 1 = k + 1 := by omega
          have hne : k + 1 + 1 ≠ k := by omega
          simp [stream, gap_single_apply, hforward, hback, hne]
        · have hforward : j + 1 ≠ k + 1 := by omega
          have hback : j - 1 ≠ k + 1 := by omega
          simp [stream, gap_single_apply, hforward, hback, hj, hj']

/-- Testing against the images of coordinate vectors gives the formal adjoint
equation. This is a finite-support calculation and needs no domain assumption
on `Hw`. -/
private theorem gap_range_orthogonal_equation
    (γ₁ : ℝ) (z : ℂ)
    (w : lp (fun _ : ℕ => ℂ) 2)
    (hw : w ∈ (gap_range L γ₁ z).orthogonal) :
    ∀ m, L.generator γ₁ w m + conj z * w m = 0 := by
  classical
  intro m
  let e : ℕ → lp (fun _ : ℕ => ℂ) 2 :=
    fun k => lp.single 2 k 1
  let v : lp (fun _ : ℕ => ℂ) 2 :=
    (L.link m : ℂ) • e (m - 1) -
      (L.link (m + 1) : ℂ) • e (m + 1) +
        (Complex.I * γ₁ * (-1) ^ m - z) • e m
  have hv : v ∈ gap_range L γ₁ z := by
    refine ⟨e m, ?_⟩
    intro j
    change
      L.generator γ₁
          (lp.single 2 m (1 : ℂ) : lp (fun _ : ℕ => ℂ) 2) j -
          z * (lp.single 2 m (1 : ℂ) : lp (fun _ : ℕ => ℂ) 2) j =
        (L.link m : ℂ) *
            (lp.single 2 (m - 1) (1 : ℂ) : lp (fun _ : ℕ => ℂ) 2) j -
          (L.link (m + 1) : ℂ) *
            (lp.single 2 (m + 1) (1 : ℂ) : lp (fun _ : ℕ => ℂ) 2) j +
            (Complex.I * γ₁ * (-1) ^ m - z) *
              (lp.single 2 m (1 : ℂ) : lp (fun _ : ℕ => ℂ) 2) j
    rw [generator, gap_stream_single]
    by_cases hj : j = m
    · subst j
      ring
    · simp only [gap_single_apply, if_neg hj]
      ring
  have hinner : inner ℂ v w = 0 := by
    first
    | exact hw v hv
    | have hh : inner ℂ w v = 0 := hw v hv
      have hc : inner ℂ v w = conj (inner ℂ w v) := by
        first
        | exact inner_conj_symm _ _
        | exact (inner_conj_symm _ _).symm
      rw [hc, hh, map_zero]
  simp only [v, e, inner_add_left, inner_sub_left, inner_smul_left,
    lp.inner_single_left, RCLike.inner_apply', map_sub, map_mul,
    map_pow, map_neg, map_one, Complex.conj_I, Complex.conj_ofReal,
    one_mul] at hinner
  simp only [generator, stream]
  linear_combination -hinner

/-- The formal adjoint equation and coercivity imply density of the range. -/
private theorem gap_range_dense
    (hω : 0 < L.omega) (hM : L.M = ⊤)
    (γ₁ : ℝ) (z : ℂ) (hz : z.re ≠ 0 ∨ |z.im| < γ₁) :
    (gap_range L γ₁ z).topologicalClosure = ⊤ := by
  apply Submodule.topologicalClosure_eq_top_iff.2
  apply le_antisymm ?_ bot_le
  intro w hw
  change w = 0
  have he := gap_range_orthogonal_equation γ₁ z w hw
  have hz' : (-conj z).re ≠ 0 ∨ |(-conj z).im| < γ₁ := by
    rcases hz with hr | hi
    · left
      simpa using hr
    · right
      simpa using hi
  obtain ⟨c, _hcpos, hc⟩ := gap_coercive hω hM γ₁ (-conj z) hz'
  have he' :
      ∀ m, L.generator γ₁ w m - (-conj z) * w m =
        (0 : lp (fun _ : ℕ => ℂ) 2) m := by
    intro m
    change L.generator γ₁ w m - (-conj z) * w m = 0
    simpa only [neg_mul, sub_neg_eq_add] using he m
  have hb := hc w 0 he'
  apply norm_eq_zero.mp
  exact le_antisymm (by simpa using hb) (norm_nonneg _)

/-- The remaining existence step: the maximal-domain range is all of `ℓ²`. -/
private theorem gap_surjective
    (hω : 0 < L.omega) (hM : L.M = ⊤)
    {γ₁ : ℝ} (hγ₁ : 0 ≤ γ₁)
    (z : ℂ) (hz : z.re ≠ 0 ∨ |z.im| < γ₁)
    (y : lp (fun _ : ℕ => ℂ) 2) :
    ∃ x : lp (fun _ : ℕ => ℂ) 2,
      ∀ m, L.generator γ₁ x m - z * x m = y m := by
  have hle :
      (gap_range L γ₁ z).topologicalClosure ≤ gap_range L γ₁ z :=
    (gap_range L γ₁ z).topologicalClosure_minimal
      le_rfl (gap_range_closed hω hM γ₁ z hz)
  have hy : y ∈ (gap_range L γ₁ z).topologicalClosure := by
    rw [gap_range_dense hω hM γ₁ z hz]
    trivial
  exact hle hy

private theorem gap_resolvent
    (hω : 0 < L.omega) (hM : L.M = ⊤)
    {γ₁ : ℝ} (hγ₁ : 0 ≤ γ₁)
    (z : ℂ) (hz : z.re ≠ 0 ∨ |z.im| < γ₁) :
    L.InResolvent γ₁ z := by
  obtain ⟨c, _hcpos, hc⟩ := gap_coercive hω hM γ₁ z hz
  refine ⟨c, ?_⟩
  intro y
  constructor
  · obtain ⟨x, hx⟩ := gap_surjective hω hM hγ₁ z hz y
    refine ⟨x, hx, ?_⟩
    intro x' hx'
    have hd :
        ∀ m, L.generator γ₁ (x' - x) m -
          z * (x' - x) m = (0 : lp (fun _ : ℕ => ℂ) 2) m := by
      intro m
      change
        L.generator γ₁ (fun j => x' j - x j) m -
          z * (x' m - x m) = 0
      rw [gap_generator_sub]
      linear_combination hx' m - hx m
    have hb := hc (x' - x) 0 hd
    have hd0 : x' - x = 0 := by
      apply norm_eq_zero.mp
      exact le_antisymm (by simpa using hb) (norm_nonneg _)
    exact sub_eq_zero.mp hd0
  · intro x hx
    exact hc x y hx

/-- **Theorem 3.3 (4), the spectral gap.** On its maximal domain in `ℓ²` the generator is skew-symmetric, and every `z` that is not on
the imaginary axis or has `|Im z| < γ₁` is in the resolvent set. So the spectrum lies in `{i t : |t| ≥ γ₁}`. -/
theorem spectral_gap (hω : 0 < L.omega) (hM : L.M = ⊤) {γ₁ : ℝ} (hγ₁ : 0 ≤ γ₁) :
    (∀ ψ χ : lp (fun _ : ℕ => ℂ) 2, Memℓp (L.generator γ₁ ψ) 2 → Memℓp (L.generator γ₁ χ) 2 →
      ∑' m, conj (L.generator γ₁ ψ m) * χ m = -∑' m, conj (ψ m) * L.generator γ₁ χ m) ∧
    ∀ z : ℂ, (z.re ≠ 0 ∨ |z.im| < γ₁) → L.InResolvent γ₁ z := by
  constructor
  · intro ψ χ hψ hχ
    exact gap_maximal_skew hω hM γ₁ ψ χ hψ hχ
  · intro z hz
    exact gap_resolvent hω hM hγ₁ z hz

/-- On a parity eigenspace, subtracting the corresponding endpoint leaves
exactly the streaming operator. -/
private theorem gap_generator_on_parity
    (γ₁ : ℝ) (a : ℂ) (ψ : ℕ → ℂ)
    (hp : ∀ m, (-1) ^ m * ψ m = a * ψ m) (m : ℕ) :
    L.generator γ₁ ψ m - (Complex.I * γ₁ * a) * ψ m =
      L.stream ψ m := by
  simp only [generator, hp m]
  ring

/-- Arbitrarily small relative residuals contradict the inverse estimate.
The constant in `InResolvent` need not be assumed positive. -/
private theorem gap_not_resolvent_of_quasimodes
    (γ₁ : ℝ) (z : ℂ)
    (hq : ∀ ε : ℝ, 0 < ε →
      ∃ x y : lp (fun _ : ℕ => ℂ) 2,
        x ≠ 0 ∧
        (∀ m, L.generator γ₁ x m - z * x m = y m) ∧
        ‖y‖ ≤ ε * ‖x‖) :
    ¬ L.InResolvent γ₁ z := by
  rintro ⟨c, hc⟩
  let ε : ℝ := (|c| + 1)⁻¹
  have hd : 0 < |c| + 1 := by
    positivity
  have hε : 0 < ε := inv_pos.mpr hd
  have hsmall : |c| * ε < 1 := by
    dsimp only [ε]
    rw [← div_eq_mul_inv]
    exact (div_lt_one hd).2 (by linarith)
  obtain ⟨x, y, hx, hxy, hy⟩ := hq ε hε
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hb : ‖x‖ ≤ c * ‖y‖ := (hc y).2 x hxy
  have hupper : ‖x‖ ≤ (|c| * ε) * ‖x‖ := by
    calc
      ‖x‖ ≤ c * ‖y‖ := hb
      _ ≤ |c| * ‖y‖ :=
        mul_le_mul_of_nonneg_right (le_abs_self c) (norm_nonneg y)
      _ ≤ |c| * (ε * ‖x‖) :=
        mul_le_mul_of_nonneg_left hy (abs_nonneg c)
      _ = (|c| * ε) * ‖x‖ := by ring
  have hstrict : (|c| * ε) * ‖x‖ < ‖x‖ := by
    simpa only [one_mul] using
      mul_lt_mul_of_pos_right hsmall hxpos
  exact (not_lt_of_ge hupper) hstrict

/-- Streaming has arbitrarily small relative residuals on either parity
eigenspace: the formal zero modes, cut off by a long tent, are such vectors
(PlasmaEchoes/Gap/Quasimode.lean). -/
private theorem gap_stream_parity_quasimode
    (hM : L.M = ⊤)
    (b : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ x y : lp (fun _ : ℕ => ℂ) 2,
      x ≠ 0 ∧
      (∀ m, (-1) ^ m * x m = (-1) ^ b * x m) ∧
      (∀ m, L.stream x m = y m) ∧
      ‖y‖ ≤ ε * ‖x‖ :=
  stream_parity_quasimode hM b ε hε

private theorem gap_parity_endpoint_not_resolvent
    (hM : L.M = ⊤)
    (γ₁ : ℝ) (b : ℕ) :
    ¬ L.InResolvent γ₁ (Complex.I * γ₁ * (-1) ^ b) := by
  apply gap_not_resolvent_of_quasimodes γ₁
    (Complex.I * γ₁ * (-1) ^ b)
  intro ε hε
  obtain ⟨x, y, hx, hp, hs, hy⟩ :=
    gap_stream_parity_quasimode hM b ε hε
  refine ⟨x, y, hx, ?_, hy⟩
  intro m
  rw [gap_generator_on_parity γ₁ ((-1 : ℂ) ^ b) x hp m]
  exact hs m

/-- The gap is exact: `± i γ₁` belong to the spectrum. -/
theorem spectral_gap_sharp (hω : 0 < L.omega) (hM : L.M = ⊤) {γ₁ : ℝ} (hγ₁ : 0 ≤ γ₁) (z : ℂ) (hz : z = Complex.I * γ₁ ∨ z = -(Complex.I * γ₁)) :
    ¬ L.InResolvent γ₁ z := by
  rcases hz with rfl | rfl
  · simpa only [pow_zero, mul_one] using
      gap_parity_endpoint_not_resolvent hM γ₁ 0
  · simpa only [pow_one, mul_neg_one] using
      gap_parity_endpoint_not_resolvent hM γ₁ 1

end Ladder

end PlasmaEchoes
