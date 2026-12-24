-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEchoes.Defs
public import PlasmaEchoes.Skew

@[expose] public section

/-!
# The linear 1D Landau hierarchy has at most one stationary covariance of finite energy
-/

namespace PlasmaEchoes

open Filter Set
open scoped Topology ComplexConjugate

namespace Plasma

variable {P : Plasma}

private lemma landau_nuM_nonneg {ν : ℝ} (hν : 0 ≤ ν) (m : ℕ) :
    0 ≤ P.nuM ν m := by
  unfold nuM
  split_ifs
  · exact le_rfl
  · exact mul_nonneg hν (pow_nonneg (Nat.cast_nonneg m) P.p)

private lemma landau_nuM_pos {ν : ℝ} (hν : 0 < ν) {m : ℕ}
    (hm : P.conserved ≤ m) : 0 < P.nuM ν m := by
  have hc : 0 < P.conserved := by
    rcases P.conserved_eq with hc | hc <;> omega
  have hmpos : (0 : ℝ) < (m : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le hc hm)
  rw [nuM, if_neg (not_lt_of_ge hm)]
  exact mul_pos hν (pow_pos hmpos P.p)

private lemma landau_sub_covariance {ν κ : ℝ} {q C C' : ℕ → ℕ → ℂ}
    (h : P.LandauCovariance ν κ q C)
    (h' : P.LandauCovariance ν κ q C') :
    P.LandauCovariance ν κ (fun _ _ => 0) (fun m n => C m n - C' m n) := by
  intro m n
  have hmn := h m n
  have hmn' := h' m n
  dsimp only at hmn hmn' ⊢
  linear_combination hmn - hmn'

private lemma landau_sub_summable {C C' : ℕ → ℕ → ℂ}
    (hC : Summable fun x : ℕ × ℕ => ‖C x.1 x.2‖ ^ 2)
    (hC' : Summable fun x : ℕ × ℕ => ‖C' x.1 x.2‖ ^ 2) :
    Summable fun x : ℕ × ℕ => ‖C x.1 x.2 - C' x.1 x.2‖ ^ 2 := by
  refine Summable.of_nonneg_of_le (fun x => sq_nonneg _) ?_
    ((hC.add hC').add (hC.add hC'))
  intro x
  let a : ℝ := ‖C x.1 x.2‖
  let b : ℝ := ‖C' x.1 x.2‖
  let d : ℝ := ‖C x.1 x.2 - C' x.1 x.2‖
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have hd : 0 ≤ d := norm_nonneg _
  have hle : d ≤ a + b := norm_sub_le _ _
  have hprod : 0 ≤ (a + b - d) * (a + b + d) :=
    mul_nonneg (sub_nonneg.mpr hle) (add_nonneg (add_nonneg ha hb) hd)
  change d ^ 2 ≤ (a ^ 2 + b ^ 2) + (a ^ 2 + b ^ 2)
  nlinarith [sq_nonneg (a - b)]

private lemma landau_re_damping (z : ℂ) (r : ℝ) :
    (conj z * ((r : ℂ) * z)).re = r * (z.re ^ 2 + z.im ^ 2) := by
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- The energy argument works for any nonnegative diagonal damping. -/
private lemma landau_stream_density {L : Ladder} (hω : 0 ≤ L.omega)
    {a : ℕ → ℝ} (ha : ∀ m, 0 ≤ a m) {X : ℕ → ℕ → ℂ}
    (hX : Ladder.SqSummable X)
    (heq : ∀ m n,
      L.stream (fun j => X j n) m + L.stream (fun j => X m j) n
        + (a m + a n : ℝ) * X m n = 0)
    (m n : ℕ) :
    (a m + a n) * ((X m n).re ^ 2 + (X m n).im ^ 2) = 0 := by
  have hp (j k : ℕ) :
      (conj (X j k) *
        (L.stream (fun i => X i k) j + L.stream (fun i => X j i) k)).re =
        -((a j + a k) * ((X j k).re ^ 2 + (X j k).im ^ 2)) := by
    have hh := congrArg (fun z : ℂ => (conj (X j k) * z).re) (heq j k)
    have hh' :
        (conj (X j k) *
          (L.stream (fun i => X i k) j + L.stream (fun i => X j i) k)).re
          + (a j + a k) * ((X j k).re ^ 2 + (X j k).im ^ 2) = 0 := by
      simpa only [mul_add, Complex.add_re, landau_re_damping,
        mul_zero, Complex.zero_re] using hh
    linarith
  rcases Ladder.edge_facts hX with ⟨ht, ht0, _⟩
  refine Ladder.density_eq_zero (L := L) hω
    (F := fun j k => (a j + a k) * ((X j k).re ^ 2 + (X j k).im ^ 2))
    ?_ ht0 ht ?_ m n
  · intro j k
    exact mul_nonneg (add_nonneg (ha j) (ha k))
      (add_nonneg (sq_nonneg _) (sq_nonneg _))
  · intro N
    have hs :
        (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
          conj (X j k) *
            (L.stream (fun i => X i k) j + L.stream (fun i => X j i) k)).re =
          -(∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
            (a j + a k) * ((X j k).re ^ 2 + (X j k).im ^ 2)) := by
      let reHom : ℂ →+ ℝ :=
        { toFun := Complex.re
          map_zero' := rfl
          map_add' := by
            intro z w
            rfl }
      change reHom
        (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
          conj (X j k) *
            (L.stream (fun i => X i k) j + L.stream (fun i => X j i) k)) = _
      simp only [map_sum]
      change
        (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
          (conj (X j k) *
            (L.stream (fun i => X i k) j + L.stream (fun i => X j i) k)).re) = _
      simp only [hp, Finset.sum_neg_distrib]
    have hb := Ladder.bulk_le (L := L) hω hX N
    rw [hs, abs_neg] at hb
    exact (le_abs_self _).trans hb

private lemma landau_stream_supported {ν : ℝ} (hν : 0 < ν)
    {L : Ladder} (hω : 0 ≤ L.omega) {X : ℕ → ℕ → ℂ}
    (hX : Ladder.SqSummable X)
    (heq : ∀ m n,
      L.stream (fun j => X j n) m + L.stream (fun j => X m j) n
        + (P.nuM ν m + P.nuM ν n : ℝ) * X m n = 0)
    (m n : ℕ) (hout : P.conserved ≤ m ∨ P.conserved ≤ n) :
    X m n = 0 := by
  have hpos : 0 < P.nuM ν m + P.nuM ν n := by
    rcases hout with hm | hn
    · exact add_pos_of_pos_of_nonneg (landau_nuM_pos hν hm)
        (landau_nuM_nonneg hν.le n)
    · exact add_pos_of_nonneg_of_pos (landau_nuM_nonneg hν.le m)
        (landau_nuM_pos hν hn)
  have hd := landau_stream_density hω
    (fun k => landau_nuM_nonneg (P := P) hν.le k) hX heq m n
  have hs : (X m n).re ^ 2 + (X m n).im ^ 2 = 0 :=
    (mul_eq_zero.mp hd).resolve_left (ne_of_gt hpos)
  apply Complex.ext <;> simp only [Complex.zero_re, Complex.zero_im] <;>
    nlinarith [sq_nonneg (X m n).re, sq_nonneg (X m n).im]

/-- Four equations eliminate a matrix supported on the first two shells. -/
private lemma landau_finite_kernel {L : Ladder} {a : ℕ → ℝ}
    {X : ℕ → ℕ → ℂ} (h1 : L.link 1 ≠ 0) (h2 : L.link 2 ≠ 0)
    (hsupport : ∀ m n, 2 ≤ m ∨ 2 ≤ n → X m n = 0)
    (heq : ∀ m n,
      L.stream (fun j => X j n) m + L.stream (fun j => X m j) n
        + (a m + a n : ℝ) * X m n = 0) :
    ∀ m n, X m n = 0 := by
  have h02 : X 0 2 = 0 := hsupport 0 2 (by omega)
  have h03 : X 0 3 = 0 := hsupport 0 3 (by omega)
  have h12 : X 1 2 = 0 := hsupport 1 2 (by omega)
  have h13 : X 1 3 = 0 := hsupport 1 3 (by omega)
  have h20 : X 2 0 = 0 := hsupport 2 0 (by omega)
  have h21 : X 2 1 = 0 := hsupport 2 1 (by omega)
  have h22 : X 2 2 = 0 := hsupport 2 2 (by omega)
  have h30 : X 3 0 = 0 := hsupport 3 0 (by omega)
  have hc1 : (L.link 1 : ℂ) ≠ 0 := by
    exact_mod_cast h1
  have hc2 : (L.link 2 : ℂ) ≠ 0 := by
    exact_mod_cast h2
  have h01 : X 0 1 = 0 := by
    have hp : (L.link 2 : ℂ) * X 0 1 = 0 := by
      simpa [Ladder.stream, h12, h02, h03] using heq 0 2
    exact (mul_eq_zero.mp hp).resolve_left hc2
  have h10 : X 1 0 = 0 := by
    have hp : (L.link 2 : ℂ) * X 1 0 = 0 := by
      simpa [Ladder.stream, h30, h21, h20] using heq 2 0
    exact (mul_eq_zero.mp hp).resolve_left hc2
  have h11 : X 1 1 = 0 := by
    have hp : (L.link 2 : ℂ) * X 1 1 = 0 := by
      simpa [Ladder.stream, h22, h02, h13, h12] using heq 1 2
    exact (mul_eq_zero.mp hp).resolve_left hc2
  have h00 : X 0 0 = 0 := by
    have hp : (L.link 1 : ℂ) * X 0 0 = 0 := by
      simpa [Ladder.stream, h11, h01, h02] using heq 0 1
    exact (mul_eq_zero.mp hp).resolve_left hc1
  intro m n
  by_cases hm : 2 ≤ m
  · exact hsupport m n (Or.inl hm)
  by_cases hn : 2 ≤ n
  · exact hsupport m n (Or.inr hn)
  have hm' : m = 0 ∨ m = 1 := by omega
  have hn' : n = 0 ∨ n = 1 := by omega
  rcases hm' with rfl | rfl <;> rcases hn' with rfl | rfl <;> assumption

private noncomputable def landauLadder (P : Plasma) (κ : ℝ) : Ladder where
  omega := |κ| * P.vth
  gamma := 0
  nu := 0
  p := P.p
  Q := 0
  M := ⊤

private lemma landau_link (P : Plasma) (κ : ℝ) (m : ℕ) :
    (landauLadder P κ).link m = |κ| * P.vth * √(m : ℝ) := by
  simp [landauLadder, Ladder.link]

private noncomputable def landauPhase (κ : ℝ) : ℂ :=
  if 0 < κ then Complex.I else -Complex.I

private noncomputable def landauRotate (κ : ℝ) (D : ℕ → ℕ → ℂ)
    (m n : ℕ) : ℂ :=
  landauPhase κ ^ m * conj (landauPhase κ ^ n) * D m n

private lemma landau_rotate_norm (κ : ℝ) (D : ℕ → ℕ → ℂ) (m n : ℕ) :
    ‖landauRotate κ D m n‖ = ‖D m n‖ := by
  unfold landauRotate landauPhase
  split_ifs <;> simp [norm_mul, norm_pow]

private lemma landau_rotate_eq_zero (κ : ℝ) (D : ℕ → ℕ → ℂ) (m n : ℕ)
    (h : landauRotate κ D m n = 0) : D m n = 0 := by
  apply norm_eq_zero.mp
  have hn := congrArg (fun z : ℂ => ‖z‖) h
  simpa only [landau_rotate_norm, norm_zero] using hn

/-- Rotate the homogeneous covariance equation. -/
private lemma landau_rotated_equation {ν κ : ℝ} (hκ : κ ≠ 0)
    {D : ℕ → ℕ → ℂ}
    (hD : P.LandauCovariance ν κ (fun _ _ => 0) D) (m n : ℕ) :
    (landauLadder P κ).stream (fun j => landauRotate κ D j n) m
      + (landauLadder P κ).stream (fun j => landauRotate κ D m j) n
      + (P.nuM ν m + P.nuM ν n : ℝ) * landauRotate κ D m n = 0 := by
  have heq := hD m n
  dsimp only at heq
  have hmul := congrArg
    (fun z : ℂ => landauPhase κ ^ m * conj (landauPhase κ ^ n) * z) heq
  simp only [mul_zero] at hmul
  convert hmul using 1
  rcases lt_or_gt_of_ne hκ with hneg | hpos
  · have hnot : ¬ 0 < κ := not_lt.mpr hneg.le
    cases m <;> cases n <;>
      simp only [Ladder.stream, landau_link, landauRotate, landauPhase,
        if_neg hnot, abs_of_neg hneg, Nat.succ_eq_add_one,
        Nat.add_sub_cancel, Nat.zero_sub, pow_zero, pow_succ, map_mul] <;>
      push_cast <;>
      apply Complex.ext <;>
      simp only [Complex.add_re, Complex.add_im, Complex.sub_re,
        Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.neg_re, Complex.neg_im, Complex.conj_re,
        Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
        Complex.zero_re, Complex.zero_im, Nat.cast_zero, Real.sqrt_zero,
        zero_mul, mul_zero, zero_add, add_zero, sub_zero, zero_sub,
        one_mul, mul_one, neg_zero, neg_neg] <;>
      ring
  · cases m <;> cases n <;>
      simp only [Ladder.stream, landau_link, landauRotate, landauPhase,
        if_pos hpos, abs_of_pos hpos, Nat.succ_eq_add_one,
        Nat.add_sub_cancel, Nat.zero_sub, pow_zero, pow_succ, map_mul] <;>
      push_cast <;>
      apply Complex.ext <;>
      simp only [Complex.add_re, Complex.add_im, Complex.sub_re,
        Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.neg_re, Complex.neg_im, Complex.conj_re,
        Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
        Complex.zero_re, Complex.zero_im, Nat.cast_zero, Real.sqrt_zero,
        zero_mul, mul_zero, zero_add, add_zero, sub_zero, zero_sub,
        one_mul, mul_one, neg_zero, neg_neg] <;>
      ring

/-- **Theorem 3.2 (3), uniqueness.** For `κ ≠ 0` and `ν > 0` the covariance equation of the linear 1D hierarchy has at most one
square-summable solution. -/
theorem landau_unique {ν κ : ℝ} (hν : 0 < ν) (hκ : κ ≠ 0) {q C C' : ℕ → ℕ → ℂ} (h : P.LandauCovariance ν κ q C)
    (h' : P.LandauCovariance ν κ q C') (hC : Summable fun x : ℕ × ℕ => ‖C x.1 x.2‖ ^ 2)
    (hC' : Summable fun x : ℕ × ℕ => ‖C' x.1 x.2‖ ^ 2) : C = C' := by
  let D : ℕ → ℕ → ℂ := fun m n => C m n - C' m n
  let L : Ladder := landauLadder P κ
  let X : ℕ → ℕ → ℂ := landauRotate κ D
  have hD : P.LandauCovariance ν κ (fun _ _ => 0) D :=
    landau_sub_covariance h h'
  have hDs : Summable fun x : ℕ × ℕ => ‖D x.1 x.2‖ ^ 2 :=
    landau_sub_summable hC hC'
  have hXs : Ladder.SqSummable X := by
    change Summable fun x : ℕ × ℕ => ‖landauRotate κ D x.1 x.2‖ ^ 2
    simpa only [landau_rotate_norm] using hDs
  have hrot (m n : ℕ) :
      L.stream (fun j => X j n) m + L.stream (fun j => X m j) n
        + (P.nuM ν m + P.nuM ν n : ℝ) * X m n = 0 :=
    landau_rotated_equation hκ hD m n
  have hbase : 0 < |κ| * P.vth :=
    mul_pos (abs_pos.mpr hκ) P.vth_pos
  have hω : 0 ≤ L.omega := hbase.le
  have hlink1 : L.link 1 ≠ 0 := by
    apply ne_of_gt
    change 0 < (landauLadder P κ).link 1
    rw [landau_link]
    exact mul_pos hbase (Real.sqrt_pos.2 (by norm_num))
  have hlink2 : L.link 2 ≠ 0 := by
    apply ne_of_gt
    change 0 < (landauLadder P κ).link 2
    rw [landau_link]
    exact mul_pos hbase (Real.sqrt_pos.2 (by norm_num))
  have hcons : P.conserved ≤ 2 := by
    rcases P.conserved_eq with hc | hc <;> omega
  have hsupport : ∀ m n, 2 ≤ m ∨ 2 ≤ n → X m n = 0 := by
    intro m n hout
    apply landau_stream_supported hν hω hXs hrot m n
    rcases hout with hm | hn
    · exact Or.inl (hcons.trans hm)
    · exact Or.inr (hcons.trans hn)
  have hzero : ∀ m n, X m n = 0 :=
    landau_finite_kernel hlink1 hlink2 hsupport hrot
  funext m n
  apply sub_eq_zero.mp
  have hz : D m n = 0 :=
    landau_rotate_eq_zero κ D m n (hzero m n)
  exact hz

end Plasma

end PlasmaEchoes
