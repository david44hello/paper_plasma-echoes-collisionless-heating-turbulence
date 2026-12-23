-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEchoes.AllShells

@[expose] public section

/-!
# The covariance depends continuously on the collision frequency

The difference of the covariance at `ν` and at `0` solves the equation at `0` with the residual `-ν (m^p + n^p) C_mn`. The uniform tail
moments bound the residual, and the energy estimate bounds the difference: `(2 γ_⊥)² |C^(ν)_mn - C^(0)_mn|² ≤ 4 ν² K_{2p} K_0`.
-/

namespace PlasmaEchoes

open Filter Set
open scoped Topology ComplexConjugate ComplexOrder

namespace Ladder

variable {L : Ladder} {C : ℕ → ℕ → ℂ}

open AllShells

/-- The matrix `(m^p + n^p) C_mn` is square-summable, with a bound that depends on `ω₀`, `γ_⊥`, `Q₀` and `p` only. -/
theorem weighted_norm_sq (hω : 0 ≤ L.omega) (hγ : 0 < L.gamma) (hν : 0 ≤ L.nu) (hC : L.IsCovariance C) {D : ℝ}
    (hK : L.Kraichnan D C) (p : ℕ) :
    (Summable fun x : ℕ × ℕ => ((x.1 : ℝ) ^ p + (x.2 : ℝ) ^ p) ^ 2 * ‖C x.1 x.2‖ ^ 2) ∧
      ∑' x : ℕ × ℕ, ((x.1 : ℝ) ^ p + (x.2 : ℝ) ^ p) ^ 2 * ‖C x.1 x.2‖ ^ 2 ≤
        4 * (momentBound L.omega L.gamma L.Q (2 * p) * momentBound L.omega L.gamma L.Q 0) := by
  obtain ⟨ha, hA⟩ := tail_moment hω hγ hν hC hK (2 * p)
  obtain ⟨hb, hB⟩ := tail_moment hω hγ hν hC hK 0
  have hc := hC.diag_nonneg
  have ha0 : ∀ m : ℕ, 0 ≤ (m : ℝ) ^ (2 * p) * (C m m).re := fun m => mul_nonneg (by positivity) (hc m)
  have hb0 : ∀ m : ℕ, 0 ≤ (m : ℝ) ^ 0 * (C m m).re := fun m => mul_nonneg (by positivity) (hc m)
  have hab := ha.mul_of_nonneg hb ha0 hb0
  have hba := hb.mul_of_nonneg ha hb0 ha0
  have hs := (hab.mul_left 2).add (hba.mul_left 2)
  have hle : ∀ x : ℕ × ℕ, ((x.1 : ℝ) ^ p + (x.2 : ℝ) ^ p) ^ 2 * ‖C x.1 x.2‖ ^ 2 ≤
      2 * (((x.1 : ℝ) ^ (2 * p) * (C x.1 x.1).re) * ((x.2 : ℝ) ^ 0 * (C x.2 x.2).re)) +
        2 * (((x.1 : ℝ) ^ 0 * (C x.1 x.1).re) * ((x.2 : ℝ) ^ (2 * p) * (C x.2 x.2).re)) := by
    intro x
    have h1 := hC.norm_sq_le x.1 x.2
    have h2 : ((x.1 : ℝ) ^ p + (x.2 : ℝ) ^ p) ^ 2 ≤ 2 * ((x.1 : ℝ) ^ (2 * p) + (x.2 : ℝ) ^ (2 * p)) := by
      rw [mul_comm 2 p, pow_mul, pow_mul]
      nlinarith [sq_nonneg ((x.1 : ℝ) ^ p - (x.2 : ℝ) ^ p)]
    calc _ ≤ 2 * ((x.1 : ℝ) ^ (2 * p) + (x.2 : ℝ) ^ (2 * p)) * ((C x.1 x.1).re * (C x.2 x.2).re) :=
          mul_le_mul h2 h1 (by positivity) (by positivity)
      _ = _ := by ring
  have hsum := Summable.of_nonneg_of_le (fun x => by positivity) hle hs
  refine ⟨hsum, (hsum.tsum_le_tsum hle hs).trans ?_⟩
  rw [(hab.mul_left 2).tsum_add (hba.mul_left 2), tsum_mul_left, tsum_mul_left, ← ha.tsum_mul_tsum hb hab, ← hb.tsum_mul_tsum ha hba]
  have hp := mul_le_mul hA hB (tsum_nonneg hb0) ((tsum_nonneg ha0).trans hA)
  linarith

/-- **Continuity in `ν`.** A covariance solution at `ν` and one at `0` differ in every entry by at most a constant times `ν`. -/
theorem collisionless_difference (hω : 0 ≤ L.omega) (hγ : 0 < L.gamma) (hν : 0 ≤ L.nu) (hC : L.IsCovariance C) {D : ℝ} (hD : 0 ≤ D)
    (hK : L.Kraichnan D C) {Z : ℕ → ℕ → ℂ} (hZ : ({L with nu := 0} : Ladder).IsCovariance Z)
    (hKZ : ({L with nu := 0} : Ladder).Kraichnan D Z) (m n : ℕ) :
    (2 * L.gamma) ^ 2 * ‖C m n - Z m n‖ ^ 2 ≤
      L.nu ^ 2 * (4 * (momentBound L.omega L.gamma L.Q (2 * L.p) * momentBound L.omega L.gamma L.Q 0)) := by
  obtain ⟨hw, hW⟩ := weighted_norm_sq hω hγ hν hC hK L.p
  have hs : Summable fun x : ℕ × ℕ => ‖C x.1 x.2 - Z x.1 x.2‖ ^ 2 := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun x => ?_)
      ((hC.summable_norm_sq.mul_left 2).add (hZ.summable_norm_sq.mul_left 2))
    have h1 := norm_sub_le (C x.1 x.2) (Z x.1 x.2)
    have h2 := norm_nonneg (C x.1 x.2 - Z x.1 x.2)
    nlinarith [sq_nonneg (‖C x.1 x.2‖ - ‖Z x.1 x.2‖)]
  have hR : ∀ x : ℕ × ℕ, ‖-((L.nu * ((x.1 : ℝ) ^ L.p + (x.2 : ℝ) ^ L.p) : ℝ) : ℂ) * C x.1 x.2‖ ^ 2 =
      L.nu ^ 2 * (((x.1 : ℝ) ^ L.p + (x.2 : ℝ) ^ L.p) ^ 2 * ‖C x.1 x.2‖ ^ 2) := by
    intro x
    rw [norm_mul, norm_neg, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  have h := energy_estimate (L := {L with nu := 0}) (X := fun i j => C i j - Z i j)
    (R := fun i j => -((L.nu * ((i : ℝ) ^ L.p + (j : ℝ) ^ L.p) : ℝ) : ℂ) * C i j) hω hγ le_rfl hD hs
    (by simpa only [hR] using hw.mul_left (L.nu ^ 2)) (fun i j => by
      have h1 := hK i j
      have h2 := hKZ i j
      have h3 : L.lyapunov C i j = ({L with nu := 0} : Ladder).lyapunov C i j +
          ((L.nu * ((i : ℝ) ^ L.p + (j : ℝ) ^ L.p) : ℝ) : ℂ) * C i j := by
        simp only [lyapunov, stream, link, damping]
        push_cast
        ring
      have h4 : L.source i j = ({L with nu := 0} : Ladder).source i j := rfl
      rw [h3, h4] at h1
      rw [lyapunov_sub]
      linear_combination h1 - h2)
  simp only [hR, tsum_mul_left] at h
  have h5 : ‖C m n - Z m n‖ ^ 2 ≤ ∑' x : ℕ × ℕ, ‖C x.1 x.2 - Z x.1 x.2‖ ^ 2 :=
    hs.le_tsum (m, n) fun _ _ => by positivity
  calc _ ≤ (2 * L.gamma) ^ 2 * ∑' x : ℕ × ℕ, ‖C x.1 x.2 - Z x.1 x.2‖ ^ 2 := by gcongr
    _ ≤ _ := h
    _ ≤ _ := by gcongr

end Ladder

end PlasmaEchoes
