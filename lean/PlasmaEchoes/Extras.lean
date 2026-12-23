-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEchoes.AllShells
public import PlasmaEchoes.Dirac
public import PlasmaEchoes.Extras.NoDrainage
public import PlasmaEchoes.Extras.Frozen
public import PlasmaEchoes.Extras.Envelope

@[expose] public section

/-!
# Theorem 3.3: existence without drainage, the frozen eddy on truncations, and the tail envelope
-/

namespace PlasmaEchoes

open Filter Set
open scoped Topology ComplexConjugate ComplexOrder

namespace Ladder

variable {L : Ladder}

/-- On all shells the white-noise equation has exactly one square-summable solution, also without drainage. It is a real covariance
matrix. -/
theorem kraichnan_all_shells (hL : L.Admissible) (hM : L.M = ⊤) {D : ℝ} (hD : 0 ≤ D) :
    ∃ C, L.IsCovariance C ∧ L.Kraichnan D C ∧ (∀ m n, conj (C m n) = C m n) ∧
      ∀ C', L.Kraichnan D C' → (Summable fun x : ℕ × ℕ => ‖C' x.1 x.2‖ ^ 2) → C' = C := by
  obtain ⟨C, hC, hK, hr⟩ : ∃ C, L.IsCovariance C ∧ L.Kraichnan D C ∧ ∀ m n, conj (C m n) = C m n := by
    rcases hL.gamma_nonneg.eq_or_lt with hγ | hγ
    · exact NoDrainage.exists_covariance hL hM hγ.symm hD
    · exact AllShells.exists_covariance hL hM hγ hD
  exact ⟨C, hC, hK, hr, fun C' hK' hs => NoDrainage.kraichnan_unique hL hD hs hC.summable_norm_sq hK' hK⟩

/-- On a finite truncation the closed system has exactly one solution with a Hermitian covariance, for every correlation time in
`(0, ∞]` (`r = 0` is the frozen eddy). -/
theorem shapiroLoginov_truncated (hL : L.Admissible) (hM : L.M ≠ ⊤) {γ₁ r ωp : ℝ} (hr : 0 ≤ r) :
    ∃! X : (ℕ → ℕ → ℂ) × (ℕ → ℕ → ℂ), L.Inside X.1 ∧ L.Inside X.2 ∧ (∀ m n, X.1 n m = conj (X.1 m n)) ∧
      L.ShapiroLoginov γ₁ r ωp X.1 X.2 := by
  exact Frozen.existsUnique hL hM hr

/-- **Theorem 3.3 (3c), the tail contraction,** uniform in the collision frequency and the truncation: the tails
`T_m = ∑_{n ≥ m} C_nn` satisfy `(1 + 2 γ / (ω₀ √m)) T_{m+1} ≤ T_{m-1}`. -/
theorem tail_contraction (hL : L.Admissible) {D : ℝ} {C : ℕ → ℕ → ℂ} (hC : L.IsCovariance C) (hK : L.Kraichnan D C) {m : ℕ} (hm : 1 ≤ m) :
    (1 + 2 * L.gamma / (L.omega * √(m : ℝ))) * ∑' j, (C (m + 1 + j) (m + 1 + j)).re ≤ ∑' j, (C (m - 1 + j) (m - 1 + j)).re := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.1 hm)
  exact Envelope.contraction hL hC hK m

/-- **Theorem 3.3 (3c), the stretched-exponential envelope.** The constants depend on `ω₀` and `γ` only. -/
theorem tail_envelope {ω₀ γ : ℝ} (hω : 0 < ω₀) (hγ : 0 < γ) : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ ∀ (L : Ladder), L.Admissible → L.omega = ω₀ → L.gamma = γ →
    ∀ (D : ℝ) (C : ℕ → ℕ → ℂ), L.IsCovariance C → L.Kraichnan D C → ∀ m : ℕ,
      (C m m).re ≤ L.Q / γ * Real.exp (-c₁ * √(m : ℝ) + c₂) := by
  refine ⟨Envelope.rate ω₀ γ, Envelope.rate ω₀ γ, Envelope.rate_pos hω hγ, ?_⟩
  rintro L hL rfl rfl D C hC hK m
  exact (Envelope.diag_le_tail hC m).trans (Envelope.tail_le_exp hL hγ hC hK m)

end Ladder

end PlasmaEchoes
