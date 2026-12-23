-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEchoes.AllShells.Energy
public import PlasmaEchoes.AllShells.Moments
public import PlasmaEchoes.AllShells.Existence

@[expose] public section

/-!
# Theorem 3.3 (3): the covariance on all shells
-/

namespace PlasmaEchoes

open Filter Set MeasureTheory Asymptotics
open scoped Topology ComplexConjugate ComplexOrder

namespace Ladder

variable {L : Ladder}

/-- With all shells and drainage the white-noise equation has exactly one square-summable solution. It is a real covariance matrix. -/
theorem kraichnan_infinite (hL : L.Admissible) (hM : L.M = ⊤) (hγ : 0 < L.gamma) {D : ℝ} (hD : 0 ≤ D) :
    ∃ C, L.IsCovariance C ∧ L.Kraichnan D C ∧ (∀ m n, conj (C m n) = C m n) ∧
      ∀ C', L.Kraichnan D C' → (Summable fun x : ℕ × ℕ => ‖C' x.1 x.2‖ ^ 2) → C' = C := by
  obtain ⟨C, hC, hK, hr⟩ := AllShells.exists_covariance hL hM hγ hD
  exact ⟨C, hC, hK, hr, fun C' hK' hs =>
    AllShells.kraichnan_unique hL.omega_pos.le hγ hL.nu_nonneg hD hs hC.summable_norm_sq hK' hK⟩

/-- **Theorem 3.3 (3), no drainage.** At `γ_⊥ = 0` and `ν > 0` all injected power becomes collisional heat. -/
theorem collisionalFraction_eq_one (hL : L.Admissible) (hγ : L.gamma = 0) {D : ℝ} (hD : 0 ≤ D) {C : ℕ → ℕ → ℂ}
    (hC : L.IsCovariance C) (hK : L.Kraichnan D C) : L.collisionalFraction C = 1 := by
  have h := AllShells.hasSum_damping hL.omega_pos.le hL.gamma_nonneg hL.nu_nonneg hC hK
  simp only [damping, hγ, zero_add] at h
  rw [collisionalFraction, h.tsum_eq, div_self hL.Q_pos.ne']

end Ladder

end PlasmaEchoes
