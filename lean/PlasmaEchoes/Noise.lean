-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEchoes.Defs
public import PlasmaEchoes.Balance
public import PlasmaEchoes.Noise.Identity

@[expose] public section

/-!
# The covariance of one mode under a random force

The noise is additive. Shift each process by the noise that is still to come: `X(t) = g_m(t) + (W_m(1) - W_m(t))`. These processes are
integrals in time, so the ordinary product rule holds, and the future noise is independent of the past.
-/

namespace PlasmaEchoes

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology ComplexConjugate

namespace Plasma

namespace Stationary

variable {P : Plasma} {ν : ℝ} (S : P.Stationary ν)

/-- `N_k[φ, g_m] g*_{n,k}` as a function of time and realization -/
noncomputable def pairWork (m n : ℕ) (k : Mode) (z : ℝ × S.Ω) : ℂ :=
  P.advection (S.φ z.1 z.2) (S.g z.1 z.2 m) k * conj (S.g z.1 z.2 n k)

/-- the average of `f_{m,k} g*_{n,k}` over one unit of time -/
noncomputable def forceWork (m n : ℕ) (k : Mode) : ℂ := ∫ z, S.f z.1 z.2 m k * conj (S.g z.1 z.2 n k) ∂S.rho

/-- **The covariance balance of one mode**, from the hierarchy with a function force and white noise. -/
theorem mode_covariance {Q : ℕ → ℕ → Mode → ℂ} (F : S.Forcing Q) (m n : ℕ) (k : Mode) :
    Integrable (S.pairWork m n k) S.rho ∧
    (∫ z, S.pairWork m n k z ∂S.rho) + conj (∫ z, S.pairWork n m k z ∂S.rho)
      + Complex.I * (P.kpar k * P.vth : ℝ) * ((√(m + 1 : ℝ) : ℝ) * S.cov (m + 1) n k + (√(m : ℝ) : ℝ) * S.cov (m - 1) n k)
      - Complex.I * (P.kpar k * P.vth : ℝ) * ((√(n + 1 : ℝ) : ℝ) * S.cov m (n + 1) k + (√(n : ℝ) : ℝ) * S.cov m (n - 1) k)
      + (P.nuM ν m + P.nuM ν n + 2 * (P.muPerp * P.kperpSq k ^ P.q) : ℝ) * S.cov m n k
      + Complex.I * (P.kpar k * P.vth * P.tauAt k : ℝ) * ((if m = 1 then S.cov 0 n k else 0) - if n = 1 then S.cov m 0 k else 0)
      = S.forceWork m n k + conj (S.forceWork n m k) + 2 * Q m n k := by
  refine ⟨S.integrable_advection_conj m n k, ?_⟩
  have h := rate_identity F m n k
  rw [(averages_rate_mul F m n k).2, (averages_rate_mul F n m k).2] at h
  have hsymm : ∀ i j : ℕ, conj (∫ ω, S.g 0 ω i k * conj (S.g 0 ω j k) ∂S.μ) = S.cov j i k := fun i j => by
    unfold cov
    rw [← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [map_mul, Complex.conj_conj]
    ring
  have hcov : ∀ i j : ℕ, ∫ ω, S.g 0 ω i k * conj (S.g 0 ω j k) ∂S.μ = S.cov i j k := fun _ _ => rfl
  have hpair : ∀ i j : ℕ, ∫ z, P.advection (S.φ z.1 z.2) (S.g z.1 z.2 i) k * conj (S.g z.1 z.2 j k) ∂S.rho =
      ∫ z, S.pairWork i j k z ∂S.rho := fun _ _ => rfl
  have hforce : ∀ i j : ℕ, ∫ z, S.f z.1 z.2 i k * conj (S.g z.1 z.2 j k) ∂S.rho = S.forceWork i j k := fun _ _ => rfl
  simp only [map_add, map_sub, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I, hsymm, apply_ite (starRingEnd ℂ), map_zero] at h
  simp only [hcov, hpair, hforce] at h
  push_cast at h ⊢
  split_ifs at h ⊢ <;> linear_combination -h

end Stationary

end Plasma

end PlasmaEchoes
