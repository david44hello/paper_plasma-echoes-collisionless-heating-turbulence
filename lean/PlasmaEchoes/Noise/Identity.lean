-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEchoes.Noise.Future

@[expose] public section

/-!
# The product rule for one mode under a random force

The product rule in time holds for the processes that are shifted by the future noise. In the average only the covariance of the noise
is left of the shift.
-/

namespace PlasmaEchoes

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology ComplexConjugate

namespace Plasma

namespace Stationary

variable {P : Plasma} {ν : ℝ} {S : P.Stationary ν} {Q : ℕ → ℕ → Mode → ℂ} (F : S.Forcing Q)
include F

/-- the product of the shifted processes at the time `0` -/
lemma averages_start (m n : ℕ) (k : Mode) :
    Averages S.μ (fun ω => (S.g 0 ω m k + S.future m k (0, ω)) * conj (S.g 0 ω n k + S.future n k (0, ω)))
      ((∫ ω, S.g 0 ω m k * conj (S.g 0 ω n k) ∂S.μ) + 2 * Q m n k) := by
  have hg := fun j => S.memLp_time j k le_rfl
  have hu := fun j => memLp_future F le_rfl zero_le_one j k
  have e1 := averages_mul_future F le_rfl zero_le_one (F.adapted_g 0 m k) ((hg m).integrable (by norm_num)) n k
  have e2 := (averages_mul_future F le_rfl zero_le_one (F.adapted_g 0 n k) ((hg n).integrable (by norm_num)) m k).star
  have e0 : Averages S.μ (fun ω => S.g 0 ω m k * conj (S.g 0 ω n k)) _ := ⟨integrable_mul_star (hg m) (hg n), rfl⟩
  have e3 : Averages S.μ (fun ω => S.future m k (0, ω) * conj (S.future n k (0, ω))) (2 * Q m n k) := by
    refine ⟨integrable_mul_star (hu m) (hu n), ?_⟩
    have h := F.noise_cov 0 1 m n k le_rfl zero_le_one
    simp only [future]
    rw [h]; norm_num
  refine ((e0.add e1).add (e2.add e3)).congr (fun ω => ?_) ?_
  · simp only [map_add, map_mul, Complex.conj_conj]; ring
  · simp

/-- **The product rule in the average**: the time derivatives balance the noise. -/
theorem rate_identity (m n : ℕ) (k : Mode) :
    (∫ z, S.rate m k z * conj (S.g z.1 z.2 n k) ∂S.rho) + conj (∫ z, S.rate n k z * conj (S.g z.1 z.2 m k) ∂S.rho)
      = -(2 * Q m n k) := by
  set X : ℕ → ℝ × S.Ω → ℂ := fun j z => S.g z.1 z.2 j k + S.future j k z with hX
  set H : ℝ × S.Ω → ℂ := fun z => conj (S.rate n k z) * X m z + conj (X n z) * S.rate m k z with hH
  have a1 : Averages S.rho (fun z => S.rate m k z * conj (S.g z.1 z.2 n k)) _ := ⟨(averages_rate_mul F m n k).1, rfl⟩
  have a2 : Averages S.rho (fun z => S.rate n k z * conj (S.g z.1 z.2 m k)) _ := ⟨(averages_rate_mul F n m k).1, rfl⟩
  have aH : Averages S.rho H ((∫ z, S.rate m k z * conj (S.g z.1 z.2 n k) ∂S.rho) +
      conj (∫ z, S.rate n k z * conj (S.g z.1 z.2 m k) ∂S.rho)) := by
    refine ((a1.add a2.star).add ((averages_rate_future F m n k).add (averages_rate_future F n m k).star)).congr (fun z => ?_) ?_
    · simp only [hH, hX, map_add, map_mul, Complex.conj_conj]; ring
    · simp
  -- the product rule, path by path
  have path : ∀ᵐ ω ∂S.μ, ∫ t in Icc (0 : ℝ) 1, H (t, ω) =
      S.g 1 ω m k * conj (S.g 1 ω n k) - X m (0, ω) * conj (X n (0, ω)) := by
    filter_upwards [S.shifted m k, S.shifted n k] with ω h1 h2
    have h3 := (integral_conj_mul_primitive (a := fun t => S.rate n k (t, ω)) (b := fun t => S.rate m k (t, ω))
      (u := fun t => X n (t, ω)) (v := fun t => X m (t, ω)) zero_le_one h2.1 h1.1 (fun t h0 h1' => h2.2 t h0 h1')
      (fun t h0 h1' => h1.2 t h0 h1')).2
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, h3]
    simp only [hX, S.future_one, add_zero]
    ring
  have iend := integrable_mul_star (S.memLp_time m k zero_le_one) (S.memLp_time n k zero_le_one)
  have hend : ∫ ω, S.g 1 ω m k * conj (S.g 1 ω n k) ∂S.μ = ∫ ω, S.g 0 ω m k * conj (S.g 0 ω n k) ∂S.μ := by
    simpa only [mul_comm] using S.stationary n m k 1 zero_le_one
  have hs := averages_start F m n k
  have hprod : ∫ z, H z ∂S.rho = ∫ ω, (∫ t in Icc (0 : ℝ) 1, H (t, ω)) ∂S.μ := integral_prod_symm _ aH.1
  rw [← aH.2, hprod, integral_congr_ae path, integral_sub iend hs.1, hs.2, hend]
  ring

end Stationary

end Plasma

end PlasmaEchoes
