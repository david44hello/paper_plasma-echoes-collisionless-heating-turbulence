-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEchoes.Noise
public import PlasmaEchoes.Landau
public import PlasmaEchoes.Tail
public import PlasmaEchoes.Triads
public import PlasmaEchoes.Flute.Balance

@[expose] public section

/-!
# Theorem 3.2 (3): a passive flute flow makes no echoes
-/

namespace PlasmaEchoes

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology ComplexConjugate

namespace Plasma

variable {P : Plasma}

/-- **Theorem 3.2 (3), no conversion.** For a flute potential and `k_∥ ≠ 0` the sign-flipping part of the bracket and the part from
the flute modes vanish identically, for every `μ_⊥ ≥ 0`. So the bracket maps the forward component to the forward component and the
backward one to the backward one: `(N[φ, g])^±_{m+1/2} = N^same[φ, g̃^±_{m+1/2}]`. -/
theorem flute_no_conversion {φ : Mode → ℂ} (hφ : P.IsFlute φ) {k : Mode} (hk : P.kpar k ≠ 0) :
    (∀ w, P.flip φ w k = 0) ∧ (∀ g m, P.fluteToKinetic φ g m k = 0) ∧
    ∀ g : ℕ → Mode → ℂ, (∀ n, Summable fun p => (P.coupling p (k - p) : ℂ) * φ p * g n (k - p)) →
      ∀ (s : ℤˣ) (m : ℕ), P.polarized s (fun n => P.advection φ (g n)) m k = P.same φ (P.polarized s g m) k := by
  obtain ⟨h1, h2⟩ := P.bandwidth_barrier (φ := φ) (K := 0) (fun p hp => hφ p (abs_pos.1 hp)) (abs_pos.2 hk)
  refine ⟨h1, h2, fun g hg s m => ?_⟩
  have h3 : ∀ n, P.rotated (fun n => P.advection φ (g n)) n k = P.same φ (P.rotated g n) k := fun n => by
    have h4 := P.triad_split hk φ g n (hg n)
    rw [h1, h2, mul_zero, add_zero, add_zero] at h4
    exact h4
  have h5 : ∀ n, Summable fun p => (P.coupling p (k - p) : ℂ) * φ p * P.rotated g n (k - p) := fun n => by
    refine Summable.of_norm_bounded (hg n).norm fun p => ?_
    rw [norm_mul, norm_mul _ (g n (k - p))]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    unfold rotated
    rw [norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (abs_nonneg _) ?_)
    rcases lt_trichotomy (P.kpar (k - p)) 0 with h | h | h
    · rw [sign_neg h]; simp
    · rw [h]; simp
    · rw [sign_pos h]; simp
  rw [← (P.triad_sectors φ g m k s (h5 m) (h5 (m + 1))).1, ← h3 m, ← h3 (m + 1)]
  rfl

namespace Stationary

variable {ν : ℝ}

/-- **Theorem 3.2 (3), the closed equation of the columns.** For passive advection by a flute flow and a white-in-time force with
finite perpendicular traces, the perpendicular-integrated covariance `𝒞_{mn}(k_∥)` obeys the equation of the linear 1D hierarchy, with
the perpendicular trace of the source. The flow enters nowhere. Perpendicular dissipation only adds its own loss term. All sums over
`k_⊥` converge absolutely. This is the stationary form of the equation. -/
theorem flute_column (S : P.Stationary ν) (hτ : P.tau = 0) (hφ : ∀ t ω, P.IsFlute (S.φ t ω))
    (hf : ∀ t ω m k, S.f t ω m k = 0) {Q : ℕ → ℕ → Mode → ℂ} (F : S.Forcing Q) {z : ℤ}
    (hQ : ∀ m, Summable fun j : ℤ × ℤ => (Q m m (j.1, j.2, z)).re) :
    (∀ m n, Summable fun j : ℤ × ℤ => S.cov m n (j.1, j.2, z)) ∧ (∀ m n, Summable fun j : ℤ × ℤ => Q m n (j.1, j.2, z)) ∧
    (∀ m n, Summable fun j : ℤ × ℤ => ((P.muPerp * P.kperpSq (j.1, j.2, z) ^ P.q : ℝ) : ℂ) * S.cov m n (j.1, j.2, z)) ∧
    P.LandauCovariance ν (P.kpar (0, 0, z)) (fun m n => sourceTrace Q z m n - S.columnLoss z m n) (S.column z) := by
  refine ⟨S.summable_cov_column z, S.summable_source F hQ, S.summable_lossPart F hτ hφ hf hQ, fun m n => ?_⟩
  have h1 := S.tsum_lossPart F hτ hφ hf hQ m n
  rw [(S.hasSum_linearPart F hQ m n).tsum_eq] at h1
  have h2 : S.columnLoss z m n = ∑' j, S.lossPart z m n j := rfl
  simp only [h2]
  linear_combination 2 * h1

/-- **Theorem 3.2 (3), comparison with the linear 1D problem.** Let `μ_⊥ = 0`, `ν > 0`, `k_∥ ≠ 0`, and let the total free energy at
`k_∥` be finite. If `C` is the square-summable stationary covariance of the linear 1D hierarchy without advection, driven by the
perpendicular trace of the source, then the passive flute problem has the same covariance `𝒞_{mn}(k_∥) = C_{mn}`. So its shell
energies and its fluxes `Γ^±_{m+1/2}(k_∥) = |k_∥| v_th √(m+1) (C_mm + C_{m+1,m+1} ± 2 sgn(k_∥) Im C_{m,m+1}) / 4` are those of the
linear problem. -/
theorem flute_linear (S : P.Stationary ν) (hν : 0 < ν) (hτ : P.tau = 0) (hμ : P.muPerp = 0) (hφ : ∀ t ω, P.IsFlute (S.φ t ω))
    (hf : ∀ t ω m k, S.f t ω m k = 0) {Q : ℕ → ℕ → Mode → ℂ} (F : S.Forcing Q) {z : ℤ} (hz : z ≠ 0)
    (hQ : ∀ m, Summable fun j : ℤ × ℤ => (Q m m (j.1, j.2, z)).re) (hE : Summable fun m => shellVariance S.μ (slice z (S.g 0)) m)
    {C : ℕ → ℕ → ℂ} (hC : P.LandauCovariance ν (P.kpar (0, 0, z)) (sourceTrace Q z) C) (sC : Summable fun x : ℕ × ℕ => ‖C x.1 x.2‖ ^ 2) :
    S.column z = C ∧ (∀ m, (shellVariance S.μ (slice z (S.g 0)) m : ℂ) = C m m) ∧
      ∀ (s : ℤˣ) (m : ℕ), P.channel S.μ (slice z (S.g 0)) s m = ENNReal.ofReal (|P.kpar (0, 0, z)| * P.vth * √(m + 1 : ℝ) *
        (((C m m).re + (C (m + 1) (m + 1)).re + 2 * (s : ℤ) * (SignType.sign (P.kpar (0, 0, z)) : ℝ) * (C m (m + 1)).im) / 4)) := by
  have h1 := (S.flute_column hτ hφ hf F hQ).2.2.2
  have hq : (fun m n => sourceTrace Q z m n - S.columnLoss z m n) = sourceTrace Q z := by
    funext m n; simp [columnLoss, hμ]
  rw [hq] at h1
  have hcol : S.column z = C := landau_unique hν (kpar_ne_zero hz) h1 hC (S.summable_column_sq hE) sC
  refine ⟨hcol, fun m => by rw [← hcol, S.column_self], fun s m => ?_⟩
  have hv := P.vth_pos
  rw [S.channel_column hz, hcol, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  have h2 : rotFactor P m (0, 0, z) = -(Complex.I * (SignType.sign (P.kpar (0, 0, z)) : ℝ)) := by
    have h3 : ((SignType.sign (P.kpar (0, 0, z)) : ℝ) : ℂ) ^ 2 = 1 := by exact_mod_cast P.sign_sq (kpar_ne_zero hz : P.kpar (0, 0, z) ≠ 0)
    unfold rotFactor
    rw [pow_succ, map_mul, ← mul_assoc, map_pow, ← mul_pow]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    rw [show Complex.I * ((SignType.sign (P.kpar (0, 0, z)) : ℝ) : ℂ) * (-Complex.I * ((SignType.sign (P.kpar (0, 0, z)) : ℝ) : ℂ)) = 1 by
      linear_combination -((SignType.sign (P.kpar (0, 0, z)) : ℝ) : ℂ) ^ 2 * Complex.I_mul_I + h3, one_pow, one_mul]
    ring
  rw [h2]
  congr 1
  simp [Complex.add_re, Complex.mul_re, Complex.mul_im]
  ring

/-- **Theorem 3.2 (3), the no-echo theorem.** Let `μ_⊥ = 0`, `ν > 0` and `k_∥ ≠ 0`. Two stationary solutions with passive flute
flows, for example one with an arbitrary flow and one with `φ = 0`, and with white-in-time forces of the same perpendicular trace,
have the same covariance `𝒞_{mn}(k_∥)`. So they have the same shell energies, the same fluxes `Γ^±_{m+1/2}(k_∥)` and, where
`Γ⁺_{m+1/2}(k_∥) > 0`, the same reflection ratio `R_{m+1/2}(k_∥)`. The total free energy at `k_∥` is assumed to be finite. -/
theorem flute_no_echo (S S' : P.Stationary ν) (hν : 0 < ν) (hτ : P.tau = 0) (hμ : P.muPerp = 0)
    (hφ : ∀ t ω, P.IsFlute (S.φ t ω)) (hφ' : ∀ t ω, P.IsFlute (S'.φ t ω))
    (hf : ∀ t ω m k, S.f t ω m k = 0) (hf' : ∀ t ω m k, S'.f t ω m k = 0)
    {Q Q' : ℕ → ℕ → Mode → ℂ} (F : S.Forcing Q) (F' : S'.Forcing Q')
    {z : ℤ} (hz : z ≠ 0) (hQ : ∀ m, Summable fun j : ℤ × ℤ => (Q m m (j.1, j.2, z)).re)
    (hQ' : ∀ m, Summable fun j : ℤ × ℤ => (Q' m m (j.1, j.2, z)).re) (hsource : ∀ m n, sourceTrace Q z m n = sourceTrace Q' z m n)
    (hE : Summable fun m => shellVariance S.μ (slice z (S.g 0)) m) (hE' : Summable fun m => shellVariance S'.μ (slice z (S'.g 0)) m) :
    S.column z = S'.column z ∧ ∀ m,
      shellVariance S.μ (slice z (S.g 0)) m = shellVariance S'.μ (slice z (S'.g 0)) m ∧
      (∀ s, P.channel S.μ (slice z (S.g 0)) s m = P.channel S'.μ (slice z (S'.g 0)) s m) ∧
      (0 < P.channel S.μ (slice z (S.g 0)) 1 m → P.reflection S.μ (slice z (S.g 0)) m = P.reflection S'.μ (slice z (S'.g 0)) m) := by
  have hκ : P.kpar (0, 0, z) ≠ 0 := kpar_ne_zero hz
  have h1 := (S.flute_column hτ hφ hf F hQ).2.2.2
  have h2 := (S'.flute_column hτ hφ' hf' F' hQ').2.2.2
  have hq : (fun m n => sourceTrace Q' z m n - S'.columnLoss z m n) = fun m n => sourceTrace Q z m n - S.columnLoss z m n := by
    funext m n
    simp [columnLoss, hμ, hsource m n]
  rw [hq] at h2
  have hcol : S.column z = S'.column z := landau_unique hν hκ h1 h2 (S.summable_column_sq hE) (S'.summable_column_sq hE')
  have hch : ∀ s m, P.channel S.μ (slice z (S.g 0)) s m = P.channel S'.μ (slice z (S'.g 0)) s m := fun s m => by
    rw [S.channel_column hz, S'.channel_column hz, hcol]
  refine ⟨hcol, fun m => ⟨?_, fun s => hch s m, fun _ => ?_⟩⟩
  · have h3 := congrFun (congrFun hcol m) m
    rw [S.column_self, S'.column_self] at h3
    exact_mod_cast h3
  · unfold reflection; rw [hch, hch]

/-- For `ν > 0` the total energy at each `k_∥` is finite as soon as the force acts on finitely many shells and no flux escapes. -/
theorem summable_slice (S : P.Stationary ν) (hν : 0 < ν) {M : ℕ} (hF : S.ForcedUpTo M) (hup : S.NoUpperFlux) (z : ℤ) :
    Summable fun m => shellVariance S.μ (slice z (S.g 0)) m := by
  have h1 := (S.heatingTotal_eq hν.le hF hup le_rfl).1
  have h2 : ∀ n, 2 ≤ n → shellVariance S.μ (slice z (S.g 0)) n ≤ ν⁻¹ * P.heating S.μ (S.g 0) ν n := by
    intro n hn
    have h3 : shellVariance S.μ (slice z (S.g 0)) n ≤ shellVariance S.μ (S.g 0) n := by
      rw [shellVariance_slice]
      exact tsum_comp_le_tsum_of_inj (S.summable_variance n) (fun k => integral_nonneg fun ω => by positivity) (column_injective z)
    have h4 : ν ≤ P.nuM ν n := by
      have h5 : ¬ n < P.conserved := by rcases P.conserved_eq with h | h <;> omega
      have h6 : (1 : ℝ) ≤ (n : ℝ) ^ P.p := one_le_pow₀ (by exact_mod_cast (show 1 ≤ n by omega))
      simp only [nuM, h5, ↓reduceIte]
      nlinarith
    have h7 := shellVariance_nonneg S.μ (S.g 0) n
    rw [← div_eq_inv_mul, le_div_iff₀ hν]
    unfold heating
    nlinarith
  rw [← summable_nat_add_iff 2]
  exact Summable.of_nonneg_of_le (fun n => shellVariance_nonneg _ _ _) (fun n => h2 (n + 2) (by omega))
    ((summable_nat_add_iff 2).2 (h1.mul_left ν⁻¹))

end Stationary

end Plasma

end PlasmaEchoes
