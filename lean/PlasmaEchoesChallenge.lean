-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

@[expose] public section

/-!
# Echoes and collisionless heating in magnetized turbulence: the compared statements

The definitions come first, with the same text as in `PlasmaEchoes/Defs.lean`. The theorems follow with open proofs. The library
`PlasmaEchoes` proves them under the same names.

**Part I, the plasma.** A field `g(x, v, t) = F₀(v) ∑ g_m(x, t) h_m(v / v_th)` on the periodic box `[0, L_⊥]² × [0, L_∥]` is described
by its Fourier–Hermite coefficients `g_{m,k}`, a Hermite index `m : ℕ` and a wavevector `k`. All averages `⟨·⟩` are expectations.

**Part II, the ladder.** The projected two-mode model with telegraph noise. Matrices over the Hermite indices are functions
`ℕ → ℕ → ℂ`. A truncation keeps the shells `m < M`, and `M = ⊤` keeps all. If a comment does not say otherwise,
the constants are `Admissible`: `ω₀, Q₀ > 0`, `p ≥ 1`, `γ_⊥, ν ≥ 0`, `γ_⊥ + ν > 0`, `M ≥ 1`, and `M ≥ 2` if `γ_⊥ = 0`.
-/

namespace PlasmaEchoes
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology ComplexConjugate

/-! ## Part I. The plasma -/

/-- The integers `(n_x, n_y, n_z)` of the wavevector `k = (2π n_x / L_⊥, 2π n_y / L_⊥, 2π n_z / L_∥)`. -/
abbrev Mode := ℤ × ℤ × ℤ
/-- The constants of the model, except the collision frequency `ν`. -/
structure Plasma where
  /-- perpendicular and parallel box lengths, thermal speed, all positive -/
  Lperp : ℝ
  Lpar : ℝ
  vth : ℝ
  Lperp_pos : 0 < Lperp
  Lpar_pos : 0 < Lpar
  vth_pos : 0 < vth
  /-- the exponent `p ≥ 1` of the collision rates: `ν_m = ν m ^ p` on the shells `m ≥ conserved`, and `0` below -/
  p : ℕ
  p_pos : 0 < p
  /-- the number of conserved moments: `1` for density, `2` for density and parallel momentum -/
  conserved : ℕ
  conserved_eq : conserved = 1 ∨ conserved = 2
  /-- the perpendicular dissipation `μ_⊥ k_⊥ ^ (2q)`, with `μ_⊥ ≥ 0` and an integer `q ≥ 1` -/
  muPerp : ℝ
  muPerp_nonneg : 0 ≤ muPerp
  q : ℕ
  q_pos : 0 < q
  /-- the field response `τ_eff(k_⊥)`: zero for a prescribed potential, else real, positive and symmetric -/
  tau : ℤ × ℤ → ℝ
  tau_cases : tau = 0 ∨ ∀ k, 0 < tau k
  tau_symm : ∀ k, tau (-k) = tau k
  /-- the constant `q_i / T_{0i} ≠ 0` of quasineutrality -/
  charge : ℝ
  charge_ne : charge ≠ 0

namespace Plasma
variable (P : Plasma)

noncomputable def kx (k : Mode) : ℝ := 2 * Real.pi / P.Lperp * k.1
noncomputable def ky (k : Mode) : ℝ := 2 * Real.pi / P.Lperp * k.2.1
/-- the parallel wavenumber `k_∥` -/
noncomputable def kpar (k : Mode) : ℝ := 2 * Real.pi / P.Lpar * k.2.2
/-- `|k_⊥|²` -/
noncomputable def kperpSq (k : Mode) : ℝ := P.kx k ^ 2 + P.ky k ^ 2
/-- the response `τ_eff` at the wavevector `k` -/
def tauAt (k : Mode) : ℝ := P.tau (k.1, k.2.1)

/-- the collision rate `ν_m` -/
def nuM (ν : ℝ) (m : ℕ) : ℝ := if m < P.conserved then 0 else ν * (m : ℝ) ^ P.p
/-- the coefficient `C_{p,q} = p_y q_x - p_x q_y` of the E×B bracket -/
noncomputable def coupling (p q : Mode) : ℝ := P.ky p * P.kx q - P.kx p * P.ky q
/-- the advection term `N_k[φ, g] = ∑_{p + q = k} C_{p,q} φ_p g_q` -/
noncomputable def advection (φ g : Mode → ℂ) (k : Mode) : ℂ :=
  ∑' p : Mode, (P.coupling p (k - p) : ℂ) * φ p * g (k - p)
/-- The time derivative of `g_{m,k}` in the hierarchy without white noise: advection, phase mixing, collisions, perpendicular
dissipation, a force `f`, and the field response at `m = 1`. -/
noncomputable def drift (ν : ℝ) (φ : Mode → ℂ) (g f : ℕ → Mode → ℂ) (m : ℕ) (k : Mode) : ℂ :=
  - P.advection φ (g m) k
  - Complex.I * (P.kpar k * P.vth : ℝ) * ((√(m + 1 : ℝ) : ℝ) * g (m + 1) k + (√(m : ℝ) : ℝ) * g (m - 1) k)
  - (P.nuM ν m : ℝ) * g m k - (P.muPerp * P.kperpSq k ^ P.q : ℝ) * g m k + f m k
  - if m = 1 then Complex.I * (P.kpar k * P.vth * P.tauAt k : ℝ) * g 0 k else 0

/-- the lowest shell `m_min` above which the field response plays no part -/
noncomputable def mMin : ℕ := by classical exact if P.tau = 0 then 0 else 1

/-! ### Second moments of a random field `u : Ω → ℕ → Mode → ℂ` -/

section Moments
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (u : Ω → ℕ → Mode → ℂ)
/-- the flux `Γ_{m+1/2,k} = - k_∥ v_th √(m+1) Im ⟨g*_{m,k} g_{m+1,k}⟩` from shell `m` to shell `m + 1` in one mode -/
noncomputable def fluxMode (m : ℕ) (k : Mode) : ℝ :=
  - P.kpar k * P.vth * √(m + 1 : ℝ) * (∫ ω, conj (u ω m k) * u ω (m + 1) k ∂μ).im
/-- the total flux `Γ_{m+1/2}` -/
noncomputable def flux (m : ℕ) : ℝ := ∑' k, P.fluxMode μ u m k

/-- the rotated amplitude `(i sgn k_∥)^m g_{m,k}` -/
noncomputable def rotated (u : ℕ → Mode → ℂ) (m : ℕ) (k : Mode) : ℂ :=
  (Complex.I * (SignType.sign (P.kpar k) : ℝ)) ^ m * u m k
/-- the polarization components `(g̃_m ± g̃_{m+1}) / 2`, with `s = 1` (forward) or `s = -1` (backward) -/
noncomputable def polarized (s : ℤˣ) (u : ℕ → Mode → ℂ) (m : ℕ) (k : Mode) : ℂ :=
  (P.rotated u m k + ((s : ℤ) : ℂ) * P.rotated u (m + 1) k) / 2
/-- the forward (`s = 1`) and backward (`s = -1`) fluxes `Γ^±_{m+1/2}` in `[0, ∞]`, summed over `k_∥ ≠ 0` (modes with `k_∥ = 0` carry no flux) -/
noncomputable def channel (s : ℤˣ) (m : ℕ) : ℝ≥0∞ :=
  ∑' k : {k : Mode // P.kpar k ≠ 0},
    ENNReal.ofReal (|P.kpar k| * P.vth * √(m + 1 : ℝ)) * ∫⁻ ω, ‖P.polarized s (u ω) m k‖ₑ ^ 2 ∂μ
/-- the sum `∑_k |k_∥| ⟨|g_{m,k}|²⟩` in `[0, ∞]` -/
noncomputable def parallelVariance (m : ℕ) : ℝ≥0∞ :=
  ∑' k, ENNReal.ofReal |P.kpar k| * ∫⁻ ω, ‖u ω m k‖ₑ ^ 2 ∂μ
/-- the echo-reflection ratio `R_{m+1/2} = Γ⁻ / Γ⁺` -/
noncomputable def reflection (m : ℕ) : ℝ := (P.channel μ u (-1) m).toReal / (P.channel μ u 1 m).toReal
/-- `∑_k ⟨|g_{m,k}|²⟩`, twice the energy `E_m` of the paper. It does not carry the weight `1 + τ_eff` that shell `0` has with a field
response. -/
noncomputable def shellVariance (m : ℕ) : ℝ := ∑' k : Mode, ∫ ω, ‖u ω m k‖ ^ 2 ∂μ
/-- the collisional heating `ε_{v,m}` of shell `m` -/
noncomputable def heating (ν : ℝ) (m : ℕ) : ℝ := P.nuM ν m * shellVariance μ u m
/-- the perpendicular dissipation `ε_{⊥,m}` of shell `m` -/
noncomputable def perpLoss (m : ℕ) : ℝ := P.muPerp * ∑' k, P.kperpSq k ^ P.q * ∫ ω, ‖u ω m k‖ ^ 2 ∂μ
end Moments
/-- A statistically stationary solution of the forced hierarchy with collision frequency `ν`, with the regularity that the energy
balance needs. The force is a function `f` of time plus a part with the time integral `W`, which `Forcing` makes
white noise. Stationary means that the second moments of each wavevector at one time are the same for all times `t ≥ 0`. -/
structure Stationary (ν : ℝ) where
  Ω : Type
  [mΩ : MeasurableSpace Ω]
  /-- the probability behind the averages `⟨·⟩` -/
  μ : Measure Ω
  [prob : IsProbabilityMeasure μ]
  φ : ℝ → Ω → Mode → ℂ
  g : ℝ → Ω → ℕ → Mode → ℂ
  f : ℝ → Ω → ℕ → Mode → ℂ
  W : ℝ → Ω → ℕ → Mode → ℂ
  measurable_φ : ∀ k, Measurable fun z : ℝ × Ω => φ z.1 z.2 k
  measurable_g : ∀ m k, Measurable fun z : ℝ × Ω => g z.1 z.2 m k
  measurable_f : ∀ m k, Measurable fun z : ℝ × Ω => f z.1 z.2 m k
  measurable_W : ∀ m k, Measurable fun z : ℝ × Ω => W z.1 z.2 m k
  /-- the potential and the field are real in physical space -/
  real_φ : ∀ t ω k, φ t ω (-k) = conj (φ t ω k)
  real_g : ∀ t ω m k, g t ω m (-k) = conj (g t ω m k)
  /-- quasineutrality fixes the potential when there is a field response -/
  quasineutral : P.tau ≠ 0 → ∀ t ω k, (P.charge : ℂ) * φ t ω k = P.tauAt k * g t ω 0 k
  /-- the hierarchy, integrated in time, for almost every realization -/
  equation : ∀ m k, ∀ᵐ ω ∂μ, ∀ t, 0 ≤ t →
    IntervalIntegrable (fun s => P.drift ν (φ s ω) (g s ω) (f s ω) m k) volume 0 t ∧
    g t ω m k = g 0 ω m k + (∫ s in (0 : ℝ)..t, P.drift ν (φ s ω) (g s ω) (f s ω) m k) + W t ω m k
  /-- finite energy `∑_k ⟨|g_{m,k}|²⟩` on every Hermite shell, without the weight `1 + τ_eff` on shell `0` -/
  finite_energy : ∀ m, ∫⁻ ω, ∑' k, ‖g 0 ω m k‖ₑ ^ 2 ∂μ < ∞
  /-- the regularity `∑_p |p_⊥|² |φ_p| < ∞` of the potential, in the mean with the energy of each shell -/
  regular : ∀ m T, ∫⁻ t in Icc 0 T, ∫⁻ ω,
    (∑' p, ENNReal.ofReal (P.kperpSq p) * ‖φ t ω p‖ₑ) * ∑' k, ‖g t ω m k‖ₑ ^ 2 ∂μ < ∞
  /-- the flux sums converge absolutely -/
  flux_summable : ∀ m, Summable (P.fluxMode μ (g 0) m)
  /-- the second moments of each wavevector are the same for all times `t ≥ 0` -/
  stationary : ∀ m n k t, 0 ≤ t →
    ∫ ω, conj (g t ω m k) * g t ω n k ∂μ = ∫ ω, conj (g 0 ω m k) * g 0 ω n k ∂μ
  stationary_energy : ∀ m k t, 0 ≤ t → ∫⁻ ω, ‖g t ω m k‖ₑ ^ 2 ∂μ = ∫⁻ ω, ‖g 0 ω m k‖ₑ ^ 2 ∂μ

attribute [instance] Stationary.mΩ Stationary.prob

namespace Stationary
variable {P} {ν : ℝ} (S : P.Stationary ν)
/-- the force acts on shells `n ≤ M` only -/
def ForcedUpTo (M : ℕ) : Prop := ∀ n, M < n → ∀ t ω k, S.f t ω n k = 0 ∧ S.W t ω n k = 0

/-- no flux escapes through the upper end of the hierarchy -/
def NoUpperFlux : Prop := Tendsto (P.flux S.μ (S.g 0)) atTop (𝓝 0)
/-- `ε_{v,≤m}`, `ε_{v,>m}`, `ε_v` and `ε_{⊥,>m}` -/
noncomputable def heatingUpTo (m : ℕ) : ℝ := ∑ n ∈ Finset.range (m + 1), P.heating S.μ (S.g 0) ν n
noncomputable def heatingAbove (m : ℕ) : ℝ := ∑' j, P.heating S.μ (S.g 0) ν (m + 1 + j)
noncomputable def heatingTotal : ℝ := ∑' n, P.heating S.μ (S.g 0) ν n
noncomputable def perpLossAbove (m : ℕ) : ℝ := ∑' j, P.perpLoss S.μ (S.g 0) (m + 1 + j)
end Stationary

/-! ### Parity and the classes of triads -/
end Plasma

/-- the Hermite parity operator `(P ψ)_m = (-1)^m ψ_m` -/
def parity (ψ : ℕ → ℂ) (m : ℕ) : ℂ := (-1) ^ m * ψ m

namespace Plasma
variable (P : Plasma)
/-- the streaming operator `(S_k ψ)_m = |k_∥| v_th (√(m+1) ψ_{m+1} - √m ψ_{m-1})` -/
noncomputable def streaming (k : Mode) (ψ : ℕ → ℂ) (m : ℕ) : ℂ :=
  (|P.kpar k| * P.vth : ℝ) * ((√(m + 1 : ℝ) : ℝ) * ψ (m + 1) - (√(m : ℝ) : ℝ) * ψ (m - 1))

/-- the part of the bracket whose source modes `q = k - p` belong to the class `A` -/
noncomputable def bracketOn (A : Mode → Prop) (φ w : Mode → ℂ) (k : Mode) : ℂ := by
  classical exact ∑' p : Mode, if A (k - p) then (P.coupling p (k - p) : ℂ) * φ p * w (k - p) else 0
/-- triads with `k_∥ q_∥ > 0` -/
noncomputable def same (φ w : Mode → ℂ) (k : Mode) : ℂ := P.bracketOn (fun q => 0 < P.kpar k * P.kpar q) φ w k
/-- triads with `k_∥ q_∥ < 0` -/
noncomputable def flip (φ w : Mode → ℂ) (k : Mode) : ℂ := P.bracketOn (fun q => P.kpar k * P.kpar q < 0) φ w k
/-- triads with `q_∥ = 0`, from flute modes into a kinetic mode, with the rotation factor of the target -/
noncomputable def fluteToKinetic (φ : Mode → ℂ) (g : ℕ → Mode → ℂ) (m : ℕ) (k : Mode) : ℂ :=
  (Complex.I * (SignType.sign (P.kpar k) : ℝ)) ^ m * P.bracketOn (fun q => P.kpar q = 0) φ (g m) k

/-! ### The force, the injected power, and the columns of fixed parallel wavenumber -/

/-- `∑_p |p_⊥|² |φ_p|` in `[0, ∞]` -/
noncomputable def roughness (φ : Mode → ℂ) : ℝ≥0∞ := ∑' p, ENNReal.ofReal (P.kperpSq p) * ‖φ p‖ₑ
/-- `∑_k |g_k|²` in `[0, ∞]` -/
noncomputable def massOf (g : Mode → ℂ) : ℝ≥0∞ := ∑' k, ‖g k‖ₑ ^ 2
/-- the potential has flute modes only: `φ_p = 0` unless `p_∥ = 0` -/
def IsFlute (φ : Mode → ℂ) : Prop := ∀ p, P.kpar p ≠ 0 → φ p = 0
/-- the part of a field with the parallel wavenumber `k_∥ = 2π z / L_∥` -/
def slice {Ω : Type*} (z : ℤ) (u : Ω → ℕ → Mode → ℂ) (ω : Ω) (m : ℕ) (k : Mode) : ℂ := if k.2.2 = z then u ω m k else 0
/-- the weight of the free energy: `1 + τ_eff` on shell `0`, `1` on the other shells -/
def weight (n : ℕ) (k : Mode) : ℝ := if n = 0 then 1 + P.tauAt k else 1
/-- The stationary covariance equation of the linear 1D Landau hierarchy at the parallel wavenumber `κ`, without any advection,
`∂_t ψ_m + i κ v_th (√(m+1) ψ_{m+1} + √m ψ_{m-1}) = -ν_m ψ_m + F_m`, with a white-in-time force of covariance `2 q δ(t-t')`:
`C_{mn} = ⟨ψ_m ψ*_n⟩`. -/
def LandauCovariance (ν κ : ℝ) (q C : ℕ → ℕ → ℂ) : Prop := ∀ m n : ℕ,
  Complex.I * (κ * P.vth : ℝ) * ((√(m + 1 : ℝ) : ℝ) * C (m + 1) n + (√(m : ℝ) : ℝ) * C (m - 1) n)
    - Complex.I * (κ * P.vth : ℝ) * ((√(n + 1 : ℝ) : ℝ) * C m (n + 1) + (√(n : ℝ) : ℝ) * C m (n - 1))
    + (P.nuM ν m + P.nuM ν n : ℝ) * C m n = 2 * q m n

namespace Stationary
variable {P} {ν : ℝ} (S : P.Stationary ν)
/-- The force of a stationary solution: a function `f`, in each mode square integrable over the time interval `[0, 1]` and the realizations, plus noise
that is white in time, `⟨F_{m,k}(t) F*_{n,k}(t')⟩ = 2 Q_{mn,k} δ(t - t')`. The noise enters through its time integral `W`: its
increments are independent of the past, have mean zero and the covariance `2 (u - t) Q`. The past `𝓕 t` contains the potential, the
field, the function `f` and `W` up to the time `t`. A special case is a noise with independent increments that is independent
of the whole flow, the initial state and `f` together, with a solution that at each time depends only on these data and on the noise up
to that time (put flow, initial state and `f` into `𝓕 0`). Only the entries of `Q` that are diagonal in `k` are used. For a solution whose
force has a trace-class covariance operator `Q_{mn}(k_∥)` on the perpendicular torus, they are its diagonal entries in the Fourier
basis. That a solution exists for given `Q` is not claimed. A solution with noise, for `μ_⊥ > 0` and `τ = 0`:
`φ = 0`, noise on shell `0` at one pair `±k` with `k_∥ = 0` and `k_⊥ ≠ 0`, complex conjugate at `k` and `-k`, and the stationary
Ornstein–Uhlenbeck process `∂_t g = -μ_⊥ k_⊥^{2q} g + F`. -/
structure Forcing (Q : ℕ → ℕ → Mode → ℂ) where
  𝓕 : ℝ → MeasurableSpace S.Ω
  𝓕_mono : Monotone 𝓕
  𝓕_le : ∀ t, 𝓕 t ≤ S.mΩ
  adapted_φ : ∀ t k, Measurable[𝓕 t] fun ω => S.φ t ω k
  adapted_g : ∀ t m k, Measurable[𝓕 t] fun ω => S.g t ω m k
  adapted_f : ∀ t m k, Measurable[𝓕 t] fun ω => S.f t ω m k
  adapted_W : ∀ t m k, Measurable[𝓕 t] fun ω => S.W t ω m k
  noise_indep : ∀ t u, 0 ≤ t → t ≤ u →
    Indep (MeasurableSpace.comap (fun ω (x : ℕ × Mode) => S.W u ω x.1 x.2 - S.W t ω x.1 x.2) inferInstance) (𝓕 t) S.μ
  noise_memLp : ∀ t u m k, 0 ≤ t → t ≤ u → MemLp (fun ω => S.W u ω m k - S.W t ω m k) 2 S.μ
  noise_mean : ∀ t u m k, 0 ≤ t → t ≤ u → ∫ ω, (S.W u ω m k - S.W t ω m k) ∂S.μ = 0
  noise_cov : ∀ t u m n k, 0 ≤ t → t ≤ u →
    ∫ ω, (S.W u ω m k - S.W t ω m k) * conj (S.W u ω n k - S.W t ω n k) ∂S.μ = (2 * (u - t) : ℝ) * Q m n k
  /-- in each mode the integral of `⟨|f|²⟩` over the time interval `[0, 1]` is finite -/
  finite_force : ∀ m k, ∫⁻ t in Icc (0 : ℝ) 1, ∫⁻ ω, ‖S.f t ω m k‖ₑ ^ 2 ∂S.μ < ∞
  /-- the regularity `∑_p |p_⊥|² |φ_p| < ∞` of the potential, in the mean over the time interval `[0, 1]` -/
  regular_φ : ∫⁻ t in Icc (0 : ℝ) 1, ∫⁻ ω, ∑' p, ENNReal.ofReal (P.kperpSq p) * ‖S.φ t ω p‖ₑ ∂S.μ < ∞

/-- the covariance `⟨g_{m,k} g*_{n,k}⟩` of one mode -/
noncomputable def cov (m n : ℕ) (k : Mode) : ℂ := ∫ ω, S.g 0 ω m k * conj (S.g 0 ω n k) ∂S.μ
/-- the perpendicular-integrated Hermite covariance `𝒞_{mn}(k_∥) = ∑_{k_⊥} ⟨g_{m,k} g*_{n,k}⟩` at `k_∥ = 2π z / L_∥` -/
noncomputable def column (z : ℤ) (m n : ℕ) : ℂ := ∑' j : ℤ × ℤ, S.cov m n (j.1, j.2, z)
/-- the perpendicular dissipation of the column, `𝒟_{mn}(k_∥) = μ_⊥ ∑_{k_⊥} k_⊥^{2q} ⟨g_{m,k} g*_{n,k}⟩` -/
noncomputable def columnLoss (z : ℤ) (m n : ℕ) : ℂ :=
  ∑' j : ℤ × ℤ, (P.muPerp * P.kperpSq (j.1, j.2, z) ^ P.q : ℝ) * S.cov m n (j.1, j.2, z)
/-- the power that the force puts into one mode: `Re Q_{nn}` from the noise, `Re ⟨g* f⟩` from the function `f` (its average over
one unit of time), with the weight `1 + τ_eff` on shell `0` -/
noncomputable def injectionMode (Q : ℕ → ℕ → Mode → ℂ) (n : ℕ) (k : Mode) : ℝ :=
  P.weight n k * ((Q n n k).re + ∫ t in Icc (0 : ℝ) 1, (∫ ω, conj (S.g t ω n k) * S.f t ω n k ∂S.μ).re)
/-- the total injected power `P_inj` of a force on the shells `n ≤ M` -/
noncomputable def injection (Q : ℕ → ℕ → Mode → ℂ) (M : ℕ) : ℝ := ∑ n ∈ Finset.range (M + 1), ∑' k, S.injectionMode Q n k
/-- the perpendicular dissipation `ε_{⊥,n}` of a shell, with the weight `1 + τ_eff` on shell `0` -/
noncomputable def weightedPerpLoss (n : ℕ) : ℝ :=
  ∑' k, P.weight n k * (P.muPerp * P.kperpSq k ^ P.q * ∫ ω, ‖S.g 0 ω n k‖ ^ 2 ∂S.μ)
/-- `Q_e^mod`: the total perpendicular dissipation `ε_⊥`, which the model assigns to the electrons -/
noncomputable def electronHeating : ℝ := ∑' n, S.weightedPerpLoss n
end Stationary
/-- the perpendicular trace `Tr Q_{mn}(k_∥) = ∑_{k_⊥} Q_{mn,k}` of the covariance of the noise -/
noncomputable def sourceTrace (Q : ℕ → ℕ → Mode → ℂ) (z : ℤ) (m n : ℕ) : ℂ := ∑' j : ℤ × ℤ, Q m n (j.1, j.2, z)

/-! ### The pull-back in physical space -/

/-- the drift velocity `u_⊥ = (-∂_y φ, ∂_x φ)` of a flute potential `φ(t, x_⊥)` -/
noncomputable def velocity (φ : ℝ → ℝ × ℝ → ℝ) (t : ℝ) (x : ℝ × ℝ) : ℝ × ℝ := (-fderiv ℝ (φ t) x (0, 1), fderiv ℝ (φ t) x (1, 0))
/-- `X(t; x_⊥)` are the trajectories of the drift velocity -/
def IsFlow (φ : ℝ → ℝ × ℝ → ℝ) (X : ℝ → ℝ × ℝ → ℝ × ℝ) : Prop :=
  (∀ x, X 0 x = x) ∧ ∀ t x, HasDerivAt (fun s => X s x) (velocity φ t (X t x)) t

open scoped InnerProductSpace in
/-- A trace-class operator, written as an absolutely convergent sum of rank-one operators: `T = ∑ⱼ ⟨bⱼ, ·⟩ aⱼ`,
`∑ⱼ ‖aⱼ‖ ‖bⱼ‖ < ∞`. -/
def IsTraceClass {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (T : H →L[ℂ] H) : Prop :=
  ∃ a b : ℕ → H, (Summable fun j => ‖a j‖ * ‖b j‖) ∧ ∀ x, HasSum (fun j => ⟪b j, x⟫_ℂ • a j) (T x)

/-! ### Passive advection by a flute flow -/

/-- A solution of the passive hierarchy (`τ_eff = 0`) for `t ≥ 0`, stationary or not, with a force that is white in time and has the
covariance `2 Q δ(t - t')`. The fields are those of `Stationary` and `Stationary.Forcing`, without the conditions on
fluxes and stationarity; the energy of each shell is bounded on bounded time intervals. -/
structure PassiveEvolution (ν : ℝ) (Q : ℕ → ℕ → Mode → ℂ) where
  Ω : Type
  [mΩ : MeasurableSpace Ω]
  μ : Measure Ω
  [prob : IsProbabilityMeasure μ]
  φ : ℝ → Ω → Mode → ℂ
  g : ℝ → Ω → ℕ → Mode → ℂ
  W : ℝ → Ω → ℕ → Mode → ℂ
  passive : P.tau = 0
  measurable_φ : ∀ k, Measurable fun z : ℝ × Ω => φ z.1 z.2 k
  measurable_g : ∀ m k, Measurable fun z : ℝ × Ω => g z.1 z.2 m k
  measurable_W : ∀ m k, Measurable fun z : ℝ × Ω => W z.1 z.2 m k
  real_φ : ∀ t ω k, φ t ω (-k) = conj (φ t ω k)
  real_g : ∀ t ω m k, g t ω m (-k) = conj (g t ω m k)
  /-- the hierarchy, integrated in time, for almost every realization -/
  equation : ∀ m k, ∀ᵐ ω ∂μ, ∀ t, 0 ≤ t →
    IntervalIntegrable (fun s => P.drift ν (φ s ω) (g s ω) 0 m k) volume 0 t ∧
    g t ω m k = g 0 ω m k + (∫ s in (0 : ℝ)..t, P.drift ν (φ s ω) (g s ω) 0 m k) + W t ω m k
  /-- finite energy on every Hermite shell, bounded on bounded time intervals -/
  finite_energy : ∀ m T, ∃ B : ℝ≥0, ∀ t, 0 ≤ t → t ≤ T → ∫⁻ ω, ∑' k, ‖g t ω m k‖ₑ ^ 2 ∂μ ≤ B
  /-- the regularity of the potential, in the mean, also with the energy of each shell -/
  regular : ∀ m T, ∫⁻ t in Icc 0 T, ∫⁻ ω,
    (∑' p, ENNReal.ofReal (P.kperpSq p) * ‖φ t ω p‖ₑ) * (1 + ∑' k, ‖g t ω m k‖ₑ ^ 2) ∂μ < ∞
  /-- the past, and noise that is white in time and independent of it -/
  𝓕 : ℝ → MeasurableSpace Ω
  𝓕_mono : Monotone 𝓕
  𝓕_le : ∀ t, 𝓕 t ≤ mΩ
  adapted_φ : ∀ t k, Measurable[𝓕 t] fun ω => φ t ω k
  adapted_g : ∀ t m k, Measurable[𝓕 t] fun ω => g t ω m k
  adapted_W : ∀ t m k, Measurable[𝓕 t] fun ω => W t ω m k
  noise_indep : ∀ t u, 0 ≤ t → t ≤ u →
    Indep (MeasurableSpace.comap (fun ω (x : ℕ × Mode) => W u ω x.1 x.2 - W t ω x.1 x.2) inferInstance) (𝓕 t) μ
  noise_memLp : ∀ t u m k, 0 ≤ t → t ≤ u → MemLp (fun ω => W u ω m k - W t ω m k) 2 μ
  noise_mean : ∀ t u m k, 0 ≤ t → t ≤ u → ∫ ω, (W u ω m k - W t ω m k) ∂μ = 0
  noise_cov : ∀ t u m n k, 0 ≤ t → t ≤ u →
    ∫ ω, (W u ω m k - W t ω m k) * conj (W u ω n k - W t ω n k) ∂μ = (2 * (u - t) : ℝ) * Q m n k

attribute [instance] PassiveEvolution.mΩ PassiveEvolution.prob

namespace PassiveEvolution
variable {P} {ν : ℝ} {Q : ℕ → ℕ → Mode → ℂ} (E : P.PassiveEvolution ν Q)
/-- the perpendicular-integrated covariance `𝒞_{mn}(t, k_∥) = ∑_{k_⊥} ⟨g_{m,k}(t) g*_{n,k}(t)⟩` at `k_∥ = 2π z / L_∥` -/
noncomputable def column (z : ℤ) (t : ℝ) (m n : ℕ) : ℂ :=
  ∑' j : ℤ × ℤ, ∫ ω, E.g t ω m (j.1, j.2, z) * conj (E.g t ω n (j.1, j.2, z)) ∂E.μ
end PassiveEvolution
end Plasma

/-! ## Part II. The ladder -/

section LadderDefs
open scoped ComplexOrder
/-- The constants: `ω₀ = k₀ v_th`, the drainage `γ_⊥`, the collision frequency `ν` with its exponent `p`, the injection `Q₀` per
branch, and the number `M` of shells. -/
structure Ladder where
  omega : ℝ
  gamma : ℝ
  nu : ℝ
  p : ℕ
  Q : ℝ
  M : ℕ∞

namespace Ladder
/-- The standing assumptions of Theorem 3.3, the **admissible** constants: `ω₀, Q₀ > 0`, `γ_⊥, ν ≥ 0`, `γ_⊥ + ν > 0`, `p, M ≥ 1`, and `M ≥ 2` if `γ_⊥ = 0`. -/
structure Admissible (L : Ladder) : Prop where
  omega_pos : 0 < L.omega
  gamma_nonneg : 0 ≤ L.gamma
  nu_nonneg : 0 ≤ L.nu
  sink : 0 < L.gamma + L.nu
  p_pos : 0 < L.p
  Q_pos : 0 < L.Q
  size : 1 ≤ L.M ∧ (L.gamma = 0 → 2 ≤ L.M)

variable (L : Ladder)
/-- the damping rate `γ_⊥ + ν m^p` of shell `m` -/
def damping (m : ℕ) : ℝ := L.gamma + L.nu * (m : ℝ) ^ L.p

/-- the streaming coefficient `ω₀ √m` between the shells `m - 1` and `m`, zero when `m` is outside the truncation -/
noncomputable def link (m : ℕ) : ℝ := if (m : ℕ∞) < L.M then L.omega * √(m : ℝ) else 0
/-- `(S ψ)_m = ω₀ (√(m+1) ψ_{m+1} - √m ψ_{m-1})` -/
noncomputable def stream (ψ : ℕ → ℂ) (m : ℕ) : ℂ := L.link (m + 1) * ψ (m + 1) - L.link m * ψ (m - 1)
/-- `(L X + X Lᵀ)_{mn}` with `L = S + diag(γ_⊥ + ν m^p)` -/
noncomputable def lyapunov (X : ℕ → ℕ → ℂ) (m n : ℕ) : ℂ :=
  L.stream (fun j => X j n) m + L.stream (fun j => X m j) n + (L.damping m + L.damping n : ℝ) * X m n
/-- the source `2 Q = 2 diag(Q₀, 0, …)` -/
noncomputable def source (m n : ℕ) : ℂ := if m = 0 ∧ n = 0 then ((2 * L.Q : ℝ) : ℂ) else 0
/-- the matrix has no entries outside the truncation -/
def Inside (X : ℕ → ℕ → ℂ) : Prop := ∀ m n : ℕ, ¬ ((m : ℕ∞) < L.M ∧ (n : ℕ∞) < L.M) → X m n = 0
/-- A covariance matrix of finite energy: Hermitian, positive semidefinite, finite trace. -/
structure IsCovariance (C : ℕ → ℕ → ℂ) : Prop where
  posSemidef : Matrix.PosSemidef (Matrix.of C)
  finite_trace : Summable fun m => (C m m).re
  inside : L.Inside C

/-- The closed equations for the covariance `C` and the cross-covariance `K`,
`L C + C Lᵀ - γ₁ (P K† + K P) = 2 Q` and `L_s K + K L_sᵀ = γ₁ (P Cᵀ - C P)`, with `P = diag((-1)^m)`, the rate `r = 1 / τ_c` and
`L_s = L + (r - i ω_p) / 2`. The rate `r = 0` is the frozen eddy, `τ_c = ∞`. -/
def ShapiroLoginov (γ₁ r ωp : ℝ) (C K : ℕ → ℕ → ℂ) : Prop :=
  (∀ m n, L.lyapunov C m n - γ₁ * ((-1) ^ m * conj (K n m) + K m n * (-1) ^ n) = L.source m n) ∧
  ∀ m n, L.lyapunov K m n + (r - Complex.I * ωp) * K m n = γ₁ * ((-1) ^ m * C n m - C m n * (-1) ^ n)

/-- the white-noise (Kraichnan) equation `L C + C Lᵀ + 2 D (C - P C P) = 2 Q` -/
def Kraichnan (D : ℝ) (C : ℕ → ℕ → ℂ) : Prop :=
  ∀ m n, L.lyapunov C m n + 2 * D * (C m n - (-1) ^ m * C m n * (-1) ^ n) = L.source m n
/-- the forward (`s = 1`) and backward (`s = -1`) flux `ω₀ √(m+1) ⟨|(g̃_m ± g̃_{m+1}) / 2|²⟩` of a covariance matrix, `0` if `m + 1 ≥ M` -/
noncomputable def channel (s : ℤˣ) (C : ℕ → ℕ → ℂ) (m : ℕ) : ℝ :=
  L.link (m + 1) * (((C m m).re + (C (m + 1) (m + 1)).re + 2 * (s : ℤ) * (C m (m + 1)).re) / 4)
/-- the echo-reflection ratio `R_{m+1/2} = Γ⁻ / Γ⁺` -/
noncomputable def reflection (C : ℕ → ℕ → ℂ) (m : ℕ) : ℝ := L.channel (-1) C m / L.channel 1 C m
/-- the fraction `f_coll = ε_v / Q₀` of the injected power that goes into collisional heating -/
noncomputable def collisionalFraction (C : ℕ → ℕ → ℂ) : ℝ := (∑' m : ℕ, L.nu * (m : ℝ) ^ L.p * (C m m).re) / L.Q
/-- the drift of the branch `s = ±1`: `-(L - s i ω_p / 2) ĝ_s - i γ₁ ξ P ĝ_{-s}` -/
noncomputable def drift (γ₁ ωp : ℝ) (s : ℤˣ) (ξ : ℝ) (g : ℤˣ → ℕ → ℂ) (m : ℕ) : ℂ :=
  -(L.stream (g s) m + L.damping m * g s m - (s : ℤ) * Complex.I * (ωp / 2) * g s m) -
    Complex.I * γ₁ * ξ * ((-1) ^ m * g (-s) m)

/-- A solution of the two-mode system with stationary second moments, also those weighted with `ξ`, and finite energy. The noise acts on shell `0` of each branch
and enters through its time integral `W`. The past of the system is the filtration `𝓕`. -/
structure TwoMode (γ₁ r ωp : ℝ) where
  Ω : Type
  [mΩ : MeasurableSpace Ω]
  μ : Measure Ω
  [prob : IsProbabilityMeasure μ]
  g : ℝ → Ω → ℤˣ → ℕ → ℂ
  ξ : ℝ → Ω → ℝ
  W : ℝ → Ω → ℤˣ → ℂ
  measurable_g : ∀ s m, Measurable fun z : ℝ × Ω => g z.1 z.2 s m
  measurable_ξ : Measurable fun z : ℝ × Ω => ξ z.1 z.2
  measurable_W : ∀ s, Measurable fun z : ℝ × Ω => W z.1 z.2 s
  /-- the shells outside the truncation are empty -/
  inside : ∀ t ω s (m : ℕ), ¬ (m : ℕ∞) < L.M → g t ω s m = 0
  /-- the stochastic equation, integrated in time -/
  equation : ∀ s (m : ℕ), (m : ℕ∞) < L.M → ∀ᵐ ω ∂μ, ∀ t, 0 ≤ t →
    IntervalIntegrable (fun u => L.drift γ₁ ωp s (ξ u ω) (g u ω) m) volume 0 t ∧
    g t ω s m = g 0 ω s m + (∫ u in (0 : ℝ)..t, L.drift γ₁ ωp s (ξ u ω) (g u ω) m) + if m = 0 then W t ω s else 0
  /-- the past -/
  𝓕 : ℝ → MeasurableSpace Ω
  𝓕_mono : Monotone 𝓕
  𝓕_le : ∀ t, 𝓕 t ≤ mΩ
  adapted_g : ∀ t s m, Measurable[𝓕 t] fun ω => g t ω s m
  adapted_ξ : ∀ t, Measurable[𝓕 t] (ξ t)
  adapted_W : ∀ t s, Measurable[𝓕 t] fun ω => W t ω s
  /-- symmetric two-state Markov switching with autocorrelation `exp (-r |t - t'|)` -/
  telegraph : ∀ t ω, ξ t ω = 1 ∨ ξ t ω = -1
  telegraph_mean : ∀ t, ∫ ω, ξ t ω ∂μ = 0
  telegraph_markov : ∀ t u, 0 ≤ t → t ≤ u → μ[ξ u | 𝓕 t] =ᵐ[μ] fun ω => Real.exp (-r * (u - t)) * ξ t ω
  /-- the noise is white in time, independent of the past and of the whole switching process, with `⟨f f*⟩ = 2 Q₀ δ` per branch and no correlation between the two branches -/
  noise_indep : ∀ t u, 0 ≤ t → t ≤ u →
    Indep (MeasurableSpace.comap (fun ω s => W u ω s - W t ω s) inferInstance)
      (𝓕 t ⊔ ⨆ v, MeasurableSpace.comap (ξ v) inferInstance) μ
  noise_memLp : ∀ t u s, 0 ≤ t → t ≤ u → MemLp (fun ω => W u ω s - W t ω s) 2 μ
  noise_mean : ∀ t u s, 0 ≤ t → t ≤ u → ∫ ω, (W u ω s - W t ω s) ∂μ = 0
  noise_cov : ∀ t u s s', 0 ≤ t → t ≤ u →
    ∫ ω, (W u ω s - W t ω s) * conj (W u ω s' - W t ω s') ∂μ = if s = s' then ((2 * L.Q * (u - t) : ℝ) : ℂ) else 0
  /-- finite energy, and second moments that do not depend on time -/
  finite_energy : ∀ s, ∫⁻ ω, ∑' m, ‖g 0 ω s m‖ₑ ^ 2 ∂μ < ∞
  stationary_energy : ∀ t s m, 0 ≤ t → ∫⁻ ω, ‖g t ω s m‖ₑ ^ 2 ∂μ = ∫⁻ ω, ‖g 0 ω s m‖ₑ ^ 2 ∂μ
  stationary : ∀ t s s' m n, 0 ≤ t → ∫ ω, g t ω s m * conj (g t ω s' n) ∂μ = ∫ ω, g 0 ω s m * conj (g 0 ω s' n) ∂μ
  stationary_ξ : ∀ t s s' m n, 0 ≤ t →
    ∫ ω, ξ t ω * (g t ω s m * conj (g t ω s' n)) ∂μ = ∫ ω, ξ 0 ω * (g 0 ω s m * conj (g 0 ω s' n)) ∂μ

attribute [instance] TwoMode.mΩ TwoMode.prob

namespace TwoMode
variable {L} {γ₁ r ωp : ℝ} (T : L.TwoMode γ₁ r ωp)
/-- the covariance `⟨ĝ_s ĝ_s†⟩` of one branch -/
noncomputable def covariance (s : ℤˣ) (m n : ℕ) : ℂ := ∫ ω, T.g 0 ω s m * conj (T.g 0 ω s n) ∂T.μ
/-- the noise-weighted cross-covariance `K = i ⟨ξ ĝ₊ ĝ₋†⟩` -/
noncomputable def cross (m n : ℕ) : ℂ := Complex.I * ∫ ω, T.ξ 0 ω * (T.g 0 ω 1 m * conj (T.g 0 ω (-1) n)) ∂T.μ
end TwoMode

/-! ### The parity-reduced operator and the frozen eddy -/

/-- the entries with `m + n` even -/
def evenPart (X : ℕ → ℕ → ℂ) (m n : ℕ) : ℂ := if Even (m + n) then X m n else 0
/-- the entries with `m + n` odd -/
def oddPart (X : ℕ → ℕ → ℂ) (m n : ℕ) : ℂ := if Even (m + n) then 0 else X m n
/-- the odd entries that belong to the even part `X`: `-(S X - X S)_{mn} / (d_m + d_n)` with `d_m = γ_⊥ + ν m^p + 2 D` -/
noncomputable def oddFrom (L : Ladder) (D : ℝ) (X : ℕ → ℕ → ℂ) (m n : ℕ) : ℂ :=
  -(L.stream (fun j => X j n) m + L.stream (fun j => X m j) n) / ((L.damping m + 2 * D + (L.damping n + 2 * D) : ℝ) : ℂ)
/-- the parity-reduced operator on the even entries -/
noncomputable def reduced (L : Ladder) (D : ℝ) (X : ℕ → ℕ → ℂ) (m n : ℕ) : ℂ :=
  (L.damping m + L.damping n : ℝ) * X m n + L.stream (fun j => L.oddFrom D X j n) m + L.stream (fun j => L.oddFrom D X m j) n

variable (L : Ladder)
/-- the undamped generator `H = S + i γ₁ P` on sequences -/
noncomputable def generator (γ₁ : ℝ) (ψ : ℕ → ℂ) (m : ℕ) : ℂ := L.stream ψ m + Complex.I * γ₁ * ((-1) ^ m * ψ m)

/-- the streaming part `A = diag(S - i ω_p / 2, S + i ω_p / 2)` of the doubled generator -/
noncomputable def doubledStream (ωp : ℝ) (ψ : ℤˣ → ℕ → ℂ) (s : ℤˣ) (m : ℕ) : ℂ :=
  L.stream (ψ s) m - (s : ℤ) * Complex.I * (ωp / 2) * ψ s m
/-- the doubled generator `G = A + i γ₁ P σ_x` in the co-rotating frame -/
noncomputable def doubledGenerator (γ₁ ωp : ℝ) (ψ : ℤˣ → ℕ → ℂ) (s : ℤˣ) (m : ℕ) : ℂ :=
  L.doubledStream ωp ψ s m + Complex.I * γ₁ * ((-1) ^ m * ψ (-s) m)
/-- `z` is in the resolvent set of `H = S + i γ₁ P` on its maximal domain in `ℓ²`: `H - z` is a bijection onto `ℓ²` with a bounded
inverse. -/
def InResolvent (γ₁ : ℝ) (z : ℂ) : Prop :=
  ∃ c : ℝ, ∀ y : lp (fun _ : ℕ => ℂ) 2, (∃! x : lp (fun _ : ℕ => ℂ) 2, ∀ m, L.generator γ₁ x m - z * x m = y m) ∧
    ∀ x : lp (fun _ : ℕ => ℂ) 2, (∀ m, L.generator γ₁ x m - z * x m = y m) → ‖x‖ ≤ c * ‖y‖
end Ladder

/-! ### The collisionless white-noise solution -/

/-- `λ = 2 √(γ (γ + 2 D)) / ω₀` -/
noncomputable def decayRate (ω₀ γ D : ℝ) : ℝ := 2 * √(γ * (γ + 2 * D)) / ω₀
/-- `R_∞ = D / (γ + D + √(γ (γ + 2 D)))` -/
noncomputable def limitReflection (γ D : ℝ) : ℝ := D / (γ + D + √(γ * (γ + 2 * D)))
/-- `ρ(x) = A₊ e^(-λx)` for `x > 0` and `A₋ e^(λx)` for `x < 0`, with `A₊ = 1 / (ω₀ (1 - R_∞))` and `A₋ = R_∞ A₊` -/
noncomputable def kineticDensity (ω₀ γ D x : ℝ) : ℝ :=
  if 0 < x then 1 / (ω₀ * (1 - limitReflection γ D)) * Real.exp (-decayRate ω₀ γ D * x)
  else limitReflection γ D / (ω₀ * (1 - limitReflection γ D)) * Real.exp (decayRate ω₀ γ D * x)
/-- `v_m(x) = e^(-x²/2) x^m / √m!` -/
noncomputable def hermiteWave (m : ℕ) (x : ℝ) : ℝ := Real.exp (-x ^ 2 / 2) * x ^ m / √(m.factorial : ℝ)
/-- the closed form `C_{mn} = 2 Q₀ ∫ ρ v_m v_n` -/
noncomputable def closedForm (ω₀ γ D Q : ℝ) (m n : ℕ) : ℝ :=
  2 * Q * ∫ x, kineticDensity ω₀ γ D x * hermiteWave m x * hermiteWave n x
/-- `ω₀ ρ' + 2 γ ρ + 2 D (ρ(x) - ρ(-x)) = δ(x)` in the sense of distributions, tested with all smooth functions of
compact support -/
def KineticEquation (ω₀ γ D : ℝ) (ρ : ℝ → ℝ) : Prop :=
  ∀ ψ : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ → HasCompactSupport ψ →
    ∫ x, ρ x * (-ω₀ * deriv ψ x + 2 * γ * ψ x + 2 * D * (ψ x - ψ (-x))) = ψ 0

/-- the Touchard coefficient `c_p(D, γ)` of the small-`ν` heating law -/
noncomputable def touchard (ω₀ γ D : ℝ) (p : ℕ) : ℝ :=
  2 / ω₀ * √(1 + 2 * D / γ) *
    ∑ k ∈ Finset.Icc 1 p, (Nat.stirlingSecond p k : ℝ) * ((2 * k).factorial : ℝ) / decayRate ω₀ γ D ^ (2 * k + 1)

/-- the weight `w_k = S(p, k) (2k)! λ₀^(-(2k+1))` with `λ₀ = 2 γ / ω₀` -/
noncomputable def touchardWeight (ω₀ γ : ℝ) (p k : ℕ) : ℝ :=
  (Nat.stirlingSecond p k : ℝ) * ((2 * k).factorial : ℝ) / (2 * γ / ω₀) ^ (2 * k + 1)
end LadderDefs

/-! ## Theorem 3.1
The fields in part (1) are measurable. In parts (2) and (3) `ν ≥ 0`, the solutions are those of `Stationary`, no shell above `M_F` (in Lean `M`) is forced (`ForcedUpTo`),
no flux escapes at `m → ∞` (`NoUpperFlux`), and every shell `m` of a balance is at least `max(M_F, m_min)`, where `m_min = 1` if `τ ≠ 0` and `m_min = 0` if `τ = 0`. -/

namespace Plasma
variable (P : Plasma) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {u : Ω → ℕ → Mode → ℂ}
/-- **Theorem 3.1 (1), first half.** The parallelogram sum of the forward and backward fluxes holds in `[0, ∞]`. -/
theorem channel_add_channel (hu : ∀ m k, Measurable fun ω => u ω m k) (m : ℕ) :
    P.channel μ u 1 m + P.channel μ u (-1) m =
      ENNReal.ofReal (1 / 2 * P.vth * √(m + 1 : ℝ)) * (P.parallelVariance μ u m + P.parallelVariance μ u (m + 1)) := by sorry

/-- **Theorem 3.1 (1), second half.** If the adjacent variances weighted with `|k_∥|` are finite, both channels are finite, the
flux sum converges absolutely, and the flux is the difference of the channels. -/
theorem flux_eq_channel_sub (hu : ∀ m k, Measurable fun ω => u ω m k) (m : ℕ)
    (hfin : P.parallelVariance μ u m + P.parallelVariance μ u (m + 1) < ∞) :
    P.channel μ u 1 m < ∞ ∧ P.channel μ u (-1) m < ∞ ∧ Summable (P.fluxMode μ u m) ∧
      P.flux μ u m = (P.channel μ u 1 m).toReal - (P.channel μ u (-1) m).toReal := by sorry
end Plasma
namespace Plasma
variable {P : Plasma}
namespace Stationary
variable {ν : ℝ} (S : P.Stationary ν)
/-- **Theorem 3.1 (2), the tail balance.** Above the forced shells (and from `m = 1` on if `τ ≠ 0`), without flux at `m → ∞`, the collisional heating and the
perpendicular dissipation add up to the flux through `m + 1/2`. All sums converge. -/
theorem tail_balance (hν : 0 ≤ ν) {M m : ℕ} (hF : S.ForcedUpTo M) (hup : S.NoUpperFlux) (hm : max M P.mMin ≤ m) :
    Summable (fun j => P.heating S.μ (S.g 0) ν (m + 1 + j)) ∧ Summable (fun j => P.perpLoss S.μ (S.g 0) (m + 1 + j)) ∧
      S.heatingAbove m + S.perpLossAbove m = P.flux S.μ (S.g 0) m := by sorry

/-- **Theorem 3.1 (2), the reflection ratio.** Above the forced shells (and from `m = 1` on if `τ ≠ 0`), with finite channels, `Γ⁺ > 0` and no
flux at `m → ∞`, the tail loses `Γ⁺ (1 - R)`, `0 ≤ R ≤ 1`. -/
theorem tail_balance_reflection (hν : 0 ≤ ν) {M m : ℕ} (hF : S.ForcedUpTo M) (hup : S.NoUpperFlux) (hm : max M P.mMin ≤ m)
    (hfin : P.parallelVariance S.μ (S.g 0) m + P.parallelVariance S.μ (S.g 0) (m + 1) < ∞) :
    S.heatingAbove m + S.perpLossAbove m = (P.channel S.μ (S.g 0) 1 m).toReal - (P.channel S.μ (S.g 0) (-1) m).toReal ∧
      (0 < P.channel S.μ (S.g 0) 1 m → P.reflection S.μ (S.g 0) m ∈ Icc 0 1 ∧
        S.heatingAbove m + S.perpLossAbove m = (P.channel S.μ (S.g 0) 1 m).toReal * (1 - P.reflection S.μ (S.g 0) m)) := by sorry

section Limit
variable {ι : Type*} {l : Filter ι} {ν : ι → ℝ} (S : ∀ i, P.Stationary (ν i))
/-- **Theorem 3.1 (2), the anomalous dissipation.** For a family of solutions with `ν → 0+`, bounded low-order energy and no flux at
`m → ∞`, the sum that gives the total heating converges, the heating of the low shells vanishes, and the total collisional heating
has the same limit as `Γ_{m+1/2} - ε_{⊥,>m}`, and also as `Γ⁺ - Γ⁻ - ε_{⊥,>m}` when the channels are finite: if one limit exists, so does the other. -/
theorem anomalous_dissipation (hν : Tendsto ν l (𝓝[>] 0)) {M m : ℕ} (hF : ∀ i, (S i).ForcedUpTo M) (hup : ∀ i, (S i).NoUpperFlux)
    (hm : max M P.mMin ≤ m) (hb : ∃ B, ∀ᶠ i in l, ∀ n ≤ m, shellVariance (S i).μ ((S i).g 0) n ≤ B) :
    (∀ᶠ i in l, Summable (P.heating (S i).μ ((S i).g 0) (ν i))) ∧ Tendsto (fun i => (S i).heatingUpTo m) l (𝓝 0) ∧
    (∀ e : ℝ, Tendsto (fun i => (S i).heatingTotal) l (𝓝 e) ↔
      Tendsto (fun i => P.flux (S i).μ ((S i).g 0) m - (S i).perpLossAbove m) l (𝓝 e)) ∧
    ((∀ᶠ i in l, P.parallelVariance (S i).μ ((S i).g 0) m + P.parallelVariance (S i).μ ((S i).g 0) (m + 1) < ∞) →
      ∀ e : ℝ, Tendsto (fun i => (S i).heatingTotal) l (𝓝 e) ↔
        Tendsto (fun i => (P.channel (S i).μ ((S i).g 0) 1 m).toReal - (P.channel (S i).μ ((S i).g 0) (-1) m).toReal -
          (S i).perpLossAbove m) l (𝓝 e)) := by sorry

/-- **Theorem 3.1 (3), the velocity-space Onsager criterion.** If the low-order energy is bounded and
`∑_k |k_∥| ⟨|g_{m,k}|²⟩ ≤ C m^(-α)` for all `m ≥ m₀` with some `α > 1/2`, uniformly as `ν → 0+`, for one `m₀ ≥ max(M_F, m_min, 1)`, then the collisional heating
tends to zero (as a convergent sum over the shells). -/
theorem onsager_criterion (hν : Tendsto ν l (𝓝[>] 0)) {M m₀ : ℕ} (hF : ∀ i, (S i).ForcedUpTo M) (hup : ∀ i, (S i).NoUpperFlux)
    (hm₀ : max (max M P.mMin) 1 ≤ m₀) (hb : ∀ m ≥ m₀, ∃ B, ∀ᶠ i in l, ∀ n ≤ m, shellVariance (S i).μ ((S i).g 0) n ≤ B)
    {C α : ℝ} (hα : 1 / 2 < α)
    (hrough : ∀ᶠ i in l, ∀ m ≥ m₀, P.parallelVariance (S i).μ ((S i).g 0) m ≤ ENNReal.ofReal (C * (m : ℝ) ^ (-α))) :
    (∀ᶠ i in l, Summable (P.heating (S i).μ ((S i).g 0) (ν i))) ∧ Tendsto (fun i => (S i).heatingTotal) l (𝓝 0) := by sorry

/-- **Theorem 3.1 (3), the consequence.** If the low-order energy is bounded for every `m` and the collisional heating does
not tend to zero as `ν → 0+`, then the roughness bound fails for every `α > 1/2`, every constant and every starting shell
`m₀ ≥ max(M_F, m_min, 1)`. -/
theorem anomaly_needs_roughness (hν : Tendsto ν l (𝓝[>] 0)) {M : ℕ} (hF : ∀ i, (S i).ForcedUpTo M) (hup : ∀ i, (S i).NoUpperFlux)
    (hb : ∀ m, ∃ B, ∀ᶠ i in l, ∀ n ≤ m, shellVariance (S i).μ ((S i).g 0) n ≤ B)
    (hanom : ¬ Tendsto (fun i => (S i).heatingTotal) l (𝓝 0)) {C α : ℝ} (hα : 1 / 2 < α) {m₀ : ℕ} (hm₀ : max (max M P.mMin) 1 ≤ m₀) :
    ∃ᶠ i in l, ∃ m ≥ m₀, ENNReal.ofReal (C * (m : ℝ) ^ (-α)) < P.parallelVariance (S i).μ ((S i).g 0) m := by sorry
end Limit
end Stationary
end Plasma

/-! ## Theorem 3.2
Statements on the bracket need that its sums converge absolutely. In the theorems on passive flute flows `τ_eff = 0`, the potential has only modes with `p_∥ = 0`,
no part of the force is a function, and the white-in-time force has a finite perpendicular trace of `Q` at `k_∥`. -/

section
open scoped InnerProductSpace
namespace Plasma
variable (P : Plasma)
/-- **Theorem 3.2 (1).** The parity operator is unitary and Hermitian on `ℓ²`, `P² = 1`, and it anticommutes with the streaming. The
Hermitian symmetry is stated for square summable sequences, the rest entry by entry. -/
theorem chiral_anticommutation (k : Mode) :
    (∀ ψ, parity (parity ψ) = ψ) ∧ (∀ ψ m, parity (P.streaming k ψ) m + P.streaming k (parity ψ) m = 0) ∧
    (∀ ψ m, ‖parity ψ m‖ = ‖ψ m‖) ∧ ∀ ψ χ : ℕ → ℂ, (Summable fun m => ‖ψ m‖ ^ 2) → (Summable fun m => ‖χ m‖ ^ 2) →
      ∑' m, conj (parity ψ m) * χ m = ∑' m, conj (ψ m) * parity χ m := by sorry

/-- **Theorem 3.2 (2), the three classes of triads.** For `k_∥ ≠ 0` and an absolutely convergent bracket the rotated bracket splits into the same-sign part, the
sign-flipping part with the factor `(-1)^m`, and the part that comes from the flute modes. -/
theorem triad_split {k : Mode} (hk : P.kpar k ≠ 0) (φ : Mode → ℂ) (g : ℕ → Mode → ℂ) (m : ℕ)
    (hs : Summable fun p => (P.coupling p (k - p) : ℂ) * φ p * g m (k - p)) :
    (Complex.I * (SignType.sign (P.kpar k) : ℝ)) ^ m * P.advection φ (g m) k =
      P.same φ (P.rotated g m) k + (-1) ^ m * P.flip φ (P.rotated g m) k + P.fluteToKinetic φ g m k := by sorry

/-- **Theorem 3.2 (2), the sectors.** Same-sign triads preserve the components `g̃^±`, sign-flipping triads exchange them. -/
theorem triad_sectors (φ : Mode → ℂ) (g : ℕ → Mode → ℂ) (m : ℕ) (k : Mode) (s : ℤˣ)
    (h0 : Summable fun p => (P.coupling p (k - p) : ℂ) * φ p * P.rotated g m (k - p))
    (h1 : Summable fun p => (P.coupling p (k - p) : ℂ) * φ p * P.rotated g (m + 1) (k - p)) :
    (P.same φ (P.rotated g m) k + (s : ℤ) * P.same φ (P.rotated g (m + 1)) k) / 2 = P.same φ (P.polarized s g m) k ∧
    ((-1) ^ m * P.flip φ (P.rotated g m) k + (s : ℤ) * ((-1) ^ (m + 1) * P.flip φ (P.rotated g (m + 1)) k)) / 2 =
      (-1) ^ m * P.flip φ (P.polarized (-s) g m) k := by sorry

/-- **Theorem 3.2 (4), the bandwidth barrier.** If `φ` has no modes with `|p_∥| > K`, then above `K` there are neither sign-flipping
triads nor triads that start from a flute mode. -/
theorem bandwidth_barrier {φ : Mode → ℂ} {K : ℝ} (hφ : ∀ p, K < |P.kpar p| → φ p = 0) {k : Mode} (hk : K < |P.kpar k|) :
    (∀ w, P.flip φ w k = 0) ∧ ∀ g m, P.fluteToKinetic φ g m k = 0 := by sorry
end Plasma
namespace Plasma
variable {P : Plasma}
/-- **Theorem 3.2 (3), uniqueness.** For `κ ≠ 0` and `ν > 0` the covariance equation of the linear 1D hierarchy has at most one
square-summable solution. -/
theorem landau_unique {ν κ : ℝ} (hν : 0 < ν) (hκ : κ ≠ 0) {q C C' : ℕ → ℕ → ℂ} (h : P.LandauCovariance ν κ q C)
    (h' : P.LandauCovariance ν κ q C') (hC : Summable fun x : ℕ × ℕ => ‖C x.1 x.2‖ ^ 2)
    (hC' : Summable fun x : ℕ × ℕ => ‖C' x.1 x.2‖ ^ 2) : C = C' := by sorry

/-- **Theorem 3.2 (3), no conversion.** For a flute potential and `k_∥ ≠ 0` the sign-flipping part of the bracket and the part from
the flute modes vanish identically, for every `μ_⊥ ≥ 0`. So the bracket maps the forward component to the forward component and the
backward one to the backward one: `(N[φ, g])^±_{m+1/2} = N^same[φ, g̃^±_{m+1/2}]`. -/
theorem flute_no_conversion {φ : Mode → ℂ} (hφ : P.IsFlute φ) {k : Mode} (hk : P.kpar k ≠ 0) :
    (∀ w, P.flip φ w k = 0) ∧ (∀ g m, P.fluteToKinetic φ g m k = 0) ∧
    ∀ g : ℕ → Mode → ℂ, (∀ n, Summable fun p => (P.coupling p (k - p) : ℂ) * φ p * g n (k - p)) →
      ∀ (s : ℤˣ) (m : ℕ), P.polarized s (fun n => P.advection φ (g n)) m k = P.same φ (P.polarized s g m) k := by sorry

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
    P.LandauCovariance ν (P.kpar (0, 0, z)) (fun m n => sourceTrace Q z m n - S.columnLoss z m n) (S.column z) := by sorry

/-- **Theorem 3.2 (3), comparison with the linear 1D problem.** Let `μ_⊥ = 0`, `ν > 0`, `k_∥ ≠ 0`, and let the total free energy at
`k_∥` be finite. If `C` is the square-summable stationary covariance of the linear 1D hierarchy without advection, driven by the
perpendicular trace of the source, then the passive flute problem has the same covariance `𝒞_{mn}(k_∥) = C_{mn}`. So its shell
energies and its fluxes `Γ^±_{m+1/2}(k_∥) = |k_∥| v_th √(m+1) (C_mm + C_{m+1,m+1} ± 2 sgn(k_∥) Im C_{m,m+1}) / 4` are those of the linear problem. -/
theorem flute_linear (S : P.Stationary ν) (hν : 0 < ν) (hτ : P.tau = 0) (hμ : P.muPerp = 0) (hφ : ∀ t ω, P.IsFlute (S.φ t ω))
    (hf : ∀ t ω m k, S.f t ω m k = 0) {Q : ℕ → ℕ → Mode → ℂ} (F : S.Forcing Q) {z : ℤ} (hz : z ≠ 0)
    (hQ : ∀ m, Summable fun j : ℤ × ℤ => (Q m m (j.1, j.2, z)).re) (hE : Summable fun m => shellVariance S.μ (slice z (S.g 0)) m)
    {C : ℕ → ℕ → ℂ} (hC : P.LandauCovariance ν (P.kpar (0, 0, z)) (sourceTrace Q z) C) (sC : Summable fun x : ℕ × ℕ => ‖C x.1 x.2‖ ^ 2) :
    S.column z = C ∧ (∀ m, (shellVariance S.μ (slice z (S.g 0)) m : ℂ) = C m m) ∧
      ∀ (s : ℤˣ) (m : ℕ), P.channel S.μ (slice z (S.g 0)) s m = ENNReal.ofReal (|P.kpar (0, 0, z)| * P.vth * √(m + 1 : ℝ) *
        (((C m m).re + (C (m + 1) (m + 1)).re + 2 * (s : ℤ) * (SignType.sign (P.kpar (0, 0, z)) : ℝ) * (C m (m + 1)).im) / 4)) := by sorry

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
      (0 < P.channel S.μ (slice z (S.g 0)) 1 m → P.reflection S.μ (slice z (S.g 0)) m = P.reflection S'.μ (slice z (S'.g 0)) m) := by sorry
end Stationary
end Plasma
namespace Plasma
namespace PassiveEvolution
variable {P : Plasma} {ν : ℝ} {Q : ℕ → ℕ → Mode → ℂ} (E : P.PassiveEvolution ν Q)
include E in

/-- **Theorem 3.2 (3), the closed evolution.** Under passive advection by an arbitrary flute flow, with `μ_⊥ = 0`, the
perpendicular-integrated covariance obeys the equation of the linear 1D hierarchy without advection,
`∂_t 𝒞_{mn} = -i k_∥ v_th (√(m+1) 𝒞_{m+1,n} + √m 𝒞_{m-1,n}) + i k_∥ v_th (√(n+1) 𝒞_{m,n+1} + √n 𝒞_{m,n-1}) - (ν_m + ν_n) 𝒞_{mn} + 2 Tr Q_{mn}`,
here integrated over the time interval `[0, T]`, `T ≥ 0`. No stationarity is assumed. -/
theorem column_evolution (hμ : P.muPerp = 0) (hφ : ∀ t ω, P.IsFlute (E.φ t ω)) {z : ℤ}
    (hQ : ∀ m, Summable fun j : ℤ × ℤ => (Q m m (j.1, j.2, z)).re) (m n : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable (fun t => E.column z t m n) volume 0 T ∧
    E.column z T m n = E.column z 0 m n + 2 * T * sourceTrace Q z m n + ∫ t in (0 : ℝ)..T,
      (-(Complex.I * (P.kpar (0, 0, z) * P.vth : ℝ) * ((√(m + 1 : ℝ) : ℝ) * E.column z t (m + 1) n + (√(m : ℝ) : ℝ) * E.column z t (m - 1) n))
        + Complex.I * (P.kpar (0, 0, z) * P.vth : ℝ) * ((√(n + 1 : ℝ) : ℝ) * E.column z t m (n + 1) + (√(n : ℝ) : ℝ) * E.column z t m (n - 1))
        - (P.nuM ν m + P.nuM ν n : ℝ) * E.column z t m n) := by sorry
end PassiveEvolution
end Plasma
namespace Plasma
variable (P : Plasma)
/-- **Theorem 3.2 (3), the pull-back removes the advection.** At one `k_∥ = κ`, with `μ_⊥ = 0`, `τ_eff = 0` and a potential
that is differentiable in space, let `g`, differentiable in time and space together, solve the hierarchy with advection by the flow. Then `g^L(t, x) = g(t, X(t; x))` solves the
linear 1D hierarchy at each point `x`, driven by the pulled-back force `F^L(t, x) = F(t, X(t; x))`. -/
theorem pullback_landau {ν κ : ℝ} {φ : ℝ → ℝ × ℝ → ℝ} {X : ℝ → ℝ × ℝ → ℝ × ℝ} (hφ : ∀ t, Differentiable ℝ (φ t)) (hX : IsFlow φ X)
    {g F : ℝ → ℕ → ℝ × ℝ → ℂ}
    (hg : ∀ m, Differentiable ℝ fun z : ℝ × (ℝ × ℝ) => g z.1 m z.2)
    (heq : ∀ t m x, deriv (fun s => g s m x) t + fderiv ℝ (g t m) x (velocity φ t x)
      + Complex.I * (κ * P.vth : ℝ) * ((√(m + 1 : ℝ) : ℝ) * g t (m + 1) x + (√(m : ℝ) : ℝ) * g t (m - 1) x)
      = -(P.nuM ν m : ℝ) * g t m x + F t m x) (t : ℝ) (m : ℕ) (x : ℝ × ℝ) :
    HasDerivAt (fun s => g s m (X s x))
      (-(Complex.I * (κ * P.vth : ℝ) * ((√(m + 1 : ℝ) : ℝ) * g t (m + 1) (X t x) + (√(m : ℝ) : ℝ) * g t (m - 1) (X t x)))
        - (P.nuM ν m : ℝ) * g t m (X t x) + F t m (X t x)) t := by sorry

section Trace
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
/-- **Theorem 3.2 (3), the pull-back is unitary and keeps the trace.** For an invertible measure-preserving map `X` there is a unitary
operator `U` on `L²` with `U f = f ∘ X`. For every trace-class operator `T` the operator `U T U†` has the same trace as `T`, whichever
orthonormal bases are used. -/
theorem pullback_unitary (X : α ≃ᵐ α) (hX : MeasurePreserving X μ μ) :
    ∃ U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ, (∀ f, U f =ᵐ[μ] fun x => f (X x)) ∧
      ∀ T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ, IsTraceClass T → ∀ {ι ι' : Type*} (e : HilbertBasis ι ℂ (Lp ℂ 2 μ)) (e' : HilbertBasis ι' ℂ (Lp ℂ 2 μ)),
        (Summable fun i => ⟪e i, T (e i)⟫_ℂ) ∧ (Summable fun i => ⟪e' i, U (T (U.symm (e' i)))⟫_ℂ) ∧
          ∑' i, ⟪e' i, U (T (U.symm (e' i)))⟫_ℂ = ∑' i, ⟪e i, T (e i)⟫_ℂ := by sorry

/-- **Theorem 3.2 (3), the pulled-back source.** If the random fields `Y₁, Y₂` have finite second moments and the covariance operator `T`,
`⟨(a, Y₁) (b, Y₂)*⟩ = (a, T b)`, then `U Y₁, U Y₂` have the covariance operator `U T U†`, for every unitary `U`. -/
theorem covariance_conjugate {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} {Y₁ Y₂ : Ω → H} {T : H →L[ℂ] H}
    (_h₁ : MemLp Y₁ 2 ρ) (_h₂ : MemLp Y₂ 2 ρ) (hY : ∀ a b, ∫ ω, ⟪a, Y₁ ω⟫_ℂ * conj ⟪b, Y₂ ω⟫_ℂ ∂ρ = ⟪a, T b⟫_ℂ) (U : H ≃ₗᵢ[ℂ] H) (a b : H) :
    ∫ ω, ⟪a, U (Y₁ ω)⟫_ℂ * conj ⟪b, U (Y₂ ω)⟫_ℂ ∂ρ = ⟪a, U (T (U.symm b))⟫_ℂ := by sorry
end Trace
end Plasma
end

/-! ## Theorem 3.3
The comments of this section assume: the constants of a ladder are admissible (`Ladder.Admissible`), `D, D₀ ≥ 0`, `r = 1 / τ_c ≥ 0`, and `Ω`, `ω_p` are real. Where `ω₀`, `γ`,
`Q`, `p` stand alone, `ω₀, γ, Q > 0` and `p ≥ 1`. All solutions of the two-mode system have stationary second moments, also those weighted with `ξ`, finite energy, and uncorrelated noises in the two branches (`Ladder.TwoMode`).
Some theorems need less. -/

section
open scoped ComplexOrder
open Asymptotics
namespace Ladder
variable {L : Ladder} {γ₁ r ωp : ℝ}
/-- **Theorem 3.3 (1).** The covariances `C₊`, `C₋` and `K` of a stationary solution of finite energy satisfy the closed system. -/
theorem shapiroLoginov_closure (hL : L.Admissible) (hr : 0 ≤ r) (T : L.TwoMode γ₁ r ωp) :
    L.IsCovariance (T.covariance 1) ∧ (∀ m n, T.covariance (-1) m n = T.covariance 1 n m) ∧
    L.ShapiroLoginov γ₁ r ωp (T.covariance 1) T.cross ∧
    (∀ m n, T.cross n m = -T.cross m n) ∧
    (∀ m, (-1) ^ m * conj (T.cross m m) + T.cross m m * (-1) ^ m = 0) ∧
    Summable (fun m : ℕ => L.nu * (m : ℝ) ^ L.p * (T.covariance 1 m m).re) ∧
    ∑' m : ℕ, L.nu * (m : ℝ) ^ L.p * (T.covariance 1 m m).re + L.gamma * ∑' m, (T.covariance 1 m m).re = L.Q ∧
    (ωp = 0 → (∀ m n, conj (T.covariance 1 m n) = T.covariance 1 m n) ∧ (∀ m n, conj (T.cross m n) = T.cross m n) ∧
      ∀ m n, -((-1) ^ m * conj (T.cross n m) + T.cross m n * (-1) ^ n) = (-1) ^ m * T.cross m n - T.cross m n * (-1) ^ n) := by sorry

/-- **Theorem 3.3, uniqueness of `C₊`, `C₋` and `K`.** For `r ≥ 0` two solutions of the two-mode system with the same admissible constants, stationary second
moments, also those weighted with `ξ`, and finite energy have the same covariance of each branch and the same cross-covariance weighted with the switching process.
They may live on different probability spaces. -/
theorem second_moments_unique (hL : L.Admissible) (hr : 0 ≤ r) (T T' : L.TwoMode γ₁ r ωp) :
    (∀ s, T.covariance s = T'.covariance s) ∧ T.cross = T'.cross := by sorry
end Ladder
namespace Ladder
variable {L : Ladder}
/-- On a finite truncation the white-noise equation has exactly one solution, and it is a real covariance matrix. -/
theorem kraichnan_finite (hL : L.Admissible) (hM : L.M ≠ ⊤) {D : ℝ} (hD : 0 ≤ D) :
    ∃ C, L.IsCovariance C ∧ L.Kraichnan D C ∧ (∀ m n, conj (C m n) = C m n) ∧ ∀ C', L.Inside C' → L.Kraichnan D C' → C' = C := by sorry
/-- On a finite truncation, for every `τ > 0`, the closed system with `γ₁ = √(D₀ / τ)`, `ω_p = Ω / τ` has one solution, `C` Hermitian. -/
theorem shapiroLoginov_finite (hL : L.Admissible) (hM : L.M ≠ ⊤) {D₀ Ω τ : ℝ} (hD : 0 ≤ D₀) (hτ : 0 < τ) :
    ∃! X : (ℕ → ℕ → ℂ) × (ℕ → ℕ → ℂ), L.Inside X.1 ∧ L.Inside X.2 ∧ (∀ m n, X.1 n m = conj (X.1 m n)) ∧
      L.ShapiroLoginov √(D₀ / τ) (1 / τ) (Ω / τ) X.1 X.2 := by sorry

/-- **Theorem 3.3 (2), the limit**, on a finite truncation. As `τ_c → 0` with `D₀ = γ₁² τ_c` and `Ω = ω_p τ_c` fixed, the covariance converges to the solution
of the white-noise equation with `D_flip = D₀ / (1 + Ω²)`. -/
theorem kraichnan_limit (hL : L.Admissible) (hM : L.M ≠ ⊤) {D₀ Ω : ℝ} (hD : 0 ≤ D₀) {C K : ℝ → ℕ → ℕ → ℂ} {C₀ : ℕ → ℕ → ℂ}
    (hC : ∀ᶠ τ in 𝓝[>] 0, L.Inside (C τ) ∧ L.Inside (K τ) ∧ (∀ m n, C τ n m = conj (C τ m n)) ∧
      L.ShapiroLoginov √(D₀ / τ) (1 / τ) (Ω / τ) (C τ) (K τ))
    (hC₀ : L.Inside C₀ ∧ L.Kraichnan (D₀ / (1 + Ω ^ 2)) C₀) (m n : ℕ) :
    Tendsto (fun τ => C τ m n) (𝓝[>] 0) (𝓝 (C₀ m n)) := by sorry

/-- **Theorem 3.3 (2), the echo operator.** It vanishes on the even entries and is `4 D C_{mn}` on the odd ones. -/
theorem echo_entries (D : ℝ) (C : ℕ → ℕ → ℂ) (m n : ℕ) :
    2 * D * (C m n - (-1) ^ m * C m n * (-1) ^ n) = if Even (m + n) then 0 else 4 * D * C m n := by sorry
/-- **Theorem 3.3 (2), the elimination of the odd entries.** -/
theorem kraichnan_iff_reduced (hL : L.Admissible) {D : ℝ} (hD : 0 ≤ D) (C : ℕ → ℕ → ℂ) :
    L.Kraichnan D C ↔ oddPart C = L.oddFrom D (evenPart C) ∧ ∀ m n, L.reduced D (evenPart C) m n = L.source m n := by sorry
/-- **Theorem 3.3 (2), the reduced operator.** On a finite truncation it is symmetric and positive definite on the matrices with even
entries only, and each of its values depends on at most nine entries. -/
theorem reduced_symmetric_posDef (hL : L.Admissible) {M : ℕ} (hM : L.M = M) {D : ℝ} (hD : 0 ≤ D) :
    (∀ X Y : ℕ → ℕ → ℂ, L.Inside X → L.Inside Y → evenPart X = X → evenPart Y = Y →
      ∑ m ∈ Finset.range M, ∑ n ∈ Finset.range M, conj (X m n) * L.reduced D Y m n =
        ∑ m ∈ Finset.range M, ∑ n ∈ Finset.range M, conj (L.reduced D X m n) * Y m n) ∧
    (∀ X : ℕ → ℕ → ℂ, L.Inside X → evenPart X = X → X ≠ 0 →
      0 < (∑ m ∈ Finset.range M, ∑ n ∈ Finset.range M, conj (X m n) * L.reduced D X m n).re) ∧
    ∀ (X Y : ℕ → ℕ → ℂ) (m n : ℕ), evenPart X = X → evenPart Y = Y →
      (∀ i j : ℕ, |(i : ℤ) - m| + |(j : ℤ) - n| = 0 ∨ |(i : ℤ) - m| + |(j : ℤ) - n| = 2 →
      X i j = Y i j) → L.reduced D X m n = L.reduced D Y m n := by sorry
end Ladder
section Analysis
variable {ω₀ γ D Q : ℝ}
/-- **Theorem 3.3 (3), the kinetic equation.** For `γ_⊥ > 0`, `ρ` is the only integrable solution. -/
theorem kineticDensity_unique (hω : 0 < ω₀) (hγ : 0 < γ) (hD : 0 ≤ D) :
    Integrable (kineticDensity ω₀ γ D) ∧ KineticEquation ω₀ γ D (kineticDensity ω₀ γ D) ∧
      ∀ ρ : ℝ → ℝ, Integrable ρ → KineticEquation ω₀ γ D ρ → ρ =ᵐ[volume] kineticDensity ω₀ γ D := by sorry
end Analysis
namespace Ladder
variable {L : Ladder}
/-- **Theorem 3.3 (3), the closed form.** On all shells, at `ν = 0` (so `γ_⊥ > 0`), the matrix `2 Q₀ ∫ ρ v_m v_n` is a covariance matrix and solves the equation. -/
theorem closedForm_solves (hL : L.Admissible) (hM : L.M = ⊤) (hν : L.nu = 0) {D : ℝ} (hD : 0 ≤ D) :
    L.IsCovariance (fun m n => (closedForm L.omega L.gamma D L.Q m n : ℂ)) ∧
      L.Kraichnan D fun m n => (closedForm L.omega L.gamma D L.Q m n : ℂ) := by sorry

/-- **Theorem 3.3 (3a).** On all shells, for `γ_⊥ > 0`, the reflection ratio of the closed form tends to the constant `R_∞ ∈ [0, 1)`. -/
theorem reflection_limit (hM : L.M = ⊤) (hω : 0 < L.omega) (hγ : 0 < L.gamma) (hQ : 0 < L.Q) {D : ℝ} (hD : 0 ≤ D) :
    Tendsto (L.reflection fun m n => (closedForm L.omega L.gamma D L.Q m n : ℂ)) atTop (𝓝 (limitReflection L.gamma D)) ∧
      limitReflection L.gamma D ∈ Ico 0 1 ∧ (0 < D → 0 < limitReflection L.gamma D) ∧ (D = 0 → limitReflection L.gamma D = 0) := by sorry
end Ladder
section Analysis
variable {ω₀ γ D Q : ℝ}
/-- **Theorem 3.3 (3b), the spectrum.** `E_m = C_{mm} / 2 ∼ Q₀ / (2 ω₀) √(1 + 2 D / γ) e^(λ²/8) m^(-1/2) e^(-λ √m)`. -/
theorem spectrum_asymptotics (hω : 0 < ω₀) (hγ : 0 < γ) (hD : 0 ≤ D) (hQ : 0 < Q) :
    (fun m : ℕ => closedForm ω₀ γ D Q m m / 2) ~[atTop] fun m : ℕ =>
      Q / (2 * ω₀) * √(1 + 2 * D / γ) * (Real.exp (decayRate ω₀ γ D ^ 2 / 8) / √(m : ℝ)) * Real.exp (-decayRate ω₀ γ D * √(m : ℝ)) := by sorry
end Analysis
namespace Ladder
variable {L : Ladder}
/-- On all shells the white-noise equation has exactly one square-summable solution, also without drainage. It is a real covariance matrix. -/
theorem kraichnan_all_shells (hL : L.Admissible) (hM : L.M = ⊤) {D : ℝ} (hD : 0 ≤ D) :
    ∃ C, L.IsCovariance C ∧ L.Kraichnan D C ∧ (∀ m n, conj (C m n) = C m n) ∧
      ∀ C', L.Kraichnan D C' → (Summable fun x : ℕ × ℕ => ‖C' x.1 x.2‖ ^ 2) → C' = C := by sorry

/-- **Theorem 3.3 (3c), the tail contraction,** uniform in the collision frequency and the truncation: for every covariance solution `C` of the
white-noise equation and `m ≥ 1` the tails `T_m = ∑_{n ≥ m} C_nn` satisfy `(1 + 2 γ / (ω₀ √m)) T_{m+1} ≤ T_{m-1}`. -/
theorem tail_contraction (hL : L.Admissible) {D : ℝ} {C : ℕ → ℕ → ℂ} (hC : L.IsCovariance C) (hK : L.Kraichnan D C) {m : ℕ} (hm : 1 ≤ m) :
    (1 + 2 * L.gamma / (L.omega * √(m : ℝ))) * ∑' j, (C (m + 1 + j) (m + 1 + j)).re ≤ ∑' j, (C (m - 1 + j) (m - 1 + j)).re := by sorry
/-- **Theorem 3.3 (3c), the stretched-exponential envelope,** for `γ_⊥ > 0` and every covariance solution. The constants depend on `ω₀` and `γ_⊥` only. -/
theorem tail_envelope {ω₀ γ : ℝ} (hω : 0 < ω₀) (hγ : 0 < γ) : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ ∀ (L : Ladder), L.Admissible → L.omega = ω₀ → L.gamma = γ →
    ∀ (D : ℝ) (C : ℕ → ℕ → ℂ), L.IsCovariance C → L.Kraichnan D C → ∀ m : ℕ,
      (C m m).re ≤ L.Q / γ * Real.exp (-c₁ * √(m : ℝ) + c₂) := by sorry

/-- **Theorem 3.3 (3), the heating law**, on all shells, for `γ_⊥, Q₀ > 0`. For every positive integer `p` and the covariance solutions `C_ν` of the white-noise equation,
`ν > 0`, the weighted trace converges as `ν → 0+` to its value at `ν = 0`, and the collisional fraction divided by `ν` converges to the Touchard coefficient. -/
theorem heating_law (hM : L.M = ⊤) (hω : 0 < L.omega) (hγ : 0 < L.gamma) (hQ : 0 < L.Q) (hp : 0 < L.p) {D : ℝ} (hD : 0 ≤ D)
    {C : ℝ → ℕ → ℕ → ℂ} (hC : ∀ ν > 0, ({L with nu := ν} : Ladder).IsCovariance (C ν) ∧ ({L with nu := ν} : Ladder).Kraichnan D (C ν)) :
    (∀ ν > 0, Summable fun m : ℕ => (m : ℝ) ^ L.p * (C ν m m).re) ∧
    (Summable fun m : ℕ => (m : ℝ) ^ L.p * closedForm L.omega L.gamma D L.Q m m) ∧
    Tendsto (fun ν => ∑' m : ℕ, (m : ℝ) ^ L.p * (C ν m m).re) (𝓝[>] 0)
      (𝓝 (∑' m : ℕ, (m : ℝ) ^ L.p * closedForm L.omega L.gamma D L.Q m m)) ∧
    Tendsto (fun ν => ({L with nu := ν} : Ladder).collisionalFraction (C ν) / ν) (𝓝[>] 0) (𝓝 (touchard L.omega L.gamma D L.p)) := by sorry
end Ladder
section Analysis
variable {ω₀ γ D Q : ℝ}
/-- **Theorem 3.3 (3c), the suppression ratio** with `a = 1 + 2 D / γ`, for `D ≥ 0` and every integer `p ≥ 1`. -/
theorem suppression_ratio (hω : 0 < ω₀) (hγ : 0 < γ) (hD : 0 ≤ D) {p : ℕ} (hp : 0 < p) :
    touchard ω₀ γ D p / touchard ω₀ γ 0 p =
      (∑ k ∈ Finset.Icc 1 p, touchardWeight ω₀ γ p k / (1 + 2 * D / γ) ^ k) / ∑ k ∈ Finset.Icc 1 p, touchardWeight ω₀ γ p k ∧
    (p = 1 → touchard ω₀ γ D p / touchard ω₀ γ 0 p = (1 + 2 * D / γ)⁻¹) := by sorry

/-- At fixed `γ, ω₀ > 0` and `p ≥ 1` the ratio behaves like `w₁ / ∑ w_k · a⁻¹` as `a → ∞`. -/
theorem suppression_strong_echo (hω : 0 < ω₀) (hγ : 0 < γ) {p : ℕ} (hp : 0 < p) :
    Tendsto (fun D : ℝ => (1 + 2 * D / γ) * (touchard ω₀ γ D p / touchard ω₀ γ 0 p)) atTop
      (𝓝 (touchardWeight ω₀ γ p 1 / ∑ k ∈ Finset.Icc 1 p, touchardWeight ω₀ γ p k)) := by sorry

/-- In the weak-drainage window `0 < γ ≪ D ≪ ω₀² / γ`, for `ω₀ > 0` and `p ≥ 1`, the ratio behaves like `a^(-p)`. -/
theorem suppression_window {ι : Type*} {l : Filter ι} {ω g d : ι → ℝ} (hpos : ∀ᶠ i in l, 0 < ω i ∧ 0 < g i ∧ 0 < d i)
    (h1 : Tendsto (fun i => d i / g i) l atTop) (h2 : Tendsto (fun i => d i / (ω i ^ 2 / g i)) l (𝓝 0)) {p : ℕ} (hp : 0 < p) :
    Tendsto (fun i => (1 + 2 * d i / g i) ^ p * (touchard (ω i) (g i) (d i) p / touchard (ω i) (g i) 0 p)) l (𝓝 1) := by sorry
end Analysis
namespace Ladder
variable {L : Ladder}
/-- **Theorem 3.3 (3), no drainage.** At `γ_⊥ = 0` and `ν > 0`, for `D ≥ 0`, every covariance solution turns all injected power into collisional heat. -/
theorem collisionalFraction_eq_one (hL : L.Admissible) (hγ : L.gamma = 0) {D : ℝ} (hD : 0 ≤ D) {C : ℕ → ℕ → ℂ}
    (hC : L.IsCovariance C) (hK : L.Kraichnan D C) : L.collisionalFraction C = 1 := by sorry
end Ladder
namespace Ladder
variable (L : Ladder)
variable {L}
/-- **Theorem 3.3 (4), the square identities** `(S + i γ₁ P)² = S² - γ₁²` and `G² = A² - γ₁²`, on all sequences. -/
theorem generator_sq (γ₁ ωp : ℝ) :
    (∀ (ψ : ℕ → ℂ) (m : ℕ), L.generator γ₁ (L.generator γ₁ ψ) m = L.stream (L.stream ψ) m - (γ₁ : ℂ) ^ 2 * ψ m) ∧
    ∀ (ψ : ℤˣ → ℕ → ℂ) (s : ℤˣ) (m : ℕ), L.doubledGenerator γ₁ ωp (L.doubledGenerator γ₁ ωp ψ) s m =
      L.doubledStream ωp (L.doubledStream ωp ψ) s m - (γ₁ : ℂ) ^ 2 * ψ s m := by sorry

/-- **Theorem 3.3 (4), the spectral gap,** on all shells, for `γ₁ ≥ 0`. On its maximal domain in `ℓ²` the generator is skew-symmetric, and every `z` that is not on
the imaginary axis or has `|Im z| < γ₁` is in the resolvent set. So the spectrum lies in `{i t : |t| ≥ γ₁}`. -/
theorem spectral_gap (hω : 0 < L.omega) (hM : L.M = ⊤) {γ₁ : ℝ} (hγ₁ : 0 ≤ γ₁) :
    (∀ ψ χ : lp (fun _ : ℕ => ℂ) 2, Memℓp (L.generator γ₁ ψ) 2 → Memℓp (L.generator γ₁ χ) 2 →
      ∑' m, conj (L.generator γ₁ ψ m) * χ m = -∑' m, conj (ψ m) * L.generator γ₁ χ m) ∧
    ∀ z : ℂ, (z.re ≠ 0 ∨ |z.im| < γ₁) → L.InResolvent γ₁ z := by sorry
end Ladder
namespace Ladder
variable {L : Ladder}
/-- **Theorem 3.3 (4), the frozen covariance.** For a frozen eddy (`r = 0`, `τ_c = ∞`) without sweeping the covariance is the real part
of the solution `C₊` of `(L + i γ₁ P) C₊ + C₊ (L + i γ₁ P)† = 2 Q`, which is unique among the square-summable matrices inside the truncation. -/
theorem frozen_covariance (hL : L.Admissible) {γ₁ : ℝ} (T : L.TwoMode γ₁ 0 0) :
    ∃ C : ℕ → ℕ → ℂ, (∀ m n, L.lyapunov C m n + Complex.I * γ₁ * ((-1) ^ m * C m n - C m n * (-1) ^ n) = L.source m n) ∧
      (∀ m n, T.covariance 1 m n = (C m n).re) ∧ (Summable fun x : ℕ × ℕ => ‖C x.1 x.2‖ ^ 2) ∧ L.Inside C ∧
      ∀ C' : ℕ → ℕ → ℂ, L.Inside C' → (Summable fun x : ℕ × ℕ => ‖C' x.1 x.2‖ ^ 2) →
        (∀ m n, L.lyapunov C' m n + Complex.I * γ₁ * ((-1) ^ m * C' m n - C' m n * (-1) ^ n) = L.source m n) → C' = C := by sorry

/-- **Theorem 3.3 (4), the resolvent.** For a finite correlation time `1 / r` the operator `X ↦ L X + X Lᵀ + (r - i ω_p) X` has a bounded
inverse on the square-summable matrices inside the truncation, with norm at most `1 / r`. With `B = γ₁ (P Cᵀ - C P)` its value is the cross-covariance `K`. -/
theorem resolvent (hL : L.Admissible) {r ωp : ℝ} (hr : 0 < r) {B : ℕ → ℕ → ℂ} (iB : L.Inside B)
    (sB : Summable fun x : ℕ × ℕ => ‖B x.1 x.2‖ ^ 2) :
    ∃ X : ℕ → ℕ → ℂ, L.Inside X ∧ (Summable fun x : ℕ × ℕ => ‖X x.1 x.2‖ ^ 2) ∧
      (∀ m n, L.lyapunov X m n + (r - Complex.I * ωp) * X m n = B m n) ∧
      r ^ 2 * ∑' x : ℕ × ℕ, ‖X x.1 x.2‖ ^ 2 ≤ ∑' x : ℕ × ℕ, ‖B x.1 x.2‖ ^ 2 ∧
      ∀ X' : ℕ → ℕ → ℂ, L.Inside X' → (Summable fun x : ℕ × ℕ => ‖X' x.1 x.2‖ ^ 2) →
        (∀ m n, L.lyapunov X' m n + (r - Complex.I * ωp) * X' m n = B m n) → X' = X := by sorry

/-- **Theorem 3.3 (4), the cross-covariance.** At a finite correlation time the noise-weighted cross-covariance `K` of the random system is
the value of the resolvent of `X ↦ L X + X Lᵀ` at `γ₁ (P Cᵀ - C P)`: it is the only square-summable solution. -/
theorem cross_eq_resolvent (hL : L.Admissible) {γ₁ r ωp : ℝ} (hr : 0 < r) (T : L.TwoMode γ₁ r ωp) :
    (Summable fun x : ℕ × ℕ => ‖T.cross x.1 x.2‖ ^ 2) ∧
    (∀ m n, L.lyapunov T.cross m n + (r - Complex.I * ωp) * T.cross m n =
      γ₁ * ((-1) ^ m * T.covariance 1 n m - T.covariance 1 m n * (-1) ^ n)) ∧
    ∀ X : ℕ → ℕ → ℂ, (Summable fun x : ℕ × ℕ => ‖X x.1 x.2‖ ^ 2) →
      (∀ m n, L.lyapunov X m n + (r - Complex.I * ωp) * X m n =
        γ₁ * ((-1) ^ m * T.covariance 1 n m - T.covariance 1 m n * (-1) ^ n)) → X = T.cross := by sorry
end Ladder
end

/-! ## Theorem 3.4
As in Theorem 3.1: `ν ≥ 0`, solutions as in `Stationary`, no force above the shell `M_F`, no flux at `m → ∞`, and `m ≥ max(M_F, m_min)`. The force is a function plus white noise
as in `Forcing`, with convergent injection sums. If `τ ≠ 0`, the mean of `(∑_p |p_⊥|² |φ_p|)² (1 + ∑_k |g_{0,k}|²)` over the time interval `[0, 1]` is finite. In the limits
these conditions hold for each member of the family, and the channels at `m` are finite with `Γ⁺ > 0` for small `ν`. -/

namespace Plasma
namespace Stationary
variable {P : Plasma}
section Identity
variable {ν : ℝ} (S : P.Stationary ν)
/-- **The power balance.** In a stationary state without flux at `m → ∞` all the injected power is dissipated: `P_inj = Q_i +
Q_e^mod`. Here `P_inj` is the power of the force, `Q_i` the total collisional heating and `Q_e^mod` the total perpendicular
dissipation, and all sums converge. With a field response the potential needs a little more regularity. -/
theorem power_balance (hν : 0 ≤ ν) {M : ℕ} (hF : S.ForcedUpTo M) (hup : S.NoUpperFlux) {Q : ℕ → ℕ → Mode → ℂ} (F : S.Forcing Q)
    (hQ : ∀ n ≤ M, Summable (S.injectionMode Q n))
    (hτ : P.tau ≠ 0 → ∫⁻ t in Icc (0 : ℝ) 1, ∫⁻ ω, P.roughness (S.φ t ω) ^ 2 * (1 + massOf (S.g t ω 0)) ∂S.μ < ∞) :
    Summable (P.heating S.μ (S.g 0) ν) ∧
      (∀ n, Summable fun k => P.weight n k * (P.muPerp * P.kperpSq k ^ P.q * ∫ ω, ‖S.g 0 ω n k‖ ^ 2 ∂S.μ)) ∧ Summable S.weightedPerpLoss ∧
      S.heatingTotal + S.electronHeating = S.injection Q M := by sorry

/-- **Theorem 3.2 (3), the collisional fraction.** If `P_inj > 0` and collisions are the only sink (`μ_⊥ = 0`), all the injected
power becomes collisional heating, `f_coll = ε_v / P_inj = 1`. With `μ_⊥ > 0` the fraction `ε_v / (ε_v + ε_⊥)` is lowered by the perpendicular loss alone: it is `1 - ε_⊥ / P_inj`. -/
theorem collisional_fraction (hν : 0 ≤ ν) {M : ℕ} (hF : S.ForcedUpTo M) (hup : S.NoUpperFlux) {Q : ℕ → ℕ → Mode → ℂ} (F : S.Forcing Q)
    (hQ : ∀ n ≤ M, Summable (S.injectionMode Q n))
    (hτ : P.tau ≠ 0 → ∫⁻ t in Icc (0 : ℝ) 1, ∫⁻ ω, P.roughness (S.φ t ω) ^ 2 * (1 + massOf (S.g t ω 0)) ∂S.μ < ∞)
    (hP : 0 < S.injection Q M) :
    (P.muPerp = 0 → S.heatingTotal / S.injection Q M = 1) ∧
      S.heatingTotal / (S.heatingTotal + S.electronHeating) = 1 - S.electronHeating / S.injection Q M := by sorry

/-- **Theorem 3.4, the partition identity at finite `ν`.** For every shell `m ≥ max(M_F, m_min)` with finite channels and `Γ⁺ > 0`,
`Q_i / (Q_i + Q_e^mod) = (ε_{v,≤m} + Γ⁺ (1 - R) - ε_{⊥,>m}) / P_inj` if `P_inj > 0`, as the paper assumes. -/
theorem partition_identity (hν : 0 ≤ ν) {M m : ℕ} (hF : S.ForcedUpTo M) (hup : S.NoUpperFlux) {Q : ℕ → ℕ → Mode → ℂ}
    (F : S.Forcing Q) (hQ : ∀ n ≤ M, Summable (S.injectionMode Q n))
    (hτ : P.tau ≠ 0 → ∫⁻ t in Icc (0 : ℝ) 1, ∫⁻ ω, P.roughness (S.φ t ω) ^ 2 * (1 + massOf (S.g t ω 0)) ∂S.μ < ∞)
    (hm : max M P.mMin ≤ m) (hfin : P.parallelVariance S.μ (S.g 0) m + P.parallelVariance S.μ (S.g 0) (m + 1) < ∞)
    (hpos : 0 < P.channel S.μ (S.g 0) 1 m) :
    S.heatingTotal + S.electronHeating = S.injection Q M ∧
    (0 < S.injection Q M → S.heatingTotal / (S.heatingTotal + S.electronHeating) =
      (S.heatingUpTo m + (P.channel S.μ (S.g 0) 1 m).toReal * (1 - P.reflection S.μ (S.g 0) m) - S.perpLossAbove m) / S.injection Q M) := by sorry
end Identity
section Limit
variable {ι : Type*} {l : Filter ι} {ν : ι → ℝ} (S : ∀ i, P.Stationary (ν i))
/-- **Theorem 3.4, the collisionless limit.** If `P_inj > 0` and the heating of the low shells is a vanishing part of `P_inj`, then
`Q_i / (Q_i + Q_e^mod)` and `(Γ⁺ (1 - R) - ε_{⊥,>m}) / P_inj` have the same limit as `ν → 0+`: if one limit exists, so does the other. -/
theorem partition_limit (hν : Tendsto ν l (𝓝[>] 0)) {M m : ℕ} (hF : ∀ i, (S i).ForcedUpTo M) (hup : ∀ i, (S i).NoUpperFlux)
    {Q : ι → ℕ → ℕ → Mode → ℂ} (F : ∀ i, (S i).Forcing (Q i)) (hQ : ∀ i, ∀ n ≤ M, Summable ((S i).injectionMode (Q i) n))
    (hτ : P.tau ≠ 0 → ∀ i,
      ∫⁻ t in Icc (0 : ℝ) 1, ∫⁻ ω, P.roughness ((S i).φ t ω) ^ 2 * (1 + massOf ((S i).g t ω 0)) ∂(S i).μ < ∞)
    (hm : max M P.mMin ≤ m)
    (hfin : ∀ᶠ i in l, P.parallelVariance (S i).μ ((S i).g 0) m + P.parallelVariance (S i).μ ((S i).g 0) (m + 1) < ∞ ∧
      0 < P.channel (S i).μ ((S i).g 0) 1 m)
    (hinj : ∀ᶠ i in l, 0 < (S i).injection (Q i) M)
    (hlow : Tendsto (fun i => (S i).heatingUpTo m / (S i).injection (Q i) M) l (𝓝 0)) (e : ℝ) :
    Tendsto (fun i => (S i).heatingTotal / ((S i).heatingTotal + (S i).electronHeating)) l (𝓝 e) ↔
      Tendsto (fun i => ((P.channel (S i).μ ((S i).g 0) 1 m).toReal * (1 - P.reflection (S i).μ ((S i).g 0) m) - (S i).perpLossAbove m) /
        (S i).injection (Q i) M) l (𝓝 e) := by sorry

/-- **Theorem 3.4, the collisionless limit,** with the hypotheses of the paper: bounded low-order energy and an injected power that stays above a positive number as `ν → 0+`. -/
theorem partition_limit_of_bounded (hν : Tendsto ν l (𝓝[>] 0)) {M m : ℕ} (hF : ∀ i, (S i).ForcedUpTo M) (hup : ∀ i, (S i).NoUpperFlux)
    {Q : ι → ℕ → ℕ → Mode → ℂ} (F : ∀ i, (S i).Forcing (Q i)) (hQ : ∀ i, ∀ n ≤ M, Summable ((S i).injectionMode (Q i) n))
    (hτ : P.tau ≠ 0 → ∀ i,
      ∫⁻ t in Icc (0 : ℝ) 1, ∫⁻ ω, P.roughness ((S i).φ t ω) ^ 2 * (1 + massOf ((S i).g t ω 0)) ∂(S i).μ < ∞)
    (hm : max M P.mMin ≤ m)
    (hfin : ∀ᶠ i in l, P.parallelVariance (S i).μ ((S i).g 0) m + P.parallelVariance (S i).μ ((S i).g 0) (m + 1) < ∞ ∧
      0 < P.channel (S i).μ ((S i).g 0) 1 m)
    (hb : ∃ B, ∀ᶠ i in l, ∀ n ≤ m, shellVariance (S i).μ ((S i).g 0) n ≤ B) {c : ℝ} (hc : 0 < c)
    (hP : ∀ᶠ i in l, c ≤ (S i).injection (Q i) M) (e : ℝ) :
    Tendsto (fun i => (S i).heatingTotal / ((S i).heatingTotal + (S i).electronHeating)) l (𝓝 e) ↔
      Tendsto (fun i => ((P.channel (S i).μ ((S i).g 0) 1 m).toReal * (1 - P.reflection (S i).μ ((S i).g 0) m) - (S i).perpLossAbove m) /
        (S i).injection (Q i) M) l (𝓝 e) := by sorry
end Limit
end Stationary
end Plasma
end PlasmaEchoes
