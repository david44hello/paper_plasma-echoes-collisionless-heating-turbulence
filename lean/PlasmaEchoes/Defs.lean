-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

@[expose] public section

/-!
# Definitions

All definitions that the main statements use.

**Part I, the plasma.** A field `g(x, v, t) = F₀(v) ∑ g_m(x, t) h_m(v / v_th)` on the periodic box `[0, L_⊥]² × [0, L_∥]` is described
by its Fourier–Hermite coefficients `g_{m,k}`, a Hermite index `m : ℕ` and a wavevector `k`. All averages `⟨·⟩` are expectations.

**Part II, the ladder.** The projected two-mode model with telegraph noise. Matrices over the Hermite indices are functions
`ℕ → ℕ → ℂ`. A truncation keeps the shells `m < M`, and `M = ⊤` keeps all.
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

end PlasmaEchoes
