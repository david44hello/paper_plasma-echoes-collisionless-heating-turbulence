-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEchoes.Defs
public import PlasmaEchoes.Balance

@[expose] public section

/-!
# The time derivative of one mode as a random variable

The advection sum is integrable under the regularity `∑_p |p_⊥|² |φ_p| < ∞` in the mean, and so is its product with the field.
The products of the time derivative with the field have averages that follow from the stationary second moments.
-/

namespace PlasmaEchoes

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology ComplexConjugate

/-- `f` is integrable and its integral is `c` -/
def Averages {α : Type*} [MeasurableSpace α] (κ : Measure α) (f : α → ℂ) (c : ℂ) : Prop := Integrable f κ ∧ ∫ x, f x ∂κ = c

namespace Averages
variable {α : Type*} [MeasurableSpace α] {κ : Measure α} {f g : α → ℂ} {c d : ℂ}

lemma add (hf : Averages κ f c) (hg : Averages κ g d) : Averages κ (fun x => f x + g x) (c + d) :=
  ⟨hf.1.add hg.1, by rw [integral_add hf.1 hg.1, hf.2, hg.2]⟩

lemma const_mul (hf : Averages κ f c) (r : ℂ) : Averages κ (fun x => r * f x) (r * c) :=
  ⟨hf.1.const_mul r, by rw [integral_const_mul, hf.2]⟩

lemma star (hf : Averages κ f c) : Averages κ (fun x => (starRingEnd ℂ) (f x)) ((starRingEnd ℂ) c) :=
  ⟨integrable_conj hf.1, by rw [integral_conj, hf.2]⟩

lemma congr (hf : Averages κ f c) (h : ∀ x, g x = f x) (hcd : d = c) : Averages κ g d := by
  rw [hcd, show g = f from funext h]; exact hf

end Averages

lemma integrable_mul_star {α : Type*} [MeasurableSpace α] {κ : Measure α} {f g : α → ℂ} (hf : MemLp f 2 κ) (hg : MemLp g 2 κ) :
    Integrable (fun x => f x * conj (g x)) κ := (integrable_conj_mul hg hf).congr (Eventually.of_forall fun _ => mul_comm _ _)

namespace Plasma

variable (P : Plasma)

section Measurability
variable {α : Type*} [MeasurableSpace α]

lemma measurable_advection {φ g : α → Mode → ℂ} (hφ : ∀ k, Measurable fun a => φ a k) (hg : ∀ k, Measurable fun a => g a k)
    (k : Mode) : Measurable fun a => P.advection (φ a) (g a) k := by
  unfold advection
  exact Measurable.tsum fun p => (measurable_const.mul (hφ p)).mul (hg (k - p))

lemma measurable_drift {ν : ℝ} {φ : α → Mode → ℂ} {g f : α → ℕ → Mode → ℂ} (hφ : ∀ k, Measurable fun a => φ a k)
    (hg : ∀ m k, Measurable fun a => g a m k) (hf : ∀ m k, Measurable fun a => f a m k) (m : ℕ) (k : Mode) :
    Measurable fun a => P.drift ν (φ a) (g a) (f a) m k := by
  unfold drift
  have h0 := P.measurable_advection (g := fun a => g a m) hφ (hg m) k
  have h1 := hg (m + 1) k
  have h2 := hg (m - 1) k
  have h3 := hg m k
  have h4 := hg 0 k
  have h5 := hf m k
  split_ifs <;> fun_prop

end Measurability

/-- the advection sum is bounded by the roughness of the potential -/
lemma enorm_advection_mul_le (φ g : Mode → ℂ) (k : Mode) (y : ℂ) :
    ‖P.advection φ g k‖ₑ * ‖y‖ₑ ≤
      ENNReal.ofReal (P.Lperp / (2 * Real.pi) * ‖P.perp k‖) * (P.roughness φ * (massOf g + ‖y‖ₑ ^ 2)) := by
  have hL := P.Lperp_pos
  have hc : 0 ≤ P.Lperp / (2 * Real.pi) * ‖P.perp k‖ := by positivity
  unfold advection roughness
  refine (mul_le_mul_left enorm_tsum_le_tsum_enorm _).trans ?_
  rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun p => ?_
  have h1 : ‖(P.coupling p (k - p) : ℂ)‖ₑ ≤ ENNReal.ofReal (P.Lperp / (2 * Real.pi) * ‖P.perp k‖) * ENNReal.ofReal (P.kperpSq p) := by
    rw [← ofReal_norm, ← ENNReal.ofReal_mul hc, Complex.norm_real, Real.norm_eq_abs, coupling_sub]
    refine ENNReal.ofReal_le_ofReal ((P.abs_coupling_le _ _).trans ?_)
    calc _ ≤ (P.Lperp / (2 * Real.pi) * P.kperpSq p) * ‖P.perp k‖ := by gcongr; exact P.norm_perp_le p
      _ = _ := by ring
  have h2 : ‖g (k - p)‖ₑ * ‖y‖ₑ ≤ massOf g + ‖y‖ₑ ^ 2 := by
    refine (enorm_mul_le _ _).trans ?_
    gcongr
    exact ENNReal.le_tsum (f := fun k => ‖g k‖ₑ ^ 2) (k - p)
  rw [enorm_mul, enorm_mul]
  calc _ = ‖(P.coupling p (k - p) : ℂ)‖ₑ * ‖φ p‖ₑ * (‖g (k - p)‖ₑ * ‖y‖ₑ) := by ring
    _ ≤ (ENNReal.ofReal (P.Lperp / (2 * Real.pi) * ‖P.perp k‖) * ENNReal.ofReal (P.kperpSq p)) * ‖φ p‖ₑ * (massOf g + ‖y‖ₑ ^ 2) := by
        gcongr
    _ = _ := by ring

namespace Stationary

variable {P} {ν : ℝ} (S : P.Stationary ν)

/-- the time derivative of `g_{m,k}` without the noise, as a function of time and realization -/
noncomputable def rate (m : ℕ) (k : Mode) (z : ℝ × S.Ω) : ℂ := P.drift ν (S.φ z.1 z.2) (S.g z.1 z.2) (S.f z.1 z.2) m k

lemma measurable_rate (m : ℕ) (k : Mode) : Measurable (S.rate m k) :=
  P.measurable_drift S.measurable_φ S.measurable_g S.measurable_f m k

lemma measurable_advection_rho (m : ℕ) (k : Mode) : Measurable fun z : ℝ × S.Ω => P.advection (S.φ z.1 z.2) (S.g z.1 z.2 m) k :=
  P.measurable_advection S.measurable_φ (S.measurable_g m) k

/-- the advection sum times a function `y` with `∑_p |p_⊥|² |φ_p| |y|²` integrable -/
lemma integrable_advection_mul (m : ℕ) (k : Mode) {y : ℝ × S.Ω → ℂ} (hy : Measurable y)
    (h : ∫⁻ z, P.roughness (S.φ z.1 z.2) * ‖y z‖ₑ ^ 2 ∂S.rho < ∞) :
    Integrable (fun z => P.advection (S.φ z.1 z.2) (S.g z.1 z.2 m) k * y z) S.rho := by
  refine ⟨((S.measurable_advection_rho m k).mul hy).aestronglyMeasurable, ?_⟩
  refine lt_of_le_of_lt (lintegral_mono fun z => ?_) (b := ∫⁻ z, ENNReal.ofReal (P.Lperp / (2 * Real.pi) * ‖P.perp k‖) *
    (P.roughness (S.φ z.1 z.2) * massOf (S.g z.1 z.2 m) + P.roughness (S.φ z.1 z.2) * ‖y z‖ₑ ^ 2) ∂S.rho) ?_
  · rw [enorm_mul, ← mul_add]
    exact P.enorm_advection_mul_le _ _ k _
  · have h1 : Measurable fun z : ℝ × S.Ω => P.roughness (S.φ z.1 z.2) * massOf (S.g z.1 z.2 m) :=
      S.measurable_roughness.mul (S.measurable_mass m)
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left h1]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2 ⟨S.lintegral_regular m, h⟩)

lemma integrable_advection_conj (m n : ℕ) (k : Mode) :
    Integrable (fun z => P.advection (S.φ z.1 z.2) (S.g z.1 z.2 m) k * conj (S.g z.1 z.2 n k)) S.rho := by
  refine S.integrable_advection_mul m k (Complex.continuous_conj.measurable.comp (S.measurable_g n k)) ?_
  refine lt_of_le_of_lt (lintegral_mono fun z => ?_) (S.lintegral_regular n)
  gcongr
  rw [RCLike.enorm_conj]
  exact ENNReal.le_tsum (f := fun k => ‖S.g z.1 z.2 n k‖ₑ ^ 2) k

lemma averages_mul_conj (m n : ℕ) (k : Mode) :
    Averages S.rho (fun z => S.g z.1 z.2 m k * conj (S.g z.1 z.2 n k)) (∫ ω, S.g 0 ω m k * conj (S.g 0 ω n k) ∂S.μ) := by
  refine ⟨integrable_mul_star (S.memLp_rho m k) (S.memLp_rho n k), ?_⟩
  have h := S.integral_rho_conj_mul n m k
  simpa only [mul_comm] using h

section Force
variable {S} {Q : ℕ → ℕ → Mode → ℂ} (F : S.Forcing Q)
include F

lemma memLp_force (m : ℕ) (k : Mode) : MemLp (fun z : ℝ × S.Ω => S.f z.1 z.2 m k) 2 S.rho :=
  memLp_two_of_lintegral (S.measurable_f m k).aestronglyMeasurable
    (by rw [S.lintegral_rho ((S.measurable_f m k).enorm.pow_const 2)]; exact F.finite_force m k)

lemma integrable_advection (m : ℕ) (k : Mode) : Integrable (fun z => P.advection (S.φ z.1 z.2) (S.g z.1 z.2 m) k) S.rho := by
  have h := S.integrable_advection_mul m k (y := fun _ => 1) measurable_const (by
    simp only [enorm_one, one_pow, mul_one]
    rw [S.lintegral_rho S.measurable_roughness]
    exact F.regular_φ)
  simpa only [mul_one] using h

lemma integrable_rate (m : ℕ) (k : Mode) : Integrable (S.rate m k) S.rho := by
  have h0 := integrable_advection F m k
  have hg : ∀ n, Integrable (fun z : ℝ × S.Ω => S.g z.1 z.2 n k) S.rho := fun n => (S.memLp_rho n k).integrable (by norm_num)
  have hf : Integrable (fun z : ℝ × S.Ω => S.f z.1 z.2 m k) S.rho := (memLp_force F m k).integrable (by norm_num)
  have h := ((((h0.const_mul (-1)).add (((hg (m + 1)).const_mul (-(Complex.I * (P.kpar k * P.vth : ℝ) * (√(m + 1 : ℝ) : ℝ)))).add
    ((hg (m - 1)).const_mul (-(Complex.I * (P.kpar k * P.vth : ℝ) * (√(m : ℝ) : ℝ)))))).add
    ((hg m).const_mul (-((P.nuM ν m : ℝ) + (P.muPerp * P.kperpSq k ^ P.q : ℝ))))).add hf).add
    ((hg 0).const_mul (-(if m = 1 then Complex.I * (P.kpar k * P.vth * P.tauAt k : ℝ) else 0)))
  refine h.congr (Eventually.of_forall fun z => ?_)
  simp only [rate, drift, Pi.add_apply]
  split_ifs <;> ring

/-- the average of the time derivative of `g_m` times `g*_n` -/
lemma averages_rate_mul (m n : ℕ) (k : Mode) :
    Averages S.rho (fun z => S.rate m k z * conj (S.g z.1 z.2 n k))
      (-(∫ z, P.advection (S.φ z.1 z.2) (S.g z.1 z.2 m) k * conj (S.g z.1 z.2 n k) ∂S.rho)
        - Complex.I * (P.kpar k * P.vth : ℝ) * ((√(m + 1 : ℝ) : ℝ) * (∫ ω, S.g 0 ω (m + 1) k * conj (S.g 0 ω n k) ∂S.μ)
          + (√(m : ℝ) : ℝ) * (∫ ω, S.g 0 ω (m - 1) k * conj (S.g 0 ω n k) ∂S.μ))
        - (P.nuM ν m + P.muPerp * P.kperpSq k ^ P.q : ℝ) * (∫ ω, S.g 0 ω m k * conj (S.g 0 ω n k) ∂S.μ)
        + (∫ z, S.f z.1 z.2 m k * conj (S.g z.1 z.2 n k) ∂S.rho)
        - if m = 1 then Complex.I * (P.kpar k * P.vth * P.tauAt k : ℝ) * (∫ ω, S.g 0 ω 0 k * conj (S.g 0 ω n k) ∂S.μ) else 0) := by
  have h0 : Averages S.rho (fun z => P.advection (S.φ z.1 z.2) (S.g z.1 z.2 m) k * conj (S.g z.1 z.2 n k)) _ :=
    ⟨S.integrable_advection_conj m n k, rfl⟩
  have hf : Averages S.rho (fun z : ℝ × S.Ω => S.f z.1 z.2 m k * conj (S.g z.1 z.2 n k)) _ :=
    ⟨integrable_mul_star (memLp_force F m k) (S.memLp_rho n k), rfl⟩
  have h := ((((h0.const_mul (-1)).add
    (((S.averages_mul_conj (m + 1) n k).const_mul (-(Complex.I * (P.kpar k * P.vth : ℝ) * (√(m + 1 : ℝ) : ℝ)))).add
    ((S.averages_mul_conj (m - 1) n k).const_mul (-(Complex.I * (P.kpar k * P.vth : ℝ) * (√(m : ℝ) : ℝ)))))).add
    ((S.averages_mul_conj m n k).const_mul (-((P.nuM ν m : ℝ) + (P.muPerp * P.kperpSq k ^ P.q : ℝ))))).add hf).add
    ((S.averages_mul_conj 0 n k).const_mul (-(if m = 1 then Complex.I * (P.kpar k * P.vth * P.tauAt k : ℝ) else 0)))
  refine h.congr (fun z => ?_) ?_
  · simp only [rate, drift]
    split_ifs <;> ring
  · push_cast
    split_ifs <;> ring

end Force

end Stationary

end Plasma

end PlasmaEchoes
