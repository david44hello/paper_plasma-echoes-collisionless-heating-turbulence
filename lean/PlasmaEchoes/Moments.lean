-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEchoes.Defs
public import PlasmaEchoes.Primitive
public import PlasmaEchoes.Polarization

@[expose] public section

/-!
# Second moments of the two-mode system, without stochastic integrals

The noise is additive. Shift each process by the noise that is still to come: `X(t) = x(t) + (U(1) - U(t))`. These processes are
integrals in time, so the ordinary product rule holds, and the future noise is independent of the past.
-/

namespace PlasmaEchoes

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology ComplexConjugate

namespace Ladder

variable {L : Ladder} {γ₁ r ωp : ℝ}

section Drift
variable {α : Type*} [MeasurableSpace α] {X : α → ℝ} {G : α → ℤˣ → ℕ → ℂ}

lemma measurable_drift (hX : Measurable X) (hG : ∀ s m, Measurable fun a => G a s m) (s : ℤˣ) (m : ℕ) :
    Measurable fun a => L.drift γ₁ ωp s (X a) (G a) m := by
  unfold drift stream
  have h1 := hG s (m + 1)
  have h2 := hG s (m - 1)
  have h3 := hG s m
  have h4 := hG (-s) m
  fun_prop

lemma memLp_drift {κ : Measure α} (hX : Measurable X) (hX1 : ∀ a, |X a| ≤ 1) (hG : ∀ s m, Measurable fun a => G a s m)
    (hG2 : ∀ s m, MemLp (fun a => G a s m) 2 κ) (s : ℤˣ) (m : ℕ) : MemLp (fun a => L.drift γ₁ ωp s (X a) (G a) m) 2 κ := by
  have h4 : MemLp (fun a => (X a : ℂ) * G a (-s) m) 2 κ := by
    refine (hG2 (-s) m).of_le ((Complex.measurable_ofReal.comp hX).mul (hG (-s) m)).aestronglyMeasurable (Eventually.of_forall fun a => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hX1 a)
  have h := (((hG2 s (m + 1)).const_mul (-(L.link (m + 1) : ℂ))).add ((hG2 s (m - 1)).const_mul (L.link m : ℂ))).add
    (((hG2 s m).const_mul (-(L.damping m : ℂ) + (s : ℤ) * Complex.I * (ωp / 2))).add (h4.const_mul (-(Complex.I * γ₁ * (-1) ^ m))))
  refine h.ae_eq (Eventually.of_forall fun a => ?_)
  simp only [drift, stream, Pi.add_apply]
  ring

end Drift

namespace TwoMode
variable (T : L.TwoMode γ₁ r ωp)

/-- the past together with the whole switching process -/
def past (t : ℝ) : MeasurableSpace T.Ω := T.𝓕 t ⊔ ⨆ v, MeasurableSpace.comap (T.ξ v) inferInstance

lemma measurable_ξ_time (t : ℝ) : Measurable (T.ξ t) := T.measurable_ξ.comp measurable_prodMk_left
lemma measurable_g_time (t : ℝ) (s : ℤˣ) (m : ℕ) : Measurable fun ω => T.g t ω s m := (T.measurable_g s m).comp measurable_prodMk_left

lemma past_le (t : ℝ) : T.past t ≤ T.mΩ := sup_le (T.𝓕_le t) (iSup_le fun v => (T.measurable_ξ_time v).comap_le)

lemma abs_ξ (t : ℝ) (ω : T.Ω) : |T.ξ t ω| ≤ 1 := by rcases T.telegraph t ω with h | h <;> simp [h]

lemma variance_lt_top (s : ℤˣ) (m : ℕ) : ∫⁻ ω, ‖T.g 0 ω s m‖ₑ ^ 2 ∂T.μ < ∞ :=
  lt_of_le_of_lt (lintegral_mono fun ω => ENNReal.le_tsum (f := fun m => ‖T.g 0 ω s m‖ₑ ^ 2) m) (T.finite_energy s)

lemma memLp_g {t : ℝ} (ht : 0 ≤ t) (s : ℤˣ) (m : ℕ) : MemLp (fun ω => T.g t ω s m) 2 T.μ :=
  memLp_two_of_lintegral (T.measurable_g_time t s m).aestronglyMeasurable (by rw [T.stationary_energy t s m ht]; exact T.variance_lt_top s m)

/-- the drift of the branch `s` in shell `m` -/
noncomputable def slope (s : ℤˣ) (m : ℕ) (z : ℝ × T.Ω) : ℂ := L.drift γ₁ ωp s (T.ξ z.1 z.2) (T.g z.1 z.2) m

lemma measurable_slope (s : ℤˣ) (m : ℕ) : Measurable (T.slope s m) := measurable_drift T.measurable_ξ T.measurable_g s m

lemma measurable_slope_past (t : ℝ) (s : ℤˣ) (m : ℕ) : Measurable[T.𝓕 t] fun ω => T.slope s m (t, ω) :=
  @measurable_drift L γ₁ ωp T.Ω (T.𝓕 t) (T.ξ t) (T.g t) (T.adapted_ξ t) (T.adapted_g t) s m

lemma memLp_slope {t : ℝ} (ht : 0 ≤ t) (s : ℤˣ) (m : ℕ) : MemLp (fun ω => T.slope s m (t, ω)) 2 T.μ :=
  memLp_drift (T.measurable_ξ_time t) (T.abs_ξ t) (T.measurable_g_time t) (fun s m => T.memLp_g ht s m) s m

/-! ### The noise -/

/-- the noise in shell `m`, as a function of the noise vector of both branches -/
def onShell (s : ℤˣ) (m : ℕ) (w : ℤˣ → ℂ) : ℂ := if m = 0 then w s else 0

lemma measurable_onShell (s : ℤˣ) (m : ℕ) : Measurable (onShell s m) := by
  unfold onShell; split_ifs <;> fun_prop

/-- the noise vector between the times `t` and `1` -/
def future (t : ℝ) (ω : T.Ω) (s : ℤˣ) : ℂ := T.W 1 ω s - T.W t ω s

lemma measurable_future (t : ℝ) : Measurable (T.future t) :=
  measurable_pi_iff.2 fun s => ((T.measurable_W s).comp measurable_prodMk_left).sub ((T.measurable_W s).comp measurable_prodMk_left)

lemma memLp_future {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (s : ℤˣ) (m : ℕ) : MemLp (fun ω => onShell s m (T.future t ω)) 2 T.μ := by
  unfold onShell
  split_ifs
  · exact T.noise_memLp t 1 s h0 h1
  · exact MemLp.zero'

lemma lintegral_future_le (hQ : 0 ≤ L.Q) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (s : ℤˣ) (m : ℕ) :
    ∫⁻ ω, ‖onShell s m (T.future t ω)‖ₑ ^ 2 ∂T.μ ≤ ENNReal.ofReal (2 * L.Q) := by
  unfold onShell
  split_ifs with hm
  · have h2 : MemLp (fun ω => T.future t ω s) 2 T.μ := T.noise_memLp t 1 s h0 h1
    have h3 : ∫ ω, ‖T.future t ω s‖ ^ 2 ∂T.μ = 2 * L.Q * (1 - t) := by
      have h4 := T.noise_cov t 1 s s h0 h1
      rw [if_pos rfl] at h4
      have h5 : ∫ ω, (T.W 1 ω s - T.W t ω s) * conj (T.W 1 ω s - T.W t ω s) ∂T.μ = ((∫ ω, ‖T.future t ω s‖ ^ 2 ∂T.μ : ℝ) : ℂ) := by
        rw [← integral_complex_ofReal]
        refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
        simp only [future]
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [h5] at h4
      exact_mod_cast h4
    have h6 : ∫⁻ ω, ‖T.future t ω s‖ₑ ^ 2 ∂T.μ = ENNReal.ofReal (∫ ω, ‖T.future t ω s‖ ^ 2 ∂T.μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal h2.norm.integrable_sq (Eventually.of_forall fun ω => by positivity)]
      simp only [enorm_sq_eq]
    rw [h6, h3]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  · simp

/-- the future noise is independent of the past and of the switching process -/
lemma integral_mul_future {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) {Z : T.Ω → ℂ} (hZ : Measurable[T.past t] Z) (hZi : Integrable Z T.μ)
    {c : (ℤˣ → ℂ) → ℂ} (hc : Measurable c) (hci : Integrable (fun ω => c (T.future t ω)) T.μ) :
    Integrable (fun ω => Z ω * c (T.future t ω)) T.μ ∧
      ∫ ω, Z ω * c (T.future t ω) ∂T.μ = (∫ ω, Z ω ∂T.μ) * ∫ ω, c (T.future t ω) ∂T.μ := by
  have hind : IndepFun Z (fun ω => c (T.future t ω)) T.μ := by
    rw [IndepFun_iff_Indep]
    refine indep_of_indep_of_le_left (indep_of_indep_of_le_right (T.noise_indep t 1 h0 h1).symm ?_) hZ.comap_le
    exact (hc.comp (comap_measurable _)).comap_le
  exact ⟨hind.integrable_mul hZi hci, hind.integral_fun_mul_eq_mul_integral hZi.1 hci.1⟩

lemma future_mean {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (s : ℤˣ) (m : ℕ) : ∫ ω, onShell s m (T.future t ω) ∂T.μ = 0 := by
  unfold onShell
  split_ifs
  · exact T.noise_mean t 1 s h0 h1
  · simp

lemma W_zero (hL : L.Admissible) (s : ℤˣ) : ∀ᵐ ω ∂T.μ, T.W 0 ω s = 0 := by
  have h0 : ((0 : ℕ) : ℕ∞) < L.M := lt_of_lt_of_le (by norm_num) hL.size.1
  filter_upwards [T.equation s 0 h0] with ω hω
  have := (hω 0 le_rfl).2
  rw [intervalIntegral.integral_same, add_zero, if_pos rfl] at this
  linear_combination -this

/-! ### Weights -/

/-- a bounded weight process with an exponential Markov property: the constant `1`, or the switching process -/
structure Weight (η : ℝ → T.Ω → ℝ) (q : ℝ) : Prop where
  meas : Measurable fun z : ℝ × T.Ω => η z.1 z.2
  bdd : ∀ t ω, |η t ω| ≤ 1
  past : ∀ t u, Measurable[T.past t] (η u)
  markov : ∀ t, 0 ≤ t → t ≤ 1 → ∀ Z : T.Ω → ℂ, Measurable[T.𝓕 t] Z → Integrable Z T.μ →
    ∫ ω, η 1 ω * Z ω ∂T.μ = Real.exp (-q * (1 - t)) * ∫ ω, η t ω * Z ω ∂T.μ

lemma weight_one : T.Weight (fun _ _ => 1) 0 where
  meas := measurable_const
  bdd _ _ := by simp
  past _ _ := measurable_const
  markov _ _ _ _ _ _ := by simp

lemma weight_ξ : T.Weight T.ξ r where
  meas := T.measurable_ξ
  bdd := T.abs_ξ
  past t u := (comap_measurable (T.ξ u)).mono ((le_iSup (fun v => MeasurableSpace.comap (T.ξ v) inferInstance) u).trans le_sup_right) le_rfl
  markov t h0 h1 Z hZ hZi := by
    have real : ∀ Y : T.Ω → ℝ, Measurable[T.𝓕 t] Y → Integrable Y T.μ →
        ∫ ω, T.ξ 1 ω * Y ω ∂T.μ = Real.exp (-r * (1 - t)) * ∫ ω, T.ξ t ω * Y ω ∂T.μ := by
      intro Y hY hYi
      have i1 : Integrable (T.ξ 1) T.μ := Integrable.of_bound (T.measurable_ξ_time 1).aestronglyMeasurable 1 (Eventually.of_forall (T.abs_ξ 1))
      have i2 : Integrable (T.ξ 1 * Y) T.μ := hYi.bdd_mul (c := 1) (T.measurable_ξ_time 1).aestronglyMeasurable (Eventually.of_forall (T.abs_ξ 1))
      have h2 := condExp_mul_of_stronglyMeasurable_right (m := T.𝓕 t) (μ := T.μ) hY.stronglyMeasurable i2 i1
      calc ∫ ω, T.ξ 1 ω * Y ω ∂T.μ = ∫ ω, (T.μ[T.ξ 1 * Y | T.𝓕 t]) ω ∂T.μ := (integral_condExp (T.𝓕_le t)).symm
        _ = ∫ ω, Real.exp (-r * (1 - t)) * (T.ξ t ω * Y ω) ∂T.μ := by
          refine integral_congr_ae ?_
          filter_upwards [h2, T.telegraph_markov t 1 h0 h1] with ω h3 h4
          rw [h3, Pi.mul_apply, h4]; ring
        _ = _ := integral_const_mul _ _
    have hb : ∀ u, Integrable (fun ω => (T.ξ u ω : ℂ) * Z ω) T.μ := fun u =>
      hZi.bdd_mul (c := 1) (Complex.measurable_ofReal.comp (T.measurable_ξ_time u)).aestronglyMeasurable
        (Eventually.of_forall fun ω => by simpa using T.abs_ξ u ω)
    have hre : ∀ u, (∫ ω, (T.ξ u ω : ℂ) * Z ω ∂T.μ).re = ∫ ω, T.ξ u ω * (Z ω).re ∂T.μ := fun u => by
      have := Complex.reCLM.integral_comp_comm (hb u)
      simpa using this.symm
    have him : ∀ u, (∫ ω, (T.ξ u ω : ℂ) * Z ω ∂T.μ).im = ∫ ω, T.ξ u ω * (Z ω).im ∂T.μ := fun u => by
      have := Complex.imCLM.integral_comp_comm (hb u)
      simpa using this.symm
    apply Complex.ext
    · rw [Complex.re_ofReal_mul, hre, hre]
      exact real _ (Complex.measurable_re.comp hZ) hZi.re
    · rw [Complex.im_ofReal_mul, him, him]
      exact real _ (Complex.measurable_im.comp hZ) hZi.im

/-! ### The moment identity -/

lemma integrable_mul_conj {α : Type*} [MeasurableSpace α] {κ : Measure α} {f g : α → ℂ} (hf : MemLp f 2 κ) (hg : MemLp g 2 κ) :
    Integrable (fun x => f x * conj (g x)) κ := (integrable_conj_mul hg hf).congr (Eventually.of_forall fun x => mul_comm _ _)

lemma integrable_weight_mul {α : Type*} [MeasurableSpace α] {κ : Measure α} {η : α → ℝ} {f : α → ℂ} (hη : Measurable η) (h1 : ∀ a, |η a| ≤ 1)
    (hf : Integrable f κ) : Integrable (fun a => (η a : ℂ) * f a) κ :=
  hf.bdd_mul (c := 1) (Complex.measurable_ofReal.comp hη).aestronglyMeasurable (Eventually.of_forall fun a => by simpa using h1 a)

/-- time in `[0, 1]` and probability together -/
noncomputable def rho : Measure (ℝ × T.Ω) := (volume.restrict (Icc (0 : ℝ) 1)).prod T.μ

instance : IsFiniteMeasure T.rho := by unfold rho; infer_instance

lemma memLp_rho_of_bound {F : ℝ × T.Ω → ℂ} (hF : Measurable F) {B : ℝ≥0∞} (hB : B < ∞)
    (h : ∀ t, 0 ≤ t → t ≤ 1 → ∫⁻ ω, ‖F (t, ω)‖ₑ ^ 2 ∂T.μ ≤ B) : MemLp F 2 T.rho := by
  refine memLp_two_of_lintegral hF.aestronglyMeasurable ?_
  have h1 : ∫⁻ z, ‖F z‖ₑ ^ 2 ∂T.rho = ∫⁻ t in Icc (0 : ℝ) 1, ∫⁻ ω, ‖F (t, ω)‖ₑ ^ 2 ∂T.μ := lintegral_prod _ (hF.enorm.pow_const 2).aemeasurable
  rw [h1]
  refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Icc fun t ht => h t ht.1 ht.2) ?_
  simpa using hB

lemma memLp_rho_g (s : ℤˣ) (m : ℕ) : MemLp (fun z : ℝ × T.Ω => T.g z.1 z.2 s m) 2 T.rho :=
  T.memLp_rho_of_bound (T.measurable_g s m) (T.variance_lt_top s m) fun t h0 _ => (T.stationary_energy t s m h0).le

lemma memLp_rho_slope (s : ℤˣ) (m : ℕ) : MemLp (T.slope s m) 2 T.rho :=
  memLp_drift T.measurable_ξ (fun z => T.abs_ξ z.1 z.2) T.measurable_g (fun s m => T.memLp_rho_g s m) s m

lemma measurable_future_joint (s : ℤˣ) (m : ℕ) : Measurable fun z : ℝ × T.Ω => onShell s m (T.future z.1 z.2) := by
  refine (measurable_onShell s m).comp (measurable_pi_iff.2 fun s => ?_)
  exact ((T.measurable_W s).comp (measurable_const.prodMk measurable_snd)).sub (T.measurable_W s)

lemma memLp_rho_future (hQ : 0 ≤ L.Q) (s : ℤˣ) (m : ℕ) : MemLp (fun z : ℝ × T.Ω => onShell s m (T.future z.1 z.2)) 2 T.rho :=
  T.memLp_rho_of_bound (T.measurable_future_joint s m) ENNReal.ofReal_lt_top fun _ h0 h1 => T.lintegral_future_le hQ h0 h1 s m

/-- **The moment identity** between the times `0` and `1`, with a weight. -/
theorem weighted_moment (hL : L.Admissible) {η : ℝ → T.Ω → ℝ} {q : ℝ} (hη : T.Weight η q) (s₁ s₂ : ℤˣ) {m n : ℕ}
    (hm : (m : ℕ∞) < L.M) (hn : (n : ℕ∞) < L.M) :
    ∫ ω, η 1 ω * (T.g 1 ω s₁ m * conj (T.g 1 ω s₂ n)) ∂T.μ =
      Real.exp (-q) * ∫ ω, η 0 ω * (T.g 0 ω s₁ m * conj (T.g 0 ω s₂ n)) ∂T.μ +
      (∫ t in Icc (0 : ℝ) 1, Real.exp (-q * (1 - t)) *
        ∫ ω, η t ω * (T.slope s₁ m (t, ω) * conj (T.g t ω s₂ n) + T.g t ω s₁ m * conj (T.slope s₂ n (t, ω))) ∂T.μ) +
      (∫ ω, (η 1 ω : ℂ) ∂T.μ) * if m = 0 ∧ n = 0 ∧ s₁ = s₂ then ((2 * L.Q : ℝ) : ℂ) else 0 := by
  have hQ := hL.Q_pos.le
  have hη1 : ∀ t, Measurable (η t) := fun t => hη.meas.comp measurable_prodMk_left
  -- the processes shifted by the future noise
  set u : ℝ × T.Ω → ℂ := fun z => onShell s₁ m (T.future z.1 z.2) with hu
  set v : ℝ × T.Ω → ℂ := fun z => onShell s₂ n (T.future z.1 z.2) with hv
  set X : ℝ × T.Ω → ℂ := fun z => T.g z.1 z.2 s₁ m + u z with hX
  set Y : ℝ × T.Ω → ℂ := fun z => T.g z.1 z.2 s₂ n + v z with hY
  set a := T.slope s₁ m with ha
  set b := T.slope s₂ n with hb
  set H : ℝ × T.Ω → ℂ := fun z => conj (b z) * X z + conj (Y z) * a z with hH
  -- each shifted process is an integral in time
  have shifted : ∀ (s : ℤˣ) (k : ℕ), (k : ℕ∞) < L.M → ∀ᵐ ω ∂T.μ, IntervalIntegrable (fun t => T.slope s k (t, ω)) volume 0 1 ∧
      ∀ t, 0 ≤ t → t ≤ 1 → T.g t ω s k + onShell s k (T.future t ω) =
        (T.g 0 ω s k + onShell s k (T.future 0 ω)) + ∫ t' in (0 : ℝ)..t, T.slope s k (t', ω) := by
    intro s k hk
    filter_upwards [T.equation s k hk, T.W_zero hL s] with ω hω h0
    refine ⟨(hω 1 zero_le_one).1, fun t ht _ => ?_⟩
    have h1 := (hω t ht).2
    have h2 : ∫ t' in (0 : ℝ)..t, T.slope s k (t', ω) = ∫ u in (0 : ℝ)..t, L.drift γ₁ ωp s (T.ξ u ω) (T.g u ω) k := rfl
    rw [h2, h1]
    unfold onShell future
    split_ifs
    · rw [h0]; ring
    · ring
  have iX : MemLp X 2 T.rho := (T.memLp_rho_g s₁ m).add (T.memLp_rho_future hQ s₁ m)
  have iY : MemLp Y 2 T.rho := (T.memLp_rho_g s₂ n).add (T.memLp_rho_future hQ s₂ n)
  have iH : Integrable H T.rho := (integrable_conj_mul (T.memLp_rho_slope s₂ n) iX).add (integrable_conj_mul iY (T.memLp_rho_slope s₁ m))
  -- the product rule, path by path
  have path : ∀ᵐ ω ∂T.μ, T.g 1 ω s₁ m * conj (T.g 1 ω s₂ n) = X (0, ω) * conj (Y (0, ω)) + ∫ t in Icc (0 : ℝ) 1, H (t, ω) := by
    filter_upwards [shifted s₁ m hm, shifted s₂ n hn] with ω h1 h2
    have h3 := (integral_conj_mul_primitive (a := fun t => b (t, ω)) (b := fun t => a (t, ω)) (u := fun t => Y (t, ω)) (v := fun t => X (t, ω))
      zero_le_one h2.1 h1.1 (fun t h0 h1' => h2.2 t h0 h1') (fun t h0 h1' => h1.2 t h0 h1')).2
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, h3]
    have hend : ∀ (s : ℤˣ) (k : ℕ), onShell s k (T.future 1 ω) = 0 := fun s k => by unfold onShell future; split_ifs <;> simp
    simp only [hX, hY, hu, hv, hend, add_zero]
    ring
  have iprod : Integrable (fun z : ℝ × T.Ω => (η 1 z.2 : ℂ) * H z) T.rho :=
    integrable_weight_mul ((hη1 1).comp measurable_snd) (fun z => hη.bdd 1 z.2) iH
  have iX0 : MemLp (fun ω => X (0, ω)) 2 T.μ := (T.memLp_g le_rfl s₁ m).add (T.memLp_future le_rfl zero_le_one s₁ m)
  have iY0 : MemLp (fun ω => Y (0, ω)) 2 T.μ := (T.memLp_g le_rfl s₂ n).add (T.memLp_future le_rfl zero_le_one s₂ n)
  have istart : Integrable (fun ω => (η 1 ω : ℂ) * (X (0, ω) * conj (Y (0, ω)))) T.μ :=
    integrable_weight_mul (hη1 1) (hη.bdd 1) (integrable_mul_conj iX0 iY0)
  have split : ∫ ω, η 1 ω * (T.g 1 ω s₁ m * conj (T.g 1 ω s₂ n)) ∂T.μ =
      ∫ ω, (η 1 ω : ℂ) * (X (0, ω) * conj (Y (0, ω))) ∂T.μ + ∫ t in Icc (0 : ℝ) 1, ∫ ω, (η 1 ω : ℂ) * H (t, ω) ∂T.μ := by
    have h1 : ∫ z, (η 1 z.2 : ℂ) * H z ∂T.rho = ∫ t in Icc (0 : ℝ) 1, ∫ ω, (η 1 ω : ℂ) * H (t, ω) ∂T.μ := integral_prod _ iprod
    have h2 : ∫ z, (η 1 z.2 : ℂ) * H z ∂T.rho = ∫ ω, (∫ t in Icc (0 : ℝ) 1, (η 1 ω : ℂ) * H (t, ω)) ∂T.μ := integral_prod_symm _ iprod
    have h3 : Integrable (fun ω => ∫ t in Icc (0 : ℝ) 1, (η 1 ω : ℂ) * H (t, ω)) T.μ := iprod.integral_prod_right
    rw [← h1, h2, ← integral_add istart h3]
    refine integral_congr_ae ?_
    filter_upwards [path] with ω hω
    rw [hω, integral_const_mul]; ring
  -- products with the past
  have mη : ∀ t, Measurable[T.past t] fun ω => (η 1 ω : ℂ) := fun t => Complex.measurable_ofReal.comp (hη.past t 1)
  have up : ∀ {t : ℝ} {Z : T.Ω → ℂ}, Measurable[T.𝓕 t] Z → Measurable[T.past t] Z := fun hZ => hZ.mono le_sup_left le_rfl
  have cconj : ∀ (s : ℤˣ) (k : ℕ), Measurable fun w => conj (onShell s k w) := fun s k => Complex.continuous_conj.measurable.comp (measurable_onShell s k)
  have iu : ∀ {t}, 0 ≤ t → t ≤ 1 → ∀ (s : ℤˣ) (k : ℕ), Integrable (fun ω => onShell s k (T.future t ω)) T.μ := fun h0 h1 s k =>
    (T.memLp_future h0 h1 s k).integrable (by norm_num)
  have iuc : ∀ {t}, 0 ≤ t → t ≤ 1 → ∀ (s : ℤˣ) (k : ℕ), Integrable (fun ω => conj (onShell s k (T.future t ω))) T.μ := fun h0 h1 s k =>
    Complex.conjCLE.toContinuousLinearMap.integrable_comp (iu h0 h1 s k)
  have mean_conj : ∀ {t}, 0 ≤ t → t ≤ 1 → ∀ (s : ℤˣ) (k : ℕ), ∫ ω, conj (onShell s k (T.future t ω)) ∂T.μ = 0 := fun h0 h1 s k => by
    rw [integral_conj, T.future_mean h0 h1 s k, map_zero]
  -- the first term
  have first : ∫ ω, (η 1 ω : ℂ) * (X (0, ω) * conj (Y (0, ω))) ∂T.μ =
      Real.exp (-q) * ∫ ω, η 0 ω * (T.g 0 ω s₁ m * conj (T.g 0 ω s₂ n)) ∂T.μ +
        (∫ ω, (η 1 ω : ℂ) ∂T.μ) * if m = 0 ∧ n = 0 ∧ s₁ = s₂ then ((2 * L.Q : ℝ) : ℂ) else 0 := by
    have g1 := T.memLp_g le_rfl s₁ m
    have g2 := T.memLp_g le_rfl s₂ n
    have mg1 : Measurable[T.𝓕 0] fun ω => T.g 0 ω s₁ m := T.adapted_g 0 s₁ m
    have mg2 : Measurable[T.𝓕 0] fun ω => conj (T.g 0 ω s₂ n) := Complex.continuous_conj.measurable.comp (T.adapted_g 0 s₂ n)
    have ig1 : Integrable (fun ω => (η 1 ω : ℂ) * T.g 0 ω s₁ m) T.μ := integrable_weight_mul (hη1 1) (hη.bdd 1) (g1.integrable (by norm_num))
    have ig2 : Integrable (fun ω => (η 1 ω : ℂ) * conj (T.g 0 ω s₂ n)) T.μ :=
      integrable_weight_mul (hη1 1) (hη.bdd 1) (Complex.conjCLE.toContinuousLinearMap.integrable_comp (g2.integrable (by norm_num)))
    have ig12 : Integrable (fun ω => (η 1 ω : ℂ) * (T.g 0 ω s₁ m * conj (T.g 0 ω s₂ n))) T.μ :=
      integrable_weight_mul (hη1 1) (hη.bdd 1) (integrable_mul_conj g1 g2)
    have e1 := T.integral_mul_future le_rfl zero_le_one (Z := fun ω => (η 1 ω : ℂ) * T.g 0 ω s₁ m) ((mη 0).mul (up mg1)) ig1
      (cconj s₂ n) (iuc le_rfl zero_le_one s₂ n)
    have e2 := T.integral_mul_future le_rfl zero_le_one (Z := fun ω => (η 1 ω : ℂ) * conj (T.g 0 ω s₂ n)) ((mη 0).mul (up mg2)) ig2
      (measurable_onShell s₁ m) (iu le_rfl zero_le_one s₁ m)
    have iη : Integrable (fun ω => (η 1 ω : ℂ)) T.μ := by
      simpa using integrable_weight_mul (hη1 1) (hη.bdd 1) (integrable_const (1 : ℂ))
    have e3 := T.integral_mul_future le_rfl zero_le_one (Z := fun ω => (η 1 ω : ℂ)) (mη 0) iη
      (c := fun w => onShell s₁ m w * conj (onShell s₂ n w)) ((measurable_onShell s₁ m).mul (cconj s₂ n))
      (integrable_mul_conj (T.memLp_future le_rfl zero_le_one s₁ m) (T.memLp_future le_rfl zero_le_one s₂ n))
    have hcov : ∫ ω, onShell s₁ m (T.future 0 ω) * conj (onShell s₂ n (T.future 0 ω)) ∂T.μ =
        if m = 0 ∧ n = 0 ∧ s₁ = s₂ then ((2 * L.Q : ℝ) : ℂ) else 0 := by
      unfold onShell
      by_cases h1 : m = 0
      · by_cases h2 : n = 0
        · have := T.noise_cov 0 1 s₁ s₂ le_rfl zero_le_one
          simp only [h1, h2, if_true, true_and]
          simpa [future] using this
        · simp [h2]
      · simp [h1]
    have e4 := hη.markov 0 le_rfl zero_le_one (fun ω => T.g 0 ω s₁ m * conj (T.g 0 ω s₂ n)) (mg1.mul mg2) (integrable_mul_conj g1 g2)
    have hexp : ∀ ω, (η 1 ω : ℂ) * (X (0, ω) * conj (Y (0, ω))) = (η 1 ω : ℂ) * (T.g 0 ω s₁ m * conj (T.g 0 ω s₂ n)) +
        ((η 1 ω : ℂ) * T.g 0 ω s₁ m * conj (onShell s₂ n (T.future 0 ω)) +
          ((η 1 ω : ℂ) * conj (T.g 0 ω s₂ n) * onShell s₁ m (T.future 0 ω) +
            (η 1 ω : ℂ) * (onShell s₁ m (T.future 0 ω) * conj (onShell s₂ n (T.future 0 ω))))) := by
      intro ω; simp only [hX, hY, hu, hv, map_add]; ring
    simp only [hexp]
    rw [integral_add ig12 (e1.1.fun_add (e2.1.fun_add e3.1)), integral_add e1.1 (e2.1.fun_add e3.1), integral_add e2.1 e3.1, e1.2, e2.2, e3.2,
      mean_conj le_rfl zero_le_one, T.future_mean le_rfl zero_le_one, hcov, e4]
    simp
  -- the time integral
  have second : ∀ t ∈ Icc (0 : ℝ) 1, ∫ ω, (η 1 ω : ℂ) * H (t, ω) ∂T.μ = Real.exp (-q * (1 - t)) *
      ∫ ω, η t ω * (T.slope s₁ m (t, ω) * conj (T.g t ω s₂ n) + T.g t ω s₁ m * conj (T.slope s₂ n (t, ω))) ∂T.μ := by
    intro t ht
    have g1 := T.memLp_g ht.1 s₁ m
    have g2 := T.memLp_g ht.1 s₂ n
    have p1 := T.memLp_slope ht.1 s₁ m
    have p2 := T.memLp_slope ht.1 s₂ n
    have mg1 := T.adapted_g t s₁ m
    have mg2 : Measurable[T.𝓕 t] fun ω => conj (T.g t ω s₂ n) := Complex.continuous_conj.measurable.comp (T.adapted_g t s₂ n)
    have mp1 := T.measurable_slope_past t s₁ m
    have mp2 : Measurable[T.𝓕 t] fun ω => conj (T.slope s₂ n (t, ω)) := Complex.continuous_conj.measurable.comp (T.measurable_slope_past t s₂ n)
    have ip1 : Integrable (fun ω => (η 1 ω : ℂ) * T.slope s₁ m (t, ω)) T.μ := integrable_weight_mul (hη1 1) (hη.bdd 1) (p1.integrable (by norm_num))
    have ip2 : Integrable (fun ω => (η 1 ω : ℂ) * conj (T.slope s₂ n (t, ω))) T.μ :=
      integrable_weight_mul (hη1 1) (hη.bdd 1) (Complex.conjCLE.toContinuousLinearMap.integrable_comp (p2.integrable (by norm_num)))
    have iZ : Integrable (fun ω => T.slope s₁ m (t, ω) * conj (T.g t ω s₂ n) + T.g t ω s₁ m * conj (T.slope s₂ n (t, ω))) T.μ :=
      (integrable_mul_conj p1 g2).add (integrable_mul_conj g1 p2)
    have e1 := T.integral_mul_future ht.1 ht.2 (Z := fun ω => (η 1 ω : ℂ) * T.slope s₁ m (t, ω)) ((mη t).mul (up mp1)) ip1
      (cconj s₂ n) (iuc ht.1 ht.2 s₂ n)
    have e2 := T.integral_mul_future ht.1 ht.2 (Z := fun ω => (η 1 ω : ℂ) * conj (T.slope s₂ n (t, ω))) ((mη t).mul (up mp2)) ip2
      (measurable_onShell s₁ m) (iu ht.1 ht.2 s₁ m)
    rw [← hη.markov t ht.1 ht.2 (fun ω => T.slope s₁ m (t, ω) * conj (T.g t ω s₂ n) + T.g t ω s₁ m * conj (T.slope s₂ n (t, ω)))
      ((mp1.mul mg2).add (mg1.mul mp2)) iZ]
    have hexp : ∀ ω, (η 1 ω : ℂ) * H (t, ω) =
        (η 1 ω : ℂ) * (T.slope s₁ m (t, ω) * conj (T.g t ω s₂ n) + T.g t ω s₁ m * conj (T.slope s₂ n (t, ω))) +
        ((η 1 ω : ℂ) * T.slope s₁ m (t, ω) * conj (onShell s₂ n (T.future t ω)) +
          (η 1 ω : ℂ) * conj (T.slope s₂ n (t, ω)) * onShell s₁ m (T.future t ω)) := by
      intro ω; simp only [hH, hX, hY, hu, hv, ha, hb, map_add]; ring
    simp only [hexp]
    rw [integral_add (integrable_weight_mul (hη1 1) (hη.bdd 1) iZ) (e1.1.fun_add e2.1), integral_add e1.1 e2.1, e1.2, e2.2,
      mean_conj ht.1 ht.2, T.future_mean ht.1 ht.2, mul_zero, mul_zero, add_zero, add_zero]
  rw [split, first, setIntegral_congr_fun measurableSet_Icc second]
  ring

end TwoMode

end Ladder

end PlasmaEchoes
