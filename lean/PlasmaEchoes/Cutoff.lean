-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEchoes.Defs

@[expose] public section

/-!
# The advection term conserves energy in the limit of a perpendicular cut-off

For `∑ |p_⊥|² |φ_p| < ∞` and square-summable `g, h` the cut-off sum of `h* N[φ, g] + g N[φ, h]*` is bounded uniformly in the
cut-off and tends to zero when the cut-off is removed.
-/

namespace PlasmaEchoes

open Filter Set
open scoped Topology ComplexConjugate

namespace Plasma

variable (P : Plasma)

/-- `k_⊥` as a complex number -/
noncomputable def perp (k : Mode) : ℂ := ⟨P.kx k, P.ky k⟩

lemma perp_sub (k p : Mode) : P.perp (k - p) = P.perp k - P.perp p := by
  apply Complex.ext <;> simp [perp, kx, ky] <;> ring

lemma perp_neg (k : Mode) : P.perp (-k) = -P.perp k := by
  apply Complex.ext <;> simp [perp, kx, ky]

lemma norm_perp_sq (k : Mode) : ‖P.perp k‖ ^ 2 = P.kperpSq k := by
  rw [← Complex.normSq_eq_norm_sq]; simp only [Complex.normSq, perp, kperpSq, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk]; ring

lemma kperpSq_nonneg (k : Mode) : 0 ≤ P.kperpSq k := by rw [← P.norm_perp_sq]; positivity

lemma coupling_eq (p q : Mode) : P.coupling p q = (P.perp p * conj (P.perp q)).im := by
  simp [perp, coupling]; ring

lemma abs_coupling_le (p q : Mode) : |P.coupling p q| ≤ ‖P.perp p‖ * ‖P.perp q‖ := by
  rw [coupling_eq]
  exact (Complex.abs_im_le_norm _).trans (by simp)

lemma coupling_sub (p k : Mode) : P.coupling p (k - p) = P.coupling p k := by
  simp only [coupling, kx, ky, Prod.fst_sub, Prod.snd_sub, Int.cast_sub]; ring

lemma coupling_neg (p k : Mode) : P.coupling (-p) k = -P.coupling p k := by
  simp only [coupling, kx, ky, Prod.fst_neg, Prod.snd_neg, Int.cast_neg]; ring

/-- the lattice has a gap, so `|p_⊥|` is bounded by a multiple of `|p_⊥|²` -/
lemma norm_perp_le (p : Mode) : ‖P.perp p‖ ≤ P.Lperp / (2 * Real.pi) * P.kperpSq p := by
  have hL := P.Lperp_pos
  have hpi := Real.pi_pos
  rw [← P.norm_perp_sq]
  by_cases h0 : p.1 = 0 ∧ p.2.1 = 0
  · have : P.perp p = 0 := by apply Complex.ext <;> simp [perp, kx, ky, h0.1, h0.2]
    simp [this]
  · have h1 : (1 : ℝ) ≤ (p.1 : ℝ) ^ 2 + (p.2.1 : ℝ) ^ 2 := by
      have : (1 : ℤ) ≤ p.1 ^ 2 + p.2.1 ^ 2 := by
        by_contra hc
        have h2 : p.1 ^ 2 + p.2.1 ^ 2 ≤ 0 := by omega
        exact h0 ⟨by nlinarith [sq_nonneg p.1, sq_nonneg p.2.1], by nlinarith [sq_nonneg p.1, sq_nonneg p.2.1]⟩
      exact_mod_cast this
    have h2 : (2 * Real.pi / P.Lperp) ^ 2 ≤ ‖P.perp p‖ ^ 2 := by
      rw [P.norm_perp_sq]; simp only [kperpSq, kx, ky]
      nlinarith [sq_nonneg (2 * Real.pi / P.Lperp)]
    have h3 : 2 * Real.pi / P.Lperp ≤ ‖P.perp p‖ := by
      apply le_of_sq_le_sq h2 (norm_nonneg _)
    have h4 : P.Lperp / (2 * Real.pi) * (2 * Real.pi / P.Lperp) = 1 := by field_simp
    have h5 : 0 < P.Lperp / (2 * Real.pi) := by positivity
    calc ‖P.perp p‖ = P.Lperp / (2 * Real.pi) * (2 * Real.pi / P.Lperp * ‖P.perp p‖) := by rw [← mul_assoc, h4, one_mul]
      _ ≤ P.Lperp / (2 * Real.pi) * ‖P.perp p‖ ^ 2 := by
        rw [sq]; gcongr

/-! ### The cut-off -/

/-- the perpendicular cut-off `max 0 (1 - ε |k_⊥|)` -/
noncomputable def cutoff (ε : ℝ) (k : Mode) : ℝ := max 0 (1 - ε * ‖P.perp k‖)

lemma cutoff_nonneg (ε : ℝ) (k : Mode) : 0 ≤ P.cutoff ε k := le_max_left _ _

lemma cutoff_le_one {ε : ℝ} (hε : 0 ≤ ε) (k : Mode) : P.cutoff ε k ≤ 1 :=
  max_le zero_le_one (by nlinarith [norm_nonneg (P.perp k)])

lemma cutoff_mul_le {ε : ℝ} (hε : 0 < ε) (k : Mode) : P.cutoff ε k * ‖P.perp k‖ ≤ 1 / ε := by
  rw [le_div_iff₀ hε]
  unfold cutoff
  rcases le_total (1 - ε * ‖P.perp k‖) 0 with h | h
  · rw [max_eq_left h]; simp
  · rw [max_eq_right h]; nlinarith [sq_nonneg (ε * ‖P.perp k‖ - 1), norm_nonneg (P.perp k)]

lemma tendsto_cutoff (k : Mode) : Tendsto (fun ε => P.cutoff ε k) (𝓝[>] 0) (𝓝 1) := by
  have : Tendsto (fun ε => P.cutoff ε k) (𝓝 0) (𝓝 (max 0 (1 - 0 * ‖P.perp k‖))) := by
    unfold cutoff
    exact (Continuous.tendsto (by fun_prop) 0)
  simpa using this.mono_left nhdsWithin_le_nhds

lemma cutoff_diff_coupling {ε : ℝ} (hε : 0 < ε) (p k : Mode) :
    |(P.cutoff ε k - P.cutoff ε (k - p)) * P.coupling p (k - p)| ≤ P.kperpSq p := by
  rw [← P.norm_perp_sq, abs_mul]
  have hC1 : |P.coupling p (k - p)| ≤ ‖P.perp p‖ * ‖P.perp (k - p)‖ := P.abs_coupling_le _ _
  have hC2 : |P.coupling p (k - p)| ≤ ‖P.perp p‖ * ‖P.perp k‖ := by rw [coupling_sub]; exact P.abs_coupling_le _ _
  have hd : |‖P.perp k‖ - ‖P.perp (k - p)‖| ≤ ‖P.perp p‖ := by
    rw [show P.perp p = P.perp k - P.perp (k - p) by rw [perp_sub]; abel]
    exact abs_norm_sub_norm_le _ _
  have hl : |P.cutoff ε k - P.cutoff ε (k - p)| ≤ ε * ‖P.perp p‖ := by
    have h1 : |P.cutoff ε k - P.cutoff ε (k - p)| ≤ |(1 - ε * ‖P.perp k‖) - (1 - ε * ‖P.perp (k - p)‖)| := by
      unfold cutoff
      rw [max_comm 0, max_comm 0]
      exact abs_max_sub_max_le_abs _ _ _
    refine h1.trans ?_
    rw [show (1 - ε * ‖P.perp k‖) - (1 - ε * ‖P.perp (k - p)‖) = -(ε * (‖P.perp k‖ - ‖P.perp (k - p)‖)) by ring,
      abs_neg, abs_mul, abs_of_pos hε]
    gcongr
  set a := ‖P.perp k‖
  set b := ‖P.perp (k - p)‖
  set c := ‖P.perp p‖
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have hc : 0 ≤ c := norm_nonneg _
  rcases le_total (ε * b) 1 with h | h
  · calc _ ≤ (ε * c) * (c * b) := by gcongr
      _ = c ^ 2 * (ε * b) := by ring
      _ ≤ c ^ 2 * 1 := by gcongr
      _ = c ^ 2 := mul_one _
  rcases le_total (ε * a) 1 with h' | h'
  · calc _ ≤ (ε * c) * (c * a) := by gcongr
      _ = c ^ 2 * (ε * a) := by ring
      _ ≤ c ^ 2 * 1 := by gcongr
      _ = c ^ 2 := mul_one _
  · have h1 : P.cutoff ε k = 0 := max_eq_left (by linarith)
    have h2 : P.cutoff ε (k - p) = 0 := max_eq_left (by linarith)
    rw [h1, h2]; simp; positivity

/-! ### Triad sums -/

/-- `(p, k) ↦ (p, k - p)` -/
def triadShift : Mode × Mode ≃ Mode × Mode where
  toFun x := (x.1, x.2 - x.1)
  invFun x := (x.1, x.2 + x.1)
  left_inv x := by simp
  right_inv x := by simp

/-- `(p, k) ↦ (-p, k - p)` -/
def triadSwap : Mode × Mode ≃ Mode × Mode where
  toFun x := (-x.1, x.2 - x.1)
  invFun x := (-x.1, x.2 - x.1)
  left_inv x := by simp
  right_inv x := by simp

lemma triad_bound {a b c : Mode → ℝ} (ha : Summable a) (ha0 : ∀ p, 0 ≤ a p) (hb : Summable fun k => b k ^ 2)
    (hc : Summable fun k => c k ^ 2) :
    Summable (fun x : Mode × Mode => a x.1 * |b (x.2 - x.1)| * |c x.2|) ∧
    ∑' x : Mode × Mode, a x.1 * |b (x.2 - x.1)| * |c x.2| ≤ (∑' p, a p) * ((∑' k, b k ^ 2) + ∑' k, c k ^ 2) / 2 := by
  have H1 : Summable fun x : Mode × Mode => a x.1 * b x.2 ^ 2 := ha.mul_of_nonneg hb ha0 (fun _ => sq_nonneg _)
  have H2 : Summable fun x : Mode × Mode => a x.1 * c x.2 ^ 2 := ha.mul_of_nonneg hc ha0 (fun _ => sq_nonneg _)
  have H1' : Summable fun x : Mode × Mode => a x.1 * b (x.2 - x.1) ^ 2 :=
    (triadShift.summable_iff (f := fun x : Mode × Mode => a x.1 * b x.2 ^ 2)).2 H1
  have hle : ∀ x : Mode × Mode, a x.1 * |b (x.2 - x.1)| * |c x.2| ≤
      (a x.1 * b (x.2 - x.1) ^ 2 + a x.1 * c x.2 ^ 2) / 2 := by
    intro x
    have := two_mul_le_add_sq |b (x.2 - x.1)| |c x.2|
    rw [sq_abs, sq_abs] at this
    nlinarith [ha0 x.1]
  have H3 : Summable fun x : Mode × Mode => (a x.1 * b (x.2 - x.1) ^ 2 + a x.1 * c x.2 ^ 2) / 2 := (H1'.add H2).div_const 2
  have H4 := Summable.of_nonneg_of_le (fun x => by have := ha0 x.1; positivity) hle H3
  refine ⟨H4, (H4.tsum_le_tsum hle H3).trans (le_of_eq ?_)⟩
  rw [tsum_div_const, H1'.tsum_add H2, mul_add, ha.tsum_mul_tsum hb H1, ha.tsum_mul_tsum hc H2]
  congr 2
  exact triadShift.tsum_eq (fun x : Mode × Mode => a x.1 * b x.2 ^ 2)

section Trilinear
variable {φ g h : Mode → ℂ}

/-- one term of the cut-off energy sum -/
noncomputable def triadTerm (ε : ℝ) (φ g h : Mode → ℂ) (x : Mode × Mode) : ℂ :=
  P.cutoff ε x.2 * (conj (h x.2) * (P.coupling x.1 (x.2 - x.1) * φ x.1 * g (x.2 - x.1)))

lemma norm_triadTerm_le {ε : ℝ} (hε : 0 < ε) (x : Mode × Mode) : ‖P.triadTerm ε φ g h x‖ ≤
    1 / ε * (P.Lperp / (2 * Real.pi)) * (P.kperpSq x.1 * ‖φ x.1‖ * |‖g (x.2 - x.1)‖| * |‖h x.2‖|) := by
  have h1 := P.cutoff_mul_le hε x.2
  have h2 := P.norm_perp_le x.1
  have h3 : |P.coupling x.1 (x.2 - x.1)| ≤ ‖P.perp x.1‖ * ‖P.perp x.2‖ := by rw [coupling_sub]; exact P.abs_coupling_le _ _
  have h4 := P.cutoff_nonneg ε x.2
  have h5 : P.cutoff ε x.2 * |P.coupling x.1 (x.2 - x.1)| ≤ 1 / ε * (P.Lperp / (2 * Real.pi) * P.kperpSq x.1) := by
    calc _ ≤ P.cutoff ε x.2 * (‖P.perp x.1‖ * ‖P.perp x.2‖) := by gcongr
      _ = (P.cutoff ε x.2 * ‖P.perp x.2‖) * ‖P.perp x.1‖ := by ring
      _ ≤ _ := by gcongr
  have h6 : ‖P.triadTerm ε φ g h x‖ =
      (P.cutoff ε x.2 * |P.coupling x.1 (x.2 - x.1)|) * (‖φ x.1‖ * ‖g (x.2 - x.1)‖ * ‖h x.2‖) := by
    simp only [triadTerm, norm_mul, Complex.norm_real, Real.norm_eq_abs, RCLike.norm_conj, abs_of_nonneg h4]; ring
  rw [h6, abs_norm, abs_norm]
  calc _ ≤ (1 / ε * (P.Lperp / (2 * Real.pi) * P.kperpSq x.1)) * (‖φ x.1‖ * ‖g (x.2 - x.1)‖ * ‖h x.2‖) := by gcongr
    _ = _ := by ring

variable (hφ : Summable fun p => P.kperpSq p * ‖φ p‖) (hg : Summable fun k => ‖g k‖ ^ 2) (hh : Summable fun k => ‖h k‖ ^ 2)
include hφ hg hh

lemma summable_triadTerm {ε : ℝ} (hε : 0 < ε) : Summable (P.triadTerm ε φ g h) :=
  Summable.of_norm_bounded ((triad_bound hφ (fun p => mul_nonneg (P.kperpSq_nonneg p) (norm_nonneg _)) hg hh).1.mul_left _)
    (P.norm_triadTerm_le hε)

lemma tsum_cutoff_advection {ε : ℝ} (hε : 0 < ε) :
    ∑' k, P.cutoff ε k * (conj (h k) * P.advection φ g k) = ∑' x, P.triadTerm ε φ g h x := by
  have hs := P.summable_triadTerm hφ hg hh hε
  rw [← (Equiv.prodComm Mode Mode).tsum_eq (P.triadTerm ε φ g h)]
  refine Eq.trans (tsum_congr fun k => ?_) (Summable.tsum_prod
    (f := fun c => P.triadTerm ε φ g h ((Equiv.prodComm Mode Mode) c)) ((Equiv.prodComm Mode Mode).summable_iff.2 hs)).symm
  simp only [triadTerm, advection, Equiv.prodComm_apply, Prod.swap, tsum_mul_left]

/-- the cut-off energy sum -/
lemma cutoff_energy_eq (hr : ∀ p, φ (-p) = conj (φ p)) {ε : ℝ} (hε : 0 < ε) :
    (∑' k, P.cutoff ε k * (conj (h k) * P.advection φ g k)) + conj (∑' k, P.cutoff ε k * (conj (g k) * P.advection φ h k)) =
    ∑' x : Mode × Mode, (((P.cutoff ε x.2 - P.cutoff ε (x.2 - x.1)) * P.coupling x.1 (x.2 - x.1) : ℝ) : ℂ) *
      (φ x.1 * g (x.2 - x.1) * conj (h x.2)) := by
  have h1 := P.summable_triadTerm hφ hg hh hε
  have h2 := P.summable_triadTerm hφ hh hg hε
  rw [P.tsum_cutoff_advection hφ hg hh hε, P.tsum_cutoff_advection hφ hh hg hε, Complex.conj_tsum,
    ← triadSwap.tsum_eq (fun x => conj (P.triadTerm ε φ h g x)), ← h1.tsum_add]
  · refine tsum_congr fun x => ?_
    have h3 : P.coupling (-x.1) (x.2 - x.1 - -x.1) = -P.coupling x.1 (x.2 - x.1) := by
      rw [coupling_sub, coupling_neg]
    simp only [triadTerm, triadSwap, Equiv.coe_fn_mk, map_mul, Complex.conj_conj, Complex.conj_ofReal, h3, hr]
    push_cast
    rw [show x.2 - x.1 - -x.1 = x.2 by abel]
    ring
  · refine (triadSwap.summable_iff (f := fun x => conj (P.triadTerm ε φ h g x))).2 ?_
    exact (Complex.summable_conj (f := P.triadTerm ε φ h g)).2 h2

lemma norm_diffTerm_le {ε : ℝ} (hε : 0 < ε) (x : Mode × Mode) :
    ‖(((P.cutoff ε x.2 - P.cutoff ε (x.2 - x.1)) * P.coupling x.1 (x.2 - x.1) : ℝ) : ℂ) *
      (φ x.1 * g (x.2 - x.1) * conj (h x.2))‖ ≤ P.kperpSq x.1 * ‖φ x.1‖ * |‖g (x.2 - x.1)‖| * |‖h x.2‖| := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_norm, abs_norm]
  calc _ ≤ P.kperpSq x.1 * ‖φ x.1 * g (x.2 - x.1) * conj (h x.2)‖ := by
        gcongr; exact P.cutoff_diff_coupling hε _ _
    _ = _ := by simp only [norm_mul, RCLike.norm_conj]; ring

/-- the bound, uniform in the cut-off -/
theorem norm_cutoff_energy_le (hr : ∀ p, φ (-p) = conj (φ p)) {ε : ℝ} (hε : 0 < ε) :
    ‖(∑' k, P.cutoff ε k * (conj (h k) * P.advection φ g k)) +
      conj (∑' k, P.cutoff ε k * (conj (g k) * P.advection φ h k))‖ ≤
    (∑' p, P.kperpSq p * ‖φ p‖) * ((∑' k, ‖g k‖ ^ 2) + ∑' k, ‖h k‖ ^ 2) / 2 := by
  have hb := triad_bound hφ (fun p => mul_nonneg (P.kperpSq_nonneg p) (norm_nonneg _)) hg hh
  rw [P.cutoff_energy_eq hφ hg hh hr hε]
  exact (tsum_of_norm_bounded hb.1.hasSum (P.norm_diffTerm_le hφ hg hh hε)).trans hb.2

/-- removing the cut-off -/
theorem tendsto_cutoff_energy (hr : ∀ p, φ (-p) = conj (φ p)) :
    Tendsto (fun ε => (∑' k, P.cutoff ε k * (conj (h k) * P.advection φ g k)) +
      conj (∑' k, P.cutoff ε k * (conj (g k) * P.advection φ h k))) (𝓝[>] 0) (𝓝 0) := by
  have hb := triad_bound hφ (fun p => mul_nonneg (P.kperpSq_nonneg p) (norm_nonneg _)) hg hh
  have key : Tendsto (fun ε => ∑' x : Mode × Mode,
      (((P.cutoff ε x.2 - P.cutoff ε (x.2 - x.1)) * P.coupling x.1 (x.2 - x.1) : ℝ) : ℂ) *
        (φ x.1 * g (x.2 - x.1) * conj (h x.2))) (𝓝[>] 0) (𝓝 (∑' _ : Mode × Mode, (0 : ℂ))) := by
    refine tendsto_tsum_of_dominated_convergence hb.1 (fun x => ?_) ?_
    · have h1 : Tendsto (fun ε => (P.cutoff ε x.2 - P.cutoff ε (x.2 - x.1)) * P.coupling x.1 (x.2 - x.1)) (𝓝[>] 0)
          (𝓝 ((1 - 1) * P.coupling x.1 (x.2 - x.1))) := ((P.tendsto_cutoff _).sub (P.tendsto_cutoff _)).mul_const _
      have h2 := ((Complex.continuous_ofReal.tendsto _).comp h1).mul_const (φ x.1 * g (x.2 - x.1) * conj (h x.2))
      simpa using h2
    · filter_upwards [self_mem_nhdsWithin] with ε hε x using P.norm_diffTerm_le hφ hg hh hε x
  rw [tsum_zero] at key
  refine key.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (P.cutoff_energy_eq hφ hg hh hr hε).symm

end Trilinear

end Plasma

end PlasmaEchoes
