-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEchoes.AllShells
public import PlasmaEchoes.ClosedForm
public import PlasmaEchoes.Heating.Difference

@[expose] public section

/-!
# Theorem 3.3 (3c): the heating law
-/

namespace PlasmaEchoes

open Filter Set MeasureTheory Asymptotics
open scoped Topology ComplexConjugate ComplexOrder

namespace Ladder

variable {L : Ladder}

/-- **Theorem 3.3 (3), the heating law**, on all shells, for `γ_⊥, Q₀ > 0`. For every positive integer `p` the weighted trace converges as `ν → 0+` to its value at `ν = 0`,
and the collisional fraction divided by `ν` converges to the Touchard coefficient. -/
theorem heating_law (hM : L.M = ⊤) (hω : 0 < L.omega) (hγ : 0 < L.gamma) (hQ : 0 < L.Q) (hp : 0 < L.p) {D : ℝ} (hD : 0 ≤ D)
    {C : ℝ → ℕ → ℕ → ℂ} (hC : ∀ ν > 0, ({L with nu := ν} : Ladder).IsCovariance (C ν) ∧ ({L with nu := ν} : Ladder).Kraichnan D (C ν)) :
    (∀ ν > 0, Summable fun m : ℕ => (m : ℝ) ^ L.p * (C ν m m).re) ∧
    (Summable fun m : ℕ => (m : ℝ) ^ L.p * closedForm L.omega L.gamma D L.Q m m) ∧
    Tendsto (fun ν => ∑' m : ℕ, (m : ℝ) ^ L.p * (C ν m m).re) (𝓝[>] 0)
      (𝓝 (∑' m : ℕ, (m : ℝ) ^ L.p * closedForm L.omega L.gamma D L.Q m m)) ∧
    Tendsto (fun ν => ({L with nu := ν} : Ladder).collisionalFraction (C ν) / ν) (𝓝[>] 0) (𝓝 (touchard L.omega L.gamma D L.p)) := by
  have hL0 : ({L with nu := 0} : Ladder).Admissible :=
    { omega_pos := hω
      gamma_nonneg := hγ.le
      nu_nonneg := le_rfl
      sink := by simpa using hγ
      p_pos := hp
      Q_pos := hQ
      size := by
        have h : ({L with nu := 0} : Ladder).M = ⊤ := hM
        rw [h]
        exact ⟨le_top, fun _ => le_top⟩ }
  obtain ⟨hZ, hKZ⟩ := closedForm_solves hL0 hM rfl hD
  have hmom : HasSum (fun m : ℕ => (m : ℝ) ^ L.p * closedForm L.omega L.gamma D L.Q m m) (L.Q * touchard L.omega L.gamma D L.p) :=
    closedForm_moment hω hγ hD hQ hp
  have hentry : ∀ m : ℕ, Tendsto (fun ν => (C ν m m).re) (𝓝[>] 0) (𝓝 (closedForm L.omega L.gamma D L.Q m m)) := by
    intro m
    set K : ℝ := 4 * (momentBound L.omega L.gamma L.Q (2 * L.p) * momentBound L.omega L.gamma L.Q 0) with hKdef
    have hbound : ∀ ν > 0, ((C ν m m).re - closedForm L.omega L.gamma D L.Q m m) ^ 2 ≤ ν ^ 2 * K / (2 * L.gamma) ^ 2 := by
      intro ν hν
      have h1 := collisionless_difference (L := {L with nu := ν}) hω.le hγ (le_of_lt hν) (hC ν hν).1 hD (hC ν hν).2 hZ hKZ m m
      have h2 : ((C ν m m).re - closedForm L.omega L.gamma D L.Q m m) ^ 2 ≤ ‖C ν m m - (closedForm L.omega L.gamma D L.Q m m : ℂ)‖ ^ 2 := by
        have h3 := Complex.abs_re_le_norm (C ν m m - (closedForm L.omega L.gamma D L.Q m m : ℂ))
        rw [Complex.sub_re, Complex.ofReal_re] at h3
        rw [← sq_abs]
        gcongr
      rw [le_div_iff₀ (by positivity), mul_comm]
      exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans h1
    have hlim : Tendsto (fun ν : ℝ => ν ^ 2 * K / (2 * L.gamma) ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have h : Continuous fun ν : ℝ => ν ^ 2 * K / (2 * L.gamma) ^ 2 := by fun_prop
      simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
    have hsq : Tendsto (fun ν => ((C ν m m).re - closedForm L.omega L.gamma D L.Q m m) ^ 2) (𝓝[>] 0) (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _) (eventually_mem_nhdsWithin.mono hbound) hlim
    have habs := hsq.sqrt
    simp only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] at habs
    exact tendsto_sub_nhds_zero_iff.1 ((tendsto_zero_iff_abs_tendsto_zero _).2 habs)
  have htrace : Tendsto (fun ν => ∑' m : ℕ, (m : ℝ) ^ L.p * (C ν m m).re) (𝓝[>] 0)
      (𝓝 (∑' m : ℕ, (m : ℝ) ^ L.p * closedForm L.omega L.gamma D L.Q m m)) := by
    have hsum : Summable fun m : ℕ => momentBound L.omega L.gamma L.Q (L.p + 2) * (1 / (m : ℝ) ^ 2) :=
      (Real.summable_one_div_nat_pow.2 one_lt_two).mul_left _
    refine tendsto_tsum_of_dominated_convergence hsum (fun m => (hentry m).const_mul _) ?_
    filter_upwards [self_mem_nhdsWithin] with ν hν m
    have hcov := (hC ν hν).1
    have h1 : (m : ℝ) ^ (L.p + 2) * (C ν m m).re ≤ momentBound L.omega L.gamma L.Q (L.p + 2) :=
      diag_moment_le (L := {L with nu := ν}) hω.le hγ (le_of_lt hν) hcov (hC ν hν).2 (L.p + 2) m
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hcov.diag_nonneg m))]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [hp.ne']
    · have hm' : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
      rw [mul_one_div, le_div_iff₀ hm']
      calc _ = (m : ℝ) ^ (L.p + 2) * (C ν m m).re := by ring
        _ ≤ _ := h1
  refine ⟨fun ν hν => (tail_moment (L := {L with nu := ν}) hω.le hγ (le_of_lt hν) (hC ν hν).1 (hC ν hν).2 L.p).1, hmom.summable,
    htrace, ?_⟩
  have hfrac := htrace.div_const L.Q
  rw [hmom.tsum_eq, mul_div_cancel_left₀ _ hQ.ne'] at hfrac
  refine hfrac.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ν hν
  have hν0 : ν ≠ 0 := ne_of_gt hν
  simp only [collisionalFraction, mul_assoc, tsum_mul_left]
  field_simp

end Ladder

end PlasmaEchoes
