-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEchoes.AllShells.Moments
public import PlasmaEchoes.KraichnanFinite

@[expose] public section

/-!
# The covariance on all shells as a limit of truncations

The solutions on the first `N + 2` shells have entries bounded by `Q₀ / γ_⊥`. A subsequence converges entry by entry, and the
equation, the reality, the positive semidefiniteness and the trace bound pass to the limit.
-/

namespace PlasmaEchoes

open Filter Set
open scoped Topology ComplexConjugate ComplexOrder

namespace Ladder.AllShells

variable {L : Ladder} {C : ℕ → ℕ → ℂ}

/-- every entry is bounded by the trace -/
theorem norm_entry_le (hω : 0 ≤ L.omega) (hγ : 0 < L.gamma) (hν : 0 ≤ L.nu) (hC : L.IsCovariance C) {D : ℝ}
    (hK : L.Kraichnan D C) (m n : ℕ) : ‖C m n‖ ≤ L.Q / L.gamma := by
  have hd : ∀ k, (C k k).re ≤ L.Q / L.gamma := fun k => by
    refine le_trans ?_ (trace_le hω hγ hν hC hK (k + 1))
    exact Finset.single_le_sum (f := fun m : ℕ => (C m m).re) (fun m _ => hC.diag_nonneg m) (Finset.self_mem_range_succ k)
  have h0 : 0 ≤ L.Q / L.gamma := (hC.diag_nonneg 0).trans (hd 0)
  refine (sq_le_sq₀ (norm_nonneg _) h0).1 ((hC.norm_sq_le m n).trans ?_)
  rw [sq]
  exact mul_le_mul (hd m) (hd n) (hC.diag_nonneg n) h0

/-- the ladder with the first `N + 2` shells -/
def truncate (L : Ladder) (N : ℕ) : Ladder := { L with M := ((N + 2 : ℕ) : ℕ∞) }

theorem truncate_admissible (hL : L.Admissible) (N : ℕ) : (truncate L N).Admissible where
  omega_pos := hL.omega_pos
  gamma_nonneg := hL.gamma_nonneg
  nu_nonneg := hL.nu_nonneg
  sink := hL.sink
  p_pos := hL.p_pos
  Q_pos := hL.Q_pos
  size := by
    refine ⟨?_, fun _ => ?_⟩
    · simp only [truncate]
      exact_mod_cast (by omega : 1 ≤ N + 2)
    · simp only [truncate]
      exact_mod_cast (by omega : 2 ≤ N + 2)

theorem truncate_link (hM : L.M = ⊤) {N m : ℕ} (hm : m < N + 2) : (truncate L N).link m = L.link m := by
  have h1 : (m : ℕ∞) < ((N + 2 : ℕ) : ℕ∞) := by exact_mod_cast hm
  have h2 : (m : ℕ∞) < ⊤ := ENat.natCast_lt_top m
  simp only [link, truncate, hM, h1, h2, ite_true]

theorem truncate_lyapunov (hM : L.M = ⊤) (X : ℕ → ℕ → ℂ) {N m n : ℕ} (hm : m ≤ N) (hn : n ≤ N) :
    (truncate L N).lyapunov X m n = L.lyapunov X m n := by
  simp only [lyapunov, stream, truncate_link hM (by omega : m < N + 2), truncate_link hM (by omega : m + 1 < N + 2),
    truncate_link hM (by omega : n < N + 2), truncate_link hM (by omega : n + 1 < N + 2)]
  rfl

/-- the left side of the equation at one entry is continuous for the convergence entry by entry -/
theorem tendsto_lyapunov (L : Ladder) {ι : Type*} {l : Filter ι} {Y : ι → ℕ → ℕ → ℂ} {X : ℕ → ℕ → ℂ}
    (h : ∀ m n, Tendsto (fun i => Y i m n) l (𝓝 (X m n))) (m n : ℕ) :
    Tendsto (fun i => L.lyapunov (Y i) m n) l (𝓝 (L.lyapunov X m n)) := by
  simp only [lyapunov, stream]
  exact ((((h _ _).const_mul _).sub ((h _ _).const_mul _)).add (((h _ _).const_mul _).sub ((h _ _).const_mul _))).add
    ((h _ _).const_mul _)

theorem posSemidef_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {Y : ι → ℕ → ℕ → ℂ} {X : ℕ → ℕ → ℂ}
    (h : ∀ m n, Tendsto (fun i => Y i m n) l (𝓝 (X m n))) (hY : ∀ i, Matrix.PosSemidef (Matrix.of (Y i))) :
    Matrix.PosSemidef (Matrix.of X) := by
  refine ⟨?_, fun x => ?_⟩
  · ext m n
    rw [Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.of_apply]
    refine tendsto_nhds_unique (((continuous_star.tendsto _).comp (h n m))) ((h m n).congr fun i => ?_)
    exact ((hY i).isHermitian.apply m n).symm
  · refine ge_of_tendsto' (x := l) (f := fun i => x.sum fun m xm => x.sum fun n xn => star xm * Matrix.of (Y i) m n * xn) ?_
      fun i => (hY i).2 x
    simp only [Finsupp.sum, Matrix.of_apply]
    exact tendsto_finsetSum _ fun m _ => tendsto_finsetSum _ fun n _ => ((h m n).const_mul _).mul_const _

/-- **Existence.** -/
theorem exists_covariance (hL : L.Admissible) (hM : L.M = ⊤) (hγ : 0 < L.gamma) {D : ℝ} (hD : 0 ≤ D) :
    ∃ C, L.IsCovariance C ∧ L.Kraichnan D C ∧ ∀ m n, conj (C m n) = C m n := by
  choose Y hYC hYK hYr _ using fun N => kraichnan_finite (truncate_admissible hL N) (ENat.natCast_ne_top (N + 2)) hD
  have hω : 0 ≤ L.omega := hL.omega_pos.le
  have hν := hL.nu_nonneg
  have hbound : ∀ N m n, ‖Y N m n‖ ≤ L.Q / L.gamma := fun N =>
    norm_entry_le (L := truncate L N) hω hγ hν (hYC N) (hYK N)
  have hcomp : IsCompact (Set.univ.pi fun _ : ℕ => Set.univ.pi fun _ : ℕ => Metric.closedBall (0 : ℂ) (L.Q / L.gamma)) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  obtain ⟨X, -, φ, hφ, hlim⟩ := hcomp.tendsto_subseq (x := Y) fun N => by
    simp only [Set.mem_univ_pi, mem_closedBall_zero_iff]
    exact hbound N
  have h : ∀ m n, Tendsto (fun i => Y (φ i) m n) atTop (𝓝 (X m n)) := fun m n =>
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hlim m) n
  have hpsd := posSemidef_of_tendsto h fun i => (hYC (φ i)).posSemidef
  refine ⟨X, ⟨hpsd, ?_, fun m n hmn => ?_⟩, fun m n => ?_, fun m n => ?_⟩
  · have hnn : ∀ m, 0 ≤ (X m m).re := fun m => (Complex.le_def.1 (hpsd.diag_nonneg (i := m))).1
    refine summable_of_sum_range_le (c := L.Q / L.gamma) hnn fun N => ?_
    refine le_of_tendsto' (tendsto_finsetSum (Finset.range N) fun m _ => (Complex.continuous_re.tendsto _).comp (h m m)) fun i => ?_
    exact trace_le (L := truncate L (φ i)) hω hγ hν (hYC _) (hYK _) N
  · exact absurd ⟨hM ▸ ENat.natCast_lt_top m, hM ▸ ENat.natCast_lt_top n⟩ hmn
  · refine tendsto_nhds_unique (f := fun i => L.lyapunov (Y (φ i)) m n +
      2 * D * (Y (φ i) m n - (-1) ^ m * Y (φ i) m n * (-1) ^ n)) (l := atTop) ?_ ?_
    · exact (tendsto_lyapunov L h m n).add (((h m n).sub (((h m n).const_mul _).mul_const _)).const_mul _)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (max m n)] with i hi
      have h1 : max m n ≤ φ i := hi.trans (hφ.id_le i)
      have h2 := hYK (φ i) m n
      rw [truncate_lyapunov hM _ ((le_max_left m n).trans h1) ((le_max_right m n).trans h1)] at h2
      rw [h2]
      rfl
  · exact tendsto_nhds_unique ((Complex.continuous_conj.tendsto _).comp (h m n)) ((h m n).congr fun i => (hYr (φ i) m n).symm)

end Ladder.AllShells

end PlasmaEchoes
