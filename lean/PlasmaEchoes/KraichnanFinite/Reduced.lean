-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEchoes.KraichnanFinite.Energy

@[expose] public section

/-!
# Tools for the elimination of the odd entries

Streaming changes the parity of `m + n`. The square `-S S` of the flow, divided by a positive weight, is a positive form.
-/

namespace PlasmaEchoes

open Filter Set
open scoped Topology ComplexConjugate ComplexOrder

namespace Ladder

variable {L : Ladder}

namespace Truncated

lemma flow_add (X Y : ℕ → ℕ → ℂ) (m n : ℕ) : L.flow (fun i j => X i j + Y i j) m n = L.flow X m n + L.flow Y m n := by
  simp only [flow, stream]; ring

/-- the flow at `(m, n)` uses the four neighbours -/
lemma flow_congr {X Y : ℕ → ℕ → ℂ} {m n : ℕ} (h : ∀ i j : ℕ, |(i : ℤ) - m| + |(j : ℤ) - n| = 1 → X i j = Y i j) :
    L.flow X m n = L.flow Y m n := by
  unfold flow
  congr 1
  · exact stream_congr (h _ _ (by simp only [Int.abs_eq_natAbs]; omega)) fun hm => h _ _ (by simp only [Int.abs_eq_natAbs]; omega)
  · exact stream_congr (h _ _ (by simp only [Int.abs_eq_natAbs]; omega)) fun hm => h _ _ (by simp only [Int.abs_eq_natAbs]; omega)

/-- the flow of a matrix vanishes at `(m, n)` if the matrix has no entries of the other parity -/
lemma flow_eq_zero_of_parity {X : ℕ → ℕ → ℂ} {m n : ℕ} (h : ∀ i j, ¬ (Even (i + j) ↔ Even (m + n)) → X i j = 0) : L.flow X m n = 0 := by
  have h1 : L.flow X m n = L.flow (fun _ _ => 0) m n := flow_congr fun i j hij => h i j (by
    simp only [Int.abs_eq_natAbs] at hij
    rw [Nat.even_iff, Nat.even_iff]; omega)
  rw [h1]; simp [flow, stream]

/-- the outer flow moves to the other side -/
lemma ip_flow_div {M : ℕ} (hM : L.M = M) (X Y : ℕ → ℕ → ℂ) (w : ℕ → ℕ → ℝ) :
    ip M X (L.flow fun m n => -L.flow Y m n / (w m n : ℂ)) =
      ∑ m ∈ Finset.range M, ∑ n ∈ Finset.range M, conj (L.flow X m n) * L.flow Y m n / (w m n : ℂ) := by
  rw [ip_flow hM]
  simp only [ip, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => by ring

end Truncated

end Ladder

end PlasmaEchoes
