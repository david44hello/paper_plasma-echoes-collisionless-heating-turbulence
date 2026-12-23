-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEchoes.Polarization

@[expose] public section

/-!
# Theorem 3.2, parts (1), (2) and (4): parity, triad classes, bandwidth barrier
-/

namespace PlasmaEchoes

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology ComplexConjugate

namespace Plasma

variable (P : Plasma)

/-- **Theorem 3.2 (1).** The parity operator is unitary and Hermitian on `ℓ²`, `P² = 1`, and it anticommutes with the streaming. The
Hermitian symmetry is stated for square summable sequences, the rest entry by entry. -/
theorem chiral_anticommutation (k : Mode) :
    (∀ ψ, parity (parity ψ) = ψ) ∧ (∀ ψ m, parity (P.streaming k ψ) m + P.streaming k (parity ψ) m = 0) ∧
    (∀ ψ m, ‖parity ψ m‖ = ‖ψ m‖) ∧ ∀ ψ χ : ℕ → ℂ, (Summable fun m => ‖ψ m‖ ^ 2) → (Summable fun m => ‖χ m‖ ^ 2) →
      ∑' m, conj (parity ψ m) * χ m = ∑' m, conj (ψ m) * parity χ m := by
  have hsq : ∀ m : ℕ, ((-1 : ℂ)) ^ m * (-1) ^ m = 1 := fun m => by rw [← mul_pow]; simp
  refine ⟨fun ψ => ?_, fun ψ m => ?_, fun ψ m => ?_, fun ψ χ _ _ => tsum_congr fun m => ?_⟩
  · ext m; simp only [parity]; rw [← mul_assoc, hsq, one_mul]
  · rcases m with _ | m
    · simp [parity, streaming]
    · simp only [parity, streaming, Nat.add_sub_cancel, pow_succ]; ring
  · simp [parity]
  · simp only [parity, map_mul, map_pow, map_neg, map_one]; ring

/-- In the rotated basis the phase mixing term becomes `S_k`. -/
theorem rotated_streaming {k : Mode} (hk : P.kpar k ≠ 0) (g : ℕ → Mode → ℂ) (m : ℕ) :
    (Complex.I * (SignType.sign (P.kpar k) : ℝ)) ^ m *
      (Complex.I * (P.kpar k * P.vth : ℝ) * ((√(m + 1 : ℝ) : ℝ) * g (m + 1) k + (√(m : ℝ) : ℝ) * g (m - 1) k)) =
      P.streaming k (fun m => P.rotated g m k) m := by
  have h2 := P.sign_sq hk
  have habs : |P.kpar k| = (SignType.sign (P.kpar k) : ℝ) * P.kpar k := by rw [sign_mul_self]
  simp only [streaming, rotated, habs]
  set s : ℝ := (SignType.sign (P.kpar k) : ℝ)
  have h3 : (s : ℂ) * s = 1 := by have := congrArg (fun x : ℝ => (x : ℂ)) h2; push_cast at this; linear_combination this
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  rcases m with _ | m
  · simp
    linear_combination (-(Complex.I * (P.kpar k) * P.vth * g 1 k)) * h3
  · simp only [Nat.add_sub_cancel, pow_succ]
    push_cast
    linear_combination (-((Complex.I * (s : ℂ)) ^ m * Complex.I * s * (P.kpar k) * P.vth * √((m : ℝ) + 1 + 1) * Complex.I * g (m + 1 + 1) k)) * h3 +
      ((Complex.I * (s : ℂ)) ^ m * s * (P.kpar k) * P.vth * √((m : ℝ) + 1) * g m k) * hI

lemma factor_same {k q : Mode} (h : 0 < P.kpar k * P.kpar q) (m : ℕ) (z : ℂ) :
    (Complex.I * (SignType.sign (P.kpar k) : ℝ)) ^ m * z = (Complex.I * (SignType.sign (P.kpar q) : ℝ)) ^ m * z := by
  have : SignType.sign (P.kpar k) = SignType.sign (P.kpar q) := by
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with h' | h'
    · rw [sign_pos h'.1, sign_pos h'.2]
    · rw [sign_neg h'.1, sign_neg h'.2]
  rw [this]

lemma factor_flip {k q : Mode} (h : P.kpar k * P.kpar q < 0) (m : ℕ) (z : ℂ) :
    (Complex.I * (SignType.sign (P.kpar k) : ℝ)) ^ m * z = (-1) ^ m * ((Complex.I * (SignType.sign (P.kpar q) : ℝ)) ^ m * z) := by
  have : ((SignType.sign (P.kpar k) : ℝ) : ℂ) = -((SignType.sign (P.kpar q) : ℝ) : ℂ) := by
    rcases mul_neg_iff.1 h with h' | h'
    · rw [sign_pos h'.1, sign_neg h'.2]; simp
    · rw [sign_neg h'.1, sign_pos h'.2]; simp
  rw [this, ← mul_assoc, ← mul_pow]; congr 2; ring

lemma summable_class {φ w : Mode → ℂ} {k : Mode} (hs : Summable fun p => (P.coupling p (k - p) : ℂ) * φ p * w (k - p)) (A : Mode → Prop) [DecidablePred A] :
    Summable fun p => if A (k - p) then (P.coupling p (k - p) : ℂ) * φ p * w (k - p) else 0 :=
  Summable.of_norm_bounded hs.norm fun p => by split_ifs <;> [exact le_rfl; exact norm_zero.trans_le (norm_nonneg _)]

lemma bracketOn_eq (A : Mode → Prop) [DecidablePred A] (φ w : Mode → ℂ) (k : Mode) :
    P.bracketOn A φ w k = ∑' p : Mode, if A (k - p) then (P.coupling p (k - p) : ℂ) * φ p * w (k - p) else 0 := by
  unfold bracketOn; congr!

/-- **Theorem 3.2 (2), the three classes of triads.** For `k_∥ ≠ 0` the rotated bracket splits into the same-sign part, the
sign-flipping part with the factor `(-1)^m`, and the part that comes from the flute modes. -/
theorem triad_split {k : Mode} (hk : P.kpar k ≠ 0) (φ : Mode → ℂ) (g : ℕ → Mode → ℂ) (m : ℕ)
    (hs : Summable fun p => (P.coupling p (k - p) : ℂ) * φ p * g m (k - p)) :
    (Complex.I * (SignType.sign (P.kpar k) : ℝ)) ^ m * P.advection φ (g m) k =
      P.same φ (P.rotated g m) k + (-1) ^ m * P.flip φ (P.rotated g m) k + P.fluteToKinetic φ g m k := by
  classical
  set c := (Complex.I * (SignType.sign (P.kpar k) : ℝ)) ^ m with hc
  have s1 := (P.summable_class hs (fun q => 0 < P.kpar k * P.kpar q)).mul_left c
  have s2 := (P.summable_class hs (fun q => P.kpar k * P.kpar q < 0)).mul_left c
  have s3 := (P.summable_class hs (fun q => P.kpar q = 0)).mul_left c
  have e1 : P.same φ (P.rotated g m) k = ∑' p, c * if 0 < P.kpar k * P.kpar (k - p) then (P.coupling p (k - p) : ℂ) * φ p * g m (k - p) else 0 := by
    unfold same; rw [bracketOn_eq]
    refine tsum_congr fun p => ?_
    split_ifs with h
    · have := P.factor_same h m (g m (k - p))
      simp only [rotated]; linear_combination (-(P.coupling p (k - p) : ℂ) * φ p) * this
    · simp
  have e2 : (-1) ^ m * P.flip φ (P.rotated g m) k = ∑' p, c * if P.kpar k * P.kpar (k - p) < 0 then (P.coupling p (k - p) : ℂ) * φ p * g m (k - p) else 0 := by
    unfold flip; rw [bracketOn_eq, ← tsum_mul_left]
    refine tsum_congr fun p => ?_
    split_ifs with h
    · have := P.factor_flip h m (g m (k - p))
      simp only [rotated]; linear_combination (-(P.coupling p (k - p) : ℂ) * φ p) * this
    · simp
  have e3 : P.fluteToKinetic φ g m k = ∑' p, c * if P.kpar (k - p) = 0 then (P.coupling p (k - p) : ℂ) * φ p * g m (k - p) else 0 := by
    unfold fluteToKinetic; rw [bracketOn_eq, ← tsum_mul_left]
  rw [e1, e2, e3, ← s1.tsum_add s2, ← (s1.add s2).tsum_add s3]
  unfold advection
  rw [← tsum_mul_left]
  refine tsum_congr fun p => ?_
  rcases lt_trichotomy (P.kpar k * P.kpar (k - p)) 0 with h | h | h
  · have h3 : P.kpar (k - p) ≠ 0 := fun h' => by rw [h', mul_zero] at h; exact lt_irrefl _ h
    rw [if_neg (not_lt.2 h.le), if_pos h, if_neg h3]; ring
  · have h3 : P.kpar (k - p) = 0 := (mul_eq_zero.1 h).resolve_left hk
    rw [if_neg (by rw [h]; exact lt_irrefl _), if_neg (by rw [h]; exact lt_irrefl _), if_pos h3]; ring
  · have h3 : P.kpar (k - p) ≠ 0 := fun h' => by rw [h', mul_zero] at h; exact lt_irrefl _ h
    rw [if_pos h, if_neg (not_lt.2 h.le), if_neg h3]; ring

/-- **Theorem 3.2 (2), the sectors.** Same-sign triads preserve the components `g̃^±`, sign-flipping triads exchange them. -/
theorem triad_sectors (φ : Mode → ℂ) (g : ℕ → Mode → ℂ) (m : ℕ) (k : Mode) (s : ℤˣ)
    (h0 : Summable fun p => (P.coupling p (k - p) : ℂ) * φ p * P.rotated g m (k - p))
    (h1 : Summable fun p => (P.coupling p (k - p) : ℂ) * φ p * P.rotated g (m + 1) (k - p)) :
    (P.same φ (P.rotated g m) k + (s : ℤ) * P.same φ (P.rotated g (m + 1)) k) / 2 = P.same φ (P.polarized s g m) k ∧
    ((-1) ^ m * P.flip φ (P.rotated g m) k + (s : ℤ) * ((-1) ^ (m + 1) * P.flip φ (P.rotated g (m + 1)) k)) / 2 =
      (-1) ^ m * P.flip φ (P.polarized (-s) g m) k := by
  classical
  have key : ∀ (A : Mode → Prop) [DecidablePred A] (t : ℤˣ), P.bracketOn A φ (P.polarized t g m) k =
      (P.bracketOn A φ (P.rotated g m) k + (t : ℤ) * P.bracketOn A φ (P.rotated g (m + 1)) k) / 2 := by
    intro A _ t
    rw [bracketOn_eq, bracketOn_eq, bracketOn_eq, ← tsum_mul_left, ← (P.summable_class h0 A).tsum_add ((P.summable_class h1 A).mul_left _), ← tsum_div_const]
    refine tsum_congr fun p => ?_
    split_ifs
    · simp only [polarized]; ring
    · simp
  unfold same flip
  rw [key, key]
  refine ⟨rfl, ?_⟩
  rw [pow_succ]; push_cast; ring

/-- **Theorem 3.2 (4), the bandwidth barrier.** If `φ` has no modes with `|p_∥| > K`, then above `K` there are neither sign-flipping
triads nor triads that start from a flute mode. -/
theorem bandwidth_barrier {φ : Mode → ℂ} {K : ℝ} (hφ : ∀ p, K < |P.kpar p| → φ p = 0) {k : Mode} (hk : K < |P.kpar k|) :
    (∀ w, P.flip φ w k = 0) ∧ ∀ g m, P.fluteToKinetic φ g m k = 0 := by
  classical
  have hsub : ∀ p, P.kpar (k - p) = P.kpar k - P.kpar p := fun p => by
    simp only [kpar, Prod.snd_sub, Int.cast_sub]; ring
  constructor
  · intro w
    unfold flip; rw [bracketOn_eq]
    refine (tsum_congr fun p => ?_).trans tsum_zero
    split_ifs with h
    · have : φ p = 0 := hφ p (by
        rw [hsub] at h
        rcases mul_neg_iff.1 h with h' | h'
        · rw [abs_of_pos h'.1] at hk; exact lt_of_lt_of_le (by linarith) (le_abs_self _)
        · rw [abs_of_neg h'.1] at hk; exact lt_of_lt_of_le (by linarith) (neg_le_abs _))
      rw [this]; ring
    · rfl
  · intro g m
    unfold fluteToKinetic; rw [bracketOn_eq]
    rw [(tsum_congr fun p => ?_).trans tsum_zero, mul_zero]
    split_ifs with h
    · have : φ p = 0 := hφ p (by rw [hsub, sub_eq_zero] at h; rwa [← h])
      rw [this]; ring
    · rfl

end Plasma

end PlasmaEchoes
