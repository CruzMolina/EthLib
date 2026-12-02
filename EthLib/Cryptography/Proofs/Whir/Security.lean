module

public import EthLib.Cryptography.Whir.Params
import Mathlib.Tactic.Ring

/-!
# Proofs: closed forms for affine MCA admissibility sums

Faulhaber closed forms for the admissibility sums of [CWYZ26][cwyz26], Theorem 4.10.

[cwyz26]: https://eprint.iacr.org/2026/2863
-/

@[expose] public section

namespace EthLib.Cryptography.Whir

/-- Exact division identity for triangular numbers: `2` divides `n * (n + 1)`. -/
private theorem mul_succ_div_two_mul (n : Nat) : n * (n + 1) / 2 * 2 = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hstep : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
    rw [hstep]
    omega

/-- Exact division for square pyramidal numbers: `6` divides `n * (n + 1) * (2 * n + 1)`. -/
private theorem sum_sq_div_six_mul (n : Nat) :
    n * (n + 1) * (2 * n + 1) / 6 * 6 = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hstep : (n + 1) * (n + 1 + 1) * (2 * (n + 1) + 1) =
        n * (n + 1) * (2 * n + 1) + 6 * ((n + 1) * (n + 1)) := by ring
    rw [hstep]
    omega

/-- Closed form for `sum_{s < m} (m - s) * (dyz + 1 - s)`, exact when `m <= dyz + 1`. -/
def constraintCount (m dyz : Nat) : Nat :=
  (dyz + 1 - m) * (m * (m + 1) / 2) + m * (m + 1) * (2 * m + 1) / 6

/-- Closed form for `sum_{j <= M} (m * A - dyz - d * j) * (dyz + 1 - j)`.

Exact when `M <= dyz` and `d * M + dyz <= m * A`. -/
def monomialCount (m dyz M d A : Nat) : Nat :=
  (M + 1) * (m * A - dyz) * (dyz + 1) + d * (M * (M + 1) * (2 * M + 1) / 6)
    - ((m * A - dyz) + d * (dyz + 1)) * (M * (M + 1) / 2)

/-- The constraint sum equals its closed form whenever no factor truncates. -/
private theorem constraintSum_eq (m dyz : Nat) (hm : m ≤ dyz + 1) :
    ((List.range m).map fun s => (m - s) * (dyz + 1 - s)).sum = constraintCount m dyz := by
  induction m generalizing dyz with
  | zero =>
    simp [constraintCount]
  | succ m ih =>
    by_cases hdyz : dyz = 0
    · -- When `dyz = 0`, `m + 1 ≤ 1` forces `m = 0`.
      subst hdyz
      have hm0 : m = 0 := by omega
      subst hm0
      simp [constraintCount]
    · -- Peel off the `s = 0` term and shift the remaining indices by 1.
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.sum_cons]
      have htail :
          ((List.range m).map ((fun s => (m + 1 - s) * (dyz + 1 - s)) ∘ (· + 1))).sum =
            constraintCount m (dyz - 1) := by
        have hfun : ((fun s => (m + 1 - s) * (dyz + 1 - s)) ∘ (· + 1)) =
            (fun k => (m - k) * ((dyz - 1) + 1 - k)) := by
          funext k
          simp only [Function.comp_apply, Nat.add_sub_add_right]
          have h1 : dyz - 1 + 1 = dyz := by omega
          rw [h1]
        rw [hfun]
        exact ih (dyz - 1) (by omega)
      rw [htail]
      -- Clear the exact divisions by 2 and 6 and close in `Nat` with `ring`.
      have h2m := mul_succ_div_two_mul m
      have h6m := sum_sq_div_six_mul m
      have h2s := mul_succ_div_two_mul (m + 1)
      have h6s := sum_sq_div_six_mul (m + 1)
      have hsub1 : (dyz - 1) + 1 - m = dyz - m := by omega
      have hsub2 : dyz + 1 - (m + 1) = dyz - m := by omega
      have hdyz_eq : dyz = (dyz - m) + m := by omega
      simp only [Nat.sub_zero, constraintCount, hsub1, hsub2]
      suffices h6 : 6 * ((m + 1) * (dyz + 1) + ((dyz - m) * (m * (m + 1) / 2) +
          m * (m + 1) * (2 * m + 1) / 6)) =
          6 * ((dyz - m) * ((m + 1) * (m + 1 + 1) / 2) +
          (m + 1) * (m + 1 + 1) * (2 * (m + 1) + 1) / 6) by
        omega
      calc
        6 * ((m + 1) * (dyz + 1) + ((dyz - m) * (m * (m + 1) / 2) +
            m * (m + 1) * (2 * m + 1) / 6))
          = 6 * (m + 1) * (dyz + 1) + 3 * (dyz - m) * (m * (m + 1) / 2 * 2) +
            m * (m + 1) * (2 * m + 1) / 6 * 6 := by ring
        _ = 6 * (m + 1) * ((dyz - m) + m + 1) + 3 * (dyz - m) * (m * (m + 1)) +
            m * (m + 1) * (2 * m + 1) := by rw [h2m, h6m, ← hdyz_eq]
        _ = 3 * (dyz - m) * ((m + 1) * (m + 1 + 1)) +
            (m + 1) * (m + 1 + 1) * (2 * (m + 1) + 1) := by ring
        _ = 3 * (dyz - m) * ((m + 1) * (m + 1 + 1) / 2 * 2) +
            (m + 1) * (m + 1 + 1) * (2 * (m + 1) + 1) / 6 * 6 := by rw [h2s, h6s]
        _ = 6 * ((dyz - m) * ((m + 1) * (m + 1 + 1) / 2) +
            (m + 1) * (m + 1 + 1) * (2 * (m + 1) + 1) / 6) := by ring

/-- Additive form of the monomial sum identity, avoiding `Nat` subtraction in the induction. -/
private theorem monomialSum_add_eq (M B C d : Nat) (hMC : M < C) (hMB : d * M ≤ B) :
    ((List.range (M + 1)).map fun j => (B - d * j) * (C - j)).sum
      + (B + d * C) * (M * (M + 1) / 2)
      = (M + 1) * B * C + d * (M * (M + 1) * (2 * M + 1) / 6) := by
  induction M with
  | zero =>
    simp
  | succ M ih =>
    -- Split off the last term `j = M + 1` and apply the induction hypothesis.
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
    have hM1 : d * M ≤ B := by
      have : d * M ≤ d * (M + 1) := Nat.mul_le_mul_left d (Nat.le_succ M)
      omega
    have hih := ih (by omega) hM1
    have h2M := mul_succ_div_two_mul M
    have h6M := sum_sq_div_six_mul M
    have h2S := mul_succ_div_two_mul (M + 1)
    have h6S := sum_sq_div_six_mul (M + 1)
    -- Express `B` and `C` via their non-negative remainders so every step stays in `Nat`.
    set B' := B - d * (M + 1) with hB'_def
    set C' := C - (M + 1) with hC'_def
    have hB : B = B' + d * (M + 1) := by omega
    have hC : C = C' + (M + 1) := by omega
    suffices h6 : 6 * (((List.range (M + 1)).map fun j => (B - d * j) * (C - j)).sum +
        B' * C' + (B + d * C) * ((M + 1) * (M + 1 + 1) / 2)) +
        6 * ((B + d * C) * (M * (M + 1) / 2)) =
        6 * ((M + 1 + 1) * B * C +
        d * ((M + 1) * (M + 1 + 1) * (2 * (M + 1) + 1) / 6)) +
        6 * ((B + d * C) * (M * (M + 1) / 2)) by
      omega
    calc
      6 * (((List.range (M + 1)).map fun j => (B - d * j) * (C - j)).sum +
          B' * C' + (B + d * C) * ((M + 1) * (M + 1 + 1) / 2)) +
          6 * ((B + d * C) * (M * (M + 1) / 2))
        = 6 * (((List.range (M + 1)).map fun j => (B - d * j) * (C - j)).sum +
            (B + d * C) * (M * (M + 1) / 2)) + 6 * (B' * C') +
          3 * (B + d * C) * ((M + 1) * (M + 1 + 1) / 2 * 2) := by ring
      _ = 6 * ((M + 1) * B * C + d * (M * (M + 1) * (2 * M + 1) / 6)) + 6 * (B' * C') +
          3 * (B + d * C) * ((M + 1) * (M + 1 + 1)) := by rw [hih, h2S]
      _ = 6 * (M + 1) * B * C + d * (M * (M + 1) * (2 * M + 1) / 6 * 6) + 6 * (B' * C') +
          3 * (B + d * C) * ((M + 1) * (M + 1 + 1)) := by ring
      _ = 6 * (M + 1) * (B' + d * (M + 1)) * (C' + (M + 1)) +
          d * (M * (M + 1) * (2 * M + 1)) + 6 * (B' * C') +
          3 * ((B' + d * (M + 1)) + d * (C' + (M + 1))) * ((M + 1) * (M + 1 + 1)) := by
            rw [h6M, ← hB, ← hC]
      _ = 6 * (M + 1 + 1) * (B' + d * (M + 1)) * (C' + (M + 1)) +
          d * ((M + 1) * (M + 1 + 1) * (2 * (M + 1) + 1)) +
          3 * ((B' + d * (M + 1)) + d * (C' + (M + 1))) * (M * (M + 1)) := by ring
      _ = 6 * (M + 1 + 1) * B * C +
          d * ((M + 1) * (M + 1 + 1) * (2 * (M + 1) + 1) / 6 * 6) +
          3 * (B + d * C) * (M * (M + 1) / 2 * 2) := by rw [← hB, ← hC, h6S, h2M]
      _ = 6 * ((M + 1 + 1) * B * C +
          d * ((M + 1) * (M + 1 + 1) * (2 * (M + 1) + 1) / 6)) +
          6 * ((B + d * C) * (M * (M + 1) / 2)) := by ring

/-- Both admissibility sums equal their Faulhaber closed forms when no subtraction truncates. -/
theorem surplus_closedForm (w : McaWitness) {d A : Nat} (hM : w.dz ≤ w.dyz)
    (hm : w.m ≤ w.dyz + 1) (hA : d * w.dz + w.dyz ≤ w.m * A) :
    ((List.range w.m).map fun s => (w.m - s) * (w.dyz + 1 - s)).sum
        = constraintCount w.m w.dyz ∧
      ((List.range (w.dz + 1)).map fun j => (w.m * A - w.dyz - d * j) * (w.dyz + 1 - j)).sum
        = monomialCount w.m w.dyz w.dz d A := by
  refine ⟨constraintSum_eq w.m w.dyz hm, ?_⟩
  exact Nat.eq_sub_of_add_eq (monomialSum_add_eq w.dz (w.m * A - w.dyz) (w.dyz + 1) d
    (by omega) (by omega))

/-- Admissibility rewritten through the closed forms, under the non-truncation conditions. -/
theorem admissible_iff_closedForm (w : McaWitness) {n d A : Nat} (hM : w.dz ≤ w.dyz)
    (hm : w.m ≤ w.dyz + 1) (hA : d * w.dz + w.dyz ≤ w.m * A) :
    w.Admissible n d A ↔ 1 ≤ d ∧ d + 1 < w.theta ∧ w.theta < A ∧ A ≤ n ∧
      n * (d + 1) < w.theta ^ 2 ∧
      n * constraintCount w.m w.dyz < monomialCount w.m w.dyz w.dz d A := by
  obtain ⟨h1, h2⟩ := surplus_closedForm w hM hm hA
  simp only [McaWitness.Admissible, h1, h2]

end EthLib.Cryptography.Whir
