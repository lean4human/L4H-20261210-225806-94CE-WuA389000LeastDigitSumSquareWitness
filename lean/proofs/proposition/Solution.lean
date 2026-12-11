-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import Mathlib.Data.Nat.Digits.Div
import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.Order.BigOperators.Group.List

/- Proof from Trureturing commit 5f1bb01d92f79c036c93b564d2a7931573620ef4.
   Fixed declaration: D5.S1.Digit.Admissibility.DigitSumSquareLeastWitness.wu_conjecture.
   The target states the least-element conclusion directly. -/

private def a389000DigitSum (x : ℕ) : ℕ := (Nat.digits 10 x).sum

private theorem a389000SumStep (x : ℕ) : a389000DigitSum x = x % 10 + a389000DigitSum (x / 10) := by
  by_cases hx : x = 0
  · simp [hx, a389000DigitSum]
  · simpa [a389000DigitSum] using congrArg List.sum (Nat.digits_def' (by norm_num : 1 < 10)
      (Nat.pos_of_ne_zero hx))

private theorem a389000SumSmall {x : ℕ} (hx : x < 10) : a389000DigitSum x = x := by
  rw [a389000SumStep, Nat.mod_eq_of_lt hx, Nat.div_eq_of_lt hx]
  simp [a389000DigitSum]

private theorem a389000SumCons (q r : ℕ) (hr : r < 10) :
    a389000DigitSum (10 * q + r) = r + a389000DigitSum q := by
  rw [a389000SumStep]
  simp [Nat.add_mod, Nat.add_div, Nat.mod_eq_of_lt hr, Nat.div_eq_of_lt hr,
    Nat.not_le_of_gt hr]

private theorem a389000SumShift (q d : ℕ) : a389000DigitSum (10 ^ d * q) = a389000DigitSum q := by
  by_cases hq : q = 0
  · simp [hq, a389000DigitSum]
  · simpa [a389000DigitSum] using congrArg List.sum
      (Nat.digits_base_pow_mul (b := 10) (k := d) (by norm_num) (Nat.pos_of_ne_zero hq))

private theorem a389000SumNines (c d : ℕ) (hc : 0 < c) (hc10 : c ≤ 10) :
    a389000DigitSum (c * 10 ^ d - 1) = 9 * d + c - 1 := by
  induction d with
  | zero => simpa using (a389000SumSmall (x := c - 1) (by omega))
  | succ d ih =>
    have hp : 0 < 10 ^ d := by positivity
    have he : c * 10 ^ (d + 1) - 1 = 10 * (c * 10 ^ d - 1) + 9 := by
      rw [pow_succ, ← mul_assoc]
      have : 0 < c * 10 ^ d := Nat.mul_pos hc hp
      omega
    rw [he, a389000SumCons _ _ (by norm_num), ih]
    omega

private theorem a389000SumCeiling (c d x : ℕ) (hc : 0 < c) (hc10 : c ≤ 10)
    (hx : x < c * 10 ^ d) :
    a389000DigitSum x ≤ 9 * d + c - 1 ∧
      (a389000DigitSum x = 9 * d + c - 1 → x + 1 = c * 10 ^ d) := by
  induction d generalizing x with
  | zero =>
    simp only [pow_zero, mul_one, mul_zero, zero_add] at *
    rw [a389000SumSmall (by omega)]
    omega
  | succ d ih =>
    have hq : x / 10 < c * 10 ^ d := by
      apply (Nat.div_lt_iff_lt_mul (by norm_num : 0 < 10)).2
      simpa [pow_succ, mul_assoc] using hx
    obtain ⟨hb, he⟩ := ih (x / 10) hq
    have hr := Nat.mod_lt x (by norm_num : 0 < 10)
    have hd := Nat.mod_add_div x 10
    rw [a389000SumStep]
    constructor
    · omega
    · intro h
      have hmax : a389000DigitSum (x / 10) = 9 * d + c - 1 := by omega
      have := he hmax
      rw [pow_succ, ← mul_assoc]
      omega

private theorem a389000SumPos {x : ℕ} (hx : 0 < x) : 0 < a389000DigitSum x := by
  have hne : Nat.digits 10 x ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
  have hlast := Nat.getLast_digit_ne_zero 10 (by omega : x ≠ 0)
  have hmem := List.getLast_mem hne
  have hle := List.single_le_sum (fun y _ => Nat.zero_le y) _ hmem
  change 0 < (Nat.digits 10 x).sum
  omega

/-- The candidate has digit sum twice the required divisor. -/
private theorem a389000WitnessSum (m : ℕ) :
    a389000DigitSum (2 * 10 ^ (2 * m + 1) - 1) = 2 * (9 * m + 5) := by
  rw [a389000SumNines 2 _ (by norm_num) (by norm_num)]
  omega

/-- Squaring the candidate preserves its digit sum. -/
private theorem a389000WitnessSquareSum (m : ℕ) :
    a389000DigitSum ((2 * 10 ^ (2 * m + 1) - 1) ^ 2) = 2 * (9 * m + 5) := by
  have hp : 0 < 10 ^ (2 * m) := by positivity
  have he : (2 * 10 ^ (2 * m + 1) - 1) ^ 2 =
      10 * (10 ^ (2 * m) * (10 * (4 * 10 ^ (2 * m) - 1) + 6)) + 1 := by
    rw [show 10 ^ (2 * m + 1) = 10 ^ (2 * m) * 10 from pow_succ _ _]
    have h₁ : 1 ≤ 2 * (10 ^ (2 * m) * 10) := by omega
    have h₂ : 1 ≤ 4 * 10 ^ (2 * m) := by omega
    have := Nat.sub_add_cancel h₁
    have := Nat.sub_add_cancel h₂
    nlinarith
  rw [he, a389000SumCons _ _ (by norm_num), a389000SumShift,
    a389000SumCons _ _ (by norm_num), a389000SumNines 4 _ (by norm_num) (by norm_num)]
  omega

private theorem a389000WitnessMinimal (m k : ℕ) (hk : 0 < k)
    (hd : (9 * m + 5) ∣ a389000DigitSum k)
    (hd₂ : (9 * m + 5) ∣ a389000DigitSum (k ^ 2)) :
    2 * 10 ^ (2 * m + 1) - 1 ≤ k := by
  by_contra h
  have hlt : k < 2 * 10 ^ (2 * m + 1) - 1 := by omega
  obtain ⟨hb, he⟩ := a389000SumCeiling 2 (2 * m + 1) k (by norm_num) (by norm_num)
    (by omega)
  have hstrict : a389000DigitSum k < 2 * (9 * m + 5) := by
    have : 9 * (2 * m + 1) + 2 - 1 = 2 * (9 * m + 5) := by omega
    rw [this] at hb he
    by_contra hge
    have := he (by omega)
    omega
  have hs : a389000DigitSum k = 9 * m + 5 := by
    obtain ⟨t, ht⟩ := hd
    have hpos := a389000SumPos hk
    have htpos : 0 < t := by nlinarith
    have htlt : t < 2 := by nlinarith
    have : t = 1 := by omega
    simpa [this] using ht
  have hk9 : k % 9 = 5 := by
    have hc := Nat.modEq_nine_digits_sum k
    change k % 9 = a389000DigitSum k % 9 at hc
    simpa [hs, Nat.add_mod, Nat.mul_mod] using hc
  have hsq9 : a389000DigitSum (k ^ 2) % 9 = 7 := by
    have hc := Nat.modEq_nine_digits_sum (k ^ 2)
    change (k ^ 2) % 9 = a389000DigitSum (k ^ 2) % 9 at hc
    rw [Nat.pow_mod, hk9] at hc
    norm_num at hc
    omega
  obtain ⟨t, ht⟩ := hd₂
  have ht9 : (5 * t) % 9 = 7 := by
    calc
      (5 * t) % 9 = ((9 * m + 5) * t) % 9 := by
        simp [Nat.mul_mod, Nat.add_mod]
      _ = 7 := by rw [← ht]; exact hsq9
  have ht5 : 5 ≤ t := by omega
  have hsq : k ^ 2 < 4 * 10 ^ (2 * (2 * m + 1)) := by
    rw [mul_comm 2 (2 * m + 1), pow_mul]
    have hp : 0 < 10 ^ (2 * m + 1) := by positivity
    have : k < 2 * 10 ^ (2 * m + 1) := by omega
    nlinarith
  have hbound := (a389000SumCeiling 4 (2 * (2 * m + 1)) (k ^ 2)
    (by norm_num) (by norm_num) hsq).1
  have hlower := Nat.mul_le_mul_left (9 * m + 5) ht5
  omega

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro m
  change IsLeast {k : ℕ | 0 < k ∧ (9 * m + 5) ∣ a389000DigitSum k ∧
    (9 * m + 5) ∣ a389000DigitSum (k ^ 2)} (2 * 10 ^ (2 * m + 1) - 1)
  constructor
  · change 0 < 2 * 10 ^ (2 * m + 1) - 1 ∧ _
    have hp : 0 < 10 ^ (2 * m + 1) := by positivity
    refine ⟨by omega, ?_, ?_⟩
    · rw [a389000WitnessSum]
      exact dvd_mul_left _ _
    · rw [a389000WitnessSquareSum]
      exact dvd_mul_left _ _
  · intro k hk
    exact a389000WitnessMinimal m k hk.1 hk.2.1 hk.2.2
