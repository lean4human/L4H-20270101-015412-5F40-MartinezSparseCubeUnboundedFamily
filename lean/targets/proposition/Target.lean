import Mathlib

def cubeDigits (x : ℕ) : Finset ℕ :=
  (Nat.digits 10 (x ^ 3)).toFinset

def martinezCube (x : ℕ) : Prop :=
  0 < x ∧ (x ^ 3) % 10 ≠ 0 ∧ (cubeDigits x).card ≤ 3

def wishpool_target_prop : Prop :=
  (∀ m : ℕ, martinezCube (10 ^ m + 1)) ∧
    ∀ B : ℕ, ∃ m : ℕ, B < (10 ^ m + 1) ^ 3
