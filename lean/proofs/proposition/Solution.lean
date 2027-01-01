import Target

theorem Martinez5F40.digits_one : Nat.digits 10 1 = [1] := by decide

theorem Martinez5F40.digits_three : Nat.digits 10 3 = [3] := by decide

theorem Martinez5F40.step_one (k : ℕ) :
    Nat.digits 10 (1 + 10 ^ (k + 1) * 3) = [1] ++ List.replicate k 0 ++ [3] := by
  have h := Nat.digits_append_zeroes_append_digits (b := 10) (k := k) (m := 3) (n := 1)
    (by norm_num) (by norm_num)
  rw [Martinez5F40.digits_one, Martinez5F40.digits_three] at h
  simp only [List.length_cons, List.length_nil] at h
  rw [Nat.add_comm 1 k] at h
  exact h.symm

theorem Martinez5F40.step_two (k : ℕ) :
    Nat.digits 10 (1 + 10 ^ (k + 1) * 3 + 10 ^ (2 * (k + 1)) * 3) =
      [1] ++ List.replicate k 0 ++ [3] ++ List.replicate k 0 ++ [3] := by
  have h := Nat.digits_append_zeroes_append_digits (b := 10) (k := k) (m := 3)
    (n := 1 + 10 ^ (k + 1) * 3) (by norm_num) (by norm_num)
  rw [Martinez5F40.step_one, Martinez5F40.digits_three] at h
  have hlen : ([1] ++ List.replicate k 0 ++ [3] : List ℕ).length + k = 2 * (k + 1) := by
    simp
    omega
  rw [hlen] at h
  exact h.symm

theorem Martinez5F40.step_three (k : ℕ) :
    Nat.digits 10 (1 + 10 ^ (k + 1) * 3 + 10 ^ (2 * (k + 1)) * 3 + 10 ^ (3 * (k + 1)) * 1) =
      [1] ++ List.replicate k 0 ++ [3] ++ List.replicate k 0 ++ [3] ++
        List.replicate k 0 ++ [1] := by
  have h := Nat.digits_append_zeroes_append_digits (b := 10) (k := k) (m := 1)
    (n := 1 + 10 ^ (k + 1) * 3 + 10 ^ (2 * (k + 1)) * 3) (by norm_num) (by norm_num)
  rw [Martinez5F40.step_two, Martinez5F40.digits_one] at h
  have hlen :
      ([1] ++ List.replicate k 0 ++ [3] ++ List.replicate k 0 ++ [3] : List ℕ).length + k =
        3 * (k + 1) := by
    simp
    omega
  rw [hlen] at h
  exact h.symm

theorem Martinez5F40.cube_digits (k : ℕ) :
    Nat.digits 10 ((10 ^ (k + 1) + 1) ^ 3) =
      [1] ++ List.replicate k 0 ++ [3] ++ List.replicate k 0 ++ [3] ++
        List.replicate k 0 ++ [1] := by
  have hexp : (10 ^ (k + 1) + 1) ^ 3 =
      1 + 10 ^ (k + 1) * 3 + 10 ^ (2 * (k + 1)) * 3 + 10 ^ (3 * (k + 1)) * 1 := by
    ring
  rw [hexp]
  exact Martinez5F40.step_three k

theorem Martinez5F40.mem_small {k d : ℕ}
    (hd : d ∈ ([1] ++ List.replicate k 0 ++ [3] ++ List.replicate k 0 ++ [3] ++
      List.replicate k 0 ++ [1] : List ℕ)) :
    d = 0 ∨ d = 1 ∨ d = 3 := by
  simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil,
    or_false] at hd
  omega

theorem Martinez5F40.cube_succ (k : ℕ) : martinezCube (10 ^ (k + 1) + 1) := by
  refine ⟨by positivity, ?_, ?_⟩
  · have h10 : 10 ^ (k + 1) % 10 = 0 := by
      rw [pow_succ]
      simp
    have hx : (10 ^ (k + 1) + 1) % 10 = 1 := by
      rw [Nat.add_mod, h10]
    rw [Nat.pow_mod, hx]
    decide
  · have hsub : cubeDigits (10 ^ (k + 1) + 1) ⊆ ({0, 1, 3} : Finset ℕ) := by
      intro d hd
      simp only [cubeDigits, List.mem_toFinset] at hd
      rw [Martinez5F40.cube_digits] at hd
      rcases Martinez5F40.mem_small hd with h | h | h <;> simp [h]
    calc (cubeDigits (10 ^ (k + 1) + 1)).card ≤ ({0, 1, 3} : Finset ℕ).card :=
          Finset.card_le_card hsub
      _ ≤ 3 := by decide

theorem wishpool_solution : wishpool_target_prop := by
  constructor
  · intro m
    cases m with
    | zero =>
      refine ⟨by norm_num, by norm_num, ?_⟩
      have h : cubeDigits (10 ^ 0 + 1) = {8} := by decide
      rw [h]
      decide
    | succ k => exact Martinez5F40.cube_succ k
  · intro B
    refine ⟨B + 1, ?_⟩
    have h1 : B < 10 ^ (B + 1) :=
      lt_of_lt_of_le (Nat.lt_succ_self B) (Nat.lt_pow_self (by norm_num)).le
    have h2 : 10 ^ (B + 1) ≤ (10 ^ (B + 1) + 1) ^ 3 := by
      have := Nat.le_self_pow (n := 3) (by norm_num) (10 ^ (B + 1) + 1)
      omega
    exact lt_of_lt_of_le h1 h2
