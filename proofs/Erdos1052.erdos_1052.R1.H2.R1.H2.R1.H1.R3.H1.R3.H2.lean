import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R3_H1_R3

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R3.H1.R3.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R3.H1.R3
-- Credit: @wilchesjose
-- Reduce p ^ e modulo 3: it is 2 when p is 2 mod 3 and e is odd, and 1 in the other two cases.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R3_H1_R3.H2 := by
  intro p e
  have h4 : ∀ k : ℕ, 4 ^ k % 3 = 1 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ, Nat.mul_mod, ih]
  have h1 : ∀ k : ℕ, 1 ^ k % 3 = 1 := by
    intro k
    simp
  constructor
  · rintro ⟨hp, k, rfl⟩
    have h : p ^ (2 * k + 1) % 3 = 2 := by
      rw [Nat.pow_mod, hp, pow_succ, pow_mul, Nat.mul_mod]
      norm_num [h4 k]
    omega
  · rintro (hp | ⟨hp, k, rfl⟩)
    · have h : p ^ e % 3 = 1 := by
        rw [Nat.pow_mod, hp, h1 e]
      omega
    · have h : p ^ (k + k) % 3 = 1 := by
        rw [Nat.pow_mod, hp, ← two_mul, pow_mul]
        norm_num [h4 k]
      omega
