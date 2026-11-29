import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R3_H1_R3

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R3.H1.R3.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R3.H1.R3
-- Credit: @wilchesjose
-- Each p that is 2 mod 3 with odd exponent contributes a factor 3 to the product.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R3_H1_R3.H3 := by
  intro P e
  have h4 : ∀ k : ℕ, 4 ^ k % 3 = 1 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ, Nat.mul_mod, ih]
  have hfac : (∏ p ∈ P, (1 + p ^ e p)).factorization 3 =
      ∑ p ∈ P, (1 + p ^ e p).factorization 3 := by
    rw [Nat.factorization_prod (fun p _ => by omega)]
    simp
  rw [hfac, Finset.card_eq_sum_ones, Finset.sum_filter]
  apply Finset.sum_le_sum
  intro p _
  split_ifs with h
  · obtain ⟨hp, k, hk⟩ := h
    have hmod : p ^ e p % 3 = 2 := by
      rw [hk, Nat.pow_mod, hp, pow_succ, pow_mul, Nat.mul_mod]
      norm_num [h4 k]
    have hdvd : 3 ∣ 1 + p ^ e p := by omega
    exact (Nat.prime_three.factorization_pos_of_dvd (by omega) hdvd)
  · exact Nat.zero_le _
