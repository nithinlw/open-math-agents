import OMAStatements.S_oeis_a073923

open OMA.S_oeis_a073923 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a073923.main) := by
  classical
  intro h
  have ha : next [1] = 2 := by
    unfold next
    have p : ∃ k : ℕ, 2 ^ k ∉ [1] ∧ ([1].sum + 2 ^ k).Prime := ⟨1, by decide⟩
    have q : Nat.find p = 1 := by
      rw [Nat.find_eq_iff]
      exact ⟨by decide, by intro k hk; interval_cases k; decide⟩
    rw [dif_pos p, q]
    decide
  have hb : flipStep 2 = 3 := by
    unfold flipStep
    have p : ∃ k : ℕ, 2 < 2 ^^^ 2 ^ k ∧ (2 ^^^ 2 ^ k).Prime := ⟨0, by decide⟩
    rw [dif_pos p, (Nat.find_eq_zero p).2 (by decide)]
    decide
  have e := h 2 le_rfl
  change (next [1] : ℤ) = (flipStep 2 : ℤ) - 2 at e
  norm_num [ha, hb] at e
