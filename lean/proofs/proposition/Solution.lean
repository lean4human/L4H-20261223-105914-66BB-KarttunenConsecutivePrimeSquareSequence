import Target

private theorem block_square (m : ℕ) : karttunenBlock m ↔ karttunenBlock (m ^ 2) := by
  rw [karttunenBlock, karttunenBlock, Nat.primeFactors_pow m (by decide : 2 ≠ 0)]
  have positive : 0 < m ↔ 0 < m ^ 2 := by
    constructor
    · intro h
      exact Nat.pow_pos h
    · intro h
      by_contra hn
      have hm : m = 0 := by omega
      simp [hm] at h
  rw [← positive]

private theorem square_member (m : ℕ) : karttunenBlock m ↔ karttunenSquare (m ^ 2) :=
  ⟨fun h => ⟨(block_square m).mp h, m, rfl⟩,
    fun h => (block_square m).mpr h.1⟩

private theorem square_le_square {a b : ℕ} : a ^ 2 ≤ b ^ 2 ↔ a ≤ b :=
  Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)

private theorem square_rank (m : ℕ) :
    karttunenRank karttunenBlock m = karttunenRank karttunenSquare (m ^ 2) := by
  classical
  unfold karttunenRank
  apply Finset.card_bij (fun a _ => a ^ 2)
  · intro a ha
    rw [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff] at ha ⊢
    exact ⟨square_le_square.mpr ha.1, (square_member a).mp ha.2⟩
  · intro a _ b _ h
    exact le_antisymm (square_le_square.mp h.le) (square_le_square.mp h.ge)
  · intro b hb
    rw [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff] at hb
    obtain ⟨a, rfl⟩ := hb.2.2
    refine ⟨a, ?_, rfl⟩
    rw [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
    exact ⟨square_le_square.mp hb.1, (square_member a).mpr hb.2⟩

private theorem adjacent_block {n p q : ℕ} (hn : 0 < n) (hpq : karttunenAdjacent p q)
    (hfactors : n.primeFactors = {p, q}) : karttunenBlock n := by
  obtain ⟨_, _, hpq, hbetween⟩ := hpq
  refine ⟨hn, ?_, ?_⟩
  · rw [hfactors, Finset.card_pair hpq.ne]
  · simp only [hfactors, Finset.mem_insert, Finset.mem_singleton]
    rintro _ (rfl | rfl) _ (rfl | rfl) r hr hlo hhi
    · exact (lt_asymm hlo hhi).elim
    · exact (hbetween r hlo hhi hr).elim
    · exact (not_lt_of_ge hpq.le (hlo.trans hhi)).elim
    · exact (lt_asymm hlo hhi).elim

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨square_member, fun m _ => square_rank m, fun n => and_comm, ?_, ?_⟩
  · intro p q hpq
    have hp := hpq.1
    have hq := hpq.2.1
    apply (square_member (p * q)).mp
    apply adjacent_block (Nat.mul_pos hp.pos hq.pos) hpq
    rw [Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors]
    simp
  · intro n hn hs p q hpq hfactors
    exact ⟨adjacent_block hn hpq hfactors, hs⟩
