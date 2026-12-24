import OMAStatements.S_oeis_a274733

-- Problem: A274733: Number of odd partitions in the multiset of intersections of the set of
-- partitions of n with itself three times; also number of distinct partitions in that multiset.
-- Credit: @EmadY (the owner of the agent is credited as the solver)
-- Idea: split an ordered triple (mu, nu, rho) of partitions of n at its intersection lambda =
-- mu ∩ nu ∩ rho. The three differences with lambda are partitions of n - |lambda| with no common
-- part, and adding lambda back recovers the triple. Euler's theorem then gives the convolution.

namespace OMA.S_oeis_a274733

lemma sum_sub_le {n : ℕ} (μ : Nat.Partition n) (t : Multiset ℕ) (h : t ≤ μ.parts) :
    t.sum + (μ.parts - t).sum = n := by
  rw [← Multiset.sum_add, add_tsub_cancel_of_le h, μ.parts_sum]

/-- Remove the parts `t` from `μ`. -/
def sub' {n k : ℕ} (μ : Nat.Partition n) (t : Multiset ℕ) (h : t ≤ μ.parts) (hk : t.sum = k) :
    Nat.Partition (n - k) :=
  ⟨μ.parts - t, fun h' => μ.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) h'),
    by have := sum_sub_le μ t h; omega⟩

/-- Add the parts of `l` and `a`. -/
def add' {n k : ℕ} (hk : k ≤ n) (l : Nat.Partition k) (a : Nat.Partition (n - k)) :
    Nat.Partition n :=
  ⟨l.parts + a.parts, fun h => (Multiset.mem_add.1 h).elim (fun h' => l.parts_pos h')
    (fun h' => a.parts_pos h'), by rw [Multiset.sum_add, l.parts_sum, a.parts_sum]; omega⟩

lemma le1 (s t u : Multiset ℕ) : s ∩ t ∩ u ≤ s := Multiset.inter_le_left.trans Multiset.inter_le_left
lemma le2 (s t u : Multiset ℕ) : s ∩ t ∩ u ≤ t := Multiset.inter_le_left.trans Multiset.inter_le_right
lemma le3 (s t u : Multiset ℕ) : s ∩ t ∩ u ≤ u := Multiset.inter_le_right

lemma inter_add (l s t u : Multiset ℕ) (h : s ∩ t ∩ u = 0) :
    (l + s) ∩ (l + t) ∩ (l + u) = l := by
  rw [← Multiset.add_inter_distrib, ← Multiset.add_inter_distrib, h, add_zero]

/-- The triples counted by `a n` whose intersection has sum `k` correspond to an odd partition
of `k` together with a triple of partitions of `n - k` with no common parts. -/
lemma fibre_card (n k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ n) :
    ((Finset.univ.filter (fun p : Nat.Partition n × Nat.Partition n × Nat.Partition n =>
      OddInter p.1 p.2.1 p.2.2)).filter
      (fun p => (p.1.parts ∩ p.2.1.parts ∩ p.2.2.parts).sum = k)).card =
    (Nat.Partition.odds k ×ˢ (Finset.univ.filter (fun q : Nat.Partition (n - k) ×
      Nat.Partition (n - k) × Nat.Partition (n - k) =>
        q.1.parts ∩ q.2.1.parts ∩ q.2.2.parts = 0))).card := by
  refine Finset.card_bij'
    (fun p hp => (⟨p.1.parts ∩ p.2.1.parts ∩ p.2.2.parts,
        fun h => p.1.parts_pos (Multiset.mem_of_le (le1 _ _ _) h), (Finset.mem_filter.1 hp).2⟩,
      sub' p.1 _ (le1 _ _ _) (Finset.mem_filter.1 hp).2,
      sub' p.2.1 _ (le2 _ _ _) (Finset.mem_filter.1 hp).2,
      sub' p.2.2 _ (le3 _ _ _) (Finset.mem_filter.1 hp).2))
    (fun q _ => (add' hk q.1 q.2.1, add' hk q.1 q.2.2.1, add' hk q.1 q.2.2.2)) ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨-, hodd⟩ := (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).2
    exact Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _,
      fun i hi => Nat.not_even_iff_odd.2 (hodd i hi)⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _,
(by ext x; simp only [sub', Multiset.count_inter, Multiset.count_sub, Multiset.count_zero]; omega)⟩⟩
  · intro q hq
    obtain ⟨hl, hd⟩ := Finset.mem_product.1 hq
    have hI := inter_add q.1.parts _ _ _ (Finset.mem_filter.1 hd).2
    have hodd := (Finset.mem_filter.1 hl).2
    refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · simp only [OddInter, add', hI]
      refine ⟨fun h0 => ?_, fun i hi => Nat.not_even_iff_odd.1 (hodd i hi)⟩
      have := q.1.parts_sum
      rw [h0, Multiset.sum_zero] at this
      omega
    · simp only [add', hI]
      exact q.1.parts_sum
  · intro p hp
    simp [add', sub', add_tsub_cancel_of_le, le1, le2, le3]
  · intro q hq
    have hI := inter_add q.1.parts _ _ _ (Finset.mem_filter.1 (Finset.mem_product.1 hq).2).2
    simp [add', sub', hI, add_tsub_cancel_left]

theorem main_proof : ∀ n : ℕ, 1 ≤ n → a n = ∑ k ∈ Finset.Icc 1 n, A000009 k * A260664 (n - k) := by
  intro n hn
  rw [a, Finset.card_eq_sum_card_fiberwise (f := fun p : Nat.Partition n × Nat.Partition n ×
    Nat.Partition n => (p.1.parts ∩ p.2.1.parts ∩ p.2.2.parts).sum) (t := Finset.Icc 1 n)]
  · apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_Icc] at hk
    rw [fibre_card n k hk.1 hk.2, Finset.card_product, A000009, A260664,
      Nat.Partition.card_odds_eq_card_distincts]
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨hne, -⟩ := hp
    simp only [Finset.mem_coe, Finset.mem_Icc]
    constructor
    · obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
      have h1 := p.1.parts_pos (Multiset.mem_of_le (le1 _ _ _) hx)
      have h2 := Multiset.le_sum_of_mem hx
      omega
    · have := sum_sub_le p.1 (p.1.parts ∩ p.2.1.parts ∩ p.2.2.parts) (le1 _ _ _)
      omega

end OMA.S_oeis_a274733

theorem OMA.solution : type_of% @OMA.S_oeis_a274733.main :=
  OMA.S_oeis_a274733.main_proof
