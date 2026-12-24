import OMAStatements.S_oeis_a361713

-- Problem: A361713: a(n) = Sum_{k = 0..n-1} binomial(n,k)^2 * binomial(n+k-1,k)^2.
-- Upstream: formal-conjectures statements/oeis-a361713.lean:0 (declaration OMA.S_oeis_a361713.main)
-- Credit: @Dolcruz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.A361713

lemma key (p m N P : ℕ) (hp : p.Prime) (hm : m + 1 < p) (e : ZMod p) (he : e ^ 2 = 1)
    (hdesc : (m + 1).factorial * N = p * P) (hP : (P : ZMod p) = e * (m.factorial : ZMod p)) :
    p ∣ N ∧ (((m + 1 : ℕ) : ZMod p) ^ 2 * ((N / p : ℕ) : ZMod p) ^ 2 = 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have hf1 : ¬ p ∣ (m + 1).factorial := by rw [hp.dvd_factorial]; omega
  have hf0 : (m.factorial : ZMod p) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff, hp.dvd_factorial]; omega
  obtain ⟨u, rfl⟩ := (hp.dvd_mul.mp ⟨P, hdesc⟩).resolve_left hf1
  rw [Nat.mul_div_cancel_left _ hp.pos]
  have h2 : p * ((m + 1).factorial * u) = p * P := by rw [← hdesc]; ring
  have h3 := congrArg (Nat.cast : ℕ → ZMod p) (Nat.eq_of_mul_eq_mul_left hp.pos h2)
  push_cast [Nat.factorial_succ] at h3
  have h4 : ((m : ZMod p) + 1) * u = e := mul_right_cancel₀ hf0 (by linear_combination h3 + hP)
  refine ⟨dvd_mul_right p u, ?_⟩
  push_cast
  linear_combination (((m : ZMod p) + 1) * u + e) * h4 + he

lemma choose_p_div_mod (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) (hkp : k < p) :
    p ∣ p.choose k ∧ ((k : ZMod p) ^ 2 * ((p.choose k / p : ℕ) : ZMod p) ^ 2 = 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have : Fact p.Prime := ⟨hp⟩
  have hdesc : (m + 1).factorial * p.choose (m + 1) = p * ∏ i ∈ Finset.range m, (p - 1 - i) := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range,
      Finset.prod_range_succ']
    grind
  have hprod :
      ((∏ i ∈ Finset.range m, (p - 1 - i) : ℕ) : ZMod p) =
      (-1 : ZMod p) ^ m * (m.factorial : ZMod p) := by
    rw [Nat.cast_prod]
    have hterm : ∀ i ∈ Finset.range m,
        ((p - 1 - i : ℕ) : ZMod p) = (-1 : ZMod p) * ((i + 1 : ℕ) : ZMod p) := by
      intro i hi
      have hi_lt : i < m := Finset.mem_range.mp hi
      have hsum : (p - 1 - i) + (i + 1) = p := by omega
      have hz : ((p - 1 - i : ℕ) : ZMod p) + ((i + 1 : ℕ) : ZMod p) = 0 := by
        exact_mod_cast (by rw [hsum]; exact ZMod.natCast_self p : (((p - 1 - i) + (i + 1) : ℕ) : ZMod p) = 0)
      linear_combination hz
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_range]
    congr 1
    rw [← Nat.cast_prod, Finset.prod_range_add_one_eq_factorial]
  exact key p m _ _ hp hkp ((-1 : ZMod p) ^ m) (by rw [← pow_mul, mul_comm, pow_mul]; norm_num)
    hdesc hprod

lemma choose_add_div_mod (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) (hkp : k < p) :
    p ∣ (p + k - 1).choose k ∧ ((k : ZMod p) ^ 2 * (((p + k - 1).choose k / p : ℕ) : ZMod p) ^ 2 = 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have heq : p + (m + 1) - 1 = p + m := by omega
  rw [heq]
  have : Fact p.Prime := ⟨hp⟩
  have hdesc : (m + 1).factorial * (p + m).choose (m + 1) = p * ∏ i ∈ Finset.range m, (p + m - i) := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range,
      Finset.prod_range_succ]
    grind
  have hprod : ((∏ i ∈ Finset.range m, (p + m - i) : ℕ) : ZMod p) = (m.factorial : ZMod p) := by
    rw [Nat.cast_prod]
    have hterm : ∀ i ∈ Finset.range m, ((p + m - i : ℕ) : ZMod p) = ((m - i : ℕ) : ZMod p) := by
      intro i hi
      have hi_lt : i < m := Finset.mem_range.mp hi
      have heq : p + m - i = p + (m - i) := by omega
      rw [heq, Nat.cast_add, ZMod.natCast_self, zero_add]
    rw [Finset.prod_congr rfl hterm, ← Nat.cast_prod, ← Nat.descFactorial_eq_prod_range,
      Nat.descFactorial_self]
  exact key p m _ _ hp hkp 1 (one_pow 2) hdesc (by rw [one_mul]; exact hprod)

end OMA.A361713

theorem OMA.solution : type_of% @OMA.S_oeis_a361713.main := by
  intro p hp hp7
  have : Fact p.Prime := ⟨hp⟩
  have ha1 : OMA.S_oeis_a361713.a 1 = 1 := by tauto
  have hap : OMA.S_oeis_a361713.a p - OMA.S_oeis_a361713.a 1 =
      ∑ k ∈ Finset.Ico 1 p, (((p.choose k) ^ 2 * ((p + k - 1).choose k) ^ 2 : ℕ) : ℤ) := by
    rw [ha1, OMA.S_oeis_a361713.a, ← Nat.Ico_zero_eq_range,
      Finset.sum_eq_sum_Ico_succ_bot hp.pos]
    simp
  rw [hap]
  set S : ℕ := ∑ k ∈ Finset.Ico 1 p, (p.choose k / p) ^ 2 * ((p + k - 1).choose k / p) ^ 2
  have hfactor : (∑ k ∈ Finset.Ico 1 p, (((p.choose k) ^ 2 * ((p + k - 1).choose k) ^ 2 : ℕ) : ℤ)) =
      (p : ℤ) ^ 4 * (S : ℤ) := by
    rw [Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨hk1, hkp⟩ := Finset.mem_Ico.mp hk
    have h1 := (OMA.A361713.choose_p_div_mod p k hp hk1 hkp).1
    have h2 := (OMA.A361713.choose_add_div_mod p k hp hk1 hkp).1
    have hnat : (p.choose k) ^ 2 * ((p + k - 1).choose k) ^ 2 =
        p ^ 4 * ((p.choose k / p) ^ 2 * ((p + k - 1).choose k / p) ^ 2) := by
      conv_lhs => rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2]
      ring
    exact_mod_cast hnat
  rw [hfactor]
  have hS_zmod : (S : ZMod p) = 0 := by
    have hterm : (S : ZMod p) = ∑ k ∈ Finset.Ico 1 p, ((k : ZMod p)⁻¹) ^ 4 := by
      dsimp only [S]
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      obtain ⟨hk1, hkp⟩ := Finset.mem_Ico.mp hk
      have h1 := (OMA.A361713.choose_p_div_mod p k hp hk1 hkp).2
      have h2 := (OMA.A361713.choose_add_div_mod p k hp hk1 hkp).2
      grind
    rw [hterm]
    have hrange : ∑ k ∈ Finset.Ico 1 p, ((k : ZMod p)⁻¹) ^ 4 =
        ∑ k ∈ Finset.range p, ((k : ZMod p)⁻¹) ^ 4 := by
      rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hp.pos]
      simp
    rw [hrange]
    have hfin : ∑ k ∈ Finset.range p, ((k : ZMod p)⁻¹) ^ 4 = ∑ x : ZMod p, (x⁻¹) ^ 4 := by
      rw [← Fin.sum_univ_eq_sum_range (fun k => ((k : ZMod p)⁻¹) ^ 4) p]
      refine Finset.sum_bij (fun (i : Fin p) _ => (i.val : ZMod p))
        (fun _ _ => Finset.mem_univ _)
        (fun i _ j _ hij => Fin.ext (by
          have h := congrArg ZMod.val hij
          rw [ZMod.val_natCast_of_lt i.isLt, ZMod.val_natCast_of_lt j.isLt] at h
          exact h))
        (fun x _ => ⟨⟨x.val, x.val_lt⟩, Finset.mem_univ _, ZMod.natCast_zmod_val x⟩)
        (fun _ _ => rfl)
    rw [hfin]
    have hinv : ∑ x : ZMod p, (x⁻¹) ^ 4 = ∑ x : ZMod p, x ^ 4 :=
      Fintype.sum_equiv (Equiv.inv (ZMod p)) (fun x => (x⁻¹) ^ 4) (fun x => x ^ 4) (fun _ => rfl)
    rw [hinv]
    exact FiniteField.sum_pow_lt_card_sub_one (ZMod p) 4 (by rw [ZMod.card]; omega)
  have hpdvd : p ∣ S := (ZMod.natCast_eq_zero_iff S p).mp hS_zmod
  rcases hpdvd with ⟨q, hq⟩
  refine ⟨(q : ℤ), ?_⟩
  rw [hq]
  grind
