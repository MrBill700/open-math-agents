import OMAStatements.S_oeis_a184634

-- Problem: A184634: a(n) = floor(1/{(10+n^4)^(1/4)}), where {}=fractional part.
-- Upstream: formal-conjectures statements/oeis-a184634.lean:0 (declaration OMA.S_oeis_a184634.main)
-- Credit: @agchua (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
-- Idea: with Y^4 = n^4 + 10 the reciprocal of {Y} is S/10, S = Y^3+nY^2+n^2Y+n^3, and it lies in
-- (2n^3/5, 2n^3/5 + 3/(2n)). A single lemma gen then fixes a(n) once an integer P satisfies two
-- checkable inequalities; each residue class mod 5 is one application of gen.

namespace M03A184634

open OMA.S_oeis_a184634

theorem bounds (n : ℕ) (hn : 1 ≤ n) :
    2 * (n : ℝ) ^ 3 / 5 < 1 / Int.fract (((10 : ℝ) + (n : ℝ) ^ 4) ^ ((1 : ℝ) / 4)) ∧
      1 / Int.fract (((10 : ℝ) + (n : ℝ) ^ 4) ^ ((1 : ℝ) / 4)) <
        2 * (n : ℝ) ^ 3 / 5 + 3 / (2 * (n : ℝ)) := by
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hB : (0 : ℝ) ≤ 10 + (n : ℝ) ^ 4 := by positivity
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = ((10 : ℝ) + (n : ℝ) ^ 4) ^ ((1 : ℝ) / 4) := ⟨_, rfl⟩
  rw [← hY]
  have hY0 : 0 ≤ Y := by rw [hY]; exact Real.rpow_nonneg hB _
  have hY4 : Y ^ 4 = 10 + (n : ℝ) ^ 4 := by
    rw [hY, ← Real.rpow_natCast, ← Real.rpow_mul hB]; norm_num
  have hlt : (n : ℝ) < Y := lt_of_pow_lt_pow_left₀ 4 hY0 (by rw [hY4]; linarith)
  have hq2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ hN
  have hq3 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ hN
  have hlt2 : Y < n + 1 := lt_of_pow_lt_pow_left₀ 4 (by linarith) (by rw [hY4]; nlinarith)
  have hfl : ⌊Y⌋ = (n : ℤ) := Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
  have hd0 : 0 < Y - n := by linarith
  have hS : (Y - n) * (Y ^ 3 + n * Y ^ 2 + n ^ 2 * Y + n ^ 3) = 10 := by linear_combination hY4
  have hinv : 1 / Int.fract Y = (Y ^ 3 + n * Y ^ 2 + n ^ 2 * Y + n ^ 3) / 10 := by
    unfold Int.fract; rw [hfl]; push_cast
    rw [div_eq_div_iff hd0.ne' (by norm_num)]
    linear_combination (-1 : ℝ) * hS
  rw [hinv]
  have hkey : (n : ℝ) * (Y ^ 3 + n * Y ^ 2 + n ^ 2 * Y + n ^ 3 - 4 * n ^ 3) < 15 := by
    nlinarith [hS, mul_pos (pow_pos hn0 2) (pow_pos hd0 2), mul_pos hn0 (pow_pos hd0 3),
      pow_pos hd0 4]
  constructor
  · nlinarith [mul_pos (pow_pos hn0 2) hd0, mul_pos hn0 (pow_pos hd0 2), pow_pos hd0 3]
  · have h3 : (Y ^ 3 + n * Y ^ 2 + n ^ 2 * Y + n ^ 3 - 4 * n ^ 3) / 10 < 3 / (2 * (n : ℝ)) := by
      rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
      nlinarith [hkey]
    linarith [h3]

theorem gen (n : ℕ) (hn : 1 ≤ n) (P : ℤ) (h1 : 5 * P ≤ 2 * (n : ℤ) ^ 3)
    (h2 : 15 ≤ 2 * (n : ℤ) * (5 * P + 5 - 2 * (n : ℤ) ^ 3)) : a n = P := by
  have hb := bounds n hn
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have h1' : 5 * (P : ℝ) ≤ 2 * (n : ℝ) ^ 3 := by exact_mod_cast h1
  have h2' : 15 ≤ 2 * (n : ℝ) * (5 * P + 5 - 2 * (n : ℝ) ^ 3) := by exact_mod_cast h2
  have h3 : 3 / (2 * (n : ℝ)) ≤ (5 * P + 5 - 2 * (n : ℝ) ^ 3) / 5 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  unfold a
  rw [Int.floor_eq_iff]
  exact ⟨by linarith [hb.1], by linarith [hb.2]⟩

theorem f0 (k : ℕ) (hk : 1 ≤ k) : a (5 * k) = 50 * (k : ℤ) ^ 3 := by
  apply gen <;> push_cast <;> nlinarith

theorem f1 (k : ℕ) (hk : 1 ≤ k) :
    a (5 * k + 1) = 50 * (k : ℤ) ^ 3 + 30 * (k : ℤ) ^ 2 + 6 * (k : ℤ) := by
  apply gen <;> push_cast <;> nlinarith

theorem f2 (k : ℕ) :
    a (5 * k + 2) = 50 * (k : ℤ) ^ 3 + 60 * (k : ℤ) ^ 2 + 24 * (k : ℤ) + 3 := by
  apply gen <;> push_cast <;> nlinarith

theorem f3 (k : ℕ) (hk : 1 ≤ k) :
    a (5 * k + 3) = 50 * (k : ℤ) ^ 3 + 90 * (k : ℤ) ^ 2 + 54 * (k : ℤ) + 10 := by
  apply gen <;> push_cast <;> nlinarith

theorem f4 (k : ℕ) :
    a (5 * k + 4) = 50 * (k : ℤ) ^ 3 + 120 * (k : ℤ) ^ 2 + 96 * (k : ℤ) + 25 := by
  apply gen <;> push_cast <;> nlinarith

theorem closed (n : ℕ) (hn : 4 ≤ n) : a n = 2 * (n : ℤ) ^ 3 / 5 := by
  obtain ⟨k, h | h | h | h | h⟩ : ∃ k, n = 5 * k ∨ n = 5 * k + 1 ∨ n = 5 * k + 2 ∨
      n = 5 * k + 3 ∨ n = 5 * k + 4 := ⟨n / 5, by omega⟩
  · subst h; rw [f0 k (by omega)]; push_cast; ring_nf; omega
  · subst h; rw [f1 k (by omega)]; push_cast; ring_nf; omega
  · subst h; rw [f2 k]; push_cast; ring_nf; omega
  · subst h; rw [f3 k (by omega)]; push_cast; ring_nf; omega
  · subst h; rw [f4 k]; push_cast; ring_nf; omega

theorem recur (n : ℕ) (hn : 12 ≤ n) : a n = 3 * a (n - 1) - 3 * a (n - 2) + a (n - 3) +
    a (n - 5) - 3 * a (n - 6) + 3 * a (n - 7) - a (n - 8) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 12 := ⟨n - 12, by omega⟩
  rw [show m + 12 - 1 = m + 11 by omega, show m + 12 - 2 = m + 10 by omega,
    show m + 12 - 3 = m + 9 by omega, show m + 12 - 5 = m + 7 by omega,
    show m + 12 - 6 = m + 6 by omega, show m + 12 - 7 = m + 5 by omega,
    show m + 12 - 8 = m + 4 by omega]
  rw [closed (m + 12) (by omega), closed (m + 11) (by omega), closed (m + 10) (by omega),
    closed (m + 9) (by omega), closed (m + 7) (by omega), closed (m + 6) (by omega),
    closed (m + 5) (by omega), closed (m + 4) (by omega)]
  push_cast
  have p12 : 2 * ((m : ℤ) + 12) ^ 3 / 5 = 2 * ((m : ℤ) + 7) ^ 3 / 5 + 2 * (3 * (m : ℤ) ^ 2 + 57 * m + 277) := by
    rw [show 2 * ((m : ℤ) + 12) ^ 3 = 2 * ((m : ℤ) + 7) ^ 3 + 5 * (2 * (3 * (m : ℤ) ^ 2 + 57 * m + 277)) by ring]; omega
  have p11 : 2 * ((m : ℤ) + 11) ^ 3 / 5 = 2 * ((m : ℤ) + 6) ^ 3 / 5 + 2 * (3 * (m : ℤ) ^ 2 + 51 * m + 223) := by
    rw [show 2 * ((m : ℤ) + 11) ^ 3 = 2 * ((m : ℤ) + 6) ^ 3 + 5 * (2 * (3 * (m : ℤ) ^ 2 + 51 * m + 223)) by ring]; omega
  have p10 : 2 * ((m : ℤ) + 10) ^ 3 / 5 = 2 * ((m : ℤ) + 5) ^ 3 / 5 + 2 * (3 * (m : ℤ) ^ 2 + 45 * m + 175) := by
    rw [show 2 * ((m : ℤ) + 10) ^ 3 = 2 * ((m : ℤ) + 5) ^ 3 + 5 * (2 * (3 * (m : ℤ) ^ 2 + 45 * m + 175)) by ring]; omega
  have p9 : 2 * ((m : ℤ) + 9) ^ 3 / 5 = 2 * ((m : ℤ) + 4) ^ 3 / 5 + 2 * (3 * (m : ℤ) ^ 2 + 39 * m + 133) := by
    rw [show 2 * ((m : ℤ) + 9) ^ 3 = 2 * ((m : ℤ) + 4) ^ 3 + 5 * (2 * (3 * (m : ℤ) ^ 2 + 39 * m + 133)) by ring]; omega
  omega

end M03A184634

open OMA.S_oeis_a184634 M03A184634 in
theorem OMA.solution : type_of% @OMA.S_oeis_a184634.main := by
  refine ⟨fun n hn => ⟨(bounds n hn).2, (bounds n hn).1⟩, f0, f1, f2, f3, f4, recur⟩
