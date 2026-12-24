import OMAStatements.S_oeis_a309696
import Mathlib

namespace OMA.A309696Proof

open OMA.S_oeis_a309696 Finset Nat

private lemma dvd_rat_num_iff {q : ℚ} {a : ℤ} {b M : ℕ}
    (hb : b ≠ 0) (hcop : Coprime b M) (hq : q = (a : ℚ) / (b : ℚ)) :
    (M : ℤ) ∣ q.num ↔ (M : ℤ) ∣ a := by
  have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb
  have hmul : q.num * (b : ℤ) = a * (q.den : ℤ) := by
    have : (q.num : ℚ) * b = a * q.den := by
      rw [← Rat.mul_den_eq_num, hq]; field_simp
    exact_mod_cast this
  have hd_dvd_b : q.den ∣ b := by
    have hnat : q.den ∣ q.num.natAbs * b := by
      have h1 : (q.den : ℤ) ∣ q.num * (b : ℤ) := ⟨a, by rw [hmul]; ring⟩
      rw [← Int.natAbs_dvd_natAbs] at h1
      simpa [Int.natAbs_mul] using h1
    exact (q.reduced.symm).dvd_of_dvd_mul_left hnat
  have hcop_bZ : IsCoprime (M : ℤ) (b : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop.symm
  have hcop_dZ : IsCoprime (M : ℤ) (q.den : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr (hcop.symm.coprime_dvd_right hd_dvd_b)
  constructor
  · exact fun hM => hcop_dZ.dvd_of_dvd_mul_right (by rw [← hmul]; exact dvd_mul_of_dvd_left hM _)
  · exact fun hM => hcop_bZ.dvd_of_dvd_mul_right (by rw [hmul]; exact dvd_mul_of_dvd_left hM _)

private lemma coprime_sub_iff {m k : ℕ} (hk : k ≤ m) :
    Coprime (m - k) m ↔ Coprime k m := by
  obtain ⟨r, hr⟩ : ∃ r, m = r + k := ⟨m - k, by omega⟩
  have hsub : m - k = r := by omega
  rw [hsub, hr, coprime_self_add_right, coprime_add_self_right, coprime_comm]

private lemma harmonic_pairing {m : ℕ} (hm : 3 ≤ m) :
    2 * coprimeHarmonic m 1 + (m : ℚ) * coprimeHarmonic m 2 =
      (m : ℚ) ^ 3 * ∑ k ∈ (Icc 1 ((m - 1) / 2)).filter (fun k => Coprime k m),
        (1 : ℚ) / ((k : ℚ) ^ 2 * ((m - k : ℕ) : ℚ) ^ 2) := by
  let S := (Icc 1 m).filter (fun k => Coprime k m)
  let H := (Icc 1 ((m - 1) / 2)).filter (fun k => Coprime k m)
  have hlt_m : ∀ k, k ≤ m → Coprime k m → k < m := by
    intro k hk hc
    by_contra hge
    have hkm : k = m := by omega
    rw [hkm, coprime_self] at hc
    omega
  have hne_half : ∀ k, Coprime k m → 2 * k ≠ m := by
    intro k hc h2
    have hk1 : k = 1 := eq_one_of_dvd_coprimes hc (dvd_refl k) ⟨2, by omega⟩
    omega
  have hdisj : Disjoint H (H.image (fun k => m - k)) := by
    rw [disjoint_left]
    intro x hx1 hx2
    rw [mem_filter, mem_Icc] at hx1
    rcases Finset.mem_image.mp hx2 with ⟨y, hy, rfl⟩
    rw [mem_filter, mem_Icc] at hy
    omega
  have hunion : S = H ∪ H.image (fun k => m - k) := by
    ext x
    simp only [S, H, mem_union, mem_image, mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨hx1, hxm⟩, hcop⟩
      have h1 := hlt_m x hxm hcop
      have h2 := hne_half x hcop
      by_cases hle : x ≤ (m - 1) / 2
      · exact Or.inl ⟨⟨hx1, hle⟩, hcop⟩
      · exact Or.inr ⟨m - x, ⟨⟨by omega, by omega⟩, (coprime_sub_iff hxm).mpr hcop⟩, by omega⟩
    · rintro (⟨⟨hx1, hx2⟩, hcop⟩ | ⟨y, ⟨⟨hy1, hy2⟩, hcop⟩, rfl⟩)
      · exact ⟨⟨hx1, by omega⟩, hcop⟩
      · exact ⟨⟨by omega, by omega⟩, (coprime_sub_iff (by omega)).mpr hcop⟩
  have hinj : Set.InjOn (fun k => m - k) (H : Set ℕ) := by
    intro a ha b hb heq
    rw [mem_coe, mem_filter, mem_Icc] at ha hb
    dsimp only at heq
    omega
  have hsum_split : ∀ f : ℕ → ℚ, ∑ k ∈ S, f k = ∑ k ∈ H, (f k + f (m - k)) := by
    intro f
    rw [hunion, sum_union hdisj, sum_image hinj, ← sum_add_distrib]
  unfold coprimeHarmonic
  change 2 * (∑ k ∈ S, (1 : ℚ) / (k : ℚ) ^ 1) + (m : ℚ) * (∑ k ∈ S, (1 : ℚ) / (k : ℚ) ^ 2) =
    (m : ℚ) ^ 3 * ∑ k ∈ H, (1 : ℚ) / ((k : ℚ) ^ 2 * ((m - k : ℕ) : ℚ) ^ 2)
  rw [hsum_split, hsum_split, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun k hk => ?_
  rw [mem_filter, mem_Icc] at hk
  have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmk0 : ((m - k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmk_cast : ((m - k : ℕ) : ℚ) = (m : ℚ) - (k : ℚ) := cast_sub (by omega)
  rw [hmk_cast] at hmk0 ⊢
  field_simp
  ring

private lemma intsum {α : Type*} (s : Finset α) (f : α → ℚ) (D : ℕ)
    (h : ∀ x ∈ s, ∃ z : ℤ, (D : ℚ) * f x = z) : ∃ z : ℤ, (D : ℚ) * ∑ x ∈ s, f x = z :=
  Finset.sum_induction f (fun x => ∃ z : ℤ, (D : ℚ) * x = z)
    (fun _ _ ⟨z1, h1⟩ ⟨z2, h2⟩ => ⟨z1 + z2, by push_cast; rw [mul_add, h1, h2]⟩)
    ⟨0, by simp⟩ h

private lemma term_int {D d : ℕ} (hD : D ≠ 0) (hd : d ∣ D) :
    ∃ z : ℤ, (D : ℚ) * (1 / (d : ℚ)) = z := by
  obtain ⟨t, rfl⟩ := hd
  have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (left_ne_zero_of_mul hD)
  exact ⟨t, by push_cast; field_simp⟩

private lemma common_denom_int {m : ℕ} (hm : 3 ≤ m) :
    ∃ (D : ℕ) (a1 a2 c : ℤ),
      D ≠ 0 ∧ Coprime D m ∧
      coprimeHarmonic m 1 = (a1 : ℚ) / (D : ℚ) ∧
      coprimeHarmonic m 2 = (a2 : ℚ) / (D : ℚ) ∧
      2 * a1 + (m : ℤ) * a2 = (m : ℤ) ^ 3 * c := by
  let S := (Icc 1 m).filter (fun k => Coprime k m)
  let H := (Icc 1 ((m - 1) / 2)).filter (fun k => Coprime k m)
  let D : ℕ := ∏ k ∈ S, k ^ 2
  have hD_ne : D ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k hk =>
      pow_ne_zero 2 (by have := (mem_Icc.mp (mem_filter.mp hk).1).1; omega)
  have hD_cop : Coprime D m :=
    Nat.Coprime.prod_left fun k hk => (mem_filter.mp hk).2.pow_left 2
  have hdS : ∀ k ∈ S, k ^ 2 ∣ D := fun k hk => dvd_prod_of_mem (fun j => j ^ 2) hk
  have hdH : ∀ k ∈ H, k ^ 2 * (m - k) ^ 2 ∣ D := by
    intro k hk
    have hk' := hk
    rw [mem_filter, mem_Icc] at hk'
    have hk_mem : k ∈ S := by
      rw [mem_filter, mem_Icc]; exact ⟨⟨hk'.1.1, by omega⟩, hk'.2⟩
    have hmk_mem : m - k ∈ S := by
      rw [mem_filter, mem_Icc]; exact ⟨⟨by omega, by omega⟩, (coprime_sub_iff (by omega)).mpr hk'.2⟩
    have hsub : ({k, m - k} : Finset ℕ) ⊆ S := insert_subset_iff.mpr ⟨hk_mem, singleton_subset_iff.mpr hmk_mem⟩
    have hprod := prod_dvd_prod_of_subset _ _ (fun j => j ^ 2) hsub
    rwa [prod_pair (by omega : k ≠ m - k)] at hprod
  have hS1 : ∃ a1 : ℤ, (D : ℚ) * coprimeHarmonic m 1 = a1 :=
    intsum S (fun k : ℕ => (1 : ℚ) / (k : ℚ) ^ 1) D fun k hk => by
      simpa using term_int hD_ne ((dvd_pow_self k two_ne_zero).trans (hdS k hk))
  have hS2 : ∃ a2 : ℤ, (D : ℚ) * coprimeHarmonic m 2 = a2 :=
    intsum S (fun k : ℕ => (1 : ℚ) / (k : ℚ) ^ 2) D fun k hk => by
      simpa using term_int hD_ne (hdS k hk)
  have hH : ∃ c : ℤ, (D : ℚ) * ∑ k ∈ H, (1 : ℚ) / ((k : ℚ) ^ 2 * ((m - k : ℕ) : ℚ) ^ 2) = c :=
    intsum H (fun k : ℕ => (1 : ℚ) / ((k : ℚ) ^ 2 * ((m - k : ℕ) : ℚ) ^ 2)) D fun k hk => by
      simpa using term_int hD_ne (hdH k hk)
  obtain ⟨a1, ha1⟩ := hS1
  obtain ⟨a2, ha2⟩ := hS2
  obtain ⟨c, hc⟩ := hH
  have hDQ : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_ne
  refine ⟨D, a1, a2, c, hD_ne, hD_cop, ?_, ?_, ?_⟩
  · rw [eq_div_iff hDQ, mul_comm]; exact ha1
  · rw [eq_div_iff hDQ, mul_comm]; exact ha2
  · have hP := harmonic_pairing hm
    have hQ : (2 * a1 + (m : ℚ) * a2 : ℚ) = (m : ℚ) ^ 3 * c := by
      linear_combination (-2 : ℚ) * ha1 - (m : ℚ) * ha2 + (D : ℚ) * hP + (m : ℚ) ^ 3 * hc
    exact_mod_cast hQ

private lemma h1_one (e : ℕ) : coprimeHarmonic 1 e = 1 := by
  unfold coprimeHarmonic
  rw [show (Icc 1 1).filter (fun k => Coprime k 1) = {1} by decide]
  simp

private lemma h2_one : coprimeHarmonic 2 1 = 1 := by
  unfold coprimeHarmonic
  rw [show (Icc 1 2).filter (fun k => Coprime k 2) = {1} by decide]
  norm_num

private lemma fwd {m : ℕ} (hm : 3 ≤ m) (h : (m : ℤ) ^ 3 ∣ (coprimeHarmonic m 1).num) :
    (m : ℤ) ^ 2 ∣ (coprimeHarmonic m 2).num := by
  obtain ⟨D, a1, a2, c, hD, hcop, hq1, hq2, hid⟩ := common_denom_int hm
  obtain ⟨k, hk⟩ : (m : ℤ) ^ 3 ∣ a1 := by
    simpa [cast_pow] using (dvd_rat_num_iff hD (hcop.pow_right 3) hq1).mp (by simpa [cast_pow] using h)
  have hm0 : (m : ℤ) ≠ 0 := by omega
  have ha2 : (m : ℤ) ^ 2 ∣ a2 := ⟨c - 2 * k, mul_left_cancel₀ hm0 (by linear_combination hid - 2 * hk)⟩
  simpa [cast_pow] using (dvd_rat_num_iff hD (hcop.pow_right 2) hq2).mpr (by simpa [cast_pow] using ha2)

private lemma bwd {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) (h : (m : ℤ) ^ 2 ∣ (coprimeHarmonic m 2).num) :
    (m : ℤ) ^ 3 ∣ (coprimeHarmonic m 1).num := by
  obtain ⟨D, a1, a2, c, hD, hcop, hq1, hq2, hid⟩ := common_denom_int hm
  obtain ⟨k, hk⟩ : (m : ℤ) ^ 2 ∣ a2 := by
    simpa [cast_pow] using (dvd_rat_num_iff hD (hcop.pow_right 2) hq2).mp (by simpa [cast_pow] using h)
  have h2a1 : (m : ℤ) ^ 3 ∣ 2 * a1 := ⟨c - k, by linear_combination hid - (m : ℤ) * hk⟩
  have hcop2 : IsCoprime ((m : ℤ) ^ 3) 2 := by
    have hc : IsCoprime ((m ^ 3 : ℕ) : ℤ) ((2 : ℕ) : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_two_right.mpr hodd).pow_left 3)
    simpa [cast_pow] using hc
  have ha1 : (m : ℤ) ^ 3 ∣ a1 := hcop2.dvd_of_dvd_mul_left h2a1
  simpa [cast_pow] using (dvd_rat_num_iff hD (hcop.pow_right 3) hq1).mpr (by simpa [cast_pow] using ha1)

theorem solve :
    (∀ m : ℕ, isA290815 m → isA309696 m) ∧
    (∀ m : ℕ, Odd m → (isA309696 m ↔ isA290815 m)) := by
  have fwdAll : ∀ m : ℕ, isA290815 m → isA309696 m := by
    rintro m ⟨hm1, h⟩
    refine ⟨hm1, ?_⟩
    by_cases hm3 : 3 ≤ m
    · exact fwd hm3 h
    · interval_cases m
      · rw [h1_one]; norm_num
      · rw [h2_one] at h; norm_num at h
  have bwdAll : ∀ m : ℕ, Odd m → isA309696 m → isA290815 m := by
    rintro m hodd ⟨hm1, h⟩
    refine ⟨hm1, ?_⟩
    by_cases hm3 : 3 ≤ m
    · exact bwd hm3 hodd h
    · obtain rfl : m = 1 := by rcases hodd with ⟨k, rfl⟩; omega
      rw [h1_one]; norm_num
  exact ⟨fwdAll, fun m hodd => ⟨bwdAll m hodd, fwdAll m⟩⟩

end OMA.A309696Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a309696.main :=
  OMA.A309696Proof.solve
