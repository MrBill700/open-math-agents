import OMAStatements.S_oeis_a368631
import Mathlib
open PowerSeries

namespace OMA.S_oeis_a368631

private def egf (f : ℕ → ℤ) : PowerSeries ℚ :=
  mk fun n => (f n : ℚ) / (Nat.factorial n : ℚ)

private def hmul (f g : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℤ) * f j * g (n - j)

private def hinv (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 1
  | n + 1 =>
    -(∑ k ∈ Finset.range (n + 1), (Nat.choose (n + 1) (k + 1) : ℤ) * f (k + 1) * hinv f (n - k))

private def hdivpow (g : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, n => if n = 0 then 1 else 0
  | _ + 1, 0 => 0
  | k + 1, n + 1 =>
    ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℤ) * g (j + 1) * hdivpow g k (n - j)

private def hcomp (f g : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), f k * hdivpow g k n

private lemma egf_injective {f g : ℕ → ℤ} (h : egf f = egf g) : f = g := by
  ext n
  have hn := congr_arg (coeff n) h
  simp only [egf, coeff_mk] at hn
  exact_mod_cast (div_left_inj' (by positivity)).mp hn

private lemma egf_deriv (f : ℕ → ℤ) :
    derivative ℚ (egf f) = egf (fun n => f (n + 1)) := by
  ext n
  rw [coeff_derivative, egf, coeff_mk, egf, coeff_mk, Nat.factorial_succ]
  push_cast
  field_simp

private lemma egf_mul (f g : ℕ → ℤ) : egf f * egf g = egf (hmul f g) := by
  ext n
  rw [coeff_mul]
  change ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n,
    coeff x.1 (egf f) * coeff x.2 (egf g) = _
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i (egf f) * coeff j (egf g)) n]
  simp only [egf, hmul, coeff_mk, Int.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hch := Nat.choose_mul_factorial_mul_factorial (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  have hchQ : (Nat.choose n j : ℚ) * (Nat.factorial j : ℚ) * (Nat.factorial (n - j) : ℚ) =
      (Nat.factorial n : ℚ) := by exact_mod_cast hch
  push_cast
  field_simp
  linear_combination -(f j : ℚ) * (g (n - j) : ℚ) * hchQ

private lemma egf_mul_hinv (f : ℕ → ℤ) (hf0 : f 0 = 1) : egf f * egf (hinv f) = 1 := by
  rw [egf_mul]
  ext n
  cases n with
  | zero =>
    simp [egf, hmul, hinv, hf0]
  | succ m =>
    rw [coeff_one, if_neg (Nat.succ_ne_zero m), egf, coeff_mk]
    have h0 : hmul f (hinv f) (m + 1) = 0 := by
      simp only [hmul, Finset.sum_range_succ', hf0, Nat.choose_zero_right, Nat.cast_one,
        one_mul, Nat.sub_zero, Nat.add_sub_add_right, hinv]
      ring
    rw [h0]; simp

private lemma hdivpow_zero_of_lt (g : ℕ → ℤ) : ∀ k n, n < k → hdivpow g k n = 0 := by
  intro k
  induction k with
  | zero => intro n hn; omega
  | succ k ih =>
    intro n hn
    cases n with
    | zero => rfl
    | succ m =>
      simp only [hdivpow]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [ih (m - j) (by omega), mul_zero]

private lemma hdivpow_self (g : ℕ → ℤ) (hg1 : g 1 = 1) : ∀ n, hdivpow g n n = 1 := by
  intro n
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [hdivpow]
    rw [Finset.sum_eq_single 0]
    · simp [hg1, ih]
    · intro j hj hj0
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [hdivpow_zero_of_lt g m (m - j) (by omega), mul_zero]
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ m)) h0

private lemma egf_hdivpow (g : ℕ → ℤ) (hg0 : g 0 = 0) :
    ∀ k : ℕ, egf (hdivpow g k) = C ((Nat.factorial k : ℚ)⁻¹) * (egf g) ^ k := by
  intro k
  induction k with
  | zero =>
    ext n
    cases n <;> simp [egf, hdivpow, coeff_one]
  | succ k ih =>
    have hderiv : derivative ℚ (egf (hdivpow g (k + 1))) =
        derivative ℚ (C ((Nat.factorial (k + 1) : ℚ)⁻¹) * (egf g) ^ (k + 1)) := by
      rw [egf_deriv]
      have h1 : egf (fun n => hdivpow g (k + 1) (n + 1)) =
          egf (fun n => g (n + 1)) * egf (hdivpow g k) := by
        rw [egf_mul]
        rfl
      rw [h1, ih, ← egf_deriv]
      rw [Derivation.leibniz, derivative_C, smul_zero, add_zero,
        Derivation.leibniz_pow]
      simp only [Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul]
      rw [show ((k + 1 : ℕ) : PowerSeries ℚ) = C ((k + 1 : ℕ) : ℚ) by ext m; simp]
      have hfac : C ((Nat.factorial (k + 1) : ℚ)⁻¹) *
          C ((k + 1 : ℕ) : ℚ) = C ((Nat.factorial k : ℚ)⁻¹) := by
        rw [← map_mul]; congr 1
        rw [Nat.factorial_succ]; push_cast
        field_simp
      calc derivative ℚ (egf g) *
            (C ((Nat.factorial k : ℚ)⁻¹) * egf g ^ k)
          = C ((Nat.factorial k : ℚ)⁻¹) *
              (egf g ^ k * derivative ℚ (egf g)) := by ring
        _ = C ((Nat.factorial (k + 1) : ℚ)⁻¹) *
              (C ((k + 1 : ℕ) : ℚ) *
                (egf g ^ k * derivative ℚ (egf g))) := by
            rw [← hfac]; ring
    ext n
    cases n with
    | zero =>
      simp [egf, hdivpow, hg0, zero_pow (Nat.succ_ne_zero k)]
    | succ m =>
      have h := congr_arg (coeff m) hderiv
      rw [coeff_derivative, coeff_derivative] at h
      have hne : ((m : ℚ) + 1) ≠ 0 := by positivity
      exact mul_right_cancel₀ hne h

private lemma egf_hasSubst (g : ℕ → ℤ) (hg0 : g 0 = 0) :
    HasSubst (egf g) := by
  refine HasSubst.of_constantCoeff_zero ?_
  change constantCoeff (egf g) = 0
  rw [← coeff_zero_eq_constantCoeff, egf, coeff_mk, hg0]
  simp

private lemma subst_egf (f g : ℕ → ℤ) (hg0 : g 0 = 0) :
    subst (egf g) (egf f) = egf (hcomp f g) := by
  have hs := egf_hasSubst g hg0
  ext n
  rw [coeff_subst' hs]
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1))]
  · simp only [egf, coeff_mk, hcomp, Int.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk := congr_arg (coeff n) (egf_hdivpow g hg0 k)
    rw [coeff_C_mul, egf, coeff_mk] at hk
    rw [smul_eq_mul]
    calc (f k : ℚ) / (Nat.factorial k : ℚ) * coeff n (egf g ^ k)
        = (f k : ℚ) * ((Nat.factorial k : ℚ)⁻¹ * coeff n (egf g ^ k)) := by ring
      _ = (f k : ℚ) * ((hdivpow g k n : ℚ) / (Nat.factorial n : ℚ)) := by rw [← hk]
      _ = ((f k * hdivpow g k n : ℤ) : ℚ) / (Nat.factorial n : ℚ) := by push_cast; ring
  · intro k hk
    simp only [Function.mem_support, ne_eq] at hk
    by_contra hnot
    simp only [Finset.mem_coe, Finset.mem_range, not_lt] at hnot
    have hk0 := congr_arg (coeff n) (egf_hdivpow g hg0 k)
    rw [coeff_C_mul, egf, coeff_mk,
      hdivpow_zero_of_lt g k n (by omega), Int.cast_zero, zero_div] at hk0
    have hfac : (Nat.factorial k : ℚ)⁻¹ ≠ 0 := by positivity
    have hpow0 : coeff n (egf g ^ k) = 0 :=
      (mul_eq_zero.mp hk0.symm).resolve_left hfac
    exact hk (by rw [hpow0, smul_zero])

private lemma exp_eq_egf_one : exp ℚ = egf (fun _ => 1) := by
  ext n
  rw [coeff_exp, egf, coeff_mk, Algebra.algebraMap_self,
    RingHom.id_apply, Int.cast_one]

private lemma X_mul_egf (f : ℕ → ℤ) :
    X * egf f = egf (fun n => if n = 0 then 0 else (n : ℤ) * f (n - 1)) := by
  ext n
  cases n with
  | zero => simp [egf]
  | succ m =>
    rw [coeff_succ_X_mul, egf, coeff_mk, egf, coeff_mk]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.factorial_succ]
    push_cast
    field_simp

private lemma sum_mod3 {ι : Type} (s : Finset ι) (F G : ι → ℤ)
    (h : ∀ i ∈ s, F i ≡ G i [ZMOD 3]) : ∑ i ∈ s, F i ≡ ∑ i ∈ s, G i [ZMOD 3] := by
  unfold Int.ModEq at *
  rw [Finset.sum_int_mod, Finset.sum_congr rfl h, ← Finset.sum_int_mod]

private lemma hmul_congr_mod3 {f1 f2 g1 g2 : ℕ → ℤ} {N : ℕ}
    (hf : ∀ m ≤ N, f1 m ≡ f2 m [ZMOD 3]) (hg : ∀ m ≤ N, g1 m ≡ g2 m [ZMOD 3])
    (n : ℕ) (hn : n ≤ N) : hmul f1 g1 n ≡ hmul f2 g2 n [ZMOD 3] :=
  sum_mod3 _ _ _ fun j hj =>
    ((Int.ModEq.refl _).mul (hf j ((Finset.mem_range_succ_iff.mp hj).trans hn))).mul
      (hg _ ((Nat.sub_le n j).trans hn))

private lemma hinv_congr_mod3 {f1 f2 : ℕ → ℤ} {N : ℕ}
    (hf : ∀ m ≤ N, f1 m ≡ f2 m [ZMOD 3]) :
    ∀ n ≤ N, hinv f1 n ≡ hinv f2 n [ZMOD 3] := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    cases n with
    | zero => simp [hinv]
    | succ m =>
      simp only [hinv]
      refine Int.ModEq.neg (sum_mod3 _ _ _ fun k hk => ?_)
      have := Finset.mem_range_succ_iff.mp hk
      exact ((Int.ModEq.refl _).mul (hf (k + 1) (by omega))).mul
        (ih (m - k) (by omega) (by omega))

private lemma hdivpow_congr_mod3 {g1 g2 : ℕ → ℤ} {N : ℕ}
    (hg : ∀ m ≤ N, g1 m ≡ g2 m [ZMOD 3]) :
    ∀ k n, n ≤ N → hdivpow g1 k n ≡ hdivpow g2 k n [ZMOD 3] := by
  intro k
  induction k with
  | zero => intro n _; rfl
  | succ k ih =>
    intro n hn
    cases n with
    | zero => rfl
    | succ m =>
      simp only [hdivpow]
      refine sum_mod3 _ _ _ fun j hj => ?_
      have := Finset.mem_range_succ_iff.mp hj
      exact ((Int.ModEq.refl _).mul (hg (j + 1) (by omega))).mul (ih (m - j) (by omega))

private lemma hmul_pow (x y : ℤ) (n : ℕ) :
    hmul (fun k => x ^ k) (fun k => y ^ k) n = (x + y) ^ n := by
  simp only [hmul]
  rw [add_pow]
  exact Finset.sum_congr rfl fun j _ => by ring

private lemma hmul_ones (n : ℕ) : hmul (fun _ => 1) (fun _ => 1) n = (1 + 1) ^ n := by
  simpa only [one_pow] using hmul_pow 1 1 n

private lemma hinv_ones (n : ℕ) : hinv (fun _ => 1) n = (-1 : ℤ) ^ n := by
  have h1 : egf (fun _ => 1) * egf (fun k => (-1 : ℤ) ^ k) = 1 := by
    rw [egf_mul]
    ext m
    cases m with
    | zero => simp [egf, hmul]
    | succ r =>
      rw [coeff_one, if_neg (Nat.succ_ne_zero r), egf, coeff_mk]
      have hzero : hmul (fun _ => 1) (fun k => (-1 : ℤ) ^ k) (r + 1) = 0 := by
        have := hmul_pow 1 (-1) (r + 1)
        simp only [one_pow] at this
        rw [this]; norm_num
      rw [hzero]; simp
  have h2 := egf_mul_hinv (fun _ => 1) rfl
  have h3 : egf (hinv (fun _ => 1)) = egf (fun k => (-1 : ℤ) ^ k) := by
    linear_combination (egf (fun k => (-1 : ℤ) ^ k)) * h2 - egf (hinv (fun _ => 1)) * h1
  exact congr_fun (egf_injective h3) n

private theorem main_proved :
    ∀ (a : ℕ → ℤ) (A B : PowerSeries ℚ),
      A = mk (fun n => (a n : ℚ) / (Nat.factorial n : ℚ)) →
      a 0 = 1 →
      A * B = 1 →
      subst (X * B) A =
        subst (X * A ^ 2) (exp ℚ) →
      ∀ n : ℕ, a n % 3 = 1 := by
  intro a A B hA ha0 hAB heq
  obtain rfl : A = egf a := hA
  have hB : B = egf (hinv a) := by
    linear_combination (egf (hinv a)) * hAB - B * egf_mul_hinv a ha0
  subst hB
  set g1 : ℕ → ℤ := fun n => if n = 0 then 0 else (n : ℤ) * hinv a (n - 1)
  set g2 : ℕ → ℤ := fun n => if n = 0 then 0 else (n : ℤ) * hmul a a (n - 1)
  have hg1_1 : g1 1 = 1 := by simp [g1, hinv]
  have hg2_1 : g2 1 = 1 := by simp [g2, hmul, ha0]
  have hcomp_eq : hcomp a g1 = hcomp (fun _ => 1) g2 := by
    rw [X_mul_egf, pow_two, egf_mul, X_mul_egf, exp_eq_egf_one,
      subst_egf _ g1 rfl, subst_egf _ g2 rfl] at heq
    exact egf_injective heq
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [ha0]
    · have hprev : ∀ m ≤ n - 1, a m ≡ 1 [ZMOD 3] := fun m hm => ih m (by omega)
      have hg_mod3 : ∀ m ≤ n, g1 m ≡ g2 m [ZMOD 3] := by
        intro m hm
        rcases Nat.eq_zero_or_pos m with rfl | hmpos
        · rfl
        · simp only [g1, g2, show m ≠ 0 by omega, ↓reduceIte]
          have hi := hinv_congr_mod3 hprev (m - 1) (by omega)
          have hm' := hmul_congr_mod3 hprev hprev (m - 1) (by omega)
          rw [hinv_ones] at hi
          rw [hmul_ones] at hm'
          exact (Int.ModEq.refl _).mul
            (hi.trans (((by decide : (-1 : ℤ) ≡ 1 + 1 [ZMOD 3]).pow _).trans hm'.symm))
      have hce := congr_fun hcomp_eq n
      simp only [hcomp] at hce
      rw [Finset.sum_range_succ, Finset.sum_range_succ, hdivpow_self g1 hg1_1 n,
        hdivpow_self g2 hg2_1 n, mul_one, one_mul] at hce
      have hsums := sum_mod3 (Finset.range n) _ _ fun k hk =>
        (hprev k (by have := Finset.mem_range.mp hk; omega)).mul
          (hdivpow_congr_mod3 hg_mod3 k n le_rfl)
      unfold Int.ModEq at hsums
      omega

end OMA.S_oeis_a368631

theorem OMA.solution : type_of% @OMA.S_oeis_a368631.main :=
  OMA.S_oeis_a368631.main_proved
