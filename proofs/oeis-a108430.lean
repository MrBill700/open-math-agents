import OMAStatements.S_oeis_a108430

/-!
Proof by creative telescoping. Put k = n + j, so n a(n) = s(n) = Sum_j (n+j) F(n,j) with
F(n,j) = C(n,j) C(2n+j,n-1), and let u(n) = Sum_j F(n,j).

1. With P0(n) = (n+1)(2n+1)(5n+8), P1(n) = 110(n+2)^3 - 264(n+2)^2 + 181(n+2) - 36 and
   P2(n) = -(n+1)(2n+5)(5n+3), for n >= 1 and every j <= n+2,
   P0 F(n,j) + P1 F(n+1,j) + P2 F(n+2,j) = G(n,j+1) - G(n,j), where
   G(n,j) = j Pol(n,j) C(n+2,j) C(2n+j,n-1) / (n (n+2) (j+n+2)) for an explicit polynomial Pol.
   Each binomial is written as a rational multiple of C(n+2,j) or C(2n+j,n-1), and the identity
   is checked by field_simp and ring. Summing over j gives P0 u(n) + P1 u(n+1) + P2 u(n+2) = 0.
2. In the same way, with H(n,j) = -j (5jn + 3j + 13n^2 + 13n + 3) C(n+1,j) C(2n+j,n-1) / n,
   2(5n+3) s(n+1) = (4n+3)^2 u(n+1) + (n+1)(2n+1) u(n) for n >= 1, and 6 s(1) = 9 u(1).
3. With u(0) read as 0, a multiple of the target recurrence by a nonzero polynomial is an
   explicit combination of step 1 at n-2, n-1, n and step 2 at n-3, ..., n.
-/
namespace A108430Aux
open Finset

theorem ldown (N k M : ℕ) (h : N + 1 = M) :
    (N.choose k : ℚ) * (M : ℚ) = (M.choose k : ℚ) * ((M : ℚ) - k) := by
  subst h
  by_cases hk : k ≤ N + 1
  swap
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]; simp
  have h := Nat.choose_mul_succ_eq N k
  have h' : ((N.choose k * (N + 1) : ℕ) : ℚ) = (((N + 1).choose k * (N + 1 - k) : ℕ) : ℚ) := by
    rw [h]
  push_cast [Nat.cast_sub hk] at h' ⊢
  linarith

theorem lup (N k M : ℕ) (h : N + 1 = M) :
    (M : ℚ) * (N.choose k : ℚ) = (M.choose (k + 1) : ℚ) * ((k : ℚ) + 1) := by
  subst h
  exact_mod_cast Nat.add_one_mul_choose_eq N k

theorem lright (N k : ℕ) (hk : k ≤ N) :
    (N.choose (k + 1) : ℚ) * (k + 1 : ℚ) = (N.choose k : ℚ) * (N - k : ℚ) := by
  have h := Nat.choose_succ_right_eq N k
  have h' : ((N.choose (k + 1) * (k + 1) : ℕ) : ℚ) = ((N.choose k * (N - k) : ℕ) : ℚ) := by rw [h]
  push_cast [Nat.cast_sub hk] at h'
  linarith

/-- F n j = C(n,j) C(2n+j, n-1). -/
def F (n j : ℕ) : ℚ := (n.choose j : ℚ) * ((2 * n + j).choose (n - 1) : ℚ)

def Pol (n j : ℚ) : ℚ :=
  55*j^2*n^3 + 213*j^2*n^2 + 257*j^2*n + 90*j^2 + 205*j*n^4 + 933*j*n^3 + 1541*j*n^2 + 1083*j*n +
    270*j + 145*n^5 + 897*n^4 + 2077*n^3 + 2208*n^2 + 1054*n + 180

def G (n j : ℕ) : ℚ :=
  (j : ℚ) * Pol n j * ((n + 2).choose j : ℚ) * ((2 * n + j).choose (n - 1) : ℚ) /
    ((n : ℚ) * (n + 2 : ℚ) * (j + n + 2 : ℚ))

def P0 (n : ℚ) : ℚ := (n + 1) * (2 * n + 1) * (5 * n + 8)
def P1 (n : ℚ) : ℚ := 110 * (n + 2) ^ 3 - 264 * (n + 2) ^ 2 + 181 * (n + 2) - 36
def P2 (n : ℚ) : ℚ := -(n + 1) * (2 * n + 5) * (5 * n + 3)

theorem cert (m j : ℕ) (hj : j ≤ m + 3) :
    P0 (m + 1) * F (m + 1) j + P1 (m + 1) * F (m + 2) j + P2 (m + 1) * F (m + 3) j =
      G (m + 1) (j + 1) - G (m + 1) j := by
  set X : ℚ := ((m + 3).choose j : ℚ)
  set Z : ℚ := ((2 * m + j + 2).choose m : ℚ)
  -- first binomials
  have e2 := ldown (m + 2) j (m + 3) rfl
  have e1 := ldown (m + 1) j (m + 2) rfl
  have e3 := lright (m + 3) j hj
  push_cast at e1 e2 e3
  have z1 := lup (2 * m + j + 2) m (2 * m + j + 3) rfl
  have z2 := ldown (2 * m + j + 3) (m + 1) (2 * m + j + 4) rfl
  have z3 := lup (2 * m + j + 4) (m + 1) (2 * m + j + 5) rfl
  have z4 := ldown (2 * m + j + 5) (m + 2) (2 * m + j + 6) rfl
  have z5 := ldown (2 * m + j + 2) m (2 * m + j + 3) rfl
  push_cast at z1 z2 z3 z4 z5
  unfold F G
  simp only [show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega,
    show m + 3 - 1 = m + 2 by omega, show 2 * (m + 1) + j = 2 * m + j + 2 by omega,
    show 2 * (m + 2) + j = 2 * m + j + 4 by omega, show 2 * (m + 3) + j = 2 * m + j + 6 by omega,
    show 2 * (m + 1) + (j + 1) = 2 * m + j + 3 by omega, show m + 1 + 2 = m + 3 by omega]
  rw [show m + 1 + 1 = m + 2 by omega] at z3
  have q2 : ((m + 2).choose j : ℚ) = X * (m + 3 - j : ℚ) / (m + 3 : ℚ) := by
    field_simp; linarith
  have q1 : ((m + 1).choose j : ℚ) = ((m + 2).choose j : ℚ) * (m + 2 - j : ℚ) / (m + 2 : ℚ) := by
    field_simp; linarith
  have q3 : ((m + 3).choose (j + 1) : ℚ) = X * (m + 3 - j : ℚ) / (j + 1 : ℚ) := by
    field_simp; linarith
  have w1 : ((2 * m + j + 3).choose (m + 1) : ℚ) = Z * (2 * (m : ℚ) + j + 3) / (m + 1 : ℚ) := by
    field_simp; linarith
  have w2 : ((2 * m + j + 4).choose (m + 1) : ℚ) =
      ((2 * m + j + 3).choose (m + 1) : ℚ) * (2 * (m : ℚ) + j + 4) / (m + j + 3 : ℚ) := by
    field_simp; linarith
  have w3 : ((2 * m + j + 5).choose (m + 2) : ℚ) =
      ((2 * m + j + 4).choose (m + 1) : ℚ) * (2 * (m : ℚ) + j + 5) / (m + 2 : ℚ) := by
    field_simp; linarith
  have w4 : ((2 * m + j + 6).choose (m + 2) : ℚ) =
      ((2 * m + j + 5).choose (m + 2) : ℚ) * (2 * (m : ℚ) + j + 6) / (m + j + 4 : ℚ) := by
    field_simp; linarith
  have w5 : ((2 * m + j + 3).choose m : ℚ) = Z * (2 * (m : ℚ) + j + 3) / (m + j + 3 : ℚ) := by
    field_simp; linarith
  rw [q1, q2, q3, w4, w3, w2, w1, w5]
  unfold Pol P0 P1 P2
  push_cast
  field_simp
  ring


def H (n j : ℕ) : ℚ :=
  -((j : ℚ) * (5 * j * n + 3 * j + 13 * n ^ 2 + 13 * n + 3) * ((n + 1).choose j : ℚ) *
    ((2 * n + j).choose (n - 1) : ℚ)) / (n : ℚ)

theorem cert2 (m j : ℕ) :
    (2 * (5 * (m + 1 : ℚ) + 3) * ((m : ℚ) + 1 + 1 + j) - (4 * (m + 1 : ℚ) + 3) ^ 2) * F (m + 2) j
      - (m + 1 + 1 : ℚ) * (2 * (m + 1 : ℚ) + 1) * F (m + 1) j = H (m + 1) (j + 1) - H (m + 1) j := by
  set X : ℚ := ((m + 2).choose j : ℚ)
  set Z : ℚ := ((2 * m + j + 2).choose m : ℚ)
  have e1 := ldown (m + 1) j (m + 2) rfl
  have z1 := lup (2 * m + j + 2) m (2 * m + j + 3) rfl
  have z2 := ldown (2 * m + j + 3) (m + 1) (2 * m + j + 4) rfl
  have z5 := ldown (2 * m + j + 2) m (2 * m + j + 3) rfl
  push_cast at e1 z1 z2 z5
  by_cases hj : j ≤ m + 2
  swap
  · have h0 : ∀ i, m + 2 < i → ((m + 2).choose i : ℚ) = 0 := fun i hi => by
      rw [Nat.choose_eq_zero_of_lt hi]; simp
    have h1 : ((m + 1).choose j : ℚ) = 0 := by rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    unfold F H
    simp only [show m + 1 + 1 = m + 2 by omega, h0 j (by omega), h0 (j + 1) (by omega), h1]
    simp
  have e3 := lright (m + 2) j hj
  push_cast at e3
  unfold F H
  simp only [show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega,
    show 2 * (m + 1) + j = 2 * m + j + 2 by omega,
    show 2 * (m + 2) + j = 2 * m + j + 4 by omega,
    show 2 * (m + 1) + (j + 1) = 2 * m + j + 3 by omega, show m + 1 + 1 = m + 2 by omega]
  have q1 : ((m + 1).choose j : ℚ) = X * (m + 2 - j : ℚ) / (m + 2 : ℚ) := by
    field_simp; linarith
  have q3 : ((m + 2).choose (j + 1) : ℚ) = X * (m + 2 - j : ℚ) / (j + 1 : ℚ) := by
    field_simp; linarith
  have w1 : ((2 * m + j + 3).choose (m + 1) : ℚ) = Z * (2 * (m : ℚ) + j + 3) / (m + 1 : ℚ) := by
    field_simp; linarith
  have w2 : ((2 * m + j + 4).choose (m + 1) : ℚ) =
      ((2 * m + j + 3).choose (m + 1) : ℚ) * (2 * (m : ℚ) + j + 4) / (m + j + 3 : ℚ) := by
    field_simp; linarith
  have w5 : ((2 * m + j + 3).choose m : ℚ) = Z * (2 * (m : ℚ) + j + 3) / (m + j + 3 : ℚ) := by
    field_simp; linarith
  rw [q1, q3, w2, w1, w5]
  push_cast
  field_simp
  ring

def u (n : ℕ) : ℚ := ∑ j ∈ range (n + 1), F n j

def s (n : ℕ) : ℚ := ∑ j ∈ range (n + 1), (n + j : ℚ) * F n j

theorem F_zero (n j : ℕ) (h : n < j) : F n j = 0 := by
  simp [F, Nat.choose_eq_zero_of_lt h]

theorem u_ext (n e : ℕ) : ∑ j ∈ range (n + 1 + e), F n j = u n := by
  induction e with
  | zero => rfl
  | succ e ih => rw [← add_assoc, sum_range_succ, ih, F_zero n _ (by omega), add_zero]

theorem u_rec (m : ℕ) :
    P0 (m + 1) * u (m + 1) + P1 (m + 1) * u (m + 2) + P2 (m + 1) * u (m + 3) = 0 := by
  have h := sum_range_sub (fun j => G (m + 1) j) (m + 4)
  rw [← sum_congr rfl (fun j hj => cert m j (by simp at hj; omega))] at h
  simp only [sum_add_distrib, ← mul_sum] at h
  rw [show m + 4 = m + 1 + 1 + 2 by omega, u_ext, show m + 1 + 1 + 2 = m + 2 + 1 + 1 by omega,
    u_ext, show m + 2 + 1 + 1 = m + 3 + 1 + 0 by omega, u_ext] at h
  rw [h]
  simp [G]

theorem s_rel (m : ℕ) :
    2 * (5 * (m + 1 : ℚ) + 3) * s (m + 2) =
      (4 * (m + 1 : ℚ) + 3) ^ 2 * u (m + 2) + (m + 1 + 1 : ℚ) * (2 * (m + 1 : ℚ) + 1) * u (m + 1) := by
  have h := sum_range_sub (fun j => H (m + 1) j) (m + 3)
  rw [← sum_congr rfl (fun j _ => cert2 m j)] at h
  have hu1 : ∑ j ∈ range (m + 3), F (m + 1) j = u (m + 1) := u_ext (m + 1) 1
  have key : ∑ j ∈ range (m + 3),
      ((2 * (5 * (m + 1 : ℚ) + 3) * ((m : ℚ) + 1 + 1 + j) - (4 * (m + 1 : ℚ) + 3) ^ 2) * F (m + 2) j
        - (m + 1 + 1 : ℚ) * (2 * (m + 1 : ℚ) + 1) * F (m + 1) j) =
      2 * (5 * (m + 1 : ℚ) + 3) * s (m + 2) - (4 * (m + 1 : ℚ) + 3) ^ 2 * u (m + 2) -
        (m + 1 + 1 : ℚ) * (2 * (m + 1 : ℚ) + 1) * u (m + 1) := by
    rw [← hu1]
    unfold s u
    simp only [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    push_cast; ring
  have h0 : H (m + 1) (m + 3) - H (m + 1) 0 = 0 := by
    simp [H]
  rw [key, h0] at h
  linarith


theorem a_eq (n : ℕ) (hn : 1 ≤ n) : (n : ℚ) * OMA.S_oeis_a108430.a n = s n := by
  unfold OMA.S_oeis_a108430.a s
  have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [← mul_assoc, mul_one_div_cancel hn', one_mul, sum_Ico_eq_sum_range,
    show 2 * n + 1 - n = n + 1 by omega]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j ≤ n := by simp at hj; omega
  unfold F
  rw [show 2 * n - (n + j) = n - j by omega, Nat.choose_symm hj', show n + (n + j) = 2 * n + j by omega]
  push_cast; ring

def v (n : ℕ) : ℚ := if n = 0 then 0 else u n

theorem u1 : u 1 = 2 := by
  norm_num [u, F, sum_range_succ, Nat.choose]

theorem u2 : u 2 = 20 := by
  norm_num [u, F, sum_range_succ, Nat.choose]

theorem s1 : s 1 = 3 := by
  norm_num [s, F, sum_range_succ, Nat.choose]

theorem E_lem (t : ℕ) :
    (-((t + 2 : ℚ) - 1) * (2 * (t + 2 : ℚ) + 1) * (5 * (t + 2 : ℚ) - 7)) * v (t + 2) +
      (110 * (t + 2 : ℚ) ^ 3 - 264 * (t + 2 : ℚ) ^ 2 + 181 * (t + 2 : ℚ) - 36) * v (t + 1) +
      (((t + 2 : ℚ) - 1) * (2 * (t + 2 : ℚ) - 3) * (5 * (t + 2 : ℚ) - 2)) * v t = 0 := by
  rcases t with _ | t
  · norm_num [v, u1, u2]
  · have h := u_rec t
    simp only [v, show t + 1 + 2 = t + 3 by omega, show t + 1 + 1 = t + 2 by omega, if_neg (by omega : t + 3 ≠ 0),
      if_neg (by omega : t + 2 ≠ 0), if_neg (by omega : t + 1 ≠ 0)]
    unfold P0 P1 P2 at h
    push_cast
    linear_combination h

theorem HS_lem (t : ℕ) :
    2 * (t + 1 : ℚ) * (5 * (t + 1 : ℚ) - 2) * OMA.S_oeis_a108430.a (t + 1) -
      (4 * (t + 1 : ℚ) - 1) ^ 2 * v (t + 1) - (t + 1 : ℚ) * (2 * (t + 1 : ℚ) - 1) * v t = 0 := by
  have ha := a_eq (t + 1) (by omega)
  push_cast at ha
  rcases t with _ | t
  · norm_num [v, u1, s1] at ha ⊢
    linear_combination 6 * ha
  · have h := s_rel t
    simp only [v, show t + 1 + 1 = t + 2 by omega, if_neg (by omega : t + 2 ≠ 0),
      if_neg (by omega : t + 1 ≠ 0)] at ha ⊢
    push_cast at ha h ⊢
    linear_combination 2 * (5 * (t + 1 : ℚ) + 3) * ha + h

end A108430Aux

open A108430Aux in
theorem OMA.solution : type_of% @OMA.S_oeis_a108430.main := by
  intro n hn
  obtain ⟨t, rfl⟩ : ∃ t, n = t + 4 := ⟨n - 4, by omega⟩
  simp only [show t + 4 - 1 = t + 3 by omega, show t + 4 - 2 = t + 2 by omega,
    show t + 4 - 3 = t + 1 by omega]
  have hs0 := HS_lem (t + 3)
  have hs1 := HS_lem (t + 2)
  have hs2 := HS_lem (t + 1)
  have hs3 := HS_lem t
  have e0 := E_lem (t + 2)
  have e1 := E_lem (t + 1)
  have e2 := E_lem t
  simp only [show t + 3 + 1 = t + 4 by omega, show t + 2 + 1 = t + 3 by omega,
    show t + 1 + 1 = t + 2 by omega] at hs0 hs1 hs2 hs3 e0 e1 e2
  push_cast at hs0 hs1 hs2 hs3 e0 e1 e2 ⊢
  apply mul_left_cancel₀ (show 2*((t:ℚ) + 2)*((t:ℚ) + 3)*(5*(t:ℚ) + 3)*(5*(t:ℚ) + 8)*(5*(t:ℚ) + 13)*(5*(t:ℚ) + 18) ≠ 0 by positivity)
  generalize (t:ℚ) = T at hs0 hs1 hs2 hs3 e0 e1 e2 ⊢
  linear_combination
    ((T + 2)*(T + 3)*(2*T + 9)*(5*T + 3)*(5*T + 8)*(5*T + 13)*(23982*T + 67247)) * hs0
    + (-(T + 2)*(5*T + 3)*(5*T + 8)*(5*T + 18)*(640736*T^3 + 6520784*T^2 + 22312164*T + 25676181)) * hs1
    + ((T + 3)*(5*T + 3)*(5*T + 13)*(5*T + 18)*(1196488*T^3 + 7909248*T^2 + 16835147*T + 11456487)) * hs2
    + (2*(T + 2)*(T + 3)*(2*T + 3)*(5*T + 8)*(5*T + 13)*(5*T + 18)*(28283*T + 106139)) * hs3
    + (-(T + 2)*(4*T + 15)^2*(5*T + 3)*(5*T + 8)*(23982*T + 67247)) * e0
    + ((T + 3)*(5*T + 3)*(5*T + 18)*(857092*T^3 + 5164864*T^2 + 9845203*T + 5937259)) * e1
    + (2*(T + 2)*(T + 3)*(2*T + 3)*(5*T + 13)*(5*T + 18)*(28283*T + 106139)) * e2
