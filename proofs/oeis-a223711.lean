import OMAStatements.S_oeis_a223711

namespace OMA.S_oeis_a223711

open PowerSeries Finset






/-- A nonincreasing sequence. -/
def noninc {m : ℕ} (s : Fin m → ℕ) : Prop := ∀ i j : Fin m, i ≤ j → s j ≤ s i

instance {m : ℕ} (s : Fin m → ℕ) : Decidable (noninc s) := by unfold noninc; infer_instance

lemma unimodal_two (s : Fin 2 → ℕ) : unimodal s := by
  simp only [unimodal, Fin.le_def, Fin.forall_fin_two, Fin.exists_fin_two]
  omega

lemma unimodal_one (s : Fin 1 → ℕ) : unimodal s :=
  ⟨0, fun i j _ _ => by rw [Subsingleton.elim i j], fun i j _ _ => by rw [Subsingleton.elim i j]⟩

lemma noninc_one (s : Fin 1 → ℕ) : noninc s := fun i j _ => by rw [Subsingleton.elim i j]

lemma noninc_cons {m : ℕ} (x : ℕ) (s : Fin (m + 1) → ℕ) :
    noninc (Fin.cons x s : Fin (m + 2) → ℕ) ↔ s 0 ≤ x ∧ noninc s := by
  simp only [noninc, Fin.le_def, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
  grind

/-- The sum of a row. -/
def rs (r : Fin 2 → Fin 2) : ℕ := (r 0).val + (r 1).val

/-- The number of rows with sum x. -/
def w (x : ℕ) : ℕ := ((univ : Finset (Fin 2 → Fin 2)).filter (fun r => rs r = x)).card

lemma w_vals : w 0 = 1 ∧ w 1 = 2 ∧ w 2 = 1 := by decide

lemma rs_lt (r : Fin 2 → Fin 2) : rs r < 3 := by
  have h0 := (r 0).isLt
  have h1 := (r 1).isLt
  unfold rs
  omega

/-- Arrays of m + 1 rows with first row sum v and unimodal row sums. -/
def U (m v : ℕ) : ℕ := ((univ : Finset (Fin (m + 1) → Fin 2 → Fin 2)).filter
  (fun g => rs (g 0) = v ∧ unimodal (fun i => rs (g i)))).card

/-- Arrays of m + 1 rows with first row sum v and nonincreasing row sums. -/
def D (m v : ℕ) : ℕ := ((univ : Finset (Fin (m + 1) → Fin 2 → Fin 2)).filter
  (fun g => rs (g 0) = v ∧ noninc (fun i => rs (g i)))).card

lemma rs_cons {m : ℕ} (r : Fin 2 → Fin 2) (h : Fin (m + 1) → Fin 2 → Fin 2) :
    (fun i => rs ((Fin.cons r h : Fin (m + 2) → Fin 2 → Fin 2) i)) =
      (Fin.cons (rs r) (fun i => rs (h i)) : Fin (m + 2) → ℕ) := by
  funext i
  induction i using Fin.cases with
  | zero => simp
  | succ i => simp

lemma cc {m : ℕ} (P : (Fin (m + 2) → Fin 2 → Fin 2) → Prop) [DecidablePred P] :
    (univ.filter P).card = ∑ r : Fin 2 → Fin 2,
      (univ.filter fun h : Fin (m + 1) → Fin 2 → Fin 2 => P (Fin.cons r h)).card := by
  simp only [card_filter]
  refine Eq.trans (Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (m + 2) => Fin 2 → Fin 2)
    (fun p => if P (Fin.cons p.1 p.2) then 1 else 0) (fun g => if P g then 1 else 0) (fun _ => rfl)).symm ?_
  rw [Fintype.sum_prod_type]

lemma card_cons {m : ℕ} (x : ℕ) (P : ℕ → (Fin (m + 1) → Fin 2 → Fin 2) → Prop)
    [∀ y, DecidablePred (P y)] :
    ((univ : Finset (Fin (m + 2) → Fin 2 → Fin 2)).filter
      (fun g => rs (g 0) = x ∧ P (rs (g 0)) (Fin.tail g))).card =
    w x * ((univ : Finset (Fin (m + 1) → Fin 2 → Fin 2)).filter (P x)).card := by
  rw [cc]
  simp only [Fin.cons_zero, Fin.tail_cons]
  have key : ∀ r : Fin 2 → Fin 2, ((univ : Finset (Fin (m + 1) → Fin 2 → Fin 2)).filter
      (fun h => rs r = x ∧ P (rs r) h)).card = if rs r = x then ((univ : Finset (Fin (m + 1) → Fin 2 → Fin 2)).filter (P x)).card else 0 := by
    intro r
    split_ifs with hr
    · congr 1
      ext h
      simp [hr]
    · rw [card_eq_zero, filter_eq_empty_iff]
      intro h _
      simp [hr]
  simp only [key, sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul]
  rfl

/-- Counting arrays by their first row sum. -/
lemma card_split {m : ℕ} (Q : ℕ → (Fin (m + 1) → Fin 2 → Fin 2) → Prop) [∀ y, DecidablePred (Q y)] :
    ((univ : Finset (Fin (m + 1) → Fin 2 → Fin 2)).filter (fun h => Q (rs (h 0)) h)).card =
    ∑ v ∈ range 3, ((univ : Finset (Fin (m + 1) → Fin 2 → Fin 2)).filter
      (fun h => rs (h 0) = v ∧ Q v h)).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun h => rs (h 0)) (t := range 3)
    (fun h _ => Finset.mem_range.mpr (rs_lt _))]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  congr 1
  ext h
  simp [mem_filter]
  grind

lemma base : U 0 0 = 1 ∧ U 0 1 = 2 ∧ U 0 2 = 1 ∧ D 0 0 = 1 ∧ D 0 1 = 2 ∧ D 0 2 = 1 := by decide

lemma unimodal_cons {m : ℕ} (x : ℕ) (s : Fin (m + 1) → ℕ) :
    unimodal (Fin.cons x s : Fin (m + 2) → ℕ) ↔ (x ≤ s 0 ∧ unimodal s) ∨ (s 0 < x ∧ noninc s) := by
  constructor
  · rintro ⟨k, hinc, hdec⟩
    by_cases hx : x ≤ s 0
    · left
      refine ⟨hx, ?_⟩
      induction k using Fin.cases with
      | zero =>
        refine ⟨0, fun i j hij hj => ?_, fun i j _ hij => ?_⟩
        · rw [le_antisymm hj (Fin.zero_le _), le_antisymm (hij.trans hj) (Fin.zero_le _)]
        · simpa using hdec i.succ j.succ (Fin.zero_le _) (Fin.succ_le_succ_iff.mpr hij)
      | succ k =>
        refine ⟨k, fun i j hij hj => ?_, fun i j hi hij => ?_⟩
        · simpa using hinc i.succ j.succ (Fin.succ_le_succ_iff.mpr hij) (Fin.succ_le_succ_iff.mpr hj)
        · simpa using hdec i.succ j.succ (Fin.succ_le_succ_iff.mpr hi) (Fin.succ_le_succ_iff.mpr hij)
    · right
      refine ⟨lt_of_not_ge hx, ?_⟩
      induction k using Fin.cases with
      | zero =>
        intro i j hij
        simpa using hdec i.succ j.succ (Fin.zero_le _) (Fin.succ_le_succ_iff.mpr hij)
      | succ k =>
        exfalso
        have := hinc 0 1 (Fin.zero_le _) (by simp [Fin.le_def])
        simp at this
        exact hx this
  · rintro (⟨hx, k, hinc, hdec⟩ | ⟨hx, hn⟩)
    · refine ⟨k.succ, fun i j hij hj => ?_, fun i j hi hij => ?_⟩
      · induction i using Fin.cases with
        | zero =>
          induction j using Fin.cases with
          | zero => exact le_refl _
          | succ j =>
            simpa using hx.trans (hinc 0 j (Fin.zero_le _) (Fin.succ_le_succ_iff.mp hj))
        | succ i =>
          induction j using Fin.cases with
          | zero => exact absurd hij (by simp)
          | succ j =>
            simpa using hinc i j (Fin.succ_le_succ_iff.mp hij) (Fin.succ_le_succ_iff.mp hj)
      · induction i using Fin.cases with
        | zero => exact absurd hi (by simp)
        | succ i =>
          induction j using Fin.cases with
          | zero => exact absurd hij (by simp)
          | succ j =>
            simpa using hdec i j (Fin.succ_le_succ_iff.mp hi) (Fin.succ_le_succ_iff.mp hij)
    · refine ⟨0, fun i j hij hj => ?_, fun i j _ hij => ?_⟩
      · rw [le_antisymm hj (Fin.zero_le _), le_antisymm (hij.trans hj) (Fin.zero_le _)]
      · exact (noninc_cons x s).2 ⟨hx.le, hn⟩ i j hij

lemma U_succ (m x : ℕ) :
    U (m + 1) x = w x * ∑ v ∈ range 3, (if x ≤ v then U m v else D m v) := by
  have e : ((univ : Finset (Fin (m + 2) → Fin 2 → Fin 2)).filter
      (fun g => rs (g 0) = x ∧ unimodal (fun i => rs (g i)))) =
      ((univ : Finset (Fin (m + 2) → Fin 2 → Fin 2)).filter
      (fun g => rs (g 0) = x ∧ (fun y h => (y ≤ rs (h 0) ∧ unimodal (fun i => rs (h i))) ∨
        (rs (h 0) < y ∧ noninc (fun i => rs (h i)))) (rs (g 0)) (Fin.tail g))) := by
    ext g
    simp [mem_filter]
    rw [← Fin.cons_self_tail g, rs_cons, unimodal_cons]
    simp
  unfold U
  rw [e, card_cons x (fun y h => (y ≤ rs (h 0) ∧ unimodal (fun i => rs (h i))) ∨
    (rs (h 0) < y ∧ noninc (fun i => rs (h i))))]
  congr 1
  rw [card_split (fun y h => (x ≤ y ∧ unimodal (fun i => rs (h i))) ∨
    (y < x ∧ noninc (fun i => rs (h i))))]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  split_ifs with hv
  all_goals
    congr 1
    ext h
    simp [mem_filter]
    grind

lemma D_succ (m x : ℕ) :
    D (m + 1) x = w x * ∑ v ∈ range 3, (if v ≤ x then D m v else 0) := by
  have e : ((univ : Finset (Fin (m + 2) → Fin 2 → Fin 2)).filter
      (fun g => rs (g 0) = x ∧ noninc (fun i => rs (g i)))) =
      ((univ : Finset (Fin (m + 2) → Fin 2 → Fin 2)).filter
      (fun g => rs (g 0) = x ∧ (fun y h => rs (h 0) ≤ y ∧ noninc (fun i => rs (h i)))
        (rs (g 0)) (Fin.tail g))) := by
    ext g
    simp [mem_filter]
    rw [← Fin.cons_self_tail g, rs_cons, noninc_cons]
    simp
  unfold D
  rw [e, card_cons x (fun y h => rs (h 0) ≤ y ∧ noninc (fun i => rs (h i)))]
  congr 1
  rw [card_split (fun y h => y ≤ x ∧ noninc (fun i => rs (h i)))]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  split_ifs with hv
  · congr 1
    ext h
    simp [mem_filter]
    grind
  · exact card_eq_zero.mpr (filter_eq_empty_iff.mpr fun h _ => by grind)

lemma steps (m : ℕ) :
    D (m + 1) 0 = D m 0 ∧ D (m + 1) 1 = 2 * (D m 0 + D m 1) ∧
    D (m + 1) 2 = D m 0 + D m 1 + D m 2 ∧ U (m + 1) 0 = U m 0 + U m 1 + U m 2 ∧
    U (m + 1) 1 = 2 * (D m 0 + U m 1 + U m 2) ∧ U (m + 1) 2 = D m 0 + D m 1 + U m 2 := by
  obtain ⟨w0, w1, w2⟩ := w_vals
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [D_succ, U_succ, w0, w1, w2, Finset.sum_range_succ]

/-- The closed forms of the six counts. -/
lemma closed (m : ℕ) :
    (D m 0 : ℚ) = 1 ∧ (D m 1 : ℚ) = 4 * 2 ^ m - 2 ∧ (D m 2 : ℚ) = 4 * 2 ^ m - 3 - m ∧
    2 * (U m 0 : ℚ) = m ^ 2 + 5 * m + 18 + (8 * m - 16) * 2 ^ m ∧
    (U m 1 : ℚ) = 2 * m + 6 + (4 * m - 4) * 2 ^ m ∧ (U m 2 : ℚ) = 4 * 2 ^ m - 3 - m := by
  induction m with
  | zero => norm_num [base]
  | succ m ih =>
    obtain ⟨d0, d1, d2, u0, u1, u2⟩ := ih
    obtain ⟨s0, s1, s2, s3, s4, s5⟩ := steps m
    rw [s0, s1, s2, s3, s4, s5]
    push_cast
    refine ⟨by linear_combination d0, by linear_combination 2 * d0 + 2 * d1,
      by linear_combination d0 + d1 + d2, by linear_combination u0 + 2 * u1 + 2 * u2,
      by linear_combination 2 * d0 + 2 * u1 + 2 * u2, by linear_combination d0 + d1 + u2⟩

lemma a_succ (m : ℕ) : a (m + 1) = U m 0 + U m 1 + U m 2 := by
  have e : ((univ : Finset (Fin (m + 1) → Fin 2 → Fin 2)).filter good) =
      (univ : Finset (Fin (m + 1) → Fin 2 → Fin 2)).filter
        (fun h => (fun (_ : ℕ) h => unimodal (fun i => rs (h i))) (rs (h 0)) h) := by
    ext f
    simp [mem_filter, good]
    exact ⟨fun h => h.1, fun h => ⟨h, unimodal_two _⟩⟩
  unfold a
  rw [e, card_split (fun (_ : ℕ) h => unimodal (fun i => rs (h i))), Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  rfl

/-- The closed form of the entry, for every n >= 1, as an identity of rationals. -/
theorem closed_form (n : ℕ) (hn : 1 ≤ n) :
    (a n : ℚ) = (-2 * (2 ^ (3 + n) - 9) + (5 + 2 ^ (3 + n)) * n + n ^ 2) / 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨_, _, _, u0, u1, u2⟩ := closed m
  rw [a_succ, show 3 + (m + 1) = m + 4 by ring, pow_add]
  push_cast
  linear_combination (u0 + 2 * u1 + 2 * u2) / 2

/-- Barker's g.f. -/
theorem gf : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
    ((1 - X) ^ 3 * (1 - 2 * X) ^ 2) = X * (2 - 3 * X + 2 * X ^ 2) ^ 2 := by
  set A := PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) with hA
  have e1 : A * ((1 - X) ^ 3 * (1 - 2 * X) ^ 2) =
      A - A * X ^ 1 * C 7 + A * X ^ 2 * C 19 - A * X ^ 3 * C 25 + A * X ^ 4 * C 16 -
        A * X ^ 5 * C 4 := by
    simp only [map_ofNat]
    ring
  have e2 : (X * (2 - 3 * X + 2 * X ^ 2) ^ 2 : ℚ⟦X⟧) =
      X ^ 1 * C 4 - X ^ 2 * C 12 + X ^ 3 * C 17 - X ^ 4 * C 12 + X ^ 5 * C 4 := by
    simp only [map_ofNat]
    ring
  rw [e1, e2]
  ext n
  simp only [map_sub, map_add, coeff_mul_C, coeff_mul_X_pow', coeff_X_pow, hA, coeff_mk]
  rcases n with _ | _ | _ | _ | _ | _ | n
  · simp
  · norm_num [closed_form 1 le_rfl]
  · norm_num [closed_form 1 le_rfl, closed_form 2 (by norm_num)]
  · norm_num [closed_form 1 le_rfl, closed_form 2 (by norm_num), closed_form 3 (by norm_num)]
  · norm_num [closed_form 1 le_rfl, closed_form 2 (by norm_num), closed_form 3 (by norm_num), closed_form 4 (by norm_num)]
  · norm_num [closed_form 1 le_rfl, closed_form 2 (by norm_num), closed_form 3 (by norm_num), closed_form 4 (by norm_num), closed_form 5 (by norm_num)]
  · simp
    linear_combination (norm := skip) closed_form (n + 6) (by omega) - 7 * closed_form (n + 5) (by omega) + 19 * closed_form (n + 4) (by omega) - 25 * closed_form (n + 3) (by omega) + 16 * closed_form (n + 2) (by omega) - 4 * closed_form (n + 1) (by omega)
    push_cast
    ring

/-- Barker's conjectures: the g.f. and the closed form. -/
theorem conjecture :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
      ((1 - X) ^ 3 * (1 - 2 * X) ^ 2) = X * (2 - 3 * X + 2 * X ^ 2) ^ 2 ∧
    ∀ n : ℕ, 1 ≤ n → (a n : ℚ) = (-2 * (2 ^ (3 + n) - 9) + (5 + 2 ^ (3 + n)) * n + n ^ 2) / 2 :=
  ⟨gf, closed_form⟩

end OMA.S_oeis_a223711

theorem OMA.solution : type_of% @OMA.S_oeis_a223711.main :=
  OMA.S_oeis_a223711.conjecture
