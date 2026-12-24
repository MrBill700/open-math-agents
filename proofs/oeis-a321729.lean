import OMAStatements.S_oeis_a321729

-- Problem: A321729: Number of integer partitions of n whose Young diagram can be partitioned into vertical sections of the same sizes as the parts of 
-- Upstream: formal-conjectures statements/oeis-a321729.lean:0 (declaration OMA.S_oeis_a321729.main)
-- Credit: @ctm001 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace A321729W

variable {V : Type*} [Fintype V] [DecidableEq V]

def rowS (M : V → V → Bool) (v : V) : ℕ := (Finset.univ.filter (fun j => M v j = true)).card
def colS (M : V → V → Bool) (v : V) : ℕ := (Finset.univ.filter (fun i => M i v = true)).card
def asym (M : V → V → Bool) : ℕ := (Finset.univ.filter (fun p : V × V => M p.1 p.2 ≠ M p.2 p.1)).card
def Symz (M : V → V → Bool) : Prop := ∃ S : V → V → Bool, (∀ i j, S i j = S j i) ∧ ∀ v, rowS S v = rowS M v
def swp (M : V → V → Bool) (l t m : V) : V → V → Bool :=
  fun a b => if a = l then (if b = t then true else if b = m then false else M l b) else M a b
def cpl (M : V → V → Bool) : V → V → Bool := fun a b => !M a b

theorem out_lt (M : V → V → Bool) (v : V) (h : colS M v < rowS M v) :
    ∃ j, M v j = true ∧ M j v = false := by
  by_contra hne
  have hc := Finset.card_le_card (fun j hj => by simp_all :
    Finset.univ.filter (fun j => M v j = true) ⊆ Finset.univ.filter (fun i => M i v = true))
  unfold rowS colS at h
  omega

theorem out_le (M : V → V → Bool) (v i : V)
    (h : colS M v ≤ rowS M v) (h1 : M i v = true) (h2 : M v i = false) :
    ∃ j, M v j = true ∧ M j v = false := by
  by_contra hne
  have hsub : Finset.univ.filter (fun j => M v j = true) ⊂
      Finset.univ.filter (fun i => M i v = true) := by
    refine (Finset.ssubset_iff_of_subset ?_).mpr ⟨i, by simp [h1], by simp [h2]⟩
    intro j hj
    by_contra hj2
    simp_all
  have hc := Finset.card_lt_card hsub
  unfold rowS colS at h
  omega

theorem cnt_upd (f g : V → Bool) (l : V) (b : Bool) (h : ∀ i, i ≠ l → f i = g i)
    (hb : f l = b) :
    (Finset.univ.filter (fun i => f i = true)).card + (if g l = true then 1 else 0)
      = (Finset.univ.filter (fun i => g i = true)).card + (if b = true then 1 else 0) := by
  have e1 := Finset.add_sum_erase Finset.univ (fun i => if f i = true then 1 else 0) (Finset.mem_univ l)
  have e2 := Finset.add_sum_erase Finset.univ (fun i => if g i = true then 1 else 0) (Finset.mem_univ l)
  have e3 : ∑ i ∈ Finset.univ.erase l, (if f i = true then 1 else 0)
      = ∑ i ∈ Finset.univ.erase l, (if g i = true then 1 else 0) :=
    Finset.sum_congr rfl fun i hi => by rw [h i (Finset.ne_of_mem_erase hi)]
  simp only [hb] at e1
  simp only [Finset.card_filter]
  omega

theorem rowS_swp (M : V → V → Bool) (l t m : V)
    (h1 : M l t = false) (h2 : M l m = true) (v : V) :
    rowS (swp M l t m) v = rowS M v := by
  unfold rowS swp
  by_cases hv : v = l
  · subst hv
    have a := cnt_upd (fun j => if j = t then true else if j = m then false else M v j)
      (fun j => if j = m then false else M v j) t true (fun i hi => by simp [hi]) (by simp)
    have b := cnt_upd (fun j => if j = m then false else M v j) (M v) m false
      (fun i hi => by simp [hi]) (by simp)
    simp [h1, h2] at a b ⊢
    omega
  · simp only [if_neg hv]

theorem colS_swp (M : V → V → Bool) (l t m : V)
    (h1 : M l t = false) (h2 : M l m = true) (v : V) :
    colS (swp M l t m) v + (if v = m then 1 else 0) = colS M v + (if v = t then 1 else 0) := by
  have htm : m ≠ t := by
    rintro rfl
    rw [h1] at h2
    exact Bool.false_ne_true h2
  have c := cnt_upd (fun i => swp M l t m i v) (fun i => M i v) l
    (if v = t then true else if v = m then false else M l v) (fun i hi => by simp [swp, hi])
    (by simp [swp])
  unfold colS
  by_cases hvt : v = t
  · subst hvt
    simp [h1, Ne.symm htm] at c ⊢
    omega
  · by_cases hvm : v = m
    · subst hvm
      simp [h2, hvt] at c ⊢
      omega
    · simp [hvt, hvm] at c ⊢
      omega

theorem asym_swp (M : V → V → Bool) (l t m : V)
    (h1 : M l t = false) (h2 : M l m = true) (h3 : M t l = true) (h4 : m = l ∨ M m l = false) :
    asym (swp M l t m) < asym M := by
  have htl : t ≠ l := by
    rintro rfl
    rw [h1] at h3
    exact Bool.false_ne_true h3
  have htm : m ≠ t := by
    rintro rfl
    rw [h1] at h2
    exact Bool.false_ne_true h2
  unfold asym
  apply Finset.card_lt_card
  refine (Finset.ssubset_iff_of_subset ?_).mpr ⟨(t, l), by simp [h1, h3], by simp [swp, htl, h3]⟩
  rintro ⟨a, b⟩ hab
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, swp] at hab ⊢
  grind

theorem rowS_cpl (M : V → V → Bool) (v : V) :
    rowS (cpl M) v + rowS M v = Fintype.card V := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
    (fun j => M v j = true)
  unfold rowS cpl
  simpa [add_comm] using h

theorem colS_cpl (M : V → V → Bool) (v : V) :
    colS (cpl M) v + colS M v = Fintype.card V :=
  rowS_cpl (fun a b => M b a) v

theorem asym_cpl (M : V → V → Bool) : asym (cpl M) = asym M := by
  unfold asym cpl
  congr 1
  apply Finset.filter_congr
  intro p _
  cases M p.1 p.2 <;> cases M p.2 p.1 <;> simp

theorem pointed_step (M : V → V → Bool) (s t l : V)
    (hI : ∀ v, colS M v + (if v = t then 1 else 0) = rowS M v + (if v = s then 1 else 0))
    (hss : M s s = true) (h1 : M t l = true) (h2 : M l t = false) :
    ∃ M' : V → V → Bool, (∀ v, rowS M' v = rowS M v) ∧ asym M' < asym M ∧
      ((∀ v, colS M' v = rowS M' v) ∨
        ∃ m, m ≠ s ∧ (∀ v, colS M' v + (if v = m then 1 else 0)
          = rowS M' v + (if v = s then 1 else 0)) ∧ M' s s = true) := by
  obtain ⟨m, hm1, hm2, hm3⟩ : ∃ m, M l m = true ∧ (m = l ∨ M m l = false) ∧ (l = s → m = s) := by
    by_cases hls : l = s
    · exact ⟨l, by rw [hls]; exact hss, Or.inl rfl, fun _ => hls⟩
    · have hlt : l ≠ t := by
        rintro rfl
        simp_all
      have hle : colS M l ≤ rowS M l := by
        have hv := hI l
        simp only [if_neg hlt, if_neg hls] at hv
        omega
      obtain ⟨m, hm1, hm2⟩ := out_le M l t hle h1 h2
      exact ⟨m, hm1, Or.inr hm2, fun h => absurd h hls⟩
  refine ⟨swp M l t m, rowS_swp M l t m h2 hm1, asym_swp M l t m h2 hm1 h1 hm2, ?_⟩
  have hI' : ∀ v, colS (swp M l t m) v + (if v = m then 1 else 0)
      = rowS (swp M l t m) v + (if v = s then 1 else 0) := by
    intro v
    have hc := colS_swp M l t m h2 hm1 v
    have hr := rowS_swp M l t m h2 hm1 v
    have hv := hI v
    rw [hr]
    omega
  by_cases hms : m = s
  · left
    subst hms
    intro v
    have := hI' v
    omega
  · right
    refine ⟨m, hms, hI', ?_⟩
    have hsl : s ≠ l := fun h => hms (hm3 h.symm)
    simp [swp, hsl, hss]

theorem bal_of_pointed (n : ℕ)
    (hR : ∀ (M : V → V → Bool) (s l : V), asym M < n → (∀ v, colS M v = rowS M v) →
      M s s = true → M s l = true → M l s = false → Symz M)
    (M : V → V → Bool) (hn : asym M < n) (hbal : ∀ v, colS M v = rowS M v) : Symz M := by
  by_cases hsym : ∀ i j, M i j = M j i
  · exact ⟨M, hsym, fun _ => rfl⟩
  · have harc : ∃ i j, M i j = true ∧ M j i = false := by
      by_contra hno
      exact hsym fun i j => by grind
    obtain ⟨i, j, h1, h2⟩ := harc
    by_cases hii : M i i = true
    · exact hR M i j hn hbal hii h1 h2
    · have hii' : M i i = false := by simpa using hii
      have hbalc : ∀ v, colS (cpl M) v = rowS (cpl M) v := by
        intro v
        have e1 := rowS_cpl M v
        have e2 := colS_cpl M v
        have e3 := hbal v
        omega
      obtain ⟨k, hk1, hk2⟩ := out_le (cpl M) i j (hbalc i).le (by simp [cpl, h2])
        (by simp [cpl, h1])
      obtain ⟨S, hS1, hS2⟩ := hR (cpl M) i k (by rw [asym_cpl]; exact hn) hbalc
        (by simp [cpl, hii']) hk1 hk2
      refine ⟨cpl S, fun a b => by simp [cpl, hS1 a b], fun v => ?_⟩
      have e1 := rowS_cpl S v
      have e2 := rowS_cpl M v
      have e3 := hS2 v
      omega

theorem main_ind (n : ℕ) :
    (∀ (M : V → V → Bool) (s t l : V), asym M < n →
      (∀ v, colS M v + (if v = t then 1 else 0) = rowS M v + (if v = s then 1 else 0)) →
      M s s = true → M t l = true → M l t = false → Symz M) ∧
    (∀ (M : V → V → Bool), asym M < n → (∀ v, colS M v = rowS M v) → Symz M) := by
  induction n with
  | zero =>
    exact ⟨fun _ _ _ _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ n ih =>
    have hR : ∀ (M : V → V → Bool) (s t l : V), asym M < n + 1 →
        (∀ v, colS M v + (if v = t then 1 else 0) = rowS M v + (if v = s then 1 else 0)) →
        M s s = true → M t l = true → M l t = false → Symz M := by
      intro M s t l hn hI hss h1 h2
      obtain ⟨M', hrow, hlt, hcase⟩ := pointed_step M s t l hI hss h1 h2
      have hn' : asym M' < n := by omega
      obtain ⟨S, hS1, hS2⟩ : Symz M' := by
        rcases hcase with hbal | ⟨m, hms, hI', hss'⟩
        · exact ih.2 M' hn' hbal
        · have hlt' : colS M' m < rowS M' m := by
            have hv := hI' m
            simp only [if_true, if_neg hms] at hv
            omega
          obtain ⟨l', hl1, hl2⟩ := out_lt M' m hlt'
          exact ih.1 M' s m l' hn' hI' hss' hl1 hl2
      exact ⟨S, hS1, fun v => (hS2 v).trans (hrow v)⟩
    refine ⟨hR, fun M hn hbal => bal_of_pointed (n + 1) ?_ M hn hbal⟩
    intro M s l hn hbal hss h1 h2
    exact hR M s s l hn (fun v => by rw [hbal v]) hss h1 h2

theorem core (M : V → V → Bool) (hbal : ∀ v, colS M v = rowS M v) : Symz M :=
  (main_ind (asym M + 1)).2 M (Nat.lt_succ_self _) hbal

end A321729W

theorem vs_iff {n : ℕ} (p : Nat.Partition n) :
    OMA.S_oeis_a321729.VertSplit p ↔ OMA.S_oeis_a321729.HalfLoopGraphical p := by
  constructor
  · rintro ⟨k, y, hL, M, hrow, hcol⟩
    obtain ⟨S, hS1, hS2⟩ := A321729W.core M (fun v => (hcol v).trans (hrow v).symm)
    exact ⟨k, y, hL, S, hS1, fun i => (hS2 i).trans (hrow i)⟩
  · rintro ⟨k, y, hL, M, hsym, hrow⟩
    refine ⟨k, y, hL, M, hrow, fun j => ?_⟩
    rw [← hrow j]
    congr 1
    apply Finset.filter_congr
    intro i _
    rw [hsym i j]

theorem OMA.solution : type_of% @OMA.S_oeis_a321729.main := by
  intro n
  classical
  unfold OMA.S_oeis_a321729.a OMA.S_oeis_a321729.h
  exact congrArg Finset.card (Finset.filter_congr (fun p _ => vs_iff p))
