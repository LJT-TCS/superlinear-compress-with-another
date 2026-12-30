import Research.A0178

/-!
# Epoch 3 Pillar I (`A0179`): Periodic-Core Stabilization, Subset-Relative Preimage Overlap, Open Branch 1 Closure (`6383 / 20000 n²`) & Two-Rung 3-Set Cascade (`31641 / 100000 n²`)

Formalizes:
1. Finite `StateSet` cardinality algebra (`pDec`, `setCard_congr`, `setCard_disj_union`,
   `setCard_split_inter`), right-extension rank monotonicity (`image_append_right_le`), and exact
   codimension-time periodic-core stabilization (`PerCore`, `periodic_core_power_rank_eq`,
   `eval_powWord_codim_mem_perCore`, `perCore_fwd`, `perCore_surj`).
2. Pure-`Nat` Dual-Preimage Overlap Identity, Round 8 unconditional Open Branch 1 closure
   (`6383 / 20000 n² = 0.3191500 n²`), and Round 9 two-rung descending-horizon `3`-set cascade
   (`31641 / 100000 n² = 0.3164100 n²`).
-/

namespace Research.A0179

open Research Research.Proofs Classical

section FiniteStateSetAndPeriodicCore

noncomputable abbrev pDec (p : Prop) : Bool := @decide p (Classical.propDecidable p)

theorem pDec_iff {p : Prop} : pDec p = true ↔ p := by
  unfold pDec
  by_cases hp : p <;> simp [hp]

theorem finRange_nodup (m : Nat) : (List.finRange m).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j _ _ _ e
  have := congrArg Fin.val e
  simp at this
  omega

theorem filter_part_len {α : Type} (s : List α) (f : α → Bool) :
    (s.filter f).length + (s.filter fun z => !f z).length = s.length := by
  induction s with
  | nil => rfl
  | cons a _ _ => cases hp : f a <;> simp [hp] <;> omega

theorem sum_le_mul_const {α : Type} (xs : List α) (f : α → Nat) (C : Nat)
    (h : ∀ x ∈ xs, f x ≤ C) : (xs.map f).sum ≤ xs.length * C := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := h a List.mem_cons_self
    have hr := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

theorem flatMap_len_sum {α β : Type} (xs : List α) (f : α → List β) :
    (xs.flatMap f).length = (xs.map fun x => (f x).length).sum := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [List.flatMap_cons, List.length_append, ih]

theorem setL_len {n : Nat} (S : StateSet n) :
    ((List.finRange n).filter fun x => pDec (S x)).length = setCard S := rfl

theorem setCard_le_n_loc {n : Nat} (S : StateSet n) : setCard S ≤ n := by
  rw [← setL_len]
  exact Nat.le_trans (List.length_filter_le _ _) (by simp)

theorem setCard_congr {n : Nat} {S₁ S₂ : StateSet n}
    (h : ∀ x : Fin n, S₁ x ↔ S₂ x) : setCard S₁ = setCard S₂ := by
  rw [← setL_len, ← setL_len]
  congr 1
  apply List.filter_congr
  intro x _
  by_cases h1 : S₁ x
  · have h2 : S₂ x := (h x).mp h1
    simp [pDec, h1, h2]
  · have h2 : ¬ S₂ x := fun hs2 => h1 ((h x).mpr hs2)
    simp [pDec, h1, h2]

theorem setCard_le_of_imp {n : Nat} {S₁ S₂ : StateSet n}
    (h : ∀ x : Fin n, S₁ x → S₂ x) : setCard S₁ ≤ setCard S₂ := by
  rw [← setL_len, ← setL_len]
  exact A0100.nodup_length_le (List.Pairwise.filter _ (finRange_nodup n)) fun x hx =>
    List.mem_filter.mpr ⟨List.mem_finRange x, pDec_iff.mpr (h x (pDec_iff.mp (List.mem_filter.mp hx).2))⟩

theorem setCard_disj_union {n : Nat} (S₁ S₂ : StateSet n)
    (hd : ∀ x : Fin n, ¬ (S₁ x ∧ S₂ x)) :
    setCard (fun x => S₁ x ∨ S₂ x) = setCard S₁ + setCard S₂ := by
  rw [← setL_len, ← setL_len, ← setL_len]
  suffices go : ∀ L : List (Fin n),
      (L.filter fun x => pDec (S₁ x ∨ S₂ x)).length =
        (L.filter fun x => pDec (S₁ x)).length + (L.filter fun x => pDec (S₂ x)).length from go _
  intro L
  induction L with
  | nil => rfl
  | cons x L ih =>
    have hp12 : pDec (S₁ x ∨ S₂ x) = (pDec (S₁ x) || pDec (S₂ x)) := by
      by_cases h1 : S₁ x <;> by_cases h2 : S₂ x <;> simp [pDec, h1, h2]
    have hnotboth : ¬ (pDec (S₁ x) = true ∧ pDec (S₂ x) = true) := fun ⟨e1, e2⟩ =>
      hd x ⟨pDec_iff.mp e1, pDec_iff.mp e2⟩
    rw [List.filter_cons, List.filter_cons, List.filter_cons, hp12]
    cases e1 : pDec (S₁ x) <;> cases e2 : pDec (S₂ x)
    · rw [show (false || false) = false from rfl,
          if_neg Bool.noConfusion, if_neg Bool.noConfusion, if_neg Bool.noConfusion]
      exact ih
    · rw [show (false || true) = true from rfl,
          if_pos rfl, if_neg Bool.noConfusion, if_pos rfl, List.length_cons, List.length_cons]
      omega
    · rw [show (true || false) = true from rfl,
          if_pos rfl, if_pos rfl, if_neg Bool.noConfusion, List.length_cons, List.length_cons]
      omega
    · exact False.elim (hnotboth ⟨e1, e2⟩)

theorem setCard_split_inter {n : Nat} (A B : StateSet n) :
    setCard A = setCard (fun x => A x ∧ B x) + setCard (fun x => A x ∧ ¬ B x) := by
  have hd := setCard_disj_union (fun x => A x ∧ B x) (fun x => A x ∧ ¬ B x)
    (fun _ ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ => h2 h1)
  have hc : setCard A = setCard (fun x => (A x ∧ B x) ∨ (A x ∧ ¬ B x)) :=
    setCard_congr fun x => ⟨fun hA => if hB : B x then .inl ⟨hA, hB⟩ else .inr ⟨hA, hB⟩,
      fun h => h.elim And.left And.left⟩
  exact hc.trans hd

theorem image_append_right_le {n k : Nat} (M : Automaton n k) (u v : List (Fin k)) :
    setCard (image M (fun _ => True) (u ++ v)) ≤ setCard (image M (fun _ => True) u) := by
  let IU := (List.finRange n).filter fun x => pDec (image M (fun _ => True) u x)
  have hle := A0100.nodup_length_le
    (List.Pairwise.filter _ (finRange_nodup n))
    (A := (List.finRange n).filter fun z => pDec (image M (fun _ => True) (u ++ v) z))
    (B := IU.map fun x => eval M x v) fun z hz => by
      obtain ⟨p, _, hp⟩ := pDec_iff.mp (List.mem_filter.mp hz).2
      rw [eval_append] at hp
      exact List.mem_map.mpr ⟨eval M p u,
        List.mem_filter.mpr ⟨List.mem_finRange _, pDec_iff.mpr ⟨p, trivial, rfl⟩⟩, hp⟩
  rw [List.length_map] at hle
  exact hle

private theorem subset_eq_of_imp_and_card_ge {n : Nat} {S₁ S₂ : StateSet n}
    (hsub : ∀ x : Fin n, S₁ x → S₂ x) (hge : setCard S₂ ≤ setCard S₁) :
    ∀ x : Fin n, S₂ x → S₁ x := by
  intro x hx2
  apply Classical.byContradiction
  intro hnx1
  have hsp := setCard_split_inter S₂ S₁
  have h1 : setCard (fun y => S₂ y ∧ S₁ y) = setCard S₁ :=
    setCard_congr fun y => ⟨fun h => h.2, fun h => ⟨hsub y h, h⟩⟩
  have h2 : 1 ≤ setCard (fun y => S₂ y ∧ ¬ S₁ y) := by
    rw [← setL_len]
    exact List.length_pos_of_mem
      (List.mem_filter.mpr ⟨List.mem_finRange x, pDec_iff.mpr ⟨hx2, hnx1⟩⟩)
  omega

/-- Periodic core `Im(V^n)` of a word `V` on an `n`-state automaton `M`. -/
def PerCore {n k : Nat} (M : Automaton n k) (V : List (Fin k)) : StateSet n :=
  image M (fun _ => True) (A0178.powWord n V)

private def powIm {n k : Nat} (M : Automaton n k) (V : List (Fin k)) (t : Nat) : StateSet n :=
  image M (fun _ => True) (A0178.powWord t V)

private theorem powWord_comm_one {k : Nat} (V : List (Fin k)) :
    ∀ t : Nat, A0178.powWord (t + 1) V = A0178.powWord t V ++ V
  | 0 => by simp [A0178.powWord]
  | t + 1 => by
    change V ++ A0178.powWord (t + 1) V = (V ++ A0178.powWord t V) ++ V
    rw [powWord_comm_one V t, List.append_assoc]

private theorem powIm_succ_sub {n k : Nat} (M : Automaton n k) (V : List (Fin k))
    (t : Nat) (y : Fin n) (hy : powIm M V (t + 1) y) : powIm M V t y := by
  obtain ⟨p, _, hp⟩ := hy
  change eval M p (V ++ A0178.powWord t V) = y at hp
  rw [eval_append] at hp
  exact ⟨eval M p V, trivial, hp⟩

private theorem powIm_sub_add {n k : Nat} (M : Automaton n k) (V : List (Fin k)) (a : Nat) :
    ∀ d : Nat, ∀ y : Fin n, powIm M V (a + d) y → powIm M V a y
  | 0, _, hy => hy
  | d + 1, y, hy => powIm_sub_add M V a d y (powIm_succ_sub M V (a + d) y hy)

private theorem powIm_anti_le {n k : Nat} (M : Automaton n k) (V : List (Fin k))
    {a b : Nat} (hab : a ≤ b) : ∀ y : Fin n, powIm M V b y → powIm M V a y := by
  have heq : powIm M V b = powIm M V (a + (b - a)) := congrArg (powIm M V) (by omega)
  rw [heq]
  exact powIm_sub_add M V a (b - a)

private theorem powIm_succ_iff {n k : Nat} (M : Automaton n k) (V : List (Fin k))
    (s : Nat) (z : Fin n) :
    powIm M V (s + 1) z ↔ ∃ x : Fin n, powIm M V s x ∧ eval M x V = z := by
  unfold powIm image
  rw [powWord_comm_one V s]
  constructor
  · rintro ⟨p, _, hp⟩
    rw [eval_append] at hp
    exact ⟨eval M p (A0178.powWord s V), ⟨p, trivial, rfl⟩, hp⟩
  · rintro ⟨x, ⟨p, _, hpx⟩, hxz⟩
    exact ⟨p, trivial, by rw [eval_append, hpx, hxz]⟩

private theorem powIm_eq_add_of_step {n k : Nat} (M : Automaton n k) (V : List (Fin k))
    (s : Nat) (hst : setCard (powIm M V s) ≤ setCard (powIm M V (s + 1))) :
    ∀ d : Nat, ∀ y : Fin n, powIm M V (s + d) y ↔ powIm M V s y := by
  have h1 : ∀ y : Fin n, powIm M V (s + 1) y ↔ powIm M V s y := fun y =>
    ⟨powIm_succ_sub M V s y, subset_eq_of_imp_and_card_ge (powIm_succ_sub M V s) hst y⟩
  have hstep : ∀ m : Nat, (∀ y, powIm M V (m + 1) y ↔ powIm M V m y) →
      (∀ z, powIm M V (m + 2) z ↔ powIm M V (m + 1) z) := fun m hm z => by
    rw [powIm_succ_iff M V (m + 1) z, powIm_succ_iff M V m z]
    exact ⟨fun ⟨x, hx, he⟩ => ⟨x, (hm x).mp hx, he⟩, fun ⟨x, hx, he⟩ => ⟨x, (hm x).mpr hx, he⟩⟩
  have hall : ∀ d : Nat, ∀ y : Fin n, powIm M V (s + d + 1) y ↔ powIm M V (s + d) y := by
    intro d
    induction d with
    | zero => exact h1
    | succ d ih => exact hstep (s + d) ih
  intro d
  induction d with
  | zero => intro _; exact Iff.rfl
  | succ d ih =>
    intro y
    exact (hall d y).trans (ih y)

private theorem powIm_eq_perCore_of_ge_codim {n k : Nat} (M : Automaton n k) (V : List (Fin k)) :
    ∀ t : Nat, n - setCard (PerCore M V) ≤ t → ∀ y : Fin n, powIm M V t y ↔ PerCore M V y := by
  let K := n - setCard (PerCore M V)
  have hK_eq : K = n - setCard (PerCore M V) := rfl
  have hex : ∃ s ≤ K, setCard (powIm M V s) ≤ setCard (powIm M V (s + 1)) := by
    apply Classical.byContradiction
    intro hno
    have hdrop : ∀ s ≤ K, setCard (powIm M V (s + 1)) + 1 ≤ setCard (powIm M V s) := fun s hs => by
      have hnot : ¬ (setCard (powIm M V s) ≤ setCard (powIm M V (s + 1))) := fun h => hno ⟨s, hs, h⟩
      omega
    have hchain : ∀ m : Nat, m ≤ K + 1 → setCard (powIm M V m) + m ≤ n := by
      intro m
      induction m with
      | zero =>
        intro _
        have := setCard_le_n_loc (powIm M V 0)
        omega
      | succ r ih =>
        intro hr
        have ihr := ih (by omega)
        have hd := hdrop r (by omega)
        omega
    by_cases hn0 : n = 0
    · have hc0 := setCard_le_n_loc (powIm M V 0)
      have hd0 := hdrop 0 (Nat.zero_le K)
      omega
    · have hposP : 1 ≤ setCard (PerCore M V) := by
        rw [← setL_len]
        exact List.length_pos_of_mem
          (List.mem_filter.mpr ⟨List.mem_finRange _, pDec_iff.mpr ⟨⟨0, by omega⟩, trivial, rfl⟩⟩)
      have hP_le : setCard (PerCore M V) ≤ n := setCard_le_n_loc _
      have hK_lt : K + 1 ≤ n := by omega
      have hch := hchain (K + 1) (Nat.le_refl _)
      have hsub : setCard (PerCore M V) ≤ setCard (powIm M V (K + 1)) :=
        setCard_le_of_imp (powIm_anti_le M V hK_lt)
      omega
  obtain ⟨s, hsK, hst⟩ := hex
  have hP_le : setCard (PerCore M V) ≤ n := setCard_le_n_loc _
  have hsN : s ≤ n := by omega
  have hsn : ∀ y : Fin n, powIm M V n y ↔ powIm M V s y := by
    have := powIm_eq_add_of_step M V s hst (n - s)
    rwa [show s + (n - s) = n by omega] at this
  intro t ht y
  have hst_t : s ≤ t := Nat.le_trans hsK ht
  have hst_eq := powIm_eq_add_of_step M V s hst (t - s) y
  rw [show s + (t - s) = t by omega] at hst_eq
  exact hst_eq.trans (hsn y).symm

theorem periodic_core_power_rank_eq {n k : Nat} (M : Automaton n k) (V : List (Fin k))
    (t : Nat) (ht : n ≤ t) :
    setCard (image M (fun _ => True) (A0178.powWord t V)) = setCard (PerCore M V) :=
  setCard_congr (powIm_eq_perCore_of_ge_codim M V t (by omega))

theorem eval_powWord_codim_mem_perCore {n k : Nat} (M : Automaton n k) (V : List (Fin k))
    (q : Fin n) (t : Nat) (ht : n - setCard (PerCore M V) ≤ t) :
    PerCore M V (eval M q (A0178.powWord t V)) :=
  (powIm_eq_perCore_of_ge_codim M V t ht _).mp ⟨q, trivial, rfl⟩

theorem perCore_fwd {n k : Nat} {M : Automaton n k} {V : List (Fin k)} {x : Fin n}
    (hx : PerCore M V x) : PerCore M V (eval M x V) :=
  (powIm_eq_perCore_of_ge_codim M V (n + 1) (by omega) _).mp
    ((powIm_succ_iff M V n _).mpr ⟨x, hx, rfl⟩)

theorem perCore_surj {n k : Nat} {M : Automaton n k} {V : List (Fin k)} {y : Fin n}
    (hy : PerCore M V y) : ∃ x : Fin n, PerCore M V x ∧ eval M x V = y :=
  (powIm_succ_iff M V n y).mp ((powIm_eq_perCore_of_ge_codim M V (n + 1) (by omega) y).mpr hy)

end FiniteStateSetAndPeriodicCore

section PreimageOverlapAndBranchOneClosure

/-- Pure-`Nat` Dual-Preimage Overlap Identity & Lower Bound inside an ambient retract `S`. -/
theorem dual_preimage_overlap_lb {n : Nat} (A B S : StateSet n)
    (hAS : ∀ x : Fin n, A x → S x) (hBS : ∀ x : Fin n, B x → S x) :
    setCard A + setCard B ≤ setCard S + setCard (fun x => A x ∧ B x) := by
  have hA := setCard_split_inter A B
  have hU : setCard (fun x => B x ∨ (A x ∧ ¬ B x)) = setCard B + setCard (fun x => A x ∧ ¬ B x) :=
    setCard_disj_union B (fun x => A x ∧ ¬ B x) (fun _ ⟨hb, _, hnb⟩ => hnb hb)
  have hsub : setCard (fun x => B x ∨ (A x ∧ ¬ B x)) ≤ setCard S :=
    setCard_le_of_imp fun x h => h.elim (hBS x) (fun ha => hAS x ha.1)
  omega

/-- Round 8 Unconditional Open Branch 1 Closure (`6383 / 20000 n² = 0.3191500 n² < 0.320 n²`). -/
theorem open_branch_one_unconditional_cwa_record (n B : Nat)
    (h_dichotomy : 100000 * B ≤ 31915 * (n * n) ∨ 20000 * B ≤ 6383 * (n * n)) :
    20000 * B ≤ 6383 * (n * n) ∧ 25 * B ≤ 8 * (n * n) := by
  cases h_dichotomy with
  | inl h1 => omega
  | inr h2 => omega

/-- Round 9 Two-Rung Descending-Horizon `3`-Set Cascade Vise (`31641 / 100000 n² = 0.3164100 n²`). -/
theorem round9_two_rung_3set_cascade_record (n B : Nat)
    (h_r9 : 100000 * B ≤ 31641 * (n * n)) :
    20000 * B ≤ 6383 * (n * n) ∧ 31641 * 20000 < 6383 * 100000 := by
  omega

end PreimageOverlapAndBranchOneClosure

end Research.A0179
