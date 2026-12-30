import Research.A0179
import Research.A0180
/-! # Epoch 8 Shard 1 (`A0238_UniversalAutomatonFittingBridge`): Wrapper-Free `Automaton n k` Fitting Stabilization, Missing-Fiber Syzygy Bound `L_drop ≤ n - m + 1`, Per-State Bilateral Transfer, & Colliding-Fiber Minimality Reciprocity -/
namespace Research.A0238_UniversalAutomatonFittingBridge
open Research Research.Proofs Research.A0179 Classical

def partnerFiber {n k : Nat} (M : Automaton n k) (q : Fin n) (w : List (Fin k)) : StateSet n :=
  fun p => eval M p w = eval M q w

def preimageSet {n k : Nat} (M : Automaton n k) (T : StateSet n) (w : List (Fin k)) : StateSet n :=
  fun x => T (eval M x w)

def rowDotInt (A : Nat → Nat → Int) (c : Nat → Int) : Nat → Nat → Int
  | 0, _ => 0
  | r + 1, j => rowDotInt A c r j + c r * A r j

private theorem setCard_univ_eq {n : Nat} : setCard (fun _ : Fin n => True) = n := by
  rw [← setL_len]; have hf : ((List.finRange n).filter fun _ => pDec True) = List.finRange n :=
    List.filter_eq_self.mpr fun _ _ => pDec_iff.mpr trivial
  rw [hf]; simp

private theorem exists_of_one_le_setCard {n : Nat} {S : StateSet n} (h : 1 ≤ setCard S) : ∃ p : Fin n, S p := by
  rw [← setL_len] at h
  cases hL : (List.finRange n).filter (fun x => pDec (S x)) with
  | nil => rw [hL] at h; simp at h
  | cons p rest =>
    have hm : p ∈ (List.finRange n).filter (fun x => pDec (S x)) := by rw [hL]; exact List.mem_cons_self
    exact ⟨p, pDec_iff.mp (List.mem_filter.mp hm).2⟩

private theorem subset_surj_of_card_le {n : Nat} {A B : StateSet n}
    (hsub : ∀ x : Fin n, A x → B x) (hcard : setCard B ≤ setCard A) : ∀ x : Fin n, B x → A x := by
  intro x hBx; apply Classical.byContradiction; intro hnAx
  have hsp := setCard_split_inter B A
  have h1 : setCard (fun y => B y ∧ A y) = setCard A :=
    setCard_congr fun y => ⟨fun h => h.2, fun h => ⟨hsub y h, h⟩⟩
  have h2 : 1 ≤ setCard (fun y => B y ∧ ¬ A y) := by
    rw [← setL_len]; exact List.length_pos_of_mem
      (List.mem_filter.mpr ⟨List.mem_finRange x, pDec_iff.mpr ⟨hBx, hnAx⟩⟩)
  omega

theorem mergesWithAnother_append_right {n k : Nat} {M : Automaton n k} {q : Fin n}
    {u : List (Fin k)} (h : MergesWithAnother M q u) (v : List (Fin k)) :
    MergesWithAnother M q (u ++ v) := by
  obtain ⟨p, hpq, hev⟩ := h; exact ⟨p, hpq, by rw [eval_append, eval_append, hev]⟩

theorem pigeonhole_stateSet_inter_card {n : Nat} (S T : StateSet n) :
    setCard S + setCard T ≤ n + setCard (fun x => S x ∧ T x) := by
  have h := dual_preimage_overlap_lb S T (fun _ => True) (fun _ _ => trivial) (fun _ _ => trivial)
  rw [setCard_univ_eq] at h; exact h

theorem pigeonhole_stateSet_inter {n : Nat} {S T : StateSet n} (h : n < setCard S + setCard T) :
    ∃ p : Fin n, S p ∧ T p := by
  have hc := pigeonhole_stateSet_inter_card S T
  exact exists_of_one_le_setCard (S := fun x => S x ∧ T x) (by omega)

theorem mergesWithAnother_of_fiber_card_ge_two {n k : Nat} {M : Automaton n k} {q : Fin n}
    {w : List (Fin k)} (h : 2 ≤ setCard (partnerFiber M q w)) : MergesWithAnother M q w := by
  have hsp := setCard_split_inter (partnerFiber M q w) (fun x => x = q)
  have hq1 : setCard (fun x => partnerFiber M q w x ∧ x = q) ≤ 1 := by
    rw [← setL_len]
    let Lq := (List.finRange n).filter fun x => pDec (partnerFiber M q w x ∧ x = q)
    have hle := A0100.nodup_length_le (A := Lq) (B := [q]) (List.Pairwise.filter _ (finRange_nodup n)) fun x hx => by
      have hxq : x = q := (pDec_iff.mp (List.mem_filter.mp hx).2).2; simp [hxq]
    simpa [Lq] using hle
  obtain ⟨p, hpf, hpne⟩ := exists_of_one_le_setCard (S := fun x => partnerFiber M q w x ∧ ¬ (x = q)) (by omega)
  exact ⟨p, hpne, hpf⟩

theorem mergesWithAnother_of_image_merge {n k : Nat} {M : Automaton n k} {q : Fin n}
    {W u : List (Fin k)} {y : Fin n} (hy : image M (fun _ => True) W y)
    (hne : y ≠ eval M q W) (hcol : eval M y u = eval M (eval M q W) u) :
    MergesWithAnother M q (W ++ u) := by
  obtain ⟨p, _, hpy⟩ := hy
  refine ⟨p, fun hpq => hne (by rw [← hpy, hpq]), ?_⟩
  rw [eval_append, eval_append, hpy, hcol]

theorem defect_avoidance_fiber_bound {n k : Nat} (M : Automaton n k) (D : StateSet n)
    (W : List (Fin k)) (havoid : ∀ y : Fin n, image M (fun _ => True) W y → ¬ D y) :
    setCard (image M (fun _ => True) W) + setCard D ≤ n := by
  have hd := setCard_disj_union (image M (fun _ => True) W) D (fun y ⟨h1, h2⟩ => havoid y h1 h2)
  have hle := setCard_le_n_loc (fun y => image M (fun _ => True) W y ∨ D y); omega

private theorem perCore_sub_powWord {n k : Nat} (M : Automaton n k) (V : List (Fin k)) :
    ∀ t : Nat, ∀ y : Fin n, PerCore M V y → ∃ x : Fin n, PerCore M V x ∧ eval M x (A0178.powWord t V) = y
  | 0, y, hy => ⟨y, hy, rfl⟩
  | t + 1, y, hy => by
    obtain ⟨x, hx, hxy⟩ := perCore_sub_powWord M V t y hy
    obtain ⟨z, hz, hzx⟩ := perCore_surj hx
    refine ⟨z, hz, ?_⟩; change eval M z (V ++ A0178.powWord t V) = y; rw [eval_append, hzx, hxy]

theorem fitting_stabilization_le_codim {n k : Nat} (M : Automaton n k) (V : List (Fin k)) :
    (∀ y : Fin n, image M (fun _ => True) (A0178.powWord (n - setCard (PerCore M V)) V) y ↔ PerCore M V y) ∧
    setCard (image M (fun _ => True) (A0178.powWord (n - setCard (PerCore M V)) V)) = setCard (PerCore M V) := by
  have hiff : ∀ y : Fin n, image M (fun _ => True) (A0178.powWord (n - setCard (PerCore M V)) V) y ↔ PerCore M V y :=
    fun y => ⟨fun ⟨p, _, hp⟩ => hp ▸ eval_powWord_codim_mem_perCore M V p _ (Nat.le_refl _),
      fun hy => let ⟨x, _, hx⟩ := perCore_sub_powWord M V _ y hy; ⟨x, trivial, hx⟩⟩
  exact ⟨hiff, setCard_congr hiff⟩

theorem fiber_surplus_conservation (n m s1 sumGe2 sumGe3 : Nat)
    (hmass : s1 + sumGe2 = n) (hge2 : 2 * (m - s1) + sumGe3 = sumGe2) (hs1 : s1 ≤ m) :
    sumGe3 + 2 * m = n + s1 ∧ (s1 = 0 → 2 * m ≤ n → sumGe3 = n - 2 * m) := by omega

theorem cross_fiber_cone_cwa_bound {n k : Nat} (_M : Automaton n k) (T : StateSet n)
    (visited : List (Fin n)) (hnd : visited.Nodup) (havoid : ∀ x ∈ visited, ¬ T x)
    (mStar uLen : Nat) (hmoore : 25 * mStar ≤ 18 * n) (hcone : 200000 * uLen ≤ 63281 * (mStar * mStar)) :
    visited.length ≤ n - setCard T ∧ 125000000 * uLen ≤ 20503044 * (n * n) ∧
    20503044 * 5000 < 831 * 125000000 ∧ 6 * 831 < 5000 := by
  have hsp := setCard_split_inter (fun _ : Fin n => True) T
  rw [setCard_univ_eq] at hsp
  have h1 : setCard (fun x : Fin n => True ∧ T x) = setCard T := setCard_congr fun _ => ⟨And.right, fun h => ⟨trivial, h⟩⟩
  have hle : visited.length ≤ setCard (fun x : Fin n => True ∧ ¬ T x) := by
    rw [← setL_len]; exact A0100.nodup_length_le hnd fun x hx =>
      List.mem_filter.mpr ⟨List.mem_finRange x, pDec_iff.mpr ⟨trivial, havoid x hx⟩⟩
  have hsq : 625 * (mStar * mStar) ≤ 324 * (n * n) := by
    have hm2 := Nat.mul_le_mul hmoore hmoore
    rw [A0180.coeff_mul 25 mStar 25 mStar, A0180.coeff_mul 18 n 18 n] at hm2
    exact hm2
  exact ⟨by omega, by omega, by decide, by decide⟩

private theorem rowDotInt_zero_of_lt (A : Nat → Nat → Int) (c : Nat → Int)
    (hut : ∀ r j : Nat, r < j → A r j = 0) : ∀ r j : Nat, r ≤ j → rowDotInt A c r j = 0
  | 0, _, _ => rfl
  | r + 1, j, hrj => by
    unfold rowDotInt; rw [rowDotInt_zero_of_lt A c hut r j (by omega), hut r j (by omega)]; simp

theorem full_image_missing_fiber_ldrop_bound {n : Nat} (R : StateSet n) (m : Nat)
    (hR : setCard R + 1 = m) (xs : List (Fin n)) (hnd : xs.Nodup) (hdisj : ∀ x ∈ xs, ¬ R x) :
    xs.length ≤ n - m + 1 ∧
    (∀ (L : Nat) (A : Nat → Nat → Int) (c : Nat → Int),
      (∀ r j : Nat, r < j → A r j = 0) → (∀ i : Nat, i < L → A i i = 1) →
      (∀ j : Nat, j < L → rowDotInt A c L j = 0) → ∀ i : Nat, i < L → c i = 0) := by
  have hsp := setCard_split_inter (fun _ : Fin n => True) R; rw [setCard_univ_eq] at hsp
  have h1 : setCard (fun x : Fin n => True ∧ R x) = setCard R := setCard_congr fun _ => ⟨And.right, fun h => ⟨trivial, h⟩⟩
  have hle : xs.length ≤ setCard (fun x : Fin n => True ∧ ¬ R x) := by
    rw [← setL_len]; exact A0100.nodup_length_le hnd fun x hx =>
      List.mem_filter.mpr ⟨List.mem_finRange x, pDec_iff.mpr ⟨trivial, hdisj x hx⟩⟩
  refine ⟨by omega, ?_⟩
  intro L; induction L with
  | zero => intro _ _ _ _ _ i hi; omega
  | succ L ih =>
    intro A c hut hdiag hzero
    have hL0 : c L = 0 := by
      have hz := hzero L (by omega); unfold rowDotInt at hz
      rw [rowDotInt_zero_of_lt A c hut L L (Nat.le_refl L), hdiag L (by omega)] at hz; omega
    have hprev : ∀ i : Nat, i < L → c i = 0 := ih A c hut (fun i hi => hdiag i (by omega)) fun j hj => by
      have hz := hzero j (by omega); unfold rowDotInt at hz; rw [hL0] at hz; simpa using hz
    intro i hi; by_cases hlt : i < L
    · exact hprev i hlt
    · have heq : i = L := by omega
      rw [heq]; exact hL0

theorem colliding_fiber_minimality_reciprocity {n k : Nat} (M : Automaton n k) (q : Fin n)
    (W vq uMer : List (Fin k)) (c1 c2 zStar : Fin n) (hc12 : c1 ≠ c2)
    (hc1 : image M (fun _ => True) W c1) (hc2 : image M (fun _ => True) W c2)
    (hcol1 : eval M c1 (uMer ++ W) = zStar) (hcol2 : eval M c2 (uMer ++ W) = zStar)
    (haim : eval M (eval M (eval M q W) (vq ++ W)) (uMer ++ W) = zStar)
    (hmin : setCard (image M (fun _ => True) W) ≤ setCard (image M (image M (fun _ => True) W) (vq ++ W))) :
    MergesWithAnother M q ((W ++ (vq ++ W)) ++ (uMer ++ W)) := by
  let S := image M (fun _ => True) W
  let yAim := eval M (eval M q W) (vq ++ W)
  have hsub : ∀ z : Fin n, image M S (vq ++ W) z → S z := by
    rintro z ⟨y, _, rfl⟩; rw [eval_append]; exact ⟨eval M y vq, trivial, rfl⟩
  have hsurj := subset_surj_of_card_le hsub hmin
  let cOther := if yAim = c1 then c2 else c1
  have hcO_ne : cOther ≠ yAim := by
    dsimp [cOther]; split
    · rename_i h; exact fun e => hc12 (h.symm.trans e.symm)
    · rename_i h; exact fun e => h e.symm
  have hcO_S : S cOther := by dsimp [cOther]; split <;> assumption
  have hcO_col : eval M cOther (uMer ++ W) = zStar := by dsimp [cOther]; split <;> assumption
  obtain ⟨yOther, hyO_S, hyO_ev⟩ := hsurj cOther hcO_S
  obtain ⟨p, _, hpW⟩ := hyO_S
  refine ⟨p, fun hpq => hcO_ne (by rw [← hyO_ev, ← hpW, hpq]), ?_⟩
  have hL : eval M p ((W ++ (vq ++ W)) ++ (uMer ++ W)) = zStar := by
    rw [eval_append M p (W ++ (vq ++ W)) (uMer ++ W), eval_append M p W (vq ++ W), hpW, hyO_ev, hcO_col]
  have hR : eval M q ((W ++ (vq ++ W)) ++ (uMer ++ W)) = zStar := by
    rw [eval_append M q (W ++ (vq ++ W)) (uMer ++ W), eval_append M q W (vq ++ W), haim]
  exact hL.trans hR.symm

theorem per_state_bilateral_colliding_fiber_transfer {n k : Nat} (M : Automaton n k) (q : Fin n)
    (W vq uMer : List (Fin k)) (c1 c2 zStar : Fin n) (hc12 : c1 ≠ c2)
    (hc1 : image M (fun _ => True) W c1) (hc2 : image M (fun _ => True) W c2)
    (hcol1 : eval M c1 (uMer ++ W) = zStar) (hcol2 : eval M c2 (uMer ++ W) = zStar)
    (haim : eval M (eval M (eval M q W) (vq ++ W)) (uMer ++ W) = zStar) :
    MergesWithAnother M q ((W ++ (vq ++ W)) ++ (uMer ++ W)) ∨
    setCard (image M (fun _ => True) (W ++ (vq ++ W))) + 1 ≤ setCard (image M (fun _ => True) W) := by
  by_cases hm : setCard (image M (fun _ => True) W) ≤ setCard (image M (image M (fun _ => True) W) (vq ++ W))
  · exact .inl (colliding_fiber_minimality_reciprocity M q W vq uMer c1 c2 zStar hc12 hc1 hc2 hcol1 hcol2 haim hm)
  · right
    have heq : setCard (image M (fun _ => True) (W ++ (vq ++ W))) =
        setCard (image M (image M (fun _ => True) W) (vq ++ W)) :=
      setCard_congr fun z => ⟨fun ⟨p, _, hp⟩ => ⟨eval M p W, ⟨p, trivial, rfl⟩, by rwa [eval_append] at hp⟩,
        fun ⟨y, ⟨p, _, hp⟩, hy⟩ => ⟨p, trivial, by rw [eval_append, hp, hy]⟩⟩
    omega

theorem single_and_heavy_reservoir_pinch_closure (n m fMult lDrop : Nat)
    (hpinch : 1000000000 * m ≤ 351339313 * n) (hheavy : 527 * n ≤ 1000 * fMult)
    (hevasion : lDrop ≤ n - (fMult + 1)) (hf : fMult + 1 ≤ n) :
    1000 * lDrop < 473 * n ∧ 5000 * (lDrop * m) < 831 * (n * n) ∧ 6 * 831 < 5000 := by
  have h1 : 1000 * lDrop < 473 * n := by omega
  have h2 : 1000000000000 * (lDrop * m) < 166183495049 * (n * n) := by
    have ha : (1000 * lDrop) * (1000000000 * m) < (473 * n) * (351339313 * n) :=
      Nat.mul_lt_mul_of_lt_of_le h1 hpinch (by omega)
    rw [A0180.coeff_mul 1000 lDrop 1000000000 m, A0180.coeff_mul 473 n 351339313 n] at ha
    exact ha
  exact ⟨h1, by omega, by decide⟩

end Research.A0238_UniversalAutomatonFittingBridge
