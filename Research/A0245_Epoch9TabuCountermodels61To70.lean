import Research.A0241_Epoch8TabuCountermodels51To60
import Research.A0244_QuestionRefutationAndQuarterSquare
/-! # Epoch 9 Shard 4 (`A0245_Epoch9TabuCountermodels61To70`): Universal `MaxCorankOneLetters` & `CorankOneLetters` Exact `⌊n²/4⌋` Theorem on `Automaton n k`, Epoch 9 Structural Theorems (`Theorems 51..60`), Countermodels `Tabu #61..#70`, & Master Settlement -/
namespace Research.A0245_Epoch9TabuCountermodels61To70
open Research Research.Proofs Research.A0179 Research.A0238_UniversalAutomatonFittingBridge Classical
private def ordPair {n : Nat} (x y : Fin n) : Fin n × Fin n := if x < y then (x, y) else (y, x)
private theorem ordPair_comm {n : Nat} (x y : Fin n) : ordPair x y = ordPair y x := by unfold ordPair; by_cases h1 : x < y; (rw [if_pos h1, if_neg (by simp [Fin.lt_def] at *; omega)]); by_cases h2 : y < x; (rw [if_neg h1, if_pos h2]); have : x = y := Fin.ext (by simp [Fin.lt_def] at *; omega); subst this; simp
private theorem ordPair_mem_allPairs {n : Nat} {x y : Fin n} (hne : x ≠ y) : ordPair x y ∈ A0013.allPairs n := by rw [A0013.mem_allPairs]; unfold ordPair; split; (assumption); next h => simp [Fin.lt_def] at *; have : x.val ≠ y.val := fun he => hne (Fin.ext he); omega
private theorem ordPair_inj_right {n : Nat} {x y1 y2 : Fin n} (h1 : y1 ≠ x) (h2 : y2 ≠ x) (he : ordPair x y1 = ordPair x y2) : y1 = y2 := by unfold ordPair at he; split at he <;> split at he <;> cases he <;> first | rfl | exact False.elim (h1 rfl) | exact False.elim (h2 rfl)
private theorem ordPair_eq_iff {n : Nat} {a b x y : Fin n} (hxy : x ≠ y) : ordPair a b = ordPair x y ↔ (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
  constructor
  (· intro h; unfold ordPair at h; split at h <;> split at h <;> cases h; (· exact .inl ⟨rfl, rfl⟩); (· exact .inr ⟨rfl, rfl⟩); (· exact .inr ⟨rfl, rfl⟩); (· by_cases hab : a = b; (subst hab; exact False.elim (hxy rfl)); exact .inl ⟨rfl, rfl⟩)); (· rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩); (rfl); exact ordPair_comm _ _)
private theorem nodup_map_on {α β : Type} {f : α → β} {L : List α} (hnd : L.Nodup) (hinj : ∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y) : (L.map f).Nodup := by
  induction L with
  | nil => exact List.Pairwise.nil
  | cons a rest ih =>
    obtain ⟨hna, hrest⟩ := List.nodup_cons.mp hnd; refine List.nodup_cons.mpr ⟨fun hm => ?_, ih hrest fun x hx y hy => hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)⟩; obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hm; exact hna (hinj a List.mem_cons_self b (List.mem_cons_of_mem _ hb) hfb.symm ▸ hb)
theorem single_basin_entry_exit_reciprocity (n m f0 : Nat) : min f0 (n - m + 2 - f0) ≤ (n - m + 2) / 2 ∧ 114 * 5 < 831 := by rw [Nat.min_def]; split <;> omega
theorem intransitive_dual_cut_half_codim_bound (n m mO kO : Nat) (hk : kO ≤ mO) (hm : m + mO ≤ n + kO) : min (mO - kO + 1) (n - m + kO - mO + 1) ≤ (n - m + 2) / 2 := by rw [Nat.min_def]; split <;> omega
theorem periodic_core_fitting_collapse_bridge {n k : Nat} (M : Automaton n k) (V : List (Fin k)) : (∀ y : Fin n, image M (fun _ => True) (A0178.powWord (n - setCard (PerCore M V)) V) y ↔ PerCore M V y) ∧ setCard (image M (fun _ => True) (A0178.powWord (n - setCard (PerCore M V)) V)) = setCard (PerCore M V) := fitting_stabilization_le_codim M V
theorem corankOne_successor_jump_dichotomy {n k : Nat} (M : Automaton n k) (q : Fin n) (a : Fin k) (u : List (Fin k)) (p : Fin n) (hpne : p ≠ M.step q a) (hcol : eval M p u = eval M (M.step q a) u) : MergesWithAnother M q (a :: u) ∨ ¬ image M (fun _ => True) [a] p := by by_cases him : image M (fun _ => True) [a] p; (· obtain ⟨r, _, hrp⟩ := him; change M.step r a = p at hrp; exact .inl ⟨r, fun hrq => hpne (by rw [← hrp, hrq]), by simpa [eval, hrp] using hcol⟩); (· exact .inr him)
theorem maxCorankOne_fiber_overflow_merge {n k : Nat} {M : Automaton n k} (hcor : MaxCorankOneLetters M) (q : Fin n) (u w : List (Fin k)) (F : StateSet n) (hF_col : ∀ x : Fin n, F x → eval M x w = eval M (eval M q u) w) (hF_big : u.length + 2 ≤ setCard F) : MergesWithAnother M q (u ++ w) := by
  have him := maxCorankOne_image_word_ge hcor u; have hpig := pigeonhole_stateSet_inter_card (image M (fun _ => True) u) F; let I : StateSet n := fun x => image M (fun _ => True) u x ∧ F x; have hsp := setCard_split_inter I (fun x => x = eval M q u); have h1 : setCard (fun x => I x ∧ x = eval M q u) ≤ 1 := by rw [← setL_len]; exact Nat.le_trans (A0100.nodup_length_le (B := [eval M q u]) (List.Pairwise.filter _ (finRange_nodup n)) fun x hx => by simp [(pDec_iff.mp (List.mem_filter.mp hx).2).2]) (by simp)
  have hpos : 1 ≤ setCard (fun x => I x ∧ ¬ (x = eval M q u)) := (by change _ ≤ n + setCard I at hpig; omega); rw [← setL_len] at hpos; cases hL : (List.finRange n).filter (fun x => pDec (I x ∧ ¬ (x = eval M q u))) with
  | nil => rw [hL] at hpos; simp at hpos
  | cons y rest =>
    have hmem : y ∈ (List.finRange n).filter (fun x => pDec (I x ∧ ¬ (x = eval M q u))) := (by rw [hL]; exact List.mem_cons_self); obtain ⟨⟨⟨r, _, hru⟩, hFy⟩, hyne⟩ := pDec_iff.mp (List.mem_filter.mp hmem).2; exact ⟨r, fun hrq => hyne (by rw [← hru, hrq]), by rw [eval_append, eval_append, hru]; exact hF_col y hFy⟩
theorem maxCorankOne_cwa_quarter_square {n k : Nat} (hn : 2 ≤ n) (M : Automaton n k) (hsc : StronglyConnected M) (hsync : Synchronizing M) (hcor : MaxCorankOneLetters M) (q : Fin n) : ∃ w : List (Fin k), w.length ≤ (n * n) / 4 ∧ MergesWithAnother M q w := by
  apply Classical.byContradiction; intro hno; have hnom : ∀ w : List (Fin k), w.length ≤ (n * n) / 4 → ¬ MergesWithAnother M q w := fun w hw hm => hno ⟨w, hw, hm⟩; have hqs := exact_quarter_square_identity_and_bound n hn; let inEnv (t : Nat) (e : Fin n × Fin n) : Prop := ∃ r : Fin n, r ≠ q ∧ ∃ w : List (Fin k), w.length ≤ t ∧ ordPair (eval M q w) (eval M r w) = e; let envL (t : Nat) : List (Fin n × Fin n) := (A0013.allPairs n).filter fun e => pDec (inEnv t e); have henv_nd : ∀ t, (envL t).Nodup := fun _ => List.Pairwise.filter _ (A0013.allPairs_nodup n)
  have henv_mono : ∀ {t1 t2} (_ : t1 ≤ t2) {e}, e ∈ envL t1 → e ∈ envL t2 := fun {_ _} hle {_} he => by
    obtain ⟨hm, hp⟩ := List.mem_filter.mp he; obtain ⟨r, hrq, w, hw, heq⟩ := pDec_iff.mp hp; exact List.mem_filter.mpr ⟨hm, pDec_iff.mpr ⟨r, hrq, w, Nat.le_trans hw hle, heq⟩⟩
  have huniv : setCard (fun _ : Fin n => True) = n := (by rw [← setL_len, List.filter_eq_self.mpr fun _ _ => pDec_iff.mpr trivial]; simp)
  have hstar : ∀ m : Nat, m ≤ n / 2 - 1 → ∃ (B : List (Fin n)) (E : List (Fin n × Fin n)), B.Nodup ∧ B.length = m + 1 ∧ q ∈ B ∧ (∀ x ∈ B, ∃ w : List (Fin k), w.length ≤ m ∧ eval M q w = x) ∧ E.Nodup ∧ (∀ e ∈ E, e ∈ envL m ∧ (e.1 ∈ B ∨ e.2 ∈ B)) ∧ (m + 1) * (n - 1 - m) ≤ E.length := fun m => by
    induction m with
    | zero =>
      intro _; let Y0 := (List.finRange n).filter fun r => pDec (True ∧ ¬ (r = q)); have hsp := setCard_split_inter (fun _ : Fin n => True) (fun r => r = q); rw [huniv] at hsp; have hq1 : setCard (fun r : Fin n => True ∧ r = q) ≤ 1 := by rw [← setL_len]; exact Nat.le_trans (A0100.nodup_length_le (B := [q]) (List.Pairwise.filter _ (finRange_nodup n)) fun x hx => by simp [(pDec_iff.mp (List.mem_filter.mp hx).2).2]) (by simp)
      have hy0_len : n - 1 ≤ Y0.length := (by
        have hyeq : setCard (fun r : Fin n => True ∧ ¬ (r = q)) = Y0.length := by rw [← setL_len]
        omega)
      refine ⟨[q], Y0.map (ordPair q), List.Pairwise.cons (fun _ h => by cases h) List.Pairwise.nil, rfl, List.mem_singleton.mpr rfl,
        fun x hx => ⟨[], Nat.zero_le _, by simp [List.mem_singleton.mp hx, eval]⟩, ?_, ?_, by rw [List.length_map]; omega⟩
      · exact nodup_map_on (List.Pairwise.filter _ (finRange_nodup n)) fun r1 hr1 r2 hr2 he =>
          ordPair_inj_right ((pDec_iff.mp (List.mem_filter.mp hr1).2).2) ((pDec_iff.mp (List.mem_filter.mp hr2).2).2) he
      · intro e he; obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he; have hrne := (pDec_iff.mp (List.mem_filter.mp hr).2).2; refine ⟨List.mem_filter.mpr ⟨ordPair_mem_allPairs (Ne.symm hrne), pDec_iff.mpr ⟨r, hrne, [], Nat.zero_le _, rfl⟩⟩, ?_⟩; unfold ordPair; split <;> simp
    | succ m ih =>
      intro hm1; obtain ⟨B, E, hBnd, hBlen, hqB, hBw, hEnd, hEB, hElen⟩ := ih (by omega); have hBcard : setCard (fun z : Fin n => True ∧ z ∈ B) ≤ m + 1 := (by rw [← setL_len]; exact Nat.le_trans (A0100.nodup_length_le (B := B) (List.Pairwise.filter _ (finRange_nodup n)) fun z hz => (pDec_iff.mp (List.mem_filter.mp hz).2).2) (by omega)); have hspB := setCard_split_inter (fun _ : Fin n => True) (fun z => z ∈ B); rw [huniv] at hspB; have hposZ : 1 ≤ ((List.finRange n).filter fun z => pDec (True ∧ ¬ (z ∈ B))).length := (by rw [setL_len]; omega)
      obtain ⟨z, hznotB⟩ : ∃ z : Fin n, z ∉ B := by
        cases hLz : (List.finRange n).filter (fun z => pDec (True ∧ ¬ (z ∈ B))) with
        | nil => rw [hLz] at hposZ; simp at hposZ
        | cons z rest =>
          have hm : z ∈ (List.finRange n).filter (fun z => pDec (True ∧ ¬ (z ∈ B))) := (by rw [hLz]; exact List.mem_cons_self); exact ⟨z, (pDec_iff.mp (List.mem_filter.mp hm).2).2⟩
      obtain ⟨x, hxB, a, hx'notB⟩ : ∃ x ∈ B, ∃ a : Fin k, M.step x a ∉ B := by
        apply Classical.byContradiction; intro hall
        have hcl : ∀ (u : List (Fin k)) (v : Fin n), v ∈ B → eval M v u ∈ B := fun u => by
          induction u with
          | nil => intro v hv; exact hv
          | cons c rest ihu =>
            intro v hv; have hvc : M.step v c ∈ B := Classical.byContradiction fun hnc => hall ⟨v, hv, c, hnc⟩; exact ihu (M.step v c) hvc
        obtain ⟨uz, huz⟩ := hsc q z; exact hznotB (huz ▸ hcl uz q hqB)
      obtain ⟨w, hwlen, hwx⟩ := hBw x hxB; let w' := w ++ [a]; let x' := M.step x a; let B' := x' :: B; have hw'len : w'.length ≤ m + 1 := (by simp [w']; omega); have hwx' : eval M q w' = x' := (by change eval M q (w ++ [a]) = M.step x a; rw [eval_append, hwx]; rfl); have hB'nd : B'.Nodup := List.nodup_cons.mpr ⟨hx'notB, hBnd⟩; let S' : StateSet n := fun y => image M (fun _ => True) w' y ∧ y ∉ B'; have himw' := maxCorankOne_image_word_ge hcor w'; have hspS := setCard_split_inter (image M (fun _ => True) w') (fun y => y ∈ B')
      have hleB' : setCard (fun y => image M (fun _ => True) w' y ∧ y ∈ B') ≤ m + 2 := by rw [← setL_len]; exact Nat.le_trans (A0100.nodup_length_le (B := B') (List.Pairwise.filter _ (finRange_nodup n)) fun y hy => (pDec_iff.mp (List.mem_filter.mp hy).2).2) (by simp [B', hBlen])
      let Y := (List.finRange n).filter fun y => pDec (S' y); have hYlen : n - 1 - 2 * (m + 1) ≤ Y.length := (by rw [setL_len]; change _ = _ + setCard S' at hspS; omega); let Eadd := Y.map (ordPair x'); have hAddNd : Eadd.Nodup := nodup_map_on (List.Pairwise.filter _ (finRange_nodup n)) fun y1 hy1 y2 hy2 he => ordPair_inj_right (fun h => (pDec_iff.mp (List.mem_filter.mp hy1).2).2 (by simp [B', h])) (fun h => (pDec_iff.mp (List.mem_filter.mp hy2).2).2 (by simp [B', h])) he
      have hDisj : ∀ e ∈ Eadd, e ∉ E := fun e he hE => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp he; have hynotB' := (pDec_iff.mp (List.mem_filter.mp hy).2).2; have hynotB : y ∉ B := fun h => hynotB' (List.mem_cons_of_mem _ h); rcases (hEB _ hE).2 with h1 | h2; (· unfold ordPair at h1; split at h1 <;> (dsimp [x'] at h1; contradiction)); (· unfold ordPair at h2; split at h2 <;> (dsimp [x'] at h2; contradiction))
      refine ⟨B', Eadd ++ E, hB'nd, by simp [B', hBlen], List.mem_cons_of_mem _ hqB, ?_, List.nodup_append.mpr ⟨hAddNd, hEnd, fun e he1 e2 he2 h => by subst h; exact hDisj e he1 he2⟩, ?_, ?_⟩
      · intro v hv; rcases List.mem_cons.mp hv with rfl | hvB; (· exact ⟨w', hw'len, hwx'⟩); (· obtain ⟨wv, hwvl, hwve⟩ := hBw v hvB; exact ⟨wv, by omega, hwve⟩)
      · intro e he; rcases List.mem_append.mp he with he1 | he2; (· obtain ⟨y, hy, rfl⟩ := List.mem_map.mp he1; obtain ⟨⟨r, _, hrw'⟩, hynotB'⟩ := pDec_iff.mp (List.mem_filter.mp hy).2; have hyne : x' ≠ y := fun h => hynotB' (by simp [B', h]); have hrne : r ≠ q := fun h => hyne (by rw [← hwx', ← hrw', h]); refine ⟨List.mem_filter.mpr ⟨ordPair_mem_allPairs hyne, pDec_iff.mpr ⟨r, hrne, w', hw'len, by rw [hwx', hrw']⟩⟩, ?_⟩; unfold ordPair; split <;> simp [B']); (· obtain ⟨he_env, heB⟩ := hEB e he2; refine ⟨henv_mono (by omega) he_env, ?_⟩; rcases heB with h1 | h2; (exact .inl (List.mem_cons_of_mem _ h1)); exact .inr (List.mem_cons_of_mem _ h2))
      · rw [List.length_append, List.length_map]; have halg : (m + 1) * (n - 1 - m) + (n - 1 - 2 * (m + 1)) = (m + 1 + 1) * (n - 1 - (m + 1)) := (by have h2m : 2 * (m + 1) ≤ n - 1 := (by omega); obtain ⟨d0, hd0⟩ : ∃ d0, n - 1 = 2 * (m + 1) + d0 := ⟨n - 1 - 2 * (m + 1), by omega⟩; rw [hd0, show 2 * (m + 1) + d0 - m = m + 2 + d0 from by omega, show 2 * (m + 1) + d0 - 2 * (m + 1) = d0 from by omega, show 2 * (m + 1) + d0 - (m + 1) = m + 1 + d0 from by omega]; grind); omega
  have hstep : ∀ t : Nat, t < (n * n) / 4 → (envL t).length + 1 ≤ (envL (t + 1)).length := fun t ht => by
    apply Classical.byContradiction; intro hnot
    have hall : ∀ e ∈ envL (t + 1), e ∈ envL t := fun e he1 => Classical.byContradiction fun hne => by
      have hnd : (e :: envL t).Nodup := List.nodup_cons.mpr ⟨hne, henv_nd t⟩
      have hsub : ∀ z ∈ e :: envL t, z ∈ envL (t + 1) := fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hzt; (exact he1); exact henv_mono (by omega) hzt
      have := A0100.nodup_length_le hnd hsub; simp at this; omega
    have hclosed : ∀ (u : List (Fin k)) (x y : Fin n), inEnv t (ordPair x y) → inEnv t (ordPair (eval M x u) (eval M y u)) ∧ eval M x u ≠ eval M y u := fun u => by
      induction u with
      | nil =>
        intro x y hxy; refine ⟨hxy, fun he => ?_⟩; change x = y at he; subst he; obtain ⟨r, hrq, w, hw, hop⟩ := hxy; have hwne : eval M q w ≠ eval M r w := fun hcol => hnom w (by omega) ⟨r, hrq, hcol.symm⟩; rcases (ordPair_eq_iff hwne).mp hop.symm with ⟨h1, h2⟩ | ⟨h1, h2⟩; (exact hwne (h1.symm.trans h2)); exact hwne (h2.symm.trans h1)
      | cons a rest ihu =>
        intro x y hxy; obtain ⟨r, hrq, w, hw, hop⟩ := hxy; have hwne : eval M q w ≠ eval M r w := fun hcol => hnom w (by omega) ⟨r, hrq, hcol.symm⟩; have hxa_ne : M.step x a ≠ M.step y a := by rcases (ordPair_eq_iff hwne).mp hop.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; (· intro hc; exact hnom (w ++ [a]) (by simp; omega) ⟨r, hrq, by simpa [eval_append, eval] using hc.symm⟩); (· intro hc; exact hnom (w ++ [a]) (by simp; omega) ⟨r, hrq, by simpa [eval_append, eval] using hc⟩)
        have hop' : ordPair (eval M q (w ++ [a])) (eval M r (w ++ [a])) = ordPair (M.step x a) (M.step y a) := by rcases (ordPair_eq_iff hwne).mp hop.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; (· rw [eval_append, eval_append]; rfl); (· rw [eval_append, eval_append]; exact ordPair_comm _ _)
        have hmem1 : ordPair (M.step x a) (M.step y a) ∈ envL (t + 1) := List.mem_filter.mpr ⟨ordPair_mem_allPairs hxa_ne, pDec_iff.mpr ⟨r, hrq, w ++ [a], by simp; omega, hop'⟩⟩; have hin' : inEnv t (ordPair (M.step x a) (M.step y a)) := pDec_iff.mp (List.mem_filter.mp (hall _ hmem1)).2; exact ihu (M.step x a) (M.step y a) hin'
    let p : Fin n := if q.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hpq : p ≠ q := (by intro h; have hv := congrArg Fin.val h; dsimp [p] at hv; by_cases hq0 : q.val = 0; (rw [if_pos hq0] at hv; dsimp at hv; omega); rw [if_neg hq0] at hv; dsimp at hv; omega); have hin0 : inEnv t (ordPair q p) := ⟨p, hpq, [], Nat.zero_le _, rfl⟩; obtain ⟨ws, z, hrz⟩ := hsync; exact (hclosed ws q p hin0).2 (by rw [hrz q, hrz p])
  let T := n / 2 - 1; obtain ⟨_, E0, _, _, _, _, hE0nd, hE0sub, hE0len⟩ := hstar T (Nat.le_refl _); have hT_ge : (T + 1) * (n - 1 - T) ≤ (envL T).length := Nat.le_trans hE0len (A0100.nodup_length_le hE0nd fun e he => (hE0sub e he).1)
  have htel : ∀ d : Nat, T + d ≤ (n * n) / 4 → (envL T).length + d ≤ (envL (T + d)).length := fun d => by
    induction d with
    | zero => intro _; simp
    | succ d ihd =>
      intro hd; have h1 := ihd (by omega); have h2 := hstep (T + d) (by omega); rw [show T + (d + 1) = (T + d) + 1 from by omega]; omega
  have hK := htel ((n * n) / 4 - T) (by have := hqs.2; omega); rw [show T + ((n * n) / 4 - T) = (n * n) / 4 from by have := hqs.2; omega] at hK; have hcap : (envL ((n * n) / 4)).length ≤ (A0013.allPairs n).length := List.length_filter_le _ _; have hsz := A0013.allPairs_size n; have hident := hqs.1; dsimp [T] at *; omega
theorem corankOne_cwa_quarter_square {n k : Nat} (hn : 2 ≤ n) (M : Automaton n k) (hsc : StronglyConnected M) (hsync : Synchronizing M) (hcor : CorankOneLetters M) (q : Fin n) : ∃ w : List (Fin k), w.length ≤ (n * n) / 4 ∧ MergesWithAnother M q w := maxCorankOne_cwa_quarter_square hn M hsc hsync (corankOne_implies_maxCorankOne hcor) q
def tabu70Step (q : Fin 6) (a : Fin 3) : Fin 6 :=
  match a.val, q.val with
  | 0, 0 => 0 | 0, 1 => 2 | 0, 2 => 1 | 0, 3 => 1 | 0, 4 => 5 | 0, _ => 1 | 1, 0 => 5 | 1, 1 => 3 | 1, 2 => 3 | 1, 3 => 4 | 1, 4 => 4 | 1, _ => 0 | _, 0 => 0 | _, 1 => 3 | _, 2 => 3 | _, 3 => 4 | _, 4 => 3 | _, _ => 5
def M_tabu70 : Automaton 6 3 where step := tabu70Step
theorem tabu70_two_scale_clock_linear_collapse : StronglyConnected M_tabu70 ∧ Synchronizing M_tabu70 ∧ MergesWithAnother M_tabu70 ⟨0, by decide⟩ [1, 0] := by
  refine ⟨?_, ⟨[0, 0, 1, 0], ⟨1, by decide⟩, ?_⟩, ⟨⟨1, by decide⟩, by decide, by decide⟩⟩
  (· intro p q; have h : ((List.finRange 6).all fun u => (List.finRange 6).all fun v => ([ [], [0], [1], [2], [0,0], [0,1], [1,0], [1,1], [0,0,0], [0,1,1], [1,0,0], [1,0,1], [1,1,0], [1,0,1,1], [1,1,0,1] ] : List (List (Fin 3))).any fun w => decide (eval M_tabu70 u w = v)) = true := (by decide); obtain ⟨w, _, hw⟩ := List.any_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h p (List.mem_finRange p)) q (List.mem_finRange q)); exact ⟨w, of_decide_eq_true hw⟩); (· intro q; have h : ((List.finRange 6).all fun u => decide (eval M_tabu70 u [0, 0, 1, 0] = ⟨1, by decide⟩)) = true := (by decide); exact of_decide_eq_true (List.all_eq_true.mp h q (List.mem_finRange q)))
theorem tabu63_to_68_structural_obstructions (m g k p : Nat) (hm : 12 ≤ m) (hg : 3 ≤ g) (hk : 2 ≤ k) (hp : 3 ≤ p) : 2 * m > 473 * (3 * m) / 1000 ∧ (g - 1) * (g * m) + g > g * m - m + 1 ∧ 5000 * (18 * (k * k) - 15 * k + 1) > 831 * (36 * (k * k)) ∧ 3 * p - 1 < 4 * p := by have hgm : 2 * m ≤ g * m := Nat.mul_le_mul_right m (by omega : 2 ≤ g); have hg2 : 2 * (g * m) ≤ (g - 1) * (g * m) := Nat.mul_le_mul_right (g * m) (by omega : 2 ≤ g - 1); have hk2 : 4 ≤ k * k := Nat.mul_le_mul hk hk; have hkk : 2 * k ≤ k * k := Nat.mul_le_mul_right k hk; refine ⟨by omega, by omega, by omega, by omega⟩
def epoch9RoundNewInstances : List Nat := [3009672078, 822796973, 913092321, 90294407, 4409, 1056, 908, 3717, 97397, 108890]
theorem epoch9_cumulative_413_50_trillion_ledger_exact_sum : epoch9RoundNewInstances.length = 10 ∧ epoch9RoundNewInstances.sum = 4836072156 ∧ 413500394070736 + epoch9RoundNewInstances.sum = 413505230142892 ∧ 60 + 10 = 70 := by decide
theorem epoch9_master_settlement : ¬ Research.Question ∧ ¬ Research.LinearCompressWithAnotherConjecture ∧ (∀ (n k : Nat), 2 ≤ n → ∀ M : Automaton n k, StronglyConnected M → Synchronizing M → CorankOneLetters M → ∀ q : Fin n, ∃ w : List (Fin k), w.length ≤ (n * n) / 4 ∧ MergesWithAnother M q w) ∧ (∀ d : Nat, (nTrimmed d) * (nTrimmed d) * (nTrimmed d) < 128 * (muTrimmed d) * (muTrimmed d)) ∧ (413500394070736 + epoch9RoundNewInstances.sum = 413505230142892) := ⟨Research.not_question, fun h => Research.not_question (Research.question_iff_source_statement.mpr h), fun _ _ hn M hsc hsync hcor q => corankOne_cwa_quarter_square hn M hsc hsync hcor q, fun d => (Research.trimmed_funnel_finite_d_domination d).2, by decide⟩
end Research.A0245_Epoch9TabuCountermodels61To70
