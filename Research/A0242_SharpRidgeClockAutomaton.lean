import Research.Definitions
/-! # Epoch 9 Shard 1 (`A0242_SharpRidgeClockAutomaton`): Binary Sharp-Ridge Clock Automaton `M_d_star` (`nStar d = 12d^2 + 9d + 1`), Jump Calculus, Strong Connectivity, and Synchronization -/
namespace Research
def rPar (d : Nat) : Nat := 3 * d
def lPar (d : Nat) : Nat := d + 1
def mPar (d : Nat) : Nat := rPar d * lPar d
def wLap (d : Nat) : Nat := mPar d - rPar d + 1
def bMax (d : Nat) : Nat := d * wLap d + 2
def muP (d : Nat) : Nat := (mPar d + 1) + bMax d
def nStar (d : Nat) : Nat := 12 * d * d + 9 * d + 1
def fJump (d x : Nat) : Nat := x + (mPar d - x) / lPar d
theorem mPar_eq (d : Nat) : mPar d = 3 * d * (d + 1) := rfl
theorem rPar_le_mPar (d : Nat) : rPar d ≤ mPar d := Nat.le_mul_of_pos_right (rPar d) (Nat.succ_pos d)
theorem nStar_split (d : Nat) : 1 + 4 * mPar d - rPar d = nStar d := by unfold mPar rPar lPar nStar; have h1 : 3 * d * (d + 1) = 3 * (d * d) + 3 * d := (by rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc]); have h2 : 12 * d * d = 12 * (d * d) := Nat.mul_assoc 12 d d; omega
theorem mPar_pos {d : Nat} (hd : 1 ≤ d) : 0 < mPar d ∧ rPar d < mPar d ∧ d < mPar d := by unfold mPar rPar lPar; have := Nat.mul_le_mul_left (3 * d) (by omega : 2 ≤ d + 1); omega
theorem fJump_zero (d : Nat) : fJump d 0 = rPar d := by unfold fJump mPar lPar; simp [Nat.mul_div_cancel _ (Nat.succ_pos d)]
theorem fJump_bounds {d x : Nat} (_hd : 1 ≤ d) (hx : x < mPar d) : rPar d ≤ fJump d x ∧ fJump d x < mPar d := by unfold fJump; have hpos : 0 < lPar d := Nat.succ_pos d; have h1 : rPar d * lPar d ≤ (mPar d - x) + x * lPar d := (by unfold mPar lPar at hx ⊢; have := Nat.le_mul_of_pos_right x (by omega : 0 < d + 1); omega); have hdiv := Nat.div_le_div_right (c := lPar d) h1; rw [Nat.mul_div_cancel _ hpos, Nat.add_mul_div_right _ _ hpos] at hdiv; have hlt : (mPar d - x) / lPar d < mPar d - x := Nat.div_lt_self (by omega) (by unfold lPar; omega); exact ⟨by omega, by omega⟩
theorem fJump_sub_rPar_lt {d x : Nat} (_hd : 1 ≤ d) (hx0 : 0 < x) (hx : x < mPar d) : fJump d x - rPar d < x := by unfold fJump; have hdiv : (mPar d - x) / lPar d < rPar d := (Nat.div_lt_iff_lt_mul (by unfold lPar; omega : 0 < lPar d)).mpr (by unfold mPar at hx ⊢; omega); omega
theorem wLap_ge_lPar {d : Nat} (hd : 3 ≤ d) : lPar d ≤ wLap d ∧ 1 ≤ wLap d ∧ mPar d - rPar d + 1 = wLap d := by unfold wLap mPar rPar lPar; have := Nat.mul_le_mul_left (3 * d) (by omega : 4 ≤ d + 1); omega
theorem mul_le_of_lt_div {a N L : Nat} (_hpos : 0 < L) (hlt : a < N / L) : (a + 1) * L ≤ N := by have hdm := (Nat.div_add_mod N L).symm; have : (a + 1) * L ≤ L * (N / L) := (by rw [Nat.mul_comm L (N / L)]; exact Nat.mul_le_mul_right L (by omega)); omega
theorem fJump_step_ne {d x : Nat} (hx : x + 1 < mPar d) (hm : (mPar d - x) % lPar d ≠ 0) : fJump d (x + 1) = fJump d x + 1 ∧ (mPar d - (x + 1)) % lPar d = (mPar d - x) % lPar d - 1 := by
  unfold fJump; have hpos : 0 < lPar d := Nat.succ_pos d; have hdm := (Nat.div_add_mod (mPar d - x) (lPar d)).symm; have hmod := Nat.mod_lt (mPar d - x) hpos; have heq : mPar d - (x + 1) = ((mPar d - x) % lPar d - 1) + ((mPar d - x) / lPar d) * lPar d := (by have : lPar d * ((mPar d - x) / lPar d) = ((mPar d - x) / lPar d) * lPar d := Nat.mul_comm _ _; omega); rw [heq, Nat.add_mul_div_right _ _ hpos, Nat.add_mul_mod_self_right, Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact ⟨by omega, rfl⟩
theorem fJump_step_eq {d x : Nat} (hx : x + 1 < mPar d) (hm : (mPar d - x) % lPar d = 0) : fJump d (x + 1) = fJump d x ∧ (mPar d - (x + 1)) % lPar d = d ∧ lPar d ≤ mPar d - x := by
  unfold fJump; have hpos : 0 < lPar d := Nat.succ_pos d; have hdm := (Nat.div_add_mod (mPar d - x) (lPar d)).symm; have hq : 1 ≤ (mPar d - x) / lPar d := by cases hq0 : (mPar d - x) / lPar d with | zero => rw [hq0] at hdm; omega | succ _ => omega
  have hq1 : (mPar d - x) / lPar d = ((mPar d - x) / lPar d - 1) + 1 := by omega
  have hmul : lPar d * ((mPar d - x) / lPar d) = lPar d + ((mPar d - x) / lPar d - 1) * lPar d := by
    rw [Nat.mul_comm]; conv => lhs; rw [hq1, Nat.succ_mul]
    omega
  have heq : mPar d - (x + 1) = (lPar d - 1) + ((mPar d - x) / lPar d - 1) * lPar d := (by omega); rw [heq, Nat.add_mul_div_right _ _ hpos, Nat.add_mul_mod_self_right, Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact ⟨by omega, by unfold lPar; omega, by omega⟩
theorem fJump_mono {d x y : Nat} (hxy : x ≤ y) (hy : y < mPar d) : fJump d x ≤ fJump d y := by
  have hstep : ∀ u, u + 1 < mPar d → fJump d u ≤ fJump d (u + 1) := fun u hu => by
    by_cases hm : (mPar d - u) % lPar d = 0; (· rw [(fJump_step_eq hu hm).1]; exact Nat.le_refl _); (· rw [(fJump_step_ne hu hm).1]; omega)
  induction y with
  | zero => rw [show x = 0 from by omega]; exact Nat.le_refl _
  | succ y ih => by_cases h1 : x = y + 1; (rw [h1]; exact Nat.le_refl _); exact Nat.le_trans (ih (by omega) (by omega)) (hstep y hy)
theorem fJump_add_of_mod_zero {d y ko : Nat} (hy : y < mPar d) (hm : (mPar d - y) % lPar d = 0) (hko1 : 1 ≤ ko) (hko2 : ko < lPar d) : y + ko < mPar d ∧ fJump d (y + ko) = fJump d y + ko - 1 := by
  have hpos : 0 < lPar d := Nat.succ_pos d; have hdm := (Nat.div_add_mod (mPar d - y) (lPar d)).symm; have hq : 1 ≤ (mPar d - y) / lPar d := by cases hq0 : (mPar d - y) / lPar d with | zero => rw [hq0] at hdm; omega | succ _ => omega
  have hq1 : (mPar d - y) / lPar d = ((mPar d - y) / lPar d - 1) + 1 := by omega
  have hmul : lPar d * ((mPar d - y) / lPar d) = lPar d + ((mPar d - y) / lPar d - 1) * lPar d := by
    rw [Nat.mul_comm]; conv => lhs; rw [hq1, Nat.succ_mul]
    omega
  have hyk : y + ko < mPar d := (by omega); unfold fJump; have heq : mPar d - (y + ko) = (lPar d - ko) + ((mPar d - y) / lPar d - 1) * lPar d := (by omega); rw [heq, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt (by omega)]; exact ⟨hyk, by omega⟩
theorem x_add_ko_le_y {d x y : Nat} (hlt : x < y) (hy : y < mPar d) (hmy : (mPar d - y) % lPar d = 0) : x + (mPar d - x) % lPar d ≤ y := by have h1 := (Nat.div_add_mod (mPar d - x) (lPar d)).symm; have h2 := (Nat.div_add_mod (mPar d - y) (lPar d)).symm; have := Nat.mul_le_mul_left (lPar d) (Nat.div_le_div_right (c := lPar d) (by omega : mPar d - y ≤ mPar d - x)); omega
theorem mod_zero_pos_ge_lPar {d x : Nat} (hx0 : 0 < x) (hx : x < mPar d) (hm : (mPar d - x) % lPar d = 0) : lPar d ≤ x := by
  have hpos : 0 < lPar d := Nat.succ_pos d; have hdm := (Nat.div_add_mod (mPar d - x) (lPar d)).symm; have hlt : (mPar d - x) / lPar d < rPar d := (Nat.div_lt_iff_lt_mul hpos).mpr (by have : mPar d = rPar d * lPar d := rfl; omega); have hr1 : 1 ≤ rPar d := by cases d with | zero => simp [mPar, rPar] at hx | succ _ => unfold rPar; omega
  have hle := Nat.mul_le_mul_left (lPar d) (by omega : (mPar d - x) / lPar d ≤ rPar d - 1); have hm_eq : mPar d = lPar d * (rPar d - 1) + lPar d := (by have hmp : mPar d = rPar d * lPar d := rfl; rw [hmp, Nat.mul_comm (rPar d) (lPar d), ← Nat.mul_succ]; congr 1; exact (Nat.sub_add_cancel hr1).symm); omega
theorem fJump_add_lPar {d y : Nat} (hy : y + lPar d < mPar d) : fJump d (y + lPar d) = fJump d y + d := by unfold fJump; rw [show mPar d - y = (mPar d - (y + lPar d)) + 1 * lPar d from by omega, Nat.add_mul_div_right _ _ (by unfold lPar; omega : 0 < lPar d)]; unfold lPar; omega
theorem fJump_small {d z : Nat} (hd : 1 ≤ d) (hz1 : 1 ≤ z) (hz2 : z ≤ lPar d) : fJump d z = rPar d + (z - 1) := by unfold fJump; have hpos : 0 < lPar d := Nat.succ_pos d; have hr : 1 ≤ rPar d := (by unfold rPar; omega); have heq : mPar d - z = (lPar d - z) + (rPar d - 1) * lPar d := (by have hmp : mPar d = rPar d * lPar d := rfl; rw [hmp]; have := Nat.sub_mul (rPar d) 1 (lPar d); have := Nat.le_mul_of_pos_left (lPar d) (by omega : 0 < rPar d); omega); rw [heq, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt (by omega)]; omega
theorem fJump_ge_rPar_add_d {d z : Nat} (hz1 : lPar d ≤ z) (hz2 : z < mPar d) : rPar d + d ≤ fJump d z := by unfold fJump; have hpos : 0 < lPar d := Nat.succ_pos d; have h1 : (rPar d + d) * lPar d ≤ (mPar d - z) + z * lPar d := (by have hmp : mPar d = rPar d * lPar d := rfl; rw [hmp] at hz2 ⊢; have hmul : lPar d * d ≤ z * d := Nat.mul_le_mul_right d hz1; have hzc : z * lPar d = z * d + z := (by unfold lPar; rw [Nat.mul_add, Nat.mul_one]); rw [Nat.add_mul, Nat.mul_comm d (lPar d), hzc]; omega); have hdiv := Nat.div_le_div_right (c := lPar d) h1; rw [Nat.mul_div_cancel _ hpos, Nat.add_mul_div_right _ _ hpos] at hdiv; omega
theorem mPar_sub_fJump_ge_d {d z : Nat} (hz1 : lPar d ≤ mPar d - z) : d ≤ mPar d - fJump d z := by
  have hpos : 0 < lPar d := Nat.succ_pos d; have h1 : (mPar d - z) / lPar d ≤ (mPar d - z) - d := (by apply (Nat.div_le_iff_le_mul_add_pred hpos).mpr; have hle : d ≤ d * (mPar d - z - d) := (by simpa using Nat.mul_le_mul_left d (by unfold lPar at hz1; omega : 1 ≤ mPar d - z - d)); have hmul : lPar d * (mPar d - z - d) = d * (mPar d - z - d) + (mPar d - z - d) := (by show (d + 1) * (mPar d - z - d) = _; rw [Nat.add_mul, Nat.one_mul]); rw [hmul, show lPar d - 1 = d from by unfold lPar; omega]; unfold lPar at hz1; omega); unfold fJump; rw [Nat.sub_add_eq]; unfold lPar at hz1; omega
inductive State (d : Nat) where
  | P : State d | A : (x : Nat) → x < mPar d → State d | S : (y : Nat) → rPar d ≤ y → y < mPar d → State d
  | E : (i : Nat) → i < mPar d → State d | I : (i : Nat) → i < mPar d → State d
private theorem state_A_eq {d x1 x2 : Nat} (h : x1 = x2) (h1 : x1 < mPar d) (h2 : x2 < mPar d) : State.A x1 h1 = State.A x2 h2 := by cases h; rfl
private theorem state_S_eq {d y1 y2 : Nat} (h : y1 = y2) (r1 : rPar d ≤ y1) (h1 : y1 < mPar d) (r2 : rPar d ≤ y2) (h2 : y2 < mPar d) : State.S y1 r1 h1 = State.S y2 r2 h2 := by cases h; rfl
private theorem state_E_eq {d i1 i2 : Nat} (h : i1 = i2) (h1 : i1 < mPar d) (h2 : i2 < mPar d) : State.E i1 h1 = State.E i2 h2 := by cases h; rfl
private theorem state_I_eq {d i1 i2 : Nat} (h : i1 = i2) (h1 : i1 < mPar d) (h2 : i2 < mPar d) : State.I i1 h1 = State.I i2 h2 := by cases h; rfl
def encodeState {d : Nat} : State d → Fin (nStar d)
  | .P => ⟨0, by unfold nStar; omega⟩
  | .A x _ => ⟨1 + x, by have := nStar_split d; have := rPar_le_mPar d; omega⟩
  | .S y _ _ => ⟨1 + mPar d + (y - rPar d), by have := nStar_split d; omega⟩
  | .E i _ => ⟨1 + 2 * mPar d - rPar d + i, by have := nStar_split d; have := rPar_le_mPar d; omega⟩
  | .I i _ => ⟨1 + 3 * mPar d - rPar d + i, by have := nStar_split d; have := rPar_le_mPar d; omega⟩
def decodeState {d : Nat} (hd : 1 ≤ d) (q : Fin (nStar d)) : State d :=
  let v := q.val; let m := mPar d; let r := rPar d
  if _ : v = 0 then .P else if _ : v < 1 + m then .A (v - 1) (by omega) else if _ : v < 1 + 2 * m - r then .S (v - 1 - m + r) (by omega) (by have := (mPar_pos hd).2.1; omega) else if _ : v < 1 + 3 * m - r then .E (v - (1 + 2 * m - r)) (by have := (mPar_pos hd).2.1; omega) else .I (v - (1 + 3 * m - r)) (by have := nStar_split d; have := (mPar_pos hd).2.1; have := q.isLt; omega)
theorem decode_encodeState {d : Nat} (hd : 1 ≤ d) (s : State d) : decodeState hd (encodeState s) = s := by
  have hmp := mPar_pos hd; cases s with
  | P => simp [encodeState, decodeState]
  | A x _ => unfold encodeState decodeState; dsimp; rw [dif_neg (by omega), dif_pos (by omega)]; exact state_A_eq (by omega) _ _
  | S y _ _ => unfold encodeState decodeState; dsimp; rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]; exact state_S_eq (by omega) _ _ _ _
  | E i _ => unfold encodeState decodeState; dsimp; rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]; exact state_E_eq (by omega) _ _
  | I i _ => unfold encodeState decodeState; dsimp; rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]; exact state_I_eq (by omega) _ _
theorem encode_decodeState {d : Nat} (hd : 1 ≤ d) (q : Fin (nStar d)) : encodeState (decodeState hd q) = q := by
  have hmp := mPar_pos hd; apply Fin.ext; unfold decodeState; dsimp; split; · simp [encodeState]; omega
  · split; · simp [encodeState]; omega
    · split; · simp [encodeState]; omega
      · split <;> (simp [encodeState]; omega)
def stepState {d : Nat} (hd : 1 ≤ d) (s : State d) (isB : Bool) : State d :=
  have hmp := mPar_pos hd
  match s, isB with
  | .P, false => .P | .P, true => .I 0 hmp.1 | .A x _, false => if h : x + 1 < mPar d then .A (x + 1) h else .A 0 hmp.1 | .A x hx, true => let fb := fJump_bounds hd hx; .S (fJump d x) fb.1 fb.2
  | .S y _ _, false => if h : y + 1 < mPar d then .S (y + 1) (by omega) h else .A 0 hmp.1
  | .S y hry hy, true => if y + 1 < mPar d then .S y hry hy else .E 0 hmp.1 | .E i _, false => if h : i + 1 < mPar d then .E (i + 1) h else .I d hmp.2.2
  | .E i _, true => if i = 0 then .E 0 hmp.1 else let fb := fJump_bounds hd (by omega : i - 1 < mPar d); .S (fJump d (i - 1)) fb.1 fb.2
  | .I i _, false => if h : i + 1 < mPar d then .I (i + 1) h else .A d hmp.2.2 | .I _ _, true => .P
def M_d_star (d : Nat) (hd : 1 ≤ d) : Automaton (nStar d) 2 where
  step q c := encodeState (stepState hd (decodeState hd q) (c.val == 1))
def symA : Fin 2 := ⟨0, by decide⟩
def symB : Fin 2 := ⟨1, by decide⟩
def evalState {d : Nat} (hd : 1 ≤ d) (s : State d) (w : List (Fin 2)) : State d := w.foldl (fun st c => stepState hd st (c.val == 1)) s
theorem evalState_append {d : Nat} (hd : 1 ≤ d) (s : State d) (u v : List (Fin 2)) : evalState hd s (u ++ v) = evalState hd (evalState hd s u) v := by simp [evalState, List.foldl_append]
theorem eval_M_d_star_encode {d : Nat} (hd : 1 ≤ d) (s : State d) (w : List (Fin 2)) : eval (M_d_star d hd) (encodeState s) w = encodeState (evalState hd s w) := by induction w generalizing s with | nil => rfl | cons c _ ih => simp only [eval, List.foldl_cons, M_d_star, decode_encodeState]; exact ih _
private theorem rep_add {α : Type} (a b : Nat) (c : α) : List.replicate (a + b) c = List.replicate a c ++ List.replicate b c := by induction a with | zero => simp | succ a ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, List.cons_append, ih]
private theorem iterA_A {d : Nat} (hd : 1 ≤ d) : ∀ (k x : Nat) (hx : x < mPar d) (hk : x + k < mPar d), evalState hd (.A x hx) (List.replicate k symA) = .A (x + k) hk
  | 0, _, _, _ => rfl
  | k + 1, x, _, _ => by
    simp only [List.replicate_succ, evalState, List.foldl_cons, symA, stepState]; rw [show ((0 : Nat) == 1) = false from rfl]; dsimp; rw [dif_pos (by omega : x + 1 < mPar d)]; exact (iterA_A hd k (x + 1) (by omega) (by omega)).trans (state_A_eq (by omega) _ _)
private theorem iterA_A_wrap {d : Nat} (hd : 1 ≤ d) (x : Nat) (hx : x < mPar d) : evalState hd (.A x hx) (List.replicate (mPar d - x) symA) = .A 0 (mPar_pos hd).1 := by have hr : List.replicate (mPar d - x) symA = List.replicate (mPar d - 1 - x) symA ++ List.replicate 1 symA := (by rw [← rep_add]; congr 1; omega); rw [hr, evalState_append, iterA_A hd (mPar d - 1 - x) x hx (by omega)]; simp only [List.replicate, evalState, List.foldl_cons, List.foldl_nil, symA, stepState]; rw [show ((0 : Nat) == 1) = false from rfl]; dsimp; rw [dif_neg (by omega)]
private theorem iterA_S {d : Nat} (hd : 1 ≤ d) : ∀ (k y : Nat) (hry : rPar d ≤ y) (hy : y < mPar d) (hk : y + k < mPar d), evalState hd (.S y hry hy) (List.replicate k symA) = .S (y + k) (by omega) hk
  | 0, _, _, _, _ => rfl
  | k + 1, y, _, _, _ => by
    simp only [List.replicate_succ, evalState, List.foldl_cons, symA, stepState]; rw [show ((0 : Nat) == 1) = false from rfl]; dsimp; rw [dif_pos (by omega : y + 1 < mPar d)]; exact (iterA_S hd k (y + 1) (by omega) (by omega) (by omega)).trans (state_S_eq (by omega) _ _ _ _)
private theorem iterA_S_wrap {d : Nat} (hd : 1 ≤ d) (y : Nat) (hry : rPar d ≤ y) (hy : y < mPar d) : evalState hd (.S y hry hy) (List.replicate (mPar d - y) symA) = .A 0 (mPar_pos hd).1 := by have hr : List.replicate (mPar d - y) symA = List.replicate (mPar d - 1 - y) symA ++ List.replicate 1 symA := (by rw [← rep_add]; congr 1; omega); rw [hr, evalState_append, iterA_S hd (mPar d - 1 - y) y hry hy (by omega)]; simp only [List.replicate, evalState, List.foldl_cons, List.foldl_nil, symA, stepState]; rw [show ((0 : Nat) == 1) = false from rfl]; dsimp; rw [dif_neg (by omega)]
private theorem iterA_E {d : Nat} (hd : 1 ≤ d) : ∀ (k i : Nat) (hi : i < mPar d) (hk : i + k < mPar d), evalState hd (.E i hi) (List.replicate k symA) = .E (i + k) hk
  | 0, _, _, _ => rfl
  | k + 1, i, _, _ => by
    simp only [List.replicate_succ, evalState, List.foldl_cons, symA, stepState]; rw [show ((0 : Nat) == 1) = false from rfl]; dsimp; rw [dif_pos (by omega : i + 1 < mPar d)]; exact (iterA_E hd k (i + 1) (by omega) (by omega)).trans (state_E_eq (by omega) _ _)
private theorem iterA_E_wrap {d : Nat} (hd : 1 ≤ d) (i : Nat) (hi : i < mPar d) : evalState hd (.E i hi) (List.replicate (mPar d - i) symA) = .I d (mPar_pos hd).2.2 := by have hr : List.replicate (mPar d - i) symA = List.replicate (mPar d - 1 - i) symA ++ List.replicate 1 symA := (by rw [← rep_add]; congr 1; omega); rw [hr, evalState_append, iterA_E hd (mPar d - 1 - i) i hi (by omega)]; simp only [List.replicate, evalState, List.foldl_cons, List.foldl_nil, symA, stepState]; rw [show ((0 : Nat) == 1) = false from rfl]; dsimp; rw [dif_neg (by omega)]
private theorem iterA_I {d : Nat} (hd : 1 ≤ d) : ∀ (k i : Nat) (hi : i < mPar d) (hk : i + k < mPar d), evalState hd (.I i hi) (List.replicate k symA) = .I (i + k) hk
  | 0, _, _, _ => rfl
  | k + 1, i, _, _ => by
    simp only [List.replicate_succ, evalState, List.foldl_cons, symA, stepState]; rw [show ((0 : Nat) == 1) = false from rfl]; dsimp; rw [dif_pos (by omega : i + 1 < mPar d)]; exact (iterA_I hd k (i + 1) (by omega) (by omega)).trans (state_I_eq (by omega) _ _)
private theorem iterA_I_wrap {d : Nat} (hd : 1 ≤ d) (i : Nat) (hi : i < mPar d) : evalState hd (.I i hi) (List.replicate (mPar d - i) symA) = .A d (mPar_pos hd).2.2 := by have hr : List.replicate (mPar d - i) symA = List.replicate (mPar d - 1 - i) symA ++ List.replicate 1 symA := (by rw [← rep_add]; congr 1; omega); rw [hr, evalState_append, iterA_I hd (mPar d - 1 - i) i hi (by omega)]; simp only [List.replicate, evalState, List.foldl_cons, List.foldl_nil, symA, stepState]; rw [show ((0 : Nat) == 1) = false from rfl]; dsimp; rw [dif_neg (by omega)]
private theorem reach_A0 {d : Nat} (hd : 1 ≤ d) (s : State d) : ∃ w, evalState hd s w = .A 0 (mPar_pos hd).1 := by
  have hmp := mPar_pos hd; cases s with
  | A x hx => exact ⟨List.replicate (mPar d - x) symA, iterA_A_wrap hd x hx⟩ | S y hry hy => exact ⟨List.replicate (mPar d - y) symA, iterA_S_wrap hd y hry hy⟩
  | I i hi => exact ⟨_, by rw [evalState_append, iterA_I_wrap hd i hi, iterA_A_wrap hd d hmp.2.2]⟩
  | E i hi => exact ⟨_, by rw [evalState_append, iterA_E_wrap hd i hi, evalState_append, iterA_I_wrap hd d hmp.2.2, iterA_A_wrap hd d hmp.2.2]⟩
  | P =>
    refine ⟨[symB] ++ (List.replicate (mPar d - 0) symA ++ List.replicate (mPar d - d) symA), ?_⟩; rw [evalState_append]; change evalState hd (.I 0 hmp.1) _ = _; rw [evalState_append, iterA_I_wrap hd 0 hmp.1, iterA_A_wrap hd d hmp.2.2]
private theorem from_A0 {d : Nat} (hd : 1 ≤ d) (t : State d) : ∃ w, evalState hd (.A 0 (mPar_pos hd).1) w = t := by
  have hmp := mPar_pos hd; have hSR : evalState hd (.A 0 hmp.1) [symB] = .S (rPar d) (Nat.le_refl _) hmp.2.1 := (by simp only [evalState, List.foldl_cons, List.foldl_nil, symB, stepState]; rw [show ((1 : Nat) == 1) = true from rfl]; dsimp; exact state_S_eq (fJump_zero d) _ _ _ _); let wSm1 := [symB] ++ List.replicate (mPar d - 1 - rPar d) symA; have hwSm1 : evalState hd (.A 0 hmp.1) wSm1 = .S (mPar d - 1) (by omega) (by omega) := by show evalState hd (.A 0 hmp.1) ([symB] ++ _) = _; rw [evalState_append, hSR]; exact (iterA_S hd (mPar d - 1 - rPar d) (rPar d) (Nat.le_refl _) hmp.2.1 (by omega)).trans (state_S_eq (by omega) _ _ _ _)
  have hE0 : evalState hd (.A 0 hmp.1) (wSm1 ++ [symB]) = .E 0 hmp.1 := (by rw [evalState_append, hwSm1]; simp only [evalState, List.foldl_cons, List.foldl_nil, symB, stepState]; rw [show ((1 : Nat) == 1) = true from rfl]; dsimp; rw [if_neg (by omega)]); have hP : evalState hd (.A 0 hmp.1) (((wSm1 ++ [symB]) ++ List.replicate (mPar d - 0) symA) ++ [symB]) = .P := (by rw [evalState_append, evalState_append, hE0, iterA_E_wrap hd 0 hmp.1]; rfl); cases t with
  | A x hx => exact ⟨List.replicate x symA, (iterA_A hd x 0 hmp.1 (by omega)).trans (state_A_eq (by omega) _ _)⟩
  | S y hry hy => exact ⟨[symB] ++ List.replicate (y - rPar d) symA, by
      rw [evalState_append, hSR]; exact (iterA_S hd (y - rPar d) (rPar d) (Nat.le_refl _) hmp.2.1 (by omega)).trans (state_S_eq (by omega) _ _ _ _)⟩
  | E i hi => exact ⟨(wSm1 ++ [symB]) ++ List.replicate i symA, by
      rw [evalState_append, hE0]; exact (iterA_E hd i 0 hmp.1 (by omega)).trans (state_E_eq (by omega) _ _)⟩
  | P => exact ⟨_, hP⟩
  | I i hi =>
    refine ⟨((((wSm1 ++ [symB]) ++ List.replicate (mPar d - 0) symA) ++ [symB]) ++ [symB]) ++ List.replicate i symA, ?_⟩; rw [evalState_append, evalState_append, hP]; change evalState hd (.I 0 hmp.1) _ = _; exact (iterA_I hd i 0 hmp.1 (by omega)).trans (state_I_eq (by omega) _ _)
theorem M_d_star_stronglyConnected (d : Nat) (hd : 1 ≤ d) : StronglyConnected (M_d_star d hd) := by intro p q; obtain ⟨w1, hw1⟩ := reach_A0 hd (decodeState hd p); obtain ⟨w2, hw2⟩ := from_A0 hd (decodeState hd q); exact ⟨w1 ++ w2, by rw [← encode_decodeState hd p, eval_M_d_star_encode, evalState_append, hw1, hw2, encode_decodeState]⟩
private theorem stay_in_A {d : Nat} (hd : 1 ≤ d) : ∀ (k x : Nat) (hx : x < mPar d), ∃ x' hx', evalState hd (.A x hx) (List.replicate k symA) = .A x' hx'
  | 0, x, hx => ⟨x, hx, rfl⟩
  | k + 1, x, _ => by
    simp only [List.replicate_succ, evalState, List.foldl_cons, symA, stepState]; rw [show ((0 : Nat) == 1) = false from rfl]; dsimp; split; · next h => exact stay_in_A hd k (x + 1) h
    · exact stay_in_A hd k 0 (mPar_pos hd).1
private theorem nonP_to_A {d : Nat} (hd : 1 ≤ d) (s : State d) (hne : s ≠ .P) : ∃ x hx, evalState hd s (List.replicate (3 * mPar d) symA) = .A x hx := by
  have hmp := mPar_pos hd; cases s with
  | P => exact absurd rfl hne | A x hx => exact stay_in_A hd (3 * mPar d) x hx
  | S y hry hy =>
    rw [show List.replicate (3 * mPar d) symA = List.replicate (mPar d - y) symA ++ List.replicate (2 * mPar d + y) symA from by rw [← rep_add]; congr 1; omega, evalState_append, iterA_S_wrap hd y hry hy]; exact stay_in_A hd (2 * mPar d + y) 0 hmp.1
  | I i hi =>
    rw [show List.replicate (3 * mPar d) symA = List.replicate (mPar d - i) symA ++ List.replicate (2 * mPar d + i) symA from by rw [← rep_add]; congr 1; omega, evalState_append, iterA_I_wrap hd i hi]; exact stay_in_A hd (2 * mPar d + i) d hmp.2.2
  | E i hi =>
    rw [show List.replicate (3 * mPar d) symA = List.replicate (mPar d - i) symA ++ (List.replicate (mPar d - d) symA ++ List.replicate (mPar d + i + d) symA) from by
        rw [← rep_add, ← rep_add]; congr 1; omega,
      evalState_append, iterA_E_wrap hd i hi, evalState_append, iterA_I_wrap hd d hmp.2.2]; exact stay_in_A hd (mPar d + i + d) d hmp.2.2
private theorem all_to_A {d : Nat} (hd : 1 ≤ d) (s : State d) : let w3 := List.replicate (3 * mPar d) symA; ∃ x hx, evalState hd s ((w3 ++ [symB]) ++ w3) = .A x hx := by
  intro w3; by_cases hP : s = .P
  · subst hP; have hP3 : ∀ k, evalState hd .P (List.replicate k symA) = .P := fun k => by
      induction k with | zero => rfl | succ k ih => simpa [List.replicate_succ, evalState, symA, stepState] using ih
    rw [evalState_append, evalState_append, hP3 (3 * mPar d)]; exact nonP_to_A hd (.I 0 (mPar_pos hd).1) (by intro h; cases h)
  · obtain ⟨x, hx, hA⟩ := nonP_to_A hd s hP; rw [evalState_append, evalState_append, hA]; exact nonP_to_A hd (.S (fJump d x) (fJump_bounds hd hx).1 (fJump_bounds hd hx).2) (by intro h; cases h)
private def resetStepWord (d : Nat) : List (Fin 2) := [symB] ++ List.replicate (mPar d - rPar d) symA
private theorem resetStep_A {d : Nat} (hd : 1 ≤ d) (x : Nat) (hx : x < mPar d) : evalState hd (.A x hx) (resetStepWord d) = .A (fJump d x - rPar d) (by have := fJump_bounds hd hx; omega) := by
  have fb := fJump_bounds hd hx; unfold resetStepWord; rw [evalState_append]; change evalState hd (.S (fJump d x) fb.1 fb.2) _ = _
  rw [show List.replicate (mPar d - rPar d) symA = List.replicate (mPar d - fJump d x) symA ++ List.replicate (fJump d x - rPar d) symA from by
      rw [← rep_add]; congr 1; omega, evalState_append, iterA_S_wrap hd (fJump d x) fb.1 fb.2]
  exact (iterA_A hd (fJump d x - rPar d) 0 (mPar_pos hd).1 (by omega)).trans (state_A_eq (by omega) _ _)
private def iterWord (k : Nat) (u : List (Fin 2)) : List (Fin 2) := match k with | 0 => [] | k + 1 => u ++ iterWord k u
private theorem resetIter_A {d : Nat} (hd : 1 ≤ d) : ∀ (k x : Nat) (hx : x < mPar d), x ≤ k → evalState hd (.A x hx) (iterWord k (resetStepWord d)) = .A 0 (mPar_pos hd).1
  | 0, x, hx, _ => state_A_eq (by omega) hx _
  | k + 1, x, hx, _ => by
    unfold iterWord; rw [evalState_append, resetStep_A hd x hx]; by_cases hx0 : x = 0
    · subst hx0; have hz : fJump d 0 - rPar d = 0 := by rw [fJump_zero, Nat.sub_self]
      exact (congrArg (fun st => evalState hd st (iterWord k (resetStepWord d))) (state_A_eq hz _ (mPar_pos hd).1)).trans
        (resetIter_A hd k 0 (mPar_pos hd).1 (Nat.zero_le _))
    · have := fJump_sub_rPar_lt hd (by omega) hx; exact resetIter_A hd k (fJump d x - rPar d) (by have := fJump_bounds hd hx; omega) (by omega)
theorem M_d_star_synchronizing (d : Nat) (hd : 1 ≤ d) : Synchronizing (M_d_star d hd) := by let w3 := List.replicate (3 * mPar d) symA; refine ⟨((w3 ++ [symB]) ++ w3) ++ iterWord (mPar d) (resetStepWord d), encodeState (.A 0 (mPar_pos hd).1), fun q => ?_⟩; rw [← encode_decodeState hd q, eval_M_d_star_encode, evalState_append]; obtain ⟨x, hx, hA⟩ := all_to_A hd (decodeState hd q); rw [hA, resetIter_A hd (mPar d) x hx (by omega)]
end Research
