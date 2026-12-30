import Research.A0242_SharpRidgeClockAutomaton
/-! # Epoch 9 Shard 2 (`A0243_SubBellmanCoreInequalities`): Pair Invariant `Inv_d`, Potentials `p_ss`, `p_a0a`, `p_as`, `p_aa`, and All `{A, S}` Step & Wraparound Sub-Bellman Inequalities -/
namespace Research
def isIE {d : Nat} : State d → Option Nat | .I i _ => some i | .E i _ => some i | _ => none
def Inv_d {d : Nat} (s1 s2 : State d) : Prop := ∀ x y, isIE s1 = some x → isIE s2 = some y → x = y
theorem Inv_d_refl {d : Nat} (s : State d) : Inv_d s s := fun _ _ h1 h2 => by rw [h1] at h2; injection h2
theorem Inv_d_P_left {d : Nat} (s : State d) : Inv_d .P s := fun _ _ h1 _ => by cases h1
theorem Inv_d_symm {d : Nat} {s1 s2 : State d} (h : Inv_d s1 s2) : Inv_d s2 s1 := fun x y h1 h2 => (h y x h2 h1).symm
theorem Inv_d_step {d : Nat} (hd1 : 1 ≤ d) (s1 s2 : State d) (isB : Bool) (h : Inv_d s1 s2) : Inv_d (stepState hd1 s1 isB) (stepState hd1 s2 isB) := by
  intro x y h1 h2; cases isB <;> cases s1 <;> cases s2 <;> dsimp only [stepState] at h1 h2 <;>
    (repeat split at h1) <;> (repeat split at h2) <;> simp only [isIE] at h1 h2
  all_goals try contradiction
  all_goals injection h1 with hx; injection h2 with hy; first | omega | (have := h _ _ rfl rfl; omega)
def stepIdx (d x : Nat) : Nat := if x + 1 < mPar d then x + 1 else 0
def p_ss_ord (d p q : Nat) : Nat := min (bMax d) (min ((mPar d - p) + 1 + (q - p - 1) * wLap d) ((mPar d - q) + 1 + ((p - rPar d) + (mPar d - q)) * wLap d))
def p_ss (d p q : Nat) : Nat := if p = q then 0 else if p < q then p_ss_ord d p q else p_ss_ord d q p
def p_a0a (d z : Nat) : Nat := if z = 0 ∨ mPar d ≤ z then 0 else min (bMax d) (min (1 + (z - 1) * wLap d) ((mPar d - z) + 1 + (mPar d - z - 1) * wLap d))
def p_as (d x y : Nat) : Nat :=
  let base := min (bMax d) (1 + p_ss d (fJump d x) y)
  if x ≤ y then min (if y < fJump d x then min base ((mPar d - x) - (y - x + 1) * lPar d + 2) else base) ((mPar d - y) + p_a0a d (x + mPar d - y)) else min base (min ((mPar d - x) + 1 + (y + mPar d - x - rPar d) * wLap d) ((mPar d - y) + p_a0a d (x - y)))
def p_aa_ord (d x y : Nat) : Nat :=
  let base := min (bMax d) (min (1 + p_ss d (fJump d x) (fJump d y)) ((mPar d - y) + p_a0a d (x + mPar d - y))); let ko := (mPar d - x) % lPar d
  if 1 ≤ ko ∧ ko < mPar d - y then min base (ko + 1 + p_ss d (fJump d x + ko) (fJump d (y + ko))) else base
def p_aa (d x y : Nat) : Nat := if x = y then 0 else if x < y then p_aa_ord d x y else p_aa_ord d y x
theorem le_k_add_min {k u a b : Nat} (ha : u ≤ k + a) (hb : u ≤ k + b) : u ≤ k + min a b := by rw [Nat.min_def]; split <;> omega
theorem p_ss_symm (d p q : Nat) : p_ss d p q = p_ss d q p := by unfold p_ss; by_cases h1 : p = q; (subst h1; simp); rw [if_neg h1, if_neg (Ne.symm h1)]; by_cases h2 : p < q; (rw [if_pos h2, if_neg (by omega)]); rw [if_neg h2, if_pos (by omega)]
theorem p_aa_symm (d x y : Nat) : p_aa d x y = p_aa d y x := by unfold p_aa; by_cases h1 : x = y; (subst h1; simp); rw [if_neg h1, if_neg (Ne.symm h1)]; by_cases h2 : x < y; (rw [if_pos h2, if_neg (by omega)]); rw [if_neg h2, if_pos (by omega)]
theorem p_ss_le_bMax (d p q : Nat) : p_ss d p q ≤ bMax d := by unfold p_ss p_ss_ord; split; (exact Nat.zero_le _); split <;> exact Nat.min_le_left _ _
theorem p_a0a_le_bMax (d z : Nat) : p_a0a d z ≤ bMax d := by unfold p_a0a; split; (exact Nat.zero_le _); exact Nat.min_le_left _ _
theorem p_as_le_bMax (d x y : Nat) : p_as d x y ≤ bMax d := by unfold p_as; dsimp; split; (· refine Nat.le_trans (Nat.min_le_left _ _) ?_; split; (exact Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _)); exact Nat.min_le_left _ _); (· exact Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _))
theorem p_aa_le_bMax (d x y : Nat) : p_aa d x y ≤ bMax d := by
  have ho : ∀ u v, p_aa_ord d u v ≤ bMax d := fun u v => by
    unfold p_aa_ord; dsimp; split; (exact Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _)); exact Nat.min_le_left _ _
  unfold p_aa; split; (exact Nat.zero_le _); split <;> exact ho _ _
theorem p_a0a_le_c1 {d z : Nat} (hz1 : 1 ≤ z) (hz2 : z < mPar d) : p_a0a d z ≤ 1 + (z - 1) * wLap d := by unfold p_a0a; rw [if_neg (by omega)]; exact Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)
theorem p_a0a_le_c2 {d z : Nat} (hz1 : 1 ≤ z) (hz2 : z < mPar d) : p_a0a d z ≤ (mPar d - z) + 1 + (mPar d - z - 1) * wLap d := by unfold p_a0a; rw [if_neg (by omega)]; exact Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _)
theorem subBellman_AS_b (d x y : Nat) : p_as d x y ≤ 1 + p_ss d (fJump d x) y := by unfold p_as; dsimp; split; (· refine Nat.le_trans (Nat.min_le_left _ _) ?_; split; (exact Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_right _ _)); exact Nat.min_le_right _ _); (· exact Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_right _ _))
theorem subBellman_AA_b {d x y : Nat} (hne : x ≠ y) : p_aa d x y ≤ 1 + p_ss d (fJump d x) (fJump d y) := by
  have ho : ∀ u v, p_aa_ord d u v ≤ 1 + p_ss d (fJump d u) (fJump d v) := fun u v => by
    unfold p_aa_ord; dsimp; split; (· exact Nat.le_trans (Nat.min_le_left _ _) (Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _))); (· exact Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _))
  unfold p_aa; rw [if_neg hne]; split; (exact ho x y); rw [p_ss_symm]; exact ho y x
theorem p_ss_ord_shift {d p q : Nat} (k : Nat) (hrp : rPar d ≤ p) (hlt : p < q) (hq : q + k < mPar d) : p_ss_ord d p q ≤ k + p_ss_ord d (p + k) (q + k) := by
  have hb : p_ss_ord d p q ≤ bMax d := Nat.min_le_left _ _; have hc1 : p_ss_ord d p q ≤ (mPar d - p) + 1 + (q - p - 1) * wLap d := Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _); have hc2 : p_ss_ord d p q ≤ (mPar d - q) + 1 + ((p - rPar d) + (mPar d - q)) * wLap d := Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _); unfold p_ss_ord; refine le_k_add_min (by omega) (le_k_add_min ?_ ?_); (· rw [show (q + k) - (p + k) - 1 = q - p - 1 from by omega]; omega); (· rw [show ((p + k) - rPar d) + (mPar d - (q + k)) = (p - rPar d) + (mPar d - q) from by omega]; omega)
theorem p_ss_shift {d p q : Nat} (k : Nat) (hrp : rPar d ≤ p) (hrq : rPar d ≤ q) (hp : p + k < mPar d) (hq : q + k < mPar d) : p_ss d p q ≤ k + p_ss d (p + k) (q + k) := by unfold p_ss; by_cases heq : p = q; (subst heq; simp); rw [if_neg heq, if_neg (by omega : p + k ≠ q + k)]; by_cases hlt : p < q; (· rw [if_pos hlt, if_pos (by omega : p + k < q + k)]; exact p_ss_ord_shift k hrp hlt hq); (· rw [if_neg hlt, if_neg (by omega : ¬ p + k < q + k)]; exact p_ss_ord_shift k hrq (by omega) hp)
theorem subBellman_SS_a {d p q : Nat} (hd : 3 ≤ d) (hrp : rPar d ≤ p) (hlt : p < q) (hq : q < mPar d) : if q + 1 < mPar d then p_ss d p q ≤ 1 + p_ss d (p + 1) (q + 1) else p_ss d p q ≤ 1 + p_as d 0 (p + 1) := by
  split; · next hq1 => exact p_ss_shift 1 hrp (by omega) (by omega) hq1
  · next hq1 =>
    have hqm : q = mPar d - 1 := (by omega); subst hqm; have hb := p_ss_le_bMax d p (mPar d - 1); have ho : p_ss d p (mPar d - 1) = p_ss_ord d p (mPar d - 1) := (by unfold p_ss; rw [if_neg (by omega), if_pos hlt]); have hc1 : p_ss d p (mPar d - 1) ≤ (mPar d - p) + 1 + (mPar d - 1 - p - 1) * wLap d := by rw [ho]; exact Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)
    have hc2 : p_ss d p (mPar d - 1) ≤ 2 + ((p - rPar d) + 1) * wLap d := (by rw [ho]; have h1 : p_ss_ord d p (mPar d - 1) ≤ (mPar d - (mPar d - 1)) + 1 + ((p - rPar d) + (mPar d - (mPar d - 1))) * wLap d := Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _); rw [show mPar d - (mPar d - 1) = 1 from by omega] at h1; omega); unfold p_as; dsimp; rw [fJump_zero, if_neg (by omega : ¬ p + 1 < rPar d)]; refine le_k_add_min (le_k_add_min (by omega) ?_) ?_
    · rw [show p_ss d (rPar d) (p + 1) = p_ss_ord d (rPar d) (p + 1) from by unfold p_ss; rw [if_neg (by omega), if_pos (by omega)], ← Nat.add_assoc]; unfold p_ss_ord; refine le_k_add_min (by omega) (le_k_add_min ?_ ?_); (· rw [show (p + 1) - rPar d - 1 = p - rPar d from by omega]; have hw := (wLap_ge_lPar hd).2.2; have hsm : ((p - rPar d) + 1) * wLap d = (p - rPar d) * wLap d + wLap d := Nat.succ_mul _ _; omega); (· have := Nat.mul_le_mul_right (wLap d) (by omega : mPar d - 1 - p - 1 ≤ rPar d - rPar d + (mPar d - (p + 1))); omega)
    · unfold p_a0a; rw [if_neg (by omega), ← Nat.add_assoc]; refine le_k_add_min (by omega) (le_k_add_min ?_ ?_); (· rw [show 0 + mPar d - (p + 1) - 1 = mPar d - 1 - p - 1 from by omega]; omega); (· have hrp1 : 1 ≤ rPar d := (by unfold rPar; omega); have := Nat.mul_le_mul_right (wLap d) (by omega : (p - rPar d) + 1 ≤ mPar d - (0 + mPar d - (p + 1)) - 1); omega)
theorem subBellman_AA_wrap {d z : Nat} (hd : 3 ≤ d) (hz1 : 1 ≤ z) (hz2 : z < mPar d) : min (bMax d) (1 + p_a0a d z) ≤ 1 + p_aa d 0 z := by
  have hbm : bMax d = d * wLap d + 2 := rfl; have hb : min (bMax d) (1 + p_a0a d z) ≤ bMax d := Nat.min_le_left _ _; have ha : min (bMax d) (1 + p_a0a d z) ≤ 1 + p_a0a d z := Nat.min_le_right _ _; have ha1 := p_a0a_le_c1 hz1 hz2; have ha2 := p_a0a_le_c2 hz1 hz2; unfold p_aa p_aa_ord; dsimp; rw [if_neg (by omega : 0 ≠ z), if_pos (by omega : 0 < z)]; rw [show mPar d % lPar d = 0 from by simp [mPar, Nat.mul_mod_left], if_neg (by omega)]; refine le_k_add_min (by omega) (le_k_add_min ?_ ?_)
  · rw [fJump_zero]; by_cases hz_1 : z = 1
    · subst hz_1; rw [fJump_small (by omega) (by omega) (by unfold lPar; omega)]; simp [p_ss]; omega
    · by_cases hzl : z ≤ lPar d
      · rw [fJump_small (by omega) hz1 hzl, show p_ss d (rPar d) (rPar d + (z - 1)) = p_ss_ord d (rPar d) (rPar d + (z - 1)) from by
            unfold p_ss; rw [if_neg (by omega), if_pos (by omega)], ← Nat.add_assoc]; unfold p_ss_ord
        refine le_k_add_min (by omega) (le_k_add_min ?_ ?_)
        · rw [show (rPar d + (z - 1)) - rPar d - 1 = z - 2 from by omega]; have hw := (wLap_ge_lPar hd).2.2; have h := Nat.succ_mul (z - 2) (wLap d); rw [show (z - 2).succ = z - 1 from by omega] at h; omega
        · have hge_d : d ≤ mPar d - (rPar d + (z - 1)) := by
            unfold lPar at hzl; unfold mPar rPar lPar; have := Nat.mul_le_mul_left (3 * d) (by omega : 4 ≤ d + 1); omega
          have := Nat.mul_le_mul_right (wLap d) (by omega : d ≤ (rPar d - rPar d) + (mPar d - (rPar d + (z - 1)))); omega
      · have hge := fJump_ge_rPar_add_d (by omega) hz2; have hfb := fJump_bounds (by omega) hz2
        rw [show p_ss d (rPar d) (fJump d z) = p_ss_ord d (rPar d) (fJump d z) from by
            unfold p_ss; rw [if_neg (by omega), if_pos (by omega)], ← Nat.add_assoc]; unfold p_ss_ord
        refine le_k_add_min (by omega) (le_k_add_min ?_ ?_); (· have hw := (wLap_ge_lPar hd).2.2; have h := Nat.succ_mul (d - 1) (wLap d); rw [show (d - 1).succ = d from by omega] at h; have := Nat.mul_le_mul_right (wLap d) (by omega : d - 1 ≤ fJump d z - rPar d - 1); omega); (· by_cases hmz : lPar d ≤ mPar d - z; (· have := mPar_sub_fJump_ge_d hmz; have := Nat.mul_le_mul_right (wLap d) (by omega : d ≤ (rPar d - rPar d) + (mPar d - fJump d z)); omega); (· rw [show fJump d z = z from by unfold fJump; rw [Nat.div_eq_of_lt (by omega)]; omega]; have := Nat.mul_le_mul_right (wLap d) (by omega : mPar d - z - 1 ≤ (rPar d - rPar d) + (mPar d - z)); omega))
  · have hrhs : p_a0a d (0 + mPar d - z) = min (bMax d) (min (1 + (mPar d - z - 1) * wLap d) (z + 1 + (z - 1) * wLap d)) := by
      unfold p_a0a; rw [if_neg (by omega), show 0 + mPar d - z - 1 = mPar d - z - 1 from by omega, show mPar d - (0 + mPar d - z) = z from by omega]
    rw [hrhs, ← Nat.add_assoc]; exact le_k_add_min (by omega) (le_k_add_min (by omega) (by omega))
theorem subBellman_AA_a {d x y : Nat} (hd : 3 ≤ d) (hlt : x < y) (hy : y < mPar d) : p_aa d x y ≤ 1 + p_aa d (stepIdx d x) (stepIdx d y) := by
  have hbm : bMax d = d * wLap d + 2 := rfl; have hb := p_aa_le_bMax d x y; have ho_lhs : p_aa d x y = p_aa_ord d x y := (by unfold p_aa; rw [if_neg (by omega), if_pos hlt]); have h1 : p_aa d x y ≤ 1 + p_ss d (fJump d x) (fJump d y) := subBellman_AA_b (by omega); have hw : p_aa d x y ≤ (mPar d - y) + p_a0a d (x + mPar d - y) := (by rw [ho_lhs]; unfold p_aa_ord; dsimp; split; (· exact Nat.le_trans (Nat.min_le_left _ _) (Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _))); (· exact Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _))); by_cases hy1 : y + 1 < mPar d
  · have hx1 : x + 1 < mPar d := (by omega); have hko_lhs : 1 ≤ (mPar d - x) % lPar d ∧ (mPar d - x) % lPar d < mPar d - y → p_aa d x y ≤ (mPar d - x) % lPar d + 1 + p_ss d (fJump d x + (mPar d - x) % lPar d) (fJump d (y + (mPar d - x) % lPar d)) := (by intro hc; rw [ho_lhs]; unfold p_aa_ord; dsimp; rw [if_pos hc]; exact Nat.min_le_right _ _); rw [show stepIdx d x = x + 1 from if_pos hx1, show stepIdx d y = y + 1 from if_pos hy1, show p_aa d (x + 1) (y + 1) = p_aa_ord d (x + 1) (y + 1) from by unfold p_aa; rw [if_neg (by omega), if_pos (by omega)]]
    have hbase : p_aa d x y ≤ 1 + min (bMax d) (min (1 + p_ss d (fJump d (x + 1)) (fJump d (y + 1))) ((mPar d - (y + 1)) + p_a0a d ((x + 1) + mPar d - (y + 1)))) := by
      refine le_k_add_min (by omega) (le_k_add_min ?_ ?_)
      · by_cases hmx : (mPar d - x) % lPar d = 0
        · rw [(fJump_step_eq hx1 hmx).1]; by_cases hmy : (mPar d - y) % lPar d = 0; (rw [(fJump_step_eq hy1 hmy).1]; omega); have hfy1 := (fJump_bounds (by omega) hy1).2; rw [(fJump_step_ne hy1 hmy).1] at hfy1 ⊢; have hmono := fJump_mono (by omega : x ≤ y) hy; have hfx := (fJump_bounds (by omega) (by omega : x < mPar d)).1
          rw [show p_ss d (fJump d x) (fJump d y + 1) = p_ss_ord d (fJump d x) (fJump d y + 1) from by
            unfold p_ss; rw [if_neg (by omega), if_pos (by omega)], ← Nat.add_assoc]; unfold p_ss_ord
          refine le_k_add_min (by omega) (le_k_add_min ?_ ?_)
          · by_cases hfeq : fJump d x = fJump d y; (rw [hfeq] at h1; simp [p_ss] at h1; omega); have hc1_le : p_ss d (fJump d x) (fJump d y) ≤ (mPar d - fJump d x) + 1 + (fJump d y - fJump d x - 1) * wLap d := (by unfold p_ss; rw [if_neg hfeq, if_pos (by omega)]; exact Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)); have := Nat.mul_le_mul_right (wLap d) (by omega : fJump d y - fJump d x - 1 ≤ (fJump d y + 1) - fJump d x - 1); omega
          · by_cases hx0 : x = 0
            · subst hx0; rw [fJump_zero]; by_cases hmd : lPar d ≤ mPar d - (y + 1)
              · have := mPar_sub_fJump_ge_d hmd; rw [(fJump_step_ne hy1 hmy).1] at this; have := Nat.mul_le_mul_right (wLap d) (by omega : d ≤ (rPar d - rPar d) + (mPar d - (fJump d y + 1))); omega
              · have hfy_eq : fJump d (y + 1) = y + 1 := (by unfold fJump; rw [Nat.div_eq_of_lt (by omega), Nat.add_zero]); rw [(fJump_step_ne hy1 hmy).1] at hfy_eq; have hrp_pos : 0 < rPar d := (by unfold rPar; omega); have ha0 := p_a0a_le_c1 (d := d) (z := 0 + mPar d - y) (by omega) (by omega); rw [show 0 + mPar d - y - 1 = mPar d - y - 1 from by omega] at ha0; rw [hfy_eq]; have := Nat.mul_le_mul_right (wLap d) (by omega : mPar d - y - 1 ≤ (rPar d - rPar d) + (mPar d - (y + 1))); omega
            · have hge := fJump_ge_rPar_add_d (mod_zero_pos_ge_lPar (by omega) (by omega) hmx) (by omega); have := Nat.mul_le_mul_right (wLap d) (by omega : d ≤ (fJump d x - rPar d) + (mPar d - (fJump d y + 1))); omega
        · have hfx1 := (fJump_bounds (by omega) hx1).2; rw [(fJump_step_ne hx1 hmx).1] at hfx1 ⊢; by_cases hmy : (mPar d - y) % lPar d = 0
          · rw [(fJump_step_eq hy1 hmy).1]; have hko_lt : (mPar d - x) % lPar d < lPar d := Nat.mod_lt _ (Nat.succ_pos d); have hmy_ge := (fJump_step_eq hy1 hmy).2.2; have hko_val := hko_lhs ⟨by omega, by omega⟩; have hyko := fJump_add_of_mod_zero hy hmy (by omega) hko_lt
            by_cases hko1 : (mPar d - x) % lPar d = 1; (rw [hko1, (fJump_step_eq hy1 hmy).1] at hko_val; omega); have hmono : fJump d (x + (mPar d - x) % lPar d) ≤ fJump d y := fJump_mono (x_add_ko_le_y hlt hy hmy) hy; have hfxko : fJump d (x + (mPar d - x) % lPar d) = fJump d x + (mPar d - x) % lPar d := by unfold fJump; have hpos : 0 < lPar d := (by unfold lPar; omega); have hdm := (Nat.div_add_mod (mPar d - x) (lPar d)).symm; have heq : mPar d - (x + (mPar d - x) % lPar d) = ((mPar d - x) / lPar d) * lPar d := (by have : lPar d * ((mPar d - x) / lPar d) = ((mPar d - x) / lPar d) * lPar d := Nat.mul_comm _ _; omega); rw [heq, Nat.mul_div_cancel _ hpos]; omega
            rw [show p_ss d (fJump d x + (mPar d - x) % lPar d) (fJump d (y + (mPar d - x) % lPar d)) = p_ss_ord d (fJump d x + (mPar d - x) % lPar d) (fJump d (y + (mPar d - x) % lPar d)) from by
              unfold p_ss; rw [if_neg (by omega), if_pos (by omega)]] at hko_val
            rw [show p_ss d (fJump d x + 1) (fJump d y) = p_ss_ord d (fJump d x + 1) (fJump d y) from by
              unfold p_ss; rw [if_neg (by omega), if_pos (by omega)], ← Nat.add_assoc]; unfold p_ss_ord
            have hfbx := fJump_bounds (by omega) (by omega : x < mPar d); have hfby := fJump_bounds (by omega) hy; refine le_k_add_min (by omega) (le_k_add_min ?_ ?_)
            · have h1' : p_ss_ord d (fJump d x + (mPar d - x) % lPar d) (fJump d (y + (mPar d - x) % lPar d)) ≤
                  (mPar d - (fJump d x + (mPar d - x) % lPar d)) + 1 +
                    (fJump d (y + (mPar d - x) % lPar d) - (fJump d x + (mPar d - x) % lPar d) - 1) * wLap d :=
                Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)
              rw [show fJump d (y + (mPar d - x) % lPar d) - (fJump d x + (mPar d - x) % lPar d) - 1 = fJump d y - (fJump d x + 1) - 1 from by omega] at h1'; omega
            · have h2' : p_ss_ord d (fJump d x + (mPar d - x) % lPar d) (fJump d (y + (mPar d - x) % lPar d)) ≤
                  (mPar d - fJump d (y + (mPar d - x) % lPar d)) + 1 +
                    ((fJump d x + (mPar d - x) % lPar d - rPar d) + (mPar d - fJump d (y + (mPar d - x) % lPar d))) * wLap d :=
                Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _)
              have hfbyko := (fJump_bounds (by omega) hyko.1).2; rw [hyko.2] at hfbyko h2' hko_val; rw [show (fJump d x + (mPar d - x) % lPar d - rPar d) + (mPar d - (fJump d y + (mPar d - x) % lPar d - 1)) = (fJump d x + 1 - rPar d) + (mPar d - fJump d y) from by omega] at h2'; omega
          · have hfy1 := (fJump_bounds (by omega) hy1).2; rw [(fJump_step_ne hy1 hmy).1] at hfy1 ⊢; have := p_ss_shift 1 (fJump_bounds (by omega) (by omega)).1 (fJump_bounds (by omega) hy).1 hfx1 hfy1; omega
      · rw [show (x + 1) + mPar d - (y + 1) = x + mPar d - y from by omega]; omega
    unfold p_aa_ord; dsimp; split
    · next hko' =>
      refine le_k_add_min hbase ?_; by_cases hmx : (mPar d - x) % lPar d = 0
      · have hfe := fJump_step_eq hx1 hmx; rw [hfe.2.1] at hko'; rw [hfe.1, hfe.2.1]; have hyL : y + lPar d < mPar d := (by unfold lPar; omega); rw [show y + 1 + d = y + lPar d from by unfold lPar; omega, fJump_add_lPar hyL]; have hfy_d : fJump d y + d < mPar d := (by have := (fJump_bounds (by omega) hyL).2; rwa [fJump_add_lPar hyL] at this); have hfx_d : fJump d x + d < mPar d := (by have := fJump_mono (by omega : x ≤ y) hy; omega); have := p_ss_shift d (fJump_bounds (by omega) (by omega)).1 (fJump_bounds (by omega) hy).1 hfx_d hfy_d; omega
      · have hfn := fJump_step_ne hx1 hmx; rw [hfn.2] at hko'; rw [hfn.1, hfn.2]; have hko_val := hko_lhs ⟨by omega, by omega⟩
        rw [show fJump d x + 1 + ((mPar d - x) % lPar d - 1) = fJump d x + (mPar d - x) % lPar d from by omega, show y + 1 + ((mPar d - x) % lPar d - 1) = y + (mPar d - x) % lPar d from by omega]; omega
    · exact hbase
  · have hym : y = mPar d - 1 := (by omega); subst hym; rw [show stepIdx d x = x + 1 from if_pos (by omega), show stepIdx d (mPar d - 1) = 0 from if_neg hy1, p_aa_symm d (x + 1) 0]; have hmin : p_aa d x (mPar d - 1) ≤ min (bMax d) (1 + p_a0a d (x + 1)) := (by rw [Nat.min_def]; split; (exact hb); rw [show x + mPar d - (mPar d - 1) = x + 1 from by omega] at hw; omega); exact Nat.le_trans hmin (subBellman_AA_wrap hd (by omega) (by omega))
theorem subBellman_AS_a {d x y : Nat} (hd : 3 ≤ d) (hx : x < mPar d) (hry : rPar d ≤ y) (hy : y < mPar d) : if y + 1 < mPar d then p_as d x y ≤ 1 + p_as d (stepIdx d x) (y + 1) else p_as d x y ≤ 1 + p_aa d (stepIdx d x) 0 := by
  have hbm : bMax d = d * wLap d + 2 := rfl; have hb := p_as_le_bMax d x y; have h1 := subBellman_AS_b d x y; have hrp_pos : 0 < rPar d := (by unfold rPar; omega); split
  · next hy1 =>
    by_cases hx1 : x + 1 < mPar d
    · rw [show stepIdx d x = x + 1 from if_pos hx1]; by_cases hxy : x ≤ y
      · have hw : p_as d x y ≤ (mPar d - y) + p_a0a d (x + mPar d - y) := by unfold p_as; dsimp; rw [if_pos hxy]; exact Nat.min_le_right _ _
        have hk0 : y < fJump d x → p_as d x y ≤ (mPar d - x) - (y - x + 1) * lPar d + 2 := fun hfj => by
          unfold p_as; dsimp; rw [if_pos hxy, if_pos hfj]; exact Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_right _ _)
        have hbase : p_as d x y ≤ 1 + min (bMax d) (1 + p_ss d (fJump d (x + 1)) (y + 1)) := by
          refine le_k_add_min (by omega) ?_; by_cases hmx : (mPar d - x) % lPar d = 0
          · have hfe := fJump_step_eq hx1 hmx; rw [hfe.1]; have hmd := mPar_sub_fJump_ge_d hfe.2.2; by_cases hfj : y < fJump d x
            · have hk0v := hk0 hfj; have hdm := (Nat.div_add_mod (mPar d - x) (lPar d)).symm; have hfj_eq : mPar d - x = (fJump d x - x) * lPar d := (by unfold fJump; rw [Nat.add_sub_cancel_left]; rw [Nat.mul_comm] at hdm; omega); rw [show (mPar d - x) - (y - x + 1) * lPar d = (fJump d x - (y + 1)) * lPar d from by rw [hfj_eq, ← Nat.sub_mul]; congr 1; omega] at hk0v; by_cases hyeq : y + 1 = fJump d x; (rw [hyeq] at hk0v ⊢; simp [p_ss] at hk0v ⊢; omega)
              rw [show p_ss d (fJump d x) (y + 1) = p_ss_ord d (y + 1) (fJump d x) from by
                rw [p_ss_symm]; unfold p_ss; rw [if_neg (by omega), if_pos (by omega)], ← Nat.add_assoc]; unfold p_ss_ord
              refine le_k_add_min (by omega) (le_k_add_min ?_ ?_)
              · have hu_mul : (fJump d x - (y + 1)) * lPar d = (fJump d x - (y + 1) - 1) * lPar d + lPar d := by
                  have h := Nat.succ_mul (fJump d x - (y + 1) - 1) (lPar d); rw [show (fJump d x - (y + 1) - 1).succ = fJump d x - (y + 1) from by omega] at h; exact h
                have hlw := Nat.mul_le_mul_left (fJump d x - (y + 1) - 1) (wLap_ge_lPar hd).1; have hfbx := (fJump_bounds (by omega) hx).2; have : lPar d = d + 1 := rfl; omega
              · have := Nat.mul_le_mul_right (wLap d) (by omega : d ≤ ((y + 1) - rPar d) + (mPar d - fJump d x)); omega
            · rw [show p_ss d (fJump d x) (y + 1) = p_ss_ord d (fJump d x) (y + 1) from by
                unfold p_ss; rw [if_neg (by omega), if_pos (by omega)], ← Nat.add_assoc]; unfold p_ss_ord
              refine le_k_add_min (by omega) (le_k_add_min ?_ ?_)
              · by_cases hfeq : fJump d x = y; (rw [hfeq] at h1; simp [p_ss] at h1; omega); have hc1 : p_ss d (fJump d x) y ≤ (mPar d - fJump d x) + 1 + (y - fJump d x - 1) * wLap d := (by unfold p_ss; rw [if_neg hfeq, if_pos (by omega)]; exact Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)); have := Nat.mul_le_mul_right (wLap d) (by omega : y - fJump d x - 1 ≤ (y + 1) - fJump d x - 1); omega
              · by_cases hx0 : x = 0; (· subst hx0; rw [fJump_zero]; have ha0 := p_a0a_le_c1 (d := d) (z := 0 + mPar d - y) (by omega) (by omega); rw [show 0 + mPar d - y - 1 = mPar d - y - 1 from by omega] at ha0; have := Nat.mul_le_mul_right (wLap d) (by omega : mPar d - y - 1 ≤ (rPar d - rPar d) + (mPar d - (y + 1))); omega); (· have hge := fJump_ge_rPar_add_d (mod_zero_pos_ge_lPar (by omega) hx hmx) hx; have := Nat.mul_le_mul_right (wLap d) (by omega : d ≤ (fJump d x - rPar d) + (mPar d - (y + 1))); omega)
          · have hfx1 := (fJump_bounds (by omega) hx1).2; rw [(fJump_step_ne hx1 hmx).1] at hfx1 ⊢; have := p_ss_shift 1 (fJump_bounds (by omega) hx).1 hry hfx1 hy1; omega
        have hrhs_as : p_as d (x + 1) (y + 1) = min (if y + 1 < fJump d (x + 1) then min (min (bMax d) (1 + p_ss d (fJump d (x + 1)) (y + 1))) ((mPar d - (x + 1)) - ((y + 1) - (x + 1) + 1) * lPar d + 2) else min (bMax d) (1 + p_ss d (fJump d (x + 1)) (y + 1))) ((mPar d - (y + 1)) + p_a0a d ((x + 1) + mPar d - (y + 1))) := (by unfold p_as; dsimp; rw [if_pos (by omega : x + 1 ≤ y + 1)]); rw [hrhs_as]; refine le_k_add_min ?_ ?_
        · split; · next hfj1 =>
            refine le_k_add_min hbase ?_; have hfj_le : fJump d (x + 1) ≤ fJump d x + 1 := (by by_cases hm : (mPar d - x) % lPar d = 0; (rw [(fJump_step_eq hx1 hm).1]; omega); rw [(fJump_step_ne hx1 hm).1]; exact Nat.le_refl _); have hk0v := hk0 (by omega); have hmul_le := mul_le_of_lt_div (Nat.succ_pos d) (by unfold fJump at hfj1; omega : y - x < (mPar d - (x + 1)) / lPar d); rw [show (y + 1) - (x + 1) + 1 = y - x + 1 from by omega]; omega
          · exact hbase
        · rw [show (x + 1) + mPar d - (y + 1) = x + mPar d - y from by omega]; omega
      · have hmid : p_as d x y ≤ (mPar d - x) + 1 + (y + mPar d - x - rPar d) * wLap d := by
          unfold p_as; dsimp; rw [if_neg hxy]; exact Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)
        have hw : p_as d x y ≤ (mPar d - y) + p_a0a d (x - y) := (by unfold p_as; dsimp; rw [if_neg hxy]; exact Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _)); have hrhs_as : p_as d (x + 1) (y + 1) = min (min (bMax d) (1 + p_ss d (fJump d (x + 1)) (y + 1))) (min ((mPar d - (x + 1)) + 1 + ((y + 1) + mPar d - (x + 1) - rPar d) * wLap d) ((mPar d - (y + 1)) + p_a0a d ((x + 1) - (y + 1)))) := (by unfold p_as; dsimp; rw [if_neg (by omega : ¬ x + 1 ≤ y + 1)]); rw [hrhs_as]; refine le_k_add_min (le_k_add_min (by omega) ?_) (le_k_add_min ?_ ?_)
        · by_cases hmx : (mPar d - x) % lPar d = 0
          · have hfe := fJump_step_eq hx1 hmx; rw [hfe.1]; have hmd := mPar_sub_fJump_ge_d hfe.2.2; have hfx_ge : x + 1 ≤ fJump d x := by unfold fJump; have := Nat.div_pos hfe.2.2 (Nat.succ_pos d); omega
            rw [show p_ss d (fJump d x) (y + 1) = p_ss_ord d (y + 1) (fJump d x) from by
              rw [p_ss_symm]; unfold p_ss; rw [if_neg (by omega), if_pos (by omega)], ← Nat.add_assoc]; unfold p_ss_ord
            refine le_k_add_min (by omega) (le_k_add_min ?_ ?_); (· have ha0 := p_a0a_le_c1 (d := d) (z := x - y) (by omega) (by omega); have := Nat.mul_le_mul_right (wLap d) (by omega : x - y - 1 ≤ fJump d x - (y + 1) - 1); omega); (· have := Nat.mul_le_mul_right (wLap d) (by omega : d ≤ ((y + 1) - rPar d) + (mPar d - fJump d x)); omega)
          · have hfx1 := (fJump_bounds (by omega) hx1).2; rw [(fJump_step_ne hx1 hmx).1] at hfx1 ⊢; have := p_ss_shift 1 (fJump_bounds (by omega) hx).1 hry hfx1 hy1; omega
        (· rw [show (y + 1) + mPar d - (x + 1) - rPar d = y + mPar d - x - rPar d from by omega]; omega); (· rw [show (x + 1) - (y + 1) = x - y from by omega]; omega)
    · have hxm : x = mPar d - 1 := (by omega); subst hxm; rw [show stepIdx d (mPar d - 1) = 0 from if_neg hx1]; have hmid : p_as d (mPar d - 1) y ≤ 2 + (y + 1 - rPar d) * wLap d := by have h : p_as d (mPar d - 1) y ≤ (mPar d - (mPar d - 1)) + 1 + (y + mPar d - (mPar d - 1) - rPar d) * wLap d := (by unfold p_as; dsimp; rw [if_neg (by omega)]; exact Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)); rw [show mPar d - (mPar d - 1) = 1 from by omega, show y + mPar d - (mPar d - 1) - rPar d = y + 1 - rPar d from by omega] at h; omega
      have hw : p_as d (mPar d - 1) y ≤ (mPar d - y) + p_a0a d (mPar d - 1 - y) := (by unfold p_as; dsimp; rw [if_neg (by omega)]; exact Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _)); have hrhs_as : p_as d 0 (y + 1) = min (min (bMax d) (1 + p_ss d (rPar d) (y + 1))) ((mPar d - (y + 1)) + p_a0a d (mPar d - (y + 1))) := (by unfold p_as; dsimp; rw [fJump_zero, if_neg (by omega : ¬ y + 1 < rPar d), Nat.zero_add]); rw [hrhs_as]; refine le_k_add_min (le_k_add_min (by omega) ?_) ?_
      · rw [show p_ss d (rPar d) (y + 1) = p_ss_ord d (rPar d) (y + 1) from by unfold p_ss; rw [if_neg (by omega), if_pos (by omega)], ← Nat.add_assoc]; unfold p_ss_ord; refine le_k_add_min (by omega) (le_k_add_min ?_ ?_); (· rw [show (y + 1) - rPar d - 1 = y - rPar d from by omega]; have hw_eq := (wLap_ge_lPar hd).2.2; have h := Nat.succ_mul (y - rPar d) (wLap d); rw [show (y - rPar d).succ = y + 1 - rPar d from by omega] at h; omega); (· have ha0 := p_a0a_le_c1 (d := d) (z := mPar d - 1 - y) (by omega) (by omega); have := Nat.mul_le_mul_right (wLap d) (by omega : mPar d - 1 - y - 1 ≤ (rPar d - rPar d) + (mPar d - (y + 1))); omega)
      · rw [show mPar d - (y + 1) = mPar d - 1 - y from by omega]; omega
  · next hy1 =>
    have hym : y = mPar d - 1 := (by omega); subst hym; have hw : p_as d x (mPar d - 1) ≤ 1 + p_a0a d (x + 1) := (by have h2 : p_as d x (mPar d - 1) ≤ (mPar d - (mPar d - 1)) + p_a0a d (x + mPar d - (mPar d - 1)) := (by unfold p_as; dsimp; rw [if_pos (by omega)]; exact Nat.min_le_right _ _); rw [show mPar d - (mPar d - 1) = 1 from by omega, show x + mPar d - (mPar d - 1) = x + 1 from by omega] at h2; exact h2); by_cases hx1 : x + 1 < mPar d
    (· rw [show stepIdx d x = x + 1 from if_pos hx1, p_aa_symm d (x + 1) 0]; have hmin : p_as d x (mPar d - 1) ≤ min (bMax d) (1 + p_a0a d (x + 1)) := (by rw [Nat.min_def]; split <;> omega); exact Nat.le_trans hmin (subBellman_AA_wrap hd (by omega) hx1)); (· have hxm : x = mPar d - 1 := (by omega); subst hxm; rw [show stepIdx d (mPar d - 1) = 0 from if_neg hx1]; have ha0 : p_a0a d (mPar d - 1 + 1) = 0 := (by unfold p_a0a; rw [if_pos (.inr (by omega))]); simp [p_aa]; omega)
end Research
