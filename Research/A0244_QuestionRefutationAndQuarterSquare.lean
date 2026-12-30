import Research.Proofs.A0013.Count
import Research.A0238_UniversalAutomatonFittingBridge
import Research.A0243_SubBellmanCoreInequalities
/-! # Epoch 9 Shard 3 (`A0244_QuestionRefutationAndQuarterSquare`): Full-Automaton Sub-Bellman Lift `Psi_inv`, Unconditional Refutation `not_question : ¬ Research.Question`, Trimmed-Funnel Domination, and `MaxCorankOneLetters` Word-Corank & Quarter-Square Laws -/
namespace Research
open Research.Proofs Research.A0179 Classical
inductive ASCore where | A (x : Nat) | S (y : Nat) deriving DecidableEq
def piCore (d : Nat) : State d → ASCore
  | .A x _ => .A x | .S y _ _ => .S y | .E i _ => if i = 0 then .S (mPar d - 1) else .A (i - 1) | _ => .A 0
def p_core (d : Nat) (c1 c2 : ASCore) : Nat :=
  if c1 = c2 then 0 else match c1, c2 with
    | .A x, .A y => p_aa d x y | .S p, .S q => p_ss d p q | .A x, .S y => p_as d x y | .S y, .A x => p_as d x y
theorem p_core_symm (d : Nat) (c1 c2 : ASCore) : p_core d c1 c2 = p_core d c2 c1 := by unfold p_core; by_cases h : c1 = c2; (subst h; simp); rw [if_neg h, if_neg (Ne.symm h)]; cases c1 <;> cases c2 <;> simp [p_aa_symm, p_ss_symm]
theorem p_core_le_bMax (d : Nat) (c1 c2 : ASCore) : p_core d c1 c2 ≤ bMax d := by unfold p_core; split; (exact Nat.zero_le _); cases c1 <;> cases c2 <;> simp [p_aa_le_bMax, p_ss_le_bMax, p_as_le_bMax]
def stepAS1 (d : Nat) : ASCore → ASCore | .A x => .A (stepIdx d x) | .S y => if y + 1 < mPar d then .S (y + 1) else .A 0
def iterAS (d : Nat) : Nat → ASCore → ASCore | 0, c => c | t + 1, c => iterAS d t (stepAS1 d c)
def p2 {d : Nat} (s1 s2 : State d) : Nat := if encodeState s1 = encodeState s2 then 0 else let q1 := piCore d s1; let q2 := piCore d s2; if q1 = q2 then 1 else p_core d q1 q2
theorem encodeState_inj {d : Nat} (hd1 : 1 ≤ d) {s1 s2 : State d} (h : encodeState s1 = encodeState s2) : s1 = s2 := by have := congrArg (decodeState hd1) h; rwa [decode_encodeState, decode_encodeState] at this
private theorem enc_ne {d : Nat} {s1 s2 : State d} (h : (encodeState s1).val ≠ (encodeState s2).val) : encodeState s1 ≠ encodeState s2 := fun he => h (congrArg Fin.val he)
theorem p2_symm {d : Nat} (s1 s2 : State d) : p2 s1 s2 = p2 s2 s1 := by unfold p2; by_cases h : encodeState s1 = encodeState s2; (rw [if_pos h, if_pos h.symm]); rw [if_neg h, if_neg (Ne.symm h)]; dsimp; by_cases hq : piCore d s1 = piCore d s2; (rw [if_pos hq, if_pos hq.symm]); rw [if_neg hq, if_neg (Ne.symm hq), p_core_symm]
theorem p_core_le_p2 {d : Nat} (hd1 : 1 ≤ d) (s1 s2 : State d) : p_core d (piCore d s1) (piCore d s2) ≤ p2 s1 s2 := by unfold p2; split; (next h => rw [encodeState_inj hd1 h]; simp [p_core]); dsimp; split; (next hq => rw [hq]; simp [p_core]); exact Nat.le_refl _
theorem p2_le_bMax {d : Nat} (s1 s2 : State d) : p2 s1 s2 ≤ bMax d := by unfold p2; split; (exact Nat.zero_le _); dsimp; split; (unfold bMax; omega); exact p_core_le_bMax d _ _
def Psi_inv {d : Nat} (s1 s2 : State d) : Nat :=
  if encodeState s1 = encodeState s2 then 0 else match s1, s2 with
    | .P, _ | _, .P => muP d | .I x _, .E _ _ | .E _ _, .I x _ => min (muP d) ((mPar d - x) + (mPar d - d) + p_aa d 0 d) | .I x _, s | s, .I x _ => min (muP d) ((mPar d - x) + p_core d (.A d) (iterAS d (mPar d - x) (piCore d s))) | .E x _, s | s, .E x _ => min (muP d) (min (p2 s1 s2) ((mPar d - x) + (mPar d - d) + p_core d (.A d) (iterAS d ((mPar d - x) + (mPar d - d)) (piCore d s)))) | _, _ => min (muP d) (p2 s1 s2)
theorem Psi_inv_symm {d : Nat} (s1 s2 : State d) (hinv : Inv_d s1 s2) : Psi_inv s1 s2 = Psi_inv s2 s1 := by unfold Psi_inv; by_cases he : encodeState s1 = encodeState s2; (rw [if_pos he, if_pos he.symm]); rw [if_neg he, if_neg (Ne.symm he)]; cases s1 <;> cases s2 <;> simp only [p2_symm]; all_goals (have hxy := hinv _ _ rfl rfl; subst hxy; rfl)
private theorem mPar_ge_linear {d : Nat} (hd : 3 ≤ d) : 4 * d + 6 ≤ mPar d := by have := Nat.mul_le_mul_left (3 * d) (by omega : 4 ≤ d + 1); unfold mPar rPar lPar; omega
private theorem mPar_sub_d_mod {d : Nat} (hd : 3 ≤ d) : (mPar d - d) % lPar d = 1 := by have hm : (d + 1) * (3 * d - 1) + (d + 1) = mPar d := (by rw [← Nat.mul_succ, show (3 * d - 1).succ = 3 * d from by omega]; unfold mPar rPar lPar; exact Nat.mul_comm _ _); rw [show mPar d - d = (d + 1) * (3 * d - 1) + 1 from by omega]; unfold lPar; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
private theorem iterAS_add (d a b : Nat) (c : ASCore) : iterAS d (a + b) c = iterAS d b (iterAS d a c) := by induction a generalizing c with | zero => simp [iterAS] | succ a ih => rw [Nat.succ_add]; exact ih (stepAS1 d c)
private theorem iterAS_A_lt {d : Nat} : ∀ (k x : Nat), x + k < mPar d → iterAS d k (.A x) = .A (x + k)
  | 0, _, _ => rfl
  | k + 1, x, hk => by change iterAS d k (.A (stepIdx d x)) = .A (x + (k + 1)); rw [show stepIdx d x = x + 1 from if_pos (by omega), iterAS_A_lt k (x + 1) (by omega)]; congr 1; omega
private theorem iterAS_A_wrap {d : Nat} (x : Nat) (hx : x < mPar d) : iterAS d (mPar d - x) (.A x) = .A 0 := by obtain ⟨k, hk⟩ : ∃ k, mPar d - x = k + 1 := ⟨mPar d - x - 1, by omega⟩; rw [hk, iterAS_add d k 1 (.A x), iterAS_A_lt k x (by omega)]; change ASCore.A (stepIdx d (x + k)) = .A 0; unfold stepIdx; rw [if_neg (by omega)]
private theorem iterAS_S_wrap {d : Nat} (y : Nat) (hy : y < mPar d) : iterAS d (mPar d - y) (.S y) = .A 0 := by
  obtain ⟨k, hk⟩ : ∃ k, mPar d - y = k + 1 := ⟨mPar d - y - 1, by omega⟩; have hS : ∀ (j z : Nat), z + j < mPar d → iterAS d j (.S z) = .S (z + j) := fun j => by
    induction j with | zero => intro _ _; rfl | succ j ih => intro z hj; change iterAS d j (if z + 1 < mPar d then .S (z + 1) else .A 0) = .S (z + (j + 1)); rw [if_pos (by omega), ih (z + 1) (by omega)]; congr 1; omega
  rw [hk, iterAS_add d k 1 (.S y), hS k y (by omega)]; change (if (y + k) + 1 < mPar d then ASCore.S ((y + k) + 1) else .A 0) = .A 0; rw [if_neg (by omega)]
private theorem fJump_rPar_eq {d : Nat} (hd : 3 ≤ d) : fJump d d = rPar d + (d - 1) ∧ fJump d (rPar d) = fJump d d + (2 * d - 2) ∧ fJump d (rPar d + 1) = (fJump d d + 1) + (2 * d - 2) := by have hmg := mPar_ge_linear hd; have hd_eq := fJump_small (d := d) (z := d) (by omega) (by omega) (by unfold lPar; omega); have hd2 := fJump_small (d := d) (z := d - 2) (by omega) (by omega) (by unfold lPar; omega); have hd1 := fJump_small (d := d) (z := d - 1) (by omega) (by omega) (by unfold lPar; omega); have hr1 : fJump d ((d - 2) + lPar d + lPar d) = fJump d (d - 2) + d + d := (by rw [fJump_add_lPar (by unfold lPar; omega), fJump_add_lPar (by unfold lPar; omega)]); have hr2 : fJump d ((d - 1) + lPar d + lPar d) = fJump d (d - 1) + d + d := (by rw [fJump_add_lPar (by unfold lPar; omega), fJump_add_lPar (by unfold lPar; omega)]); rw [show (d - 2) + lPar d + lPar d = rPar d from by unfold lPar rPar; omega] at hr1; rw [show (d - 1) + lPar d + lPar d = rPar d + 1 from by unfold lPar rPar; omega] at hr2; exact ⟨hd_eq, by omega, by omega⟩
private theorem p_ss_ge_of_gaps {d p q k c : Nat} (hlt : p < q) (hcb : c ≤ bMax d) (h1 : k ≤ q - p - 1) (h2 : k ≤ (p - rPar d) + (mPar d - q)) (hc1 : c ≤ (mPar d - p) + 1 + k * wLap d) (hc2 : c ≤ (mPar d - q) + 1 + k * wLap d) : c ≤ p_ss d p q := by unfold p_ss; rw [if_neg (by omega), if_pos hlt]; unfold p_ss_ord; refine Nat.le_min.mpr ⟨hcb, Nat.le_min.mpr ⟨?_, ?_⟩⟩; (· have := Nat.mul_le_mul_right (wLap d) h1; omega); (· have := Nat.mul_le_mul_right (wLap d) h2; omega)
private theorem p_a0a_ge_of_gaps {d z k c : Nat} (hz1 : 1 ≤ z) (hz2 : z < mPar d) (hcb : c ≤ bMax d) (h1 : k ≤ z - 1) (h2 : k ≤ mPar d - z - 1) (hc1 : c ≤ 1 + k * wLap d) (hc2 : c ≤ (mPar d - z) + 1 + k * wLap d) : c ≤ p_a0a d z := by unfold p_a0a; rw [if_neg (by omega)]; refine Nat.le_min.mpr ⟨hcb, Nat.le_min.mpr ⟨?_, ?_⟩⟩; (· have := Nat.mul_le_mul_right (wLap d) h1; omega); (· have := Nat.mul_le_mul_right (wLap d) h2; omega)
private theorem p_aa_0_d_ge {d : Nat} (hd : 3 ≤ d) : (d - 1) * wLap d ≤ p_aa d 0 d := by
  have hmg := mPar_ge_linear hd; have hw := wLap_ge_lPar hd; have hfd := (fJump_rPar_eq hd).1; have hsub := mPar_sub_fJump_ge_d (d := d) (z := d) (by unfold lPar; omega); have hko : mPar d % lPar d = 0 := (by simp [mPar, Nat.mul_mod_left]); have hcb : (d - 1) * wLap d ≤ bMax d := (by unfold bMax; have := Nat.mul_le_mul_right (wLap d) (by omega : d - 1 ≤ d); omega); unfold p_aa; rw [if_neg (by omega), if_pos (by omega)]; unfold p_aa_ord; dsimp; rw [hko, if_neg (by omega)]; refine Nat.le_min.mpr ⟨hcb, Nat.le_min.mpr ⟨?_, ?_⟩⟩
  · rw [fJump_zero, show p_ss d (rPar d) (fJump d d) = p_ss_ord d (rPar d) (fJump d d) from by unfold p_ss; rw [if_neg (by omega), if_pos (by omega)]]; unfold p_ss_ord; refine Nat.le_trans ?_ (Nat.le_add_left _ 1); refine Nat.le_min.mpr ⟨hcb, Nat.le_min.mpr ⟨?_, ?_⟩⟩; (· rw [show fJump d d - rPar d - 1 = d - 2 from by omega]; have h := Nat.succ_mul (d - 2) (wLap d); rw [show (d - 2).succ = d - 1 from by omega] at h; omega); (· have := Nat.mul_le_mul_right (wLap d) (by omega : d - 1 ≤ (rPar d - rPar d) + (mPar d - fJump d d)); omega)
  · exact Nat.le_trans (p_a0a_ge_of_gaps (k := d - 1) (by omega) (by omega) hcb (by omega) (by omega) (by omega) (by omega)) (Nat.le_add_left _ _)
private theorem p_aa_d_ge_bMax {d y : Nat} (hd : 3 ≤ d) (hry : rPar d ≤ y) (hy : y < mPar d) : bMax d ≤ p_aa d d y := by
  have hd1 : 1 ≤ d := (by omega); have hry3 : 3 * d ≤ y := hry; have hmg := mPar_ge_linear hd; obtain ⟨hfd, hfr, hfr1⟩ := fJump_rPar_eq hd; have hsub := mPar_sub_fJump_ge_d (d := d) (z := d) (by unfold lPar; omega); have hfy := fJump_mono hry hy; have hfyb := fJump_bounds hd1 hy; have hb1 : bMax d - 1 ≤ bMax d := (by omega); have hb2 : bMax d - 2 ≤ bMax d := (by omega)
  have hbase : bMax d ≤ min (bMax d) (min (1 + p_ss d (fJump d d) (fJump d y)) ((mPar d - y) + p_a0a d (d + mPar d - y))) := by refine Nat.le_min.mpr ⟨Nat.le_refl _, Nat.le_min.mpr ⟨?_, ?_⟩⟩; (· have := p_ss_ge_of_gaps (d := d) (p := fJump d d) (q := fJump d y) (k := d) (c := bMax d - 1) (by omega) hb1 (by omega) (by omega) (by unfold bMax; omega) (by unfold bMax; omega); unfold bMax at *; omega); (· have := p_a0a_ge_of_gaps (d := d) (z := d + mPar d - y) (k := d) (c := bMax d - 1) (by omega) (by omega) hb1 (by omega) (by omega) (by unfold bMax; omega) (by unfold bMax; omega); unfold bMax at *; omega)
  unfold p_aa; rw [if_neg (by omega), if_pos (by omega)]; unfold p_aa_ord; dsimp; rw [mPar_sub_d_mod hd]; split; (· refine Nat.le_min.mpr ⟨hbase, ?_⟩; have hfy1 := fJump_mono (by omega : rPar d + 1 ≤ y + 1) (by omega : y + 1 < mPar d); have hfy1b := fJump_bounds hd1 (by omega : y + 1 < mPar d); have := p_ss_ge_of_gaps (d := d) (p := fJump d d + 1) (q := fJump d (y + 1)) (k := d) (c := bMax d - 2) (by omega) hb2 (by omega) (by omega) (by unfold bMax; omega) (by unfold bMax; omega); unfold bMax at *; omega); (· exact hbase)
private theorem p_aa_d_mid_ge {d u : Nat} (hd : 3 ≤ d) (hu1 : 2 * d ≤ u) (hu2 : u < mPar d - d) : (d - 2) * wLap d ≤ p_aa d d u := by
  have hd1 : 1 ≤ d := (by omega); have hmg := mPar_ge_linear hd; have hfd := (fJump_rPar_eq hd).1; have hf2d : fJump d (2 * d) = fJump d d + (d - 1) := (by
    have h1 := fJump_small (d := d) (z := d - 1) hd1 (by omega) (by unfold lPar; omega)
    have h2 : fJump d ((d - 1) + lPar d) = fJump d (d - 1) + d := fJump_add_lPar (by unfold lPar; omega); rw [show (d - 1) + lPar d = 2 * d from by unfold lPar; omega] at h2; omega)
  have hf2d1 : fJump d (2 * d + 1) = (fJump d d + 1) + (d - 1) := (by
    have h2 : fJump d (d + lPar d) = fJump d d + d := fJump_add_lPar (by unfold lPar; omega); rw [show d + lPar d = 2 * d + 1 from by unfold lPar; omega] at h2; omega)
  have hfu := fJump_mono (d := d) hu1 (by omega); have hfub := fJump_bounds hd1 (by omega : u < mPar d); have hcb : (d - 2) * wLap d ≤ bMax d := (by unfold bMax; have := Nat.mul_le_mul_right (wLap d) (by omega : d - 2 ≤ d); omega)
  have hbase : (d - 2) * wLap d ≤ min (bMax d) (min (1 + p_ss d (fJump d d) (fJump d u)) ((mPar d - u) + p_a0a d (d + mPar d - u))) := by refine Nat.le_min.mpr ⟨hcb, Nat.le_min.mpr ⟨?_, ?_⟩⟩; (· exact Nat.le_trans (p_ss_ge_of_gaps (d := d) (k := d - 2) (by omega) hcb (by omega) (by omega) (by omega) (by omega)) (Nat.le_add_left _ 1)); (· exact Nat.le_trans (p_a0a_ge_of_gaps (d := d) (k := d - 2) (by omega) (by omega) hcb (by omega) (by omega) (by omega) (by omega)) (Nat.le_add_left _ _))
  unfold p_aa; rw [if_neg (by omega), if_pos (by omega)]; unfold p_aa_ord; dsimp; rw [mPar_sub_d_mod hd]; split; (· refine Nat.le_min.mpr ⟨hbase, ?_⟩; have hfu1 := fJump_mono (d := d) (by omega : 2 * d + 1 ≤ u + 1) (by omega : u + 1 < mPar d); have hfu1b := fJump_bounds hd1 (by omega : u + 1 < mPar d); exact Nat.le_trans (p_ss_ge_of_gaps (d := d) (k := d - 2) (by omega) hcb (by omega) (by omega) (by omega) (by omega)) (Nat.le_add_left _ 2)); (· exact hbase)
private def coreValidProp (d : Nat) : ASCore → Prop | .A x => x < mPar d | .S y => rPar d ≤ y ∧ y < mPar d
private def isAS {d : Nat} : State d → Bool | .A _ _ | .S _ _ _ => true | _ => false
private def isASE {d : Nat} : State d → Bool | .A _ _ | .S _ _ _ | .E _ _ => true | _ => false
private theorem coreValid {d : Nat} (hd1 : 1 ≤ d) (s : State d) : coreValidProp d (piCore d s) := by
  have hmp := mPar_pos hd1; cases s with
  | P | I _ _ => exact hmp.1 | A x hx => exact hx | S y hry hy => exact ⟨hry, hy⟩
  | E i hi => unfold piCore; dsimp; by_cases h0 : i = 0; (rw [if_pos h0]; exact ⟨by have := hmp.2.1; omega, by have := hmp.1; omega⟩); rw [if_neg h0]; dsimp [coreValidProp]; omega
private theorem p_core_step_a {d : Nat} (hd : 3 ≤ d) (c1 c2 : ASCore) (hc1 : coreValidProp d c1) (hc2 : coreValidProp d c2) : p_core d c1 c2 ≤ 1 + p_core d (stepAS1 d c1) (stepAS1 d c2) := by
  have hAS : ∀ x y, x < mPar d → rPar d ≤ y → y < mPar d → p_core d (.A x) (.S y) ≤ 1 + p_core d (stepAS1 d (.A x)) (stepAS1 d (.S y)) := fun x y hx hry hy => by
    have h1 := subBellman_AS_a hd hx hry hy; rw [show p_core d (.A x) (.S y) = p_as d x y from by unfold p_core; rw [if_neg (by intro he; cases he)]]; dsimp [stepAS1]; split; (· rw [if_pos ‹y + 1 < mPar d›] at h1; rwa [show p_core d (.A (stepIdx d x)) (.S (y + 1)) = p_as d (stepIdx d x) (y + 1) from by unfold p_core; rw [if_neg (by intro he; cases he)]]); (· rw [if_neg ‹¬ y + 1 < mPar d›] at h1; unfold p_core; split; (next he => injection he with he; rw [he, show p_aa d 0 0 = 0 from by simp [p_aa]] at h1; exact h1); exact h1)
  by_cases h : c1 = c2; (subst h; simp [p_core]); cases c1 with
  | A x => cases c2 with
    | A y =>
      have hr : p_core d (stepAS1 d (.A x)) (stepAS1 d (.A y)) = p_aa d (stepIdx d x) (stepIdx d y) := (by dsimp [stepAS1]; unfold p_core; split; (next he => injection he with he; simp [he, p_aa]); rfl); rw [show p_core d (.A x) (.A y) = p_aa d x y from by unfold p_core; rw [if_neg h], hr]; by_cases hlt : x < y; (exact subBellman_AA_a hd hlt hc2); have hne : x ≠ y := fun he => h (by subst he; rfl); rw [p_aa_symm d x y, p_aa_symm d (stepIdx d x) (stepIdx d y)]; exact subBellman_AA_a hd (by omega) hc1
    | S y => exact hAS x y hc1 hc2.1 hc2.2
  | S p => cases c2 with
    | A y => rw [p_core_symm, p_core_symm d (stepAS1 d (.S p))]; exact hAS y p hc2 hc1.1 hc1.2
    | S q =>
      have hne : p ≠ q := fun he => h (by subst he; rfl); rw [show p_core d (.S p) (.S q) = p_ss d p q from by unfold p_core; rw [if_neg h]]
      have hss : ∀ u v, rPar d ≤ u → u < v → v < mPar d → p_ss d u v ≤ 1 + p_core d (stepAS1 d (.S u)) (stepAS1 d (.S v)) := fun u v hru hlt hv => by
        have h1 := subBellman_SS_a hd hru hlt hv; dsimp [stepAS1]; rw [if_pos (by omega : u + 1 < mPar d)]; split; (· rw [if_pos ‹v + 1 < mPar d›] at h1; unfold p_core; rw [if_neg (by intro he; injection he; omega)]; exact h1); (· rw [if_neg ‹¬ v + 1 < mPar d›] at h1; unfold p_core; rw [if_neg (by intro he; cases he)]; exact h1)
      by_cases hlt : p < q; (exact hss p q hc1.1 hlt hc2.2); rw [p_ss_symm d p q, p_core_symm d (stepAS1 d (.S p))]; exact hss q p hc2.1 (by omega) hc1.2
private def stepCoreB {d : Nat} (hd1 : 1 ≤ d) : ASCore → State d
  | .A x => if hx : x < mPar d then .S (fJump d x) (fJump_bounds hd1 hx).1 (fJump_bounds hd1 hx).2 else .P | .S y => if hy : rPar d ≤ y ∧ y < mPar d then (if y + 1 < mPar d then .S y hy.1 hy.2 else .E 0 (mPar_pos hd1).1) else .P
private theorem stepState_true_eq_core {d : Nat} (hd1 : 1 ≤ d) (s : State d) (hs : isASE s = true) : stepState hd1 s true = stepCoreB hd1 (piCore d s) := by
  have hmp := mPar_pos hd1; cases s with
  | P | I _ _ => cases hs | A x hx => simp [piCore, stepCoreB, hx, stepState] | S y hry hy => simp [piCore, stepCoreB, hry, hy, stepState]
  | E i hi =>
    by_cases hi0 : i = 0; (· subst hi0; change State.E 0 hmp.1 = stepCoreB hd1 (.S (mPar d - 1)); dsimp [stepCoreB]; rw [dif_pos ⟨by have := hmp.2.1; omega, by have := hmp.1; omega⟩, if_neg (by omega)]); (· have h1 : stepState hd1 (.E i hi) true = .S (fJump d (i - 1)) (fJump_bounds hd1 (by omega)).1 (fJump_bounds hd1 (by omega)).2 := (by unfold stepState; dsimp; rw [if_neg hi0]); have h2 : piCore d (.E i hi) = .A (i - 1) := (by unfold piCore; dsimp; rw [if_neg hi0]); rw [h1, h2]; dsimp [stepCoreB]; rw [dif_pos (by omega)])
private theorem iterAS_E0_Sy {d y : Nat} (hd : 3 ≤ d) (hry : rPar d ≤ y) (hy : y < mPar d) : bMax d ≤ (mPar d + (mPar d - d)) + p_core d (.A d) (iterAS d (mPar d + (mPar d - d)) (.S y)) := by
  have hry3 : 3 * d ≤ y := hry; have hmg := mPar_ge_linear hd; have hit : iterAS d (mPar d + (mPar d - d)) (.S y) = .A (y - d) := (by
    rw [show mPar d + (mPar d - d) = (mPar d - y) + ((mPar d - 0) + (y - d)) from by omega, iterAS_add d (mPar d - y), iterAS_S_wrap y hy, iterAS_add d (mPar d - 0), iterAS_A_wrap 0 (by omega), iterAS_A_lt (y - d) 0 (by omega), Nat.zero_add])
  rw [hit, show p_core d (.A d) (.A (y - d)) = p_aa d d (y - d) from by unfold p_core; rw [if_neg (by intro he; injection he; omega)]]; have hge := p_aa_d_mid_ge hd (u := y - d) (by omega) (by omega); have hm2 : 2 * wLap d + (d - 2) * wLap d = d * wLap d := (by rw [← Nat.add_mul, show 2 + (d - 2) = d from by omega]); have hw_eq : mPar d - 3 * d + 1 = wLap d := rfl; unfold bMax; omega
private theorem p2_le_succ_psi_b {d : Nat} (hd : 3 ≤ d) (u1 u2 : State d) (hu1 : isASE u1 = true) (hu2 : isASE u2 = true) : p2 u1 u2 ≤ 1 + Psi_inv (stepState (by omega) u1 true) (stepState (by omega) u2 true) := by
  have hd1 : 1 ≤ d := (by omega); have hmp := mPar_pos hd1; rw [stepState_true_eq_core hd1 u1 hu1, stepState_true_eq_core hd1 u2 hu2]; by_cases hq : piCore d u1 = piCore d u2
  · rw [hq]; unfold Psi_inv; rw [if_pos rfl]; unfold p2; split; (omega); dsimp; rw [if_pos hq]; omega
  · have hle : p2 u1 u2 ≤ p_core d (piCore d u1) (piCore d u2) := (by unfold p2; split; (omega); dsimp; rw [if_neg hq]; exact Nat.le_refl _)
    refine Nat.le_trans hle ?_; have hSE0 : ∀ (y : Nat) (hry : rPar d ≤ y) (hy : y < mPar d), 1 + p_ss d y (mPar d - 1) ≤ 1 + Psi_inv (.S y hry hy) (.E 0 hmp.1) := fun y hry hy => by
      have hen : encodeState (State.S y hry hy) ≠ encodeState (State.E 0 hmp.1) := (by apply enc_ne; dsimp [encodeState]; omega); unfold Psi_inv; rw [if_neg hen]; dsimp; refine le_k_add_min (by have := p_ss_le_bMax d y (mPar d - 1); unfold muP; omega) (le_k_add_min ?_ ?_); (· unfold p2; rw [if_neg hen]; dsimp [piCore]; split; (next he => injection he with he; rw [he]; unfold p_ss; simp); next hne => have : p_core d (.S y) (.S (mPar d - 1)) = p_ss d y (mPar d - 1) := (by unfold p_core; rw [if_neg hne]); omega); (· dsimp [piCore]; exact Nat.add_le_add_left (Nat.le_trans (p_ss_le_bMax d y (mPar d - 1)) (iterAS_E0_Sy hd hry hy)) 1)
    have hSS : ∀ (y1 : Nat) (r1 : rPar d ≤ y1) (h1 : y1 < mPar d) (y2 : Nat) (r2 : rPar d ≤ y2) (h2 : y2 < mPar d), p_ss d y1 y2 ≤ Psi_inv (.S y1 r1 h1) (.S y2 r2 h2) := fun y1 r1 h1 y2 r2 h2 => by
      unfold Psi_inv; split; (next he => have := encodeState_inj hd1 he; injection this with hy; subst hy; unfold p_ss; simp); next he => have hne : ASCore.S y1 ≠ ASCore.S y2 := fun h => (by injection h with h; exact he (by subst h; rfl)); dsimp; refine Nat.le_min.mpr ⟨by have := p_ss_le_bMax d y1 y2; unfold muP; omega, ?_⟩; unfold p2; rw [if_neg he]; dsimp [piCore]; rw [if_neg hne]; unfold p_core; rw [if_neg hne]; exact Nat.le_refl _
    have hmain : ∀ c1 c2 : ASCore, c1 ≠ c2 → coreValidProp d c1 → coreValidProp d c2 → p_core d c1 c2 ≤ 1 + Psi_inv (stepCoreB hd1 c1) (stepCoreB hd1 c2) := by
      intro c1 c2 hne v1 v2; cases c1 with
      | A x => dsimp [coreValidProp] at v1; dsimp [stepCoreB]; rw [dif_pos v1]; cases c2 with
        | A y => dsimp [coreValidProp] at v2; dsimp [stepCoreB]; rw [dif_pos v2]; rw [show p_core d (.A x) (.A y) = p_aa d x y from by unfold p_core; rw [if_neg hne]]
                 exact Nat.le_trans (subBellman_AA_b fun h => hne (by subst h; rfl)) (Nat.add_le_add_left (hSS _ _ _ _ _ _) 1)
        | S y => dsimp [coreValidProp] at v2; dsimp [stepCoreB]; rw [dif_pos v2]; rw [show p_core d (.A x) (.S y) = p_as d x y from by unfold p_core; rw [if_neg hne]]; split
                 (· exact Nat.le_trans (subBellman_AS_b d x y) (Nat.add_le_add_left (hSS _ _ _ _ _ _) 1)); (· have hym : y = mPar d - 1 := (by omega); have hb := subBellman_AS_b d x (mPar d - 1); rw [← hym] at hb; exact Nat.le_trans hb (by rw [hym]; exact hSE0 _ _ _))
      | S p => dsimp [coreValidProp] at v1; dsimp [stepCoreB]; rw [dif_pos v1]; cases c2 with
        | A y => dsimp [coreValidProp] at v2; dsimp [stepCoreB]; rw [dif_pos v2]; rw [show p_core d (.S p) (.A y) = p_as d y p from by unfold p_core; rw [if_neg hne]]; split
                 (· exact Nat.le_trans (subBellman_AS_b d y p) (by rw [p_ss_symm]; exact Nat.add_le_add_left (hSS _ _ _ _ _ _) 1)); (· have hpm : p = mPar d - 1 := (by omega); rw [Psi_inv_symm _ _ (fun _ _ _ hb => by cases hb)]; have hb := subBellman_AS_b d y (mPar d - 1); rw [← hpm] at hb; exact Nat.le_trans hb (by rw [hpm]; exact hSE0 _ _ _))
        | S q => dsimp [coreValidProp] at v2; dsimp [stepCoreB]; rw [dif_pos v2]; rw [show p_core d (.S p) (.S q) = p_ss d p q from by unfold p_core; rw [if_neg hne]]
                 have hpq : p ≠ q := fun h => hne (by subst h; rfl); split; (· split; (exact Nat.le_trans (Nat.le_add_left _ 1) (Nat.add_le_add_left (hSS _ _ _ _ _ _) 1)); have hqm : q = mPar d - 1 := (by omega); exact Nat.le_trans (Nat.le_add_left _ 1) (by rw [hqm]; exact hSE0 p v1.1 v1.2)); (· rw [if_pos (by omega : q + 1 < mPar d), p_ss_symm, Psi_inv_symm _ _ (fun _ _ _ hb => by cases hb)]; have hpm : p = mPar d - 1 := (by omega); exact Nat.le_trans (Nat.le_add_left _ 1) (by rw [hpm]; exact hSE0 q v2.1 v2.2))
    exact hmain (piCore d u1) (piCore d u2) hq (coreValid hd1 u1) (coreValid hd1 u2)
private theorem piCore_step_false {d : Nat} (hd1 : 1 ≤ d) (s : State d) (hs : match s with | .A _ _ | .S _ _ _ => True | .E i _ => i + 1 < mPar d | _ => False) :
    piCore d (stepState hd1 s false) = stepAS1 d (piCore d s) := by
  have hmp := mPar_pos hd1; cases s with
  | P | I _ _ => nomatch hs
  | A x _ => unfold stepState stepAS1 stepIdx; dsimp [piCore]; by_cases h : x + 1 < mPar d; (rw [dif_pos h, if_pos h]); rw [dif_neg h, if_neg h]
  | S y _ _ => unfold stepState stepAS1; dsimp [piCore]; by_cases h : y + 1 < mPar d; (rw [dif_pos h, if_pos h]); rw [dif_neg h, if_neg h]
  | E i _ => dsimp at hs; unfold stepState; dsimp; rw [dif_pos hs]; unfold piCore; dsimp; by_cases h0 : i = 0
             (· subst h0; dsimp [stepAS1]; rw [if_neg (by have := hmp.1; omega)]); (· rw [if_neg h0]; dsimp [stepAS1]; unfold stepIdx; rw [if_pos (by omega)]; congr 1; omega)
private theorem stepAS_stays_AS {d : Nat} (hd1 : 1 ≤ d) (s : State d) (hs : isAS s = true) : isAS (stepState hd1 s false) = true := by
  cases s with
  | P | E _ _ | I _ _ => cases hs
  | A x _ => unfold stepState; dsimp; by_cases h : x + 1 < mPar d; (rw [dif_pos h]; rfl); rw [dif_neg h]; rfl
  | S y _ _ => unfold stepState; dsimp; by_cases h : y + 1 < mPar d; (rw [dif_pos h]; rfl); rw [dif_neg h]; rfl
private theorem step_ne_P {d : Nat} (hd1 : 1 ≤ d) (u : State d) (isB : Bool) (hu : match isB, u with | false, .P | true, .I _ _ => False | _, _ => True) : encodeState State.P ≠ encodeState (stepState hd1 u isB) := by
  have hr := rPar_le_mPar d; cases isB with
  | false => cases u with
    | P => nomatch hu
    | A x _ | I x _ => unfold stepState; dsimp; by_cases h : x + 1 < mPar d; (rw [dif_pos h]; apply enc_ne; dsimp [encodeState]; omega); rw [dif_neg h]; apply enc_ne; dsimp [encodeState]; omega
    | S y _ _ => unfold stepState; dsimp; by_cases h : y + 1 < mPar d; (rw [dif_pos h]; apply enc_ne; dsimp [encodeState]; omega); rw [dif_neg h]; apply enc_ne; dsimp [encodeState]; omega
    | E i _ => unfold stepState; dsimp; by_cases h : i + 1 < mPar d; (rw [dif_pos h]; apply enc_ne; dsimp [encodeState]; omega); rw [dif_neg h]; apply enc_ne; dsimp [encodeState]; omega
  | true => cases u with
    | I _ _ => nomatch hu | P | A _ _ => apply enc_ne; dsimp [stepState, encodeState]; omega
    | S y _ _ => unfold stepState; dsimp; by_cases h : y + 1 < mPar d; (rw [if_pos h]; apply enc_ne; dsimp [encodeState]; omega); rw [if_neg h]; apply enc_ne; dsimp [encodeState]; omega
    | E x _ => unfold stepState; dsimp; by_cases h0 : x = 0; (rw [if_pos h0]; apply enc_ne; dsimp [encodeState]; omega); rw [if_neg h0]; apply enc_ne; dsimp [encodeState]; omega
theorem Psi_inv_step {d : Nat} (hd : 3 ≤ d) (s1 s2 : State d) (isB : Bool) (hinv : Inv_d s1 s2) : Psi_inv s1 s2 ≤ 1 + Psi_inv (stepState (by omega) s1 isB) (stepState (by omega) s2 isB) := by
  have hd1 : 1 ≤ d := (by omega); have hmp := mPar_pos hd1; have hmg := mPar_ge_linear hd; have hr := rPar_le_mPar d; by_cases he0 : encodeState s1 = encodeState s2; (unfold Psi_inv; rw [if_pos he0]; exact Nat.zero_le _)
  have sym : ∀ {u v : State d}, Inv_d u v → Psi_inv v u ≤ 1 + Psi_inv (stepState hd1 v isB) (stepState hd1 u isB) → Psi_inv u v ≤ 1 + Psi_inv (stepState hd1 u isB) (stepState hd1 v isB) := fun hi h => by
    rwa [Psi_inv_symm _ _ hi, Psi_inv_symm (stepState hd1 _ isB) _ (Inv_d_step hd1 _ _ isB hi)]
  have hP : ∀ u : State d, encodeState State.P ≠ encodeState u → Psi_inv State.P u ≤ 1 + Psi_inv (stepState hd1 State.P isB) (stepState hd1 u isB) := fun u hne => by
    rw [show Psi_inv State.P u = muP d from by unfold Psi_inv; rw [if_neg hne]]; cases isB with
    | false =>
      have hnp := step_ne_P hd1 u false (by cases u; (exact hne rfl); all_goals trivial); change muP d ≤ 1 + Psi_inv State.P (stepState hd1 u false); rw [show Psi_inv State.P (stepState hd1 u false) = muP d from by unfold Psi_inv; rw [if_neg hnp]]; omega
    | true =>
      change muP d ≤ 1 + Psi_inv (State.I 0 hmp.1) (stepState hd1 u true); have hIE0 : muP d ≤ 1 + Psi_inv (State.I 0 hmp.1) (State.E 0 hmp.1) := by unfold Psi_inv; rw [if_neg (by apply enc_ne; dsimp [encodeState]; omega)]; dsimp; refine le_k_add_min (by omega) ?_; have h0d := p_aa_0_d_ge hd; have hm1 : wLap d + (d - 1) * wLap d = d * wLap d := (by have := Nat.succ_mul (d - 1) (wLap d); rw [show (d - 1).succ = d from by omega] at this; omega); have hw_eq : mPar d - 3 * d + 1 = wLap d := rfl; unfold muP bMax; omega
      have hIS : ∀ (y : Nat) (hry : rPar d ≤ y) (hy : y < mPar d), muP d ≤ 1 + Psi_inv (State.I 0 hmp.1) (State.S y hry hy) := fun y hry hy => by
        unfold Psi_inv; rw [if_neg (by apply enc_ne; dsimp [encodeState]; omega)]; dsimp [piCore]; refine le_k_add_min (by omega) ?_; have hit : iterAS d (mPar d) (.S y) = .A y := by
          have hsplit : mPar d = (mPar d - y) + y := (by omega)
          conv => lhs; arg 2; rw [hsplit]
          rw [iterAS_add d (mPar d - y) y (.S y), iterAS_S_wrap y hy, iterAS_A_lt y 0 (by omega), Nat.zero_add]
        rw [hit, show p_core d (.A d) (.A y) = p_aa d d y from by unfold p_core; rw [if_neg (by intro h; injection h; unfold rPar at hry; omega)]]; have := p_aa_d_ge_bMax hd hry hy; unfold muP; omega
      cases u with
      | P => exact False.elim (hne rfl) | A x hx => exact hIS (fJump d x) (fJump_bounds hd1 hx).1 (fJump_bounds hd1 hx).2
      | I _ _ => change muP d ≤ 1 + Psi_inv (State.I 0 hmp.1) State.P; rw [show Psi_inv (State.I 0 hmp.1) State.P = muP d from by unfold Psi_inv; rw [if_neg (by apply enc_ne; dsimp [encodeState]; omega)]]; omega
      | S y hry hy => unfold stepState; dsimp; split; (exact hIS y hry hy); exact hIE0 | E _ _ => unfold stepState; dsimp; split; (exact hIE0); exact hIS _ _ _
  have hIAS : ∀ (x : Nat) (hx : x < mPar d) (u : State d), isAS u = true → Psi_inv (State.I x hx) u ≤ 1 + Psi_inv (stepState hd1 (State.I x hx) isB) (stepState hd1 u isB) := fun x hx u hu => by
    have hen : encodeState (State.I x hx) ≠ encodeState u := (by cases u <;> first | contradiction | (apply enc_ne; dsimp [encodeState]; omega)); rw [show Psi_inv (State.I x hx) u = min (muP d) ((mPar d - x) + p_core d (.A d) (iterAS d (mPar d - x) (piCore d u))) from by unfold Psi_inv; rw [if_neg hen]; cases u <;> first | contradiction | rfl]
    cases isB with
    | true =>
      have hnp := step_ne_P hd1 u true (by cases u <;> first | contradiction | trivial); change _ ≤ 1 + Psi_inv State.P (stepState hd1 u true); rw [show Psi_inv State.P (stepState hd1 u true) = muP d from by unfold Psi_inv; rw [if_neg hnp]]; omega
    | false =>
      have hu' := stepAS_stays_AS hd1 u hu; have hpi := piCore_step_false hd1 u (by cases u <;> first | contradiction | trivial)
      by_cases hx1 : x + 1 < mPar d
      · rw [show stepState hd1 (State.I x hx) false = State.I (x + 1) hx1 from by unfold stepState; dsimp; rw [dif_pos hx1]]; have hen' : encodeState (State.I (x + 1) hx1) ≠ encodeState (stepState hd1 u false) := (by cases hst : stepState hd1 u false <;> rw [hst] at hu' <;> first | contradiction | (apply enc_ne; dsimp [encodeState]; omega))
        rw [show Psi_inv (State.I (x + 1) hx1) (stepState hd1 u false) = min (muP d) ((mPar d - (x + 1)) + p_core d (.A d) (iterAS d (mPar d - (x + 1)) (piCore d (stepState hd1 u false)))) from by
          unfold Psi_inv; rw [if_neg hen']; cases hst : stepState hd1 u false <;> rw [hst] at hu' <;> first | contradiction | rfl, hpi]
        refine le_k_add_min (by omega) ?_; rw [show mPar d - x = (mPar d - (x + 1)) + 1 from by omega]; dsimp [iterAS]; omega
      · rw [show stepState hd1 (State.I x hx) false = State.A d hmp.2.2 from by unfold stepState; dsimp; rw [dif_neg hx1], show mPar d - x = 1 from by omega]; dsimp [iterAS]; rw [← hpi]; by_cases heq : encodeState (State.A d hmp.2.2) = encodeState (stepState hd1 u false)
        · unfold Psi_inv; rw [if_pos heq, ← encodeState_inj hd1 heq]; dsimp [piCore]; simp [p_core]; omega
        · rw [show Psi_inv (State.A d hmp.2.2) (stepState hd1 u false) = min (muP d) (p2 (State.A d hmp.2.2) (stepState hd1 u false)) from by
            unfold Psi_inv; rw [if_neg heq]; cases hst : stepState hd1 u false <;> rw [hst] at hu' <;> first | contradiction | rfl]
          refine le_k_add_min (by omega) ?_; have hle := p_core_le_p2 hd1 (State.A d hmp.2.2) (stepState hd1 u false); change p_core d (.A d) _ ≤ _ at hle; omega
  have hEAS : ∀ (x : Nat) (hx : x < mPar d) (u : State d), isAS u = true → Psi_inv (State.E x hx) u ≤ 1 + Psi_inv (stepState hd1 (State.E x hx) isB) (stepState hd1 u isB) := fun x hx u hu => by
    have hen : encodeState (State.E x hx) ≠ encodeState u := (by cases u <;> first | contradiction | (apply enc_ne; dsimp [encodeState]; omega))
    rw [show Psi_inv (State.E x hx) u = min (muP d) (min (p2 (State.E x hx) u) ((mPar d - x) + (mPar d - d) + p_core d (.A d) (iterAS d ((mPar d - x) + (mPar d - d)) (piCore d u)))) from by
      unfold Psi_inv; rw [if_neg hen]; cases u <;> first | contradiction | rfl]
    cases isB with
    | true => exact Nat.le_trans (Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)) (p2_le_succ_psi_b hd (State.E x hx) u rfl (by cases u <;> first | contradiction | rfl))
    | false =>
      have hu' := stepAS_stays_AS hd1 u hu; have hpi := piCore_step_false hd1 u (by cases u <;> first | contradiction | trivial)
      by_cases hx1 : x + 1 < mPar d
      · have hs1 : stepState hd1 (State.E x hx) false = State.E (x + 1) hx1 := (by unfold stepState; dsimp; rw [dif_pos hx1]); have hpiE : piCore d (State.E (x + 1) hx1) = stepAS1 d (piCore d (State.E x hx)) := (by rw [← hs1]; exact piCore_step_false hd1 (State.E x hx) hx1); rw [hs1]; have hen' : encodeState (State.E (x + 1) hx1) ≠ encodeState (stepState hd1 u false) := (by cases hst : stepState hd1 u false <;> rw [hst] at hu' <;> first | contradiction | (apply enc_ne; dsimp [encodeState]; omega))
        rw [show Psi_inv (State.E (x + 1) hx1) (stepState hd1 u false) = min (muP d) (min (p2 (State.E (x + 1) hx1) (stepState hd1 u false)) ((mPar d - (x + 1)) + (mPar d - d) + p_core d (.A d) (iterAS d ((mPar d - (x + 1)) + (mPar d - d)) (piCore d (stepState hd1 u false))))) from by
          unfold Psi_inv; rw [if_neg hen']; cases hst : stepState hd1 u false <;> rw [hst] at hu' <;> first | contradiction | rfl]
        refine le_k_add_min (by omega) (le_k_add_min ?_ ?_); (· refine Nat.le_trans (Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)) ?_; unfold p2; rw [if_neg hen, if_neg hen']; dsimp; by_cases hq : piCore d (State.E x hx) = piCore d u; (rw [if_pos hq, hpiE, hpi, hq, if_pos rfl]; omega); rw [if_neg hq]; refine Nat.le_trans (p_core_step_a hd _ _ (coreValid hd1 _) (coreValid hd1 _)) ?_; rw [← hpiE, ← hpi]; split; (next hq' => rw [hq']; simp [p_core]); exact Nat.le_refl _); (· rw [hpi, show (mPar d - x) + (mPar d - d) = ((mPar d - (x + 1)) + (mPar d - d)) + 1 from by omega]; dsimp [iterAS]; omega)
      · rw [show stepState hd1 (State.E x hx) false = State.I d hmp.2.2 from by unfold stepState; dsimp; rw [dif_neg hx1]]; have hen' : encodeState (State.I d hmp.2.2) ≠ encodeState (stepState hd1 u false) := (by cases hst : stepState hd1 u false <;> rw [hst] at hu' <;> first | contradiction | (apply enc_ne; dsimp [encodeState]; omega))
        rw [show Psi_inv (State.I d hmp.2.2) (stepState hd1 u false) = min (muP d) ((mPar d - d) + p_core d (.A d) (iterAS d (mPar d - d) (piCore d (stepState hd1 u false)))) from by
          unfold Psi_inv; rw [if_neg hen']; cases hst : stepState hd1 u false <;> rw [hst] at hu' <;> first | contradiction | rfl, hpi]
        refine le_k_add_min (by omega) ?_; rw [show (mPar d - x) + (mPar d - d) = (mPar d - d) + 1 from by omega]; dsimp [iterAS]; omega
  have hIE : ∀ (x : Nat) (hx : x < mPar d) (hy : x < mPar d), Psi_inv (State.I x hx) (State.E x hy) ≤ 1 + Psi_inv (stepState hd1 (State.I x hx) isB) (stepState hd1 (State.E x hy) isB) := fun x hx hy => by
    rw [show Psi_inv (State.I x hx) (State.E x hy) = min (muP d) ((mPar d - x) + (mPar d - d) + p_aa d 0 d) from by unfold Psi_inv; rw [if_neg (by apply enc_ne; dsimp [encodeState]; omega)]]; cases isB with
    | true =>
      have hnp := step_ne_P hd1 (State.E x hy) true trivial; change _ ≤ 1 + Psi_inv State.P (stepState hd1 (State.E x hy) true); rw [show Psi_inv State.P (stepState hd1 (State.E x hy) true) = muP d from by unfold Psi_inv; rw [if_neg hnp]]; omega
    | false =>
      by_cases hx1 : x + 1 < mPar d
      · rw [show stepState hd1 (State.I x hx) false = State.I (x + 1) hx1 from by unfold stepState; dsimp; rw [dif_pos hx1], show stepState hd1 (State.E x hy) false = State.E (x + 1) hx1 from by unfold stepState; dsimp; rw [dif_pos hx1]]; unfold Psi_inv; rw [if_neg (by apply enc_ne; dsimp [encodeState]; omega)]; dsimp; exact le_k_add_min (by omega) (by omega)
      · rw [show stepState hd1 (State.I x hx) false = State.A d hmp.2.2 from by unfold stepState; dsimp; rw [dif_neg hx1], show stepState hd1 (State.E x hy) false = State.I d hmp.2.2 from by unfold stepState; dsimp; rw [dif_neg hx1]]; unfold Psi_inv; rw [if_neg (by apply enc_ne; dsimp [encodeState]; omega)]; dsimp [piCore]; rw [iterAS_A_wrap d hmp.2.2, show p_core d (.A d) (.A 0) = p_aa d 0 d from by unfold p_core; rw [if_neg (by intro h; injection h; omega), p_aa_symm]]; exact le_k_add_min (by omega) (by omega)
  have hASAS : ∀ u1 u2 : State d, encodeState u1 ≠ encodeState u2 → isAS u1 = true → isAS u2 = true → Psi_inv u1 u2 ≤ 1 + Psi_inv (stepState hd1 u1 isB) (stepState hd1 u2 isB) := fun u1 u2 hne hu1 hu2 => by
    rw [show Psi_inv u1 u2 = min (muP d) (p2 u1 u2) from by unfold Psi_inv; rw [if_neg hne]; cases u1 <;> first | contradiction | (cases u2 <;> first | contradiction | rfl)]
    cases isB with
    | true => exact Nat.le_trans (Nat.min_le_right _ _) (p2_le_succ_psi_b hd u1 u2 (by cases u1 <;> first | contradiction | rfl) (by cases u2 <;> first | contradiction | rfl))
    | false =>
      have hu1' := stepAS_stays_AS hd1 u1 hu1; have hu2' := stepAS_stays_AS hd1 u2 hu2; have hp1 := piCore_step_false hd1 u1 (by cases u1 <;> first | contradiction | trivial); have hp2 := piCore_step_false hd1 u2 (by cases u2 <;> first | contradiction | trivial); have hne_c : piCore d u1 ≠ piCore d u2 := (by cases u1 <;> first | contradiction | (cases u2 <;> first | contradiction | (dsimp [piCore]; intro h; cases h <;> exact hne rfl))); have hp2_eq : p2 u1 u2 = p_core d (piCore d u1) (piCore d u2) := (by unfold p2; rw [if_neg hne]; dsimp; rw [if_neg hne_c]); have hst := p_core_step_a hd _ _ (coreValid hd1 u1) (coreValid hd1 u2); rw [← hp1, ← hp2] at hst
      by_cases heq : encodeState (stepState hd1 u1 false) = encodeState (stepState hd1 u2 false)
      · rw [show Psi_inv (stepState hd1 u1 false) (stepState hd1 u2 false) = 0 from by unfold Psi_inv; rw [if_pos heq], hp2_eq]; rw [encodeState_inj hd1 heq, show p_core d (piCore d (stepState hd1 u2 false)) (piCore d (stepState hd1 u2 false)) = 0 from by simp [p_core]] at hst; omega
      · rw [show Psi_inv (stepState hd1 u1 false) (stepState hd1 u2 false) = min (muP d) (p2 (stepState hd1 u1 false) (stepState hd1 u2 false)) from by
            unfold Psi_inv; rw [if_neg heq]; cases h1 : stepState hd1 u1 false <;> rw [h1] at hu1' <;> first | contradiction | (cases h2 : stepState hd1 u2 false <;> rw [h2] at hu2' <;> first | contradiction | rfl), hp2_eq]
        refine le_k_add_min (by omega) ?_; have := p_core_le_p2 hd1 (stepState hd1 u1 false) (stepState hd1 u2 false); omega
  cases s1 with
  | P => exact hP s2 he0
  | I x hx => cases s2 with
    | P => exact sym hinv (hP _ (Ne.symm he0)) | I y _ => have hxy := hinv x y rfl rfl; subst hxy; exact False.elim (he0 rfl) | E y hy => have hxy := hinv x y rfl rfl; subst hxy; exact hIE x hx hy | A _ _ | S _ _ _ => exact hIAS x hx _ rfl
  | E x hx => cases s2 with
    | P => exact sym hinv (hP _ (Ne.symm he0)) | E y _ => have hxy := hinv x y rfl rfl; subst hxy; exact False.elim (he0 rfl) | I y hy => have hxy := hinv x y rfl rfl; subst hxy; exact sym hinv (hIE x hy hx) | A _ _ | S _ _ _ => exact hEAS x hx _ rfl
  | A _ _ | S _ _ _ => cases s2 with
    | P => exact sym hinv (hP _ (Ne.symm he0)) | I y hy => exact sym hinv (hIAS y hy _ rfl) | E y hy => exact sym hinv (hEAS y hy _ rfl) | A _ _ | S _ _ _ => exact hASAS _ _ he0 rfl rfl
theorem Psi_inv_evalState_le {d : Nat} (hd : 3 ≤ d) (s1 s2 : State d) (w : List (Fin 2)) (hinv : Inv_d s1 s2) : Psi_inv s1 s2 ≤ w.length + Psi_inv (evalState (by omega) s1 w) (evalState (by omega) s2 w) := by
  induction w generalizing s1 s2 with
  | nil => simp [evalState]
  | cons c rest ih =>
    have h1 := Psi_inv_step hd s1 s2 (c.val == 1) hinv; have h2 := ih _ _ (Inv_d_step (by omega) s1 s2 (c.val == 1) hinv); change Psi_inv s1 s2 ≤ (rest.length + 1) + Psi_inv (evalState (by omega) (stepState (by omega) s1 (c.val == 1)) rest) (evalState (by omega) (stepState (by omega) s2 (c.val == 1)) rest); omega
theorem not_mergesWithAnother_P_lt_muP {d : Nat} (hd : 3 ≤ d) (w : List (Fin 2)) (hlen : w.length < muP d) : ¬ MergesWithAnother (M_d_star d (by omega)) (encodeState (State.P (d := d))) w := by intro ⟨p, hpne, hev⟩; have hd1 : 1 ≤ d := (by omega); rw [← encode_decodeState hd1 p, eval_M_d_star_encode, eval_M_d_star_encode] at hev; have hle := Psi_inv_evalState_le hd State.P (decodeState hd1 p) w (Inv_d_P_left _); have h0 : Psi_inv (evalState hd1 State.P w) (evalState hd1 (decodeState hd1 p) w) = 0 := (by unfold Psi_inv; rw [if_pos hev.symm]); have hP : Psi_inv State.P (decodeState hd1 p) = muP d := (by unfold Psi_inv; rw [if_neg fun h => hpne (by rw [← encode_decodeState hd1 p, h])]); omega
theorem not_question : ¬ Research.Question := by intro ⟨C, _, hC⟩; let d := 4 * C + 3; have hd : 3 ≤ d := (by omega); obtain ⟨w, hlen, hmerge⟩ := hC (nStar d) 2 (by unfold nStar; omega) (M_d_star d (by omega)) (M_d_star_stronglyConnected d (by omega)) (M_d_star_synchronizing d (by omega)) (encodeState State.P); have hm_eq : mPar d = 3 * d * d + 3 * d := (by unfold mPar rPar lPar; grind); have hw_eq : wLap d = 3 * d * d + 1 := (by unfold wLap rPar; omega); have hmu_eq : muP d = 3 * d * d * d + 3 * d * d + 4 * d + 3 := (by unfold muP bMax; rw [hm_eq, hw_eq]; grind); have hdiff : muP d = C * nStar d + (156 * C * C + 276 * C + 123) := (by rw [hmu_eq]; unfold nStar; dsimp [d]; grind); exact not_mergesWithAnother_P_lt_muP hd w (Nat.lt_of_le_of_lt hlen (by omega)) hmerge
def nTrimmed (d : Nat) : Nat := 8 * d * d + 8 * d + 4
def muTrimmed (d : Nat) : Nat := 2 * d * d * d + 3 * d * d + 3 * d + 3
theorem trimmed_funnel_finite_d_domination (d : Nat) : 128 * (muTrimmed d) * (muTrimmed d) = (nTrimmed d) * (nTrimmed d) * (nTrimmed d) + (384 * d * d * d * d + 1792 * d * d * d + 2304 * d * d + 1920 * d + 1088) ∧ (nTrimmed d) * (nTrimmed d) * (nTrimmed d) < 128 * (muTrimmed d) * (muTrimmed d) := by have h : 128 * (muTrimmed d) * (muTrimmed d) = (nTrimmed d) * (nTrimmed d) * (nTrimmed d) + (384 * d * d * d * d + 1792 * d * d * d + 2304 * d * d + 1920 * d + 1088) := (by unfold nTrimmed muTrimmed; grind); exact ⟨h, by omega⟩
def MaxCorankOneLetters {n k : Nat} (M : Automaton n k) : Prop := ∀ a : Fin k, n ≤ setCard (image M (fun _ => True) [a]) + 1
theorem corankOne_implies_maxCorankOne {n k : Nat} {M : Automaton n k} (h : CorankOneLetters M) : MaxCorankOneLetters M := fun a => by have := h a; omega
private theorem setCard_le_of_imp {n : Nat} {A B : StateSet n} (h : ∀ x, A x → B x) : setCard A ≤ setCard B := by rw [← setL_len, ← setL_len]; exact A0100.nodup_length_le (List.Pairwise.filter _ (finRange_nodup n)) fun x hx => List.mem_filter.mpr ⟨List.mem_finRange x, pDec_iff.mpr (h x (pDec_iff.mp (List.mem_filter.mp hx).2))⟩
theorem maxCorankOne_image_step_ge {n k : Nat} {M : Automaton n k} (hcor : MaxCorankOneLetters M) (S : StateSet n) (a : Fin k) : setCard S ≤ setCard (image M S [a]) + 1 := by
  have huniv : setCard (fun _ : Fin n => True) = n := (by rw [← setL_len, List.filter_eq_self.mpr fun _ _ => pDec_iff.mpr trivial]; simp); have hsp := setCard_split_inter (fun _ : Fin n => True) S; rw [huniv] at hsp; have hS1 : setCard (fun x : Fin n => True ∧ S x) = setCard S := setCard_congr fun _ => ⟨And.right, fun h => ⟨trivial, h⟩⟩; let Sc : StateSet n := fun x => True ∧ ¬ S x; have hsc_eq : setCard (fun x : Fin n => True ∧ ¬ S x) = setCard Sc := rfl
  have hcov : setCard (image M (fun _ => True) [a]) ≤ setCard (image M S [a]) + setCard (image M Sc [a]) := by have hsp2 := setCard_split_inter (image M (fun _ => True) [a]) (image M S [a]); have h1 := setCard_le_of_imp (A := fun y => image M (fun _ => True) [a] y ∧ image M S [a] y) (B := image M S [a]) fun _ h => h.2; have h2 := setCard_le_of_imp (A := fun y => image M (fun _ => True) [a] y ∧ ¬ image M S [a] y) (B := image M Sc [a]) fun _ ⟨⟨x, _, hx⟩, hns⟩ => ⟨x, ⟨trivial, fun hs => hns ⟨x, hs, hx⟩⟩, hx⟩; omega
  have hmap : setCard (image M Sc [a]) ≤ setCard Sc := (by rw [← setL_len, ← setL_len]; let Lc := (List.finRange n).filter fun x => pDec (Sc x); let Li := (List.finRange n).filter fun y => pDec (image M Sc [a] y); have hsub : ∀ y ∈ Li, y ∈ Lc.map (fun x => M.step x a) := fun y hy => (by obtain ⟨x, hxc, hxy⟩ := pDec_iff.mp (List.mem_filter.mp hy).2; exact List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨List.mem_finRange x, pDec_iff.mpr hxc⟩, hxy⟩); exact Nat.le_trans (A0100.nodup_length_le (List.Pairwise.filter _ (finRange_nodup n)) hsub) (by rw [List.length_map]; exact Nat.le_refl _)); have ha := hcor a; omega
theorem maxCorankOne_image_word_ge {n k : Nat} {M : Automaton n k} (hcor : MaxCorankOneLetters M) (w : List (Fin k)) : n ≤ setCard (image M (fun _ => True) w) + w.length := by
  have hgen : ∀ (u : List (Fin k)) (S : StateSet n), setCard S ≤ setCard (image M S u) + u.length := fun u => by
    induction u with
    | nil => intro S; have hc : setCard (image M S []) = setCard S := setCard_congr fun y => ⟨fun ⟨x, hs, hx⟩ => hx ▸ hs, fun hs => ⟨y, hs, rfl⟩⟩; simp [hc]
    | cons a rest ih =>
      intro S; have himg : setCard (image M S (a :: rest)) = setCard (image M (image M S [a]) rest) := setCard_congr fun y => ⟨fun ⟨x, hs, hx⟩ => ⟨M.step x a, ⟨x, hs, rfl⟩, hx⟩, fun ⟨z, ⟨x, hs, hxz⟩, hzy⟩ => ⟨x, hs, by change M.step x a = z at hxz; simpa [eval, hxz] using hzy⟩⟩; have h1 := maxCorankOne_image_step_ge hcor S a; have h2 := ih (image M S [a]); simp only [List.length_cons, himg]; omega
  have huniv : setCard (fun _ : Fin n => True) = n := (by rw [← setL_len, List.filter_eq_self.mpr fun _ _ => pDec_iff.mpr trivial]; simp); have := hgen w (fun _ => True); omega
theorem exact_quarter_square_identity_and_bound (n : Nat) (hn : 2 ≤ n) : 2 * ((n / 2 - 1 + 1) * (n - 1 - (n / 2 - 1)) + (n * n) / 4 - (n / 2 - 1)) = n * n - n + 2 ∧ n / 2 - 1 < (n * n) / 4 := by
  obtain ⟨k, hk⟩ : ∃ k, n / 2 = k + 1 := ⟨n / 2 - 1, by omega⟩; have hT : n / 2 - 1 = k := (by omega); by_cases hev : n % 2 = 0
  · have hn_eq : n = 2 * (k + 1) := (by omega); have hq : (n * n) / 4 = (k + 1) * (k + 1) := (by rw [hn_eq, show (2 * (k + 1)) * (2 * (k + 1)) = 4 * ((k + 1) * (k + 1)) from by grind, Nat.mul_div_right _ (by decide)]); rw [hq, hT]; rw [hn_eq, show 2 * (k + 1) - 1 - k = k + 1 from by omega]; have h1 : (k + 1) * (k + 1) = k * k + 2 * k + 1 := (by grind); have h2 : (2 * (k + 1)) * (2 * (k + 1)) = 4 * (k * k) + 8 * k + 4 := (by grind); rw [h1, h2]; exact ⟨by omega, by omega⟩
  · have hn_eq : n = 2 * (k + 1) + 1 := (by omega); have hq : (n * n) / 4 = (k + 1) * (k + 2) := (by rw [hn_eq, show (2 * (k + 1) + 1) * (2 * (k + 1) + 1) = 1 + 4 * ((k + 1) * (k + 2)) from by grind, Nat.add_mul_div_left 1 _ (by decide)]; simp); rw [hq, hT]; rw [hn_eq, show 2 * (k + 1) + 1 - 1 - k = k + 2 from by omega]; have h1 : (k + 1) * (k + 2) = k * k + 3 * k + 2 := (by grind); have h2 : (2 * (k + 1) + 1) * (2 * (k + 1) + 1) = 4 * (k * k) + 12 * k + 9 := (by grind); rw [h1, h2]; exact ⟨by omega, by omega⟩
end Research
