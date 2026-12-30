import Research.Question
import Research.Proofs.A0013.Count

/-! Minimal pure-`Std` list cardinality and word-iteration foundations (`nodup_length_le`, `powWord`). -/

namespace Research.Proofs
def _unit : Unit := ()
end Research.Proofs

namespace Research.Proofs.A0100

theorem nodup_length_le {α : Type} [DecidableEq α] {A B : List α}
    (hnd : A.Nodup) (hsub : ∀ x ∈ A, x ∈ B) : A.length ≤ B.length := by
  induction A generalizing B with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨hx_not, hxs_nd⟩ := List.nodup_cons.mp hnd
    have hxB : x ∈ B := hsub x List.mem_cons_self
    have hsub' : ∀ y ∈ xs, y ∈ B.erase x := fun y hy =>
      (List.mem_erase_of_ne (by rintro rfl; exact hx_not hy)).mpr (hsub y (List.mem_cons_of_mem _ hy))
    have hle := ih hxs_nd hsub'
    have hlen := List.length_erase_of_mem hxB
    have hpos := List.length_pos_of_mem hxB
    simp only [List.length_cons]
    omega

end Research.Proofs.A0100

namespace Research.A0178

def powWord {k : Nat} : Nat → List (Fin k) → List (Fin k)
  | 0, _ => []
  | t + 1, v => v ++ powWord t v

theorem powWord_length {k : Nat} (t : Nat) (v : List (Fin k)) :
    (powWord t v).length = t * v.length := by
  induction t with
  | zero => simp [powWord]
  | succ t ih => simp [powWord, ih, Nat.succ_mul]; omega

end Research.A0178
