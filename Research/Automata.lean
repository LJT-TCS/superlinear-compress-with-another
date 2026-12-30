import Std

/-! Finite complete semiautomata. No start/accepting states are needed for synchronization. -/
namespace Research

abbrev StateSet (n : Nat) := Fin n → Prop

noncomputable def setCard {n : Nat} (S : StateSet n) : Nat := by
  classical
  exact ((List.finRange n).filter fun q => decide (S q)).length

def Subset {n : Nat} (S T : StateSet n) : Prop := ∀ q, S q → T q

def NonemptySet {n : Nat} (S : StateSet n) : Prop := ∃ q, S q

def ProperSubset {n : Nat} (S T : StateSet n) : Prop :=
  Subset S T ∧ ∃ q, T q ∧ ¬ S q

structure Automaton (n k : Nat) where
  step : Fin n → Fin k → Fin n

def eval {n k : Nat} (M : Automaton n k) (q : Fin n) (w : List (Fin k)) : Fin n :=
  w.foldl M.step q

def image {n k : Nat} (M : Automaton n k) (S : StateSet n)
    (w : List (Fin k)) : StateSet n :=
  fun q => ∃ p, S p ∧ eval M p w = q

def ResetWord {n k : Nat} (M : Automaton n k) (w : List (Fin k)) : Prop :=
  ∃ q, ∀ p, eval M p w = q

def Synchronizing {n k : Nat} (M : Automaton n k) : Prop :=
  ∃ w, ResetWord M w

def StronglyConnected {n k : Nat} (M : Automaton n k) : Prop :=
  ∀ p q, ∃ w, eval M p w = q

def ReachableImage {n k : Nat} (M : Automaton n k) (S : StateSet n) : Prop :=
  ∃ u, ∀ q, S q ↔ image M (fun _ => True) u q

theorem eval_nil {n k : Nat} (M : Automaton n k) (q : Fin n) :
    eval M q [] = q := rfl

theorem eval_append {n k : Nat} (M : Automaton n k) (q : Fin n)
    (u v : List (Fin k)) : eval M q (u ++ v) = eval M (eval M q u) v := by
  simp [eval, List.foldl_append]

theorem reachable_full {n k : Nat} (M : Automaton n k) :
    ReachableImage M (fun _ => True) := by
  refine ⟨[], ?_⟩
  intro q
  constructor
  · intro _
    exact ⟨q, True.intro, rfl⟩
  · intro _
    trivial

end Research
