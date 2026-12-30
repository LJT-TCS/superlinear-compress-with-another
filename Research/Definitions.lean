import Research.Automata

namespace Research

/-- A partner is a DISTINCT INITIAL state; a specified partner is not required. -/
def MergesWithAnother {n k : Nat} (M : Automaton n k) (q : Fin n)
    (w : List (Fin k)) : Prop :=
  ∃ p, p ≠ q ∧ eval M p w = eval M q w

/-- Szykula v2, Conjecture 6: one absolute constant for ALL automata and states. -/
def LinearCompressWithAnotherConjecture : Prop :=
  ∃ C : Nat, 0 < C ∧ ∀ (n k : Nat), 2 ≤ n → ∀ M : Automaton n k,
    StronglyConnected M → Synchronizing M → ∀ q : Fin n,
    ∃ w, w.length ≤ C * n ∧ MergesWithAnother M q w

def CorankOneLetters {n k : Nat} (M : Automaton n k) : Prop :=
  ∀ a : Fin k, setCard (image M (fun _ => True) [a]) + 1 = n

/-- The former restricted target, not separately named in the source.
Its exact open status was not independently established; retained as background. -/
def BinaryCorankOneLinearConjecture : Prop :=
  ∃ C : Nat, 0 < C ∧ ∀ n : Nat, 2 ≤ n → ∀ M : Automaton n 2,
    StronglyConnected M → Synchronizing M → CorankOneLetters M → ∀ q : Fin n,
    ∃ w, w.length ≤ C * n ∧ MergesWithAnother M q w

/-- The actual Cerny conjecture, recorded for context; distinct from Conjecture 6. -/
def CernyConjecture : Prop :=
  ∀ (n k : Nat), 1 ≤ n → ∀ M : Automaton n k,
    Synchronizing M → ∃ w, w.length ≤ (n - 1) ^ 2 ∧ ResetWord M w

theorem general_implies_binary_corank_one
    (h : LinearCompressWithAnotherConjecture) : BinaryCorankOneLinearConjecture := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C, hC, ?_⟩
  intro n hn M hsc hsync _ q
  exact h n 2 hn M hsc hsync q

end Research
