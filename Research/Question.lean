import Research.Definitions

namespace Research

/-- Project target: Szykula's Conjecture 6, uniformly over all finite alphabets. -/
def Question : Prop :=
  ∃ C : Nat, 0 < C ∧ ∀ (n k : Nat), 2 ≤ n → ∀ M : Automaton n k,
    StronglyConnected M → Synchronizing M → ∀ q : Fin n,
    ∃ w, w.length ≤ C * n ∧ MergesWithAnother M q w

theorem question_iff_source_statement :
    Question ↔ LinearCompressWithAnotherConjecture := Iff.rfl

#check Question
#print axioms question_iff_source_statement

end Research
