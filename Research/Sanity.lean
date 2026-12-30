import Research.Definitions

namespace Research

def collapseTwo : Automaton 2 1 := ⟨fun _ _ => 0⟩

example : MergesWithAnother collapseTwo 0 [0] := by
  exact ⟨1, by decide, rfl⟩

example : ¬ MergesWithAnother collapseTwo 0 [] := by
  intro ⟨p, hp, heq⟩
  exact hp heq

theorem empty_word_never_merges {n k : Nat} (M : Automaton n k) (q : Fin n) :
    ¬ MergesWithAnother M q [] := by
  intro ⟨p, hp, heq⟩
  exact hp heq

#check CernyConjecture
#check LinearCompressWithAnotherConjecture
#print axioms general_implies_binary_corank_one
#print axioms empty_word_never_merges
end Research
