import Research.Automata

/-! Canonical unordered non-loop pairs `allPairs n` on `Fin n` (`x < y`). -/

namespace Research.Proofs.A0013

def triangle {n : Nat} : List (Fin n) → List (Fin n × Fin n)
  | [] => []
  | x :: D => D.map (Prod.mk x) ++ triangle D

def allPairs (n : Nat) : List (Fin n × Fin n) := triangle (List.finRange n)

private theorem tri_mem {n : Nat} (D : List (Fin n)) (hs : D.Pairwise (· < ·)) (x y : Fin n) :
    (x, y) ∈ triangle D ↔ x ∈ D ∧ y ∈ D ∧ x < y := by
  induction D with
  | nil => simp [triangle]
  | cons z D ih =>
    rw [List.pairwise_cons] at hs
    simp only [triangle, List.mem_append, List.mem_map, Prod.mk.injEq, List.mem_cons, ih hs.2]
    grind

private theorem tri_nodup {n : Nat} {D : List (Fin n)} (hs : D.Pairwise (· < ·)) : (triangle D).Nodup := by
  induction D with
  | nil => simp [triangle]
  | cons z D ih =>
    rw [List.pairwise_cons] at hs
    apply List.nodup_append.mpr
    refine ⟨hs.2.map _ (fun x y hxy he => (Nat.ne_of_lt hxy) (by cases he; rfl)), ih hs.2, ?_⟩
    intro a ha b hb he
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp ha
    subst b
    have h1 := (tri_mem D hs.2 z y).mp hb
    have h2 := hs.1 _ h1.1
    omega

private theorem range_inc (n : Nat) : (List.finRange n).Pairwise (· < ·) := by
  apply List.pairwise_iff_getElem.mpr
  intro i j _ _ hij
  simpa [Fin.lt_def] using hij

theorem mem_allPairs {n : Nat} {x y : Fin n} : (x, y) ∈ allPairs n ↔ x < y := by
  simp [allPairs, tri_mem _ (range_inc n)]

theorem allPairs_nodup (n : Nat) : (allPairs n).Nodup :=
  tri_nodup (range_inc n)

theorem allPairs_size (n : Nat) : 2 * (allPairs n).length + n = n * n := by
  have sz (D : List (Fin n)) : 2 * (triangle D).length + D.length = D.length * D.length := by
    induction D with
    | nil => rfl
    | cons _ D ih => simp only [triangle, List.length_append, List.length_map, List.length_cons]; grind
  simpa [allPairs] using sz (List.finRange n)

end Research.Proofs.A0013
