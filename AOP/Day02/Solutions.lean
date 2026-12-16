/--
Show that alternating sums of sublists over all sublists
only depend on L[0] for a list L
-/

-- Constructing all sublists
def subs {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => subs xs ++ (subs xs).map (x :: ·)

-- Alternating sums over lists
def altSum : List Int → Int
  | [] => 0
  | x :: xs => x - altSum xs

-- Lemma from mathlib
theorem add_add_add_comm (a b c d : Int) : a + b + (c + d) = a + c + (b + d) := by
  simp only [Int.add_left_comm, Int.add_assoc]

-- len(subsets) = 2^|xs|
theorem subs_length {α : Type} (xs : List α) :
    (subs xs).length = 2 ^ xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [subs]
    rw [List.length_append, List.length_map]
    rw [ih]
    rw [List.length_cons]
    rw [Nat.pow_succ, Nat.mul_two]


-- Challenges

-- The sum of alternating sums of x ∷ xs only depends on x
theorem altSum_subs (x : Int) (xs : List Int) :
    ((subs (x :: xs)).map altSum).sum = x * 2 ^ xs.length :=
  have h₁ : ∀ xs, (altSum xs) + altSum (x :: xs) = x := by
    intro xs
    conv => lhs; rw [Int.add_comm]
    simp only [altSum, Int.sub_add_cancel]
  have h₂ : (subs xs).map altSum ≠ [] := by
    simp only [ne_eq, List.ne_nil_iff_length_pos, List.length_map, subs_length]
    grind
  have h₃ : (subs xs).map (altSum ∘ List.cons x) ≠ [] := by
    simp only [ne_eq, List.ne_nil_iff_length_pos, List.length_map, subs_length]
    grind
  by
    simp only [subs, List.map_append, List.sum_append_int, List.map_map]
    rw [← List.cons_head_tail h₂, ← List.cons_head_tail h₃]
    simp only [List.head_map, List.sum_cons]
    rw [add_add_add_comm, Function.comp_apply]
    simp only [h₁]
    -- maybe need to let rec



