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
      have h₁ : altSum (x :: xs) + altSum xs = x := by
        conv => pattern altSum (x :: xs); unfold altSum
        rw [← Int.add_neg_eq_sub]
        rw [Int.neg_add_cancel_right x $ altSum xs]
      have h₂ : List.cons x = fun x_1 => x :: x_1 := by
        rfl
      have h₃ : ∀ (l : List Int) , (altSum ∘ List.cons x) l = x - altSum l := by
        intro l
        cases l
        case nil =>
          rw [Function.comp_apply]
          unfold altSum
          unfold altSum
          rfl
        case cons =>
          rw [Function.comp_apply]
          conv => lhs; unfold altSum
      by
        rw [subs]
        rw [List.map_append]
        simp only [List.map_map, List.sum_append]
        rw [← h₂]
