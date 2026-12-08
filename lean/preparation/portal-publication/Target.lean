import Mathlib

/-- A classical occurrence is a subsequence obtained by assigning increasing
    values to the ranks 1 through the largest rank of the pattern. -/
def EggeFishburnEq38.occurs (pattern word : List ℕ) : Prop :=
  let ranks := pattern.foldr max 0
  ∃ value : ℕ → ℕ,
    (∀ r, 1 ≤ r → r < ranks → value r < value (r + 1)) ∧
    (∀ r, 1 ≤ r → r ≤ ranks → value r ∈ word) ∧
    (pattern.map value).Sublist word

/-- The Fishburn condition in zero-based positions. The inequalities keep
    all three positions, including the adjacent pair, inside the word. -/
def EggeFishburnEq38.isFishburn (word : List ℕ) : Prop :=
  ∀ i j : ℕ, i + 1 < j → j < word.length →
    ¬ (word.getD i 0 = word.getD j 0 + 1 ∧
      word.getD j 0 + 1 < word.getD (i + 1) 0)

/-- Fishburn permutations of the integers 1 through n avoiding every
    given classical pattern. -/
def EggeFishburnEq38.avoiders (n : ℕ) (patterns : List (List ℕ)) : Set (List ℕ) :=
  {word | word.Perm (List.range' 1 n) ∧ EggeFishburnEq38.isFishburn word ∧
    ∀ pattern ∈ patterns, ¬ EggeFishburnEq38.occurs pattern word}

/-- Egge, arXiv:2208.01484v1, Conjecture 10.17, equation (38).
    Add 4 before subtracting in the natural-number expression. -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    (EggeFishburnEq38.avoiders n [[3, 2, 1], [1, 2, 4, 3]]).ncard = n ^ 2 + 4 - 3 * n ∧
    (EggeFishburnEq38.avoiders n [[3, 2, 1], [2, 1, 3, 4]]).ncard = n ^ 2 + 4 - 3 * n
