import Mathlib.Data.Nat.Prime.Defs

def ashterPair (n p q : Nat) : Prop :=
  Nat.Prime p ∧ (Nat.Prime (p - 2) ∨ Nat.Prime (p + 2)) ∧
  Nat.Prime q ∧ (Nat.Prime (q - 4) ∨ Nat.Prime (q + 4)) ∧
  p + q = 2 * n

def ashterCount (n : Nat) : Nat :=
  ((List.range (2 * n + 1)).filter (fun p =>
    decide (Nat.Prime p ∧ (Nat.Prime (p - 2) ∨ Nat.Prime (p + 2)) ∧
      Nat.Prime (2 * n - p) ∧
      (Nat.Prime (2 * n - p - 4) ∨ Nat.Prime (2 * n - p + 4))))).length

def ashterTable : List Nat :=
  [0,0,1,1,2,1,3,3,3,4,4,5,4,3,5,3,3,4,2,3,4,4,4,6,5,4,7,3,3,5,3,3,4,2,3,5,5,4,7,4,5,8,5,4,6,2,2,5,3,4,5,4,4,8,8,8,12,7,6,11,5,5,9,4,5,6,3,2,8,7,7,11,5,5,9,5,5,8,4,4,6,2,3,8,7,6,10,4,4,8,5,5,8]

def wishpool_target_prop : Prop :=
  (∀ i : Nat, i < 93 → ashterTable[i]? = some (ashterCount (i + 1))) ∧
  (∀ p q : Nat, ashterPair 15 p q ↔
    (p,q) ∈ [(7,23),(11,19),(13,17),(17,13),(19,11)]) ∧
  (∀ n : Nat, 2 < n → 2 * n ≤ 34000000000 → ∃ p q : Nat, ashterPair n p q)
