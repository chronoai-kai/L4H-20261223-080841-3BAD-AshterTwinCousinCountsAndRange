import Segment

namespace AshterSegment

def twinTest (x : Nat) : Prop :=
  (x ≤ 512 ∧ x.Prime) ∨ (2 ≤ x ∧ x < 513^2 ∧ Nat.gcd x (Nat.factorial 512) = 1)

instance (x : Nat) : Decidable (twinTest x) := by unfold twinTest; infer_instance

theorem primeOfTwinTest {x : Nat} (h : twinTest x) : x.Prime := by
  rcases h with ⟨_, h⟩ | ⟨hl, hu, hg⟩
  · exact h
  by_contra H
  have hfac := Nat.minFac_sq_le_self (by omega : 0 < x) H
  have bounded : x.minFac ≤ 512 := by
    by_contra! ten
    have := Nat.pow_le_pow_left (show 513 ≤ x.minFac by omega) 2
    omega
  have p : x.minFac.Prime := Nat.minFac_prime (by omega)
  have hd := Nat.dvd_gcd (Nat.minFac_dvd x) (Nat.dvd_factorial p.pos bounded)
  rw [hg] at hd
  exact p.not_dvd_one hd

def shiftedUnion (mask : Nat) : List Nat → Nat
  | [] => 0
  | i :: rest =>
    if twinTest (6*i-1) ∧ twinTest (6*i+1)
    then (mask <<< i) ||| shiftedUnion mask rest
    else shiftedUnion mask rest

theorem trueShift {mask index : Nat} (choices : List Nat)
    (h : (shiftedUnion mask choices).testBit index = true) :
    ∃ i, i ≤ index ∧ (6*i-1).Prime ∧ (6*i+1).Prime ∧ mask.testBit (index-i) = true := by
  induction choices with
  | nil => simp [shiftedUnion] at h
  | cons i rest ih =>
    rw [shiftedUnion] at h
    split at h
    · rename_i prime
      rw [Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with h|h
      · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
        exact ⟨i, h.1, (primeOfTwinTest prime.1), (primeOfTwinTest prime.2), h.2⟩
      · exact ih h
    · exact ih h

def covers (base width bound skip count : Nat) (choices : List Nat) : Bool :=
  let required := 2 ^ count - 1
  ((((shiftedUnion (allowed base width bound) choices) >>> skip) &&& required) == required)

theorem coveragePrimePairs {base width bound skip count : Nat} {choices : List Nat}
    (h : covers base width bound skip count choices = true)
    (hb : 0 < base) (boundOk : 6 * (base + width) ≤ (bound+1)^2)
    {n : Nat} (lower : 3*(base+skip) ≤ n) (upper : n < 3*(base+skip+count)) :
    ∃ p q, ashterPair n p q := by
  let j := n/3 - (base+skip)
  have jlt : j < count := by dsimp [j]; omega
  have he : n/3 = base + skip + j := by dsimp [j]; omega
  simp only [covers, beq_iff_eq] at h
  have bit := congrArg (fun bits : Nat => bits.testBit j) h
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    jlt, decide_true, Bool.and_true] at bit
  obtain ⟨i, iLe, pLower, pUpper, mem⟩ := trueShift choices bit
  let k := base + (skip+j-i)
  have pkLower : Nat.Prime (6*k+1) := candidatePrime hb boundOk (Or.inl rfl) mem
  have pkUpper : Nat.Prime (6*k+5) := candidatePrime hb boundOk (Or.inr rfl) mem
  have hi : 0 < i := by
    by_contra! hi
    have : i=0 := by omega
    subst i
    exact (by decide : ¬ Nat.Prime (6*0-1)) pLower
  have hn : n = 3*(i+k) ∨ n = 3*(i+k)+1 ∨ n = 3*(i+k)+2 := by dsimp [k]; omega
  rcases hn with hn|hn|hn
  · refine ⟨6*i-1,6*k+1,pLower,.inr ?_,pkLower,.inr ?_,by omega⟩
    · rwa [show 6*i-1+2 = 6*i+1 by omega]
    · simpa only [Nat.add_assoc] using pkUpper
  · refine ⟨6*i+1,6*k+1,pUpper,.inl ?_,pkLower,.inr ?_,by omega⟩
    · rwa [show 6*i+1-2 = 6*i-1 by omega]
    · simpa only [Nat.add_assoc] using pkUpper
  · refine ⟨6*i-1,6*k+5,pLower,.inr ?_,pkUpper,.inl ?_,by omega⟩
    · rwa [show 6*i-1+2 = 6*i+1 by omega]
    · rwa [show 6*k+5-4 = 6*k+1 by omega]

end AshterSegment
