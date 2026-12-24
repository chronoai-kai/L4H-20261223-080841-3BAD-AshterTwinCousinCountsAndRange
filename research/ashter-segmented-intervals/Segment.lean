import Target
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Factorial

namespace AshterSegment

def repeatedBit (step : Nat) : Nat → Nat
  | 0 => 1
  | depth + 1 =>
    let block := repeatedBit step depth
    block ||| (block <<< (step * 2 ^ depth))

theorem testRepeated (step depth index : Nat) (positive : 0 < step) :
    (repeatedBit step depth).testBit index = true ↔ index < step * 2 ^ depth ∧ step ∣ index := by
  induction depth generalizing index with
  | zero =>
    rw [repeatedBit, pow_zero, mul_one]
    conv_lhs => rw [show (1 : Nat) = 2 ^ 0 from rfl]
    rw [Nat.testBit_two_pow, decide_eq_true_eq]
    constructor
    · intro h
      subst index
      exact ⟨positive, dvd_zero step⟩
    · rintro ⟨lt, hd⟩
      by_contra hn
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero (Ne.symm hn)) hd
      omega
  | succ depth ih =>
    simp only [repeatedBit, Nat.testBit_or, Nat.testBit_shiftLeft,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ih, pow_succ, ← mul_assoc]
    have hd : step ∣ step * 2 ^ depth := dvd_mul_right _ _
    by_cases h : step * 2 ^ depth ≤ index
    · simp only [h, true_and, not_lt_of_ge h, false_and, false_or,
        Nat.dvd_sub_iff_left h hd]
      omega
    · simp only [h, false_and, or_false]
      omega

def phase (base factor residue : Nat) : Nat :=
  (residue + factor - base % factor) % factor

theorem phase_eq {base index factor residue : Nat} (hf : 0 < factor)
    (h : base + index ≡ residue [MOD factor]) : index ≡ phase base factor residue [MOD factor] := by
  have hm : base % factor < factor := Nat.mod_lt _ hf
  have hl : index + base % factor ≡ residue + factor [MOD factor] := calc
    index + base % factor ≡ base + index [MOD factor] := by
      rw [add_comm base index]
      exact (Nat.mod_modEq base factor).add_left index
    _ ≡ residue [MOD factor] := h
    _ ≡ residue + factor [MOD factor] := by simp
  have he : residue + factor - base % factor + base % factor = residue + factor := by omega
  have hh : index ≡ residue + factor - base % factor [MOD factor] :=
    Nat.ModEq.add_right_cancel' (base % factor) (by simpa only [he] using hl)
  exact hh.trans (Nat.mod_modEq _ _).symm

def strike (base width factor residue : Nat) : Nat :=
  repeatedBit factor (Nat.log 2 (width / factor) + 1) <<< phase base factor residue

theorem testStrike {base width factor residue index : Nat}
    (hf : 0 < factor) (hi : index < width) (h : base + index ≡ residue [MOD factor]) :
    (strike base width factor residue).testBit index = true := by
  have hp := phase_eq hf h
  have psmall : phase base factor residue < factor := Nat.mod_lt _ hf
  have he : index % factor = phase base factor residue := Nat.mod_eq_of_modEq hp psmall
  have hle : phase base factor residue ≤ index := he ▸ Nat.mod_le _ _
  have hd : factor ∣ index - phase base factor residue := by
    rw [← he]
    exact ⟨index / factor, by have := Nat.mod_add_div index factor; omega⟩
  have hw : width < factor * 2 ^ (Nat.log 2 (width / factor) + 1) := by
    rw [mul_comm factor, ← Nat.div_lt_iff_lt_mul hf]

    exact Nat.lt_pow_succ_log_self (by decide) _
  simpa only [strike, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
    testRepeated _ _ _ hf] using And.intro hle (And.intro (by omega :
    index - phase base factor residue < factor * 2 ^ (Nat.log 2 (width / factor) + 1)) hd)

def mark (base width factor : Nat) : Nat :=
  strike base width factor (factor / 6) ||| strike base width factor (5 * factor / 6)

theorem marksFactor {base index width factor quotient r : Nat}
    (hf : 0 < factor) (hi : index < width) (hr : r = 1 ∨ r = 5)
    (he : factor * quotient = 6 * (base + index) + r) :
    (mark base width factor).testBit index = true := by
  have hm := congrArg (· % 6) he
  have hres : quotient % 6 = 1 ∨ quotient % 6 = 5 := by
    rw [Nat.mul_mod] at hm
    have cases : factor % 6 = 0 ∨ factor % 6 = 1 ∨ factor % 6 = 2 ∨ factor % 6 = 3 ∨
        factor % 6 = 4 ∨ factor % 6 = 5 := by omega
    rcases cases with h|h|h|h|h|h <;> rw [h] at hm <;> omega
  have hs := congrArg (factor * ·) (Nat.div_add_mod quotient 6)
  rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm factor 6, Nat.mul_assoc, he] at hs
  simp only [mark, Nat.testBit_or, Bool.or_eq_true]
  rcases hres with h|h
  · rw [h, Nat.mul_one] at hs
    have hsum : base + index = factor * (quotient / 6) + factor / 6 := by omega
    exact Or.inl (testStrike hf hi (by rw [hsum]; simp))
  · rw [h, Nat.mul_comm factor 5] at hs
    have hsum : base + index = factor * (quotient / 6) + 5 * factor / 6 := by omega
    exact Or.inr (testStrike hf hi (by rw [hsum]; simp))


def smallFactorial : Nat := Nat.factorial 128

def sieveFactor (d : Nat) : Prop :=
  5 ≤ d ∧ (d % 6 = 1 ∨ d % 6 = 5) ∧ (d ≤ 128 ∨ Nat.gcd d smallFactorial = 1)

instance (d : Nat) : Decidable (sieveFactor d) := by unfold sieveFactor; infer_instance

theorem primeSurvives {d : Nat} (hp : d.Prime) (hd : 5 ≤ d) (hm : d % 6 = 1 ∨ d % 6 = 5) :
    sieveFactor d := by
  refine ⟨hd, hm, ?_⟩
  by_cases small : d ≤ 128
  · exact .inl small
  · apply Or.inr
    rw [← Nat.coprime_iff_gcd_eq_one, hp.coprime_iff_not_dvd]
    exact mt hp.dvd_factorial.mp small

def strikeAll (base width bound : Nat) : Nat :=
  (List.range (bound + 1)).foldl (fun mask factor =>
    if sieveFactor factor then mask ||| mark base width factor else mask) 0

theorem foldHasMark {base width factor index : Nat} {factors : List Nat}
    (hf : sieveFactor factor)
    (hmarked : (mark base width factor).testBit index = true)
    (initial : Nat) (out :
      (factors.foldl (fun mask d => if sieveFactor d then mask ||| mark base width d
        else mask) initial).testBit index = false) :
    initial.testBit index = false ∧ factor ∉ factors := by
  induction factors generalizing initial with
  | nil => exact ⟨out, by simp⟩
  | cons d rest ih =>
    simp only [List.foldl_cons] at out
    have h := ih _ out
    refine ⟨?_, ?_⟩
    · by_cases hd : sieveFactor d
      · have left := h.1
        simp only [hd, ite_true, Nat.testBit_or, Bool.or_eq_false_iff] at left
        exact left.1
      · simpa only [hd, ite_false] using h.1
    · intro hm
      rcases List.mem_cons.mp hm with he|he
      · subst d
        have left := h.1
        simp [hf, hmarked] at left
      · exact h.2 he

def allowed (base width bound : Nat) : Nat :=
  let interval := 2 ^ width - 1
  interval ^^^ (strikeAll base width bound &&& interval)

theorem candidatePrime {base width bound index r : Nat}
    (hb : 0 < base) (boundOk : 6 * (base + width) ≤ (bound+1)^2)
    (hr : r = 1 ∨ r = 5) (h : (allowed base width bound).testBit index = true) :
    Nat.Prime (6*(base+index)+r) := by
  have hi : index < width := by
    by_contra! outside
    simp [allowed, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, outside] at h
  have hu : (strikeAll base width bound).testBit index = false := by
    simpa [allowed, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow_sub_one, hi] using h
  let x := 6*(base+index)+r
  change Nat.Prime x
  by_contra hn
  have hp : x.minFac.Prime := Nat.minFac_prime (by dsimp [x]; omega)
  have hs : x.minFac ^ 2 ≤ x := Nat.minFac_sq_le_self (by dsimp [x]; omega) hn
  have hl : x.minFac ≤ bound := by
    by_contra! hbound
    have := Nat.pow_le_pow_left (show bound+1 ≤ x.minFac by omega) 2
    have hx : x < 6 * (base + width) := by dsimp [x]; omega
    omega
  have hdiv : x.minFac ∣ x := Nat.minFac_dvd x
  have hh : 5 ≤ x.minFac := by
    have smallCases : 5 ≤ x.minFac ∨ x.minFac = 2 ∨ x.minFac = 3 ∨ x.minFac = 4 :=
      by have := hp.two_le; omega
    rcases smallCases with h|h|h|h
    · exact h
    · rw [h, Nat.dvd_iff_mod_eq_zero] at hdiv
      dsimp [x] at hdiv
      omega
    · rw [h, Nat.dvd_iff_mod_eq_zero] at hdiv
      dsimp [x] at hdiv
      omega
    · rw [h] at hp
      exact False.elim ((by decide : ¬Nat.Prime 4) hp)
  obtain ⟨q,hq⟩ := hdiv
  have hm : (mark base width x.minFac).testBit index = true :=
    marksFactor hp.pos hi hr hq.symm
  have hrs : x.minFac % 6 = 1 ∨ x.minFac % 6 = 5 := by
    have hmod := congrArg (· % 6) hq
    change (6*(base+index)+r) % 6 = (x.minFac * q) % 6 at hmod
    rw [Nat.mul_mod x.minFac q] at hmod
    have hcases : x.minFac % 6 = 0 ∨ x.minFac % 6 = 1 ∨ x.minFac % 6 = 2 ∨
        x.minFac % 6 = 3 ∨ x.minFac % 6 = 4 ∨ x.minFac % 6 = 5 := by omega
    rcases hcases with h|h|h|h|h|h <;> rw [h] at hmod <;> omega
  exact (foldHasMark (primeSurvives hp hh hrs) hm 0 (by simpa only [strikeAll] using hu)).2
    (List.mem_range.mpr (by omega))

end AshterSegment
