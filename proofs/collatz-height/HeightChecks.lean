import CollatzHeightCode

open Collatz Collatz.HeightCode

namespace Collatz.HeightChecks

/-- The two adjacent gaps after sorting the three values, including ties. -/
def sortedGaps (x y z : Nat) : Nat × Nat :=
  let lo := min x (min y z)
  let hi := max x (max y z)
  let mid := x + y + z - lo - hi
  (mid - lo, hi - mid)

def gapHeight (n : Nat) : Nat :=
  let m := shortcut n
  let (p, q) := sortedGaps n m (shortcut m)
  (p + q) / p.gcd q

/-- The executable sorted-gap formula in the article computes the height
used by the classification theorem at every positive seed. -/
theorem gapHeight_eq_height {n : Nat} (hn : 0 < n) : gapHeight n = height n := by
  obtain ⟨k, cases4⟩ : ∃ k, n = 4*k ∨ n = 4*k+1 ∨ n = 4*k+2 ∨ n = 4*k+3 :=
    ⟨n/4, by omega⟩
  rw [height_formula n hn]
  rcases cases4 with rfl | rfl | rfl | rfl
  · have first : shortcut (4*k) = 2*k := by unfold shortcut; split <;> omega
    have second : shortcut (2*k) = k := by unfold shortcut; split <;> omega
    have gaps : sortedGaps (4*k) (2*k) k = (k, 2*k) := by
      apply Prod.ext <;> dsimp [sortedGaps] <;> omega
    have hk : 0 < k := by omega
    simp only [gapHeight, first, second, gaps, Nat.gcd_mul_left_right]
    rw [show k+2*k = 3*k by omega, Nat.mul_div_cancel _ hk]
    split <;> omega
  · have first : shortcut (4*k+1) = 6*k+2 := by unfold shortcut; split <;> omega
    have second : shortcut (6*k+2) = 3*k+1 := by unfold shortcut; split <;> omega
    have gaps : sortedGaps (4*k+1) (6*k+2) (3*k+1) = (k, 2*k+1) := by
      apply Prod.ext <;> dsimp [sortedGaps] <;> omega
    simp only [gapHeight, first, second, gaps, Nat.gcd_mul_right_add_right, Nat.gcd_one_right,
      Nat.div_one]
    split <;> (try split) <;> omega
  · have first : shortcut (4*k+2) = 2*k+1 := by unfold shortcut; split <;> omega
    have second : shortcut (2*k+1) = 3*k+2 := by unfold shortcut; split <;> omega
    have gaps : sortedGaps (4*k+2) (2*k+1) (3*k+2) = (k+1, k) := by
      apply Prod.ext <;> dsimp [sortedGaps] <;> omega
    simp only [gapHeight, first, second, gaps, Nat.gcd_self_add_left, Nat.gcd_one_left,
      Nat.div_one]
    split <;> (try split) <;> (try split) <;> omega
  · have first : shortcut (4*k+3) = 6*k+5 := by unfold shortcut; split <;> omega
    have second : shortcut (6*k+5) = 9*k+8 := by unfold shortcut; split <;> omega
    have gaps : sortedGaps (4*k+3) (6*k+5) (9*k+8) = (2*(k+1), 3*(k+1)) := by
      apply Prod.ext <;> dsimp [sortedGaps] <;> omega
    simp only [gapHeight, first, second, gaps, Nat.gcd_mul_right,
      show Nat.gcd 2 3 = 1 by decide, Nat.one_mul]
    rw [show 2*(k+1)+3*(k+1) = 5*(k+1) by omega, Nat.mul_div_cancel _ (by omega)]
    split <;> (try split) <;> (try split) <;> omega

private theorem hits_short_of_hits_orbit (t n : Nat) (hit : orbit t n = 1) :
    ∃ j, shortOrbit j n = 1 := by
  induction t using Nat.strongRecOn generalizing n with
  | ind t ih =>
    cases t with
    | zero => exact ⟨0, hit⟩
    | succ t =>
      by_cases even : n % 2 = 0
      · have next : step n = shortcut n := by simp [step, shortcut, even]
        have tail : orbit t (shortcut n) = 1 := by simpa only [orbit, next] using hit
        obtain ⟨j, hj⟩ := ih t (by omega) _ tail
        exact ⟨j+1, hj⟩
      · cases t with
        | zero =>
          simp only [orbit, step, if_neg even] at hit
          omega
        | succ t =>
          have nextEven : (3*n+1) % 2 = 0 := by omega
          have tail : orbit t (shortcut n) = 1 := by
            simpa only [orbit, step, shortcut, if_neg even, if_pos nextEven] using hit
          obtain ⟨j, hj⟩ := ih t (by omega) _ tail
          exact ⟨j+1, hj⟩

/-- An eventually zero record is equivalent to reaching 1 under the ordinary
Collatz rule, in which the odd step and the following division count separately. -/
theorem zeros_iff_reachesOne {n : Nat} (hn : 0 < n) :
    (∃ j, ∀ i, bit (shortOrbit (j+i) n) = false) ↔ ReachesOne n := by
  rw [zero_tail_iff_hits_one hn]
  constructor
  · rintro ⟨j, hj⟩
    obtain ⟨t, ht⟩ := shortOrbit_is_orbit j n
    exact ⟨t, ht.trans hj⟩
  · rintro ⟨t, ht⟩
    exact hits_short_of_hits_orbit t n ht

theorem conjecture_iff_eventual_zero :
    Conjecture ↔ ∀ n, 0 < n → ∃ j, ∀ i, bit (shortOrbit (j+i) n) = false :=
  ⟨fun h n hn => (zeros_iff_reachesOne hn).mpr (h n hn),
   fun h n hn => (zeros_iff_reachesOne hn).mp (h n hn)⟩

example : ∀ i, height (shortOrbit i 12) = height (shortOrbit i 40) :=
  (same_heights_iff (by decide) (by decide)).mpr
    (Or.inr (Or.inr ⟨2, Or.inl ⟨rfl, rfl⟩⟩))

example : ∀ i : Fin 30, bit (shortOrbit i 17176) = bit (shortOrbit i 62007) := by
  decide +kernel

example : bit (shortOrbit 30 17176) ≠ bit (shortOrbit 30 62007) := by
  decide +kernel

/-- Encode the first `length` bits in order, with the first bit most significant. -/
def bitPrefix (length seed : Nat) : Nat := Id.run do
  let mut n := seed
  let mut word := 0
  for _ in [:length] do
    let h := gapHeight n
    word := 2 * word + (if h = 3 ∨ h = 5 then 1 else 0)
    n := shortcut n
  return word

end Collatz.HeightChecks

open Collatz.HeightChecks in
def main : IO Unit := do
  let bound := 65536
  let mut words30 : Std.HashSet Nat := {}
  let mut words31 : Std.HashSet Nat := {}
  for n in [1:bound+1] do
    let word := bitPrefix 31 n
    words30 := words30.insert (word / 2)
    words31 := words31.insert word
  IO.println s!"Seeds 1..{bound}: {words30.size} distinct 30-bit prefixes; {words31.size} distinct 31-bit prefixes."
  -- {1,2} and {3·2^k,10·2^k} for k = 0,...,12 give 14 disjoint pairs.
  let expectedClasses := bound - 14
  unless words30.size < expectedClasses && words31.size == expectedClasses do
    throw (IO.userError "The computed counts disagree with the stated minimum of 31 bits.")
