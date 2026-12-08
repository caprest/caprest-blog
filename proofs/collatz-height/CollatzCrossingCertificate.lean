import CollatzCrossingError
import CollatzFirstCrossing

/-!
# A checked interval for the first coefficient crossing

The only orbit enumeration added here is a descent test for starting values
from 2^17 through 2^18-1. The bound for all larger seeds uses crossingCap.
All numerical certificates are reduced by the Lean kernel.
-/

namespace Collatz.Descent

/-- Carry the current power of three and its additive cap to the next test. -/
private def checkGaps (floor : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | count+1, p, b =>
    decide (b < (2^(p.log2+1)-p)*floor) &&
      checkGaps floor count (3*p) (3*b + 2^p.log2)

private theorem checkGaps_sound {floor count a : Nat}
    (ok : checkGaps floor count (3^a) (crossingCap a) = true)
    (q : Nat) (lo : a ≤ q) (hi : q < a+count) :
    crossingCap q < (2^((3^q : Nat).log2+1)-3^q)*floor := by
  induction count generalizing a with
  | zero => omega
  | succ m ih =>
    simp only [checkGaps, Bool.and_eq_true, decide_eq_true_eq] at ok
    by_cases eqn : a = q
    · exact eqn ▸ ok.1
    · apply ih (a := a+1) _ (by omega) (by omega)
      simpa only [crossingCap, Nat.pow_succ' (m := 3)] using ok.2

set_option maxRecDepth 6000 in
private theorem all_gaps : checkGaps 238671 1636 1 0 = true := by decide +kernel

private theorem margin_through_2592 {k q : Nat} (time : k ≤ 2592) (crossed : 3^q < 2^k) :
    crossingCap q < (2^k-3^q)*238671 := by
  have small : q < 1636 := by
    apply Nat.lt_of_not_ge
    intro many
    have a := Nat.pow_le_pow_right (by decide : 0 < 3) many
    have b := Nat.pow_le_pow_right (by decide : 0 < 2) time
    have no : ¬ (3:Nat)^1636 < 2^2592 := by decide +kernel
    exact no (Nat.lt_of_le_of_lt a (Nat.lt_of_lt_of_le crossed b))
  have exactGap := checkGaps_sound (a := 0) all_gaps q (Nat.zero_le _) small
  have first : (3^q : Nat).log2+1 ≤ k :=
    (Nat.log2_lt (Nat.ne_of_gt (Nat.pow_pos (by decide)))).mpr crossed
  exact Nat.lt_of_lt_of_le exactGap (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right
    (Nat.pow_le_pow_right (by decide : 0 < 2) first) _))

set_option maxHeartbeats 4000000 in
private theorem upper_seeds :
    allBlock (fun n => !(staysAbove n 124 n)) 17 (2^17) = true := by
  iterate 7 (all_goals apply joinBlock)
  all_goals as_aux_lemma => decide +kernel

private theorem small_seed_drop {n : Nat} (hn : 1 < n) (bound : n < 2^18) :
    ∃ j, j ≤ 135 ∧ shortOrbit j n < n := by
  by_cases low : n < 2^17
  · obtain ⟨j, hj, drop, _⟩ := first_descent_below_two_pow_17 hn low
    exact ⟨j, hj, drop⟩
  · have checked := allBlock_sound (n := n) upper_seeds (by omega) (by omega)
    apply Classical.byContradiction
    intro none
    have safe := (staysAbove_iff n 124 n).mpr (fun i hi =>
      Nat.le_of_not_gt (fun drop => none ⟨i, by omega, drop⟩))
    simp [safe] at checked

/-- For every seed greater than one, a first crossing at or before step 2592
is exactly the first strict descent in the shortcut orbit. -/
theorem first_crossing_is_first_drop_2592 {n k : Nat} (hn : 1 < n) (time : k ≤ 2592)
    (earlier : ∀ t, t < k → 2^t ≤ 3^oddSteps t n) (crossed : 3^oddSteps k n < 2^k) :
    (∀ t, t < k → n ≤ shortOrbit t n) ∧ shortOrbit k n < n := by
  by_cases prev : k ≤ 135
  · exact first_crossing_is_first_drop hn (by omega) earlier crossed
  have safe (t : Nat) (ht : t < k) : n ≤ shortOrbit t n :=
    Nat.le_of_not_gt (fun drop => (Nat.not_lt_of_ge (earlier t ht)) (coefficient_lt_of_drop drop))
  refine ⟨safe, ?_⟩
  by_cases large : 238671 ≤ n
  · exact drop_of_prefix_gap earlier (Nat.lt_of_lt_of_le (margin_through_2592 time crossed)
      (Nat.mul_le_mul_left _ large))
  · obtain ⟨j, hj, drop⟩ := small_seed_drop hn (show n < 2^18 by omega)
    exact False.elim ((Nat.not_lt_of_ge (safe j (by omega))) drop)

/-- The first time the coefficient estimated from the observed heights
falls below one also gives the exact descent time on this interval. -/
theorem first_height_crossing_is_first_drop_2592 {n k : Nat} (large : 10 < n) (time : k ≤ 2592)
    (earlier : ∀ t, t < k → 2^t ≤ 3^oddsFromHeights t n)
    (crossed : 3^oddsFromHeights k n < 2^k) :
    (∀ t, t < k → n ≤ shortOrbit t n) ∧ shortOrbit k n < n := by
  have ⟨before, atEnd⟩ := (first_height_crossing_iff large).mp ⟨earlier, crossed⟩
  exact first_crossing_is_first_drop_2592 (by omega) time before atEnd

set_option maxRecDepth 6000 in
/-- The two quotients are thresholds for this bound, not counterexample seeds. -/
theorem crossing_cap_thresholds :
    crossingCap 971 / (2^1539-3^971) = 238670 ∧
    crossingCap 1636 / (2^2593-3^1636) = 420841 := by decide +kernel

/-- The eight-step example used in the article. -/
example : heightCount 5 8 39 = 3 ∧ heightCount 3 8 39 = 2 ∧
    staysAbove 39 7 39 = true ∧ shortOrbit 8 39 = 38 := by decide +kernel

end Collatz.Descent
