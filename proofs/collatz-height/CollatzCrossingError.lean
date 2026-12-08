import CollatzDescent

/-!
# The additive error before a first coefficient crossing

Before the first crossing, an odd step after i previous odd steps can occur
at time t only if 2^t ≤ 3^i. In the affine numerator the new +1 therefore
contributes at most the largest power of two at most 3^i. This gives an
integer bound at every length, without estimating the size of each iterate.

The projective heights 3 and 5 count even-even and odd-odd transitions
above ten. Their difference gives a second descent criterion that can be
tested at any length divisible by eight.
-/

namespace Collatz.Descent

/-- Upper bound on the additive part of 2^k T^k(n) after q odd inputs. -/
def crossingCap : Nat → Nat
  | 0 => 0
  | q+1 => 3 * crossingCap q + 2 ^ (3^q : Nat).log2

private theorem orbit_succ_right (k n : Nat) :
    shortOrbit (k+1) n = shortcut (shortOrbit k n) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => exact ih (shortcut n)

private theorem odds_succ_right (k n : Nat) :
    oddSteps (k+1) n = oddSteps k n + (if shortOrbit k n % 2 = 0 then 0 else 1) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    change oddSteps (k+1) (shortcut n) + _ = (oddSteps k (shortcut n) + _) + _
    rw [ih]
    exact Nat.add_right_comm _ _ _

/-- Earlier coefficients need only be checked through time k-1. The
coefficient at k may be above or below one. -/
theorem prefix_error_bound {k n : Nat}
    (earlier : ∀ t, t < k → 2^t ≤ 3^oddSteps t n) :
    2^k * shortOrbit k n ≤ 3^oddSteps k n * n + crossingCap (oddSteps k n) := by
  induction k with
  | zero => simp [shortOrbit, oddSteps, crossingCap]
  | succ k ih =>
    have prev := ih (fun t ht => earlier t (by omega))
    let x := shortOrbit k n
    let q := oddSteps k n
    change 2^k*x ≤ 3^q*n + crossingCap q at prev
    rw [orbit_succ_right, odds_succ_right, Nat.pow_succ]
    change 2^k*2 * shortcut x ≤
      3^(q + (if x%2=0 then 0 else 1))*n + crossingCap (q + (if x%2=0 then 0 else 1))
    by_cases e : x%2=0
    · have evenStep : 2*shortcut x = x := by rw [shortcut, if_pos e]; omega
      simpa only [if_pos e, Nat.add_zero, Nat.mul_assoc, evenStep] using prev
    · have oddStep : 2*shortcut x = 3*x+1 := by rw [shortcut, if_neg e]; omega
      have pos : 0 < (3:Nat)^q := Nat.pow_pos (by decide)
      have before : k ≤ (3^q : Nat).log2 :=
        (Nat.le_log2 (Nat.ne_of_gt pos)).mpr (earlier k (by omega))
      have dyadic := Nat.pow_le_pow_right (by decide : 0 < 2) before
      simp only [if_neg e, Nat.mul_assoc, oddStep, Nat.mul_add, Nat.mul_one]
      calc
        2^k*(3*x) + 2^k = 3*(2^k*x) + 2^k := by ac_rfl
        _ ≤ 3*(3^q*n + crossingCap q) + 2^(3^q : Nat).log2 :=
          Nat.add_le_add (Nat.mul_le_mul_left 3 prev) dyadic
        _ = 3^(q+1)*n + crossingCap (q+1) := by
          rw [Nat.mul_add, crossingCap, Nat.pow_succ' (m := 3), Nat.mul_assoc]; omega

/-- An integer comparison implies strict descent at the endpoint itself. -/
theorem drop_of_prefix_gap {k n : Nat}
    (earlier : ∀ t, t < k → 2^t ≤ 3^oddSteps t n)
    (gap : crossingCap (oddSteps k n) < (2^k - 3^oddSteps k n)*n) :
    shortOrbit k n < n := by
  have crossed : 3^oddSteps k n ≤ 2^k := by
    apply Nat.le_of_not_gt
    intro h
    simp [Nat.sub_eq_zero_of_le (Nat.le_of_lt h)] at gap
  apply Nat.lt_of_mul_lt_mul_left (a := 2^k)
  calc
    _ ≤ _ := prefix_error_bound earlier
    _ < 3^oddSteps k n*n + (2^k-3^oddSteps k n)*n := Nat.add_lt_add_left gap _
    _ = 2^k*n := by rw [← Nat.add_mul, Nat.add_sub_of_le crossed]

theorem coefficient_lt_of_drop {k n : Nat} (drop : shortOrbit k n < n) :
    3^oddSteps k n < 2^k := by
  have balance := affine_balance k n
  have strict := Nat.mul_lt_mul_of_pos_left (show shortOrbit k n+1 < n+1 by omega)
    (Nat.two_pow_pos k)
  exact Nat.lt_of_mul_lt_mul_right (by omega : 3^oddSteps k n*(n+1) < 2^k*(n+1))

/-- The projective height of (x,T(x),T²(x)) receives weight 0 at height 3,
weight 2 at height 5, and weight 1 at all other heights. -/
def heightWeight (x : Nat) : Nat :=
  if HeightCode.height x = 3 then 0 else if HeightCode.height x = 5 then 2 else 1

def heightScore : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, n => heightScore k (shortcut n) + heightWeight n

/-- Count occurrences of the given projective height at input times 0,...,k-1. -/
def heightCount (h : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, n => heightCount h k (shortcut n) + (if HeightCode.height n = h then 1 else 0)

theorem score_from_counts (k n : Nat) :
    heightScore k n + heightCount 3 k n = k + heightCount 5 k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    have tail := ih (shortcut n)
    simp only [heightCount, heightScore, heightWeight]
    by_cases three : HeightCode.height n = 3 <;> by_cases five : HeightCode.height n = 5 <;>
      simp [three, five] <;> omega

private theorem heightWeight_of_large {x : Nat} (large : 10 < x) :
    heightWeight x = x%2 + shortcut x%2 := by
  unfold heightWeight
  rw [HeightCode.height_formula x (by omega)]
  unfold shortcut
  rcases (show x%4=0 ∨ x%4=1 ∨ x%4=2 ∨ x%4=3 by omega) with h | h | h | h
  all_goals
    simp [h]
    (repeat' split) <;> omega

private theorem score_balance {k n : Nat} (large : ∀ t, t < k → 10 < shortOrbit t n) :
    heightScore k n + n%2 = 2*oddSteps k n + shortOrbit k n%2 := by
  induction k generalizing n with
  | zero => simp [heightScore, shortOrbit, oddSteps]
  | succ k ih =>
    have tail := ih (n := shortcut n) (fun t ht => large (t+1) (by omega))
    have head := heightWeight_of_large (x := n) (large 0 (by omega))
    simp only [heightScore, shortOrbit, oddSteps]
    split <;> omega

/-- At an odd seed this is (k + number of fives - number of threes + 1)/2,
rounded down. A single initial parity bit also covers even seeds. -/
def oddsFromHeights (k n : Nat) : Nat := (heightScore k n + n%2)/2

/-- Up to and including the first crossing, the heights give the exact odd
count. The input at time k need not be larger than ten. -/
theorem odds_from_heights_before_crossing {k n : Nat} (large : 10 < n)
    (earlier : ∀ t, t < k → 2^t ≤ 3^oddSteps t n) :
    oddsFromHeights k n = oddSteps k n := by
  have clean (t : Nat) (ht : t < k) : 10 < shortOrbit t n :=
    Nat.lt_of_lt_of_le large (Nat.le_of_not_gt fun drop =>
      (Nat.not_lt_of_ge (earlier t ht)) (coefficient_lt_of_drop drop))
  unfold oddsFromHeights
  rw [score_balance clean]
  omega

/-- No upper bound on k. The first crossing computed from the heights alone
(and the parity of the seed) is the true first coefficient crossing. -/
theorem first_height_crossing_iff {k n : Nat} (large : 10 < n) :
    ((∀ t, t < k → 2^t ≤ 3^oddsFromHeights t n) ∧ 3^oddsFromHeights k n < 2^k) ↔
    ((∀ t, t < k → 2^t ≤ 3^oddSteps t n) ∧ 3^oddSteps k n < 2^k) := by
  constructor
  · rintro ⟨beforeHeight, endHeight⟩
    have earlier (t : Nat) (ht : t < k) : 2^t ≤ 3^oddSteps t n := by
      induction t using Nat.strongRecOn with
      | ind t ih =>
        have eqn := odds_from_heights_before_crossing (k := t) large
          (fun j hj => ih j hj (by omega))
        simpa only [eqn] using beforeHeight t ht
    exact ⟨earlier, by simpa only [odds_from_heights_before_crossing large earlier] using endHeight⟩
  · rintro ⟨earlier, crossed⟩
    have eqn (t : Nat) (ht : t ≤ k) := odds_from_heights_before_crossing (k := t) large
      (fun j hj => earlier j (by omega))
    exact ⟨fun t ht => by rw [eqn t (by omega)]; exact earlier t ht,
      by rw [eqn k (by omega)]; exact crossed⟩

/-- A test directly on the two counts, with no hypothesis on coefficient
crossings or on the intervening values. -/
theorem descent_of_height_counts {n m : Nat} (hn : 10 < n) (hm : 0 < m)
    (counts : heightCount 5 (8*m) n ≤ heightCount 3 (8*m) n + 2*m) :
    ∃ t, t ≤ 8*m ∧ shortOrbit t n < n := by
  apply Classical.byContradiction
  intro none
  have safe (t : Nat) (ht : t ≤ 8*m) : n ≤ shortOrbit t n :=
    Nat.le_of_not_gt fun drop => none ⟨t, ht, drop⟩
  have bias := odd_count_of_no_descent hm (by omega : 1 < n) ((staysAbove_iff ..).mpr safe)
  have parity := score_balance (k := 8*m) (fun t ht => Nat.lt_of_lt_of_le hn (safe t (by omega)))
  have tally := score_from_counts (8*m) n
  omega

private theorem count_fives_after_hit {j n : Nat} (hit : shortOrbit j n = 1) (k : Nat) :
    heightCount 5 k n ≤ j := by
  have cycle (r x : Nat) (hx : x = 1 ∨ x = 2) : heightCount 5 r x = 0 := by
    induction r generalizing x with
    | zero => rfl
    | succ r ih =>
      rcases hx with rfl | rfl
      · exact ih 2 (Or.inr rfl)
      · exact ih 1 (Or.inl rfl)
  induction j generalizing n k with
  | zero => exact Nat.le_of_eq (cycle k n (Or.inl hit))
  | succ j ih =>
    cases k with
    | zero => exact Nat.zero_le _
    | succ k =>
      have prev := ih (n := shortcut n) hit k
      simp only [heightCount]; split <;> omega

/-- Convergence is equivalent to the existence of a prefix with this
height-count inequality for each seed above ten. The seed may determine
the length of the prefix. -/
theorem conjecture_iff_height_counts :
    Conjecture ↔ ∀ n, 10 < n → ∃ m, 0 < m ∧
      heightCount 5 (8*m) n ≤ heightCount 3 (8*m) n + 2*m := by
  constructor
  · intro conjecture n hn
    obtain ⟨t, ordinary⟩ := conjecture n (by omega)
    obtain ⟨j, hit⟩ := Marked.short_reaches_one ordinary
    refine ⟨j+1, by omega, ?_⟩
    have bound := count_fives_after_hit hit (8*(j+1))
    omega
  · intro prefixes
    apply conjecture_iff_descent.mpr
    intro n hn
    by_cases large : 10 < n
    · obtain ⟨m, hm, counts⟩ := prefixes n large
      obtain ⟨j, _, drop⟩ := descent_of_height_counts large hm counts
      obtain ⟨t, eqn⟩ := shortOrbit_is_orbit j n
      exact ⟨t, eqn ▸ drop⟩
    · have small : ∀ a : Fin 11, 1 < a.val → ∃ j : Fin 21, orbit j.val a.val < a.val := by
        decide +kernel
      obtain ⟨t, drop⟩ := small ⟨n, by omega⟩ hn
      exact ⟨t.val, drop⟩

private theorem fives_on_odd_run (k a : Nat) (ha : 0 < a) :
    heightCount 5 k (2^(k+1)*a-1) = k ∧ heightCount 3 k (2^(k+1)*a-1) = 0 := by
  induction k generalizing a with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    let b := 2^k*a
    have positive : 0 < b := Nat.mul_pos (Nat.two_pow_pos _) ha
    have start : 2^(k+1+1)*a-1 = 4*b-1 := by
      apply congrArg (fun x : Nat => x-1)
      dsimp [b]; rw [Nat.pow_succ', Nat.pow_succ', show 4 = 2*2 by decide]; ac_rfl
    have next : shortcut (4*b-1) = 2^(k+1)*(3*a)-1 := by
      rw [shortcut, if_neg (show (4*b-1)%2 ≠ 0 by omega), Nat.pow_succ']
      change (3*(4*b-1)+1)/2 = 2*2^k*(3*a)-1
      have eqn : 2*2^k*(3*a) = 6*b := by
        dsimp [b]; rw [show 6 = 2*3 by decide]; ac_rfl
      omega
    have height : HeightCode.height (4*b-1) = 5 := by
      rw [HeightCode.height_formula (4*b-1) (by omega), show (4*b-1)%4=3 by omega]
      rfl
    obtain ⟨fives, threes⟩ := ih (3*a) (by omega)
    simp [start, heightCount, height, next, fives, threes]

/-- Every proposed fixed observation length has a positive seed with
height 5 at every input in that prefix. -/
theorem constant_five_prefix (k : Nat) :
    heightCount 5 k (2^(k+1)-1) = k ∧ heightCount 3 k (2^(k+1)-1) = 0 := by
  simpa using fives_on_odd_run k 1 (by decide)

private theorem crossingCap_lower (q : Nat) : q*3^q ≤ 6*crossingCap q := by
  induction q with
  | zero => decide
  | succ q ih =>
    let p : Nat := 3^q
    have half : p ≤ 2*2^p.log2 := by
      have h := Nat.lt_log2_self (n := p)
      rw [Nat.pow_succ'] at h
      omega
    calc
      (q+1)*3^(q+1) = 3*(q*p) + 3*p := by
        dsimp [p]; rw [Nat.add_mul, Nat.one_mul, Nat.pow_succ']; ac_rfl
      _ ≤ 3*(6*crossingCap q) + 3*(2*2^p.log2) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ ih) (Nat.mul_le_mul_left _ half)
      _ = 6*crossingCap (q+1) := by dsimp only [p]; rw [crossingCap, Nat.mul_add]; omega

/-- No fixed lower bound F on the seed makes the additive estimate succeed
at every first power of two above 3^q. This comparison does not assert the
existence of a seed of size F with that first crossing. -/
theorem crossing_cap_loses_fixed_floor (F q : Nat) (many : 6*F ≤ q) :
    let k := (3^q : Nat).log2+1
    3^q < 2^k ∧ (2^k-3^q)*F ≤ crossingCap q := by
  refine ⟨Nat.lt_log2_self, ?_⟩
  let p : Nat := 3^q
  have base : 2^p.log2 ≤ p := Nat.log2_self_le (Nat.ne_of_gt (Nat.pow_pos (by decide)))
  have gap : 2^(p.log2+1)-p ≤ p := by rw [Nat.pow_succ']; omega
  have large : 6*(F*p) ≤ 6*crossingCap q := by
    rw [← Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_right p many) (crossingCap_lower q)
  calc
    (2^(p.log2+1)-p)*F ≤ p*F := Nat.mul_le_mul_right _ gap
    _ = F*p := Nat.mul_comm ..
    _ ≤ crossingCap q := (Nat.mul_le_mul_left_iff (by decide : 0 < 6)).mp large

end Collatz.Descent
