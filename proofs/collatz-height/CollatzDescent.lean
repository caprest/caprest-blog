import CollatzHeightCode

/-!
# Descent in a single shortcut orbit

The starting value is the floor we try to cross. As long as it has not
been crossed and it is at least 32, an odd step multiplies the value by
at most 97/64. Even steps halve it. This gives a finite descent test from
the input parities, and a sufficient test using the height bits alone.
-/

namespace Collatz.Descent

open HeightCode

/-- All values at times 0 through `L`, including both endpoints, meet the floor. -/
def staysAbove (floor : Nat) : Nat → Nat → Bool
  | 0, x => decide (floor ≤ x)
  | L+1, x => decide (floor ≤ x) && staysAbove floor L (shortcut x)

theorem staysAbove_iff (floor L x : Nat) :
    staysAbove floor L x = true ↔ ∀ j, j ≤ L → floor ≤ shortOrbit j x := by
  induction L generalizing x with
  | zero => simp [staysAbove, shortOrbit]
  | succ L ih =>
    rw [staysAbove, Bool.and_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro ⟨head, tail⟩ (_ | j) hj
      · exact head
      · exact tail j (by omega)
    · intro h
      exact ⟨h 0 (by omega), fun j hj => h (j+1) (by omega)⟩

/-- Multiply the one-step inequalities while the inputs stay above F. -/
theorem growth (F L x : Nat)
    (floor : ∀ j, j < L → F ≤ shortOrbit j x) :
    2^L * F^(oddSteps L x) * shortOrbit L x ≤ (3*F+1)^(oddSteps L x) * x := by
  induction L generalizing x with
  | zero => simp [oddSteps, shortOrbit]
  | succ L ih =>
    have tail := ih (shortcut x) (fun j hj => floor (j+1) (by omega))
    have hx : F ≤ x := floor 0 (by omega)
    let o := oddSteps L (shortcut x)
    let y := shortOrbit L (shortcut x)
    change 2^L * F^o * y ≤ (3*F+1)^o * shortcut x at tail
    by_cases even : x % 2 = 0
    · have step : 2*shortcut x = x := by rw [shortcut, if_pos even]; omega
      simp only [oddSteps, if_pos even, Nat.add_zero, shortOrbit, Nat.pow_succ']
      calc
        _ = 2 * (2^L * F^o * y) := by ac_rfl
        _ ≤ 2 * ((3*F+1)^o * shortcut x) := Nat.mul_le_mul_left _ tail
        _ = (3*F+1)^o * (2 * shortcut x) := by ac_rfl
        _ = (3*F+1)^o * x := by rw [step]
    · have oddStep : 2*shortcut x = 3*x+1 := by rw [shortcut, if_neg even]; omega
      have step : 2*F*shortcut x ≤ (3*F+1)*x := by
        calc
          _ = F*(2*shortcut x) := by ac_rfl
          _ = 3*F*x+F := by rw [oddStep, Nat.mul_add, Nat.mul_one]; ac_rfl
          _ ≤ 3*F*x+x := Nat.add_le_add_left hx _
          _ = (3*F+1)*x := by rw [Nat.add_mul, Nat.one_mul]
      change 2^(L+1) * F^(oddSteps (L+1) x) * y ≤ (3*F+1)^(oddSteps (L+1) x) * x
      simp only [oddSteps, if_neg even]
      change 2^(L+1) * F^(o+1) * y ≤ (3*F+1)^(o+1) * x
      rw [Nat.pow_succ' (m := 2), Nat.pow_succ' (m := F), Nat.pow_succ' (m := 3*F+1)]
      calc
        _ = (2*F) * (2^L * F^o * y) := by ac_rfl
        _ ≤ (2*F) * ((3*F+1)^o * shortcut x) := Nat.mul_le_mul_left _ tail
        _ = (3*F+1)^o * (2*F*shortcut x) := by ac_rfl
        _ ≤ (3*F+1)^o * ((3*F+1)*x) := Nat.mul_le_mul_left _ step
        _ = (3*F+1) * (3*F+1)^o * x := by ac_rfl

/-- No numerical cutoff: a strict multiplicative margin at any length gives
a genuine drop somewhere in that prefix. -/
theorem descent_of_margin {F L n : Nat} (hF : F ≤ n) (hn : 0 < n)
    (margin : (3*F+1)^(oddSteps L n) < 2^L * F^(oddSteps L n)) :
    ∃ j, j ≤ L ∧ shortOrbit j n < n := by
  apply Classical.byContradiction
  intro no
  have safe (j : Nat) (hj : j ≤ L) : n ≤ shortOrbit j n :=
    Nat.le_of_not_gt (fun lower => no ⟨j, hj, lower⟩)
  have bound := growth F L n (fun j hj => Nat.le_trans hF (safe j (by omega)))
  have endpoint := Nat.mul_le_mul_left (2^L * F^(oddSteps L n)) (safe L (by omega))
  exact (Nat.not_lt_of_ge (Nat.le_trans endpoint bound)) (Nat.mul_lt_mul_of_pos_right margin hn)

private theorem coefficient_contracts {m o : Nat} (hm : 0 < m) (ho : o ≤ 5*m) :
    97^o < 2^(8*m) * 32^o := by
  let r := 5*m-o
  have split : o+r = 5*m := by dsimp [r]; omega
  have compare : 97^o * 32^r ≤ 97^(5*m) := by
    rw [← split, Nat.pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) r)
  have blocks : 97^(5*m) < 2^(8*m) * 32^(5*m) := by
    rw [Nat.pow_mul, Nat.pow_mul, Nat.pow_mul, ← Nat.mul_pow]
    exact Nat.pow_lt_pow_left (by decide) (by omega)
  have strict := Nat.lt_of_le_of_lt compare blocks
  rw [← split, Nat.pow_add, ← Nat.mul_assoc] at strict
  exact Nat.lt_of_mul_lt_mul_right strict

/-- If the orbit has made no descent by time 8m, more than 5m of its
first 8m inputs must be odd. The conclusion concerns the same orbit. -/
theorem odd_count_of_no_drop {m n : Nat} (hm : 0 < m) (hn : 32 ≤ n)
    (safe : staysAbove n (8*m) n = true) : 5*m < oddSteps (8*m) n := by
  have all := (staysAbove_iff ..).mp safe
  have estimate := growth 32 (8*m) n (fun j hj => Nat.le_trans hn (all j (by omega)))
  apply Nat.lt_of_not_ge
  intro low
  have strict := Nat.mul_lt_mul_of_pos_right (coefficient_contracts hm low) (by omega : 0 < n)
  have endpoint := Nat.mul_le_mul_left (2^(8*m) * 32^(oddSteps (8*m) n)) (all (8*m) (by omega))
  exact Nat.not_lt_of_ge (Nat.le_trans endpoint estimate) strict

private theorem small_drops : ∀ n : Fin 32, 1 < n.val →
    ∃ j : Fin 65, shortOrbit j.val n.val < n.val := by decide +kernel

private theorem small_counts : ∀ m : Fin 8, ∀ n : Fin 32, 0 < m.val → 1 < n.val →
    staysAbove n.val (8*m.val) n.val = true → 5*m.val < oddSteps (8*m.val) n.val := by
  decide +kernel

/-- The finitely many seeds below 32 satisfy the same bound. -/
theorem odd_count_of_no_descent {m n : Nat} (hm : 0 < m) (hn : 1 < n)
    (safe : staysAbove n (8*m) n = true) : 5*m < oddSteps (8*m) n := by
  by_cases large : 32 ≤ n
  · exact odd_count_of_no_drop hm large safe
  let seed : Fin 32 := ⟨n, by omega⟩
  by_cases early : m < 8
  · exact small_counts ⟨m, early⟩ seed hm hn safe
  · obtain ⟨j, hj⟩ := small_drops seed hn
    have above := (staysAbove_iff ..).mp safe j.val (by have := j.isLt; omega)
    exact False.elim ((Nat.not_lt_of_ge above) hj)

theorem descent_of_odd_count {m n : Nat} (hm : 0 < m) (hn : 1 < n)
    (few : oddSteps (8*m) n ≤ 5*m) :
    ∃ j, j ≤ 8*m ∧ shortOrbit j n < n := by
  apply Classical.byContradiction
  intro no
  have safe := (staysAbove_iff n (8*m) n).mpr fun j hj =>
    Nat.le_of_not_gt (fun h => no ⟨j,hj,h⟩)
  exact Nat.not_lt_of_ge few (odd_count_of_no_descent hm hn safe)

/-- Count zero height bits at times 0 through L-1. -/
def zeroBits : Nat → Nat → Nat
  | 0, _ => 0
  | L+1, x => zeroBits L (shortcut x) + (if bit x then 0 else 1)

private def evenFlag (n : Nat) := if n % 2 = 0 then 1 else 0

private theorem zero_cost {x : Nat} (hx : 0 < x) :
    (if bit x then 0 else 1) ≤ evenFlag x + evenFlag (shortcut x) := by
  by_cases ex : x % 2 = 0
  · unfold evenFlag; rw [if_pos ex]; split <;> omega
  by_cases ey : shortcut x % 2 = 0
  · unfold evenFlag; rw [if_neg ex, if_pos ey]; split <;> decide
  have bitOne := (bit_transition x hx).mpr (Or.inl (by omega))
  simp [bitOne]

/-- A zero is an edge between opposite parities. Each even input is incident
to at most two such edges and the last endpoint contributes at most one. -/
private theorem zeros_and_odds (L n : Nat) (hn : 0 < n) :
    zeroBits L n + evenFlag n + 2*oddSteps L n ≤
      2*L + evenFlag (shortOrbit L n) := by
  induction L generalizing n with
  | zero => simp [zeroBits, oddSteps, shortOrbit]
  | succ L ih =>
    have pos : 0 < shortcut n := by unfold shortcut; split <;> omega
    have tail := ih (shortcut n) pos
    have cost := zero_cost hn
    simp only [zeroBits, oddSteps, shortOrbit]
    unfold evenFlag at cost tail ⊢
    by_cases e : n % 2 = 0 <;> simp only [e, if_true, if_false] at cost ⊢ <;> omega

/-- At least 6m zeros in the first 8m height bits force this very orbit
below its own starting value by time 8m, for every n > 1. -/
theorem descent_of_zero_bits {m n : Nat} (hm : 0 < m) (hn : 1 < n)
    (zeros : 6*m ≤ zeroBits (8*m) n) : ∃ j, j ≤ 8*m ∧ shortOrbit j n < n := by
  apply descent_of_odd_count hm hn
  have ends := zeros_and_odds (8*m) n (by omega)
  unfold evenFlag at ends
  split at ends <;> split at ends <;> omega

theorem conjecture_of_zero_prefixes
    (prefixes : ∀ n, 1 < n → ∃ m, 0 < m ∧ 6*m ≤ zeroBits (8*m) n) : Conjecture := by
  apply conjecture_iff_descent.mpr
  intro n hn
  obtain ⟨m, hm, hz⟩ := prefixes n hn
  obtain ⟨j, _, drop⟩ := descent_of_zero_bits hm hn hz
  obtain ⟨t, ht⟩ := shortOrbit_is_orbit j n
  exact ⟨t, ht ▸ drop⟩

/-- Sum f(0), ..., f(N-1) without materializing a list of length N. -/
def sumFirst : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | N+1, f => sumFirst N f + f N

private theorem sumFirst_scale (N c : Nat) (f : Nat → Nat) :
    sumFirst N (fun i => c*f i) = c * sumFirst N f := by
  induction N with
  | zero => simp [sumFirst]
  | succ N ih => simp [sumFirst, ih, Nat.mul_add]

private theorem sumFirst_mono (N : Nat) (f g : Nat → Nat) (h : ∀ i, f i ≤ g i) :
    sumFirst N f ≤ sumFirst N g := by
  induction N with
  | zero => exact Nat.le_refl 0
  | succ N ih => exact Nat.add_le_add ih (h N)

private theorem sumFirst_halves (N : Nat) (f : Nat → Nat) :
    sumFirst (2*N) f =
      sumFirst N (fun i => f (2*i)) + sumFirst N (fun i => f (2*i+1)) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [show 2*(N+1) = (2*N+1)+1 by omega]
    simp only [sumFirst]
    rw [ih]
    omega

private def nextStride (a b : Nat) := if a % 2 = 0 then b else 3*b
private def weight (L n : Nat) := 2^oddSteps L n

/-- Inputs of fixed parity in an arithmetic progression map to a new
progression. Its stride is still odd whenever the old stride was odd. -/
private theorem branch_weight (L a b i : Nat) :
    weight (L+1) (a+2*(b*i)) =
      (if a%2=0 then 1 else 2) * weight L (shortcut a + nextStride a b * i) := by
  have same : (a+2*(b*i))%2 = a%2 := by omega
  have next : shortcut (a+2*(b*i)) = shortcut a + nextStride a b * i := by
    simp only [shortcut, same, nextStride]
    split
    · omega
    · rw [Nat.mul_assoc]; omega
  simp only [weight, oddSteps, same, next]
  split <;> simp [Nat.pow_succ, Nat.mul_comm]

/-- Exact parity moment in every progression of odd stride. In each branch
half the inputs have weight multiplier 1 and half have multiplier 2. -/
theorem parity_moment (L a b : Nat) (odd : b % 2 = 1) :
    sumFirst (2^L) (fun i => 2^oddSteps L (a+b*i)) = 3^L := by
  change sumFirst (2^L) (fun i => weight L (a+b*i)) = 3^L
  induction L generalizing a b with
  | zero => simp [sumFirst, weight, oddSteps]
  | succ L ih =>
    have branch (c : Nat) :
        sumFirst (2^L) (fun i => weight (L+1) (c+2*(b*i))) =
          (if c%2=0 then 1 else 2)*3^L := by
      simp only [branch_weight, sumFirst_scale]
      rw [ih]
      unfold nextStride; split <;> omega
    have evenArg (i : Nat) : a+b*(2*i) = a+2*(b*i) := by ac_rfl
    have oddArg (i : Nat) : a+b*(2*i+1) = (a+b)+2*(b*i) := by
      rw [Nat.mul_add, Nat.mul_one]; ac_rfl
    rw [Nat.pow_succ' (m := 2), sumFirst_halves]
    simp only [evenArg, oddArg]
    rw [branch, branch, Nat.pow_succ' (m := 3)]
    split <;> split <;> omega

/-- Count seeds a+b*i, 0 ≤ i < 2^(8m), that have not gone below
their own starting value at any time through step 8m. -/
def survivorCount (m a b : Nat) : Nat :=
  sumFirst (2^(8*m)) fun i =>
    let n := a+b*i
    if staysAbove n (8*m) n then 1 else 0

/-- A finite, unconditional bound. For stride 1 it holds in every block of
2^(8m) consecutive starting values above 1. Dividing by the block size gives
the proportion at most (1/2)(6561/8192)^m. This does not require convergence. -/
theorem survivor_bound {m a b : Nat} (hm : 0 < m) (ha : 1 < a) (hb : b%2 = 1) :
    2^(5*m+1) * survivorCount m a b ≤ 3^(8*m) := by
  unfold survivorCount
  rw [← sumFirst_scale, ← parity_moment (8*m) a b hb]
  apply sumFirst_mono
  intro i
  dsimp only
  split
  · rename_i safe
    rw [Nat.mul_one]
    apply Nat.pow_le_pow_right (by decide)
    have := odd_count_of_no_descent hm (n := a+b*i) (by omega) safe
    omega
  · simp

/-- Bernoulli's inequality with the denominator cleared. -/
private theorem bernoulli (a k : Nat) : (a+k)*a^k ≤ a*(a+1)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have step : (a+k+1)*a ≤ (a+k)*(a+1) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]; omega
    calc
      _ = ((a+k+1)*a)*a^k := by rw [Nat.pow_succ', Nat.add_assoc, Nat.mul_assoc]
      _ ≤ ((a+k)*(a+1))*a^k := Nat.mul_le_mul_right _ step
      _ = ((a+k)*a^k)*(a+1) := by ac_rfl
      _ ≤ (a*(a+1)^k)*(a+1) := Nat.mul_le_mul_right _ ih
      _ = a*(a+1)^(k+1) := by rw [Nat.pow_succ, Nat.mul_assoc]

/-- For every fixed floor F and each o ≥ 3F, take the first power of two
above 3^o. The coefficient contracts but the fixed-floor margin fails.
This is an obstruction to the estimate, not a counterexample orbit. -/
theorem closest_crossing_loses_margin {F o : Nat} (positive : 0 < F) (many : 3*F ≤ o) :
    let L := (3^o : Nat).log2+1
    3^o < 2^L ∧ 2^L * F^o ≤ (3*F+1)^o := by
  refine ⟨Nat.lt_log2_self, ?_⟩
  have half := Nat.log2_self_le (Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < 3) (n := o)))
  have twice : 2*(3*F)^o ≤ (3*F+1)^o := by
    apply (Nat.mul_le_mul_left_iff (by omega : 0 < 3*F)).mp
    calc
      (3*F)*(2*(3*F)^o) = (2*(3*F))*(3*F)^o := by ac_rfl
      _ ≤ (3*F+o)*(3*F)^o := Nat.mul_le_mul_right _ (by omega)
      _ ≤ (3*F)*(3*F+1)^o := bernoulli _ _
  calc
    2^((3^o : Nat).log2+1) * F^o ≤ (2*3^o) * F^o := by
      rw [Nat.pow_succ']; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 half)
    _ = 2*(3*F)^o := by rw [Nat.mul_pow, Nat.mul_assoc]
    _ ≤ (3*F+1)^o := twice

/-- Even after discarding any finite set of inputs, no bounded integer
correction to the identity can remove the +1 from every step. -/
theorem no_bounded_height_correction (B C : Nat) (f : Nat → Nat)
    (near : ∀ n, B ≤ n → f n ≤ n+C ∧ n ≤ f n+C)
    (stepBound : ∀ n, B ≤ n →
      2*f (shortcut n) ≤ (if n%2=0 then 1 else 3)*f n) : False := by
  -- Any positive excess would grow under arbitrarily many reverse even steps.
  have below (n : Nat) (hn : B ≤ n) : f n ≤ n := by
    apply Nat.le_of_not_gt
    intro excess
    have grow (k : Nat) : ∃ x, B ≤ x ∧ x+(k+1) ≤ f x := by
      induction k with
      | zero => exact ⟨n, hn, by omega⟩
      | succ k ih =>
        obtain ⟨x, hx, gap⟩ := ih
        have up := stepBound (2*x) (by omega)
        have even : (2*x)%2=0 := by omega
        simp only [shortcut, even, if_true, Nat.one_mul] at up
        rw [show 2*x/2=x by omega] at up
        exact ⟨2*x, by omega, by omega⟩
    obtain ⟨x, hx, tooHigh⟩ := grow C
    have := (near x hx).1
    omega
  -- Each consecutive odd step then adds at least one unit of deficit.
  have gap (k a : Nat) (ha : B+2 ≤ a) : f (3^k*a-1)+k ≤ 3^k*a-1 := by
    induction k generalizing a with
    | zero => simpa using below (a-1) (by omega)
    | succ k ih =>
      let z := 3^k*a
      have hz : a ≤ z := Nat.le_mul_of_pos_left a (Nat.pow_pos (by decide))
      have prev := ih (2*a) (by omega)
      have rep : 3^k*(2*a) = 2*z := by dsimp [z]; ac_rfl
      rw [rep] at prev
      have odd : (2*z-1)%2 ≠ 0 := by omega
      have next : shortcut (2*z-1) = 3*z-1 := by rw [shortcut, if_neg odd]; omega
      have step := stepBound (2*z-1) (by omega)
      rw [next, if_neg odd] at step
      have target : 3^(k+1)*a = 3*z := by dsimp [z]; rw [Nat.pow_succ', Nat.mul_assoc]
      rw [target]
      omega
  let y := 3^(C+1)*(B+2)-1
  have large : B+2 ≤ 3^(C+1)*(B+2) :=
    Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
  have low := (near y (by dsimp [y]; omega)).2
  have high : f y+(C+1) ≤ y := gap (C+1) (B+2) (by omega)
  omega

end Collatz.Descent
