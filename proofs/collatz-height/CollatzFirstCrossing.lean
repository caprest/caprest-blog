import CollatzDescent

/-!
# First coefficient crossing

We test the usual coefficient 3^o/2^L at every prefix rather than just at
multiples of eight. For large seeds the multiplicative margin absorbs +1.
For small seeds an exact integer certificate checks the first descent.
-/

namespace Collatz.Descent

/-- Starting with coefficient p/d, check that a strict drop below a occurs
within fuel steps and that no earlier coefficient is less than one. -/
private def checkFirst : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, a, x, _, _ => decide (x < a)
  | k+1, a, x, p, d =>
    if x < a then true else if p < d then false else
      checkFirst k a (shortcut x) (if x%2=0 then p else 3*p) (2*d)

private theorem checkFirst_sound {fuel a x p d : Nat} (ok : checkFirst fuel a x p d = true) :
    ∃ j, j ≤ fuel ∧ shortOrbit j x < a ∧
      ∀ i, i < j → d*2^i ≤ p*3^(oddSteps i x) := by
  induction fuel generalizing x p d with
  | zero =>
    have drop : x < a := of_decide_eq_true ok
    exact ⟨0, Nat.le_refl _, drop, fun i hi => by omega⟩
  | succ k ih =>
    by_cases drop : x < a
    · exact ⟨0, by omega, drop, fun i hi => by omega⟩
    by_cases crossed : p < d
    · simp [checkFirst, drop, crossed] at ok
    simp only [checkFirst, if_neg drop, if_neg crossed] at ok
    obtain ⟨j, limit, lower, earlier⟩ := ih ok
    refine ⟨j+1, by omega, lower, ?_⟩
    intro i hi
    cases i with
    | zero => simp [oddSteps]; omega
    | succ i =>
      have tail := earlier i (by omega)
      calc
        d*2^(i+1) = (2*d)*2^i := by rw [Nat.pow_succ']; ac_rfl
        _ ≤ _ := tail
        _ = p*3^(oddSteps (i+1) x) := by
          simp only [oddSteps]
          split <;> simp [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm]

/-- A balanced subdivision keeps kernel checking independent of a linear
recursion depth in the number of starting values. -/
def allBlock (test : Nat → Bool) : Nat → Nat → Bool
  | 0, a => test a
  | k+1, a => allBlock test k a && allBlock test k (a+2^k)

theorem allBlock_sound {f : Nat → Bool} {k a n : Nat}
    (ok : allBlock f k a = true) (lo : a ≤ n) (hi : n < a+2^k) : f n = true := by
  induction k generalizing a with
  | zero =>
    have eqn : n = a := by simp at hi; omega
    simpa [eqn, allBlock] using ok
  | succ k ih =>
    have pair : allBlock f k a = true ∧ allBlock f k (a+2^k) = true := by
      simpa only [allBlock, Bool.and_eq_true] using ok
    obtain ⟨left, right⟩ := pair
    by_cases first : n < a+2^k
    · exact ih left lo first
    · exact ih right (by omega) (by rw [Nat.pow_succ] at hi; omega)

private def smallTest (n : Nat) : Bool := decide (n ≤ 1) || checkFirst 135 n n 1 1

theorem joinBlock {f : Nat → Bool} {k a : Nat} (left : allBlock f k a = true)
    (right : allBlock f k (a+2^k) = true) : allBlock f (k+1) a = true := by
  simp [allBlock, left, right]

set_option maxHeartbeats 4000000 in
/-- Separate kernel certificates for 128 blocks of 1024 seeds bound the working memory. -/
private theorem small_certificate : allBlock smallTest 17 0 = true := by
  iterate 7 (all_goals apply joinBlock)
  all_goals as_aux_lemma => decide +kernel

theorem first_descent_below_two_pow_17 {n : Nat} (hn : 1 < n) (bound : n < 2^17) :
    ∃ j, j ≤ 135 ∧ shortOrbit j n < n ∧
      ∀ i, i < j → 2^i ≤ 3^oddSteps i n := by
  have ok := allBlock_sound (n := n) small_certificate (Nat.zero_le _) (by simpa using bound)
  simp only [smallTest, Bool.or_eq_true, decide_eq_true_eq] at ok
  obtain ⟨j, lim, lower, earlier⟩ := checkFirst_sound (ok.resolve_left (by omega))
  exact ⟨j, lim, lower, fun i hi => by simpa using earlier i hi⟩

/-- The 135-step bound on this interval is sharp. -/
theorem last_small_drop :
    staysAbove 35655 134 35655 = true ∧ shortOrbit 135 35655 = 29405 := by decide +kernel

/-- For each allowable odd count it suffices to compare against the first
power of two strictly larger than 3^o. All 971 comparisons use exact integers. -/
private theorem margins : ∀ o : Fin 971,
    (3*131072+1 : Nat)^o.val < 2^((3^o.val : Nat).log2+1) * 131072^o.val := by
  decide +kernel

private theorem margin_before_1538 {L o : Nat} (time : L ≤ 1538) (crossed : 3^o < 2^L) :
    (3*131072+1 : Nat)^o < 2^L * 131072^o := by
  have small : o < 971 := by
    apply Nat.lt_of_not_ge
    intro tooMany
    have left := Nat.pow_le_pow_right (by decide : 0 < 3) (show 971 ≤ o by omega)
    have right := Nat.pow_le_pow_right (by decide : 0 < 2) time
    have impossible : ¬ (3^971 : Nat) < 2^1538 := by decide +kernel
    exact impossible (Nat.lt_of_le_of_lt left (Nat.lt_of_lt_of_le crossed right))
  have bound := margins ⟨o, small⟩
  have next : (3^o : Nat).log2+1 ≤ L :=
    (Nat.log2_lt (Nat.ne_of_gt (Nat.pow_pos (by decide)))).mpr crossed
  exact Nat.lt_of_lt_of_le bound
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) next))

/-- For any positive seed above 1, a coefficient crossing within its first
1538 shortcut steps forces an actual descent by the time of that crossing. -/
theorem descent_of_crossing_1538 {L n : Nat} (hn : 1 < n) (time : L ≤ 1538)
    (crossed : 3^(oddSteps L n) < 2^L) : ∃ j, j ≤ L ∧ shortOrbit j n < n := by
  by_cases large : 131072 ≤ n
  · exact descent_of_margin large (by omega) (margin_before_1538 time crossed)
  · obtain ⟨j, _, lower, earlier⟩ :=
      first_descent_below_two_pow_17 hn (show n < 2^17 from by omega)
    exact ⟨j, Nat.le_of_not_gt (fun late => (Nat.not_lt_of_ge (earlier L late)) crossed), lower⟩

/-- The first coefficient crossing and the first descent agree through the
certified horizon, even when a later endpoint rises above the starting value. -/
theorem crossing_iff_descent_1538 {n K : Nat} (hn : 1 < n) (time : K ≤ 1538) :
    (∃ L, L ≤ K ∧ 3^(oddSteps L n) < 2^L) ↔ (∃ j, j ≤ K ∧ shortOrbit j n < n) := by
  constructor
  · rintro ⟨L, hk, crossed⟩
    obtain ⟨j, hj, lower⟩ := descent_of_crossing_1538 hn (Nat.le_trans hk time) crossed
    exact ⟨j, Nat.le_trans hj hk, lower⟩
  · rintro ⟨j, hj, lower⟩
    have balance := affine_balance j n
    have strict := Nat.mul_lt_mul_of_pos_left (show shortOrbit j n+1 < n+1 by omega)
      (Nat.two_pow_pos j)
    exact ⟨j, hj, Nat.lt_of_mul_lt_mul_right (by omega :
      3^oddSteps j n * (n+1) < 2^j * (n+1))⟩

theorem first_crossing_is_first_drop {n k : Nat} (hn : 1 < n) (time : k ≤ 1538)
    (earlier : ∀ i, i < k → 2^i ≤ 3^oddSteps i n) (crossed : 3^oddSteps k n < 2^k) :
    (∀ i, i < k → n ≤ shortOrbit i n) ∧ shortOrbit k n < n := by
  have noEarly (i : Nat) (hi : i < k) : n ≤ shortOrbit i n := by
    apply Nat.le_of_not_gt
    intro drop
    obtain ⟨j, hj, hjc⟩ := (crossing_iff_descent_1538 hn (by omega : i ≤ 1538)).mpr
      ⟨i, Nat.le_refl _, drop⟩
    exact (Nat.not_lt_of_ge (earlier j (by omega))) hjc
  obtain ⟨j, hj, lower⟩ := descent_of_crossing_1538 hn time crossed
  have eqn : j = k := by
    by_cases early : j < k
    · exact False.elim ((Nat.not_lt_of_ge (noEarly j early)) lower)
    · omega
  exact ⟨noEarly, eqn ▸ lower⟩

/-- The first pair beyond this horizon already defeats the margin with this
fixed floor. The inequalities here are about coefficients only. -/
theorem margin_fails_at_1539 :
    (3:Nat)^971 < 2^1539 ∧ 2^1539 * 131072^971 ≤ (3*131072+1)^971 := by
  decide +kernel

end Collatz.Descent
