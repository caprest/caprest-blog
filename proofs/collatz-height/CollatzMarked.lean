import Collatz

/-!
# Four marked points from consecutive Collatz iterates

The December archive at https://alpo.ge/statements_only.tar.gz uses a
distinguished point and an unordered divisor in `SharpMordellConjecture.lean`
(`Arithmetic.SmoothCurve.Pair`, `Pair.IsGoodAt`, and `Pair.conductor`).
Here the distinguished point is infinity and the three finite points are
consecutive shortcut iterates. We compute their ordered cross-ratio,
the primes where it meets 0, 1 or infinity, and what its order retains.
All the results below are elementary statements about this particular model.
-/

namespace Collatz.Marked

def increment (n : Nat) : Int := (shortcut n : Int) - n

/-- The affine coordinate taking n to 0 and T(n) to 1, evaluated at T²(n).
It is also defined at the two-cycle, where its value is 0. -/
def crossRatio (n : Nat) : Rat :=
  Rat.divInt ((shortcut (shortcut n) : Int) - n) (increment n)

theorem distinct_marks (n : Nat) (hn : 2 < n) :
    n ≠ shortcut n ∧ n ≠ shortcut (shortcut n) ∧ shortcut n ≠ shortcut (shortcut n) := by
  unfold shortcut
  split <;> split <;> omega

private theorem increment_size (n : Nat) : (increment n).natAbs = (n + 1) / 2 := by
  unfold increment shortcut
  split <;> omega

private theorem increment_ne_zero {n : Nat} (hn : 0 < n) : increment n ≠ 0 := by
  have h := increment_size n
  intro eqn
  rw [eqn] at h
  omega

private theorem shortcut_pos {n : Nat} (hn : 0 < n) : 0 < shortcut n := by
  unfold shortcut
  split <;> omega

/-- Changing the order of the marks matters: λ−1 is the signed ratio of
two successive increments in the order in which the orbit visits them. -/
theorem crossRatio_sub_one (n : Nat) (hn : 0 < n) :
    crossRatio n - 1 = Rat.divInt (increment (shortcut n)) (increment n) := by
  change Rat.divInt _ _ - Rat.divInt 1 1 = _
  rw [Rat.divInt_sub_divInt _ _ (increment_ne_zero hn) (by decide)]
  simp only [Int.mul_one, Int.one_mul]
  congr 1
  unfold increment
  omega

/-- In reduced coordinates λ=a/b, the difference in step sizes is measured
by the boundary at 1 versus the boundary at infinity, with multiplicity. -/
theorem boundary_multiplicity_balance (n : Nat) (hn : 0 < n) :
    ((crossRatio n).num - ((crossRatio n).den : Int)).natAbs * ((n + 1) / 2) =
      (crossRatio n).den * ((shortcut n + 1) / 2) := by
  let t := crossRatio n
  have den : (t.den : Int) ≠ 0 := by exact_mod_cast t.den_nz
  have shift : Rat.divInt (t.num - (t.den : Int)) t.den = t - 1 := by
    calc
      _ = Rat.divInt t.num t.den - Rat.divInt 1 1 := by
        rw [Rat.divInt_sub_divInt _ _ den (by decide)]
        simp only [Int.mul_one, Int.one_mul]
      _ = _ := by rw [Rat.num_divInt_den]; rfl
  have eqn := (Rat.divInt_eq_divInt_iff den (increment_ne_zero hn)).mp
    (shift.trans (crossRatio_sub_one n hn))
  have magnitudes := congrArg Int.natAbs eqn
  simpa only [Int.natAbs_mul, Int.natAbs_natCast, increment_size, Nat.mul_comm, t] using magnitudes

private theorem abs_divInt (a b : Int) :
    (Rat.divInt a b).abs = (a.natAbs : Rat) / (b.natAbs : Rat) := by
  have pos (c d : Nat) : (Rat.divInt c d).abs = (c : Rat) / (d : Rat) := by
    rw [Rat.abs_of_nonneg (Rat.divInt_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)),
      Rat.divInt_eq_div]
    rfl
  rcases Int.eq_nat_or_neg a with ⟨c, rfl | rfl⟩ <;>
    rcases Int.eq_nat_or_neg b with ⟨d, rfl | rfl⟩ <;>
    simp only [Rat.divInt_neg', ← Rat.neg_divInt, Rat.abs_neg, Int.natAbs_neg,
      Int.natAbs_natCast, pos]

/-- The product uses overlapping ordered quadruples, one for each iterate. -/
def ratioProduct : Nat → Nat → Rat
  | 0, _ => 1
  | L + 1, n => (crossRatio n - 1).abs * ratioProduct L (shortcut n)

theorem product_balance (L n : Nat) (hn : 0 < n) :
    ratioProduct L n * (((n + 1) / 2 : Nat) : Rat) =
      (((shortOrbit L n + 1) / 2 : Nat) : Rat) := by
  induction L generalizing n with
  | zero => simp [ratioProduct, shortOrbit]
  | succ L ih =>
    have factor : (crossRatio n - 1).abs * (((n + 1) / 2 : Nat) : Rat) =
        (((shortcut n + 1) / 2 : Nat) : Rat) := by
      rw [crossRatio_sub_one n hn, abs_divInt, increment_size, increment_size]
      exact Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr (by omega)))
    calc
      ratioProduct (L + 1) n * (((n + 1) / 2 : Nat) : Rat) =
          ratioProduct L (shortcut n) * ((crossRatio n - 1).abs * (((n + 1) / 2 : Nat) : Rat)) := by
            rw [ratioProduct, Rat.mul_comm (crossRatio n - 1).abs (ratioProduct L (shortcut n)),
              Rat.mul_assoc]
      _ = _ := by rw [factor]; exact ih _ (shortcut_pos hn)

theorem product_lt_one_iff (L n : Nat) (hn : 0 < n) :
    ratioProduct L n < 1 ↔ (shortOrbit L n + 1) / 2 < (n + 1) / 2 := by
  rw [← Rat.mul_lt_mul_right (Rat.natCast_pos.mpr (show 0 < (n + 1) / 2 by omega)),
    product_balance L n hn, Rat.one_mul, Rat.natCast_lt_natCast]

private theorem short_reaches_one {n k : Nat} (hit : orbit k n = 1) :
    ∃ L, shortOrbit L n = 1 := by
  induction k generalizing n with
  | zero => exact ⟨0, hit⟩
  | succ k ih =>
    obtain ⟨L, hL⟩ := ih (n := step n) hit
    by_cases he : n % 2 = 0
    · have eqn : step n = shortcut n := by simp [step, shortcut, he]
      exact ⟨L + 1, by change shortOrbit L (shortcut n) = 1; simpa only [eqn] using hL⟩
    · have hs : step n = 3 * n + 1 := by simp [step, he]
      have next : shortcut (step n) = shortcut n := by
        simp [shortcut, hs, he, show (3 * n + 1) % 2 = 0 by omega]
      cases L with
      | zero => change step n = 1 at hL; omega
      | succ L =>
        change shortOrbit L (shortcut (step n)) = 1 at hL
        exact ⟨L + 1, by change shortOrbit L (shortcut n) = 1; simpa only [next] using hL⟩

/-- Reaching 1 for every positive seed is equivalent to eventual
contraction of the ordered product for every seed above the 1,2 cycle. -/
theorem conjecture_iff_product_contracts :
    Conjecture ↔ ∀ n : Nat, 2 < n → ∃ L, ratioProduct L n < 1 := by
  constructor
  · intro conjecture n hn
    obtain ⟨k, hk⟩ := conjecture n (by omega)
    obtain ⟨L, hL⟩ := short_reaches_one hk
    refine ⟨L, (product_lt_one_iff L n (by omega)).mpr ?_⟩
    rw [hL]; omega
  · intro contracts
    apply conjecture_iff_descent.mpr
    intro n hn
    by_cases two : n = 2
    · subst n; exact ⟨1, by decide⟩
    obtain ⟨L, hL⟩ := contracts n (by omega)
    have shrink := (product_lt_one_iff L n (by omega)).mp hL
    obtain ⟨t, ht⟩ := shortOrbit_is_orbit L n
    exact ⟨t, by rw [ht]; omega⟩

/-- The reduced positive parameter k/(2k+1) at an even-to-odd switch. -/
def switchParameter (k : Nat) : Rat :=
  ⟨(k : Int), 2 * k + 1, by omega, by simp [Nat.Coprime]⟩

private theorem parameter_fraction (k : Nat) :
    switchParameter k = Rat.divInt k ((2 * k + 1 : Nat) : Int) :=
  Rat.mk_eq_divInt

theorem crossRatio_even_odd (k : Nat) :
    crossRatio (4 * k + 2) = switchParameter k := by
  have first : shortcut (4 * k + 2) = 2 * k + 1 := by unfold shortcut; split <;> omega
  have second : shortcut (2 * k + 1) = 3 * k + 2 := by unfold shortcut; split <;> omega
  rw [parameter_fraction, crossRatio, increment, first, second]
  have num : ((3 * k + 2 : Nat) : Int) - (4 * k + 2 : Nat) = -(k : Int) := by omega
  have den : ((2 * k + 1 : Nat) : Int) - (4 * k + 2 : Nat) = -((2 * k + 1 : Nat) : Int) := by omega
  rw [num, den, Rat.neg_divInt_neg]

theorem crossRatio_odd_even (k : Nat) :
    crossRatio (4 * k + 1) = -switchParameter k := by
  have first : shortcut (4 * k + 1) = 6 * k + 2 := by unfold shortcut; split <;> omega
  have second : shortcut (6 * k + 2) = 3 * k + 1 := by unfold shortcut; split <;> omega
  rw [parameter_fraction, Rat.neg_divInt, crossRatio, increment, first, second]
  congr 1 <;> omega

/-- For a prime p and λ outside {0,1}, this is collision with 0, ∞, or 1
on the normalized four-point line. Rat uses a reduced numerator/denominator. -/
def boundaryAt (p : Nat) (t : Rat) : Prop :=
  p ∣ t.num.natAbs ∨ p ∣ t.den ∨ p ∣ ((t.den : Int) - t.num).natAbs

/-- Over ℚ, exponentiating MilnorWood.diffHeight of (0,1,λ) amounts
to taking this maximum. Clearing λ's reduced denominator gives the
pairwise differences ±a, ±b and ±(b−a), whose common gcd is 1. -/
def differenceHeightFactor (t : Rat) : Nat :=
  max t.num.natAbs (max t.den ((t.den : Int) - t.num).natAbs)

/-- The three gaps in the normalized coordinates always form an abc triple
up to order when the points are distinct. The equalities also cover collisions. -/
theorem gap_triple (t : Rat) :
    let a := t.num.natAbs
    let b := t.den
    let c := ((t.den : Int) - t.num).natAbs
    (a + b = c ∨ a + c = b ∨ b + c = a) ∧
    Nat.Coprime a b ∧ Nat.Coprime c b ∧ Nat.Coprime c a := by
  have cop : Int.gcd t.num (t.den : Int) = 1 := by
    simpa only [Int.gcd, Int.natAbs_natCast] using t.reduced
  have cb : Int.gcd ((t.den : Int) - t.num) (t.den : Int) = 1 := by
    rw [show (t.den : Int) - t.num = -(t.num - t.den) by omega, Int.neg_gcd,
      Int.gcd_sub_self_left, cop]
  have ca : Int.gcd ((t.den : Int) - t.num) t.num = 1 := by
    rw [Int.gcd_sub_self_left, Int.gcd_comm, cop]
  refine ⟨by omega, t.reduced, ?_, ?_⟩
  · simpa only [Int.gcd, Int.natAbs_natCast] using cb
  · exact ca

theorem difference_height_odd_even (k : Nat) :
    differenceHeightFactor (crossRatio (4 * k + 1)) = 3 * k + 1 := by
  rw [crossRatio_odd_even]
  change max (-(k : Int)).natAbs (max (2 * k + 1)
    (((2 * k + 1 : Nat) : Int) - -(k : Int)).natAbs) = _
  omega

theorem boundary_odd_even (p k : Nat) :
    boundaryAt p (crossRatio (4 * k + 1)) ↔ p ∣ k ∨ p ∣ 2 * k + 1 ∨ p ∣ 3 * k + 1 := by
  rw [crossRatio_odd_even]
  change (p ∣ (-(k : Int)).natAbs ∨ p ∣ 2 * k + 1 ∨
    p ∣ (((2 * k + 1 : Nat) : Int) - -(k : Int)).natAbs) ↔ _
  rw [show ((2 * k + 1 : Nat) : Int) - -(k : Int) = ((3 * k + 1 : Nat) : Int) by omega]
  simp only [Int.natAbs_neg, Int.natAbs_natCast]

/-- Every prime can be a bad prime in the same two-step parity class. -/
theorem prescribed_collision (p : Nat) (hp : 1 < p) :
    2 < 4 * p + 1 ∧ boundaryAt p (crossRatio (4 * p + 1)) :=
  ⟨by omega, (boundary_odd_even p p).mpr (Or.inl (Nat.dvd_refl p))⟩

def finiteMarks (n : Nat) : List Int := [n, shortcut n, shortcut (shortcut n)]

/-- The integral affine involution x ↦ 13−x fixes infinity. On these two
orbits it exchanges the last two marks, reversing the contraction test. -/
theorem same_unordered_marks_opposite_contraction :
    (∀ x : Int, x ∈ finiteMarks 3 ↔ 13 - x ∈ finiteMarks 10) ∧
    crossRatio 3 = Rat.divInt 5 2 ∧ crossRatio 10 = Rat.divInt 2 5 ∧
    1 < ratioProduct 1 3 ∧ ratioProduct 1 10 < 1 := by
  constructor
  · intro x
    change x ∈ ([3, 5, 8] : List Int) ↔ 13 - x ∈ ([10, 5, 8] : List Int)
    simp; omega
  · decide +kernel

/-- For prime p the common bad-prime set is precisely {2,3,5}. -/
theorem example_boundary (p : Nat) :
    (boundaryAt p (crossRatio 3) ↔ p ∣ 2 ∨ p ∣ 3 ∨ p ∣ 5) ∧
    (boundaryAt p (crossRatio 10) ↔ p ∣ 2 ∨ p ∣ 3 ∨ p ∣ 5) := by
  change ((p ∣ 5 ∨ p ∣ 2 ∨ p ∣ 3) ↔ _) ∧ ((p ∣ 2 ∨ p ∣ 5 ∨ p ∣ 3) ↔ _)
  grind only

example : differenceHeightFactor (crossRatio 3) = 5 ∧
    differenceHeightFactor (crossRatio 10) = 5 := by decide +kernel

end Collatz.Marked
