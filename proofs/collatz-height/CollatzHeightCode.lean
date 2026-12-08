import CollatzMarked

/-!
# Recovering a Collatz seed from the heights of unordered triples

The observation at n is one bit: does the projective height of the vector
of differences of n, T(n), T²(n), in multiplicative notation, equal 3 or 5?
For three distinct points, sorting them as a < b < c gives the same height
(c−a)/gcd(b−a,c−b). At the positive two-cycle the height is 1.

The only distinct positive seeds with identical bit streams are {1,2}
and {3·2^k, 10·2^k}. Their full height streams coincide as well. For
seeds below 2^s the first 17s+10 bits suffice, and powers of two show
that a uniform bound must grow at least linearly with s.

The unchanged/changed parity bit is the complement of the discrete
derivative studied by Maria Monks in *Endomorphisms of the shift dynamical
system, discrete derivatives, and applications* (2009).
https://www.mathematicalgemstones.com/maria/papers/EndomorphismsR.pdf
The height gives the unchanged-parity bit with precisely two overrides,
at 6 and 10. The proofs below trace their preimages on the positive integers.
-/

namespace Collatz.HeightCode

open Marked

def height (n : Nat) : Nat := differenceHeightFactor (crossRatio n)

def bit (n : Nat) : Bool := decide (height n = 3 ∨ height n = 5)

/-- Compute the projective height from integer differences before reducing
their common factor. This also covers a repeated third point. -/
theorem height_of_differences {a b : Int} {t : Rat} (hb : b ≠ 0) (ht : Rat.divInt a b = t) :
    differenceHeightFactor t =
      max a.natAbs (max b.natAbs (b-a).natAbs) / Nat.gcd a.natAbs b.natAbs := by
  obtain ⟨m, hm, ha, hd⟩ := Rat.divInt_num_den hb (show Rat.divInt a b =
      ⟨t.num, t.den, t.den_nz, t.reduced⟩ from ht)
  have diff : b-a = ((t.den : Int) - t.num) * m := by rw [ha, hd, Int.sub_mul]
  have primitive : t.num.natAbs.gcd t.den = 1 := t.reduced
  rw [diff, ha, hd]
  simp only [Int.natAbs_mul, Int.natAbs_natCast, Nat.gcd_mul_right, primitive,
    Nat.one_mul, Nat.mul_max_mul_right, Nat.mul_div_cancel _ (Int.natAbs_pos.mpr hm)]
  rfl

private theorem height_ee (k : Nat) (hk : 0 < k) : height (4*k) = 3 := by
  have y : shortcut (4*k) = 2*k := by unfold shortcut; split <;> omega
  have z : shortcut (2*k) = k := by unfold shortcut; split <;> omega
  have eqn : crossRatio (4*k) = Rat.divInt 3 2 := by
    rw [crossRatio, increment, y, z]
    apply (Rat.divInt_eq_divInt_iff (by omega) (by decide)).mpr
    omega
  rw [height, eqn]; decide

private theorem height_oo (k : Nat) : height (4*k+3) = 5 := by
  have y : shortcut (4*k+3) = 6*k+5 := by unfold shortcut; split <;> omega
  have z : shortcut (6*k+5) = 9*k+8 := by unfold shortcut; split <;> omega
  have eqn : crossRatio (4*k+3) = Rat.divInt 5 2 := by
    rw [crossRatio, increment, y, z]
    apply (Rat.divInt_eq_divInt_iff (by omega) (by decide)).mpr
    omega
  rw [height, eqn]; decide

private theorem height_eo (k : Nat) : height (4*k+2) = 2*k+1 := by
  rw [height, crossRatio_even_odd]
  change max (k : Int).natAbs (max (2*k+1) (((2*k+1 : Nat) : Int) - (k : Int)).natAbs) = _
  omega

theorem height_formula (n : Nat) (hn : 0 < n) :
    height n = if n % 4 = 0 then 3 else if n % 4 = 1 then 3 * (n/4) + 1
      else if n % 4 = 2 then n/2 else 5 := by
  split
  · exact (show n = 4*(n/4) by omega) ▸ height_ee (n/4) (by omega)
  split
  · calc height n = height (4*(n/4)+1) := congrArg height (by omega)
         _ = _ := difference_height_odd_even _
  split
  · calc height n = height (4*(n/4)+2) := congrArg height (by omega)
         _ = 2*(n/4)+1 := height_eo _
         _ = _ := by omega
  · calc height n = height (4*(n/4)+3) := congrArg height (by omega)
         _ = _ := height_oo _

theorem bit_true (n : Nat) (hn : 0 < n) :
    bit n = true ↔ n % 4 = 0 ∨ n % 4 = 3 ∨ n = 6 ∨ n = 10 := by
  simp only [bit, decide_eq_true_eq, height_formula n hn]
  split <;> (try split) <;> (try split) <;> omega

theorem bit_transition (n : Nat) (hn : 0 < n) :
    bit n = true ↔ n % 2 = shortcut n % 2 ∨ n = 6 ∨ n = 10 := by
  rw [bit_true n hn]
  unfold shortcut; split <;> omega

private theorem bit_agreement {x y : Nat} (hx : 0 < x) (hy : 0 < y) (h : bit x = bit y) :
    (x % 4 = 0 ∨ x % 4 = 3 ∨ x = 6 ∨ x = 10) ↔
    (y % 4 = 0 ∨ y % 4 = 3 ∨ y = 6 ∨ y = 10) := by
  rw [← bit_true _ hx, h, bit_true _ hy]

/-- An unordered pair, allowing either order of its two displayed entries. -/
def PairIs (x y a b : Nat) : Prop := x = a ∧ y = b ∨ x = b ∧ y = a

/-- The diagonal, the positive two-cycle, and the two rays that merge at 5. -/
def SameClass (x y : Nat) : Prop :=
  x = y ∨ PairIs x y 1 2 ∨ ∃ k : Nat, PairIs x y (3 * 2^k) (10 * 2^k)

private theorem class_symm {x y : Nat} (h : SameClass x y) : SameClass y x := by
  rcases h with eqn | pair | ⟨k, pair⟩
  · exact Or.inl eqn.symm
  · exact Or.inr (Or.inl (by unfold PairIs at *; omega))
  · exact Or.inr (Or.inr ⟨k, by unfold PairIs at *; omega⟩)

private theorem scaled_even_height (k : Nat) : height (6 * 2^k) = 3 := by
  cases k with
  | zero => decide +kernel
  | succ k =>
    rw [Nat.pow_succ, show 6*(2^k*2) = 4*(3*2^k) by omega]
    exact height_ee _ (Nat.mul_pos (by decide) (Nat.two_pow_pos _))

private theorem scaled_even_bit (k : Nat) : bit (6 * 2^k) = true := by
  simp [bit, scaled_even_height]

private theorem back_scaled {x y : Nat} (k : Nat) (hx : 0 < x) (hy : 0 < y)
    (hb : bit x = bit y) (sx : shortcut x = 3 * 2^k) (sy : shortcut y = 10 * 2^k) :
    SameClass x y := by
  have xx : x = 6 * 2^k := by unfold shortcut at sx; split at sx <;> omega
  have byes : bit y = true := hb ▸ (xx ▸ scaled_even_bit k)
  have rule := (bit_true y hy).mp byes
  have yy : y = 20 * 2^k := by unfold shortcut at sy; split at sy <;> omega
  exact Or.inr (Or.inr ⟨k+1, Or.inl (by rw [Nat.pow_succ]; constructor <;> omega)⟩)

/-- Pulling back equal observations through T creates only the indicated pairs. -/
private theorem class_back {x y : Nat} (hx : 0 < x) (hy : 0 < y) (hb : bit x = bit y)
    (hc : SameClass (shortcut x) (shortcut y)) : SameClass x y := by
  have code := bit_agreement hx hy hb
  rcases hc with eqn | small | ⟨k, pair⟩
  · have possible : x = y ∨ PairIs x y 3 10 := by
      unfold PairIs
      unfold shortcut at eqn; split at eqn <;> split at eqn <;> omega
    exact possible.elim Or.inl fun h => Or.inr (Or.inr ⟨0, h⟩)
  · apply Or.inr; apply Or.inl
    unfold PairIs at *
    unfold shortcut at small; split at small <;> split at small <;> omega
  · rcases pair with ⟨sx, sy⟩ | ⟨sx, sy⟩
    · exact back_scaled k hx hy hb sx sy
    · exact class_symm (back_scaled k hy hx hb.symm sy sx)

private theorem scaled_step (k : Nat) :
    bit (3 * 2^k) = bit (10 * 2^k) ∧
    SameClass (shortcut (3 * 2^k)) (shortcut (10 * 2^k)) := by
  cases k with
  | zero => exact ⟨by decide +kernel, Or.inl (by decide)⟩
  | succ k =>
    rw [Nat.pow_succ]
    have left : 3 * (2^k * 2) = 6 * 2^k := by omega
    have right : 10 * (2^k * 2) = 20 * 2^k := by omega
    rw [left, right, scaled_even_bit]
    constructor
    · symm
      apply (bit_true _ (Nat.mul_pos (by decide) (Nat.two_pow_pos _))).mpr
      omega
    · refine Or.inr (Or.inr ⟨k, Or.inl ?_⟩)
      constructor <;> unfold shortcut <;> split <;> omega

private theorem class_forward {x y : Nat} (h : SameClass x y) :
    bit x = bit y ∧ SameClass (shortcut x) (shortcut y) := by
  rcases h with rfl | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨k, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact ⟨rfl, Or.inl rfl⟩
  · exact ⟨by decide +kernel, Or.inr (Or.inl (Or.inr ⟨rfl, rfl⟩))⟩
  · exact ⟨by decide +kernel, Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩))⟩
  · exact scaled_step k
  · exact ⟨(scaled_step k).1.symm, class_symm (scaled_step k).2⟩

/-- Equality of the first L observations, including time zero when L is positive. -/
def Match (L x y : Nat) : Prop :=
  ∀ i, i < L → bit (shortOrbit i x) = bit (shortOrbit i y)

private theorem advance (a b n : Nat) : shortOrbit (a+b) n = shortOrbit b (shortOrbit a n) := by
  induction a generalizing n with
  | zero => simp [shortOrbit]
  | succ a ih => rw [Nat.succ_add]; exact ih (shortcut n)

private theorem advance_one (j n : Nat) : shortOrbit (j+1) n = shortcut (shortOrbit j n) :=
  advance j 1 n

private theorem pos {n : Nat} (hn : 0 < n) : 0 < shortcut n := by
  unfold shortcut; split <;> omega

private theorem orbit_pos' (j n : Nat) (hn : 0 < n) : 0 < shortOrbit j n := by
  obtain ⟨t, ht⟩ := shortOrbit_is_orbit j n
  exact ht ▸ orbit_pos t n hn

private theorem match_after {L x y : Nat} (h : Match L x y) (j r : Nat) (hj : j+r ≤ L) :
    Match r (shortOrbit j x) (shortOrbit j y) := by
  intro i hi
  rw [← advance, ← advance]
  exact h _ (by omega)

private theorem back_many {x y : Nat} (j : Nat) (hx : 0 < x) (hy : 0 < y) (h : Match j x y)
    (c : SameClass (shortOrbit j x) (shortOrbit j y)) : SameClass x y := by
  induction j generalizing x y with
  | zero => exact c
  | succ j ih =>
    apply class_back hx hy (h 0 (by omega))
    exact ih (pos hx) (pos hy) (fun i hi => h (i+1) (by omega)) c

private theorem match_of_class {x y : Nat} (c : SameClass x y) (i : Nat) :
    bit (shortOrbit i x) = bit (shortOrbit i y) := by
  induction i generalizing x y with
  | zero => exact (class_forward c).1
  | succ i ih => exact ih (class_forward c).2

private theorem prefix_of_parities (L x y : Nat)
    (h : ∀ i, i < L → shortOrbit i x % 2 = shortOrbit i y % 2) :
    parityPrefix L x = parityPrefix L y := by
  induction L generalizing x y with
  | zero => rfl
  | succ L ih =>
    have head : x % 2 = y % 2 := h 0 (by omega)
    change x % 2 :: parityPrefix L (shortcut x) = y % 2 :: parityPrefix L (shortcut y)
    rw [head, ih _ _ fun i hi => h (i+1) (by omega)]

private theorem eq_of_initial_parities {s x y : Nat} (hx : x < 2^s) (hy : y < 2^s)
    (h : ∀ i, i < s → shortOrbit i x % 2 = shortOrbit i y % 2) : x = y := by
  have pre := prefix_of_parities s x y h
  rcases Nat.lt_trichotomy x y with lt | eqn | gt
  · have := matched_parities_gap lt pre; omega
  · exact eqn
  · have := matched_parities_gap gt pre.symm; omega

/-- When two binary parity streams make the same changes, they stay in
the same relative phase until the end of the observed window. -/
private theorem phase {L x y : Nat}
    (steps : ∀ j, j < L →
      (shortOrbit j x % 2 = shortcut (shortOrbit j x) % 2 ↔
       shortOrbit j y % 2 = shortcut (shortOrbit j y) % 2)) (j : Nat) (hj : j ≤ L) :
    (shortOrbit j x % 2 = shortOrbit j y % 2 ↔ x % 2 = y % 2) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have prev := ih (by omega)
    have step := steps j (by omega)
    rw [advance_one, advance_one]
    omega

private theorem small_stays {n : Nat} (hn : n ≤ 2) (j : Nat) : shortOrbit j n ≤ 2 := by
  induction j generalizing n with
  | zero => exact hn
  | succ j ih => apply ih; unfold shortcut; split <;> omega

private theorem small_bit {n : Nat} (hn : n ≤ 2) : bit n = false := by
  have cases : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases cases with rfl | rfl | rfl <;> decide +kernel

private theorem zero_flips {n : Nat} (hn : 0 < n) (h : bit n = false) :
    ¬ n % 2 = shortcut n % 2 := by
  intro same
  have yes := (bit_transition n hn).mpr (Or.inl same)
  rw [h] at yes; contradiction

/-- A long string of zeros forces alternation. A positive seed smaller
than its parity modulus must then be one of the two cycle points. -/
theorem zero_window {s n : Nat} (hn : 0 < n) (bound : n < 2^s)
    (zeros : ∀ j, j < s → bit (shortOrbit j n) = false) : n ≤ 2 := by
  by_cases small : n ≤ 2
  · exact small
  let c := if n % 2 = 0 then 2 else 1
  have hc : 0 < c ∧ c ≤ 2 ∧ c % 2 = n % 2 := by dsimp [c]; split <;> omega
  have steps (j : Nat) (hj : j < s) :
      (shortOrbit j n % 2 = shortcut (shortOrbit j n) % 2 ↔
       shortOrbit j c % 2 = shortcut (shortOrbit j c) % 2) := by
    simp only [zero_flips (orbit_pos' j n hn) (zeros j hj),
      zero_flips (orbit_pos' j c hc.1) (small_bit (small_stays hc.2.1 j))]
  have eqn : n = c := eq_of_initial_parities bound (by omega) fun j hj =>
    (phase steps j (by omega)).mpr hc.2.2.symm
  omega

theorem zero_tail_iff_hits_one {n : Nat} (hn : 0 < n) :
    (∃ j, ∀ i, bit (shortOrbit (j+i) n) = false) ↔ ∃ j, shortOrbit j n = 1 := by
  constructor
  · rintro ⟨j, tail⟩
    let a := shortOrbit j n
    have ha : 0 < a := orbit_pos' j n hn
    have small : a ≤ 2 := zero_window ha (Nat.lt_two_pow_self (n := a)) fun i _ => by
      change bit (shortOrbit i (shortOrbit j n)) = false
      rw [← advance]; exact tail i
    rcases (show a = 1 ∨ a = 2 by omega) with one | two
    · exact ⟨j, one⟩
    · exact ⟨j+1, by rw [advance_one]; change shortcut a = 1; rw [two]; decide⟩
  · rintro ⟨j, hit⟩
    refine ⟨j, fun i => ?_⟩
    rw [advance, hit]
    exact small_bit (small_stays (by decide : 1 ≤ 2) i)

private def exceptional (n : Nat) : Prop := n ≤ 2 ∨ n = 6 ∨ n = 10

private theorem after_exception {n i j : Nat} (h : exceptional (shortOrbit i n)) (hj : i+5 ≤ j) :
    shortOrbit j n ≤ 2 := by
  have five {a : Nat} (ha : exceptional a) : shortOrbit 5 a ≤ 2 := by
    rcases ha with small | rfl | rfl
    · exact small_stays small 5
    · decide
    · decide
  let r := j - (i+5)
  rw [show j = i + (5+r) by dsimp [r]; omega, advance, advance]
  exact small_stays (five h) r

private theorem bounded_size (n j : Nat) : shortOrbit j n ≤ 2^j * n := by
  induction j generalizing n with
  | zero => simp [shortOrbit]
  | succ j ih =>
    have step : shortcut n ≤ 2*n := by unfold shortcut; split <;> omega
    calc shortOrbit (j+1) n ≤ 2^j * shortcut n := ih _
         _ ≤ 2^j * (2*n) := Nat.mul_le_mul_left _ step
         _ = _ := by rw [Nat.pow_succ, Nat.mul_assoc]

private theorem even_odd_contract (e o : Nat) (he : e % 2 = 0) (ho : o % 2 ≠ 0) (h₃ : 3 ≤ o) :
    6 * (shortcut e * shortcut o) ≤ 5 * (e*o) := by
  have E : 2 * shortcut e = e := by rw [shortcut, if_pos he]; omega
  have O : 2 * shortcut o = 3*o + 1 := by rw [shortcut, if_neg ho]; omega
  calc 6 * (shortcut e * shortcut o) = shortcut e * (6 * shortcut o) := by ac_rfl
       _ ≤ shortcut e * (10 * o) := Nat.mul_le_mul_left _ (by omega)
       _ = 5 * ((2 * shortcut e) * o) := by rw [show 10 = 5*2 by decide]; ac_rfl
       _ = _ := by rw [E]

/-- Four steps in opposite phases, with the odd inputs at least three,
halve an upper bound for the product because 2·5⁴ < 6⁴. -/
private theorem four_step_contraction (P : Nat → Nat) (k : Nat)
    (shrink : ∀ j, j < 4*k → 6 * P (j+1) ≤ 5 * P j) : 2^k * P (4*k) ≤ P 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have a := shrink (4*k) (by omega)
    have b := shrink (4*k+1) (by omega)
    have c := shrink (4*k+2) (by omega)
    have d := shrink (4*k+3) (by omega)
    change 6*P (4*k+2) ≤ 5*P (4*k+1) at b
    change 6*P (4*k+3) ≤ 5*P (4*k+2) at c
    change 6*P (4*k+4) ≤ 5*P (4*k+3) at d
    have half : 2*P (4*(k+1)) ≤ P (4*k) := by rw [show 4*(k+1) = 4*k+4 by omega]; omega
    calc 2^(k+1) * P (4*(k+1)) = 2^k * (2 * P (4*(k+1))) := by rw [Nat.pow_succ, Nat.mul_assoc]
         _ ≤ 2^k * P (4*k) := Nat.mul_le_mul_left _ half
         _ ≤ P 0 := ih (fun j hj => shrink j (by omega))

private theorem regular_window {s x y : Nat} (hx : 0 < x) (hy : 0 < y)
    (bx : x < 2^s) (by' : y < 2^s) (bits : Match (8*s) x y)
    (regular : ∀ j, j < 8*s → ¬ exceptional (shortOrbit j x) ∧ ¬ exceptional (shortOrbit j y)) :
    x = y := by
  have transitions (j : Nat) (hj : j < 8*s) :
      (shortOrbit j x % 2 = shortcut (shortOrbit j x) % 2 ↔
       shortOrbit j y % 2 = shortcut (shortOrbit j y) % 2) := by
    have ⟨rx, ry⟩ := regular j hj
    unfold exceptional at rx ry
    have h (n : Nat) (hn : 0 < n) (r : ¬ (n ≤ 2 ∨ n = 6 ∨ n = 10)) :
        bit n = true ↔ n % 2 = shortcut n % 2 := by rw [bit_transition n hn]; omega
    rw [← h _ (orbit_pos' _ _ hx) rx, bits j hj, h _ (orbit_pos' _ _ hy) ry]
  by_cases same : x % 2 = y % 2
  · exact eq_of_initial_parities bx by' fun j hj => (phase transitions j (by omega)).mpr same
  · let P := fun j => shortOrbit j x * shortOrbit j y
    have shrink (j : Nat) (hj : j < 4*(2*s)) : 6 * P (j+1) ≤ 5 * P j := by
      have hj' : j < 8*s := by omega
      have opp : shortOrbit j x % 2 ≠ shortOrbit j y % 2 :=
        fun eqn => same ((phase transitions j (by omega)).mp eqn)
      have ⟨rx, ry⟩ := regular j hj'
      unfold exceptional at rx ry
      dsimp only [P]
      rw [advance_one, advance_one]
      by_cases ex : shortOrbit j x % 2 = 0
      · exact even_odd_contract _ _ ex (by omega) (by omega)
      · rw [Nat.mul_comm (shortcut (shortOrbit j x)), Nat.mul_comm (shortOrbit j x)]
        exact even_odd_contract _ _ (by omega) ex (by omega)
    have nonzero : 0 < P (4*(2*s)) := Nat.mul_pos (orbit_pos' _ _ hx) (orbit_pos' _ _ hy)
    have large : 2^(2*s) ≤ x*y :=
      Nat.le_trans (Nat.le_mul_of_pos_right _ nonzero) (four_step_contraction P (2*s) shrink)
    rw [show 2*s = s+s by omega, Nat.pow_add] at large
    have small : x*y < 2^s * 2^s :=
      Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right bx hy) (Nat.mul_le_mul_left _ (Nat.le_of_lt by'))
    omega

private theorem small_pair {x y : Nat} (hx : 0 < x) (hy : 0 < y) (sx : x ≤ 2) (sy : y ≤ 2) :
    SameClass x y := by
  by_cases e : x = y
  · exact Or.inl e
  · exact Or.inr (Or.inl (by unfold PairIs; omega))

private theorem cycle_window {s x y : Nat} (hx : 0 < x) (hy : 0 < y)
    (by' : y < 2^s) (sx : x ≤ 2) (bits : Match s x y) : SameClass x y := by
  apply small_pair hx hy sx
  apply zero_window hy by'
  intro j hj
  rw [← bits j hj]
  exact small_bit (small_stays sx j)

/-- A logarithmic observation bound. Every pair of positive seeds below 2^s
is distinguished by 17s+10 bits, except for the explicitly classified pairs. -/
theorem finite_reconstruction {s x y : Nat} (hx : 0 < x) (hy : 0 < y)
    (bx : x < 2^s) (by' : y < 2^s) : Match (17*s+10) x y ↔ SameClass x y := by
  constructor
  · intro bits
    by_cases hits : ∃ i, i < 8*s ∧ (exceptional (shortOrbit i x) ∨ exceptional (shortOrbit i y))
    · obtain ⟨i, hi, hit⟩ := hits
      let j := 8*s+5
      have early : i+5 ≤ j := by dsimp [j]; omega
      have bound {n : Nat} (hn : n < 2^s) : shortOrbit j n < 2^(j+s) := by
        rw [Nat.pow_add]
        exact Nat.lt_of_le_of_lt (bounded_size n j) (Nat.mul_lt_mul_of_pos_left hn (Nat.two_pow_pos j))
      have tail := match_after bits j (j+s) (by dsimp [j]; omega)
      apply back_many j hx hy (fun t ht => bits t (by dsimp [j] at ht; omega))
      rcases hit with left | right
      · exact cycle_window (orbit_pos' _ _ hx) (orbit_pos' _ _ hy) (bound by')
          (after_exception left early) tail
      · exact class_symm (cycle_window (orbit_pos' _ _ hy) (orbit_pos' _ _ hx) (bound bx)
          (after_exception right early) (fun t ht => (tail t ht).symm))
    · apply Or.inl
      apply regular_window hx hy bx by' (fun t ht => bits t (by omega))
      intro j hj
      exact ⟨fun bad => hits ⟨j, hj, Or.inl bad⟩, fun bad => hits ⟨j, hj, Or.inr bad⟩⟩
  · exact fun c i _ => match_of_class c i

theorem same_bit_stream_iff {x y : Nat} (hx : 0 < x) (hy : 0 < y) :
    (∀ i, bit (shortOrbit i x) = bit (shortOrbit i y)) ↔ SameClass x y := by
  constructor
  · intro bits
    have big := Nat.lt_two_pow_self (n := x+y)
    exact (finite_reconstruction (s := x+y) hx hy (by omega) (by omega)).mp (fun i _ => bits i)
  · exact match_of_class

private theorem height_of_class {x y : Nat} (c : SameClass x y) : height x = height y := by
  have scaled (k : Nat) : height (3*2^k) = height (10*2^k) := by
    cases k with
    | zero => decide +kernel
    | succ k =>
      rw [Nat.pow_succ, show 3*(2^k*2) = 6*2^k by omega, scaled_even_height,
        show 10*(2^k*2) = 4*(5*2^k) by omega, height_ee _ (Nat.mul_pos (by decide) (Nat.two_pow_pos _))]
  rcases c with rfl | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨k, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · rfl
  · decide +kernel
  · decide +kernel
  · exact scaled k
  · exact (scaled k).symm

/-- Keeping the full height at each time distinguishes exactly the same pairs. -/
theorem same_heights_iff {x y : Nat} (hx : 0 < x) (hy : 0 < y) :
    (∀ i, height (shortOrbit i x) = height (shortOrbit i y)) ↔ SameClass x y := by
  constructor
  · intro h
    exact (same_bit_stream_iff hx hy).mp fun i => by simp only [bit, h i]
  · intro c i
    induction i generalizing x y with
    | zero => exact height_of_class c
    | succ i ih => exact ih (pos hx) (pos hy) (class_forward c).2

private theorem orbit_power (i r : Nat) : shortOrbit i (2^(i+r)) = 2^r := by
  induction i with
  | zero => simp [shortOrbit]
  | succ i ih =>
    rw [Nat.succ_add, Nat.pow_succ', shortOrbit, show ∀ n, shortcut (2*n) = n by intro n; simp [shortcut]]
    exact ih

private theorem power_bit (k : Nat) : bit (2^(k+2)) = true := by
  apply (bit_true _ (Nat.two_pow_pos _)).mpr
  rw [Nat.pow_add]
  omega

/-- k+1 identical bits followed by opposite bits. Consequently no
constant-size window works, and the logarithmic order is necessary. -/
theorem powers_delay (k : Nat) :
    Match (k+1) (2^(k+2)) (2^(k+3)) ∧
    bit (shortOrbit (k+1) (2^(k+2))) ≠ bit (shortOrbit (k+1) (2^(k+3))) := by
  constructor
  · intro i hi
    rw [show k+2 = i+((k-i)+2) by omega, show k+3 = i+((k-i+1)+2) by omega,
      orbit_power, orbit_power, power_bit, power_bit]
  · rw [show k+2 = k+1+1 by omega, show k+3 = k+1+2 by omega, orbit_power, orbit_power]
    decide +kernel

end Collatz.HeightCode
