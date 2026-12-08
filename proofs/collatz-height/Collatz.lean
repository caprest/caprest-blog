import Std

/-!
# コラッツ予想と32で割った余り

奇数を3倍して1を足す操作と、偶数を半分にする操作をそれぞれ1手と数える。
32で割った余りによって、8手以内に初期値を下回る数を分類する。
さらに、予想を「余り31のすべての数が1に到達する」という命題に帰着し、
この列で初めて初期値を下回るまでの手数がいくらでも長くなる例を構成する。

末尾では、偶奇の列が一致するたびに初期値の差に2の因子が一つ増えることを使う。
ABC予想を仮定する評価のために、途中で一度だけ偶数を通る列の方程式も導く。
検証コマンドは `lean +leanprover/lean4:v4.33.1 Collatz.lean`。
-/

namespace Collatz

def step (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

def orbit : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => orbit k (step n)

def ReachesOne (n : Nat) : Prop := ∃ k, orbit k n = 1
def Descends (n : Nat) : Prop := ∃ k, orbit k n < n
def Conjecture : Prop := ∀ n, 0 < n → ReachesOne n

theorem orbit_add (a b n : Nat) : orbit (a + b) n = orbit b (orbit a n) := by
  induction a generalizing n with
  | zero => simp [orbit]
  | succ a ih => rw [Nat.succ_add, orbit, orbit, ih]

theorem orbit_pos (k n : Nat) (hn : 0 < n) : 0 < orbit k n := by
  induction k generalizing n with
  | zero => exact hn
  | succ k ih =>
    apply ih
    unfold step
    split <;> omega

/-- A smaller iterate suffices by strong induction on the starting value. -/
theorem conjecture_iff_descent : Conjecture ↔ ∀ n, 1 < n → Descends n := by
  constructor
  · intro h n hn
    obtain ⟨k, hk⟩ := h n (by omega)
    exact ⟨k, hk ▸ hn⟩
  · intro h n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      by_cases hOne : n = 1
      · exact ⟨0, hOne⟩
      · obtain ⟨a, ha⟩ := h n (by omega)
        obtain ⟨b, hb⟩ := ih (orbit a n) ha (orbit_pos a n hn)
        exact ⟨a + b, by rw [orbit_add, hb]⟩

private theorem step_double (q : Nat) : step (2 * q) = q := by
  unfold step
  simp

/-! ## Descent in 28 of the 32 residue classes -/

def Remaining (n : Nat) : Prop :=
  n % 32 = 7 ∨ n % 32 = 15 ∨ n % 32 = 27 ∨ n % 32 = 31

/-- With an even coefficient of q, the constant term determines parity. -/
private theorem step_affine (a q b : Nat) (ha : a % 2 = 0) :
    step (a * q + b) =
      if b % 2 = 0 then a / 2 * q + b / 2 else (3 * a) * q + (3 * b + 1) := by
  obtain ⟨c, rfl⟩ : ∃ c, a = 2 * c := ⟨a / 2, by omega⟩
  simp only [step, Nat.mul_assoc, Nat.mul_add_mod, Nat.mul_add_div (by decide : 0 < 2)]
  split <;> grind

private theorem orbit_1_mod_4 (q : Nat) : orbit 3 (4 * q + 1) = 3 * q + 1 := by
  simp (disch := decide) [orbit, step_affine]

private theorem orbit_3_mod_16 (q : Nat) : orbit 6 (16 * q + 3) = 9 * q + 2 := by
  simp (disch := decide) [orbit, step_affine]

private theorem orbit_11_mod_32 (q : Nat) : orbit 8 (32 * q + 11) = 27 * q + 10 := by
  simp (disch := decide) [orbit, step_affine]

private theorem orbit_23_mod_32 (q : Nat) : orbit 8 (32 * q + 23) = 27 * q + 20 := by
  simp (disch := decide) [orbit, step_affine]

theorem descent_outside_remaining (n : Nat) (hn : 1 < n) (hr : ¬ Remaining n) :
    ∃ k, k ≤ 8 ∧ orbit k n < n := by
  by_cases he : n % 2 = 0
  · exact ⟨1, by decide, by simp [orbit, step, he]; omega⟩
  by_cases h1 : n % 4 = 1
  · obtain ⟨q, rfl⟩ : ∃ q, n = 4 * q + 1 := ⟨n / 4, by omega⟩
    exact ⟨3, by decide, by rw [orbit_1_mod_4]; omega⟩
  by_cases h3 : n % 16 = 3
  · obtain ⟨q, rfl⟩ : ∃ q, n = 16 * q + 3 := ⟨n / 16, by omega⟩
    exact ⟨6, by decide, by rw [orbit_3_mod_16]; omega⟩
  unfold Remaining at hr
  have residues : n % 32 = 11 ∨ n % 32 = 23 := by omega
  rcases residues with h | h
  · obtain ⟨q, rfl⟩ : ∃ q, n = 32 * q + 11 := ⟨n / 32, by omega⟩
    exact ⟨8, by decide, by rw [orbit_11_mod_32]; omega⟩
  · obtain ⟨q, rfl⟩ : ∃ q, n = 32 * q + 23 := ⟨n / 32, by omega⟩
    exact ⟨8, by decide, by rw [orbit_23_mod_32]; omega⟩

/-- The four remaining classes also give the converse for this eight-step bound. -/
theorem eight_step_descent_iff (n : Nat) (hn : 1 < n) :
    (∃ k, k ≤ 8 ∧ orbit k n < n) ↔ ¬ Remaining n := by
  constructor
  · rintro ⟨k, hk, hdrop⟩ hr
    obtain ⟨q, hq⟩ : ∃ q,
        n = 32 * q + 7 ∨ n = 32 * q + 15 ∨ n = 32 * q + 27 ∨ n = 32 * q + 31 :=
      ⟨n / 32, by unfold Remaining at hr; omega⟩
    have ht : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
    rcases hq with rfl | rfl | rfl | rfl <;>
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) [orbit, step_affine] at hdrop <;> omega
  · exact descent_outside_remaining n hn

theorem conjecture_iff_remaining :
    Conjecture ↔ ∀ n, 1 < n → Remaining n → Descends n := by
  rw [conjecture_iff_descent]
  constructor
  · intro h n hn _
    exact h n hn
  · intro h n hn
    by_cases hr : Remaining n
    · exact h n hn hr
    · obtain ⟨k, _, hk⟩ := descent_outside_remaining n hn hr
      exact ⟨k, hk⟩

/-! ## Convergent orbits with arbitrarily late first descent -/

private theorem step_odd_pred (b : Nat) (hb : 0 < b) :
    step (2 * b - 1) = 2 * (3 * b - 1) := by
  unfold step
  split <;> omega

/-- Each odd step and its halving turn 2b − 1 into 3b − 1. -/
theorem odd_block (k a : Nat) (ha : 0 < a) :
    orbit (2 * k) (2 ^ k * a - 1) = 3 ^ k * a - 1 ∧
    ∀ t, t ≤ 2 * k → 2 ^ k * a - 1 ≤ orbit t (2 ^ k * a - 1) := by
  induction k generalizing a with
  | zero => simp [orbit]; omega
  | succ k ih =>
    let b := 2 ^ k * a
    have hb : 0 < b := Nat.mul_pos (Nat.two_pow_pos k) ha
    have start : 2 ^ (k + 1) * a - 1 = 2 * b - 1 := by
      dsimp [b]
      rw [Nat.pow_succ', Nat.mul_assoc]
    have resume : 2 ^ k * (3 * a) - 1 = 3 * b - 1 := by
      dsimp [b]
      ac_rfl
    have tail := ih (3 * a) (by omega)
    rw [resume] at tail
    rw [start, Nat.pow_succ, Nat.mul_assoc, Nat.mul_succ]
    constructor
    · simpa only [orbit, step_odd_pred b hb, step_double] using tail.1
    · intro t ht
      cases t with
      | zero => exact Nat.le_refl _
      | succ t =>
        cases t with
        | zero => simp only [orbit, step_odd_pred b hb]; omega
        | succ t =>
          simp only [orbit, step_odd_pred b hb, step_double]
          exact Nat.le_trans (by omega : 2 * b - 1 ≤ 3 * b - 1) (tail.2 t (by omega))

private theorem halve_multiple (m n : Nat) : orbit m (2 ^ m * n) = n := by
  induction m with
  | zero => simp [orbit]
  | succ m ih => rw [Nat.pow_succ', Nat.mul_assoc, orbit, step_double, ih]

private theorem halve_power (m : Nat) : orbit m (2 ^ m) = 1 := by
  simpa using halve_multiple m 1

/-- Factoring x³ + 1 lifts divisibility by one more power of three. -/
private theorem lift_cube {d x : Nat} (hd : d ∣ x + 1) (h3 : 3 ∣ x + 1) :
    d * 3 ∣ x ^ 3 + 1 := by
  obtain ⟨q, hq⟩ := hd
  obtain ⟨t, ht⟩ := h3
  cases t with
  | zero => omega
  | succ t =>
    have hx : x = 3 * t + 2 := by omega
    refine ⟨q * (3 * t * t + 3 * t + 1), ?_⟩
    calc
      x ^ 3 + 1 = (x + 1) * (3 * (3 * t * t + 3 * t + 1)) := by rw [hx]; grind
      _ = d * 3 * (q * (3 * t * t + 3 * t + 1)) := by rw [hq]; ac_rfl

theorem power_divisibility (k : Nat) : 3 ^ (k + 1) ∣ 2 ^ (3 ^ k) + 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h3 : 3 ∣ 3 ^ (k + 1) := ⟨3 ^ k, Nat.pow_succ'⟩
    calc
      3 ^ (k + 1 + 1) = 3 ^ (k + 1) * 3 := Nat.pow_succ _ _
      _ ∣ (2 ^ (3 ^ k)) ^ 3 + 1 := lift_cube ih (Nat.dvd_trans h3 ih)
      _ = 2 ^ (3 ^ (k + 1)) + 1 := by rw [Nat.pow_succ 3 k, Nat.pow_mul]

/-- Choose the odd block so that its last value is an exact power of two. -/
def familyStart (k : Nat) : Nat :=
  2 ^ (k + 1) * ((2 ^ (3 ^ k) + 1) / 3 ^ (k + 1)) - 1

private theorem family_factors (k : Nat) :
    ∃ q, 0 < q ∧ familyStart k = 2 ^ (k + 1) * q - 1 ∧
      2 ^ (3 ^ k) + 1 = 3 ^ (k + 1) * q := by
  obtain ⟨q, hq⟩ := power_divisibility k
  have hpos : 0 < q := by cases q <;> simp_all
  have hdiv := Nat.div_eq_of_eq_mul_right (Nat.pow_pos (by decide : 0 < 3)) hq
  exact ⟨q, hpos, by rw [familyStart, hdiv], hq⟩

theorem family_orbit (k : Nat) :
    orbit (2 * (k + 1)) (familyStart k) = 2 ^ (3 ^ k) ∧
    (∀ t, t ≤ 2 * (k + 1) → familyStart k ≤ orbit t (familyStart k)) ∧
    orbit (2 * (k + 1) + 3 ^ k) (familyStart k) = 1 := by
  obtain ⟨q, hpos, hstart, hq⟩ := family_factors k
  obtain ⟨hend, hstay⟩ := odd_block (k + 1) q hpos
  rw [← hstart, ← hq, Nat.add_sub_cancel] at hend
  rw [← hstart] at hstay
  exact ⟨hend, hstay, by rw [orbit_add, hend, halve_power]⟩

/-- Even in the class 31 modulo 32, a convergent orbit can delay descent arbitrarily. -/
theorem arbitrarily_late_descent (bound : Nat) :
    ∃ n, 1 < n ∧ n % 32 = 31 ∧ ReachesOne n ∧ ∀ t, t ≤ bound → n ≤ orbit t n := by
  obtain ⟨_, hstay, hend⟩ := family_orbit (bound + 4)
  obtain ⟨q, hpos, hstart, _⟩ := family_factors (bound + 4)
  have hprod := Nat.mul_pos (Nat.two_pow_pos bound) hpos
  have heq : 2 ^ (bound + 4 + 1) * q = 32 * (2 ^ bound * q) := by
    rw [show bound + 4 + 1 = bound + 5 from rfl, Nat.pow_add]
    change (2 ^ bound * 32) * q = 32 * (2 ^ bound * q)
    ac_rfl
  rw [heq] at hstart
  exact ⟨familyStart (bound + 4), by omega, by omega, ⟨_, hend⟩, fun t ht => hstay t (by omega)⟩

/-! ## Reaching arbitrary targets from 31 modulo 32 -/

/-- The powers of two can carry each unit modulo 243 to minus one. -/
private theorem exponent_mod_243 : ∀ r : Fin 243, r.val % 3 ≠ 0 →
    ∃ e : Fin 162, (2 ^ e.val * r.val + 1) % 243 = 0 := by decide +kernel

/-- Starting at 32q − 1, ten steps give 243q − 1. Choose this to be 2^e times
the target, with e < 162, and the next e halvings give the target. -/
theorem ancestor_in_class_31 (n : Nat) (hn : n % 3 ≠ 0) :
    ∃ m k, m % 32 = 31 ∧ k ≤ 171 ∧ orbit k m = n := by
  let r : Fin 243 := ⟨n % 243, Nat.mod_lt _ (by decide)⟩
  have hr : r.val % 3 ≠ 0 := by
    simpa only [r, Nat.mod_mod_of_dvd n (by decide : 3 ∣ 243)] using hn
  obtain ⟨e, he⟩ := exponent_mod_243 r hr
  change (2 ^ e.val * (n % 243) + 1) % 243 = 0 at he
  rw [Nat.add_mod, Nat.mul_mod_mod, ← Nat.add_mod] at he
  obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero he
  have hpos : 0 < q := by cases q <;> simp_all
  have hblock := (odd_block 5 q hpos).1
  change orbit 10 (32 * q - 1) = 243 * q - 1 at hblock
  rw [← hq, Nat.add_sub_cancel] at hblock
  have hsteps : 10 + e.val ≤ 171 := Nat.add_le_add_left (Nat.le_of_lt_succ e.isLt) 10
  exact ⟨32 * q - 1, 10 + e.val, by omega, hsteps, by rw [orbit_add, hblock, halve_multiple]⟩

private theorem reaches_step_iff (n : Nat) : ReachesOne (step n) ↔ ReachesOne n := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k + 1, hk⟩
  · rintro ⟨k, hk⟩
    cases k with
    | zero =>
      change n = 1 at hk
      subst n
      exact ⟨2, rfl⟩
    | succ k => exact ⟨k, hk⟩

private theorem reaches_orbit_iff (k n : Nat) : ReachesOne (orbit k n) ↔ ReachesOne n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => rw [orbit, ih, reaches_step_iff]

/-- Sufficiency of 31 modulo 32, a special case of K. M. Monks' theorem on progressions. -/
theorem conjecture_iff_31_mod_32 :
    Conjecture ↔ ∀ n, n % 32 = 31 → ReachesOne n := by
  constructor
  · intro h n hn
    exact h n (by omega)
  · intro h n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      apply (reaches_step_iff n).mp
      by_cases he : n % 2 = 0
      · rw [step, if_pos he]
        exact ih (n / 2) (by omega) (by omega)
      · have h3 : step n % 3 ≠ 0 := by simp [step, he]
        obtain ⟨m, k, hm, _, hk⟩ := ancestor_in_class_31 (step n) h3
        rw [← hk]
        exact (reaches_orbit_iff k m).mpr (h m hm)

/-! ## 偶奇の一致から得られる2のべきと、軌道の大きさの比較 -/

/-- 奇数のときに続く最初の半減も一緒に数える写像。 -/
def shortcut (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

def shortOrbit : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => shortOrbit k (shortcut n)

theorem shortOrbit_is_orbit (k n : Nat) : ∃ t, orbit t n = shortOrbit k n := by
  induction k generalizing n with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih (shortcut n)
    by_cases he : n % 2 = 0
    · exact ⟨t + 1, by simpa only [orbit, shortOrbit, step, shortcut, he, if_true] using ht⟩
    · have he' : (3 * n + 1) % 2 = 0 := by omega
      exact ⟨t + 2, by simpa only [orbit, shortOrbit, step, shortcut, he, he', if_false, if_true] using ht⟩

def parityPrefix : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, n => n % 2 :: parityPrefix k (shortcut n)

/-- One matched parity lifts divisibility of the initial difference by one power of two. -/
theorem matched_parities_dvd (k x d : Nat)
    (h : parityPrefix k x = parityPrefix k (x + d)) : 2 ^ k ∣ d := by
  induction k generalizing x d with
  | zero => simp
  | succ k ih =>
    obtain ⟨hpar, htail⟩ := List.cons.inj h
    obtain ⟨v, hv⟩ : ∃ v, d = 2 * v := ⟨d / 2, by omega⟩
    subst d
    have same : (x + 2 * v) % 2 = x % 2 := by omega
    have next : shortcut (x + 2 * v) = shortcut x + (if x % 2 = 0 then v else 3 * v) := by
      simp only [shortcut, same]
      split <;> omega
    rw [next] at htail
    rw [Nat.pow_succ']
    apply Nat.mul_dvd_mul_left
    split at htail
    · exact ih (shortcut x) v htail
    · have cop : Nat.Coprime (2 ^ k) 3 := Nat.Coprime.pow_left k (by decide)
      exact cop.dvd_of_dvd_mul_left (ih (shortcut x) (3 * v) htail)

theorem matched_parities_gap {k x y : Nat} (hxy : x < y)
    (h : parityPrefix k x = parityPrefix k y) : x + 2 ^ k ≤ y := by
  have hd := matched_parities_dvd k x (y - x) (by simpa [Nat.add_sub_of_le (Nat.le_of_lt hxy)] using h)
  have := Nat.le_of_dvd (by omega : 0 < y - x) hd
  omega

theorem shortOrbit_height (k n : Nat) :
    2 ^ k * (shortOrbit k n + 1) ≤ 3 ^ k * (n + 1) := by
  induction k generalizing n with
  | zero => simp [shortOrbit]
  | succ k ih =>
    have hs : 2 * (shortcut n + 1) ≤ 3 * (n + 1) := by unfold shortcut; split <;> omega
    calc
      2 ^ (k + 1) * (shortOrbit (k + 1) n + 1)
          = 2 * (2 ^ k * (shortOrbit k (shortcut n) + 1)) := by rw [Nat.pow_succ', Nat.mul_assoc, shortOrbit]
      _ ≤ 2 * (3 ^ k * (shortcut n + 1)) := Nat.mul_le_mul_left 2 (ih (shortcut n))
      _ = 3 ^ k * (2 * (shortcut n + 1)) := by ac_rfl
      _ ≤ 3 ^ k * (3 * (n + 1)) := Nat.mul_le_mul_left _ hs
      _ = 3 ^ (k + 1) * (n + 1) := by rw [Nat.pow_succ, Nat.mul_assoc]

/-- A repeated parity window forces an exact return once its modulus exceeds both heights. -/
theorem return_of_matching_window (n p k : Nat)
    (matchWindow : parityPrefix k n = parityPrefix k (shortOrbit p n))
    (height : 3 ^ p * (n + 1) ≤ 2 ^ p * 2 ^ k) : shortOrbit p n = n := by
  have hy : shortOrbit p n + 1 ≤ 2 ^ k :=
    (Nat.mul_le_mul_left_iff (Nat.two_pow_pos p)).mp (Nat.le_trans (shortOrbit_height p n) height)
  have hx : n + 1 ≤ 2 ^ k :=
    (Nat.mul_le_mul_left_iff (Nat.two_pow_pos p)).mp
      (Nat.le_trans (Nat.mul_le_mul_right (n + 1) (Nat.pow_le_pow_left (by decide : 2 ≤ 3) p)) height)
  rcases Nat.lt_trichotomy n (shortOrbit p n) with h | h | h
  · have := matched_parities_gap h matchWindow
    omega
  · exact h.symm
  · have := matched_parities_gap h matchWindow.symm
    omega

/-- An indefinitely repeated parity period is an actual period of the integer orbit. -/
theorem return_of_periodic_parities (n p : Nat)
    (repeats : ∀ k, parityPrefix k n = parityPrefix k (shortOrbit p n)) : shortOrbit p n = n := by
  let k := 3 ^ p * (n + 1)
  exact return_of_matching_window n p k (repeats k)
    (Nat.le_trans (Nat.le_of_lt (Nat.lt_two_pow_self (n := k))) (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos p)))

def oddSteps : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => oddSteps k (shortcut n) + (if n % 2 = 0 then 0 else 1)

private theorem oddSteps_le (k n : Nat) : oddSteps k n ≤ k := by
  induction k generalizing n with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have := ih (shortcut n)
    rw [oddSteps]
    split <;> omega

/-- For a given number of odd steps the largest affine upper bound puts the even steps first. -/
theorem shortOrbit_height_by_parity (p n : Nat) :
    2 ^ p * (shortOrbit p n + 1) ≤
      3 ^ (oddSteps p n) * (n + 2 ^ (p - oddSteps p n)) := by
  induction p generalizing n with
  | zero => simp [shortOrbit, oddSteps]
  | succ p ih =>
    let o := oddSteps p (shortcut n)
    have ho : o ≤ p := oddSteps_le p (shortcut n)
    have h := Nat.mul_le_mul_left 2 (ih (shortcut n))
    change 2 * (2 ^ p * (shortOrbit p (shortcut n) + 1)) ≤
      2 * (3 ^ o * (shortcut n + 2 ^ (p - o))) at h
    rw [Nat.pow_succ' (m := 2), Nat.mul_assoc, shortOrbit]
    apply Nat.le_trans h
    rw [Nat.mul_left_comm 2, Nat.mul_add]
    by_cases he : n % 2 = 0
    · have hc : oddSteps (p + 1) n = o := by simp [oddSteps, he, o]
      have hstep : 2 * shortcut n = n := by rw [shortcut, if_pos he]; omega
      rw [hc, hstep, show p + 1 - o = (p - o) + 1 by omega, Nat.pow_succ']
      exact Nat.le_refl _
    · have hc : oddSteps (p + 1) n = o + 1 := by simp [oddSteps, he, o]
      have hstep : 2 * shortcut n = 3 * n + 1 := by rw [shortcut, if_neg he]; omega
      rw [hc, hstep, Nat.pow_succ, Nat.mul_assoc, show p + 1 - (o + 1) = p - o by omega]
      apply Nat.mul_le_mul_left
      have := Nat.two_pow_pos (p - o)
      omega

/-- A one-sided height bound suffices to certify a descent of the ordinary Collatz orbit. -/
theorem descent_of_matching_window (n p k : Nat)
    (matchWindow : parityPrefix k n = parityPrefix k (shortOrbit p n))
    (distinct : shortOrbit p n ≠ n)
    (height : 3 ^ (oddSteps p n) * (n + 2 ^ (p - oddSteps p n)) <
      2 ^ p * (n + 2 ^ k + 1)) : Descends n := by
  obtain ⟨t, ht⟩ := shortOrbit_is_orbit p n
  refine ⟨t, ?_⟩
  rw [ht]
  have hy : shortOrbit p n + 1 < n + 2 ^ k + 1 :=
    (Nat.mul_lt_mul_left (Nat.two_pow_pos p)).mp (Nat.lt_of_le_of_lt (shortOrbit_height_by_parity p n) height)
  by_cases h : n < shortOrbit p n
  · have := matched_parities_gap h matchWindow
    omega
  · omega

/-- Here the height estimate alone still allows 95 and 96, while matching two parities
forces the next different value to be at least four away. -/
example : Descends 95 := by
  apply descent_of_matching_window 95 8 2 <;> decide +kernel

/-! ## 一度だけ偶数を含む偶奇列を整数の等式に移す -/

def OddRun (k n : Nat) : Prop := parityPrefix k n = List.replicate k 1

private theorem odd_run_balance (k n : Nat) (h : OddRun k n) :
    2 ^ k * (shortOrbit k n + 1) = 3 ^ k * (n + 1) := by
  induction k generalizing n with
  | zero => simp [shortOrbit]
  | succ k ih =>
    obtain ⟨hodd, htail⟩ := List.cons.inj h
    have hs : 2 * (shortcut n + 1) = 3 * (n + 1) := by
      unfold shortcut
      split <;> omega
    calc
      2 ^ (k + 1) * (shortOrbit (k + 1) n + 1)
          = 2 * (2 ^ k * (shortOrbit k (shortcut n) + 1)) := by rw [Nat.pow_succ', Nat.mul_assoc, shortOrbit]
      _ = 2 * (3 ^ k * (shortcut n + 1)) := by rw [ih (shortcut n) htail]
      _ = 3 ^ k * (2 * (shortcut n + 1)) := by ac_rfl
      _ = 3 ^ (k + 1) * (n + 1) := by rw [hs, Nat.pow_succ, Nat.mul_assoc]

theorem odd_run_factors (k n : Nat) (h : OddRun k n) :
    ∃ a, 0 < a ∧ n + 1 = 2 ^ k * a ∧ shortOrbit k n + 1 = 3 ^ k * a := by
  have balance := odd_run_balance k n h
  have cop : Nat.Coprime (2 ^ k) (3 ^ k) := Nat.Coprime.pow k k (by decide)
  obtain ⟨a, ha⟩ := cop.dvd_of_dvd_mul_left ⟨_, balance.symm⟩
  have hpos : 0 < a := by cases a <;> simp_all
  refine ⟨a, hpos, ha, Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos k) ?_⟩
  rw [balance, ha]
  ac_rfl

private theorem link_across_even {x i j a b : Nat} (he : x % 2 = 0)
    (left : x + 1 = 3 ^ i * a) (right : shortcut x + 1 = 2 ^ j * b) :
    3 ^ i * a + 1 = 2 ^ (j + 1) * b := by
  rw [← left, Nat.pow_succ', Nat.mul_assoc, ← right, shortcut, if_pos he]
  omega

/-- The normalized consecutive integers in the one-even pattern studied by O. Rozier. -/
theorem one_even_equation (i j n : Nat) (first : OddRun i n)
    (middle : shortOrbit i n % 2 = 0) (last : OddRun j (shortcut (shortOrbit i n))) :
    ∃ a b, 0 < a ∧ 0 < b ∧ n + 1 = 2 ^ i * a ∧ 3 ^ i * a + 1 = 2 ^ (j + 1) * b := by
  obtain ⟨a, ha, hn, hx⟩ := odd_run_factors i n first
  obtain ⟨b, hb, hy, _⟩ := odd_run_factors j (shortcut (shortOrbit i n)) last
  exact ⟨a, b, ha, hb, hn, link_across_even middle hx hy⟩

/-- Start of the following run after k odd steps and the intervening even step. -/
abbrev afterRun (k n : Nat) := shortcut (shortOrbit k n)

structure TwoEvenRuns (i g j n : Nat) : Prop where
  first : OddRun i n
  firstEven : shortOrbit i n % 2 = 0
  between : OddRun g (afterRun i n)
  secondEven : shortOrbit g (afterRun i n) % 2 = 0
  last : OddRun j (afterRun g (afterRun i n))

/-- Eliminating the cofactor of the middle run leaves an offset depending only on g. -/
theorem two_even_equation {i g j n : Nat} (h : TwoEvenRuns i g j n) :
    ∃ a b, 0 < a ∧ 0 < b ∧ n + 1 = 2 ^ i * a ∧
      3 ^ (i + g) * a + (3 ^ g + 2 ^ (g + 1)) = 2 ^ (g + j + 2) * b := by
  obtain ⟨a, ha, hn, hx⟩ := odd_run_factors i n h.first
  obtain ⟨m, _, hm, hy⟩ := odd_run_factors g (afterRun i n) h.between
  obtain ⟨b, hb, hz, _⟩ := odd_run_factors j (afterRun g (afterRun i n)) h.last
  have h₁ := link_across_even h.firstEven hx hm
  have h₂ := link_across_even h.secondEven hy hz
  refine ⟨a, b, ha, hb, hn, ?_⟩
  calc
    3 ^ (i + g) * a + (3 ^ g + 2 ^ (g + 1))
        = 3 ^ g * (3 ^ i * a + 1) + 2 ^ (g + 1) := by rw [Nat.pow_add]; grind
    _ = 2 ^ (g + 1) * (3 ^ g * m + 1) := by rw [h₁]; grind
    _ = 2 ^ (g + j + 2) * b := by
      rw [h₂, ← Nat.mul_assoc, ← Nat.pow_add, show g + 1 + (j + 1) = g + j + 2 by omega]

/-! ## 任意の偶奇列で生じる加算項 -/

/-- In the coordinate z = n+1, an odd step gives 2z' = 3z and an even step gives 2z' = z+1. -/
def parityOffset : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n =>
    2 * parityOffset k (shortcut n) + if n % 2 = 0 then 3 ^ (oddSteps k (shortcut n)) else 0

theorem coefficients_of_matching_parities (k x y : Nat) (h : parityPrefix k x = parityPrefix k y) :
    oddSteps k x = oddSteps k y ∧ parityOffset k x = parityOffset k y := by
  induction k generalizing x y with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    obtain ⟨hp, ht⟩ := List.cons.inj h
    obtain ⟨ho, hd⟩ := ih (shortcut x) (shortcut y) ht
    simp only [oddSteps, parityOffset, hp, ho, hd, and_self]

theorem parityOffset_pos_iff (k n : Nat) : 0 < parityOffset k n ↔ 0 ∈ parityPrefix k n := by
  induction k generalizing n with
  | zero => simp [parityOffset, parityPrefix]
  | succ k ih =>
    have h := ih (shortcut n)
    have hp : 0 < 3 ^ (oddSteps k (shortcut n)) := Nat.pow_pos (by decide)
    by_cases he : n % 2 = 0
    · simp [parityOffset, parityPrefix, he] <;> omega
    · simp only [parityOffset, parityPrefix, if_neg he, Nat.add_zero, List.mem_cons,
        Ne.symm he, false_or, ← h]
      omega

theorem affine_balance (k n : Nat) :
    2 ^ k * (shortOrbit k n + 1) = 3 ^ (oddSteps k n) * (n + 1) + parityOffset k n := by
  induction k generalizing n with
  | zero => simp [shortOrbit, oddSteps, parityOffset]
  | succ k ih =>
    let o := oddSteps k (shortcut n)
    let d := parityOffset k (shortcut n)
    calc
      2 ^ (k + 1) * (shortOrbit (k + 1) n + 1)
          = 2 * (2 ^ k * (shortOrbit k (shortcut n) + 1)) := by rw [Nat.pow_succ', Nat.mul_assoc, shortOrbit]
      _ = 3 ^ o * (2 * (shortcut n + 1)) + 2 * d := by
        rw [ih, Nat.mul_add, Nat.mul_left_comm 2]
      _ = 3 ^ (oddSteps (k + 1) n) * (n + 1) + parityOffset (k + 1) n := by
        by_cases he : n % 2 = 0
        · have hs : 2 * (shortcut n + 1) = n + 2 := by rw [shortcut, if_pos he]; omega
          simp only [hs, oddSteps, parityOffset, if_pos he, Nat.add_zero, o, d]
          grind
        · have hs : 2 * (shortcut n + 1) = 3 * (n + 1) := by rw [shortcut, if_neg he]; omega
          simp only [hs, oddSteps, parityOffset, if_neg he, Nat.add_zero, Nat.pow_succ, Nat.mul_assoc, o, d]

theorem mixed_run_equation (i k j n : Nat) (first : OddRun i n)
    (last : OddRun j (shortOrbit k (shortOrbit i n))) :
    ∃ a b, 0 < a ∧ 0 < b ∧ n + 1 = 2 ^ i * a ∧
      3 ^ (i + oddSteps k (shortOrbit i n)) * a + parityOffset k (shortOrbit i n) =
        2 ^ (k + j) * b := by
  obtain ⟨a, ha, hn, hstart⟩ := odd_run_factors i n first
  obtain ⟨b, hb, hend, _⟩ := odd_run_factors j (shortOrbit k (shortOrbit i n)) last
  refine ⟨a, b, ha, hb, hn, ?_⟩
  let m := shortOrbit i n
  calc
    3 ^ (i + oddSteps k m) * a + parityOffset k m
        = 3 ^ (oddSteps k m) * (m + 1) + parityOffset k m := by
          change m + 1 = 3 ^ i * a at hstart
          rw [hstart, Nat.pow_add]
          ac_rfl
    _ = 2 ^ k * (shortOrbit k m + 1) := (affine_balance k m).symm
    _ = 2 ^ (k + j) * b := by rw [show shortOrbit k m + 1 = 2 ^ j * b from hend, Nat.pow_add, Nat.mul_assoc]

end Collatz
