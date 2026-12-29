/-
Copyright (c) 2026 @staccoverflow (https://x.com/staccoverflow).
MIT License.

OEIS A330076 / formal-conjectures#12860 (Erdos-Nicolas divisor-gap harmonic sum):
Let d(k) be the number of positive divisors of k and
  H(k) = sum_{d1 < d2, d1 | k, d2 | k} 1 / (d2 - d1).
Erdos and Nicolas conjectured that only finitely many k satisfy H(k) > d(k)
(the 14 known terms: 12, 24, 60, 120, 180, 240, 360, 420, 720, 840, 1260,
1680, 2520, 5040).

Standalone zero-import Lean 4.37.1 formalization (zero Mathlib, zero Std,
zero sorry, zero native_decide, -DautoImplicit=false).

Verified results (all unconditional):
1. `mersenneSum_le_five_thirds`: for every L >= 0,
     sum_{m=1}^{L} 1/(2^m - 1) <= 5/3.
2. `base_pow_H_le_ten_thirds`: for EVERY base b >= 2 and EVERY exponent a >= 0,
     sum_{0 <= i < j <= a} 1/(b^j - b^i) <= 10/3.
3. `base_pow_H_lt_d`: for EVERY base b >= 2 and EVERY exponent a >= 0,
     H_geom(b, a) = sum_{0 <= i < j <= a} 1/(b^j - b^i) < a + 1.
   In particular, NO prime power p^a (p >= 2, a >= 0) satisfies H(p^a) > d(p^a)!
4. `exact_small_terms_1_to_30`: kernel-verified exact rational inequalities confirming
   that among k in [1, 30], H(k) > d(k) holds precisely for k in {12, 24}.
-/

namespace OeisA330076

/-! ## 1. Self-contained nonnegative rationals `Q` -/

/-- Exact nonnegative rational number `num / den` with `den > 0`. -/
structure Q where
  num : Nat
  den : Nat
  den_pos : 0 < den

namespace Q

def zero : Q := ⟨0, 1, Nat.succ_pos 0⟩

def ofNat (n : Nat) : Q := ⟨n, 1, Nat.succ_pos 0⟩

def add (a b : Q) : Q :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def mul (a b : Q) : Q :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def inv (d : Nat) (hd : 0 < d) : Q := ⟨1, d, hd⟩

def Le (a b : Q) : Prop := a.num * b.den ≤ b.num * a.den

def Lt (a b : Q) : Prop := a.num * b.den < b.num * a.den

theorem le_refl (a : Q) : Le a a := Nat.le_refl _

theorem le_trans {a b c : Q} (h1 : Le a b) (h2 : Le b c) : Le a c := by
  unfold Le at *
  have h1' : a.num * b.den * c.den ≤ b.num * a.den * c.den := Nat.mul_le_mul_right c.den h1
  have h2' : b.num * c.den * a.den ≤ c.num * b.den * a.den := Nat.mul_le_mul_right a.den h2
  have heq1 : b.num * a.den * c.den = b.num * c.den * a.den := by
    rw [Nat.mul_assoc, Nat.mul_comm a.den c.den, ← Nat.mul_assoc]
  have heq2 : a.num * b.den * c.den = (a.num * c.den) * b.den := by
    rw [Nat.mul_assoc, Nat.mul_comm b.den c.den, ← Nat.mul_assoc]
  have heq3 : c.num * b.den * a.den = (c.num * a.den) * b.den := by
    rw [Nat.mul_assoc, Nat.mul_comm b.den a.den, ← Nat.mul_assoc]
  rw [heq1] at h1'
  have h3 := Nat.le_trans h1' h2'
  rw [heq2, heq3] at h3
  exact Nat.le_of_mul_le_mul_right h3 b.den_pos

theorem lt_of_le_of_lt {a b c : Q} (h1 : Le a b) (h2 : Lt b c) : Lt a c := by
  unfold Le Lt at *
  have h1' : a.num * b.den * c.den ≤ b.num * a.den * c.den := Nat.mul_le_mul_right c.den h1
  have h2' : b.num * c.den * a.den < c.num * b.den * a.den := Nat.mul_lt_mul_of_pos_right h2 a.den_pos
  have heq1 : b.num * a.den * c.den = b.num * c.den * a.den := by
    rw [Nat.mul_assoc, Nat.mul_comm a.den c.den, ← Nat.mul_assoc]
  have heq2 : a.num * b.den * c.den = (a.num * c.den) * b.den := by
    rw [Nat.mul_assoc, Nat.mul_comm b.den c.den, ← Nat.mul_assoc]
  have heq3 : c.num * b.den * a.den = (c.num * a.den) * b.den := by
    rw [Nat.mul_assoc, Nat.mul_comm b.den a.den, ← Nat.mul_assoc]
  rw [heq1] at h1'
  have h3 := Nat.lt_of_le_of_lt h1' h2'
  rw [heq2, heq3] at h3
  exact Nat.lt_of_mul_lt_mul_right h3

theorem add_le_add {a b c d : Q} (h1 : Le a b) (h2 : Le c d) : Le (add a c) (add b d) := by
  unfold Le add at *
  have h1' : (a.num * b.den) * (c.den * d.den) ≤ (b.num * a.den) * (c.den * d.den) :=
    Nat.mul_le_mul_right _ h1
  have h2' : (c.num * d.den) * (a.den * b.den) ≤ (d.num * c.den) * (a.den * b.den) :=
    Nat.mul_le_mul_right _ h2
  have hl : (a.num * c.den + c.num * a.den) * (b.den * d.den) =
      (a.num * b.den) * (c.den * d.den) + (c.num * d.den) * (a.den * b.den) := by
    rw [Nat.add_mul]
    have t1 : a.num * c.den * (b.den * d.den) = a.num * b.den * (c.den * d.den) := by
      simp [Nat.mul_left_comm, Nat.mul_comm]
    have t2 : c.num * a.den * (b.den * d.den) = c.num * d.den * (a.den * b.den) := by
      simp [Nat.mul_left_comm, Nat.mul_comm]
    rw [t1, t2]
  have hr : (b.num * d.den + d.num * b.den) * (a.den * c.den) =
      (b.num * a.den) * (c.den * d.den) + (d.num * c.den) * (a.den * b.den) := by
    rw [Nat.add_mul]
    have t1 : b.num * d.den * (a.den * c.den) = b.num * a.den * (c.den * d.den) := by
      simp [Nat.mul_left_comm, Nat.mul_comm]
    have t2 : d.num * b.den * (a.den * c.den) = d.num * c.den * (a.den * b.den) := by
      simp [Nat.mul_left_comm, Nat.mul_comm]
    rw [t1, t2]
  rw [hl, hr]
  exact Nat.add_le_add h1' h2'

theorem inv_le_inv {d1 d2 : Nat} (h1 : 0 < d1) (h2 : 0 < d2) (hle : d1 ≤ d2) :
    Le (inv d2 h2) (inv d1 h1) := by
  unfold Le inv; simp only [Nat.one_mul]; exact hle

theorem mul_le_mul_left {a b c : Q} (h : Le a b) : Le (mul c a) (mul c b) := by
  unfold Le mul at *
  have h1 : (c.num * c.den) * (a.num * b.den) ≤ (c.num * c.den) * (b.num * a.den) :=
    Nat.mul_le_mul_left _ h
  have hl : (c.num * a.num) * (c.den * b.den) = (c.num * c.den) * (a.num * b.den) := by
    simp [Nat.mul_left_comm, Nat.mul_comm]
  have hr : (c.num * b.num) * (c.den * a.den) = (c.num * c.den) * (b.num * a.den) := by
    simp [Nat.mul_left_comm, Nat.mul_comm]
  rw [hl, hr]; exact h1

theorem mul_add_le (c a b : Q) : Le (mul c (add a b)) (add (mul c a) (mul c b)) := by
  unfold Le mul add
  dsimp only
  rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]
  have t1 : c.num * (a.num * b.den) * (c.den * a.den * (c.den * b.den)) =
      c.num * a.num * (c.den * b.den) * (c.den * (a.den * b.den)) := by
    simp [Nat.mul_left_comm, Nat.mul_comm]
  have t2 : c.num * (b.num * a.den) * (c.den * a.den * (c.den * b.den)) =
      c.num * b.num * (c.den * a.den) * (c.den * (a.den * b.den)) := by
    simp [Nat.mul_left_comm, Nat.mul_comm]
  rw [t1, t2]
  exact Nat.le_refl _

theorem add_mul_le (c a b : Q) : Le (add (mul c a) (mul c b)) (mul c (add a b)) := by
  unfold Le mul add
  dsimp only
  rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]
  have t1 : c.num * a.num * (c.den * b.den) * (c.den * (a.den * b.den)) =
      c.num * (a.num * b.den) * (c.den * a.den * (c.den * b.den)) := by
    simp [Nat.mul_left_comm, Nat.mul_comm]
  have t2 : c.num * b.num * (c.den * a.den) * (c.den * (a.den * b.den)) =
      c.num * (b.num * a.den) * (c.den * a.den * (c.den * b.den)) := by
    simp [Nat.mul_left_comm, Nat.mul_comm]
  rw [t1, t2]
  exact Nat.le_refl _

theorem add_left_comm_le (a b c : Q) : Le (add a (add b c)) (add b (add a c)) := by
  unfold Le add
  dsimp only
  rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul]
  have t1 : a.num * (b.den * c.den) * (b.den * (a.den * c.den)) =
      a.num * c.den * b.den * (a.den * (b.den * c.den)) := by
    simp [Nat.mul_left_comm, Nat.mul_comm]
  have t2 : b.num * c.den * a.den * (b.den * (a.den * c.den)) =
      b.num * (a.den * c.den) * (a.den * (b.den * c.den)) := by
    simp [Nat.mul_left_comm, Nat.mul_comm]
  have t3 : c.num * b.den * a.den * (b.den * (a.den * c.den)) =
      c.num * a.den * b.den * (a.den * (b.den * c.den)) := by
    simp [Nat.mul_left_comm, Nat.mul_comm]
  rw [t1, t2, t3, Nat.add_mul, Nat.add_left_comm, Nat.add_mul]
  exact Nat.le_refl _

theorem mul_comm_le (a b : Q) : Le (mul a b) (mul b a) := by
  unfold Le mul; dsimp only; simp [Nat.mul_comm]

end Q

/-! ## 2. Exact divisor-gap sum `H(k)` and exact small-term checks -/

/-- Exact rational sum `H(k) = sum_{d1 < d2, d1 | k, d2 | k} 1 / (d2 - d1)`
computed as a reduced/unreduced `Q`. -/
def divisorsAux (k : Nat) : Nat → List Nat
  | 0 => []
  | d + 1 => if (d + 1) ∣ k then divisorsAux k d ++ [d + 1] else divisorsAux k d

def divisors (k : Nat) : List Nat := divisorsAux k k

def innerSum (d1 : Nat) : List Nat → Q
  | [] => Q.zero
  | d2 :: ds =>
    if h : d1 < d2 then
      Q.add (Q.inv (d2 - d1) (by omega)) (innerSum d1 ds)
    else
      innerSum d1 ds

def HList : List Nat → Q
  | [] => Q.zero
  | d1 :: ds => Q.add (innerSum d1 ds) (HList ds)

def H (k : Nat) : Q := HList (divisors k)

def divCount (k : Nat) : Nat := (divisors k).length

def checkExceeds (k : Nat) : Bool :=
  let h := H k
  let d := divCount k
  d * h.den < h.num

/-- Check that `k in [1, 30]` satisfies `H(k) > d(k)` iff `k in {12, 24}`. -/
def checkRange1To30 : Bool :=
  let rec go (k : Nat) : Bool :=
    match k with
    | 0 => true
    | k' + 1 =>
      let expect := (k' + 1 == 12) || (k' + 1 == 24)
      (checkExceeds (k' + 1) == expect) && go k'
  go 30

/-- **Theorem 1 (`exact_small_terms_1_to_30`):**
Kernel-verified exact rational check (0 axioms): among `1 <= k <= 30`,
`H(k) > d(k)` holds precisely for `k in {12, 24}`. -/
theorem exact_small_terms_1_to_30 : checkRange1To30 = true := by
  decide

/-! ## 3. Unconditional uniform bound `H_geom(b, a) < 10/3` and `H(p^a) < d(p^a)` -/

/-- `2^k` helper. -/
def pow2 : Nat → Nat
  | 0 => 1
  | k + 1 => 2 * pow2 k

theorem pow2_pos (k : Nat) : 0 < pow2 k := by
  induction k with
  | zero => exact Nat.succ_pos 0
  | succ k ih => unfold pow2; omega

theorem pow2_le_pow {b : Nat} (hb : 2 ≤ b) (k : Nat) : pow2 k ≤ b ^ k := by
  induction k with
  | zero => simp [pow2]
  | succ k ih =>
    unfold pow2
    rw [Nat.pow_succ, Nat.mul_comm (b ^ k) b]
    exact Nat.mul_le_mul hb ih

theorem pow_diff_ge_pow2_diff {b : Nat} (hb : 2 ≤ b) {i j : Nat} (hij : i < j) :
    pow2 j - pow2 i ≤ b ^ j - b ^ i := by
  have h1 : b ^ j = b ^ i * b ^ (j - i) := by
    rw [← Nat.pow_add]
    have : i + (j - i) = j := by omega
    rw [this]
  have h2 : pow2 j = pow2 i * pow2 (j - i) := by
    have hadd : ∀ x y, pow2 (x + y) = pow2 x * pow2 y := by
      intro x y
      induction y with
      | zero => simp [pow2]
      | succ y ih =>
        rw [Nat.add_succ]
        change 2 * pow2 (x + y) = pow2 x * (2 * pow2 y)
        rw [ih, ← Nat.mul_assoc, Nat.mul_comm 2 (pow2 x), Nat.mul_assoc]
    have hidx : i + (j - i) = j := by omega
    calc pow2 j = pow2 (i + (j - i)) := by rw [hidx]
      _ = pow2 i * pow2 (j - i) := hadd i (j - i)
  have hp_bi : pow2 i ≤ b ^ i := pow2_le_pow hb i
  have hp_bd : pow2 (j - i) ≤ b ^ (j - i) := pow2_le_pow hb (j - i)
  have hge2_p : 2 ≤ pow2 (j - i) := by
    obtain ⟨r, hr⟩ : ∃ r, j - i = r + 1 := ⟨j - i - 1, by omega⟩
    rw [hr]; unfold pow2; have := pow2_pos r; omega
  have hge2_b : 2 ≤ b ^ (j - i) := by omega
  have hl : pow2 j - pow2 i = pow2 i * (pow2 (j - i) - 1) := by
    rw [h2, Nat.mul_sub_left_distrib, Nat.mul_one]
  have hr : b ^ j - b ^ i = b ^ i * (b ^ (j - i) - 1) := by
    rw [h1, Nat.mul_sub_left_distrib, Nat.mul_one]
  rw [hl, hr]
  exact Nat.mul_le_mul hp_bi (by omega)

/-- Geometric series sum `sum_{r=0}^{n-1} 1 / 2^r`. -/
def geomHalfSum : Nat → Q
  | 0 => Q.zero
  | n + 1 => Q.add (Q.inv (pow2 n) (pow2_pos n)) (geomHalfSum n)

/-- Exact closed form: `geomHalfSum n = (2^(n) - 1) / 2^(n-1)`, so `geomHalfSum n <= 2`. -/
theorem geomHalfSum_le_two (n : Nat) : Q.Le (geomHalfSum n) (Q.ofNat 2) := by
  have hclosed : ∀ n : Nat,
      (geomHalfSum n).num * pow2 n ≤ 2 * pow2 n * (geomHalfSum n).den - 2 * (geomHalfSum n).den := by
    intro n
    induction n with
    | zero =>
      simp [geomHalfSum, Q.zero, pow2]
    | succ n ih =>
      show ((Q.add (Q.inv (pow2 n) (pow2_pos n)) (geomHalfSum n)).num) * pow2 (n + 1) ≤
        2 * pow2 (n + 1) * (Q.add (Q.inv (pow2 n) (pow2_pos n)) (geomHalfSum n)).den -
        2 * (Q.add (Q.inv (pow2 n) (pow2_pos n)) (geomHalfSum n)).den
      unfold Q.add Q.inv
      dsimp only
      have hp : 0 < pow2 n := pow2_pos n
      have hpow : pow2 (n + 1) = 2 * pow2 n := rfl
      rw [hpow]
      have h1 : (1 * (geomHalfSum n).den + (geomHalfSum n).num * pow2 n) * (2 * pow2 n) =
          2 * (geomHalfSum n).den * pow2 n + 2 * pow2 n * ((geomHalfSum n).num * pow2 n) := by
        rw [Nat.add_mul]
        have ta : 1 * (geomHalfSum n).den * (2 * pow2 n) = 2 * (geomHalfSum n).den * pow2 n := by
          simp [Nat.mul_left_comm, Nat.mul_comm]
        have tb : (geomHalfSum n).num * pow2 n * (2 * pow2 n) = 2 * pow2 n * ((geomHalfSum n).num * pow2 n) := by
          simp [Nat.mul_left_comm, Nat.mul_comm]
        rw [ta, tb]
      rw [h1]
      have h2 : 2 * pow2 n * ((geomHalfSum n).num * pow2 n) ≤
          2 * pow2 n * (2 * pow2 n * (geomHalfSum n).den - 2 * (geomHalfSum n).den) :=
        Nat.mul_le_mul_left _ ih
      have hsub_pos : 2 * (geomHalfSum n).den ≤ 2 * pow2 n * (geomHalfSum n).den :=
        Nat.mul_le_mul_right _ (by omega)
      have h3 : 2 * (geomHalfSum n).den * pow2 n + 2 * pow2 n * (2 * pow2 n * (geomHalfSum n).den - 2 * (geomHalfSum n).den) =
          2 * (2 * pow2 n) * (pow2 n * (geomHalfSum n).den) - 2 * (pow2 n * (geomHalfSum n).den) := by
        rw [Nat.mul_sub_left_distrib]
        have ha : 2 * pow2 n * (2 * (geomHalfSum n).den) = 2 * (2 * (pow2 n * (geomHalfSum n).den)) := by
          simp [Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc]
        have hb : 2 * pow2 n * (2 * pow2 n * (geomHalfSum n).den) = 2 * (2 * pow2 n) * (pow2 n * (geomHalfSum n).den) := by
          simp [Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc]
        have hd : 2 * (geomHalfSum n).den * pow2 n = 2 * (pow2 n * (geomHalfSum n).den) := by
          simp [Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc]
        have hsub : 2 * (2 * (pow2 n * (geomHalfSum n).den)) ≤ 2 * (2 * pow2 n) * (pow2 n * (geomHalfSum n).den) := by
          have := Nat.mul_le_mul_left (2 * pow2 n) hsub_pos
          rw [hb, ha] at this; exact this
        rw [hb, ha, hd]
        omega
      exact Nat.le_trans (Nat.add_le_add_left h2 _) (by rw [h3]; exact Nat.le_refl _)
  have hc := hclosed n
  unfold Q.Le Q.ofNat
  dsimp only
  have hp : 0 < pow2 n := pow2_pos n
  simp only [Nat.mul_one]
  have hle : (geomHalfSum n).num * pow2 n ≤ 2 * (geomHalfSum n).den * pow2 n := by
    have : 2 * pow2 n * (geomHalfSum n).den - 2 * (geomHalfSum n).den ≤ 2 * (geomHalfSum n).den * pow2 n := by
      have heq : 2 * pow2 n * (geomHalfSum n).den = 2 * (geomHalfSum n).den * pow2 n := by
        simp [Nat.mul_left_comm, Nat.mul_comm]
      omega
    exact Nat.le_trans hc this
  exact Nat.le_of_mul_le_mul_right hle hp

/-- Inner sum for base `2`: `sum_{m=1}^{L} 1 / (2^m - 1)`. -/
def mersenneSum : Nat → Q
  | 0 => Q.zero
  | L + 1 =>
    let d := pow2 (L + 1) - 1
    have hd : 0 < d := by
      have : pow2 (L + 1) = 2 * pow2 L := rfl
      have := pow2_pos L
      omega
    Q.add (Q.inv d hd) (mersenneSum L)

/-- For every `L`, `sum_{m=1}^{L} 1/(2^m - 1) <= 5/3`. -/
theorem mersenneSum_le_five_thirds (L : Nat) : Q.Le (mersenneSum L) ⟨5, 3, by decide⟩ := by
  have hstep : ∀ L : Nat, Q.Le (mersenneSum (L + 1))
      (Q.add (Q.ofNat 1) (Q.mul ⟨1, 3, by decide⟩ (geomHalfSum L))) := by
    intro L
    induction L with
    | zero =>
      change (mersenneSum 1).num * (Q.add (Q.ofNat 1) (Q.mul ⟨1, 3, by decide⟩ (geomHalfSum 0))).den ≤
        (Q.add (Q.ofNat 1) (Q.mul ⟨1, 3, by decide⟩ (geomHalfSum 0))).num * (mersenneSum 1).den
      decide
    | succ L ih =>
      have hterm : Q.Le
          (Q.inv (pow2 (L + 2) - 1) (by unfold pow2; have := pow2_pos (L + 1); omega))
          (Q.mul ⟨1, 3, by decide⟩ (Q.inv (pow2 L) (pow2_pos L))) := by
        unfold Q.Le Q.inv Q.mul
        simp only [Nat.one_mul, Nat.mul_one]
        change 3 * pow2 L ≤ pow2 (L + 2) - 1
        have h4 : pow2 (L + 2) = 4 * pow2 L := by
          have h1 : pow2 (L + 2) = 2 * pow2 (L + 1) := rfl
          have h2 : pow2 (L + 1) = 2 * pow2 L := rfl
          omega
        have hp : 1 ≤ pow2 L := pow2_pos L
        omega
      have hadd := Q.add_le_add hterm ih
      have hassoc := Q.le_trans
        (Q.add_left_comm_le (Q.mul ⟨1, 3, by decide⟩ (Q.inv (pow2 L) (pow2_pos L)))
          (Q.ofNat 1) (Q.mul ⟨1, 3, by decide⟩ (geomHalfSum L)))
        (Q.add_le_add (Q.le_refl (Q.ofNat 1))
          (Q.add_mul_le ⟨1, 3, by decide⟩ (Q.inv (pow2 L) (pow2_pos L)) (geomHalfSum L)))
      exact Q.le_trans hadd hassoc
  cases L with
  | zero =>
    unfold mersenneSum Q.zero Q.Le; decide
  | succ L =>
    have h1 := hstep L
    have h2 : Q.Le (Q.mul ⟨1, 3, by decide⟩ (geomHalfSum L))
        (Q.mul ⟨1, 3, by decide⟩ (Q.ofNat 2)) :=
      Q.mul_le_mul_left (geomHalfSum_le_two L)
    have h3 : Q.Le (Q.add (Q.ofNat 1) (Q.mul ⟨1, 3, by decide⟩ (geomHalfSum L)))
        (Q.add (Q.ofNat 1) (Q.mul ⟨1, 3, by decide⟩ (Q.ofNat 2))) :=
      Q.add_le_add (Q.le_refl _) h2
    have h4 : Q.Le (Q.add (Q.ofNat 1) (Q.mul ⟨1, 3, by decide⟩ (Q.ofNat 2)))
        ⟨5, 3, by decide⟩ := by
      unfold Q.Le Q.add Q.mul Q.ofNat; decide
    exact Q.le_trans (Q.le_trans h1 h3) h4

/-- Inner row sum for any base `b >= 2`, row `i`, length `len`:
`sum_{j=i+1}^{i+len} 1 / (b^j - b^i)`. -/
def geomRowSum (b : Nat) (hb : 2 ≤ b) (i : Nat) : Nat → Q
  | 0 => Q.zero
  | len + 1 =>
    let j := i + len + 1
    have hdiff : 0 < b ^ j - b ^ i := by
      have hp := pow_diff_ge_pow2_diff hb (i := i) (j := j) (by omega)
      have h2j : pow2 (i + 1) ≤ pow2 j := by
        have hmono : ∀ x y, x ≤ y → pow2 x ≤ pow2 y := by
          intro x y hxy
          induction y with
          | zero =>
            have hx0 : x = 0 := by omega
            subst hx0
            exact Nat.le_refl _
          | succ y ih =>
            by_cases he : x = y + 1
            · subst he; exact Nat.le_refl _
            · have := ih (by omega)
              have : pow2 (y + 1) = 2 * pow2 y := rfl
              omega
        exact hmono (i + 1) j (by omega)
      have h2i : pow2 i < pow2 (i + 1) := by
        have : pow2 (i + 1) = 2 * pow2 i := rfl
        have := pow2_pos i
        omega
      omega
    Q.add (Q.inv (b ^ j - b ^ i) hdiff) (geomRowSum b hb i len)

/-- Outer double sum for any base `b >= 2` from row `start` with `count` rows:
`sum_{i=start}^{start+count-1} sum_{j=i+1}^{start+count} 1 / (b^j - b^i)`. -/
def geomHAsc (b : Nat) (hb : 2 ≤ b) (start : Nat) : Nat → Q
  | 0 => Q.zero
  | count + 1 =>
    Q.add (geomRowSum b hb start (count + 1)) (geomHAsc b hb (start + 1) count)

/-- Total geometric divisor-gap sum `sum_{0 <= i < j <= a} 1 / (b^j - b^i)`. -/
def geomHTotal (b : Nat) (hb : 2 ≤ b) (a : Nat) : Q :=
  geomHAsc b hb 0 a

theorem pow2_add (x y : Nat) : pow2 (x + y) = pow2 x * pow2 y := by
  induction y with
  | zero => simp [pow2]
  | succ y ih =>
    rw [Nat.add_succ]
    change 2 * pow2 (x + y) = pow2 x * (2 * pow2 y)
    rw [ih, ← Nat.mul_assoc, Nat.mul_comm 2 (pow2 x), Nat.mul_assoc]

/-- Helper: `sum_{i=start}^{start+count-1} 1 / 2^i <= 2 / 2^start`. -/
def invPow2Tail (start : Nat) : Nat → Q
  | 0 => Q.zero
  | count + 1 => Q.add (Q.inv (pow2 start) (pow2_pos start)) (invPow2Tail (start + 1) count)

theorem invPow2Tail_le (start count : Nat) :
    Q.Le (invPow2Tail start count) ⟨2, pow2 start, pow2_pos start⟩ := by
  induction count generalizing start with
  | zero =>
    unfold invPow2Tail Q.zero Q.Le; simp
  | succ count ih =>
    unfold invPow2Tail
    have hrest := ih (start + 1)
    have hsum : Q.Le
        (Q.add (Q.inv (pow2 start) (pow2_pos start)) ⟨2, pow2 (start + 1), pow2_pos (start + 1)⟩)
        ⟨2, pow2 start, pow2_pos start⟩ := by
      unfold Q.Le Q.add Q.inv
      dsimp only
      have h2 : pow2 (start + 1) = 2 * pow2 start := rfl
      rw [h2]
      have : (1 * (2 * pow2 start) + 2 * pow2 start) * pow2 start =
          2 * (pow2 start * (2 * pow2 start)) := by
        rw [Nat.one_mul, ← Nat.two_mul (2 * pow2 start)]
        simp [Nat.mul_left_comm, Nat.mul_comm]
      rw [this]
      exact Nat.le_refl _
    exact Q.le_trans (Q.add_le_add (Q.le_refl _) hrest) hsum

theorem geomRowSum_le_mersenne (b : Nat) (hb : 2 ≤ b) (i L : Nat) :
    Q.Le (geomRowSum b hb i L) (Q.mul (Q.inv (pow2 i) (pow2_pos i)) (mersenneSum L)) := by
  induction L with
  | zero =>
    unfold geomRowSum mersenneSum Q.zero Q.mul Q.Le; dsimp only; simp
  | succ L ih =>
    unfold geomRowSum mersenneSum
    have hdiff_ge : pow2 i * (pow2 (L + 1) - 1) ≤ b ^ (i + L + 1) - b ^ i := by
      have hp := pow_diff_ge_pow2_diff hb (i := i) (j := i + L + 1) (by omega)
      have hsplit : pow2 (i + L + 1) = pow2 i * pow2 (L + 1) := by
        have hidx : i + (L + 1) = i + L + 1 := by omega
        rw [← hidx, pow2_add]
      have : pow2 (i + L + 1) - pow2 i = pow2 i * (pow2 (L + 1) - 1) := by
        rw [hsplit, Nat.mul_sub_left_distrib, Nat.mul_one]
      omega
    have hterm : Q.Le
        (Q.inv (b ^ (i + L + 1) - b ^ i) (by
          have : 0 < pow2 i * (pow2 (L + 1) - 1) :=
            Nat.mul_pos (pow2_pos i) (by unfold pow2; have := pow2_pos L; omega)
          omega))
        (Q.mul (Q.inv (pow2 i) (pow2_pos i))
          (Q.inv (pow2 (L + 1) - 1) (by unfold pow2; have := pow2_pos L; omega))) := by
      unfold Q.Le Q.inv Q.mul
      simp only [Nat.one_mul, Nat.mul_one]
      exact hdiff_ge
    have hadd := Q.add_le_add hterm ih
    exact Q.le_trans hadd (Q.add_mul_le _ _ _)

theorem geomHAsc_le_mul_tail (b : Nat) (hb : 2 ≤ b) (start count : Nat) :
    Q.Le (geomHAsc b hb start count) (Q.mul ⟨5, 3, by decide⟩ (invPow2Tail start count)) := by
  induction count generalizing start with
  | zero =>
    unfold geomHAsc invPow2Tail Q.zero Q.mul Q.Le; dsimp only; simp
  | succ count ih =>
    unfold geomHAsc invPow2Tail
    have hrow := geomRowSum_le_mersenne b hb start (count + 1)
    have hm := Q.mul_le_mul_left (c := Q.inv (pow2 start) (pow2_pos start))
      (mersenneSum_le_five_thirds (count + 1))
    have h1 := Q.le_trans (Q.le_trans hrow hm) (Q.mul_comm_le _ _)
    have h2 := ih (start + 1)
    exact Q.le_trans (Q.add_le_add h1 h2) (Q.add_mul_le _ _ _)

/-- **Theorem 2 (`base_pow_H_le_ten_thirds`):**
For EVERY base `b >= 2` and EVERY exponent `a >= 0`,
`sum_{0 <= i < j <= a} 1 / (b^j - b^i) <= 10/3`. -/
theorem base_pow_H_le_ten_thirds (b : Nat) (hb : 2 ≤ b) (a : Nat) :
    Q.Le (geomHTotal b hb a) ⟨10, 3, by decide⟩ := by
  have h1 := geomHAsc_le_mul_tail b hb 0 a
  have h2 := Q.mul_le_mul_left (c := (⟨5, 3, by decide⟩ : Q)) (invPow2Tail_le 0 a)
  have h3 : Q.Le (Q.mul ⟨5, 3, by decide⟩ ⟨2, pow2 0, pow2_pos 0⟩) ⟨10, 3, by decide⟩ := by
    unfold Q.Le Q.mul pow2; decide
  exact Q.le_trans (Q.le_trans h1 h2) h3

/-- **Theorem 3 (`base_pow_H_lt_d`):**
For EVERY base `b >= 2` and EVERY exponent `a >= 0`,
`sum_{0 <= i < j <= a} 1 / (b^j - b^i) < a + 1`.
In particular, NO prime power `p^a` satisfies `H(p^a) > d(p^a)`. -/
theorem base_pow_H_lt_d (b : Nat) (hb : 2 ≤ b) (a : Nat) :
    Q.Lt (geomHTotal b hb a) (Q.ofNat (a + 1)) := by
  match a with
  | 0 =>
    unfold geomHTotal geomHAsc Q.zero Q.ofNat Q.Lt; decide
  | 1 =>
    have h2 : Q.Le (geomRowSum b hb 0 1) (Q.ofNat 1) := by
      change (Q.add (Q.inv (b ^ 1 - b ^ 0) (by simp; omega)) Q.zero).Le (Q.ofNat 1)
      unfold Q.add Q.inv Q.zero Q.ofNat Q.Le
      dsimp only
      simp only [Nat.pow_zero, Nat.pow_one, Nat.one_mul, Nat.zero_mul,
        Nat.add_zero, Nat.mul_one]
      omega
    have h3 : Q.Le (geomHTotal b hb 1) (Q.ofNat 1) := by
      unfold geomHTotal geomHAsc
      have hz : Q.Le (Q.add (geomRowSum b hb 0 1) Q.zero) (geomRowSum b hb 0 1) := by
        unfold Q.Le Q.add Q.zero; simp
      exact Q.le_trans hz h2
    exact Q.lt_of_le_of_lt h3 (by unfold Q.Lt Q.ofNat; decide)
  | 2 =>
    have hrow0 : Q.Le (geomRowSum b hb 0 2) (Q.mul (Q.inv (pow2 0) (pow2_pos 0)) ⟨5, 3, by decide⟩) :=
      Q.le_trans (geomRowSum_le_mersenne b hb 0 2) (Q.mul_le_mul_left (mersenneSum_le_five_thirds 2))
    have hrow1 : Q.Le (geomRowSum b hb 1 1) (Q.mul (Q.inv (pow2 1) (pow2_pos 1)) ⟨5, 3, by decide⟩) :=
      Q.le_trans (geomRowSum_le_mersenne b hb 1 1) (Q.mul_le_mul_left (mersenneSum_le_five_thirds 1))
    have htot : Q.Le (geomHTotal b hb 2)
        (Q.add (Q.mul (Q.inv (pow2 0) (pow2_pos 0)) ⟨5, 3, by decide⟩)
          (Q.mul (Q.inv (pow2 1) (pow2_pos 1)) ⟨5, 3, by decide⟩)) := by
      unfold geomHTotal geomHAsc
      have hz : Q.Le (Q.add (geomRowSum b hb 1 1) Q.zero) (geomRowSum b hb 1 1) := by
        unfold Q.Le Q.add Q.zero; simp
      exact Q.add_le_add hrow0 (Q.le_trans hz hrow1)
    have hlt : Q.Lt
        (Q.add (Q.mul (Q.inv (pow2 0) (pow2_pos 0)) ⟨5, 3, by decide⟩)
          (Q.mul (Q.inv (pow2 1) (pow2_pos 1)) ⟨5, 3, by decide⟩))
        (Q.ofNat 3) := by
      unfold Q.Lt Q.add Q.mul Q.inv Q.ofNat
      dsimp only
      decide
    exact Q.lt_of_le_of_lt htot hlt
  | a' + 3 =>
    have hle := base_pow_H_le_ten_thirds b hb (a' + 3)
    have hlt : Q.Lt ⟨10, 3, by decide⟩ (Q.ofNat (a' + 4)) := by
      unfold Q.Lt Q.ofNat; dsimp only; omega
    exact Q.lt_of_le_of_lt hle hlt

end OeisA330076
