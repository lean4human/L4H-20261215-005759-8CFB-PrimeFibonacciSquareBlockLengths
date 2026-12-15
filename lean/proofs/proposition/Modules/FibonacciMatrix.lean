import Mathlib

namespace FibonacciBlock

open Matrix

def step (R : Type*) [Zero R] [One R] : Matrix (Fin 2) (Fin 2) R :=
  !![1, 1; 1, 0]

theorem step_entries (R : Type*) [Ring R] (n : ℕ) :
    ((step R)^n) 0 0 = (Nat.fib (n+1) : R) ∧
    ((step R)^n) 0 1 = (Nat.fib n : R) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    change ((step R)^n) 0 0 * 1 + ((step R)^n) 0 1 * 1 = (Nat.fib (n+2) : R) ∧
      ((step R)^n) 0 0 * 1 + ((step R)^n) 0 1 * 0 = (Nat.fib (n+1) : R)
    rw [ih.1, ih.2, Nat.fib_add_two (n:=n), Nat.cast_add]
    simp [add_comm]

theorem step_square (R : Type*) [Ring R] :
    (step R)^2 = step R + 1 := by
  rw [pow_two, step, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.one_apply, Matrix.add_apply]

private theorem doubled_step_square (R : Type*) [CommRing R] :
    ((2 : R) • step R - 1)^2 = (5 : R) • (1 : Matrix (Fin 2) (Fin 2) R) := by
  have hb : (2 : R) • step R - 1 = !![1, 2; 2, -1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.one_apply, step]
  rw [hb, pow_two, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.one_apply]

theorem step_prime_power (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h5 : p ≠ 5) :
    (step (ZMod p))^p = step (ZMod p) ∨
    (step (ZMod p))^p = 1 - step (ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  let A := step (ZMod p)
  let B := (2 : ZMod p) • A - 1
  let k := (p-1)/2
  let q : ZMod p := 5^k
  have hpodd := hp.odd_of_ne_two h2
  have hodd : p = 2*k+1 := by
    obtain ⟨v, hv⟩ := hpodd
    dsimp [k]
    omega
  have hB : B^2 = (5 : ZMod p) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) :=
    doubled_step_square _
  have hfrob : (2 : ZMod p) • A^p = B^p + 1 := by
    have he := (Commute.one_right B).add_pow_prime_eq' hp
    have hcast : (p : Matrix (Fin 2) (Fin 2) (ZMod p)) = 0 := by
      simp
    rw [hcast, zero_mul, add_zero, one_pow] at he
    have hBA : B + 1 = (2 : ZMod p) • A := sub_add_cancel _ _
    rw [hBA, smul_pow, ZMod.pow_card] at he
    exact he
  have hBpow : B^p = q • B := by
    calc
      B^p = (B^2)^k * B := by rw [← pow_mul, ← pow_succ, ← hodd]
      _ = q • B := by rw [hB, smul_pow, one_pow, smul_mul_assoc, one_mul]
  have hnz (m : ℕ) (hmp : Nat.Prime m) (hne : p ≠ m) : (m : ZMod p) ≠ 0 := by
    intro h
    rcases (Nat.dvd_prime hmp).mp ((ZMod.natCast_eq_zero_iff m p).mp h) with eq | eq
    · exact hp.ne_one eq
    · exact hne eq
  have h2nz : (2 : ZMod p) ≠ 0 := hnz 2 Nat.prime_two h2
  have h5nz : (5 : ZMod p) ≠ 0 := hnz 5 (by decide) h5
  have hq : q^2 = (1 : ZMod p)^2 := by
    change ((5 : ZMod p)^k)^2 = (1 : ZMod p)^2
    rw [← pow_mul, show k*2 = p-1 by omega, one_pow]
    exact ZMod.pow_card_sub_one_eq_one h5nz
  have eqScaled : (2 : ZMod p) • A^p = q • B + 1 := hfrob.trans (by rw [hBpow])
  have cancel (X Y : Matrix (Fin 2) (Fin 2) (ZMod p))
      (h : (2 : ZMod p) • X = (2 : ZMod p) • Y) : X = Y := by
    ext i j
    exact mul_left_cancel₀ h2nz (congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod p) => M i j) h)
  rcases eq_or_eq_neg_of_sq_eq_sq q 1 hq with plus | minus
  · left
    apply cancel
    rw [eqScaled, plus, one_smul]
    exact sub_add_cancel _ _
  · right
    apply cancel
    rw [eqScaled, minus, neg_smul, one_smul]
    change -((2 : ZMod p) • A - 1) + 1 = (2 : ZMod p) • (1-A)
    simp only [two_smul]
    abel

end FibonacciBlock
