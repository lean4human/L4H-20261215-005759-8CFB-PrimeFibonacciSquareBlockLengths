import Target
import FibonacciMatrix

namespace FibonacciBlock

theorem endpoints (i k : ℕ) (hi : 1 ≤ i) :
    fibBlock i k + Nat.fib (i-1) * Nat.fib i = Nat.fib (i+k-1) * Nat.fib (i+k) := by
  induction k with
  | zero => simp [fibBlock]
  | succ k ih =>
    have h : i+k-1+1 = i+k := by omega
    have h' : i+k-1+2 = i+(k+1) := by omega
    have recur : Nat.fib (i+(k+1)) = Nat.fib (i+k) + Nat.fib (i+k-1) := by
      simpa only [h, h', Nat.add_comm] using (Nat.fib_add_two (n := i+k-1))
    rw [show fibBlock i (k+1) = fibBlock i k + Nat.fib (i+k)^2 by
      simp only [fibBlock, Finset.sum_range_succ]]
    rw [show i+(k+1)-1 = i+k by omega, recur]
    calc
      _ = (fibBlock i k + Nat.fib (i-1) * Nat.fib i) + Nat.fib (i+k)^2 := by ac_rfl
      _ = _ := by rw [ih]; ring

private theorem divides_of_endpoints_zero (p i : ℕ) (hi : 1 ≤ i)
    (left : (Nat.fib (i-1) : ZMod p) * (Nat.fib i : ZMod p) = 0)
    (right : (Nat.fib (i+p-1) : ZMod p) * (Nat.fib (i+p) : ZMod p) = 0) :
    p ∣ fibBlock i p := by
  have h := congrArg (fun x : ℕ => (x : ZMod p)) (endpoints i p hi)
  push_cast at h
  rw [left, right, add_zero] at h
  exact (ZMod.natCast_eq_zero_iff _ _).mp h

theorem prime_case (p : ℕ) (hp : p.Prime) : hasBlock p := by
  by_cases h2 : p = 2
  · subst p
    exact ⟨by decide, 1, by decide, by decide⟩
  by_cases h5 : p = 5
  · subst p
    exact ⟨by decide, 1, by decide, by decide⟩
  let A := step (ZMod p)
  have square : A*A = A+1 := by simpa only [pow_two] using step_square (ZMod p)
  rcases step_prime_power p hp h2 h5 with eq|eq
  · have inverse : A*(A-1) = 1 := by rw [mul_sub, mul_one, square, add_sub_cancel_left]
    have period : A^(p-1) = 1 := calc
      A^(p-1) = A^(p-1)*(A*(A-1)) := by rw [inverse,mul_one]
      _ = A^p*(A-1) := by rw [← mul_assoc, ← pow_succ, show p-1+1=p by have := hp.pos; omega]
      _ = 1 := by change (step (ZMod p))^p*(A-1) = 1; rw [eq]; exact inverse
    have hi : 1 ≤ p-1 := by have := hp.two_le; omega
    refine ⟨hp.one_le, p-1, hi, divides_of_endpoints_zero p (p-1) hi ?_ ?_⟩
    · have h := (step_entries (ZMod p) (p-1)).2
      change (A^(p-1)) 0 1 = _ at h
      rw [period, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)] at h
      rw [←h, mul_zero]
    · have h := (step_entries (ZMod p) (p-1+p-1)).2
      change (A^(p-1+p-1)) 0 1 = _ at h
      rw [show p-1+p-1 = (p-1)+(p-1) by have := hp.pos; omega, pow_add,
        period, one_mul, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)] at h
      rw [show p-1+p-1 = (p-1)+(p-1) by have := hp.pos; omega, ←h, zero_mul]
  · have flip : A^(p+1) = -1 := by
      rw [pow_succ, show A^p = 1-A from eq, sub_mul, one_mul, square]
      abel
    have h := (step_entries (ZMod p) (p+1)).2
    change (A^(p+1)) 0 1 = _ at h
    rw [flip, Matrix.neg_apply, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), neg_zero] at h
    refine ⟨hp.one_le, 1, le_rfl, divides_of_endpoints_zero p 1 le_rfl (by simp) ?_⟩
    rw [Nat.add_comm 1 p, ←h, mul_zero]

end FibonacciBlock
