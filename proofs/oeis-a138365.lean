import OMAStatements.S_oeis_a138365

open PowerSeries OMA.S_oeis_a138365

-- Cross-multiplied g.f. identity, coefficientwise: with q = 1 - C 10 * (X^1 + X^2) + X^3
-- the identity is f n - 10 f (n-1) - 10 f (n-2) + f (n-3) = [n = 1] * 10 - [n = 2],
-- so split off n < 4 and close the general case by the recurrence of b.
theorem OMA.solution : type_of% @OMA.S_oeis_a138365.main := by
  ext (_ | _ | _ | _ | n) <;> simp only [show (X + 1 : ℤ⟦X⟧) * (X ^ 2 - 11 * X + 1) = 1 - C 10 * (X ^ 1 + X ^ 2) + X ^ 3 by simp; ring,
    show -X * (X - 10 : ℤ⟦X⟧) = C 10 * X ^ 1 - X ^ 2 by simp; ring,
    mul_sub, mul_add, map_add, map_sub, ← mul_assoc, coeff_mul_X_pow', coeff_C, coeff_mul_C] <;> simp [a, b]; ring
