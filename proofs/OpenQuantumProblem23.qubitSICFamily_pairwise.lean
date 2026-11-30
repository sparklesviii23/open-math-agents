import FormalConjectures.OpenQuantumProblems.«23»

/-! Expand the four coordinates and normalize the remaining even powers of square roots. -/

open OpenQuantumProblem23 Complex Real

theorem OMA.solution : type_of% @OpenQuantumProblem23.qubitSICFamily_pairwise := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp at h <;>
    simp [overlapSq, qubitSICFamily, vec2, normSq_apply, sq, ω, sicOverlapSq] <;>
    ring_nf <;>
    norm_num [tetraA, tetraB, sq_sqrt, div_pow, mul_pow] <;> ring_nf <;>
    norm_num [sq_sqrt, show ∀ x : ℝ, x ^ 4 = (x ^ 2) ^ 2 from (pow_mul · 2 2)]
