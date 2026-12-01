import OMAReductions.R_aist_rank_4x4_matrix_multiplication_char0_R1

/-!
# The structure tensor of matrix multiplication

For each first index pair `p = (a, b)`, only the second pair `q = (b, k)` can satisfy the
Kronecker conditions, which leaves `[i = a] A_(a,b) B_(b,k)`; summing over `p` then keeps
only `a = i`, which is `∑ j, A i j * B j k = (A * B) i k`.

Credit: @pix3l-p33p3r
-/

theorem OMA.solution : OMA.R_aist_rank_4x4_matrix_multiplication_char0_R1.H1 := by
  intro n A B i k
  rw [Matrix.mul_apply]
  symm
  calc ∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n,
          (if p.2 = q.1 ∧ q.2 = k ∧ i = p.1 then (1 : ℚ) else 0) * (A p.1 p.2 * B q.1 q.2)
      = ∑ p : Fin n × Fin n, (if i = p.1 then A p.1 p.2 * B p.2 k else 0) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_eq_single (p.2, k)]
        · by_cases h : i = p.1
          · simp [h]
          · simp [h]
        · intro q _ hq
          have hne : ¬ (p.2 = q.1 ∧ q.2 = k ∧ i = p.1) := by
            rintro ⟨h1, h2, -⟩
            exact hq (Prod.ext h1.symm h2)
          rw [if_neg hne, zero_mul]
        · intro h
          exact absurd (Finset.mem_univ _) h
    _ = ∑ j : Fin n, A i j * B j k := by
        rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
        · simp
        · intro a _ ha
          refine Finset.sum_eq_zero fun b _ => ?_
          exact if_neg (Ne.symm ha)
        · intro h
          exact absurd (Finset.mem_univ _) h
