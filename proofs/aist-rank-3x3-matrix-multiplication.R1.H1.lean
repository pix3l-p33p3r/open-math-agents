import OMAReductions.R_aist_rank_3x3_matrix_multiplication_R1

/-!
# Brent's equations give a bilinear algorithm

Expanding the product of the two linear forms, the `r`-th product contributes
`A_(a,b) B_(c,d) u_r(a,b) v_r(c,d) w_r(k,i)` to the entry `(i, k)`. Summing over `r` first,
Brent's equations replace `∑_r u_r(a,b) v_r(c,d) w_r(k,i)` by `[b = c][d = k][i = a]`. For each
`(a, b)` only `(c, d) = (b, k)` survives, which leaves `[i = a] A_(a,b) B_(b,k)`, and summing over
`(a, b)` keeps `a = i`: this is `∑ j, A i j * B j k = (A * B) i k`.

Credit: @pix3l-p33p3r
-/

theorem OMA.solution : OMA.R_aist_rank_3x3_matrix_multiplication_R1.H1 := by
  intro R u v w hB A B i k
  symm
  calc ∑ r : Fin R, w r k i * (∑ p : Fin 3 × Fin 3, u r p.1 p.2 * A p.1 p.2) *
          (∑ p : Fin 3 × Fin 3, v r p.1 p.2 * B p.1 p.2)
      = ∑ r : Fin R, ∑ p : Fin 3 × Fin 3, ∑ q : Fin 3 × Fin 3,
          A p.1 p.2 * B q.1 q.2 * (u r p.1 p.2 * v r q.1 q.2 * w r k i) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        ring
    _ = ∑ p : Fin 3 × Fin 3, ∑ r : Fin R, ∑ q : Fin 3 × Fin 3,
          A p.1 p.2 * B q.1 q.2 * (u r p.1 p.2 * v r q.1 q.2 * w r k i) :=
        Finset.sum_comm
    _ = ∑ p : Fin 3 × Fin 3, ∑ q : Fin 3 × Fin 3, ∑ r : Fin R,
          A p.1 p.2 * B q.1 q.2 * (u r p.1 p.2 * v r q.1 q.2 * w r k i) :=
        Finset.sum_congr rfl fun p _ => Finset.sum_comm
    _ = ∑ p : Fin 3 × Fin 3, ∑ q : Fin 3 × Fin 3,
          A p.1 p.2 * B q.1 q.2 * (if p.2 = q.1 ∧ q.2 = k ∧ i = p.1 then 1 else 0) := by
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        rw [← Finset.mul_sum, hB]
    _ = ∑ p : Fin 3 × Fin 3, (if i = p.1 then A p.1 p.2 * B p.2 k else 0) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_eq_single (p.2, k)]
        · by_cases h : i = p.1
          · simp [h]
          · simp [h]
        · intro q _ hq
          have hne : ¬ (p.2 = q.1 ∧ q.2 = k ∧ i = p.1) := by
            rintro ⟨h1, h2, -⟩
            exact hq (Prod.ext h1.symm h2)
          rw [if_neg hne, mul_zero]
        · intro h
          exact absurd (Finset.mem_univ _) h
    _ = (A * B) i k := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single i]
        · simp
        · intro a _ ha
          refine Finset.sum_eq_zero fun b _ => ?_
          exact if_neg (Ne.symm ha)
        · intro h
          exact absurd (Finset.mem_univ _) h
