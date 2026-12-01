import OMAReductions.R_aist_border_rank_3x3_matrix_multiplication_R2

/-!
# The degeneration principle for `⟨3,3,3⟩`

Let `∑_l a_l ⊗ b_l ⊗ c_l = t^h (⟨3,3,3⟩ + t E(t))` coordinatewise in `ℂ[t]`. For `t ≠ 0`,
evaluating at `t` and dividing the first factor by `t^h` writes `T(t) = ⟨3,3,3⟩ + t E(t)` as a
sum of `r` decomposable tensors, so `T(t)` has rank at most `r`. Each coordinate of `T(t)` is a
polynomial in `t`, hence continuous, so `T(t) → T(0) = ⟨3,3,3⟩` as `t → 0`; along `t ≠ 0` (a
filter that is not trivial in `ℂ`) the limit lies in the closure of the tensors of rank at
most `r`.

Credit: @pix3l-p33p3r
-/

open OMA.S_aist_border_rank_3x3_matrix_multiplication

theorem OMA.solution : OMA.R_aist_border_rank_3x3_matrix_multiplication_R2.H1 := by
  intro r h a b c E hE
  have hmem : ∀ t : ℂ, t ≠ 0 →
      (fun p q s => matMul p q s + t * (E p q s).eval t : Tensor) ∈ RankLE r := by
    intro t ht
    have hth : t ^ h ≠ 0 := pow_ne_zero h ht
    refine ⟨fun l p => (a l p).eval t / t ^ h, fun l q => (b l q).eval t,
      fun l s => (c l s).eval t, fun p q s => ?_⟩
    show matMul p q s + t * (E p q s).eval t =
      ∑ l : Fin r, (a l p).eval t / t ^ h * (b l q).eval t * (c l s).eval t
    have h1 := congrArg (Polynomial.eval t) (hE p q s)
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_add] at h1
    have hsum : ∑ l : Fin r, (a l p).eval t / t ^ h * (b l q).eval t * (c l s).eval t =
        (∑ l : Fin r, (a l p).eval t * (b l q).eval t * (c l s).eval t) / t ^ h := by
      rw [div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      ring
    rw [hsum, h1, mul_div_cancel_left₀ _ hth]
  have htend : Filter.Tendsto
      (fun t : ℂ => (fun p q s => matMul p q s + t * (E p q s).eval t : Tensor))
      (nhdsWithin 0 {0}ᶜ) (nhds matMul) := by
    rw [tendsto_pi_nhds]
    intro p
    rw [tendsto_pi_nhds]
    intro q
    rw [tendsto_pi_nhds]
    intro s
    have hc : Continuous fun t : ℂ => matMul p q s + t * (E p q s).eval t :=
      continuous_const.add (continuous_id.mul (E p q s).continuous)
    have hlim := hc.tendsto 0
    simp only [zero_mul, add_zero] at hlim
    exact tendsto_nhdsWithin_of_tendsto_nhds hlim
  exact mem_closure_of_tendsto htend (eventually_nhdsWithin_of_forall fun t ht => hmem t ht)
