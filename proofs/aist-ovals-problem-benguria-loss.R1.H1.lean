import OMAReductions.R_aist_ovals_problem_benguria_loss_R1

/-!
# Vector Wirtinger inequality on `ℝ / 2πℤ`

Every smooth `2π`-periodic map `Ψ : ℝ → ℝ^m` with `∫_0^{2π} Ψ = 0` satisfies
`∫_0^{2π} ‖Ψ‖² ≤ ∫_0^{2π} ‖Ψ'‖²`.

Since `‖Ψ‖² = ∑ᵢ Ψᵢ²` and `‖Ψ'‖² = ∑ᵢ (Ψᵢ')²`, it suffices to treat one coordinate: a real
`2π`-periodic function `u` with continuous derivative `u'` and `∫_0^{2π} u = 0`. Let `cₙ(·)` be
the Fourier coefficients on `(0, 2π]`.
* `c₀(u) = (2π)⁻¹ ∫_0^{2π} u = 0`.
* For `n ≠ 0`, integration by parts (`fourierCoeffOn_of_hasDerivAt`) with `u(2π) = u(0)` gives
  `cₙ(u) = cₙ(u') / (i n)`, so `|cₙ(u)| ≤ |n| |cₙ(u)| = |cₙ(u')|`.
Parseval's identity (`hasSum_sq_fourierCoeffOn`) gives `∑ |cₙ(u)|² = (2π)⁻¹ ∫ u²` and
`∑ |cₙ(u')|² = (2π)⁻¹ ∫ u'²`, and comparing the two series term by term gives `∫ u² ≤ ∫ u'²`.

Credit: @pix3l-p33p3r
-/

open MeasureTheory

namespace OMA.BenguriaLossWirtinger

/-- A continuous function is square integrable on `(0, 2π]`. -/
theorem memLp_two_of_continuous {g : ℝ → ℂ} (hg : Continuous g) :
    MemLp g 2 (volume.restrict (Set.Ioc 0 (2 * Real.pi))) := by
  have hK : IsCompact (Set.Icc (0 : ℝ) (2 * Real.pi)) := isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  exact MemLp.of_bound hg.aestronglyMeasurable C
    (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => hC x (Set.Ioc_subset_Icc_self hx))

/-- Scalar Wirtinger inequality: a real `2π`-periodic function `u` with continuous derivative `u'`
and mean zero on `[0, 2π]` satisfies `∫_0^{2π} u² ≤ ∫_0^{2π} u'²`. -/
theorem scalar_wirtinger {u u' : ℝ → ℝ} (hu : ∀ x, HasDerivAt u (u' x) x)
    (hu' : Continuous u') (hper : Function.Periodic u (2 * Real.pi))
    (hmean : ∫ s in (0 : ℝ)..2 * Real.pi, u s = 0) :
    ∫ s in (0 : ℝ)..2 * Real.pi, u s ^ 2 ≤ ∫ s in (0 : ℝ)..2 * Real.pi, u' s ^ 2 := by
  have hab : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have huc : Continuous u := continuous_iff_continuousAt.2 fun x => (hu x).continuousAt
  have hfc : Continuous fun x => (u x : ℂ) := Complex.continuous_ofReal.comp huc
  have hf'c : Continuous fun x => (u' x : ℂ) := Complex.continuous_ofReal.comp hu'
  have hle : ∀ n : ℤ, ‖fourierCoeffOn hab (fun x => (u x : ℂ)) n‖ ^ 2 ≤
      ‖fourierCoeffOn hab (fun x => (u' x : ℂ)) n‖ ^ 2 := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · have h0 : fourierCoeffOn hab (fun x => (u x : ℂ)) 0 = 0 := by
        simp_rw [fourierCoeffOn_eq_integral, neg_zero, fourier_zero, one_smul,
          intervalIntegral.integral_ofReal, hmean, Complex.ofReal_zero, smul_zero]
      rw [h0, norm_zero]
      exact pow_le_pow_left₀ le_rfl (norm_nonneg _) 2
    · have hd := fourierCoeffOn_of_hasDerivAt hab hn (fun x _ => (hu x).ofReal_comp)
        (hf'c.intervalIntegrable _ _)
      have hend : u (2 * Real.pi) = u 0 := by
        have h := hper 0
        rwa [zero_add] at h
      simp only [hend, sub_self, mul_zero, zero_sub, Complex.ofReal_zero, sub_zero] at hd
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have hn0 : |(n : ℝ)| ≠ 0 := abs_ne_zero.mpr (Int.cast_ne_zero.mpr hn)
      have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
      have hnorm : ‖fourierCoeffOn hab (fun x => (u x : ℂ)) n‖ * |(n : ℝ)| =
          ‖fourierCoeffOn hab (fun x => (u' x : ℂ)) n‖ := by
        rw [hd]
        simp only [norm_mul, norm_div, norm_one, norm_neg, Complex.norm_real, Complex.norm_I,
          Complex.norm_intCast, Complex.norm_ofNat, Real.norm_eq_abs, abs_mul, abs_two,
          abs_of_pos Real.pi_pos, mul_one]
        first
          | (field_simp; done)
          | (field_simp; ring)
          | (rw [div_mul_eq_mul_div, one_mul, div_mul_eq_mul_div,
              div_eq_iff (mul_ne_zero (mul_ne_zero two_ne_zero hpi) hn0)]; ring)
      have h1 : ‖fourierCoeffOn hab (fun x => (u x : ℂ)) n‖ ≤
          ‖fourierCoeffOn hab (fun x => (u' x : ℂ)) n‖ :=
        calc ‖fourierCoeffOn hab (fun x => (u x : ℂ)) n‖
            = ‖fourierCoeffOn hab (fun x => (u x : ℂ)) n‖ * 1 := (mul_one _).symm
          _ ≤ ‖fourierCoeffOn hab (fun x => (u x : ℂ)) n‖ * |(n : ℝ)| :=
            mul_le_mul_of_nonneg_left hn1 (norm_nonneg _)
          _ = ‖fourierCoeffOn hab (fun x => (u' x : ℂ)) n‖ := hnorm
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hineq := hasSum_le hle (hasSum_sq_fourierCoeffOn hab (memLp_two_of_continuous hfc))
    (hasSum_sq_fourierCoeffOn hab (memLp_two_of_continuous hf'c))
  simp only [smul_eq_mul] at hineq
  have hAB := le_of_mul_le_mul_left hineq (inv_pos.mpr (by linarith))
  simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using hAB

/-- The `i`-th coordinate of a differentiable curve in `ℝ^m` has derivative the `i`-th coordinate
of the derivative. -/
theorem hasDerivAt_coord {m : ℕ} {Ψ : ℝ → EuclideanSpace ℝ (Fin m)} (hΨ : Differentiable ℝ Ψ)
    (i : Fin m) (s : ℝ) : HasDerivAt (fun t => Ψ t i) (deriv Ψ s i) s := by
  have h := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (Ψ s) i).comp_hasDerivAt s (hΨ s).hasDerivAt
  first
    | exact h
    | simpa [Function.comp_def] using h

/-- Each coordinate of a continuous curve in `ℝ^m` with mean zero has mean zero. -/
theorem integral_coord_eq_zero {m : ℕ} {Ψ : ℝ → EuclideanSpace ℝ (Fin m)} (hΨ : Continuous Ψ)
    (hmean : (∫ s in (0 : ℝ)..2 * Real.pi, Ψ s) = 0) (i : Fin m) :
    ∫ s in (0 : ℝ)..2 * Real.pi, Ψ s i = 0 := by
  have h := ContinuousLinearMap.intervalIntegral_comp_comm (EuclideanSpace.proj (𝕜 := ℝ) i)
    (hΨ.intervalIntegrable 0 (2 * Real.pi) : IntervalIntegrable Ψ volume 0 (2 * Real.pi))
  rw [hmean, map_zero] at h
  first
    | exact h
    | simpa using h

/-- `∫ ‖g‖²` is the sum of the coordinate integrals `∫ gᵢ²`. -/
theorem integral_norm_sq_eq_sum {m : ℕ} (g : ℝ → EuclideanSpace ℝ (Fin m))
    (hg : ∀ i, Continuous fun s => g s i) :
    ∫ s in (0 : ℝ)..2 * Real.pi, ‖g s‖ ^ 2 = ∑ i, ∫ s in (0 : ℝ)..2 * Real.pi, g s i ^ 2 := by
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  exact intervalIntegral.integral_finsetSum fun i _ => ((hg i).pow 2).intervalIntegrable _ _

end OMA.BenguriaLossWirtinger

theorem OMA.solution : OMA.R_aist_ovals_problem_benguria_loss_R1.H1 := by
  intro m Ψ hΨ hper hmean
  have hΨd : Differentiable ℝ Ψ := (contDiff_infty_iff_deriv.mp hΨ).1
  have hΨ' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (deriv Ψ) := (contDiff_infty_iff_deriv.mp hΨ).2
  have hc : ∀ i, Continuous fun s => Ψ s i := fun i => (contDiff_euclidean.mp hΨ i).continuous
  have hc' : ∀ i, Continuous fun s => deriv Ψ s i := fun i =>
    (contDiff_euclidean.mp hΨ' i).continuous
  rw [OMA.BenguriaLossWirtinger.integral_norm_sq_eq_sum Ψ hc,
    OMA.BenguriaLossWirtinger.integral_norm_sq_eq_sum (deriv Ψ) hc']
  refine Finset.sum_le_sum fun i _ => ?_
  exact OMA.BenguriaLossWirtinger.scalar_wirtinger
    (OMA.BenguriaLossWirtinger.hasDerivAt_coord hΨd i) (hc' i)
    (fun t => congrArg (fun v : EuclideanSpace ℝ (Fin m) => v i) (hper t))
    (OMA.BenguriaLossWirtinger.integral_coord_eq_zero hΨd.continuous hmean i)
