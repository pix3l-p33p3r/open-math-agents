import OMAReductions.R_aist_hebbian_antihebbian_global_stability_R1

/-!
# Equilibria of the Hebbian/anti-Hebbian network have orthonormal filters

Let `(W, M)` be an equilibrium of both equations with `M` positive definite and `τ ≠ 0`.
The first equation gives `M⁻¹WA = W`. Substituting into the second, `M⁻¹WAWᵀM⁻¹ = M`
becomes `WWᵀM⁻¹ = M`. As `M` is symmetric, `(M⁻¹W)ᵀ = WᵀM⁻¹`, hence
`(M⁻¹W)(M⁻¹W)ᵀ = M⁻¹(WWᵀM⁻¹) = M⁻¹M = 1`.

Credit: @pix3l-p33p3r
-/

open Matrix

theorem OMA.solution : OMA.R_aist_hebbian_antihebbian_global_stability_R1.H1 := by
  intro k n τ A W M hτ hM hW hMeq
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  have hMT : Mᵀ = M := (Matrix.isHermitian_iff_isSymm.mp hM.isHermitian).eq
  have h1 : M⁻¹ * W * A = W := by
    have h : (2 : ℝ) • (M⁻¹ * W * A - W) = 0 := hW
    exact sub_eq_zero.mp ((Ne.isUnit (two_ne_zero : (2 : ℝ) ≠ 0)).smul_eq_zero.mp h)
  have h2 : W * Wᵀ * M⁻¹ = M := by
    have h : τ⁻¹ • (M⁻¹ * W * A * Wᵀ * M⁻¹ - M) = 0 := hMeq
    have h' : M⁻¹ * W * A * Wᵀ * M⁻¹ = M :=
      sub_eq_zero.mp ((Ne.isUnit (inv_ne_zero hτ)).smul_eq_zero.mp h)
    rwa [h1] at h'
  calc M⁻¹ * W * (M⁻¹ * W)ᵀ = M⁻¹ * (W * Wᵀ * M⁻¹) := by
        rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hMT]
        simp only [Matrix.mul_assoc]
    _ = M⁻¹ * M := by rw [h2]
    _ = 1 := Matrix.nonsing_inv_mul M hdet
