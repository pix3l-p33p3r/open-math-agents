import OMAStatements.S_mo_413077
import Mathlib.Algebra.Module.PID
import Mathlib.Algebra.Module.Injective
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Data.Fin.Tuple.Basic

open scoped DirectSum

namespace OMA.Proof_mo_413077

universe u v w

/-- A module `M` over a commutative ring `R` splits into a finite direct sum of cyclic modules. -/
private def SplitsIntoCyclic (R : Type u) [CommRing R]
    (M : Type v) [AddCommGroup M] [Module R M] : Prop :=
  ∃ (n : ℕ) (I : Fin n → Ideal R), Nonempty (M ≃ₗ[R] ⨁ i, R ⧸ I i)

private lemma splitsIntoCyclic_of_equiv {R : Type u} [CommRing R]
    {M : Type v} [AddCommGroup M] [Module R M]
    {N : Type w} [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) (h : SplitsIntoCyclic R N) : SplitsIntoCyclic R M := by
  rcases h with ⟨n, I, ⟨e'⟩⟩
  exact ⟨n, I, ⟨e.trans e'⟩⟩

private lemma splitsIntoCyclic_of_subsingleton {R : Type u} [CommRing R]
    (M : Type v) [AddCommGroup M] [Module R M] [Subsingleton M] :
    SplitsIntoCyclic R M := by
  refine ⟨0, Fin.elim0, ⟨?_⟩⟩
  exact
    { toFun := fun _ => 0
      invFun := fun _ => 0
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _
      map_add' := fun _ _ => by simp
      map_smul' := fun _ _ => by simp }

private lemma splitsIntoCyclic_cyclic {R : Type u} [CommRing R] (I : Ideal R) :
    SplitsIntoCyclic R (R ⧸ I) := by
  refine ⟨1, fun _ => I, ⟨?_⟩⟩
  let e1 : (R ⧸ I) ≃ₗ[R] (Fin 1 → R ⧸ I) :=
    { toFun := fun x _ => x
      invFun := fun f => f 0
      left_inv := fun _ => rfl
      right_inv := fun f => by ext i; fin_cases i; rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact e1.trans (DirectSum.linearEquivFunOnFintype R (Fin 1) (fun _ => R ⧸ I)).symm

private lemma splitsIntoCyclic_prod {R : Type u} [CommRing R]
    {M₁ : Type v} [AddCommGroup M₁] [Module R M₁]
    {M₂ : Type w} [AddCommGroup M₂] [Module R M₂]
    (h₁ : SplitsIntoCyclic R M₁) (h₂ : SplitsIntoCyclic R M₂) :
    SplitsIntoCyclic R (M₁ × M₂) := by
  rcases h₁ with ⟨n₁, I₁, ⟨e₁⟩⟩
  rcases h₂ with ⟨n₂, I₂, ⟨e₂⟩⟩
  let I : Fin (n₁ + n₂) → Ideal R := Fin.append I₁ I₂
  refine ⟨n₁ + n₂, I, ⟨?_⟩⟩
  let f₁ : M₁ ≃ₗ[R] (∀ i : Fin n₁, R ⧸ I₁ i) :=
    e₁.trans (DirectSum.linearEquivFunOnFintype R (Fin n₁) (fun i => R ⧸ I₁ i))
  let f₂ : M₂ ≃ₗ[R] (∀ j : Fin n₂, R ⧸ I₂ j) :=
    e₂.trans (DirectSum.linearEquivFunOnFintype R (Fin n₂) (fun j => R ⧸ I₂ j))
  let eL : ∀ i : Fin n₁, (R ⧸ I₁ i) ≃ₗ[R] (R ⧸ I (Fin.castAdd n₂ i)) :=
    fun i => Submodule.quotEquivOfEq _ _ (by simp [I])
  let eR : ∀ j : Fin n₂, (R ⧸ I₂ j) ≃ₗ[R] (R ⧸ I (Fin.natAdd n₁ j)) :=
    fun j => Submodule.quotEquivOfEq _ _ (by simp [I])
  let g : ((∀ i : Fin n₁, R ⧸ I₁ i) × (∀ j : Fin n₂, R ⧸ I₂ j)) ≃ₗ[R]
      (∀ k : Fin (n₁ + n₂), R ⧸ I k) :=
    { toFun := fun p k => Fin.addCases (motive := fun k => R ⧸ I k)
        (fun i => eL i (p.1 i))
        (fun j => eR j (p.2 j)) k
      invFun := fun h =>
        (fun i => (eL i).symm (h (Fin.castAdd n₂ i)),
         fun j => (eR j).symm (h (Fin.natAdd n₁ j)))
      left_inv := fun p => by
        ext i
        · simp [Fin.addCases_left]
        · simp [Fin.addCases_right]
      right_inv := fun h => by
        funext k
        refine Fin.addCases (fun i => ?_) (fun j => ?_) k
        · simp [Fin.addCases_left]
        · simp [Fin.addCases_right]
      map_add' := fun p q => by
        funext k
        refine Fin.addCases (fun i => ?_) (fun j => ?_) k
        · simp [Fin.addCases_left]
        · simp [Fin.addCases_right]
      map_smul' := fun r p => by
        funext k
        refine Fin.addCases (fun i => ?_) (fun j => ?_) k
        · simp [Fin.addCases_left]
        · simp [Fin.addCases_right] }
  exact (f₁.prodCongr f₂).trans (g.trans (DirectSum.linearEquivFunOnFintype R (Fin (n₁ + n₂))
    (fun k => R ⧸ I k)).symm)

private lemma splitsIntoCyclic_of_surjective_ringHom {R : Type u} [CommRing R]
    {S : Type u} [CommRing S] (f : R →+* S) (hf : Function.Surjective f)
    {M : Type v} [AddCommGroup M] [Module R M] [Module S M]
    (hsmul : ∀ (r : R) (m : M), f r • m = r • m)
    (h : SplitsIntoCyclic S M) : SplitsIntoCyclic R M := by
  rcases h with ⟨n, K, ⟨e⟩⟩
  let I : Fin n → Ideal R := fun i => Ideal.comap f (K i)
  refine ⟨n, I, ⟨?_⟩⟩
  let e_fun : M ≃ₗ[S] (∀ i : Fin n, S ⧸ K i) :=
    e.trans (DirectSum.linearEquivFunOnFintype S (Fin n) (fun i => S ⧸ K i))
  have h_quot : ∀ i : Fin n, ∃ g : (S ⧸ K i) ≃ (R ⧸ I i),
      (∀ x y, g (x + y) = g x + g y) ∧
      (∀ (r : R) (x : S ⧸ K i), g (f r • x) = r • g x) := by
    intro i
    let ψ : R →+* S ⧸ K i := (Ideal.Quotient.mk (K i)).comp f
    have hψ_surj : Function.Surjective ψ := (Ideal.Quotient.mk_surjective).comp hf
    have hψ_ker : RingHom.ker ψ = I i := by
      ext r
      simp [ψ, I, Ideal.Quotient.eq_zero_iff_mem]
    let eR : (R ⧸ I i) ≃+* (S ⧸ K i) :=
      (Ideal.quotEquivOfEq hψ_ker.symm).trans (RingHom.quotientKerEquivOfSurjective hψ_surj)
    refine ⟨eR.symm.toEquiv, fun x y => eR.symm.map_add x y, fun r x => ?_⟩
    apply eR.injective
    change eR (eR.symm (f r • x)) = eR (r • eR.symm x)
    rw [eR.apply_symm_apply]
    have h1 : eR (r • eR.symm x) = eR (Ideal.Quotient.mk (I i) r * eR.symm x) := rfl
    rw [h1, map_mul, eR.apply_symm_apply]
    have h2 : eR (Ideal.Quotient.mk (I i) r) = Ideal.Quotient.mk (K i) (f r) := rfl
    rw [h2]
    rfl
  choose g hg_add hg_smul using h_quot
  let e_all : M ≃ₗ[R] (∀ i : Fin n, R ⧸ I i) :=
    { toFun := fun m i => g i (e_fun m i)
      invFun := fun v => e_fun.symm (fun i => (g i).symm (v i))
      left_inv := fun m => by
        dsimp only
        have hfun : (fun i => (g i).symm (g i (e_fun m i))) = e_fun m := by
          funext i; exact (g i).symm_apply_apply _
        rw [hfun, e_fun.symm_apply_apply]
      right_inv := fun v => by
        funext i
        dsimp only
        rw [e_fun.apply_symm_apply, (g i).apply_symm_apply]
      map_add' := fun x y => by
        funext i
        simp [hg_add]
      map_smul' := fun r m => by
        funext i
        change g i (e_fun (r • m) i) = r • g i (e_fun m i)
        rw [← hsmul r m, e_fun.map_smul]
        exact hg_smul i r (e_fun m i) }
  exact e_all.trans (DirectSum.linearEquivFunOnFintype R (Fin n) (fun i => R ⧸ I i)).symm

/-- Case 2a: Structure theorem for finitely generated modules over a PID. -/
private lemma splitsIntoCyclic_of_pid (R : Type u) [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] (M : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    SplitsIntoCyclic R M := by
  obtain ⟨n, ι, hfin, p, _, e, ⟨heqv⟩⟩ := Module.equiv_free_prod_directSum R M
  have hfree : SplitsIntoCyclic R (Fin n →₀ R) := by
    refine ⟨n, fun _ => ⊥, ⟨?_⟩⟩
    let eq1 : (Fin n →₀ R) ≃ₗ[R] (Fin n → R) := Finsupp.linearEquivFunOnFinite R R (Fin n)
    let eq2 : R ≃ₗ[R] (R ⧸ (⊥ : Ideal R)) := (Submodule.quotEquivOfEqBot ⊥ rfl).symm
    let eq3 : (Fin n → R) ≃ₗ[R] (∀ _ : Fin n, R ⧸ (⊥ : Ideal R)) :=
      LinearEquiv.piCongrRight (fun _ => eq2)
    exact eq1.trans (eq3.trans (DirectSum.linearEquivFunOnFintype R (Fin n)
      (fun _ => R ⧸ (⊥ : Ideal R))).symm)
  have htors : SplitsIntoCyclic R (⨁ i : ι, R ⧸ R ∙ p i ^ e i) := by
    let σ : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
    let I : Fin (Fintype.card ι) → Ideal R := fun j => R ∙ p (σ.symm j) ^ e (σ.symm j)
    refine ⟨Fintype.card ι, I, ⟨?_⟩⟩
    let eq1 := DirectSum.linearEquivFunOnFintype R ι (fun i => R ⧸ R ∙ p i ^ e i)
    let eq2 : (∀ i : ι, R ⧸ R ∙ p i ^ e i) ≃ₗ[R] (∀ j : Fin (Fintype.card ι), R ⧸ I j) :=
      LinearEquiv.piCongrLeft' R (fun i => R ⧸ R ∙ p i ^ e i) σ
    exact eq1.trans (eq2.trans (DirectSum.linearEquivFunOnFintype R (Fin (Fintype.card ι))
      (fun j => R ⧸ I j)).symm)
  exact splitsIntoCyclic_of_equiv heqv (splitsIntoCyclic_prod hfree htors)

section SpecialPIR

variable {S : Type u} [CommRing S]

/-- A commutative ring `S` is a special PIR with uniformizer `π` if it is nontrivial,
every non-unit is a multiple of `π`, `π` is not a unit, and `π` is nilpotent. -/
private structure IsSpecialPIR (S : Type u) [CommRing S] (π : S) : Prop where
  nontrivial : Nontrivial S
  not_unit_pi : ¬ IsUnit π
  unit_or_dvd : ∀ x : S, IsUnit x ∨ π ∣ x
  nilpotent : ∃ e : ℕ, π ^ e = 0

private noncomputable def IsSpecialPIR.exp {π : S} (h : IsSpecialPIR S π) : ℕ := by
  classical exact Nat.find h.nilpotent

private lemma IsSpecialPIR.pow_exp {π : S} (h : IsSpecialPIR S π) : π ^ h.exp = 0 := by
  classical exact Nat.find_spec h.nilpotent

private lemma IsSpecialPIR.pow_ne_zero_of_lt {π : S} (h : IsSpecialPIR S π)
    {k : ℕ} (hk : k < h.exp) : π ^ k ≠ 0 := by
  classical exact Nat.find_min h.nilpotent hk

private lemma IsSpecialPIR.pow_eq_zero_of_le {π : S} (h : IsSpecialPIR S π)
    {k : ℕ} (hk : h.exp ≤ k) : π ^ k = 0 := by
  rw [← Nat.add_sub_of_le hk, pow_add, h.pow_exp, zero_mul]

private lemma IsSpecialPIR.exists_unit_mul_pow {π : S} (h : IsSpecialPIR S π)
    {x : S} (hx : x ≠ 0) :
    ∃ (k : ℕ) (u : S), k < h.exp ∧ IsUnit u ∧ x = u * π ^ k := by
  classical
  let e := h.exp
  have hbound : ∀ k : ℕ, π ^ k ∣ x → k < e := by
    intro k hk
    by_contra hge
    push Not at hge
    rcases hk with ⟨c, rfl⟩
    rw [h.pow_eq_zero_of_le hge, zero_mul] at hx
    exact hx rfl
  have hex : ∃ m : ℕ, m ≤ e ∧ π ^ (e - m) ∣ x := ⟨e, le_refl e, by simp⟩
  let m := Nat.find hex
  have hm_spec : m ≤ e ∧ π ^ (e - m) ∣ x := Nat.find_spec hex
  let k := e - m
  have hk_lt : k < e := hbound k hm_spec.2
  have hm_pos : 0 < m := by omega
  rcases hm_spec.2 with ⟨u, hxu⟩
  refine ⟨k, u, hk_lt, ?_, by rw [hxu, mul_comm]⟩
  rcases h.unit_or_dvd u with hu | ⟨v, rfl⟩
  · exact hu
  · exfalso
    have hlt : m - 1 < m := by omega
    have hle : m - 1 ≤ e := by omega
    have hdvd : π ^ (e - (m - 1)) ∣ x := by
      have heq : e - (m - 1) = k + 1 := by omega
      rw [heq, pow_succ, hxu]
      exact ⟨v, by ring⟩
    exact Nat.find_min hex hlt ⟨hle, hdvd⟩

private lemma IsSpecialPIR.unit_mul_pow_eq_zero_iff {π : S} (h : IsSpecialPIR S π)
    {u : S} (hu : IsUnit u) (j : ℕ) :
    u * π ^ j = 0 ↔ h.exp ≤ j := by
  constructor
  · intro h0
    rcases hu with ⟨u', rfl⟩
    have h1 : π ^ j = 0 := by
      have := congr_arg (fun z => (↑u'⁻¹ : S) * z) h0
      simpa [← mul_assoc] using this
    by_contra hlt
    push Not at hlt
    exact h.pow_ne_zero_of_lt hlt h1
  · intro hle
    rw [h.pow_eq_zero_of_le hle, mul_zero]

private lemma IsSpecialPIR.ideal_eq_span_pow {π : S} (h : IsSpecialPIR S π) (I : Ideal S) :
    ∃ k ≤ h.exp, I = Ideal.span {π ^ k} := by
  classical
  let e := h.exp
  by_cases hI : I = ⊥
  · refine ⟨e, le_refl e, ?_⟩
    rw [hI, h.pow_exp, Ideal.span_singleton_zero]
  · have hne : ∃ x ∈ I, x ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hI
      ext x
      simp only [Submodule.mem_bot]
      exact ⟨hall x, fun hx => hx ▸ I.zero_mem⟩
    have hex : ∃ k : ℕ, ∃ u : S, IsUnit u ∧ u * π ^ k ∈ I := by
      rcases hne with ⟨x, hxI, hx0⟩
      rcases h.exists_unit_mul_pow hx0 with ⟨k, u, _, hu, rfl⟩
      exact ⟨k, u, hu, hxI⟩
    let k := Nat.find hex
    rcases Nat.find_spec hex with ⟨u, hu, huI⟩
    have hpkI : π ^ k ∈ I := by
      rcases hu with ⟨u', rfl⟩
      have := I.mul_mem_left (↑u'⁻¹ : S) huI
      simpa [← mul_assoc] using this
    have hkle : k ≤ e := by
      by_contra hgt
      push Not at hgt
      have h0 : π ^ e ∈ I := by
        rw [h.pow_exp]
        exact I.zero_mem
      have : 1 * π ^ e ∈ I := by simpa using h0
      exact Nat.find_min hex hgt ⟨1, isUnit_one, this⟩
    refine ⟨k, hkle, le_antisymm ?_ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hpkI))⟩
    intro x hxI
    by_cases hx0 : x = 0
    · rw [hx0]; exact Submodule.zero_mem _
    · rcases h.exists_unit_mul_pow hx0 with ⟨j, v, _, hv, rfl⟩
      have hkj : k ≤ j := Nat.find_min' hex ⟨v, hv, hxI⟩
      rw [Ideal.mem_span_singleton]
      have hpow : π ^ j = π ^ k * π ^ (j - k) := by rw [← pow_add, Nat.add_sub_of_le hkj]
      refine ⟨v * π ^ (j - k), ?_⟩
      rw [hpow]
      ring

private lemma IsSpecialPIR.baer {π : S} (h : IsSpecialPIR S π) : Module.Baer S S := by
  intro I g
  rcases h.ideal_eq_span_pow I with ⟨k, hke, rfl⟩
  let e := h.exp
  have hmem : π ^ k ∈ Ideal.span ({π ^ k} : Set S) := Ideal.subset_span rfl
  let y : S := g ⟨π ^ k, hmem⟩
  have hdvd : π ^ k ∣ y := by
    by_cases hy0 : y = 0
    · rw [hy0]; exact dvd_zero _
    · rcases h.exists_unit_mul_pow hy0 with ⟨j, u, _, hu, hyu⟩
      have hkill : π ^ (e - k) * y = 0 := by
        have h1 : π ^ (e - k) • (⟨π ^ k, hmem⟩ : Ideal.span ({π ^ k} : Set S)) = 0 := by
          ext
          change π ^ (e - k) * π ^ k = 0
          rw [← pow_add, Nat.sub_add_cancel hke]
          exact h.pow_exp
        have h2 := congr_arg g h1
        rw [map_smul, map_zero] at h2
        exact h2
      have hkill' : u * π ^ (e - k + j) = 0 := by
        rw [pow_add, ← mul_assoc, mul_comm u, mul_assoc, ← hyu]
        exact hkill
      have hle : e ≤ e - k + j := (h.unit_mul_pow_eq_zero_iff hu _).mp hkill'
      have hkj : k ≤ j := by omega
      have hpow : π ^ j = π ^ k * π ^ (j - k) := by rw [← pow_add, Nat.add_sub_of_le hkj]
      refine ⟨u * π ^ (j - k), ?_⟩
      rw [hyu, hpow]
      ring
  rcases hdvd with ⟨s, hs⟩
  refine ⟨LinearMap.mulLeft S s, fun x hx => ?_⟩
  rcases Ideal.mem_span_singleton.mp hx with ⟨r, rfl⟩
  have hsub : (⟨π ^ k * r, hx⟩ : Ideal.span ({π ^ k} : Set S)) = r • ⟨π ^ k, hmem⟩ := by
    ext
    change π ^ k * r = r * π ^ k
    ring
  rw [hsub, map_smul]
  change s * (π ^ k * r) = r * y
  rw [hs]
  ring

private lemma IsSpecialPIR.quotient {π : S} (h : IsSpecialPIR S π)
    {k : ℕ} (hk : 1 ≤ k) :
    IsSpecialPIR (S ⧸ Ideal.span ({π ^ k} : Set S)) (Ideal.Quotient.mk _ π) := by
  let J : Ideal S := Ideal.span {π ^ k}
  have hJ_le : J ≤ Ideal.span {π} := by
    rw [Ideal.span_singleton_le_span_singleton]
    exact dvd_pow_self π (by omega)
  have hpi_not_top : (1 : S) ∉ Ideal.span ({π} : Set S) := by
    rw [Ideal.mem_span_singleton]
    intro hdvd
    exact h.not_unit_pi (isUnit_of_dvd_one hdvd)
  have hJ_ne_top : J ≠ ⊤ := by
    intro htop
    have : (1 : S) ∈ J := htop ▸ Submodule.mem_top
    exact hpi_not_top (hJ_le this)
  have hnt : Nontrivial (S ⧸ J) := ⟨⟨0, 1, fun h01 => by
    have h1 : (1 : S) ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp h01.symm
    exact hJ_ne_top (Ideal.eq_top_of_isUnit_mem J h1 isUnit_one)⟩⟩
  refine
    { nontrivial := hnt
      not_unit_pi := fun hu => ?_
      unit_or_dvd := fun x => ?_
      nilpotent := ⟨k, by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span rfl⟩ }
  · rcases hu with ⟨u, hu⟩
    rcases Ideal.Quotient.mk_surjective (↑u⁻¹ : S ⧸ J) with ⟨r, hr⟩
    have h1 : Ideal.Quotient.mk J (π * r) = 1 := by
      rw [map_mul, ← hu, hr, Units.mul_inv]
    have h2 : 1 - π * r ∈ J := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, h1, sub_self]
    have h3 : 1 - π * r ∈ Ideal.span ({π} : Set S) := hJ_le h2
    have h4 : π * r ∈ Ideal.span ({π} : Set S) := Ideal.mem_span_singleton.mpr (dvd_mul_right π r)
    have h5 : (1 : S) ∈ Ideal.span ({π} : Set S) := by
      simpa using Submodule.add_mem _ h3 h4
    exact hpi_not_top h5
  · rcases Ideal.Quotient.mk_surjective x with ⟨r, rfl⟩
    rcases h.unit_or_dvd r with hu | ⟨v, rfl⟩
    · exact Or.inl (hu.map (Ideal.Quotient.mk J))
    · exact Or.inr ⟨Ideal.Quotient.mk J v, map_mul (Ideal.Quotient.mk J) π v⟩

private lemma splitsIntoCyclic_of_specialPIR_gen {π : S} (h : IsSpecialPIR S π) :
    ∀ (m : ℕ) (M : Type v) [AddCommGroup M] [Module S M],
      (∃ s : Fin m → M, Submodule.span S (Set.range s) = ⊤) →
      SplitsIntoCyclic S M := by
  intro m
  induction m with
  | zero =>
    intro M _ _ ⟨s, hs⟩
    have hbot : (⊤ : Submodule S M) = ⊥ := by
      rw [← hs, Set.range_eq_empty, Submodule.span_empty]
    have : Subsingleton M := subsingleton_iff.mpr fun x y => by
      have hx : x ∈ (⊥ : Submodule S M) := hbot ▸ Submodule.mem_top
      have hy : y ∈ (⊥ : Submodule S M) := hbot ▸ Submodule.mem_top
      rw [Submodule.mem_bot] at hx hy
      rw [hx, hy]
    exact splitsIntoCyclic_of_subsingleton M
  | succ m ih =>
    intro M _ _ ⟨s, hs⟩
    by_cases hsub : Subsingleton M
    · exact splitsIntoCyclic_of_subsingleton M
    · have hex_k : ∀ i : Fin (m + 1),
          ∃ k ≤ h.exp,
            LinearMap.ker (LinearMap.toSpanSingleton S M (s i)) = Ideal.span {π ^ k} :=
        fun i => h.ideal_eq_span_pow _
      choose k hk_le hk_eq using hex_k
      obtain ⟨i₀, _, hi₀_max⟩ :=
        Finset.exists_max_image Finset.univ k Finset.univ_nonempty
      let k₀ := k i₀
      have hk₀_pos : 1 ≤ k₀ := by
        by_contra h0
        have hk₀_zero : k₀ = 0 := by omega
        have hall0 : ∀ i, s i = 0 := by
          intro i
          have hki : k i = 0 := by
            have := hi₀_max i (Finset.mem_univ i)
            omega
          have h1 : (1 : S) ∈ LinearMap.ker (LinearMap.toSpanSingleton S M (s i)) := by
            rw [hk_eq i, hki, pow_zero, Ideal.span_singleton_one]
            trivial
          simpa using h1
        apply hsub
        refine subsingleton_iff.mpr fun x y => ?_
        have htop : (⊤ : Submodule S M) = ⊥ := by
          rw [← hs, Submodule.span_eq_bot]
          rintro _ ⟨i, rfl⟩
          exact hall0 i
        have hx : x ∈ (⊥ : Submodule S M) := htop ▸ Submodule.mem_top
        have hy : y ∈ (⊥ : Submodule S M) := htop ▸ Submodule.mem_top
        rw [Submodule.mem_bot] at hx hy
        rw [hx, hy]
      have hkill_gen : ∀ i, π ^ k₀ • s i = 0 := by
        intro i
        have hle : k i ≤ k₀ := hi₀_max i (Finset.mem_univ i)
        have hmem : π ^ k₀ ∈ Ideal.span ({π ^ k i} : Set S) := by
          rw [Ideal.mem_span_singleton]
          exact pow_dvd_pow π hle
        rw [← hk_eq i] at hmem
        simpa using hmem
      let J : Ideal S := Ideal.span {π ^ k₀}
      have hJ_ann : ∀ r ∈ J, ∀ x : M, r • x = 0 := by
        intro r hr x
        rcases Ideal.mem_span_singleton.mp hr with ⟨t, rfl⟩
        have hx : x ∈ Submodule.span S (Set.range s) := hs.symm ▸ Submodule.mem_top
        have hpi : π ^ k₀ • x = 0 := by
          refine Submodule.span_induction (p := fun z _ => π ^ k₀ • z = 0) ?_ ?_ ?_ ?_ hx
          · rintro _ ⟨i, rfl⟩; exact hkill_gen i
          · simp
          · intro a b _ _ ha hb; rw [smul_add, ha, hb, add_zero]
          · intro c a _ ha; rw [smul_comm, ha, smul_zero]
        rw [mul_comm, mul_smul, hpi, smul_zero]
      let φ_mod : S →+* Module.End ℤ M :=
        { toFun := fun r =>
            { toFun := fun x => r • x
              map_add' := smul_add r
              map_smul' := fun z x => (smul_comm z r x).symm }
          map_one' := by ext x; simp
          map_mul' := fun r₁ r₂ => by ext x; simp [mul_smul]
          map_zero' := by ext x; simp
          map_add' := fun r₁ r₂ => by ext x; simp [add_smul] }
      let ψ_mod : (S ⧸ J) →+* Module.End ℤ M :=
        Ideal.Quotient.lift J φ_mod (fun r hr => by ext x; exact hJ_ann r hr x)
      let _ : Module (S ⧸ J) M := Module.compHom M ψ_mod
      have hsmul : ∀ (r : S) (x : M), Ideal.Quotient.mk J r • x = r • x := fun _ _ => rfl
      let f : (S ⧸ J) →ₗ[S ⧸ J] M := LinearMap.toSpanSingleton (S ⧸ J) M (s i₀)
      have hf_inj : Function.Injective f := by
        rw [injective_iff_map_eq_zero]
        intro a ha
        rcases Ideal.Quotient.mk_surjective a with ⟨r, rfl⟩
        rw [Ideal.Quotient.eq_zero_iff_mem]
        change r ∈ Ideal.span {π ^ k i₀}
        rw [← hk_eq i₀, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
        simpa [f, hsmul] using ha
      have hbaer : Module.Baer (S ⧸ J) (S ⧸ J) := (h.quotient hk₀_pos).baer
      obtain ⟨φ, hφ⟩ := hbaer.extension_property f hf_inj LinearMap.id
      have hφf : ∀ a : S ⧸ J, φ (f a) = a := fun a => by
        simpa using LinearMap.congr_fun hφ a
      let φS : M →ₗ[S] (S ⧸ J) :=
        { toFun := φ
          map_add' := φ.map_add
          map_smul' := fun r x => by
            change φ (r • x) = Ideal.Quotient.mk J r * φ x
            rw [← hsmul r x, φ.map_smul]
            rfl }
      let fS : (S ⧸ J) →ₗ[S] M :=
        { toFun := f
          map_add' := f.map_add
          map_smul' := fun r a => by
            change f (Ideal.Quotient.mk J r * a) = r • f a
            rw [← hsmul r (f a), ← f.map_smul]
            rfl }
      let K : Submodule S M := LinearMap.ker φS
      let eM : M ≃ₗ[S] (S ⧸ J) × K :=
        { toFun := fun x =>
            (φS x, ⟨x - fS (φS x), by
              rw [LinearMap.mem_ker]
              change φ (x - f (φ x)) = 0
              rw [map_sub, hφf, sub_self]⟩)
          invFun := fun p => fS p.1 + p.2.1
          left_inv := fun x => by simp
          right_inv := fun p => by
            rcases p with ⟨a, ⟨y, hy⟩⟩
            have hy' : φ y = 0 := hy
            ext
            · change φ (f a + y) = a
              rw [map_add, hφf, hy', add_zero]
            · change f a + y - f (φ (f a + y)) = y
              rw [map_add, hφf, hy', add_zero, add_sub_cancel_left]
          map_add' := fun x y => by
            ext
            · simp
            · simp [sub_add_sub_comm]
          map_smul' := fun r x => by
            ext
            · simp
            · simp [smul_sub] }
      have hK_gen : ∃ t : Fin m → K, Submodule.span S (Set.range t) = ⊤ := by
        let proj : M →ₗ[S] K :=
          { toFun := fun x => (eM x).2
            map_add' := fun x y => by simp [map_add]
            map_smul' := fun r x => by simp [map_smul] }
        refine ⟨fun j => proj (s (i₀.succAbove j)), ?_⟩
        rw [eq_top_iff]
        intro y _
        have hy_eq : proj y.1 = y := by
          ext
          change y.1 - f (φ y.1) = y.1
          have hy0 : φ y.1 = 0 := y.2
          rw [hy0, map_zero, sub_zero]
        rw [← hy_eq]
        have hy_mem : y.1 ∈ Submodule.span S (Set.range s) := hs.symm ▸ Submodule.mem_top
        refine Submodule.span_induction
          (p := fun z _ => proj z ∈ Submodule.span S (Set.range fun j => proj (s (i₀.succAbove j))))
          ?_ ?_ ?_ ?_ hy_mem
        · rintro _ ⟨i, rfl⟩
          by_cases hi : i = i₀
          · subst hi
            have h0 : proj (s i) = 0 := by
              ext
              change s i - f (φ (s i)) = 0
              have hs_eq : s i = f 1 := by simp [f]
              rw [hs_eq, hφf, sub_self]
            rw [h0]
            exact Submodule.zero_mem _
          · rcases Fin.exists_succAbove_eq hi with ⟨j, rfl⟩
            exact Submodule.subset_span ⟨j, rfl⟩
        · simp
        · intro a b _ _ ha hb
          rw [map_add]
          exact Submodule.add_mem _ ha hb
        · intro c a _ ha
          rw [map_smul]
          exact Submodule.smul_mem _ c ha
      have hK_split : SplitsIntoCyclic S K := ih K hK_gen
      exact splitsIntoCyclic_of_equiv eM (splitsIntoCyclic_prod (splitsIntoCyclic_cyclic J) hK_split)

private lemma splitsIntoCyclic_of_specialPIR {π : S} (h : IsSpecialPIR S π)
    (M : Type v) [AddCommGroup M] [Module S M] [Module.Finite S M] :
    SplitsIntoCyclic S M := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := S) (M := M)
  let eqv := s.equivFin
  refine splitsIntoCyclic_of_specialPIR_gen h s.card M ⟨fun i => (eqv.symm i).1, ?_⟩
  have hrange : Set.range (fun i : Fin s.card => (eqv.symm i).1) = (s : Set M) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩; exact (eqv.symm i).2
    · intro hx; exact ⟨eqv ⟨x, hx⟩, by simp⟩
  rw [hrange, hs]

end SpecialPIR

/-- An indecomposable nontrivial PIR is either a domain (PID) or a special PIR. -/
private lemma indecomposable_pir_dichotomy (S : Type u) [CommRing S] [IsPrincipalIdealRing S]
    [Nontrivial S] (hind : ∀ e : S, e * e = e → e = 0 ∨ e = 1) :
    IsDomain S ∨ ∃ π : S, IsSpecialPIR S π := by
  by_cases hnonmax : ∃ P : Ideal S, P.IsPrime ∧ ¬ P.IsMaximal
  · left
    rcases hnonmax with ⟨P, hP_prime, hP_not_max⟩
    have hP_bot : P = ⊥ := by
      rcases IsPrincipalIdealRing.principal P with ⟨a, hP_span⟩
      have hstep : ∀ Q : Ideal S, P < Q → ∃ d : S, (1 - d * Submodule.IsPrincipal.generator Q) * a = 0 := by
        intro Q hPQ
        let b := Submodule.IsPrincipal.generator Q
        have hQ_span : Q = Ideal.span {b} := (Submodule.IsPrincipal.span_singleton_generator Q).symm
        have haQ : a ∈ Q := hPQ.le (hP_span ▸ Ideal.subset_span rfl)
        rw [hQ_span, Ideal.mem_span_singleton] at haQ
        rcases haQ with ⟨c, hac⟩
        have hb_not_P : b ∉ P := by
          intro hbP
          apply hPQ.not_ge
          rw [hQ_span, Ideal.span_le, Set.singleton_subset_iff]
          exact hbP
        have hcP : c ∈ P := by
          have hbc : b * c ∈ P := by
            rw [← hac, hP_span]
            exact Ideal.subset_span rfl
          exact (hP_prime.mem_or_mem hbc).resolve_left hb_not_P
        rw [hP_span, Ideal.mem_span_singleton] at hcP
        rcases hcP with ⟨d, rfl⟩
        refine ⟨d, ?_⟩
        calc
          (1 - d * b) * a = a - b * (a * d) := by ring
          _ = 0 := by rw [← hac, sub_self]
      let K : Ideal S :=
        { carrier := {r : S | r * a = 0}
          add_mem' := fun {x y} hx hy => by
            simp only [Set.mem_ofPred_eq] at *
            rw [add_mul, hx, hy, add_zero]
          zero_mem' := by simp
          smul_mem' := fun c {x} hx => by
            simp only [Set.mem_ofPred_eq, smul_eq_mul] at *
            rw [mul_assoc, hx, mul_zero] }
      have hKP_top : K ⊔ P = ⊤ := by
        by_contra hne
        obtain ⟨M, hM_max, hKP_le⟩ := Ideal.exists_le_maximal (K ⊔ P) hne
        have hP_le_M : P ≤ M := le_sup_right.trans hKP_le
        have hP_lt_M : P < M := lt_of_le_of_ne hP_le_M (fun h => hP_not_max (h ▸ hM_max))
        obtain ⟨d, hd⟩ := hstep M hP_lt_M
        let m := Submodule.IsPrincipal.generator M
        have hmM : m ∈ M := Submodule.IsPrincipal.generator_mem M
        have h1dm_K : 1 - d * m ∈ K := hd
        have h1dm_M : 1 - d * m ∈ M := (le_sup_left.trans hKP_le) h1dm_K
        have h1M : (1 : S) ∈ M := by
          have := M.add_mem h1dm_M (M.mul_mem_left d hmM)
          simpa using this
        exact hM_max.ne_top (Ideal.eq_top_of_isUnit_mem M h1M isUnit_one)
      have h1_mem : (1 : S) ∈ K ⊔ P := hKP_top ▸ Submodule.mem_top
      rcases Submodule.mem_sup.mp h1_mem with ⟨k, hkK, p, hpP, hkp⟩
      have hkp_mul : k * p = 0 := by
        rw [hP_span, Ideal.mem_span_singleton] at hpP
        rcases hpP with ⟨r, rfl⟩
        have hka : k * a = 0 := hkK
        calc
          k * (a * r) = (k * a) * r := by ring
          _ = 0 := by rw [hka, zero_mul]
      have hp_idem : p * p = p := by
        have h1 : p * (k + p) = p := by rw [hkp, mul_one]
        rw [mul_add, mul_comm p k, hkp_mul, zero_add] at h1
        exact h1
      rcases hind p hp_idem with rfl | rfl
      · have hk1 : k = 1 := by simpa using hkp
        have ha0 : a = 0 := by
          have hka : k * a = 0 := hkK
          rw [hk1, one_mul] at hka
          exact hka
        simp [hP_span, ha0]
      · exfalso
        exact hP_prime.ne_top (Ideal.eq_top_of_isUnit_mem P hpP isUnit_one)
    have hbot_prime : (⊥ : Ideal S).IsPrime := hP_bot ▸ hP_prime
    have hnozd : NoZeroDivisors S :=
      { eq_zero_or_eq_zero_of_mul_eq_zero := fun {x y} hxy => by
          have hmem : x * y ∈ (⊥ : Ideal S) := (Submodule.mem_bot S).mpr hxy
          rcases hbot_prime.mem_or_mem hmem with hx | hy
          · exact Or.inl ((Submodule.mem_bot S).mp hx)
          · exact Or.inr ((Submodule.mem_bot S).mp hy) }
    exact NoZeroDivisors.to_isDomain S
  · right
    push Not at hnonmax
    obtain ⟨P, hP_max⟩ := Ideal.exists_maximal S
    have hfin : (minimalPrimes S).Finite := minimalPrimes.finite_of_isNoetherianRing S
    have hP_min : P ∈ minimalPrimes S := by
      refine ⟨⟨hP_max.isPrime, bot_le⟩, fun Q hQ hQP => ?_⟩
      exact (hnonmax Q hQ.1).eq_of_le hP_max.ne_top hQP |>.ge
    have hnil_eq : nilradical S = sInf (minimalPrimes S) := by
      rw [nilradical_eq_sInf]
      refine le_antisymm ?_ ?_
      · exact sInf_le_sInf fun Q hQ => hQ.1.1
      · refine le_sInf fun Q hQ => ?_
        have hQ_min : Q ∈ minimalPrimes S :=
          ⟨⟨hQ, bot_le⟩, fun R hR hRQ => (hnonmax R hR.1).eq_of_le hQ.ne_top hRQ |>.ge⟩
        exact sInf_le hQ_min
    have hnil_pow : ∃ n : ℕ, (nilradical S) ^ n = ⊥ := by
      rcases IsPrincipalIdealRing.principal (nilradical S) with ⟨a, ha⟩
      have ha_mem : a ∈ nilradical S := ha ▸ Ideal.subset_span rfl
      have ha_nil : IsNilpotent a := ha_mem
      rcases ha_nil with ⟨n, hn⟩
      refine ⟨n, ?_⟩
      rw [ha, Ideal.span_singleton_pow, hn, Ideal.span_singleton_zero]
    rcases hnil_pow with ⟨n, hn⟩
    have hn_pos : 1 ≤ n := by
      by_contra h0
      have hn0 : n = 0 := by omega
      rw [hn0, pow_zero, Ideal.one_eq_top] at hn
      exact bot_ne_top hn.symm
    have hP_unique : ∀ Q : Ideal S, Q.IsMaximal → Q = P := by
      intro Q hQ_max
      by_contra hQP
      let rest : Set (Ideal S) := minimalPrimes S \ {P}
      have hrest_fin : rest.Finite := hfin.sdiff
      let I₂ : Ideal S := sInf rest
      have hI2_not_le : ¬ I₂ ≤ P := by
        intro hI2_le_P
        let F : Finset (Ideal S) := hrest_fin.toFinset
        have hF_inf : (∏ J ∈ F, J) ≤ P := by
          refine le_trans ?_ hI2_le_P
          refine le_sInf fun J hJ => ?_
          exact Ideal.prod_le_inf.trans (Finset.inf_le (hrest_fin.mem_toFinset.mpr hJ))
        obtain ⟨J, hJF, hJP⟩ := (hP_max.isPrime.prod_le).mp hF_inf
        have hJ_rest : J ∈ rest := hrest_fin.mem_toFinset.mp hJF
        have hJ_max : J.IsMaximal := hnonmax J hJ_rest.1.1.1
        exact hJ_rest.2 (hJ_max.eq_of_le hP_max.ne_top hJP)
      have hsup_top : P ⊔ I₂ = ⊤ := by
        by_contra hne
        have h1 : P = P ⊔ I₂ := hP_max.eq_of_le hne le_sup_left
        exact hI2_not_le (le_sup_right.trans h1.symm.le)
      have hcop : IsCoprime P I₂ := Ideal.isCoprime_iff_sup_eq.mpr hsup_top
      have hcop_pow : IsCoprime (P ^ n) (I₂ ^ n) := hcop.pow
      have hsup_pow : P ^ n ⊔ I₂ ^ n = ⊤ := Ideal.isCoprime_iff_sup_eq.mp hcop_pow
      have h1_mem : (1 : S) ∈ P ^ n ⊔ I₂ ^ n := hsup_pow ▸ Submodule.mem_top
      rcases Submodule.mem_sup.mp h1_mem with ⟨a, ha, b, hb, hab⟩
      have hinf_nil : P ⊓ I₂ ≤ nilradical S := by
        rw [hnil_eq]
        refine le_sInf fun J hJ => ?_
        by_cases hJP : J = P
        · rw [hJP]; exact inf_le_left
        · exact inf_le_right.trans (sInf_le ⟨hJ, hJP⟩)
      have hab_zero : a * b = 0 := by
        have hmul : a * b ∈ P ^ n * I₂ ^ n := Ideal.mul_mem_mul ha hb
        have hpow_eq : P ^ n * I₂ ^ n = (P * I₂) ^ n := (mul_pow P I₂ n).symm
        rw [hpow_eq] at hmul
        have hpow_mono : ∀ {A B : Ideal S} (m : ℕ), A ≤ B → A ^ m ≤ B ^ m := by
          intro A B m hAB
          induction m with
          | zero => exact le_refl _
          | succ k ih => rw [pow_succ, pow_succ]; exact Ideal.mul_mono ih hAB
        have hle1 : (P * I₂) ^ n ≤ (P ⊓ I₂) ^ n := hpow_mono n Ideal.mul_le_inf
        have hle2 : (P ⊓ I₂) ^ n ≤ (nilradical S) ^ n := hpow_mono n hinf_nil
        have hbot : a * b ∈ (⊥ : Ideal S) := hn ▸ hle2 (hle1 hmul)
        exact (Submodule.mem_bot S).mp hbot
      have ha_idem : a * a = a := by
        have h1 : a * (a + b) = a := by rw [hab, mul_one]
        rw [mul_add, hab_zero, add_zero] at h1
        exact h1
      rcases hind a ha_idem with rfl | rfl
      · have hb1 : b = 1 := by simpa using hab
        have hQ_min : Q ∈ minimalPrimes S :=
          ⟨⟨hQ_max.isPrime, bot_le⟩, fun R hR hRQ => (hnonmax R hR.1).eq_of_le hQ_max.ne_top hRQ |>.ge⟩
        have hQ_rest : Q ∈ rest := ⟨hQ_min, hQP⟩
        have h1_Q : (1 : S) ∈ Q := by
          have h1 : (1 : S) ∈ I₂ ^ n := hb1 ▸ hb
          have h2 : I₂ ^ n ≤ I₂ := Ideal.pow_le_self (by omega)
          exact (sInf_le hQ_rest) (h2 h1)
        exact hQ_max.ne_top (Ideal.eq_top_of_isUnit_mem Q h1_Q isUnit_one)
      · have h1_P : (1 : S) ∈ P := Ideal.pow_le_self (by omega) ha
        exact hP_max.ne_top (Ideal.eq_top_of_isUnit_mem P h1_P isUnit_one)
    rcases IsPrincipalIdealRing.principal P with ⟨π, hP_span⟩
    refine ⟨π, ?_⟩
    have hP_eq_nil : P = nilradical S := by
      rw [hnil_eq]
      refine le_antisymm ?_ (sInf_le hP_min)
      refine le_sInf fun Q hQ => ?_
      rw [hP_unique Q (hnonmax Q hQ.1.1)]
    refine
      { nontrivial := inferInstance
        not_unit_pi := fun hu => by
          have hpiP : π ∈ P := hP_span ▸ Ideal.subset_span rfl
          exact hP_max.ne_top (Ideal.eq_top_of_isUnit_mem P hpiP hu)
        unit_or_dvd := fun x => by
          by_cases hx : IsUnit x
          · exact Or.inl hx
          · right
            have hne : Ideal.span ({x} : Set S) ≠ ⊤ := by
              intro htop
              exact hx (Ideal.span_singleton_eq_top.mp htop)
            obtain ⟨M, hM_max, hxM⟩ := Ideal.exists_le_maximal (Ideal.span {x}) hne
            rw [hP_unique M hM_max, hP_span] at hxM
            exact Ideal.mem_span_singleton.mp (hxM (Ideal.subset_span rfl))
        nilpotent := ⟨n, by
          have hmem : π ^ n ∈ P ^ n := Ideal.pow_mem_pow (hP_span ▸ Ideal.subset_span rfl) n
          rw [hP_eq_nil, hn, Submodule.mem_bot] at hmem
          exact hmem⟩ }

/-- Main induction on ideals of a commutative PIR `R`. -/
private lemma splitsIntoCyclic_quotient (R : Type u) [CommRing R] [IsPrincipalIdealRing R] :
    ∀ (I : Ideal R) (M : Type v) [AddCommGroup M] [Module (R ⧸ I) M] [Module.Finite (R ⧸ I) M],
      SplitsIntoCyclic (R ⧸ I) M := by
  intro I
  refine WellFoundedGT.induction
    (motive := fun I : Ideal R =>
      ∀ (M : Type v) [AddCommGroup M] [Module (R ⧸ I) M] [Module.Finite (R ⧸ I) M],
        SplitsIntoCyclic (R ⧸ I) M) I (fun I ih => ?_)
  intro M _ _ _
  let S := R ⧸ I
  have : IsPrincipalIdealRing S :=
    IsPrincipalIdealRing.of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  by_cases hsub : Subsingleton S
  · have : Subsingleton M := Module.subsingleton S M
    exact splitsIntoCyclic_of_subsingleton M
  · have : Nontrivial S := not_subsingleton_iff_nontrivial.mp hsub
    by_cases hidem : ∃ e : S, e * e = e ∧ e ≠ 0 ∧ e ≠ 1
    · rcases hidem with ⟨e, he_idem, he0, he1⟩
      let M₁ : Submodule S M := LinearMap.range (LinearMap.lsmul S M e)
      let M₂ : Submodule S M := LinearMap.range (LinearMap.lsmul S M (1 - e))
      have he_sub : (1 - e) * (1 - e) = 1 - e := by
        calc
          (1 - e) * (1 - e) = 1 - 2 * e + e * e := by ring
          _ = 1 - 2 * e + e := by rw [he_idem]
          _ = 1 - e := by ring
      have he_orth : e * (1 - e) = 0 := by
        rw [mul_sub, mul_one, he_idem, sub_self]
      have he_orth' : (1 - e) * e = 0 := by rw [mul_comm, he_orth]
      let eM : M ≃ₗ[S] M₁ × M₂ :=
        { toFun := fun x =>
            (⟨e • x, x, rfl⟩, ⟨(1 - e) • x, x, rfl⟩)
          invFun := fun p => p.1.1 + p.2.1
          left_inv := fun x => by
            change e • x + (1 - e) • x = x
            rw [← add_smul, add_sub_cancel, one_smul]
          right_inv := fun p => by
            rcases p with ⟨⟨_, x, rfl⟩, ⟨_, y, rfl⟩⟩
            ext
            · change e • (e • x + (1 - e) • y) = e • x
              rw [smul_add, ← mul_smul, he_idem, ← mul_smul, he_orth, zero_smul, add_zero]
            · change (1 - e) • (e • x + (1 - e) • y) = (1 - e) • y
              rw [smul_add, ← mul_smul, he_orth', zero_smul, zero_add, ← mul_smul, he_sub]
          map_add' := fun x y => by ext <;> simp [smul_add]
          map_smul' := fun r x => by ext <;> exact smul_comm _ _ _ }
      have hsplit_factor : ∀ (c : S), c * c = c → c ≠ 0 →
          SplitsIntoCyclic S (LinearMap.range (LinearMap.lsmul S M (1 - c))) := by
        intro c hc_idem hc0
        let N : Submodule S M := LinearMap.range (LinearMap.lsmul S M (1 - c))
        have : Module.Finite S N := Module.Finite.range (LinearMap.lsmul S M (1 - c))
        let J : Ideal R := Ideal.comap (Ideal.Quotient.mk I) (Ideal.span {c})
        have hI_le_J : I ≤ J := by
          intro r hr
          change Ideal.Quotient.mk I r ∈ Ideal.span {c}
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr]
          exact Submodule.zero_mem _
        have hI_lt_J : I < J := by
          refine lt_of_le_of_ne hI_le_J ?_
          intro heq
          rcases Ideal.Quotient.mk_surjective c with ⟨r, hr⟩
          have hrJ : r ∈ J := by
            change Ideal.Quotient.mk I r ∈ Ideal.span {c}
            rw [hr]
            exact Ideal.subset_span rfl
          rw [← heq] at hrJ
          exact hc0 (hr ▸ Ideal.Quotient.eq_zero_iff_mem.mpr hrJ)
        have hJ_ann : ∀ r ∈ J, ∀ y : N, Ideal.Quotient.mk I r • y = 0 := by
          intro r hr ⟨_, x, rfl⟩
          ext
          change Ideal.Quotient.mk I r • ((1 - c) • x) = 0
          rcases Ideal.mem_span_singleton.mp hr with ⟨t, ht⟩
          rw [← mul_smul, ht, mul_comm c t, mul_assoc,
            show c * (1 - c) = 0 by rw [mul_sub, mul_one, hc_idem, sub_self], mul_zero, zero_smul]
        let f : S →+* (R ⧸ J) := Ideal.Quotient.factor hI_le_J
        have hf_surj : Function.Surjective f := Ideal.Quotient.factor_surjective hI_le_J
        let φ : R →+* Module.End ℤ N :=
          { toFun := fun r =>
              { toFun := fun y => Ideal.Quotient.mk I r • y
                map_add' := smul_add _
                map_smul' := fun z y => (smul_comm z (Ideal.Quotient.mk I r) y).symm }
            map_one' := by ext y; simp
            map_mul' := fun r₁ r₂ => by ext y; simp [mul_smul]
            map_zero' := by ext y; simp
            map_add' := fun r₁ r₂ => by ext y; simp [add_smul] }
        let ψ : (R ⧸ J) →+* Module.End ℤ N :=
          Ideal.Quotient.lift J φ (fun r hr => by apply LinearMap.ext; intro y; exact hJ_ann r hr y)
        let _ : Module (R ⧸ J) N := Module.compHom N ψ
        have hsmul : ∀ (s : S) (y : N), f s • y = s • y := by
          intro s y
          rcases Ideal.Quotient.mk_surjective s with ⟨r, rfl⟩
          rfl
        have : Module.Finite (R ⧸ J) N := by
          obtain ⟨t, ht⟩ := Module.Finite.fg_top (R := S) (M := N)
          refine ⟨⟨t, ?_⟩⟩
          rw [eq_top_iff]
          intro y _
          have hy : y ∈ Submodule.span S (t : Set N) := ht.symm ▸ Submodule.mem_top
          refine Submodule.span_induction (p := fun z _ => z ∈ Submodule.span (R ⧸ J) (t : Set N))
            ?_ ?_ ?_ ?_ hy
          · intro z hz; exact Submodule.subset_span hz
          · exact Submodule.zero_mem _
          · intro a b _ _ ha hb; exact Submodule.add_mem _ ha hb
          · intro s a _ ha
            rw [← hsmul s a]
            exact Submodule.smul_mem _ (f s) ha
        have hN_split : SplitsIntoCyclic (R ⧸ J) N := ih J hI_lt_J N
        exact splitsIntoCyclic_of_surjective_ringHom f hf_surj hsmul hN_split
      have hM₁ : SplitsIntoCyclic S M₁ := by
        have h1 : 1 - (1 - e) = e := by ring
        have h2 : SplitsIntoCyclic S (LinearMap.range (LinearMap.lsmul S M (1 - (1 - e)))) :=
          hsplit_factor (1 - e) he_sub (sub_ne_zero.mpr he1.symm)
        rw [h1] at h2
        exact h2
      have hM₂ : SplitsIntoCyclic S M₂ := hsplit_factor e he_idem he0
      exact splitsIntoCyclic_of_equiv eM (splitsIntoCyclic_prod hM₁ hM₂)
    · push Not at hidem
      have hind : ∀ e : S, e * e = e → e = 0 ∨ e = 1 := by
        intro e he
        by_contra h
        push Not at h
        exact h.2 (hidem e he h.1)
      rcases indecomposable_pir_dichotomy S hind with hdom | ⟨π, hspec⟩
      · exact splitsIntoCyclic_of_pid S M
      · exact splitsIntoCyclic_of_specialPIR hspec M

end OMA.Proof_mo_413077

theorem OMA.solution : type_of% @OMA.S_mo_413077.main := by
  intro R _ _ M _ _ _
  let eR : R ≃+* (R ⧸ (⊥ : Ideal R)) := (RingEquiv.quotientBot R).symm
  let φ : (R ⧸ (⊥ : Ideal R)) →+* Module.End ℤ M :=
    { toFun := fun s =>
        { toFun := fun m => eR.symm s • m
          map_add' := smul_add _
          map_smul' := fun z m => (smul_comm z (eR.symm s) m).symm }
      map_one' := by ext m; simp
      map_mul' := fun s₁ s₂ => by ext m; simp [mul_smul]
      map_zero' := by ext m; simp
      map_add' := fun s₁ s₂ => by ext m; simp [add_smul] }
  let _ : Module (R ⧸ (⊥ : Ideal R)) M := Module.compHom M φ
  have hsmul : ∀ (r : R) (m : M), eR r • m = r • m := by
    intro r m
    change eR.symm (eR r) • m = r • m
    rw [eR.symm_apply_apply]
  have : Module.Finite (R ⧸ (⊥ : Ideal R)) M := by
    obtain ⟨t, ht⟩ := Module.Finite.fg_top (R := R) (M := M)
    refine ⟨⟨t, ?_⟩⟩
    rw [eq_top_iff]
    intro y _
    have hy : y ∈ Submodule.span R (t : Set M) := ht.symm ▸ Submodule.mem_top
    refine Submodule.span_induction (p := fun z _ => z ∈ Submodule.span (R ⧸ (⊥ : Ideal R)) (t : Set M))
      ?_ ?_ ?_ ?_ hy
    · intro z hz; exact Submodule.subset_span hz
    · exact Submodule.zero_mem _
    · intro a b _ _ ha hb; exact Submodule.add_mem _ ha hb
    · intro r a _ ha
      rw [← hsmul r a]
      exact Submodule.smul_mem _ (eR r) ha
  exact OMA.Proof_mo_413077.splitsIntoCyclic_of_surjective_ringHom
    eR.toRingHom eR.surjective hsmul (OMA.Proof_mo_413077.splitsIntoCyclic_quotient R ⊥ M)
