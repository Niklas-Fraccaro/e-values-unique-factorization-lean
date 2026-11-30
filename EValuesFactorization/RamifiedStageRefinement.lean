import EValuesFactorization.RamifiedRelativeStage
import ManuscriptBaseSimplicity
import WideE.KummerCoordinates
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-! Refinement of the ramified Laurent–log stages and their ordinary fibers. -/

noncomputable section

open Polynomial
open scoped TensorProduct

namespace EValuesFactorization

section Base

variable (k : Type*) [Field k] {q r : ℕ} (hqr : q ∣ r)

local notation "R" => LaurentPolynomial k
local notation "K" => WideE.KummerExtension k

include hqr in
private theorem kummer_refinement_comp :
    (WideE.kummerAlgHom k (r / q)).comp (WideE.kummerAlgHom k q) = WideE.kummerAlgHom k r := by
  apply WideE.laurentAlgHom_ext
  simp only [AlgHom.comp_apply, WideE.kummerAlgHom_apply, WideE.kummer_T, mul_one]
  rw [mul_comm, ← Nat.cast_mul, Nat.mul_div_cancel' hqr]

/-- The ramified coordinate changes by the power `r / q` over the original Laurent line. -/
def ramifiedKummerRefinement : K q →ₐ[R] K r where
  toRingHom := (WideE.KummerExtension.toLaurent k r).symm.toRingHom.comp
    ((WideE.kummer k (r / q)).comp (WideE.KummerExtension.toLaurent k q).toRingHom)
  commutes' p := DFunLike.congr_fun (kummer_refinement_comp k hqr) p

/-- Adjoining the same logarithm to the Kummer refinement gives the transition on bases. -/
def ramifiedLogBaseRefinement : RamifiedLogBase k q →ₐ[R] RamifiedLogBase k r :=
  Polynomial.mapAlgHom (ramifiedKummerRefinement k hqr)

@[simp] theorem ramifiedKummerRefinement_coordinate :
    ramifiedKummerRefinement k hqr (WideE.KummerExtension.power k q 1) =
      (WideE.KummerExtension.power k r 1) ^ (r / q) := by
  apply (WideE.KummerExtension.toLaurent k r).injective
  change WideE.kummer k (r / q) (LaurentPolynomial.T 1) =
    WideE.KummerExtension.toLaurent k r (WideE.KummerExtension.power k r 1 ^ (r / q))
  rw [WideE.KummerExtension.coordinate_pow, WideE.KummerExtension.toLaurent_power,
    WideE.kummer_T, mul_one]

@[simp] theorem ramifiedLogBaseRefinement_coordinate :
    ramifiedLogBaseRefinement k hqr (C (WideE.KummerExtension.power k q 1)) =
      (C (WideE.KummerExtension.power k r 1)) ^ (r / q) := by
  change (C (WideE.KummerExtension.power k q 1)).map
    (ramifiedKummerRefinement k hqr).toRingHom = _
  rw [Polynomial.map_C]
  change C (ramifiedKummerRefinement k hqr (WideE.KummerExtension.power k q 1)) = _
  rw [ramifiedKummerRefinement_coordinate, map_pow]

@[simp] theorem ramifiedLogBaseRefinement_log :
    ramifiedLogBaseRefinement k hqr X = X :=
  Polynomial.map_X _

/-- A positive refinement is a free extension of the logarithmic base. -/
theorem ramifiedLogBaseRefinement_free (hq : 0 < q) (hr : 0 < r) :
    letI : Algebra (RamifiedLogBase k q) (RamifiedLogBase k r) :=
      (ramifiedLogBaseRefinement k hqr).toRingHom.toAlgebra
    Module.Free (RamifiedLogBase k q) (RamifiedLogBase k r) := by
  letI : Algebra (K q) (K r) := (ramifiedKummerRefinement k hqr).toRingHom.toAlgebra
  letI : Algebra (RamifiedLogBase k q) (RamifiedLogBase k r) :=
    (ramifiedLogBaseRefinement k hqr).toRingHom.toAlgebra
  letI : Module.Free (K q) (K r) := by
    change Module.Free (LaurentPolynomial k) (WideE.KummerExtension k (r / q))
    exact WideE.KummerExtension.free k (r / q) (Nat.div_pos (Nat.le_of_dvd hr hqr) hq)
  let e := (Algebra.TensorProduct.comm (K q) (RamifiedLogBase k q) (K r)).trans
    (polyEquivTensor (K q) (K r)).symm
  let f : (RamifiedLogBase k q ⊗[K q] K r) ≃ₐ[RamifiedLogBase k q] RamifiedLogBase k r :=
    AlgEquiv.ofRingEquiv (f := e.toRingEquiv) (by
      intro p
      change (polyEquivTensor (K q) (K r)).symm (1 ⊗ₜ[K q] p) =
        p.map (algebraMap (K q) (K r))
      rw [polyEquivTensor_symm_apply_tmul_eq_smul, one_smul])
  exact Module.Free.of_equiv f.toLinearEquiv

/-- In particular, a positive refinement embeds the logarithmic base. -/
theorem ramifiedLogBaseRefinement_injective (hq : 0 < q) (hr : 0 < r) :
    Function.Injective (ramifiedLogBaseRefinement k hqr) := by
  have he : 0 < r / q := Nat.div_pos (Nat.le_of_dvd hr hqr) hq
  have hi : Function.Injective (fun n : ℤ => ((r / q : ℕ) : ℤ) * n) :=
    fun _ _ h => mul_left_cancel₀ (Nat.cast_ne_zero.mpr he.ne') h
  change Function.Injective (Polynomial.map (ramifiedKummerRefinement k hqr).toRingHom)
  apply Polynomial.map_injective
  exact Finsupp.mapDomain_injective hi

end Base

section Differential

variable (k : Type*) [Field k] {q r : ℕ} (hqr : q ∣ r)

/-- The Euler derivation on the ramified logarithmic base has
`D(u) = u / q` and `D(ℓ) = 1`. -/
def ramifiedLogEulerDerivation (q : ℕ) :
    Derivation k (RamifiedLogBase k q) (RamifiedLogBase k q) :=
  StrictEUnit.manuscriptBaseDerivation q

/-- The power substitution fixes the logarithm and commutes with Euler differentiation. -/
theorem ramifiedLogBaseRefinement_differential [CharZero k] (hq : 0 < q) (hr : 0 < r)
    (p : RamifiedLogBase k q) :
    ramifiedLogEulerDerivation k r (ramifiedLogBaseRefinement k hqr p) =
      ramifiedLogBaseRefinement k hqr (ramifiedLogEulerDerivation k q p) := by
  let e := r / q
  have he : 0 < e := Nat.div_pos (Nat.le_of_dvd hr hqr) hq
  let η : ℤ → ℤ := fun n => (e : ℤ) * n
  have hη : Function.Injective η := fun _ _ h => mul_left_cancel₀ (Nat.cast_ne_zero.mpr he.ne') h
  have hCoeff (a : RamifiedLogBase k q) (j : ℕ) (n : ℤ) :
      WideE.KummerExtension.toLaurent k r ((ramifiedLogBaseRefinement k hqr a).coeff j) n =
        Finsupp.mapDomain η (WideE.KummerExtension.toLaurent k q (a.coeff j)) n := by
    change ((Polynomial.map (WideE.kummer k e) a).coeff j) n = _
    rw [Polynomial.coeff_map]
    rfl
  apply Polynomial.ext
  intro j
  apply (WideE.KummerExtension.toLaurent k r).injective
  apply Finsupp.ext
  intro n
  change ((StrictEUnit.manuscriptBaseDerivation r (ramifiedLogBaseRefinement k hqr p)).coeff j) n =
    WideE.KummerExtension.toLaurent k r
      ((ramifiedLogBaseRefinement k hqr (ramifiedLogEulerDerivation k q p)).coeff j) n
  rw [StrictEUnit.manuscriptBaseDerivation_coeff]
  change WideE.KummerExtension.toLaurent k r ((ramifiedLogBaseRefinement k hqr p).coeff (j + 1)) n
        * (j + 1 : k) +
        ((r : k)⁻¹ * (n : k)) *
          WideE.KummerExtension.toLaurent k r ((ramifiedLogBaseRefinement k hqr p).coeff j) n = _
  rw [hCoeff, hCoeff, hCoeff]
  by_cases hn : n ∈ Set.range η
  · obtain ⟨m, rfl⟩ := hn
    simp only [Finsupp.mapDomain_apply hη]
    have hs : (r : k)⁻¹ * (η m : k) = (q : k)⁻¹ * (m : k) := by
      have hr' : (q : k) * (e : k) = (r : k) := by
        exact_mod_cast Nat.mul_div_cancel' hqr
      have hq' : (q : k) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
      have he' : (e : k) ≠ 0 := Nat.cast_ne_zero.mpr he.ne'
      simp only [η, Int.cast_mul, Int.cast_natCast, ← hr']
      field_simp
      ring
    rw [hs]
    exact (StrictEUnit.manuscriptBaseDerivation_coeff q p j m).symm
  · simp only [Finsupp.mapDomain_notin_range _ _ hn, zero_mul, mul_zero, zero_add]

end Differential

section MarkedPoint

variable (k : Type*) [Field k] {q r : ℕ} (hqr : q ∣ r)

/-- The marked point on the ramified base is `u = 1`, `ℓ = 0`. -/
def ramifiedLogMarkedPoint (q : ℕ) : RamifiedLogBase k q →ₐ[k] k :=
  StrictEUnit.laurentLogBasePoint k

theorem ramifiedLogMarkedPoint_ker (q : ℕ) :
    RingHom.ker (ramifiedLogMarkedPoint k q).toRingHom = ramifiedLogPointIdeal k q :=
  StrictEUnit.laurentLogBasePoint_kernel k

/-- Kummer refinement preserves the marked point. -/
theorem ramifiedLogMarkedPoint_natural :
    (ramifiedLogMarkedPoint k r).comp ((ramifiedLogBaseRefinement k hqr).restrictScalars k) =
      ramifiedLogMarkedPoint k q := by
  apply AlgHom.coe_ringHom_injective
  apply Polynomial.ringHom_ext
  · intro a
    let b : LaurentPolynomial k := a
    change StrictEUnit.laurentLogBasePoint k
        ((C b).map (WideE.kummer k (r / q))) = StrictEUnit.laurentLogBasePoint k (C b)
    rw [Polynomial.map_C, StrictEUnit.laurentLogBasePoint_C, StrictEUnit.laurentLogBasePoint_C]
    clear_value b
    induction b using LaurentPolynomial.induction_on' with
    | add a b ha hb => simp only [map_add, ha, hb]
    | C_mul_T n a =>
      simp only [map_mul, WideE.kummer_C, WideE.kummer_T, StrictEUnit.laurentEvaluateOne_C,
        StrictEUnit.laurentEvaluateOne_T]
  · change ramifiedLogMarkedPoint k r (ramifiedLogBaseRefinement k hqr X) =
      ramifiedLogMarkedPoint k q X
    rw [ramifiedLogBaseRefinement_log]
    rfl

theorem ramifiedLogPointIdeal_le_comap :
    ramifiedLogPointIdeal k q ≤
      (ramifiedLogPointIdeal k r).comap (ramifiedLogBaseRefinement k hqr).toRingHom := by
  intro a ha
  rw [Ideal.mem_comap, ← ramifiedLogMarkedPoint_ker]
  rw [← ramifiedLogMarkedPoint_ker] at ha
  exact (DFunLike.congr_fun (ramifiedLogMarkedPoint_natural k hqr) a).trans ha

end MarkedPoint

section Relative

variable (k : Type*) [Field k] {q r : ℕ} (hqr : q ∣ r)

local notation "R" => LaurentPolynomial k

variable {S T : Type*} [CommRing S] [CommRing T]
  [Algebra (LaurentPolynomial k) S] [Algebra (LaurentPolynomial k) T]
  (f : S →ₐ[LaurentPolynomial k] T)

/-- The ramified stage transition extends the prefactor map and the power map together. -/
def ramifiedRelativeStageRefinement :
    RamifiedRelativeStage k q S →ₐ[R] RamifiedRelativeStage k r T :=
  Algebra.TensorProduct.map f (ramifiedLogBaseRefinement k hqr)

@[simp] theorem ramifiedRelativeStageRefinement_coordinate :
    ramifiedRelativeStageRefinement k hqr f (ramifiedRelativeCoordinate k q S) =
      (ramifiedRelativeCoordinate k r T) ^ (r / q) := by
  rw [ramifiedRelativeCoordinate, ramifiedRelativeStageRefinement, Algebra.TensorProduct.map_tmul,
    map_one, ramifiedLogBaseRefinement_coordinate]
  exact (Algebra.TensorProduct.includeRight :
    RamifiedLogBase k r →ₐ[R] RamifiedRelativeStage k r T).map_pow _ _

@[simp] theorem ramifiedRelativeStageRefinement_log :
    ramifiedRelativeStageRefinement k hqr f (ramifiedRelativeLog k q S) =
      ramifiedRelativeLog k r T := by
  simp only [ramifiedRelativeLog, ramifiedRelativeStageRefinement, Algebra.TensorProduct.map_tmul,
    map_one, ramifiedLogBaseRefinement_log]

theorem ramifiedRelativeStageRefinement_injective [Module.Flat R T]
    (hq : 0 < q) (hr : 0 < r) (hf : Function.Injective f) :
    Function.Injective (ramifiedRelativeStageRefinement k hqr f) := by
  letI := ramifiedLogBase_free k q hq
  let g := ramifiedLogBaseRefinement k hqr
  have he : (ramifiedRelativeStageRefinement k hqr f).toLinearMap =
      TensorProduct.map f.toLinearMap g.toLinearMap := TensorProduct.ext' fun _ _ => rfl
  change Function.Injective (ramifiedRelativeStageRefinement k hqr f).toLinearMap
  rw [he]
  exact TensorProduct.map_injective_of_flat_flat _ _ hf
    (ramifiedLogBaseRefinement_injective k hqr hq hr)

private theorem ramifiedOrdinaryFiberIdeal_le_comap :
    ramifiedOrdinaryFiberIdeal k q S ≤
      (ramifiedOrdinaryFiberIdeal k r T).comap (ramifiedRelativeStageRefinement k hqr f).toRingHom := by
  rw [ramifiedOrdinaryFiberIdeal, Ideal.map_le_iff_le_comap]
  intro x hx
  change ramifiedRelativeStageRefinement k hqr f ((1 : S) ⊗ₜ[R] x) ∈ ramifiedOrdinaryFiberIdeal k r T
  rw [ramifiedRelativeStageRefinement, Algebra.TensorProduct.map_tmul, map_one]
  exact Ideal.mem_map_of_mem (Algebra.TensorProduct.includeRight :
    RamifiedLogBase k r →ₐ[R] RamifiedRelativeStage k r T).toRingHom
    (ramifiedLogPointIdeal_le_comap k hqr hx)

/-- The transition induces a map on the marked ordinary fibers. -/
def ramifiedOrdinaryFiberRefinement :
    (RamifiedRelativeStage k q S ⧸ ramifiedOrdinaryFiberIdeal k q S) →ₐ[R]
      (RamifiedRelativeStage k r T ⧸ ramifiedOrdinaryFiberIdeal k r T) :=
  Ideal.quotientMapₐ (ramifiedOrdinaryFiberIdeal k r T) (ramifiedRelativeStageRefinement k hqr f)
    (ramifiedOrdinaryFiberIdeal_le_comap k hqr f)

local notation "I₀" => Ideal.span {algebraMap R S (LaurentPolynomial.T 1) - 1}
local notation "I₁" => Ideal.span {algebraMap R T (LaurentPolynomial.T 1) - 1}

/-- The prefactor map descends to the quotient at the original point `z = 1`. -/
def prefactorOrdinaryFiberMap : (S ⧸ I₀) →ₐ[R] (T ⧸ I₁) :=
  Ideal.quotientMapₐ I₁ f (by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
    change f (algebraMap R S (LaurentPolynomial.T 1) - 1) ∈ I₁
    rw [map_sub, map_one, f.commutes]
    exact Ideal.mem_span_singleton_self _)

set_option maxRecDepth 4096 in
/-- The canonical identification of the ramified ordinary fiber with the
prefactor fiber is natural in both the ramification degree and the prefactor. -/
theorem ramifiedOrdinaryFiberEquiv_natural :
    ((ramifiedOrdinaryFiberEquiv k r T).restrictScalars R).toAlgHom.comp
        (ramifiedOrdinaryFiberRefinement k hqr f) =
      (prefactorOrdinaryFiberMap k f).comp
        ((ramifiedOrdinaryFiberEquiv k q S).restrictScalars R).toAlgHom := by
  apply AlgHom.ext
  intro x
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (I := I₀) (ramifiedOrdinaryFiberEquiv k q S x)
  have hx : x = Ideal.Quotient.mk _ (algebraMap S (RamifiedRelativeStage k q S) s) :=
    (ramifiedOrdinaryFiberEquiv k q S).injective
      (hs.symm.trans (ramifiedOrdinaryFiberEquiv_class k q S s).symm)
  have hclass : ramifiedRelativeStageRefinement k hqr f
      (algebraMap S (RamifiedRelativeStage k q S) s) =
      algebraMap T (RamifiedRelativeStage k r T) (f s) := by
    change (Algebra.TensorProduct.map f (ramifiedLogBaseRefinement k hqr)) (s ⊗ₜ[R] 1) =
      f s ⊗ₜ[R] 1
    rw [Algebra.TensorProduct.map_tmul, map_one]
  rw [hx]
  change ramifiedOrdinaryFiberEquiv k r T (Ideal.Quotient.mk _
    (ramifiedRelativeStageRefinement k hqr f (algebraMap S (RamifiedRelativeStage k q S) s))) =
      prefactorOrdinaryFiberMap k f
        (ramifiedOrdinaryFiberEquiv k q S (Ideal.Quotient.mk _ (algebraMap S _ s)))
  rw [hclass, ramifiedOrdinaryFiberEquiv_class, ramifiedOrdinaryFiberEquiv_class]
  rfl

end Relative

end EValuesFactorization
