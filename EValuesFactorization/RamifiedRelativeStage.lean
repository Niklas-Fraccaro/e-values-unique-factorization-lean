import WideE.Kummer
import Stage38FormalRamification
import FormalAmbientDifferentialField
import LaurentLogBasePointKernel
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.PolynomialAlgebra
import Mathlib.RingTheory.TensorProduct.Quotient

/-! The relative Kummer and logarithm stage in Proposition 3. -/

noncomputable section

open Polynomial
open scoped TensorProduct

namespace EValuesFactorization

private def adjoinRootBaseChange {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (f : Polynomial R) :
    {e : S ⊗[R] AdjoinRoot f ≃ₐ[S] AdjoinRoot (f.map (algebraMap R S)) //
      e (1 ⊗ₜ[R] AdjoinRoot.root f) = AdjoinRoot.root (f.map (algebraMap R S))} := by
  let g := f.map (algebraMap R S)
  let T := S ⊗[R] AdjoinRoot f
  let ι : AdjoinRoot f →ₐ[R] T := Algebra.TensorProduct.includeRight
  have hroot : aeval (AdjoinRoot.root g) g = 0 :=
    (AdjoinRoot.aeval_eq _).trans (AdjoinRoot.mk_self)
  have ha : aeval (AdjoinRoot.root g) f = 0 := by
    simpa only [aeval_def, g, Polynomial.eval₂_map,
      ← IsScalarTower.algebraMap_eq R S (AdjoinRoot g)] using hroot
  let a := AdjoinRoot.liftHom f (AdjoinRoot.root g) ha
  let φ : T →ₐ[S] AdjoinRoot g :=
    Algebra.TensorProduct.lift (Algebra.ofId S _) a (fun _ _ => Commute.all _ _)
  have hb : aeval (ι (AdjoinRoot.root f)) g = 0 := by
    simpa only [aeval_def, g, Polynomial.eval₂_map, ← IsScalarTower.algebraMap_eq R S T]
      using AdjoinRoot.aeval_algHom_eq_zero f ι
  let ψ : AdjoinRoot g →ₐ[S] T := AdjoinRoot.liftHom g (ι (AdjoinRoot.root f)) hb

  have hφ : φ (ι (AdjoinRoot.root f)) = AdjoinRoot.root g := by
    change φ (1 ⊗ₜ[R] AdjoinRoot.root f) = AdjoinRoot.root g
    rw [show φ = Algebra.TensorProduct.lift (Algebra.ofId S _) a (fun _ _ => Commute.all _ _) from rfl,
      Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    exact AdjoinRoot.liftHom_root f ha
  have hψ : ψ (AdjoinRoot.root g) = ι (AdjoinRoot.root f) :=
    AdjoinRoot.liftHom_root _ _
  refine ⟨AlgEquiv.ofAlgHom φ ψ ?_ ?_, hφ⟩
  · apply AdjoinRoot.algHom_ext
    change φ (ψ (AdjoinRoot.root g)) = AdjoinRoot.root g
    rw [hψ, hφ]
  · apply Algebra.TensorProduct.ext
    · exact Subsingleton.elim _ _
    · apply AdjoinRoot.algHom_ext
      change ψ (φ (ι (AdjoinRoot.root f))) = ι (AdjoinRoot.root f)
      rw [hφ, hψ]

private def polynomialTensorBaseChange {R S A : Type*} [CommRing R] [CommRing S]
    [CommRing A] [Algebra R S] [Algebra R A] :
    S ⊗[R] Polynomial A ≃ₐ[S] Polynomial (S ⊗[R] A) := by
  let e : S ⊗[R] Polynomial A ≃ₐ[R] Polynomial (S ⊗[R] A) :=
    (Algebra.TensorProduct.congr (AlgEquiv.refl : S ≃ₐ[R] S) (polyEquivTensor R A)).trans
      ((Algebra.TensorProduct.assoc R S A (Polynomial R)).symm.trans
        (polyEquivTensor R (S ⊗[R] A)).symm)
  refine AlgEquiv.ofRingEquiv (f := e.toRingEquiv) ?_
  intro s
  change e (s ⊗ₜ[R] (1 : Polynomial A)) = C (s ⊗ₜ[R] (1 : A))
  simp only [e, AlgEquiv.trans_apply, Algebra.TensorProduct.congr_apply,
    Algebra.TensorProduct.map_tmul, AlgEquiv.coe_algHom, AlgEquiv.coe_refl, id_eq, map_one]
  rw [show (1 : A ⊗[R] Polynomial R) = 1 ⊗ₜ[R] 1 from rfl,
    Algebra.TensorProduct.assoc_symm_tmul,
    polyEquivTensor_symm_apply_tmul_eq_smul, Polynomial.map_one, Algebra.smul_def, mul_one]
  rfl


private theorem polynomialTensorBaseChange_right {R S A : Type*} [CommRing R] [CommRing S]
    [CommRing A] [Algebra R S] [Algebra R A] (p : Polynomial A) :
    polynomialTensorBaseChange (1 ⊗ₜ[R] p : S ⊗[R] Polynomial A) =
      p.map (Algebra.TensorProduct.includeRight (R := R) (A := S)).toRingHom := by
  let e := polynomialTensorBaseChange (R := R) (S := S) (A := A)
  let ι : A →ₐ[R] S ⊗[R] A := Algebra.TensorProduct.includeRight
  let θ : Polynomial A →ₐ[R] S ⊗[R] Polynomial A := Algebra.TensorProduct.includeRight
  have hC (a : A) : polyEquivTensor R A (C a) = a ⊗ₜ[R] (1 : Polynomial R) := by
    apply (polyEquivTensor R A).symm.injective
    rw [AlgEquiv.symm_apply_apply, polyEquivTensor_symm_apply_tmul_eq_smul,
      Polynomial.map_one, Algebra.smul_def, mul_one]
    rfl
  have hX : polyEquivTensor R A X = (1 : A) ⊗ₜ[R] (X : Polynomial R) := by
    apply (polyEquivTensor R A).symm.injective
    rw [AlgEquiv.symm_apply_apply, polyEquivTensor_symm_apply_tmul_eq_smul, one_smul,
      Polynomial.map_X]
  have he : e.toRingHom.comp θ.toRingHom = Polynomial.mapRingHom ι.toRingHom := by
    apply Polynomial.ringHom_ext
    · intro a
      change (polyEquivTensor R (S ⊗[R] A)).symm ((Algebra.TensorProduct.assoc R S A
        (Polynomial R)).symm ((Algebra.TensorProduct.congr (AlgEquiv.refl : S ≃ₐ[R] S)
          (polyEquivTensor R A)) (1 ⊗ₜ[R] C a))) = (C a).map ι.toRingHom
      simp only [Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
      change (polyEquivTensor R (S ⊗[R] A)).symm
        ((Algebra.TensorProduct.assoc R S A (Polynomial R)).symm
          (1 ⊗ₜ[R] polyEquivTensor R A (C a))) = _
      rw [hC, Algebra.TensorProduct.assoc_symm_tmul, polyEquivTensor_symm_apply_tmul_eq_smul,
        Polynomial.map_one, Algebra.smul_def, mul_one, Polynomial.map_C]
      rfl
    · change (polyEquivTensor R (S ⊗[R] A)).symm ((Algebra.TensorProduct.assoc R S A
        (Polynomial R)).symm ((Algebra.TensorProduct.congr (AlgEquiv.refl : S ≃ₐ[R] S)
          (polyEquivTensor R A)) (1 ⊗ₜ[R] X))) = X.map ι.toRingHom
      simp only [Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
      change (polyEquivTensor R (S ⊗[R] A)).symm
        ((Algebra.TensorProduct.assoc R S A (Polynomial R)).symm
          (1 ⊗ₜ[R] polyEquivTensor R A X)) = _
      rw [hX, Algebra.TensorProduct.assoc_symm_tmul, polyEquivTensor_symm_apply_tmul_eq_smul,
        Polynomial.map_X, Polynomial.map_X]
      change (1 : S ⊗[R] A) • (X : Polynomial (S ⊗[R] A)) = X
      exact one_smul _ _
  exact DFunLike.congr_fun he p

section Stage

variable (k : Type*) [Field k] (q : ℕ)

/-- The Kummer and logarithm base with structural map sending `z` to `u ^ q`. -/
abbrev RamifiedLogBase := Polynomial (WideE.KummerExtension k q)

/-- The logarithmic base has the defining Kummer equation over the original Laurent base. -/
def ramifiedLogPresentation (hq : 0 < q) :
    RamifiedLogBase k q ≃ₐ[LaurentPolynomial k]
      Polynomial (AdjoinRoot (WideE.KummerExtension.polynomial k q)) :=
  Polynomial.mapAlgEquiv (WideE.KummerExtension.adjoinRootEquiv k q hq).symm

variable (S : Type*) [CommRing S] [Algebra (LaurentPolynomial k) S]

/-- The prefactor algebra after adjoining the ramified coordinate and logarithm. -/
abbrev RamifiedRelativeStage := S ⊗[LaurentPolynomial k] RamifiedLogBase k q

/-- The polynomial whose root is the relative ramified coordinate. -/
def relativeKummerPolynomial : Polynomial S :=
  X ^ q - C (algebraMap (LaurentPolynomial k) S (LaurentPolynomial.T 1))


private def relativeKummerPresentation (hq : 0 < q) :
    {e : S ⊗[LaurentPolynomial k] (WideE.KummerExtension k q) ≃ₐ[S]
        AdjoinRoot (relativeKummerPolynomial k q S) //
      e (1 ⊗ₜ[LaurentPolynomial k] WideE.KummerExtension.power k q 1) =
        AdjoinRoot.root (relativeKummerPolynomial k q S)} := by
  let f := WideE.KummerExtension.polynomial k q
  let a := WideE.KummerExtension.adjoinRootEquiv k q hq
  let b := adjoinRootBaseChange (S := S) f
  let e := (Algebra.TensorProduct.congr (AlgEquiv.refl : S ≃ₐ[S] S) a.symm).trans b.val
  have ha : a.symm (WideE.KummerExtension.power k q 1) = AdjoinRoot.root f := by
    apply a.injective
    rw [a.apply_symm_apply]
    exact (WideE.KummerExtension.adjoinRootEquiv_root k q hq).symm
  have he : e (1 ⊗ₜ[LaurentPolynomial k] WideE.KummerExtension.power k q 1) =
      AdjoinRoot.root (f.map (algebraMap (LaurentPolynomial k) S)) := by
    simp only [e, AlgEquiv.trans_apply, Algebra.TensorProduct.congr_apply,
      Algebra.TensorProduct.map_tmul]
    change b.val (1 ⊗ₜ[LaurentPolynomial k] a.symm (WideE.KummerExtension.power k q 1)) = _
    rw [ha]
    exact b.property
  have hpoly : f.map (algebraMap (LaurentPolynomial k) S) = relativeKummerPolynomial k q S := by
    simp [f, WideE.KummerExtension.polynomial, relativeKummerPolynomial]
  exact hpoly ▸ ⟨e, he⟩

/-- The relative tensor base is `(S[U]/(U^q-z))[L]`. -/
def ramifiedRelativePresentation (hq : 0 < q) :
    RamifiedRelativeStage k q S ≃ₐ[S] Polynomial (AdjoinRoot (relativeKummerPolynomial k q S)) :=
  polynomialTensorBaseChange.trans (Polynomial.mapAlgEquiv (relativeKummerPresentation k q S hq).val)

/-- The Kummer and logarithm base is free over the initial Laurent base. -/
theorem ramifiedLogBase_free (hq : 0 < q) : Module.Free (LaurentPolynomial k) (RamifiedLogBase k q) := by
  letI := WideE.KummerExtension.free k q hq
  letI := Module.Free.of_basis (Polynomial.basisMonomials (WideE.KummerExtension k q))
  exact Module.Free.trans (S := WideE.KummerExtension k q)

/-- The relative stage is free over its prefactor algebra. -/
theorem ramifiedRelativeStage_free (hq : 0 < q) : Module.Free S (RamifiedRelativeStage k q S) := by
  letI := ramifiedLogBase_free k q hq
  infer_instance


/-- The two equations defining the ordinary log base point. -/
def ramifiedLogPointIdeal : Ideal (RamifiedLogBase k q) :=
  Ideal.span {C (WideE.KummerExtension.power k q 1) - 1, X}

private def ramifiedLogQuotientEquiv :
    (RamifiedLogBase k q ⧸ ramifiedLogPointIdeal k q) ≃ₐ[LaurentPolynomial k]
      (LaurentPolynomial k ⧸ WideE.evaluationIdeal k) := by
  let e : RamifiedLogBase k q ≃ₐ[k] StrictEUnit.LaurentLogBase k :=
    Polynomial.mapAlgEquiv
      { WideE.KummerExtension.toLaurent k q with commutes' := fun _ => rfl }
  have he : StrictEUnit.laurentLogBasePointIdeal k =
      (ramifiedLogPointIdeal k q).map e.toRingHom := by
    rw [ramifiedLogPointIdeal, Ideal.map_span, Set.image_insert_eq, Set.image_singleton]
    change Ideal.span {C (LaurentPolynomial.T 1) - 1, X} =
      Ideal.span {e.toRingHom (C (WideE.KummerExtension.power k q 1) - 1), e.toRingHom X}
    rw [map_sub, map_one]
    change Ideal.span {C (LaurentPolynomial.T 1) - 1, X} =
      Ideal.span {e (C (WideE.KummerExtension.power k q 1)) - 1, e X}
    simp only [e, Polynomial.coe_mapAlgEquiv, Polynomial.map_C, Polynomial.map_X]
    rfl
  let eQ := (Ideal.quotientEquivAlg _ _ e he).trans
    (StrictEUnit.laurentLogBasePointQuotientEquiv k)
  let eR := WideE.evaluationQuotientEquiv k
  refine AlgEquiv.ofRingEquiv (f := eQ.toRingEquiv.trans eR.symm) ?_
  intro r
  apply eR.injective
  change eR (eR.symm (eQ (Ideal.Quotient.mk _ (algebraMap (LaurentPolynomial k) _ r)))) =
    eR (Ideal.Quotient.mk _ r)
  rw [RingEquiv.apply_symm_apply, WideE.evaluationQuotientEquiv_mk]
  change StrictEUnit.laurentLogBasePointQuotientEquiv k
      (Ideal.Quotient.mk _ (e (algebraMap (LaurentPolynomial k) _ r))) = _
  rw [StrictEUnit.laurentLogBasePointQuotientEquiv_mk]
  change StrictEUnit.laurentLogBasePoint k
    (e (C (algebraMap (LaurentPolynomial k) (WideE.KummerExtension k q) r))) = _
  simp only [e, Polynomial.coe_mapAlgEquiv, Polynomial.map_C]
  change StrictEUnit.laurentLogBasePoint k (C (WideE.kummer k q r)) = _
  rw [StrictEUnit.laurentLogBasePoint_C]
  have h : StrictEUnit.laurentEvaluateOne k =
      { WideE.evalAtOne k with commutes' := WideE.evalAtOne_C k } := by
    apply AlgHom.ext
    intro p
    change StrictEUnit.laurentEvaluateOne k p = WideE.evalAtOne k p
    induction p using LaurentPolynomial.induction_on' with
    | add p r hp hr => simp only [map_add, hp, hr]
    | C_mul_T n a => simp
  rw [h]
  exact WideE.evalAtOne_kummer k q r

set_option maxRecDepth 4096 in
private def tensorOrdinaryFiber {R S Q : Type*} [CommRing R] [CommRing S] [CommRing Q]
    [Algebra R S] [Algebra R Q] (I : Ideal R) (J : Ideal Q)
    (e : (Q ⧸ J) ≃ₐ[R] (R ⧸ I)) :
    ((S ⊗[R] Q) ⧸ J.map (Algebra.TensorProduct.includeRight (R := R) (A := S)).toRingHom) ≃ₐ[S]
      (S ⧸ I.map (algebraMap R S)) := by
  let P := S ⊗[R] Q
  letI : Algebra Q P := Algebra.TensorProduct.rightAlgebra
  letI : IsScalarTower R Q P := Algebra.TensorProduct.right_isScalarTower
  let swap : P ≃ₐ[Q] Q ⊗[R] S :=
    AlgEquiv.ofRingEquiv (f := (Algebra.TensorProduct.comm R S Q).toRingEquiv) (fun _ => rfl)
  let e₀ := (Algebra.TensorProduct.quotIdealMapEquivTensorQuot P J).restrictScalars R
  let e₁ := (Algebra.TensorProduct.comm Q P (Q ⧸ J)).restrictScalars R
  let e₂ := (Algebra.TensorProduct.congr (AlgEquiv.refl : (Q ⧸ J) ≃ₐ[Q] (Q ⧸ J))
    swap).restrictScalars R
  let e₃ := (Algebra.TensorProduct.cancelBaseChange R Q Q (Q ⧸ J) S).restrictScalars R
  let e₄ := Algebra.TensorProduct.congr e (AlgEquiv.refl : S ≃ₐ[R] S)
  let e₅ := Algebra.TensorProduct.comm R (R ⧸ I) S
  let e₆ := ((Algebra.TensorProduct.quotIdealMapEquivTensorQuot S I).restrictScalars R).symm
  let E := e₀.trans (e₁.trans (e₂.trans (e₃.trans (e₄.trans (e₅.trans e₆)))))
  refine AlgEquiv.ofRingEquiv (f := E.toRingEquiv) ?_
  intro s
  change E (Ideal.Quotient.mk (J.map (algebraMap Q P)) (s ⊗ₜ[R] (1 : Q))) =
    Ideal.Quotient.mk (I.map (algebraMap R S)) s
  have h₀ : e₀ (Ideal.Quotient.mk _ (s ⊗ₜ[R] (1 : Q))) =
      (s ⊗ₜ[R] (1 : Q)) ⊗ₜ[Q] (1 : Q ⧸ J) := rfl
  have h₁ : e₁ ((s ⊗ₜ[R] (1 : Q)) ⊗ₜ[Q] (1 : Q ⧸ J)) =
      (1 : Q ⧸ J) ⊗ₜ[Q] (s ⊗ₜ[R] (1 : Q)) := rfl
  have h₂ : e₂ ((1 : Q ⧸ J) ⊗ₜ[Q] (s ⊗ₜ[R] (1 : Q))) =
      (1 : Q ⧸ J) ⊗ₜ[Q] ((1 : Q) ⊗ₜ[R] s) := rfl
  have h₃ : e₃ ((1 : Q ⧸ J) ⊗ₜ[Q] ((1 : Q) ⊗ₜ[R] s)) = (1 : Q ⧸ J) ⊗ₜ[R] s := by
    change Algebra.TensorProduct.cancelBaseChange R Q Q (Q ⧸ J) S
      ((1 : Q ⧸ J) ⊗ₜ[Q] ((1 : Q) ⊗ₜ[R] s)) = _
    rw [Algebra.TensorProduct.cancelBaseChange_tmul, one_smul]
  have h₄ : e₄ ((1 : Q ⧸ J) ⊗ₜ[R] s) = (1 : R ⧸ I) ⊗ₜ[R] s := by
    simp [e₄]
  have h₅ : e₅ ((1 : R ⧸ I) ⊗ₜ[R] s) = s ⊗ₜ[R] (1 : R ⧸ I) := rfl
  have h₆ : e₆ (s ⊗ₜ[R] (1 : R ⧸ I)) = Ideal.Quotient.mk _ s := by
    change (Algebra.TensorProduct.quotIdealMapEquivTensorQuot S I).symm
      (s ⊗ₜ[R] (1 : R ⧸ I)) = _
    rw [← map_one (Ideal.Quotient.mk I), Algebra.TensorProduct.quotIdealMapEquivTensorQuot_symm_tmul,
      one_smul]
    rfl
  change e₆ (e₅ (e₄ (e₃ (e₂ (e₁ (e₀ _)))))) = _
  rw [h₀, h₁, h₂, h₃, h₄, h₅, h₆]

/-- The element `u` in the relative algebra. -/
def ramifiedRelativeCoordinate : RamifiedRelativeStage k q S :=
  1 ⊗ₜ[LaurentPolynomial k] C (WideE.KummerExtension.power k q 1)

/-- The polynomial logarithm variable in the relative algebra. -/
def ramifiedRelativeLog : RamifiedRelativeStage k q S :=
  1 ⊗ₜ[LaurentPolynomial k] X

/-- The defining ideal of the specialization `u = 1, L = 0`. -/
def ramifiedOrdinaryFiberIdeal : Ideal (RamifiedRelativeStage k q S) :=
  (ramifiedLogPointIdeal k q).map
    (Algebra.TensorProduct.includeRight (R := LaurentPolynomial k) (A := S)).toRingHom

theorem ramifiedOrdinaryFiberIdeal_eq_span :
    ramifiedOrdinaryFiberIdeal k q S =
      Ideal.span {ramifiedRelativeCoordinate k q S - 1, ramifiedRelativeLog k q S} := by
  rw [ramifiedOrdinaryFiberIdeal, ramifiedLogPointIdeal, Ideal.map_span,
    Set.image_insert_eq, Set.image_singleton, map_sub, map_one]
  rfl

/-- The ordinary fiber is canonically the prefactor fiber `S/(z - 1)`. -/
def ramifiedOrdinaryFiberEquiv :
    (RamifiedRelativeStage k q S ⧸ ramifiedOrdinaryFiberIdeal k q S) ≃ₐ[S]
      (S ⧸ Ideal.span {algebraMap (LaurentPolynomial k) S (LaurentPolynomial.T 1) - 1}) := by
  have h : (WideE.evaluationIdeal k).map (algebraMap (LaurentPolynomial k) S) =
      Ideal.span {algebraMap (LaurentPolynomial k) S (LaurentPolynomial.T 1) - 1} := by
    rw [WideE.evaluationIdeal, Ideal.map_span, Set.image_singleton, map_sub, map_one]
  exact (tensorOrdinaryFiber _ _ (ramifiedLogQuotientEquiv k q)).trans
    (Ideal.quotientEquivAlgOfEq S h)

set_option maxRecDepth 4096 in
@[simp] theorem ramifiedOrdinaryFiberEquiv_class (s : S) :
    ramifiedOrdinaryFiberEquiv k q S
      (Ideal.Quotient.mk _ (algebraMap S (RamifiedRelativeStage k q S) s)) =
      Ideal.Quotient.mk _ s :=
  (ramifiedOrdinaryFiberEquiv k q S).commutes s

end Stage


section Series

open StrictEUnit
open scoped BigOperators

variable (k : Type*) [Field k] (q : ℕ) (hq : 0 < q)

private theorem ramifiedSeries_coeff_sum
    (a : Fin q → LaurentSeries k) (i : Fin q) (n : ℤ) :
    (∑ l : Fin q, HahnSeries.single (l.val : ℤ) (1 : k) *
      stage38_laurentRamification q hq.ne' (a l)).coeff ((q : ℤ) * n + i.val) =
      (a i).coeff n := by
  rw [HahnSeries.coeff_sum, Finset.sum_eq_single i]
  · rw [HahnSeries.coeff_single_mul_add, one_mul, stage38_laurentRamification_coeff]
  · intro j _ hji
    have hshift : (q : ℤ) * n + i.val = ((q : ℤ) * n + i.val - j.val) + j.val := by omega
    rw [hshift, HahnSeries.coeff_single_mul_add, one_mul]
    apply stage38_laurentRamification_coeff_outside
    rintro ⟨m, hm⟩
    change (q : ℤ) * m = (q : ℤ) * n + i.val - j.val at hm
    have hd : (q : ℤ) ∣ (i.val : ℤ) - j.val := by
      refine ⟨m - n, ?_⟩
      rw [mul_sub]
      omega
    have hi : (i.val : ℤ) < (q : ℤ) := by exact_mod_cast i.isLt
    have hj : (j.val : ℤ) < (q : ℤ) := by exact_mod_cast j.isLt
    apply hji
    apply Fin.ext
    have hzero : (i.val : ℤ) - j.val = 0 := by
      by_cases hle : (j.val : ℤ) ≤ i.val
      · exact Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega) (by omega) hd
      · have hneg : (q : ℤ) ∣ -((i.val : ℤ) - j.val) := dvd_neg.mpr hd
        have hz := Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega) (by omega) hneg
        omega
    omega
  · simp

variable (S : Type*) [CommRing S] [Algebra (LaurentPolynomial k) S]
variable (j : S →+* LaurentSeries k)
variable (hz : j (algebraMap (LaurentPolynomial k) S (LaurentPolynomial.T 1)) =
  HahnSeries.single 1 1)

private def relativeKummerSeriesMap :
    AdjoinRoot (relativeKummerPolynomial k q S) →+* LaurentSeries k := by
  let σ := stage38_laurentRamification (K := k) q hq.ne'
  refine AdjoinRoot.lift (σ.toRingHom.comp j) (HahnSeries.single 1 1) ?_
  simp only [relativeKummerPolynomial, Polynomial.eval₂_sub, Polynomial.eval₂_pow,
    Polynomial.eval₂_X, Polynomial.eval₂_C, RingHom.comp_apply, hz]
  rw [HahnSeries.single_pow, one_pow]
  apply sub_eq_zero.mpr
  have h : σ (HahnSeries.single 1 1) =
      HahnSeries.single (StrictEUnit.stage38_exponentScale q 1) (1 : k) :=
    HahnSeries.embDomain_single
  simpa [StrictEUnit.stage38_exponentScale] using h.symm


variable [Nontrivial S]

private def relativeKummerBasis :
    Basis (Fin q) S (AdjoinRoot (relativeKummerPolynomial k q S)) :=
  let hmonic : (relativeKummerPolynomial k q S).Monic := Polynomial.monic_X_pow_sub_C _ hq.ne'
  let b₀ := AdjoinRoot.powerBasis' hmonic
  let hd : b₀.dim = q := Polynomial.natDegree_X_pow_sub_C
  b₀.basis.reindex (finCongr hd)

private theorem relativeKummerSeriesMap_expansion
    (x : AdjoinRoot (relativeKummerPolynomial k q S)) :
    relativeKummerSeriesMap k q hq S j hz x =
      ∑ i : Fin q, HahnSeries.single (i.val : ℤ) (1 : k) *
        stage38_laurentRamification q hq.ne' (j ((relativeKummerBasis k q hq S).repr x i)) := by
  let f := relativeKummerPolynomial k q S
  let φ := relativeKummerSeriesMap k q hq S j hz
  let b := relativeKummerBasis k q hq S
  have hb (i : Fin q) : b i = AdjoinRoot.root f ^ (i.val) := by
    simp only [b, relativeKummerBasis, Basis.reindex_apply, PowerBasis.basis_eq_pow,
      finCongr_symm, finCongr_apply_coe]
    rfl
  have hroot : φ (AdjoinRoot.root f) = HahnSeries.single 1 1 := by
    simp only [φ, f, relativeKummerSeriesMap, AdjoinRoot.lift_root]
  have hscalar (a : S) : φ (algebraMap S (AdjoinRoot f) a) =
      stage38_laurentRamification q hq.ne' (j a) := by
    simp only [φ, f, relativeKummerSeriesMap, AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of,
      RingHom.comp_apply]
    rfl
  have hpow (i : Fin q) : φ (b i) = HahnSeries.single (i.val : ℤ) (1 : k) := by
    rw [hb, map_pow, hroot, HahnSeries.single_pow, one_pow, nsmul_one]
  change φ x = ∑ i, HahnSeries.single (i.val : ℤ) (1 : k) *
    stage38_laurentRamification q hq.ne' (j (b.repr x i))
  calc
    φ x = φ (∑ i, b.repr x i • b i) := congrArg φ (b.sum_repr x).symm
    _ = _ := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Algebra.smul_def, map_mul, hscalar, hpow, mul_comm]

private theorem relativeKummerSeriesMap_injective (hj : Function.Injective j) :
    Function.Injective (relativeKummerSeriesMap k q hq S j hz) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  rw [relativeKummerSeriesMap_expansion] at hx
  let b := relativeKummerBasis k q hq S
  have hh (i : Fin q) : j (b.repr x i) = 0 := by
    apply HahnSeries.ext
    funext n
    have he := ramifiedSeries_coeff_sum k q hq (fun l => j (b.repr x l)) i n
    rw [hx] at he
    exact he.symm
  rw [← b.sum_repr x]
  apply Finset.sum_eq_zero
  intro i _
  rw [show b.repr x i = 0 from hj ((hh i).trans (map_zero j).symm), zero_smul]

omit [Nontrivial S] in
/-- Substitute the ramified Laurent coordinate while retaining the logarithm indeterminate. -/
def ramifiedRelativeSeriesMap :
    RamifiedRelativeStage k q S →+* RatFunc (LaurentSeries k) :=
  (algebraMap (Polynomial (LaurentSeries k)) (RatFunc (LaurentSeries k))).comp
    ((Polynomial.mapRingHom (relativeKummerSeriesMap k q hq S j hz)).comp
      (ramifiedRelativePresentation k q S hq).toRingHom)

theorem ramifiedRelativeSeriesMap_injective (hj : Function.Injective j) :
    Function.Injective (ramifiedRelativeSeriesMap k q hq S j hz) :=
  (RatFunc.algebraMap_injective _).comp
    ((Polynomial.map_injective _ (relativeKummerSeriesMap_injective k q hq S j hz hj)).comp
      (ramifiedRelativePresentation k q S hq).injective)

omit [Nontrivial S] in
@[simp] theorem ramifiedRelativeSeriesMap_scalar (s : S) :
    ramifiedRelativeSeriesMap k q hq S j hz (algebraMap S (RamifiedRelativeStage k q S) s) =
      algebraMap (Polynomial (LaurentSeries k)) (RatFunc (LaurentSeries k))
        (C (stage38_laurentRamification q hq.ne' (j s))) := by
  change (algebraMap (Polynomial (LaurentSeries k)) (RatFunc (LaurentSeries k)))
    (Polynomial.map _ (ramifiedRelativePresentation k q S hq (algebraMap S _ s))) = _
  rw [AlgEquiv.commutes, Polynomial.algebraMap_apply, Polynomial.map_C]
  simp only [relativeKummerSeriesMap, AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of,
    RingHom.comp_apply]
  rfl

omit [Nontrivial S] in
/-- The right factor in the relative embedding is the ordinary formal Laurent–log inclusion. -/
theorem ramifiedRelativeSeriesMap_right
    (hjC : ∀ a : k,
      j (algebraMap (LaurentPolynomial k) S (LaurentPolynomial.C a)) = HahnSeries.C a)
    (p : RamifiedLogBase k q) :
    ramifiedRelativeSeriesMap k q hq S j hz (1 ⊗ₜ[LaurentPolynomial k] p) =
      StrictEUnit.formalBaseEmbedding (p.map (WideE.KummerExtension.toLaurent k q).toRingHom) := by
  let e := (relativeKummerPresentation k q S hq).val
  let a := WideE.KummerExtension.toLaurent k q
  let σ := stage38_laurentRamification (K := k) q hq.ne'
  let φ := relativeKummerSeriesMap k q hq S j hz
  let ι : WideE.KummerExtension k q →ₐ[LaurentPolynomial k]
    S ⊗[LaurentPolynomial k] WideE.KummerExtension k q := Algebra.TensorProduct.includeRight
  let ψ := φ.comp (e.toRingHom.comp ι.toRingHom)
  let ρ := StrictEUnit.laurentPolynomialToSeries (k := k)
  have hC (c : k) : ψ (a.symm (LaurentPolynomial.C c)) = ρ (LaurentPolynomial.C c) := by
    have hc : a.symm (LaurentPolynomial.C c) =
        algebraMap (LaurentPolynomial k) (WideE.KummerExtension k q) (LaurentPolynomial.C c) := by
      apply a.injective
      rw [a.apply_symm_apply]
      exact (WideE.kummer_C k q c).symm
    rw [hc]
    change φ (e (ι (algebraMap (LaurentPolynomial k) _ (LaurentPolynomial.C c)))) = _
    rw [ι.commutes, IsScalarTower.algebraMap_apply (LaurentPolynomial k) S _, e.commutes]
    simp only [φ, relativeKummerSeriesMap, AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of,
      RingHom.comp_apply, hjC]
    change σ (HahnSeries.C c) = ρ (LaurentPolynomial.C c)
    rw [← LaurentSeries.algebraMap_apply, LaurentPolynomial.C_eq_algebraMap, σ.commutes, ρ.commutes]
  have hT : ψ (a.symm (LaurentPolynomial.T 1)) = ρ (LaurentPolynomial.T 1) := by
    change φ (e (1 ⊗ₜ[LaurentPolynomial k] WideE.KummerExtension.power k q 1)) =
      ρ (LaurentPolynomial.T 1)
    rw [(relativeKummerPresentation k q S hq).property]
    rw [show ρ (LaurentPolynomial.T 1) = HahnSeries.single 1 (1 : k) from
      StrictEUnit.laurentPolynomialToSeries_single 1 1]
    simp only [φ, relativeKummerSeriesMap, AdjoinRoot.lift_root]
  have h₀ : ψ.comp a.symm.toRingHom = ρ.toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial k))
    apply Polynomial.ringHom_ext
    · intro c
      change ψ (a.symm (Polynomial.toLaurent (C c))) = ρ (Polynomial.toLaurent (C c))
      simpa only [Polynomial.toLaurent_C] using hC c
    · change ψ (a.symm (Polynomial.toLaurent X)) = ρ (Polynomial.toLaurent X)
      simpa only [Polynomial.toLaurent_X] using hT
  have hψ : ψ = ρ.toRingHom.comp a.toRingHom := by
    apply RingHom.ext
    intro y
    have hy := DFunLike.congr_fun h₀ (a y)
    change ψ (a.symm (a y)) = ρ (a y) at hy
    simpa only [RingEquiv.symm_apply_apply] using hy
  change (algebraMap (Polynomial (LaurentSeries k)) (RatFunc (LaurentSeries k)))
      ((Polynomial.map e.toRingHom
        (polynomialTensorBaseChange (1 ⊗ₜ[LaurentPolynomial k] p : RamifiedRelativeStage k q S))).map φ) =
    (algebraMap (Polynomial (LaurentSeries k)) (RatFunc (LaurentSeries k)))
      ((p.map a.toRingHom).map ρ.toRingHom)
  rw [polynomialTensorBaseChange_right]
  simp only [Polynomial.map_map]
  change (algebraMap (Polynomial (LaurentSeries k)) (RatFunc (LaurentSeries k))) (p.map ψ) = _
  rw [hψ]

/-- A scalar Laurent series in the ramified image already comes from the prefactor. -/
theorem ramifiedRelativeSeriesMap_exists_scalar_of_eq
    (x : RamifiedRelativeStage k q S) (t : LaurentSeries k)
    (h : ramifiedRelativeSeriesMap k q hq S j hz x =
      RatFunc.C (stage38_laurentRamification q hq.ne' t)) :
    ∃ s : S, j s = t := by
  let φ := relativeKummerSeriesMap k q hq S j hz
  let p := ramifiedRelativePresentation k q S hq x
  have hp : p.map φ = C (stage38_laurentRamification q hq.ne' t) := by
    apply RatFunc.algebraMap_injective (LaurentSeries k)
    rw [RatFunc.algebraMap_C]
    exact h
  have hp₀ : φ (p.coeff 0) = stage38_laurentRamification q hq.ne' t := by
    have hc := congrArg (fun a : Polynomial (LaurentSeries k) => a.coeff 0) hp
    simpa only [Polynomial.coeff_map, Polynomial.coeff_C_zero] using hc
  let b := relativeKummerBasis k q hq S
  let i₀ : Fin q := ⟨0, hq⟩
  refine ⟨b.repr (p.coeff 0) i₀, ?_⟩
  apply HahnSeries.ext
  funext n
  have he := ramifiedSeries_coeff_sum k q hq (fun i => j (b.repr (p.coeff 0) i)) i₀ n
  change relativeKummerSeriesMap k q hq S j hz (p.coeff 0) = _ at hp₀
  rw [relativeKummerSeriesMap_expansion] at hp₀
  rw [hp₀] at he
  simpa only [i₀, Nat.cast_zero, add_zero, stage38_laurentRamification_coeff] using he.symm

end Series

end EValuesFactorization
