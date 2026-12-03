import EValuesFactorization.AbsoluteDeckFaithfulMatrix
import EValuesFactorization.AbsoluteFiniteSemidirectCoordinate
import EValuesFactorization.AbsoluteKummerDeckPoints
import EValuesFactorization.AbsoluteRamifiedStageTorsor
import EValuesFactorization.RelativeTensorBaseChange

/-! The proper absolute quotient preserves the original Kummer character
on its literal cyclic components. -/

namespace EValuesFactorization

noncomputable section

open Function WideE StrictEUnit
open scoped TensorProduct Polynomial

section Kummer

variable {k S H G : Type*} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing S] [Algebra k S] [Algebra (LaurentPolynomial k) S]
  [IsScalarTower k (LaurentPolynomial k) S]
  [CommRing H] [HopfAlgebra k H] [CommRing G] [HopfAlgebra k G] {q : ℕ}

local notation "R" => LaurentPolynomial k
local notation "Q" => RamifiedLogBase k q
local notation "P" => RamifiedRelativeStage k q S
local notation "J" => P ⊗[k] H
local notation "M" => Fin q → H[X]

local instance absoluteKummerMarkStageRing : CommRing P := Algebra.TensorProduct.instCommRing
local instance absoluteKummerMarkScalarAlgebra : Algebra k P := Algebra.TensorProduct.leftAlgebra
local instance absoluteKummerMarkTensorRing : CommRing J := Algebra.TensorProduct.instCommRing
local instance absoluteKummerMarkBaseAlgebra : Algebra Q P := Algebra.TensorProduct.rightAlgebra
local instance absoluteKummerMarkLaurentTower : IsScalarTower R Q P :=
  Algebra.TensorProduct.right_isScalarTower

local instance absoluteKummerMarkGroundTower : IsScalarTower k Q P :=
  relativeTensorRightScalarTower («R» := R) (B := Q) (S := S) (k := k)

private theorem ramifiedRelativeDeck_coordinate_smul (ζ : kˣ) (hζ : ζ ^ q = 1) (a : k) :
    ramifiedRelativeDeck (S := S) k ζ hζ a (ramifiedRelativeCoordinate k q S) =
      (ζ : k) • ramifiedRelativeCoordinate k q S := by
  let j : Q →ₐ[k] P := (Algebra.TensorProduct.includeRight : Q →ₐ[R] P).restrictScalars k
  let b : Q := Polynomial.C (KummerExtension.power k q 1)
  have hζb : ramifiedLogDeck k ζ hζ a b = (ζ : k) • b := by
    change laurentLogDeck k ζ a (Polynomial.C (LaurentPolynomial.T 1)) = _
    rw [laurentLogDeck_C, show laurentScale ζ (LaurentPolynomial.T 1) =
        LaurentPolynomial.C (ζ : k) * LaurentPolynomial.T 1 by
      simpa only [Nat.cast_one, pow_one] using laurentScale_T_nat ζ 1,
      Polynomial.C_mul]
    rw [Algebra.smul_def]
    rfl
  change ((1 : S) ⊗ₜ[R] ramifiedLogDeck k ζ hζ a b : P) = (ζ : k) • j b
  rw [hζb]
  exact map_smul j (ζ : k) b

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 120000 in
/-- On the original ramified base the absolute scalar point acts by the
literal Kummer and logarithmic deck step, for every relative component. -/
theorem absoluteRamifiedPoint_action_on_base
    (hq : 0 < q) (ζ : k) (hζ : IsPrimitiveRoot ζ q)
    (T : AffineHopfTorsor k R P G) (X : AffineHopfTorsor k Q P H)
    (j : M ≃ₐ[k] G) (E : (P ⊗[R] P) ≃ₐ[P] (Fin q → J[X]))
    (hMark : ∀ h : M, E (T.chart ((1 : P) ⊗ₜ[k] j h)) = polynomialDeckScalarExtension ((1 : P) ⊗ₜ[k] h))
    (hE : ∀ (a b : P) (i : Fin q) (x : k),
      (E (a ⊗ₜ[R] b) i).eval (algebraMap k J x) =
        (a ⊗ₜ[k] (1 : H)) * X.coaction (ramifiedRelativeDeck k (kummerLogDeckUnit hq ζ hζ i)
          (kummerLogDeckUnit_pow hq ζ hζ i) x b))
    (i : Fin q) (x : k) (p : H →ₐ[k] k) (b : Q) :
    affineTorsorPointEndomorphism T ((polynomialDeckPoint i x p).comp j.symm.toAlgHom) (algebraMap Q P b) =
      ramifiedRelativeDeck k (kummerLogDeckUnit hq ζ hζ i)
        (kummerLogDeckUnit_pow hq ζ hζ i) x (algebraMap Q P b) := by
  let g (i : Fin q) (x : k) : P →ₐ[k] P :=
    ((ramifiedRelativeDeck k (kummerLogDeckUnit hq ζ hζ i)
      (kummerLogDeckUnit_pow hq ζ hζ i) x).restrictScalars k).toAlgHom
  change T.actPoint (AlgHom.id R P)
    ((Algebra.ofId k P).comp ((polynomialDeckPoint i x p).comp j.symm.toAlgHom)) (algebraMap Q P b) =
    g i x (algebraMap Q P b)
  rw [polynomialDeckPoint_action T j E hMark g (X.coaction.restrictScalars k) hE]
  let y := ramifiedLogDeck k (kummerLogDeckUnit hq ζ hζ i)
    (kummerLogDeckUnit_pow hq ζ hζ i) x b
  change tensorPoint (AlgHom.id k P) ((Algebra.ofId k P).comp p)
    (X.coaction (algebraMap Q P y)) = algebraMap Q P y
  rw [X.coaction.commutes]
  change tensorPoint (AlgHom.id k P) ((Algebra.ofId k P).comp p)
    ((algebraMap Q P y) ⊗ₜ[k] (1 : H)) = _
  rw [tensorPoint_tmul]
  simp

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 120000 in
/-- Evaluating the marked absolute coaction at the identity branch is
the exact relative coaction on the original ramified algebra. -/
theorem absoluteRamifiedCoaction_restrict
    (hq : 0 < q) (ζ : k) (hζ : IsPrimitiveRoot ζ q)
    (T : AffineHopfTorsor k R P G) (X : AffineHopfTorsor k Q P H)
    (j : M ≃ₐ[k] G) (E : (P ⊗[R] P) ≃ₐ[P] (Fin q → J[X]))
    (hMark : ∀ h : M, E (T.chart ((1 : P) ⊗ₜ[k] j h)) = polynomialDeckScalarExtension ((1 : P) ⊗ₜ[k] h))
    (hE : ∀ (a b : P) (i : Fin q) (x : k),
      (E (a ⊗ₜ[R] b) i).eval (algebraMap k J x) =
        (a ⊗ₜ[k] (1 : H)) * X.coaction (ramifiedRelativeDeck k (kummerLogDeckUnit hq ζ hζ i)
          (kummerLogDeckUnit_pow hq ζ hζ i) x b))
    (a : P) :
    Algebra.TensorProduct.map (AlgHom.id k P) (absoluteDeckRelativeRestriction j ⟨0, hq⟩) (T.coaction a) =
      X.coaction a := by
  let o : Fin q := ⟨0, hq⟩
  let F : P ⊗[k] G →ₐ[P] (Fin q → J[X]) :=
    polynomialDeckScalarExtension.toAlgHom.comp (Algebra.TensorProduct.map (AlgHom.id P P) j.symm.toAlgHom)
  have hF : (T.chart.trans E).toAlgHom = F := by
    apply Algebra.TensorProduct.ext
    · apply AlgHom.ext
      intro x
      exact ((T.chart.trans E).commutes x).trans (F.commutes x).symm
    · apply AlgHom.ext
      intro x
      change E (T.chart ((1 : P) ⊗ₜ[k] x)) = polynomialDeckScalarExtension ((1 : P) ⊗ₜ[k] j.symm x)
      simpa only [AlgEquiv.apply_symm_apply] using hMark (j.symm x)
  have hChart : T.chart (T.coaction a) = (1 : P) ⊗ₜ[R] a := by
    apply T.chart.symm.injective
    rw [AlgEquiv.symm_apply_apply, T.chart_symm_apply, ← Algebra.TensorProduct.one_def, one_mul]
  have hEval := AlgHom.congr_fun hF (T.coaction a)
  change E (T.chart (T.coaction a)) = F (T.coaction a) at hEval
  have hZero : (ramifiedRelativeDeck (S := S) k (kummerLogDeckUnit hq ζ hζ o)
      (kummerLogDeckUnit_pow hq ζ hζ o) 0) = AlgEquiv.refl := by
    rw [← show (1 : Multiplicative k).toAdd = 0 from rfl, ← ramifiedRelativeDeckAction_branch_eq]
    rw [show kummerLogDeckBranches hq ζ hζ o = 1 from kummerLogDeckBranches_zero hq ζ hζ]
    change ramifiedRelativeDeckAction k q 1 = _
    rw [map_one]
    rfl
  have h := hE 1 a o 0
  rw [← hChart, hEval, hZero, ← Algebra.TensorProduct.one_def, one_mul] at h
  change (polynomialDeckScalarExtension
    (Algebra.TensorProduct.map (AlgHom.id P P) j.symm.toAlgHom (T.coaction a)) o).eval
      (algebraMap k J 0) = _ at h
  rw [polynomialDeckScalarExtension_eval] at h
  change ((Algebra.TensorProduct.map (AlgHom.id k P)
    (((Polynomial.aeval (algebraMap k H (0 : k)) : H[X] →ₐ[H] H).restrictScalars k).comp
      (Pi.evalAlgHom k (fun _ : Fin q => H[X]) o))).comp
      (Algebra.TensorProduct.map (AlgHom.id k P) j.symm.toAlgHom)) (T.coaction a) = _ at h
  rw [← Algebra.TensorProduct.map_comp, AlgHom.id_comp, map_zero] at h
  exact h

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxHeartbeats 120000 in
/-- The native Kummer generator has its literal branch character under
the absolute coaction, independently of the logarithmic shift. -/
theorem absoluteRamifiedKummerCoordinate_coaction
    [IsDomain P] [Algebra.FiniteType k P]
    (hq : 0 < q) (ζ : k) (hζ : IsPrimitiveRoot ζ q)
    (T : AffineHopfTorsor k R P G) (X : AffineHopfTorsor k Q P H)
    (j : M ≃ₐ[k] G) (E : (P ⊗[R] P) ≃ₐ[P] (Fin q → J[X]))
    (hMark : ∀ h : M, E (T.chart ((1 : P) ⊗ₜ[k] j h)) = polynomialDeckScalarExtension ((1 : P) ⊗ₜ[k] h))
    (hE : ∀ (a b : P) (i : Fin q) (x : k),
      (E (a ⊗ₜ[R] b) i).eval (algebraMap k J x) =
        (a ⊗ₜ[k] (1 : H)) * X.coaction (ramifiedRelativeDeck k (kummerLogDeckUnit hq ζ hζ i)
          (kummerLogDeckUnit_pow hq ζ hζ i) x b))
    (hSep : ∀ y : G, y ≠ 0 → ∃ p : G →ₐ[k] k, p y ≠ 0) :
    T.coaction (ramifiedRelativeCoordinate k q S) =
      ramifiedRelativeCoordinate k q S ⊗ₜ[k] j (fun i => algebraMap k H[X] (ζ ^ i.val)) := by
  classical
  let u := ramifiedRelativeCoordinate k q S
  let χ : M := fun i => algebraMap k H[X] (ζ ^ i.val)
  have hAct (i : Fin q) (x : k) (p : H →ₐ[k] k) :
      T.actPoint (AlgHom.id R P)
        ((Algebra.ofId k P).comp ((polynomialDeckPoint i x p).comp j.symm.toAlgHom)) u =
      (ζ ^ i.val) • u := by
    exact (absoluteRamifiedPoint_action_on_base hq ζ hζ T X j E hMark hE i x p
      (Polynomial.C (KummerExtension.power k q 1))).trans
      (ramifiedRelativeDeck_coordinate_smul (kummerLogDeckUnit hq ζ hζ i)
        (kummerLogDeckUnit_pow hq ζ hζ i) x)
  change T.coaction u = u ⊗ₜ[k] j χ
  apply Classical.byContradiction
  intro hn
  obtain ⟨p, r, hr⟩ := tensorPoint_separates_of_separates_left_right
    (fun _ h => exists_algHom_ne_zero_of_finiteType (k := k) h) hSep _ (sub_ne_zero.mpr hn)
  obtain ⟨i, x, p₀, hSpec⟩ := exists_polynomialDeckPoint (r.comp j.toAlgHom)
  have hR : r = (polynomialDeckPoint i x p₀).comp j.symm.toAlgHom := by
    rw [← hSpec, AlgHom.comp_assoc]
    exact AlgHom.ext fun y => congrArg r (j.apply_symm_apply y).symm
  have hχ : r (j χ) = ζ ^ i.val := by
    rw [hR]
    change polynomialDeckPoint i x p₀ (j.symm (j χ)) = _
    rw [AlgEquiv.symm_apply_apply]
    exact (polynomialDeckPoint i x p₀).commutes (ζ ^ i.val)
  have hTensor : p.comp (tensorPoint (AlgHom.id k P) ((Algebra.ofId k P).comp r)) =
      tensorPoint p r := by
    apply Algebra.TensorProduct.ext'
    intro x y
    simp only [AlgHom.comp_apply, tensorPoint_tmul, AlgHom.id_apply, Algebra.ofId_apply, map_mul, AlgHom.commutes]
    rfl
  have hLeft : tensorPoint p r (T.coaction u) = (ζ ^ i.val) • p u := by
    rw [← hTensor]
    change p (T.actPoint (AlgHom.id R P) ((Algebra.ofId k P).comp r) u) = _
    rw [hR, hAct, map_smul]
  apply hr
  rw [map_sub, sub_eq_zero, hLeft, tensorPoint_tmul, hχ, smul_eq_mul, mul_comm]

end Kummer

section Quotient

variable {k H D G C ι : Type*} [Field k] [CommRing H] [HopfAlgebra k H]
  [CommRing D] [HopfAlgebra k D] [CommRing G] [HopfAlgebra k G]
  [Group C] [Fintype C] [DecidableEq C] [Fintype ι] [DecidableEq ι]

/-- In the proper quotient the component character is unchanged under
the polynomial inner multiplier. -/
theorem absoluteFiniteSemidirectCoordinate_component
    (e : ι ≃ C) (j : D →ₐ[k] H) (d : D →ₐ[k] k[X]) (a : C → k) :
    absoluteFiniteSemidirectCoordinate e j d (fun c => algebraMap k D (a c)) =
      fun i => algebraMap k H[X] (a (e i)) := by
  funext i
  let g := (IsScalarTower.toAlgHom k H H[X]).comp j
  let h := (Polynomial.mapAlgHom (Algebra.ofId k H)).comp d
  change hopfPointMul g h (algebraMap k D (a (e i))) = _
  exact (hopfPointMul g h).commutes _

end Quotient

end

end EValuesFactorization
