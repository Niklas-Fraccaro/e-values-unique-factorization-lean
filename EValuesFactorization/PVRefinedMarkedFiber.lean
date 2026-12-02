import EValuesFactorization.PVCommonDegreeTransition
import EValuesFactorization.PVOrdinaryFiberTransition

/-! Marked quotient charts under a refinement of the ramification degree. -/

namespace EValuesFactorization

noncomputable section

open StrictEUnit WideE
open scoped TensorProduct

set_option maxRecDepth 4096

section Transport

variable {k B U V H : Type*} [Field k] [CommRing B] [CommRing U] [CommRing V] [CommRing H]
  [Algebra k B] [Algebra k U] [Algebra k V] [Algebra B U] [Algebra B V]
  [IsScalarTower k B U] [IsScalarTower k B V] [HopfAlgebra k H]
  (X : WideE.AffineHopfTorsor k B U H) (e : U ≃ₐ[B] V)
  (dB : Derivation k B B) (dV : Derivation k V V)
  (hV : ∀ a, dV (algebraMap B V a) = algebraMap B V (dB a))
  (mV : Function.Bijective (pvConstantMultiplication dB dV hV))
  (j : H →ₐ[k] pvConstantAlgebra dB dV hV)

local notation "M" => AlgEquiv.ofBijective (pvConstantMultiplication dB dV hV) mV
local notation "E" => Algebra.TensorProduct.congr e e
local notation "F" => Algebra.TensorProduct.map (AlgEquiv.toAlgHom (AlgEquiv.restrictScalars k e)) j

/-- Agreement on the constant classes implies compatibility of the full coactions. -/
theorem pvCoaction_transport_of_coordinates
    (hj : ∀ h : H, (j h : V ⊗[B] V) = E (X.chart ((1 : U) ⊗ₜ[k] h))) (x : U) :
    inverseMultiplicationCoaction M (e x) = F (X.coaction x) := by
  have hM : ((M).restrictScalars k).toAlgHom.comp F =
      ((E).restrictScalars k).toAlgHom.comp (X.chart.restrictScalars k).toAlgHom := by
    apply Algebra.TensorProduct.ext'
    intro u h
    change pvConstantMultiplication dB dV hV (e u ⊗ₜ[k] j h) =
      E (X.chart (u ⊗ₜ[k] h))
    have hchart : X.chart (u ⊗ₜ[k] h) =
        (u ⊗ₜ[B] (1 : U)) * X.chart ((1 : U) ⊗ₜ[k] h) := by
      rw [← show X.chart (u ⊗ₜ[k] (1 : H)) = u ⊗ₜ[B] (1 : U) from X.chart.commutes u,
        ← TypedMaps.algEquiv_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [pvConstantMultiplication_tmul, hj, hchart, TypedMaps.algEquiv_mul]
    have hleft : E (u ⊗ₜ[B] (1 : U)) = e u ⊗ₜ[B] (1 : V) := by
      rw [Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul, map_one]
      rfl
    rw [hleft]
  apply (M).injective
  change M ((M).symm ((1 : V) ⊗ₜ[B] e x)) = M (F (X.coaction x))
  have hX : X.chart (X.coaction x) = (1 : U) ⊗ₜ[B] x := by
    rw [← WideE.AffineHopfTorsor.inverseMultiplicationCoaction_chart X,
      inverseMultiplicationCoaction_apply, X.chart.apply_symm_apply]
  rw [AlgEquiv.apply_symm_apply]
  calc
    _ = E ((1 : U) ⊗ₜ[B] x) := by
      rw [Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul, map_one]
      rfl
    _ = E (X.chart (X.coaction x)) := congrArg (E) hX.symm
    _ = _ := (DFunLike.congr_fun hM (X.coaction x)).symm

end Transport

section BaseChange

variable {k B A S T H J : Type*}
  [CommRing k] [CommRing B] [CommRing A] [CommRing S] [CommRing T] [CommRing H] [CommRing J]
  [Algebra k B] [Algebra k A] [Algebra k S] [Algebra k T] [Algebra k J]
  [Algebra B A] [Algebra B S] [Algebra A T]
  [IsScalarTower k B A] [IsScalarTower k B S] [IsScalarTower k A T] [HopfAlgebra k H]
  (X : WideE.AffineHopfTorsor k B S H) (e : A ⊗[B] S ≃ₐ[A] T)
  (σ : T →ₐ[A] T ⊗[k] J) (j : H →ₐ[k] J) (f : S →ₐ[k] T)

/-- A comparison with the base-changed torsor restricts to the original elements. -/
theorem affineCoaction_transport_baseChange
    (hf : ∀ s : S, e ((1 : A) ⊗ₜ[B] s) = f s)
    (hσ : ∀ z : A ⊗[B] S, σ (e z) =
      Algebra.TensorProduct.map (e.restrictScalars k).toAlgHom j ((X.baseChange (A := A)).coaction z))
    (x : S) :
    σ (f x) = Algebra.TensorProduct.map f j (X.coaction x) := by
  rw [← hf x, hσ, WideE.AffineHopfTorsor.baseChange_coaction_tmul]
  generalize X.coaction x = z
  induction z using TensorProduct.induction_on with
  | zero => simp only [TensorProduct.tmul_zero, TypedMaps.algEquiv_zero, map_zero]
  | add a b ha hb =>
    simp only [TensorProduct.tmul_add, TypedMaps.algEquiv_add, map_add, ha, hb]
  | tmul s h =>
    change e ((1 : A) ⊗ₜ[B] s) ⊗ₜ[k] j h = f s ⊗ₜ[k] j h
    rw [hf]

end BaseChange

section Evaluation

variable {k S T H J : Type*} [CommRing k] [CommRing S] [CommRing T] [CommRing H] [CommRing J]
  [Algebra k S] [Algebra k T] [Algebra k H] [Algebra k J]

private theorem pointTensorEval_transport (s : S →ₐ[k] k) (t : T →ₐ[k] k)
    (f : S →ₐ[k] T) (j : H →ₐ[k] J) (h : t.comp f = s) (z : S ⊗[k] H) :
    pointTensorEval t J (Algebra.TensorProduct.map f j z) = j (pointTensorEval s H z) := by
  have he : (pointTensorEval t J).comp (Algebra.TensorProduct.map f j) =
      j.comp (pointTensorEval s H) := by
    apply Algebra.TensorProduct.ext'
    intro a b
    change pointTensorEval t J (f a ⊗ₜ[k] j b) = j (pointTensorEval s H (a ⊗ₜ[k] b))
    rw [pointTensorEval_tmul, pointTensorEval_tmul, map_smul]
    exact congrArg (fun c : k => c • j b) (DFunLike.congr_fun h a)
  exact DFunLike.congr_fun he z

end Evaluation

section Ramified

attribute [local instance] Algebra.TensorProduct.rightAlgebra
  Algebra.TensorProduct.right_isScalarTower ramifiedRelativeGroundRightTower

universe u

variable (k : Type u) [Field k] {q r : ℕ} {S H : Type u}
  [CommRing S] [Algebra (LaurentPolynomial k) S] [Algebra k S]
  [IsScalarTower k (LaurentPolynomial k) S] [CommRing H] [HopfAlgebra k H]

local notation "R" => LaurentPolynomial k
local notation "Q" => RamifiedLogBase k
local notation "P" => RamifiedRelativeStage k
local notation "p" => ramifiedLogMarkedPoint k
local notation "I" => ramifiedOrdinaryFiberIdeal k

omit [Algebra k S] [IsScalarTower k R S] in
private theorem ramifiedMarkedFiberIdeal :
    markedFiberIdeal (p q) (P q S) = I q S := by
  rw [markedFiberIdeal, ramifiedLogMarkedPoint_ker]
  rfl

/-- The ordinary ramified quotient chart pointed by a lift of (u=1, L=0). -/
def ramifiedMarkedOrdinaryFiberChart
    (X : WideE.AffineHopfTorsor k (Q q) (P q S) H) (s : P q S →ₐ[k] k)
    (hs : s.comp (IsScalarTower.toAlgHom k (Q q) (P q S)) = p q) :
    (P q S ⧸ I q S) ≃ₐ[k] H := by
  letI : Algebra (Q q) k := (p q).toRingHom.toAlgebra
  let e := Ideal.quotientEquivAlgOfEq k (ramifiedMarkedFiberIdeal k (q := q) (S := S)).symm
  exact e.trans ((markedFiberQuotientEquiv (p q) (P q S)).trans
    (markedTorsorChartOfLift (p q) X s hs))

theorem ramifiedMarkedOrdinaryFiberChart_congr_point
    (X : WideE.AffineHopfTorsor k (Q q) (P q S) H) {s t : P q S →ₐ[k] k}
    (hs : s.comp (IsScalarTower.toAlgHom k (Q q) (P q S)) = p q)
    (ht : t.comp (IsScalarTower.toAlgHom k (Q q) (P q S)) = p q) (h : s = t) :
    ramifiedMarkedOrdinaryFiberChart k X s hs = ramifiedMarkedOrdinaryFiberChart k X t ht := by
  subst t
  rfl

@[simp] theorem ramifiedMarkedOrdinaryFiberChart_mk
    (X : WideE.AffineHopfTorsor k (Q q) (P q S) H) (s : P q S →ₐ[k] k)
    (hs : s.comp (IsScalarTower.toAlgHom k (Q q) (P q S)) = p q) (x : P q S) :
    ramifiedMarkedOrdinaryFiberChart k X s hs (Ideal.Quotient.mk (I q S) x) =
      pointTensorEval s H (X.coaction x) := by
  rw [ramifiedMarkedOrdinaryFiberChart, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
    Ideal.quotientEquivAlgOfEq_mk, markedFiberQuotientEquiv_mk,
    markedTorsorChartOfLift_includeRight]

variable (hqr : q ∣ r)

local notation "F" => AlgHom.restrictScalars k (ramifiedRelativeStageRefinement k hqr (AlgHom.id R S))
local notation "E" => ramifiedRelativeBaseChangeEquiv k hqr (S := S)

/-- The canonical map into the scalar extension is the relative power substitution. -/
theorem ramifiedRelativeBaseChangeEquiv_includeRight :
    letI := ramifiedRefinementAlgebra k hqr
    ∀ x : P q S, E ((1 : Q r) ⊗ₜ[Q q] x) = F x := by
  letI := ramifiedRefinementAlgebra k hqr
  intro x
  induction x using TensorProduct.induction_on with
  | zero =>
    simpa only [TensorProduct.tmul_zero] using (E).map_zero.trans (F).map_zero.symm
  | add x y hx hy =>
    rw [TensorProduct.tmul_add]
    exact (TypedMaps.algEquiv_add E _ _).trans
      ((congrArg₂ (· + ·) hx hy).trans (TypedMaps.algHom_add F x y).symm)
  | tmul s b =>
    simp only [ramifiedRelativeBaseChangeEquiv_tmul, mul_one, AlgHom.restrictScalars_apply,
      ramifiedRelativeStageRefinement, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]

/-- A lift of the refined marked point pulls back to a lift of the original point. -/
theorem ramifiedMarkedPoint_pullback (t : P r S →ₐ[k] k)
    (ht : t.comp (IsScalarTower.toAlgHom k (Q r) (P r S)) = p r) :
    (t.comp F).comp (IsScalarTower.toAlgHom k (Q q) (P q S)) = p q := by
  apply AlgHom.ext
  intro b
  change t (F ((1 : S) ⊗ₜ[R] b)) = p q b
  simp only [AlgHom.restrictScalars_apply, ramifiedRelativeStageRefinement,
    Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  exact (DFunLike.congr_fun ht (ramifiedLogBaseRefinement k hqr b)).trans
    (DFunLike.congr_fun (ramifiedLogMarkedPoint_natural k hqr) b)

/-- At a fixed prefactor the ramification refinement gives the same ordinary fiber. -/
theorem ramifiedOrdinaryFiberRefinement_bijective :
    Function.Bijective (ramifiedOrdinaryFiberRefinement k hqr (AlgHom.id R S)) := by
  let f := ramifiedOrdinaryFiberRefinement k hqr (AlgHom.id R S)
  let e := ramifiedOrdinaryFiberEquiv k q S
  let g := ramifiedOrdinaryFiberEquiv k r S
  have h : ⇑f = g.symm ∘ e := by
    funext x
    apply g.injective
    change g (f x) = g (g.symm (e x))
    rw [g.apply_symm_apply]
    have hn : g (f x) = prefactorOrdinaryFiberMap k (AlgHom.id R S) (e x) :=
      DFunLike.congr_fun (ramifiedOrdinaryFiberEquiv_natural k hqr (AlgHom.id R S)) x
    refine hn.trans ?_
    generalize e x = z
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    rfl
  change Function.Bijective f
  rw [h]
  exact g.symm.bijective.comp e.bijective

set_option maxHeartbeats 650000 in
/-- Equivariant ramification refinement commutes with the charts of pulled-back points. -/
theorem ramifiedMarkedOrdinaryFiberChart_transport
    {J : Type u} [CommRing J] [HopfAlgebra k J]
    (X : WideE.AffineHopfTorsor k (Q q) (P q S) H)
    (Y : WideE.AffineHopfTorsor k (Q r) (P r S) J) (j : H →ₐ[k] J)
    (h : ∀ a : P q S, Y.coaction (F a) = Algebra.TensorProduct.map F j (X.coaction a))
    (t : P r S →ₐ[k] k) (ht : t.comp (IsScalarTower.toAlgHom k (Q r) (P r S)) = p r)
    (x : P q S ⧸ I q S) :
    ramifiedMarkedOrdinaryFiberChart k Y t ht (ramifiedOrdinaryFiberRefinement k hqr (AlgHom.id R S) x) =
      j (ramifiedMarkedOrdinaryFiberChart k X (t.comp F) (ramifiedMarkedPoint_pullback k hqr t ht) x) := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  change ramifiedMarkedOrdinaryFiberChart k Y t ht (Ideal.Quotient.mk (I r S) (F a)) =
    j (ramifiedMarkedOrdinaryFiberChart k X (t.comp F)
      (ramifiedMarkedPoint_pullback k hqr t ht) (Ideal.Quotient.mk (I q S) a))
  rw [ramifiedMarkedOrdinaryFiberChart_mk, ramifiedMarkedOrdinaryFiberChart_mk]
  exact (congrArg (pointTensorEval t J) (h a)).trans
    (pointTensorEval_transport (t.comp F) t F j rfl (X.coaction a))

variable [CharZero k] [Nontrivial (RamifiedRelativeStage k r S)]
  (hr : 0 < r) (dS : Derivation k S S)
  (hd : ∀ a, dS (algebraMap (LaurentPolynomial k) S a) =
    algebraMap (LaurentPolynomial k) S (WideE.laurentEulerDerivation a))

local notation "δQr" => ramifiedLogEulerDerivation k r
local notation "δPr" => ramifiedRelativeStageEulerDerivation k hr dS hd
local notation "hPr" => ramifiedRelativeStageEulerDerivation_right k hr dS hd
local notation "K" => pvConstantAlgebra δQr δPr hPr

variable (X : WideE.AffineHopfTorsor k (RamifiedLogBase k q) (RamifiedRelativeStage k q S) H)
  (mR : Function.Bijective (pvConstantMultiplication (ramifiedLogEulerDerivation k r)
    (ramifiedRelativeStageEulerDerivation k hr dS hd)
    (ramifiedRelativeStageEulerDerivation_right k hr dS hd)))
  (cR : ∀ x : RamifiedRelativeStage k r S, ramifiedRelativeStageEulerDerivation k hr dS hd x = 0 →
    ∃ c : k, algebraMap k (RamifiedRelativeStage k r S) c = x)

local notation "hopf" => pvConstantHopfAlgebra δQr δPr hPr mR cR

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 70000 in
/-- The canonical torsor on the actual refined stage has the transported PV constants. -/
def ramifiedRefinedPVTorsor (j : H ≃ₐ[k] K) :
    letI := hopf
    WideE.AffineHopfTorsor k (Q r) (P r S) K := by
  letI := hopf
  have hfinite : Algebra.FiniteType k K :=
    Algebra.FiniteType.of_surjective X.group_finiteType j.toAlgHom j.surjective
  exact pvConstantsTorsor δQr δPr hPr mR cR
    (ramifiedRelativeStage_refinement_faithfullyFlat k hqr X) hfinite

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- The comparison of Hopf coordinates is the actual transition in marked
quotient charts when the earlier point is pulled back from the refined stage. -/
theorem ramifiedRefinedPVMarkedFiber_natural
    (j : letI := hopf; H ≃ₐc[k] K)
    (hj : letI := hopf; letI := ramifiedRefinementAlgebra k hqr
      ∀ a : H, (j a : P r S ⊗[Q r] P r S) =
        Algebra.TensorProduct.congr E E
          ((algebraTensorBaseChangeEquiv (k := Q q) (Q r) (P q S) (P q S)).symm
            ((1 : Q r) ⊗ₜ[Q q] X.chart ((1 : P q S) ⊗ₜ[k] a))))
    (t : P r S →ₐ[k] k) (ht : t.comp (IsScalarTower.toAlgHom k (Q r) (P r S)) = p r)
    (x : P q S ⧸ I q S) :
    letI := hopf
    ramifiedMarkedOrdinaryFiberChart k (ramifiedRefinedPVTorsor k hqr hr dS hd X mR cR j.toAlgEquiv) t ht
        (ramifiedOrdinaryFiberRefinement k hqr (AlgHom.id R S) x) =
      j (ramifiedMarkedOrdinaryFiberChart k X (t.comp F) (ramifiedMarkedPoint_pullback k hqr t ht) x) := by
  letI := hopf
  letI := ramifiedRefinementAlgebra k hqr
  letI := ramifiedRefinementGroundTower k hqr
  let Y := ramifiedRefinedPVTorsor k hqr hr dS hd X mR cR j.toAlgEquiv
  let f := F
  let j' := j.toAlgEquiv.toAlgHom
  have hcoord (a : H) : (j' a : P r S ⊗[Q r] P r S) =
      Algebra.TensorProduct.congr E E
        ((X.baseChange (A := Q r)).chart ((1 : Q r ⊗[Q q] P q S) ⊗ₜ[k] a)) := by
    rw [affineTorsorBaseChange_chart_includeRight]
    exact hj a
  have hcoaction := affineCoaction_transport_baseChange X E Y.coaction j' f
    (ramifiedRelativeBaseChangeEquiv_includeRight k hqr)
    (pvCoaction_transport_of_coordinates (X.baseChange (A := Q r)) E δQr δPr hPr mR j' hcoord)
  exact ramifiedMarkedOrdinaryFiberChart_transport k hqr X Y j' hcoaction t ht x

end Ramified

end

end EValuesFactorization
