import EValuesFactorization.DerivedAdjointSimpleFactors
import EValuesFactorization.SemisimpleLieFactorPullback

/-! The simple adjoint factor indexed by a target simple Lie ideal is the
literal image of its prescribed factor in the original coordinate map. -/

namespace EValuesFactorization

noncomputable section

open Function LieAlgebra WideE
open scoped BigOperators Matrix

section DerivedMap

variable {k L S : Type*} [Field k] [LieRing L] [LieRing S] [LieAlgebra k L] [LieAlgebra k S]

/-- The first derived ideal construction retains the actual Lie bracket
under its natural morphism. -/
def derivedLieHomMap (f : L →ₗ⁅k⁆ S) : derivedSeries k L 1 →ₗ⁅k⁆ derivedSeries k S 1 :=
  { toLinearMap := derivedLieMap f
    map_lie' := fun {x y} => Subtype.ext (f.map_lie x.val y.val) }

theorem derivedLieHomMap_surjective (f : L →ₗ⁅k⁆ S) (hf : Surjective f) :
    Surjective (derivedLieHomMap f) := by
  intro y
  have hy : y.val ∈ (derivedSeries k L 1).map f :=
    (LieIdeal.derivedSeries_map_eq (f := f) 1 hf).symm ▸ y.property
  obtain ⟨x, hx⟩ := LieIdeal.mem_map_of_surjective (f := f) hf hy
  exact ⟨x, Subtype.ext hx⟩

end DerivedMap

namespace DerivedAdjointMatrixImage

universe u

variable {k H A : Type u} {ι κ μ ν : Type*} [Field k] [IsAlgClosed k]
  [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [IsDomain H]
  [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]

local notation "𝔰₀" => derivedSeries k (hopfInvariantDerivations k H) 1
local notation "𝔰₁" => derivedSeries k (hopfInvariantDerivations k A) 1

omit [IsAlgClosed k] [IsDomain H] [IsDomain A] in
private theorem lieAction_natural (q : H →ₐc[k] A)
    (M : DerivedAdjointMatrixImage k H ι) (N : DerivedAdjointMatrixImage k A κ)
    (p : A →ₐ[k] k) (x : 𝔰₁) :
    derivedLieHomMap (hopfInvariantDerivationsMap q) (N.lieAction p x) =
      M.lieAction (p.comp (q : H →ₐ[k] A)) (derivedLieHomMap (hopfInvariantDerivationsMap q) x) := by
  apply Subtype.ext
  change hopfInvariantDerivationsMap q (N.adjoint p x.val) =
    M.adjoint (p.comp (q : H →ₐ[k] A)) (hopfInvariantDerivationsMap q x.val)
  let E := hopfLieVectorInvariantDerivations (k := k) (H := H)
  let F := hopfLieVectorInvariantDerivations (k := k) (H := A)
  let r := hopfLiePullback (A := k) (q : H →ₐ[k] A) (BialgHomClass.counitAlgHom_comp q)
  have hd (y : hopfInvariantDerivations k A) : hopfInvariantDerivationsMap q y = E (r (F.symm y)) :=
    congrFun (hopfInvariantDerivationsMap_eq_cotangentPullback q) y
  rw [hd, N.adjoint_apply, F.symm_apply_apply, M.adjoint_apply, hd, E.symm_apply_apply]
  exact congrArg E (hopfLiePullback_adjoint_bialg q p (F.symm x.val))

variable [IsSemisimple k (derivedSeries k (hopfInvariantDerivations k H) 1)]
  [IsSemisimple k (derivedSeries k (hopfInvariantDerivations k A) 1)]

set_option maxHeartbeats 1500000 in
/-- The image of the simple adjoint coordinate ring of the selected
target ideal is the coordinate ring of its unique source ideal, under
the original Hopf map. The two bases may be chosen independently. -/
theorem simpleFactorBase_map_eq_of_surjective_differential
    (q : H →ₐc[k] A) (hq : Surjective (hopfInvariantDerivationsMap q))
    (M : DerivedAdjointMatrixImage k H ι) (N : DerivedAdjointMatrixImage k A κ)
    (J : {I : LieIdeal k 𝔰₀ // IsAtom I}) (bJ : Basis μ k J.val) :
    let f := derivedLieHomMap (hopfInvariantDerivationsMap q)
    let hf := derivedLieHomMap_surjective (hopfInvariantDerivationsMap q) hq
    let I := semisimpleLieFactorPullback f hf J
    ∀ bI : Basis ν k I.val,
      (M.simpleFactorBase J.val bJ).map (q : H →ₐ[k] A) = N.simpleFactorBase I.val bI := by
  intro f hf I bI
  let e := semisimpleLieFactorEquiv f hf J
  let L := LinearMap.toMatrix bI bJ e.toLinearMap
  let R := LinearMap.toMatrix bJ bI e.symm.toLinearMap
  let l := L.map (algebraMap k A)
  let r := R.map (algebraMap k A)
  let U := M.simpleFactorMatrix J.val bJ
  let V := N.simpleFactorMatrix I.val bI
  have hPoint (p : A →ₐ[k] k) :
      U.map (p.comp (q : H →ₐ[k] A)) = (L * V.map p) * R := by
    let p' := p.comp (q : H →ₐ[k] A)
    let a := M.simpleFactorAction J.val J.property p'
    let b := N.simpleFactorAction I.val I.property p
    have he (x : I.val) : (e x).val = f x.val := semisimpleLieFactorEquiv_apply f hf J x
    have hAct (x : I.val) : e (b x) = a (e x) := by
      apply Subtype.ext
      change (e (b x)).val = M.lieAction p' (e x).val
      calc
        _ = f (b x).val := he (b x)
        _ = M.lieAction p' (f x.val) := lieAction_natural q M N p x.val
        _ = _ := congrArg (M.lieAction p') (he x).symm
    have hEq : a = (e.toLinearMap.comp b).comp e.symm.toLinearMap := by
      apply LinearMap.ext
      intro x
      change a x = e (b (e.symm x))
      exact (congrArg a (e.apply_symm_apply x).symm).trans (hAct (e.symm x)).symm
    calc
      U.map p' = LinearMap.toMatrix bJ bJ a := M.simpleFactorMatrix_map J.val J.property bJ p'
      _ = LinearMap.toMatrix bJ bJ ((e.toLinearMap.comp b).comp e.symm.toLinearMap) :=
        congrArg (LinearMap.toMatrix bJ bJ) hEq
      _ = LinearMap.toMatrix bI bJ (e.toLinearMap.comp b) * R :=
        LinearMap.toMatrix_comp bJ bI bJ _ _
      _ = (L * LinearMap.toMatrix bI bI b) * R :=
        congrArg (fun W : Matrix μ ν k => W * R) (LinearMap.toMatrix_comp bI bI bJ _ _)
      _ = (L * V.map p) * R :=
        congrArg (fun W : Matrix ν ν k => (L * W) * R) (N.simpleFactorMatrix_map I.val I.property bI p).symm
  have hMap (p : A →ₐ[k] k) : ((l * V) * r).map p = (L * V.map p) * R := by
    have hL : l.map p = L := Matrix.ext fun i j => p.commutes (L i j)
    have hR : r.map p = R := Matrix.ext fun i j => p.commutes (R i j)
    change ((l * V) * r).map p.toRingHom = _
    rw [Matrix.map_mul, Matrix.map_mul]
    exact congrArg₂ (· * ·) (congrArg (· * V.map p) hL) hR
  have hForward : U.map q = (l * V) * r := by
    apply Matrix.ext
    intro i j
    change q (U i j) = ((l * V) * r) i j
    apply Classical.byContradiction
    intro h
    obtain ⟨p, hp⟩ := exists_algHom_ne_zero_of_finiteType (k := k) (sub_ne_zero.mpr h)
    apply hp
    rw [map_sub]
    exact sub_eq_zero.mpr (congrArg (fun Z : Matrix μ μ k => Z i j) ((hPoint p).trans (hMap p).symm))
  have hOne : r * l = (1 : Matrix ν ν A) := by
    have he : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id := by
      apply LinearMap.ext
      exact e.symm_apply_apply
    have hRL : R * L = 1 := by
      change LinearMap.toMatrix bJ bI e.symm.toLinearMap * LinearMap.toMatrix bI bJ e.toLinearMap = 1
      rw [← LinearMap.toMatrix_comp bI bJ bI, he, LinearMap.toMatrix_id]
    change (R.map (algebraMap k A)) * (L.map (algebraMap k A)) = 1
    rw [← Matrix.map_mul, hRL, Matrix.map_one] <;> simp
  have hReverse : V = (r * U.map q) * l := by
    rw [hForward, ← Matrix.mul_assoc r (l * V) r, ← Matrix.mul_assoc r l V,
      Matrix.mul_assoc ((r * l) * V) r l, hOne, Matrix.one_mul, Matrix.mul_one]
  have hU : IsHopfSubalgebra (matrixHopfCoordinateImage (k := k) U) :=
    M.simpleFactorBase_isHopf J.val J.property bJ
  have hV : IsHopfSubalgebra (matrixHopfCoordinateImage (k := k) V) :=
    N.simpleFactorBase_isHopf I.val I.property bI
  let D := matrixHopfCoordinateImage (k := k) U
  letI : HopfAlgebra k D := hU.hopfAlgebra
  have hW : IsHopfSubalgebra (matrixHopfCoordinateImage (k := k) (U.map q)) := by
    rw [← matrixHopfCoordinateImage_map q U]
    have hRange : D.map (q : H →ₐ[k] A) =
        ((q.comp hU.bialgHom : D →ₐc[k] A) : D →ₐ[k] A).range := by
      ext x
      change (∃ a : H, a ∈ D ∧ q a = x) ↔ ∃ a : D, q a.val = x
      constructor
      · rintro ⟨a, ha, he⟩
        exact ⟨⟨a, ha⟩, he⟩
      · rintro ⟨a, ha⟩
        exact ⟨a.val, a.property, ha⟩
    change IsHopfSubalgebra (D.map (q : H →ₐ[k] A))
    rw [hRange]
    exact isHopfSubalgebra_bialgHom_range (q.comp hU.bialgHom)
  change D.map (q : H →ₐ[k] A) = matrixHopfCoordinateImage (k := k) V
  apply le_antisymm
  · apply Subalgebra.map_le.mpr
    exact matrixHopfCoordinateImage_le_comap_of_compression q U V L R hV hForward
  · rw [matrixHopfCoordinateImage_map q U]
    exact matrixHopfCoordinateImage_le_comap_of_compression (BialgHom.id k A)
      V (U.map q) R L hW hReverse

end DerivedAdjointMatrixImage
end
end EValuesFactorization
