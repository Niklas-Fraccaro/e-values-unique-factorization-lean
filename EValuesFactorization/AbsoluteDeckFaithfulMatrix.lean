import EValuesFactorization.ConjugationCoordinateMatrix
import WideE.HopfPointGroup
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.Bialgebra.Hom

/-! The relative and additive families specialize the same absolute matrix. -/

noncomputable section

open WideE
open scoped BigOperators Matrix TensorProduct Polynomial

namespace EValuesFactorization

variable {k G H σ ι : Type*} [Field k] [CommRing G] [Algebra k G]
  [CommRing H] [Bialgebra k H] [Fintype ι] [DecidableEq ι]

/-- The selected cyclic branch of the absolute polynomial deck chart. -/
def absoluteDeckBranch (j : (σ → H[X]) ≃ₐ[k] G) (e : σ) : G →ₐ[k] H[X] :=
  (Pi.evalAlgHom k (fun _ : σ => H[X]) e).comp j.symm.toAlgHom

/-- The relative group is the identity branch at logarithmic shift zero. -/
def absoluteDeckRelativeRestriction (j : (σ → H[X]) ≃ₐ[k] G) (e : σ) : G →ₐ[k] H :=
  ((Polynomial.aeval (0 : H) : H[X] →ₐ[H] H).restrictScalars k).comp (absoluteDeckBranch j e)

/-- The additive family retains the logarithmic shift through the counit on
the identity cyclic branch. -/
def absoluteDeckAdditiveRestriction (j : (σ → H[X]) ≃ₐ[k] G) (e : σ) : G →ₐ[k] k[X] :=
  (Polynomial.mapAlgHom (Bialgebra.counitAlgHom k H)).comp (absoluteDeckBranch j e)

theorem absoluteDeckRelativeRestriction_surjective (j : (σ → H[X]) ≃ₐ[k] G) (e : σ) :
    Function.Surjective (absoluteDeckRelativeRestriction j e) := by
  intro a
  refine ⟨j (fun _ => Polynomial.C a), ?_⟩
  simp [absoluteDeckRelativeRestriction, absoluteDeckBranch]

theorem absoluteDeckAdditiveRestriction_apply_point (j : (σ → H[X]) ≃ₐ[k] G) (e : σ) (t : k) :
    (Polynomial.aeval t).comp (absoluteDeckAdditiveRestriction j e) =
      (Bialgebra.counitAlgHom k H).comp
        (((Polynomial.aeval (algebraMap k H t) : H[X] →ₐ[H] H).restrictScalars k).comp
          (absoluteDeckBranch j e)) := by
  apply AlgHom.ext
  intro a
  let f := Bialgebra.counitAlgHom k H
  let p := absoluteDeckBranch j e a
  change (p.map f.toRingHom).eval t = f (p.eval (algebraMap k H t))
  have ht : f (algebraMap k H t) = t := f.commutes t
  rw [Polynomial.eval_map]
  conv_lhs => rw [← ht]
  exact Polynomial.eval₂_hom f.toRingHom (algebraMap k H t)

theorem absoluteDeckAdditiveRestriction_at_zero (j : (σ → H[X]) ≃ₐ[k] G) (e : σ) :
    (Polynomial.aeval (0 : k)).comp (absoluteDeckAdditiveRestriction j e) =
      (Bialgebra.counitAlgHom k H).comp (absoluteDeckRelativeRestriction j e) := by
  rw [absoluteDeckAdditiveRestriction_apply_point, map_zero]
  rfl

/-- Map the same absolute matrix unit into the relative or additive
coefficient algebra. This retains both the matrix and its inverse. -/
def deckMatrixSpecialization {A : Type*} [CommRing A] [Algebra k A]
    (p : G →ₐ[k] A) (U : (Matrix ι ι G)ˣ) : (Matrix ι ι A)ˣ :=
  Units.map p.toRingHom.mapMatrix.toMonoidHom U

theorem deckMatrixSpecialization_comp {A B : Type*} [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (q : A →ₐ[k] B) (p : G →ₐ[k] A) (U : (Matrix ι ι G)ˣ) :
    deckMatrixSpecialization (q.comp p) U = deckMatrixSpecialization q (deckMatrixSpecialization p U) := by
  apply Units.ext
  rfl

/-- Relative specialization on the identity branch preserves generation of
the original matrix entries because the restriction is surjective. -/
theorem absoluteDeckRelativeMatrix_generates (j : (σ → H[X]) ≃ₐ[k] G) (e : σ)
    (U : (Matrix ι ι G)ˣ)
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => U.val ij.1 ij.2) = ⊤) :
    Algebra.adjoin k (Set.range fun ij : ι × ι =>
      (deckMatrixSpecialization (absoluteDeckRelativeRestriction j e) U).val ij.1 ij.2) = ⊤ := by
  let p := absoluteDeckRelativeRestriction j e
  have hRange : Set.range (fun ij : ι × ι => (deckMatrixSpecialization p U).val ij.1 ij.2) =
      p '' Set.range (fun ij : ι × ι => U.val ij.1 ij.2) := Set.range_comp' p _
  rw [hRange, Algebra.adjoin_image, hGen]
  rw [Algebra.map_top, AlgHom.range_eq_top]
  exact absoluteDeckRelativeRestriction_surjective j e

section Coalgebra

variable {G' : Type*} [CommRing G'] [Bialgebra k G']

/-- If the relative chart restriction is the marked bialgebra map, the
literal specialization of the absolute faithful matrix is a relative
corepresentation in the same ambient matrix space. -/
theorem absoluteDeckRelativeMatrix_corepresentation
    (j : (σ → H[X]) ≃ₐ[k] G') (e : σ) (r : G' →ₐc[k] H)
    (hr : (r : G' →ₐ[k] H) = absoluteDeckRelativeRestriction j e) (U : (Matrix ι ι G')ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0) :
    let V := deckMatrixSpecialization (absoluteDeckRelativeRestriction j e) U
    (∀ i j, Coalgebra.comul (R := k) (V.val i j) = ∑ l, V.val i l ⊗ₜ[k] V.val l j) ∧
      ∀ i j, Coalgebra.counit (R := k) (V.val i j) = if i = j then 1 else 0 := by
  rw [← hr]
  constructor
  · intro i j
    change Coalgebra.comul (R := k) (r (U.val i j)) = ∑ l, r (U.val i l) ⊗ₜ[k] r (U.val l j)
    have h := AlgHom.congr_fun (BialgHomClass.map_comp_comulAlgHom r) (U.val i j)
    change Algebra.TensorProduct.map (r : G' →ₐ[k] H) (r : G' →ₐ[k] H)
      (Coalgebra.comul (R := k) (U.val i j)) = Coalgebra.comul (R := k) (r (U.val i j)) at h
    rw [← h, hΔ, map_sum]
    simp only [Algebra.TensorProduct.map_tmul]
    rfl
  · intro i j
    exact (AlgHom.congr_fun (BialgHomClass.counitAlgHom_comp r) (U.val i j)).trans (hε i j)

end Coalgebra

end EValuesFactorization
