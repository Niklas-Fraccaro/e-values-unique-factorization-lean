import EValuesFactorization.RootGaussPointMultiplication
import EValuesFactorization.TripleBigCellCoordinates

/-! The simple-root Gauss update on the polynomial chart with an enlarged torus. -/

noncomputable section

open LieAlgebra WideE
open scoped Matrix TensorProduct

namespace EValuesFactorization

variable {k J H A B B' C ι : Type*} [Field k] [CharZero k] [Field J] [CharZero J] [Algebra k J]
  [CommRing H] [HopfAlgebra k H] [IsDomain H] [Algebra.FiniteType k H]
  [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]
  [CommRing B'] [HopfAlgebra k B'] [CommRing C] [HopfAlgebra k C]
  [Fintype ι] [DecidableEq ι]

local notation "G" => (H →ₐ[k] J)
local notation "Mat" => Matrix ι ι J
local notation "exp" => IsNilpotent.exp

theorem hopfPointMul_comp_of_bialgHom
    {X Y R : Type*} [CommRing X] [Bialgebra k X] [CommRing Y] [Bialgebra k Y]
    [CommRing R] [Algebra k R] (f : X →ₐc[k] Y) (p q : Y →ₐ[k] R) :
    (hopfPointMul p q).comp (f : X →ₐ[k] Y) =
      hopfPointMul (p.comp (f : X →ₐ[k] Y)) (q.comp (f : X →ₐ[k] Y)) := by
  have hTensor : (tensorPoint p q).comp (Algebra.TensorProduct.map
      (f : X →ₐ[k] Y) (f : X →ₐ[k] Y)) =
      tensorPoint (p.comp (f : X →ₐ[k] Y)) (q.comp (f : X →ₐ[k] Y)) := by
    apply Algebra.TensorProduct.ext'
    intro a b
    simp only [tensorPoint_tmul, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul]
  apply AlgHom.ext
  intro a
  change tensorPoint p q (Bialgebra.comulAlgHom k Y (f a)) =
    tensorPoint (p.comp (f : X →ₐ[k] Y)) (q.comp (f : X →ₐ[k] Y))
      (Bialgebra.comulAlgHom k X a)
  have h := AlgHom.congr_fun (BialgHomClass.map_comp_comulAlgHom f) a
  change Algebra.TensorProduct.map (f : X →ₐ[k] Y) (f : X →ₐ[k] Y) (Bialgebra.comulAlgHom k X a) =
    Bialgebra.comulAlgHom k Y (f a) at h
  rw [← h]
  exact AlgHom.congr_fun hTensor _

/-- In the chart with the enlarged torus, the simple-root update is
the usual rank-one update with the lifted coroot multiplying the lifted
torus coordinate. -/
theorem liftedRoot_mul_gaussPoint
    (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => U.val ij.1 ij.2) = ⊤)
    (πL : H →ₐc[k] A) (πD : H →ₐc[k] B) (πU : H →ₐc[k] C)
    (i : B →ₐc[k] B')
    (w : ι → ℤ) (E F : Mat) (h : IsSl2Triple (Matrix.diagonal (fun i => (w i : J))) E F)
    (hE : IsNilpotent E) (hF : IsNilpotent F)
    (x : J → C →ₐ[k] J) (y : J → A →ₐ[k] J) (z : Jˣ → B' →ₐ[k] J)
    (hx : ∀ t, U.val.map ((x t).comp (πU : H →ₐ[k] C)) = exp (t • E))
    (hy : ∀ t, U.val.map ((y t).comp (πL : H →ₐ[k] A)) = exp (t • F))
    (hz : ∀ v, U.val.map (((z v).comp (i : B →ₐ[k] B')).comp (πD : H →ₐ[k] B)) =
      integralWeightDiagonal w v)
    (Q Q' : A →ₐ[k] J) (D : B' →ₐ[k] J) (P : C →ₐ[k] J)
    (a b scale : J) (v : Jˣ) (hv : (v : J) = 1 + a * b)
    (hQ : hopfPointMul ((x a).comp (πU : H →ₐ[k] C)) (Q.comp (πL : H →ₐ[k] A)) =
      hopfPointMul (Q'.comp (πL : H →ₐ[k] A)) ((x a).comp (πU : H →ₐ[k] C)))
    (hD : ∀ c, hopfPointMul ((x c).comp (πU : H →ₐ[k] C))
        ((D.comp (i : B →ₐ[k] B')).comp (πD : H →ₐ[k] B)) =
      hopfPointMul ((D.comp (i : B →ₐ[k] B')).comp (πD : H →ₐ[k] B))
        ((x (scale * c)).comp (πU : H →ₐ[k] C))) :
    hopfPointMul ((x a).comp (πU : H →ₐ[k] C))
      ((tripleChartPoint (hopfPointMul Q (y b)) (D.comp (i : B →ₐ[k] B')) P).comp
        (tripleHopfProduct πL πD πU)) =
      (tripleChartPoint (hopfPointMul Q' (y (b / ↑v)))
        ((hopfPointMul (z v) D).comp (i : B →ₐ[k] B'))
        (hopfPointMul (x (scale * (a / ↑v))) P)).comp (tripleHopfProduct πL πD πU) := by
  letI : Group G := hopfPointGroup
  let x₀ (s : J) := (x s).comp (πU : H →ₐ[k] C)
  let y₀ (s : J) := (y s).comp (πL : H →ₐ[k] A)
  let z₀ (s : Jˣ) := ((z s).comp (i : B →ₐ[k] B')).comp (πD : H →ₐ[k] B)
  have hr := root_mul_gaussPoint U hΔ hε hGen w E F h hE hF x₀ y₀ z₀ hx hy hz
    (Q.comp (πL : H →ₐ[k] A)) (Q'.comp (πL : H →ₐ[k] A))
    ((D.comp (i : B →ₐ[k] B')).comp (πD : H →ₐ[k] B)) (P.comp (πU : H →ₐ[k] C))
    a b scale v hv hQ hD
  rw [tripleChartPoint_comp_tripleHopfProduct, tripleChartPoint_comp_tripleHopfProduct]
  simp only [hopfPointMul_comp_of_bialgHom]
  let D₀ := (D.comp (i : B →ₐ[k] B')).comp (πD : H →ₐ[k] B)
  let P₀ := P.comp (πU : H →ₐ[k] C)
  change x₀ a * ((Q.comp (πL : H →ₐ[k] A) * y₀ b) * (D₀ * P₀)) =
    (Q'.comp (πL : H →ₐ[k] A) * y₀ (b / ↑v)) * ((z₀ v * D₀) * (x₀ (scale * (a / ↑v)) * P₀))
  simpa only [mul_assoc] using hr

end EValuesFactorization
