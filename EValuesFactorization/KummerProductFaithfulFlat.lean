import EValuesFactorization.KummerProductSplitChart
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-! Faithful flatness of the regular product over the original Laurent line. -/

noncomputable section

namespace EValuesFactorization

open WideE LaurentPolynomial
open scoped TensorProduct EValuesFactorization

variable {k : Type*} [Field k] {q : ℕ}

local notation "R" => LaurentPolynomial k
local notation "B" => KummerExtension k q

/-- The regular central product is faithfully flat over the original Laurent
line when its constant coordinate ring is nonzero. -/
theorem kummerProduct_faithfullyFlat (hq : 0 < q) (H : Type*) [CommRing H] [Algebra k H]
    [Nontrivial H] : Module.FaithfullyFlat R (B ⊗[k] H) := by
  letI : Nontrivial B := (KummerExtension.toLaurent k q).symm.injective.nontrivial
  letI : Module.Free R B := KummerExtension.free k q hq
  letI : Module.Free B (B ⊗[k] H) := Algebra.TensorProduct.instFree k B H
  letI : Nontrivial (B ⊗[k] H) := (Algebra.TensorProduct.includeLeft_injective
    (S := k) (A := B) (algebraMap k H).injective).nontrivial
  letI : IsScalarTower R B (B ⊗[k] H) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact Module.FaithfullyFlat.trans R B (B ⊗[k] H)

end EValuesFactorization
