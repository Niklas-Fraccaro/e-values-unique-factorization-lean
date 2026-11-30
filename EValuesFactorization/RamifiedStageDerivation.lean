import EValuesFactorization.RamifiedStageRefinement
import MixedRelativeTensorDerivation

/-! Differential compatibility of the relative ramified stages in Proposition 3. -/

noncomputable section

open scoped TensorProduct
open StrictEUnit

namespace EValuesFactorization

section MixedTensor

variable {k R S Q T A : Type*}
  [CommRing k] [CommRing R] [CommRing S] [CommRing Q] [CommRing T] [CommRing A]
  [Algebra k R] [Algebra k S] [Algebra k Q] [Algebra k T] [Algebra k A]
  [Algebra R S] [Algebra R Q] [Algebra R T] [Algebra R A]
  [IsScalarTower k R S] [IsScalarTower k R Q] [IsScalarTower k R T] [IsScalarTower k R A]
  (dR : Derivation k R R) (dS : Derivation k S S) (dQ : Derivation k Q Q)
  (dT : Derivation k T T) (dA : Derivation k A A)
  (hS : ∀ b, dS (algebraMap R S b) = algebraMap R S (dR b))
  (hQ : ∀ b, dQ (algebraMap R Q b) = algebraMap R Q (dR b))
  (hT : ∀ b, dT (algebraMap R T b) = algebraMap R T (dR b))
  (hA : ∀ b, dA (algebraMap R A b) = algebraMap R A (dR b))

/-- The relative Leibniz derivation is natural in both differential factors. -/
theorem mixedRelativeTensorDerivation_map (f : S →ₐ[R] T) (g : Q →ₐ[R] A)
    (hf : ∀ s, dT (f s) = f (dS s)) (hg : ∀ q, dA (g q) = g (dQ q))
    (x : S ⊗[R] Q) :
    mixedRelativeTensorDerivation dR dT dA hT hA (Algebra.TensorProduct.map f g x) =
      Algebra.TensorProduct.map f g (mixedRelativeTensorDerivation dR dS dQ hS hQ x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s q =>
    simp only [Algebra.TensorProduct.map_tmul, mixedRelativeTensorDerivation_tmul,
      map_add, hf, hg]

omit [Algebra R T] [IsScalarTower k R T] in
/-- A realization of the relative tensor product is differential if it is
differential on both embedded factors. -/
theorem mixedRelativeTensorDerivation_map_out (F : S ⊗[R] Q →+* T)
    (hleft : ∀ s, dT (F (s ⊗ₜ[R] (1 : Q))) = F (dS s ⊗ₜ[R] (1 : Q)))
    (hright : ∀ q, dT (F ((1 : S) ⊗ₜ[R] q)) = F ((1 : S) ⊗ₜ[R] dQ q))
    (x : S ⊗[R] Q) :
    dT (F x) = F (mixedRelativeTensorDerivation dR dS dQ hS hQ x) := by
  have hproduct (s : S) (q : Q) :
      F (s ⊗ₜ[R] q) = F (s ⊗ₜ[R] (1 : Q)) * F ((1 : S) ⊗ₜ[R] q) := by
    rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s q =>
    rw [hproduct, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hleft, hright,
      mixedRelativeTensorDerivation_tmul, map_add, hproduct (dS s) q, hproduct s (dQ q)]
    ring

omit [IsScalarTower k R T] in
/-- Two compatible differential maps into one commutative algebra extend to a
differential realization of the relative tensor product. -/
theorem mixedRelativeTensorDerivation_lift (f : S →ₐ[R] T) (g : Q →ₐ[R] T)
    (hf : ∀ s, dT (f s) = f (dS s)) (hg : ∀ q, dT (g q) = g (dQ q))
    (x : S ⊗[R] Q) :
    dT (Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _) x) =
      Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)
        (mixedRelativeTensorDerivation dR dS dQ hS hQ x) := by
  let F := Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)
  refine mixedRelativeTensorDerivation_map_out dR dS dQ dT hS hQ F.toRingHom ?_ ?_ x
  · intro s
    change dT (F (s ⊗ₜ[R] (1 : Q))) = F (dS s ⊗ₜ[R] (1 : Q))
    simpa only [F, Algebra.TensorProduct.lift_tmul, map_one, mul_one] using hf s
  · intro q
    change dT (F ((1 : S) ⊗ₜ[R] q)) = F ((1 : S) ⊗ₜ[R] dQ q)
    simpa only [F, Algebra.TensorProduct.lift_tmul, map_one, one_mul] using hg q

end MixedTensor

section Euler

variable (k : Type*) [Field k] [CharZero k] {q r : ℕ}

local notation "R" => LaurentPolynomial k

/-- The ramified Euler derivation restricts to the ordinary Laurent Euler
derivation along the power substitution `z = u ^ q`. -/
theorem ramifiedLogEulerDerivation_algebraMap (hq : 0 < q) (p : R) :
    ramifiedLogEulerDerivation k q (algebraMap R (RamifiedLogBase k q) p) =
      algebraMap R (RamifiedLogBase k q) (WideE.laurentEulerDerivation p) := by
  let η : ℤ → ℤ := fun n => (q : ℤ) * n
  have hη : Function.Injective η := fun _ _ h => mul_left_cancel₀ (Nat.cast_ne_zero.mpr hq.ne') h
  apply Polynomial.ext
  intro j
  apply (WideE.KummerExtension.toLaurent k q).injective
  apply Finsupp.ext
  intro n
  change ((manuscriptBaseDerivation q (Polynomial.C (WideE.kummer k q p))).coeff j) n =
      ((Polynomial.C (WideE.kummer k q (WideE.laurentEulerDerivation p))).coeff j) n
  cases j with
  | zero =>
    simp only [manuscriptBaseDerivation_coeff, Polynomial.coeff_C_zero,
      Polynomial.coeff_C_succ, Finsupp.zero_apply, zero_mul, zero_add]
    change ((q : k)⁻¹ * (n : k)) * Finsupp.mapDomain η p n =
      Finsupp.mapDomain η (WideE.laurentEulerDerivation p) n
    by_cases hn : n ∈ Set.range η
    · obtain ⟨m, rfl⟩ := hn
      have hq' : (q : k) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
      have hscalar : (q : k)⁻¹ * (η m : k) = (m : k) := by
        simp only [η, Int.cast_mul, Int.cast_natCast, ← mul_assoc, inv_mul_cancel₀ hq', one_mul]
      rw [Finsupp.mapDomain_apply hη, Finsupp.mapDomain_apply hη,
        WideE.laurentEulerDerivation_coeff, hscalar]
    · simp only [Finsupp.mapDomain_notin_range _ _ hn, mul_zero]
  | succ j =>
    simp only [manuscriptBaseDerivation_coeff, Nat.succ_eq_add_one, Polynomial.coeff_C_succ,
      Finsupp.zero_apply, zero_mul, mul_zero, zero_add]

variable {S T : Type*} [CommRing S] [CommRing T]
  [Algebra k S] [Algebra k T] [Algebra (LaurentPolynomial k) S] [Algebra (LaurentPolynomial k) T]
  [IsScalarTower k (LaurentPolynomial k) S] [IsScalarTower k (LaurentPolynomial k) T]

/-- The actual relative stage inherits Euler differentiation from both factors. -/
def ramifiedRelativeStageEulerDerivation (hq : 0 < q) (dS : Derivation k S S)
    (hS : ∀ b, dS (algebraMap R S b) = algebraMap R S (WideE.laurentEulerDerivation b)) :
    Derivation k (RamifiedRelativeStage k q S) (RamifiedRelativeStage k q S) :=
  mixedRelativeTensorDerivation WideE.laurentEulerDerivation dS (ramifiedLogEulerDerivation k q)
    hS (ramifiedLogEulerDerivation_algebraMap k hq)

@[simp] theorem ramifiedRelativeStageEulerDerivation_tmul (hq : 0 < q) (dS : Derivation k S S)
    (hS : ∀ b, dS (algebraMap R S b) = algebraMap R S (WideE.laurentEulerDerivation b))
    (s : S) (a : RamifiedLogBase k q) :
    ramifiedRelativeStageEulerDerivation k hq dS hS (s ⊗ₜ[R] a) =
      dS s ⊗ₜ[R] a + s ⊗ₜ[R] ramifiedLogEulerDerivation k q a := rfl

/-- The stage transitions are differential when the prefactor map is. -/
theorem ramifiedRelativeStageRefinement_differential (hqr : q ∣ r) (hq : 0 < q) (hr : 0 < r)
    (dS : Derivation k S S) (dT : Derivation k T T)
    (hS : ∀ b, dS (algebraMap R S b) = algebraMap R S (WideE.laurentEulerDerivation b))
    (hT : ∀ b, dT (algebraMap R T b) = algebraMap R T (WideE.laurentEulerDerivation b))
    (f : S →ₐ[R] T) (hf : ∀ s, dT (f s) = f (dS s)) (x : RamifiedRelativeStage k q S) :
    ramifiedRelativeStageEulerDerivation k hr dT hT (ramifiedRelativeStageRefinement k hqr f x) =
      ramifiedRelativeStageRefinement k hqr f (ramifiedRelativeStageEulerDerivation k hq dS hS x) :=
  mixedRelativeTensorDerivation_map _ _ _ _ _ _ _ _ _ f (ramifiedLogBaseRefinement k hqr)
    hf (ramifiedLogBaseRefinement_differential k hqr hq hr) x

/-- The formal-series realization is differential given the Euler identity for
the prefactors. The logarithm and ramified coordinate use the formal-base identity. -/
theorem ramifiedRelativeSeriesMap_differential (hq : 0 < q) (dS : Derivation k S S)
    (hS : ∀ b, dS (algebraMap R S b) = algebraMap R S (WideE.laurentEulerDerivation b))
    (j : S →+* LaurentSeries k)
    (hz : j (algebraMap R S (LaurentPolynomial.T 1)) = HahnSeries.single 1 1)
    (hjC : ∀ c : k, j (algebraMap R S (LaurentPolynomial.C c)) = HahnSeries.C c)
    (hleft : ∀ s, formalAmbientDerivation q hq.ne'
        (RatFunc.C (stage38_laurentRamification q hq.ne' (j s))) =
      RatFunc.C (stage38_laurentRamification q hq.ne' (j (dS s))))
    (x : RamifiedRelativeStage k q S) :
    formalAmbientDerivation q hq.ne' (ramifiedRelativeSeriesMap k q hq S j hz x) =
      ramifiedRelativeSeriesMap k q hq S j hz (ramifiedRelativeStageEulerDerivation k hq dS hS x) := by
  let F := ramifiedRelativeSeriesMap k q hq S j hz
  refine mixedRelativeTensorDerivation_map_out _ dS (ramifiedLogEulerDerivation k q)
    (formalAmbientDerivation q hq.ne') hS (ramifiedLogEulerDerivation_algebraMap k hq) F ?_ ?_ x
  · intro s
    change formalAmbientDerivation q hq.ne' (F (algebraMap S (RamifiedRelativeStage k q S) s)) =
      F (algebraMap S (RamifiedRelativeStage k q S) (dS s))
    simpa only [F, ramifiedRelativeSeriesMap_scalar, RatFunc.algebraMap_C] using hleft s
  · intro a
    have hmap (b : RamifiedLogBase k q) :
        b.map (WideE.KummerExtension.toLaurent k q).toRingHom = (show LaurentLogBase k from b) := by
      change b.map (RingHom.id (LaurentPolynomial k)) = b
      exact Polynomial.map_id
    change formalAmbientDerivation q hq.ne' (F ((1 : S) ⊗ₜ[R] a)) =
      F ((1 : S) ⊗ₜ[R] ramifiedLogEulerDerivation k q a)
    simp only [F, ramifiedRelativeSeriesMap_right k q hq S j hz hjC, hmap]
    exact formalBaseEmbedding_differential q hq.ne' a

end Euler

end EValuesFactorization
