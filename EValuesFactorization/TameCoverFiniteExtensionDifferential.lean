import EValuesFactorization.TameLaurentFiniteExtension
import EValuesFactorization.FormalLaurentCoefficientBaseChange

/-! Analytic lifts over finite coefficient extensions extend the prescribed formal differential point. -/

noncomputable section

open scoped LaurentSeries NNReal Polynomial

namespace EValuesFactorization.TateDisk

open StrictEUnit WideE

variable {K L : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L] [NormedAlgebra K L]
  {r : ℝ≥0} [Fact (0 < r)] {m : ℕ} [Fact (0 < r ^ m)]
  (A₀ A₁ : Type*) [CommRing A₀] [CommRing A₁]
  [Algebra (TateDisk K (r ^ m)) A₀] [Algebra (TateDisk L r) A₁]
  [IsLocalization.Away (coordinate (K := K) (r ^ m)) A₀]
  [IsLocalization.Away (coordinate (K := L) r) A₁]

private theorem powerToLaurentTaylor_mapCoefficients (a : TateDisk K r) :
    powerToLaurentTaylor r (mapCoefficients (K := K) (L := L) r a) =
      laurentSeriesMap (algebraMap K L) (powerToLaurentTaylor r a) := by
  simp only [powerToLaurentTaylor, RingHom.comp_apply, taylor_mapCoefficients]
  exact (laurentSeriesMap_ofPowerSeries (algebraMap K L) (taylor r a)).symm

theorem laurentTaylor_comp_expandCoefficients (hm : 0 < m) :
    (laurentTaylor (K := L) r A₁).comp
        (laurentExpandCoefficients (K := K) (L := L) r m A₀ A₁ hm) =
      (laurentSeriesMap (algebraMap K L)).comp
        ((formalLaurentExpand K m hm).comp (laurentTaylor (K := K) (r ^ m) A₀)) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (coordinate (K := K) (r ^ m)))
  apply RingHom.ext
  intro a
  simp only [RingHom.comp_apply, laurentExpandCoefficients_algebraMap, laurentTaylor_algebraMap,
    powerToLaurentTaylor_mapCoefficients, powerToLaurentTaylor_expand]

/-- Analytic pullback with coefficient extension agrees with the prescribed
formal ramification and then coefficient extension. -/
theorem laurentLogTaylor_expandCoefficients (hm : 0 < m) (x : A₀[X]) :
    laurentLogTaylor (K := L) r A₁
        (Polynomial.map (laurentExpandCoefficients (K := K) (L := L) r m A₀ A₁ hm) x) =
      formalRatFuncCoefficientMap (algebraMap K L)
        (formalRatFuncExpand K m hm (laurentLogTaylor (K := K) (r ^ m) A₀ x)) := by
  change algebraMap (L⸨X⸩)[X] (RatFunc L⸨X⸩) _ =
    formalRatFuncCoefficientMap (algebraMap K L)
      (formalRatFuncExpand K m hm (algebraMap (K⸨X⸩)[X] (RatFunc K⸨X⸩) _))
  rw [formalRatFuncExpand_algebraMap, formalRatFuncCoefficientMap_algebraMap]
  apply congrArg (algebraMap (L⸨X⸩)[X] (RatFunc L⸨X⸩))
  change Polynomial.map (laurentTaylor (K := L) r A₁)
      (Polynomial.map (laurentExpandCoefficients (K := K) (L := L) r m A₀ A₁ hm) x) =
    Polynomial.map (laurentSeriesMap (algebraMap K L))
      (Polynomial.map (formalLaurentExpand K m hm) (Polynomial.map (laurentTaylor (K := K) (r ^ m) A₀) x))
  rw [Polynomial.map_map, Polynomial.map_map, Polynomial.map_map, laurentTaylor_comp_expandCoefficients]
  rfl

set_option synthInstance.maxHeartbeats 85000 in
set_option maxHeartbeats 850000 in
/-- The formal germ of a section over the coefficient extension is horizontal
when the lower germ is horizontal and the cover is unramified. -/
theorem tameSection_laurentLogTaylor_horizontal [CharZero K] [CharZero L]
    {k R S : Type*} [CommRing k] [CommRing R] [CommRing S] [Algebra k L] [Algebra k R]
    [Algebra k S] [Algebra R S]
    [Algebra.FormallyUnramified R S]
    (δ : Derivation k R R) (D : Derivation k S S)
    (hD : ∀ a, D (algebraMap R S a) = algebraMap R S (δ a))
    (b : R →+* A₀[X]) (s : S →+* A₁[X]) {q : ℕ} (hq : 0 < q) (hm : 0 < m)
    (hs : s.comp (algebraMap R S) =
      (Polynomial.mapRingHom (laurentExpandCoefficients (K := K) (L := L) r m A₀ A₁ hm)).comp b)
    (hb : ∀ a, formalAmbientDerivation q hq.ne' (laurentLogTaylor (K := K) (r ^ m) A₀ (b a)) =
      laurentLogTaylor (K := K) (r ^ m) A₀ (b (δ a))) :
    ∀ a, formalAmbientDerivation (q * m) (Nat.mul_pos hq hm).ne'
        (laurentLogTaylor (K := L) r A₁ (s a)) = laurentLogTaylor (K := L) r A₁ (s (D a)) := by
  letI ground : Algebra k (RatFunc L⸨X⸩) :=
    ((algebraMap L (RatFunc L⸨X⸩)).comp (algebraMap k L)).toAlgebra
  letI : SMul k (RatFunc L⸨X⸩) := ground.toSMul
  letI : SMul L (RatFunc L⸨X⸩) := (inferInstanceAs (Algebra L (RatFunc L⸨X⸩))).toSMul
  letI : IsScalarTower k L (RatFunc L⸨X⸩) :=
    IsScalarTower.of_algebraMap_eq (R := k) (S := L) (A := RatFunc L⸨X⸩) fun _ => rfl
  let low := (laurentLogTaylor (K := K) (r ^ m) A₀).comp b
  let high := (laurentLogTaylor (K := L) r A₁).comp s
  let extend := (formalRatFuncCoefficientMap (algebraMap K L)).comp (formalRatFuncExpand K m hm)
  let d := (formalAmbientDerivation (k := L) (q * m) (Nat.mul_pos hq hm).ne').restrictScalars k
  have hExt : high.comp (algebraMap R S) = extend.comp low := by
    apply RingHom.ext
    intro a
    exact (congrArg (laurentLogTaylor (K := L) r A₁) (RingHom.congr_fun hs a)).trans
      (laurentLogTaylor_expandCoefficients A₀ A₁ hm (b a))
  have hLow (a : R) : d ((extend.comp low) a) = (extend.comp low) (δ a) := by
    change formalAmbientDerivation (q * m) (Nat.mul_pos hq hm).ne' (formalRatFuncCoefficientMap (algebraMap K L)
        (formalRatFuncExpand K m hm (low a))) =
      formalRatFuncCoefficientMap (algebraMap K L) (formalRatFuncExpand K m hm (low (δ a)))
    rw [formalAmbientDerivation_coefficientMap, formalRatFuncExpand_differential q m hq hm]
    exact congrArg (fun x => formalRatFuncCoefficientMap (algebraMap K L)
      (formalRatFuncExpand K m hm x)) (hb a)
  exact commutes_derivation_of_unramified_extension δ D d (extend.comp low) high hExt hD hLow

end EValuesFactorization.TateDisk
