import EValuesFactorization.GeometricGenericTranslation
import EValuesFactorization.GeometricLiftedTranslationGeneration
import EValuesFactorization.NormalizationDeckCorrection
import EValuesFactorization.ScalarExtendedChartTower
import EValuesFactorization.ScalarExtendedCoverTranslation
import EValuesFactorization.ScalarExtendedFiniteMap
import EValuesFactorization.ScalarExtendedTripleChart

/-! The normalized big cell gives the marked translation by the geometric
generic point of the covering group. -/

noncomputable section

open Function WideE StrictEUnit
open scoped Matrix TensorProduct

namespace EValuesFactorization

universe u

variable {k H B D S K Ω : Type u} {ι : Type*}
  [Field k] [CharZero k] [IsAlgClosed k] [Field K] [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
  [Algebra k K] [Algebra k Ω] [Algebra K Ω] [IsScalarTower k K Ω]
  [CommRing H] [HopfAlgebra k H] [IsDomain H] [Algebra.FiniteType k H]
  [CommRing B] [HopfAlgebra k B] [CommRing D] [HopfAlgebra k D]
  [CommRing S] [IsDomain S] [Algebra k S] [Algebra H S] [IsScalarTower k H S]
  [Algebra S K] [IsScalarTower k S K] [IsFractionRing S K] [Fintype ι] [DecidableEq ι]

attribute [local instance] hopfScalarExtension

local notation "HΩ" => (Ω ⊗[k] H)
local notation "SΩ" => (Ω ⊗[k] S)
local notation "BΩ" => (Ω ⊗[k] B)
local notation "DΩ" => (Ω ⊗[k] D)

set_option maxHeartbeats 8500000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The literal base-changed Gauss chart supplies both the geometric generic
translation lift and the deck automorphism carrying it to the prescribed point. -/
theorem exists_geometricGenericTranslation_of_normalBigCell
    (w : ι → ℤ) (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (πD : H →ₐc[k] B) (hDiag : ∀ i j, i ≠ j → πD (U.val i j) = 0)
    (i : B →ₐc[k] D)
    (hTorus : ∀ p : BΩ →ₐ[Ω] Ω, ∃ p' : DΩ →ₐ[Ω] Ω,
      p'.comp (scalarExtendBialgHom (F := Ω) i : BΩ →ₐ[Ω] DΩ) = p)
    (d : H) (hd : Bialgebra.counitAlgHom k H d ≠ 0)
    (n : H →ₐ[k] k)
    (hFlip : U.val.map n * Matrix.diagonal (fun i => (w i : k)) =
      -Matrix.diagonal (fun i => (w i : k)) * U.val.map n)
    (N : S ≃ₐ[k] S) (e : S →ₐ[k] k) (hNormal : IsIntegrallyClosed SΩ) :
    let j := IsScalarTower.toAlgHom k H S
    let w' := (OrderDual.toDual ∘ w : ι → ℤᵒᵈ)
    let hL := blockUnitriangularIdeal_isHopf w U hΔ hε
    let hR := blockUnitriangularIdeal_isHopf w' U hΔ hε
    let A := H ⧸ blockUnitriangularIdeal w U.val
    let C := H ⧸ blockUnitriangularIdeal w' U.val
    letI : HopfAlgebra k A := hL.quotientHopf
    letI : HopfAlgebra k C := hR.quotientHopf
    let L : H →ₐc[k] A := hL.quotientBialgHom
    let R : H →ₐc[k] C := hR.quotientBialgHom
    let T := ((A ⊗[k] D) ⊗[k] C)
    [IsDomain T] → [Algebra S T] → [IsScalarTower k S T] → [IsLocalization.Away (j d) T] →
    ∀ chart : Localization.Away d ≃ₐ[k] ((A ⊗[k] B) ⊗[k] C),
      (∀ a : H, chart (algebraMap H (Localization.Away d) a) = tripleHopfProduct L πD R a) →
      (IsScalarTower.toAlgHom k S T).comp j =
        (Algebra.TensorProduct.map (Algebra.TensorProduct.map (AlgHom.id k A) (i : B →ₐ[k] D))
          (AlgHom.id k C)).comp (tripleHopfProduct L πD R) →
      j.toRingHom.Finite → N.toAlgHom.comp j = j.comp (hopfTranslation n).toAlgHom →
      e.comp j = Bialgebra.counitAlgHom k H →
      ∃ F : SΩ ≃ₐ[Ω] SΩ,
        let u : S →ₐ[k] SΩ := Algebra.TensorProduct.includeRight
        let f := (F.toAlgHom.restrictScalars k).comp u
        let p := (IsScalarTower.toAlgHom k K Ω).comp (IsScalarTower.toAlgHom k S K)
        f.comp j = (Algebra.TensorProduct.map (p.comp j) j).comp (Bialgebra.comulAlgHom k H) ∧
        (tensorPoint (AlgHom.id k Ω) ((Algebra.ofId k Ω).comp e)).comp f = p := by
  intro j w' hL hR A C
  letI : HopfAlgebra k A := hL.quotientHopf
  letI : HopfAlgebra k C := hR.quotientHopf
  intro L R T _ _ _ _ chart hChart hAbove hFinite hN he
  letI : CommRing T := inferInstanceAs (CommRing ((A ⊗[k] D) ⊗[k] C))
  letI : Algebra k T := inferInstanceAs (Algebra k ((A ⊗[k] D) ⊗[k] C))
  letI : CommRing (Ω ⊗[k] T) := Algebra.TensorProduct.instCommRing
  letI : Algebra Ω (Ω ⊗[k] T) := Algebra.TensorProduct.leftAlgebra
  let AΩ := Ω ⊗[k] A
  let CΩ := Ω ⊗[k] C
  letI : CommRing AΩ := inferInstanceAs (CommRing (Ω ⊗[k] A))
  letI : CommRing CΩ := inferInstanceAs (CommRing (Ω ⊗[k] C))
  letI : Algebra Ω AΩ := inferInstanceAs (Algebra Ω (Ω ⊗[k] A))
  letI : Algebra Ω CΩ := inferInstanceAs (Algebra Ω (Ω ⊗[k] C))
  let TΩ := ((AΩ ⊗[Ω] DΩ) ⊗[Ω] CΩ)
  letI chartRing : CommRing TΩ := inferInstanceAs (CommRing ((AΩ ⊗[Ω] DΩ) ⊗[Ω] CΩ))
  letI : NonAssocSemiring TΩ := chartRing.toNonAssocSemiring
  letI : Algebra Ω TΩ := inferInstanceAs (Algebra Ω ((AΩ ⊗[Ω] DΩ) ⊗[Ω] CΩ))
  let LΩ := scalarExtendBialgHom (F := Ω) L
  let MΩ := scalarExtendBialgHom (F := Ω) πD
  let RΩ := scalarExtendBialgHom (F := Ω) R
  let iΩ := scalarExtendBialgHom (F := Ω) i
  let jΩ := Algebra.TensorProduct.map (AlgHom.id Ω Ω) j
  let dΩ := (1 : Ω) ⊗ₜ[k] d
  let b := IsScalarTower.toAlgHom k S T
  let E : TΩ ≃ₐ[Ω] Ω ⊗[k] T := tripleTensorBaseChangeEquiv k Ω A D C
  let bc := Algebra.TensorProduct.map (AlgHom.id Ω Ω) b
  let bΩ : SΩ →ₐ[Ω] TΩ := E.symm.toAlgHom.comp bc
  letI : Algebra HΩ SΩ := jΩ.toRingHom.toAlgebra
  letI : IsScalarTower Ω HΩ SΩ := IsScalarTower.of_algHom jΩ
  letI : Algebra SΩ (Ω ⊗[k] T) := bc.toRingHom.toAlgebra
  letI chartOverCover : Algebra SΩ TΩ := RingHom.toAlgebra bΩ.toRingHom
  letI : SMul SΩ TΩ := chartOverCover.toSMul
  letI : IsScalarTower Ω SΩ TΩ := IsScalarTower.of_algHom bΩ
  letI : IsLocalization.Away (jΩ dΩ) (Ω ⊗[k] T) :=
    scalarExtended_isLocalizationAway (J := Ω) (j d)
  let E₀ : (Ω ⊗[k] T) ≃ₐ[SΩ] TΩ := { E.symm.toRingEquiv with commutes' := fun _ => rfl }
  letI : IsLocalization.Away (jΩ dΩ) TΩ :=
    IsLocalization.isLocalization_of_algEquiv (Submonoid.powers (jΩ dΩ)) E₀
  letI : IsDomain SΩ := tensorProduct_isDomain_of_isAlgClosed
  letI : IsDomain HΩ := tensorProduct_isDomain_of_isAlgClosed
  letI : Algebra.FiniteType Ω HΩ := Algebra.FiniteType.baseChange (R := k) Ω
  letI : IsDomain (Ω ⊗[k] T) := tensorProduct_isDomain_of_isAlgClosed
  letI : IsDomain TΩ := MulEquiv.isDomain _ E.toMulEquiv
  let Q := FractionRing SΩ
  let dS := jΩ dΩ
  have hNonzero : dS ≠ 0 := by
    have h : e (j d) ≠ 0 := (AlgHom.congr_fun he d).trans_ne hd
    have hdS : j d ≠ 0 := by
      intro hz
      exact h (by rw [hz, map_zero])
    let r : S →ₐ[k] SΩ := Algebra.TensorProduct.includeRight
    have hr : Injective r := Algebra.TensorProduct.includeRight_injective (algebraMap k Ω).injective
    change r (j d) ≠ 0
    exact fun hz => hdS (hr (hz.trans (map_zero r).symm))
  have hUnit : IsUnit (algebraMap SΩ Q dS) := by
    apply isUnit_iff_ne_zero.mpr
    exact fun hz => hNonzero (IsFractionRing.injective SΩ Q (hz.trans (map_zero _).symm))
  let f : TΩ →+* Q := IsLocalization.Away.lift (S := TΩ) dS hUnit
  letI fieldOverChart : Algebra TΩ Q := f.toAlgebra
  letI : SMul TΩ Q := fieldOverChart.toSMul
  have hf (a : SΩ) : f (algebraMap SΩ TΩ a) = algebraMap SΩ Q a :=
    IsLocalization.Away.lift_eq (S := TΩ) dS hUnit a
  letI : IsScalarTower SΩ TΩ Q :=
    IsScalarTower.of_algebraMap_eq (R := SΩ) (S := TΩ) (A := Q) fun a => (hf a).symm
  letI : IsScalarTower Ω TΩ Q := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply Ω SΩ Q, IsScalarTower.algebraMap_apply Ω SΩ TΩ,
      ← IsScalarTower.algebraMap_apply SΩ TΩ Q]
  letI : IsFractionRing TΩ Q := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization
    (Submonoid.powers dS) TΩ Q
  letI : Module.Finite HΩ SΩ := finite_scalarExtendedMap (J := Ω) j hFinite
  let T₀ := ((A ⊗[k] B) ⊗[k] C)
  letI : CommRing T₀ := inferInstanceAs (CommRing ((A ⊗[k] B) ⊗[k] C))
  letI : Algebra k T₀ := inferInstanceAs (Algebra k ((A ⊗[k] B) ⊗[k] C))
  letI : CommRing (Ω ⊗[k] T₀) := Algebra.TensorProduct.instCommRing
  let m := Algebra.TensorProduct.map (Algebra.TensorProduct.map (AlgHom.id k A) (i : B →ₐ[k] D)) (AlgHom.id k C)
  let mBase : (Ω ⊗[k] T₀) →ₐ[Ω] (Ω ⊗[k] T) := Algebra.TensorProduct.map (AlgHom.id Ω Ω) m
  let mΩ := Algebra.TensorProduct.map (Algebra.TensorProduct.map (AlgHom.id Ω AΩ) (iΩ : BΩ →ₐ[Ω] DΩ))
    (AlgHom.id Ω CΩ)
  have hBΩ : bΩ.comp jΩ = mΩ.comp (tripleHopfProduct LΩ MΩ RΩ) := by
    apply AlgHom.ext
    intro x
    apply E.injective
    change E (E.symm (bc (jΩ x))) = E (mΩ (tripleHopfProduct LΩ MΩ RΩ x))
    rw [E.apply_symm_apply]
    have hMap : bc.comp jΩ = (Algebra.TensorProduct.map (AlgHom.id Ω Ω) m).comp
        (Algebra.TensorProduct.map (AlgHom.id Ω Ω) (tripleHopfProduct L πD R)) := by
      apply Algebra.TensorProduct.ext'
      intro a z
      simp only [bc, jΩ, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
      exact congrArg (fun y : T => a ⊗ₜ[k] y) (AlgHom.congr_fun hAbove z)
    rw [show bc (jΩ x) = _ from AlgHom.congr_fun hMap x]
    have hComp := tripleTensorBaseChangeEquiv_middleMap k Ω A B C (i : B →ₐ[k] D)
    have hProd := scalarExtended_tripleHopfProduct (J := Ω) L πD R
    exact (congrArg mBase
      ((AlgHom.congr_fun hProd x).symm)).trans ((AlgHom.congr_fun hComp _).symm)
  let u := IsScalarTower.toAlgHom Ω TΩ Q
  let v := IsScalarTower.toAlgHom Ω SΩ Q
  have hV : v.comp jΩ = u.comp (mΩ.comp (tripleHopfProduct LΩ MΩ RΩ)) := by
    have hu : v = u.comp bΩ := AlgHom.ext fun x => IsScalarTower.algebraMap_apply SΩ TΩ Q x
    rw [hu, AlgHom.comp_assoc, hBΩ]
  have hn : scalarExtendPoint (A := Ω) ((Algebra.ofId k Ω).comp n) ∈
      subgroupOfLiftedTranslations (v.comp jΩ) :=
    scalarExtended_mem_liftedTranslations_of_regularCoverEquiv (J := Ω) j n N hN
  rw [hV] at hn
  have hG := liftedTranslations_eq_top_over_scalarExtension (K := Q) w U hΔ hε πD hDiag i hTorus
    n hFlip d (fun h => hd (by rw [h, map_zero])) chart hChart hn
  letI : Group (HΩ →ₐ[Ω] Ω) := hopfPointGroup (k := Ω) (H := HΩ) (A := Ω)
  obtain ⟨chartΩ, hChartΩ⟩ := exists_tripleMulChart_over_scalarExtension (J := Ω) L πD R chart hChart
  apply exists_geometricGenericTranslation_of_liftedPoint (K := K) (L := Ω) e hNormal he inferInstance
  · rw [hV, hG]
    exact Subgroup.mem_top _
  · intro x hx
    let p := scalarExtendPoint (A := Ω) ((IsScalarTower.toAlgHom k K Ω).comp (IsScalarTower.toAlgHom k S K))
    have hp : p (jΩ dΩ) ≠ 0 := by
      change scalarExtendPoint (A := Ω) ((IsScalarTower.toAlgHom k K Ω).comp (IsScalarTower.toAlgHom k S K))
        ((1 : Ω) ⊗ₜ[k] j d) ≠ 0
      rw [scalarExtendPoint_one_tmul]
      exact fun hz => hNonzero (by
        have hInj := (algebraMap K Ω).injective.comp (IsFractionRing.injective S K)
        have hh : j d = 0 := hInj (hz.trans (map_zero ((algebraMap K Ω).comp (algebraMap S K))).symm)
        change (1 : Ω) ⊗ₜ[k] j d = 0
        rw [hh, TensorProduct.tmul_zero])
    letI : IsLocalization.Away (algebraMap HΩ SΩ dΩ) (((AΩ ⊗[Ω] DΩ) ⊗[Ω] CΩ)) :=
      inferInstanceAs (IsLocalization.Away (jΩ dΩ) TΩ)
    exact exists_normalizationDeckCorrection_of_bigCell (k := Ω) (H := HΩ) (A := AΩ)
      (B := BΩ) (B' := DΩ) (C := CΩ) (S := SΩ) (K := Q)
      LΩ MΩ RΩ iΩ (d := dΩ) chartΩ hChartΩ p x hp hx hBΩ

end EValuesFactorization
