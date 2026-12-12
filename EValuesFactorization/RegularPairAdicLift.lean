import EValuesFactorization.RegularPairLocalization
import EValuesFactorization.NoetherianSmoothFlat
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.Regular.RegularSequence

/-! Compatible lifts across a tower of thickenings of a complete algebra. -/

namespace EValuesFactorization

noncomputable section

universe u

open RingTheory.Sequence
open scoped Pointwise TensorProduct

variable {R C B : Type u} [CommRing R] [CommRing C] [CommRing B] [Algebra R C] [Algebra R B]

private theorem adicComplete_iff_of_bijective (I : Ideal R) (M : Type u) [AddCommGroup M] [Module R M] :
    IsAdicComplete I M ↔ Function.Bijective (AdicCompletion.of I M) := by
  constructor
  · intro h
    letI := h
    refine ⟨fun a b hab => (IsHausdorff.eq_iff_smodEq (I := I)).mpr (fun n =>
      congrArg (fun z : AdicCompletion I M => z.val n) hab), ?_⟩
    intro z
    obtain ⟨s, rfl⟩ := AdicCompletion.mk_surjective I M z
    obtain ⟨a, ha⟩ := IsPrecomplete.prec (I := I) (M := M) inferInstance s.property
    exact ⟨a, AdicCompletion.ext fun n => (ha n).symm⟩
  · intro h
    refine { haus' := fun a ha => h.1 (AdicCompletion.ext ha), prec' := ?_ }
    intro s hs
    let t : AdicCompletion.AdicCauchySequence I M := ⟨s, hs⟩
    obtain ⟨a, ha⟩ := h.2 (AdicCompletion.mk I M t)
    exact ⟨a, fun n => (congrArg (fun z : AdicCompletion I M => z.val n) ha).symm⟩

private theorem adicComplete_finiteModule (I : Ideal R) [IsNoetherianRing R] [IsAdicComplete I R]
    (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M] : IsAdicComplete I M := by
  let base := LinearEquiv.ofBijective (AdicCompletion.of I R) ((adicComplete_iff_of_bijective I R).mp inferInstance)
  let e := (TensorProduct.lid R M).symm ≪≫ₗ base.rTensor M ≪≫ₗ
    (AdicCompletion.ofTensorProductEquivOfFiniteNoetherian I M).restrictScalars R
  apply (adicComplete_iff_of_bijective I M).mpr
  have he : ⇑(AdicCompletion.of I M) = ⇑e := by
    funext a
    change AdicCompletion.of I M a = AdicCompletion.ofTensorProduct I M (AdicCompletion.of I R 1 ⊗ₜ[R] a)
    rw [AdicCompletion.ofTensorProduct_tmul, show AdicCompletion.of I R 1 = 1 from rfl, one_smul]
  rw [he]
  exact e.bijective

private theorem adicComplete_span_singleton (J : Ideal R) (M : Type u) [AddCommGroup M] [Module R M]
    [IsAdicComplete J M] {a : R} (ha : a ∈ J) : IsAdicComplete (Ideal.span {a}) M := by
  let I := Ideal.span {a}
  have hIJ : I ≤ J := (Ideal.span_singleton_le_iff_mem J).mpr ha
  have hLe (n : ℕ) : (I ^ n • (⊤ : Submodule R M)) ≤ J ^ n • ⊤ :=
    Submodule.smul_mono_left (Ideal.pow_right_mono hIJ n)
  have hPow (n : ℕ) : I ^ n • (⊤ : Submodule R M) = a ^ n • ⊤ := by
    rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul]
  refine { haus' := fun b hb => IsHausdorff.haus (I := J) inferInstance b (fun n => (hb n).mono (hLe n)), prec' := ?_ }
  intro f hf
  obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := J) (M := M) inferInstance
    (fun {m n} hmn => (hf hmn).mono (hLe m))
  refine ⟨L, fun n => ?_⟩
  have hStep (m : ℕ) : ∃ c : M, f (n + m + 1) - f (n + m) = a ^ (n + m) • c := by
    have h := SModEq.sub_mem.mp (hf (Nat.le_succ (n + m))).symm
    rw [hPow] at h
    obtain ⟨c, _, hc⟩ := h
    exact ⟨c, hc.symm⟩
  choose c hc using hStep
  let s (m : ℕ) : M := ∑ i ∈ Finset.range m, a ^ i • c i
  have hIncrement (m : ℕ) : s m ≡ s (m + 1) [SMOD (J ^ m • ⊤ : Submodule R M)] := by
    apply SModEq.sub_mem.mpr
    change s m - (∑ i ∈ Finset.range (m + 1), a ^ i • c i) ∈ J ^ m • ⊤
    rw [Finset.sum_range_succ, ← show s m = _ from rfl, sub_add_cancel_left]
    exact Submodule.neg_mem _ (Submodule.smul_mem_smul (Ideal.pow_mem_pow ha m) Submodule.mem_top)
  have hCauchy {m p : ℕ} (hmp : m ≤ p) : s m ≡ s p [SMOD (J ^ m • ⊤ : Submodule R M)] := by
    induction p, hmp using Nat.le_induction with
    | base => exact SModEq.rfl
    | succ p hp ih => exact ih.trans ((hIncrement p).mono (Submodule.smul_mono_left (Ideal.pow_le_pow_right hp)))
  obtain ⟨w, hw⟩ := IsPrecomplete.prec (I := J) (M := M) inferInstance hCauchy
  have hS (m : ℕ) : f (n + m) - f n = a ^ n • s m := by
    induction m with
    | zero => simp [s]
    | succ m ih =>
      calc
        f (n + (m + 1)) - f n = (f (n + m + 1) - f (n + m)) + (f (n + m) - f n) := by
          rw [← add_assoc]
          abel
        _ = a ^ n • s (m + 1) := by
          rw [hc, ih, pow_add, mul_smul, show s (m + 1) = s m + a ^ m • c m from Finset.sum_range_succ _ _, smul_add, add_comm]
  have hFinal : L - f n = a ^ n • w := (IsHausdorff.eq_iff_smodEq (I := J)).mpr fun m => by
    have h := ((hL (n + m)).symm.mono (Submodule.smul_mono_left (Ideal.pow_le_pow_right (Nat.le_add_left m n))))
    have h' := h.sub (SModEq.refl (f n))
    exact (hS m ▸ h').trans ((hw m).smul (a ^ n))
  apply SModEq.sub_mem.mpr
  rw [← neg_sub, hFinal, hPow]
  exact Submodule.neg_mem _ ⟨w, Submodule.mem_top, rfl⟩

/-- A finite algebra over a complete noetherian local ring is complete
for the image of each principal ideal in the maximal ideal. -/
theorem isAdicComplete_principalImage_of_finite
    [IsNoetherianRing R] [IsLocalRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [Module.Finite R C] {a : R} (ha : a ∈ IsLocalRing.maximalIdeal R) :
    IsAdicComplete (Ideal.span {algebraMap R C a}) C := by
  let I := Ideal.span ({a} : Set R)
  letI : IsAdicComplete (IsLocalRing.maximalIdeal R) C := adicComplete_finiteModule (IsLocalRing.maximalIdeal R) C
  have h : IsAdicComplete I C := adicComplete_span_singleton (IsLocalRing.maximalIdeal R) C ha
  have hIMap : I.map (algebraMap R C) = Ideal.span {algebraMap R C a} := by
    rw [Ideal.map_span, Set.image_singleton]
  have hEq (n : ℕ) : ((Ideal.span {algebraMap R C a} : Ideal C) ^ n • (⊤ : Submodule C C)).restrictScalars R =
      I ^ n • (⊤ : Submodule R C) := by
    rw [← hIMap, ← Ideal.map_pow, Ideal.smul_restrictScalars]
    rfl
  refine { haus' := fun c hc => IsHausdorff.haus (I := I) h.toIsHausdorff c (fun n => ?_), prec' := ?_ }
  · apply SModEq.zero.mpr
    rw [← hEq]
    exact SModEq.zero.mp (hc n)
  · intro f hf
    have hCompat {m n : ℕ} (hmn : m ≤ n) : f m ≡ f n [SMOD (I ^ m • ⊤ : Submodule R C)] :=
      SModEq.sub_mem.mpr (hEq m ▸ SModEq.sub_mem.mp (hf hmn))
    obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := I) h.toIsPrecomplete hCompat
    refine ⟨L, fun n => SModEq.sub_mem.mpr ?_⟩
    change f n - L ∈ ((Ideal.span {algebraMap R C a} : Ideal C) ^ n • (⊤ : Submodule C C)).restrictScalars R
    rw [hEq]
    exact SModEq.sub_mem.mp (hL n)

private def quotientReduction {I J : Ideal C} (h : I ≤ J) : C ⧸ I →ₐ[R] C ⧸ J :=
  { Ideal.Quotient.factor h with commutes' := fun _ => rfl }

private theorem quotientReduction_nilpotent (I : Ideal C) (n : ℕ) (hn : 1 ≤ n) :
    IsNilpotent (RingHom.ker (quotientReduction (R := R)
      (show I ^ n ≤ I from (Ideal.pow_le_pow_right hn).trans (pow_one I).le)).toRingHom) := by
  let step : C ⧸ I ^ n →ₐ[R] C ⧸ I := quotientReduction ((Ideal.pow_le_pow_right hn).trans (pow_one I).le)
  let π := Ideal.Quotient.mk (I ^ n)
  have hKer : RingHom.ker step.toRingHom ≤ I.map π := by
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective a
    change Ideal.Quotient.mk I c = 0 at ha
    exact Ideal.mem_map_of_mem π (Ideal.Quotient.eq_zero_iff_mem.mp ha)
  refine ⟨n, le_bot_iff.mp ?_⟩
  calc
    RingHom.ker step.toRingHom ^ n ≤ (I.map π) ^ n := Ideal.pow_right_mono hKer n
    _ = ⊥ := by rw [← Ideal.map_pow, Ideal.map_quotient_self]

private theorem exists_algHom_of_compatible_quotients
    (I : Ideal C) [IsAdicComplete I C] (g : ∀ n : ℕ, B →ₐ[R] C ⧸ I ^ n)
    (hg : ∀ m n (h : m ≤ n), (quotientReduction (Ideal.pow_le_pow_right h)).comp (g n) = g m) :
    ∃ f : B →ₐ[R] C, ∀ n, (Ideal.Quotient.mkₐ R (I ^ n)).comp f = g n := by
  let q (n : ℕ) := Ideal.Quotient.mkₐ R (I ^ n)
  have hEq (n : ℕ) (a b : C) : a ≡ b [SMOD (I ^ n • ⊤ : Submodule C C)] ↔ q n a = q n b := by
    have h : (I ^ n • ⊤ : Submodule C C) = (I ^ n : Ideal C) := by simp
    rw [h]
    rfl
  have hSeparated {a b : C} (h : ∀ n, q n a = q n b) : a = b :=
    (IsHausdorff.eq_iff_smodEq (I := I)).mpr fun n => (hEq n a b).mpr (h n)
  have hLimit (b : B) : ∃ c : C, ∀ n, q n c = g n b := by
    choose a ha using fun n => Ideal.Quotient.mk_surjective (g n b)
    have hCauchy {m n : ℕ} (hmn : m ≤ n) : a m ≡ a n [SMOD (I ^ m • ⊤ : Submodule C C)] := by
      apply (hEq m (a m) (a n)).mpr
      calc
        q m (a m) = g m b := ha m
        _ = quotientReduction (R := R) (Ideal.pow_le_pow_right hmn) (g n b) :=
          (AlgHom.congr_fun (hg m n hmn) b).symm
        _ = q m (a n) := congrArg _ (ha n).symm
    obtain ⟨c, hc⟩ := IsPrecomplete.prec (I := I) (M := C) inferInstance hCauchy
    exact ⟨c, fun n => ((hEq n (a n) c).mp (hc n)).symm.trans (ha n)⟩
  choose f hf using hLimit
  let F : B →ₐ[R] C :=
    { toFun := f
      map_one' := hSeparated fun n => by rw [hf, map_one, map_one]
      map_mul' := fun a b => hSeparated fun n => by simp only [hf, map_mul]
      map_zero' := hSeparated fun n => by rw [hf, map_zero, map_zero]
      map_add' := fun a b => hSeparated fun n => by simp only [hf, map_add]
      commutes' := fun r => hSeparated fun n => by rw [hf, AlgHom.commutes, AlgHom.commutes] }
  exact ⟨F, fun n => AlgHom.ext fun b => hf b n⟩

set_option maxHeartbeats 1300000 in
/-- The lifts on the two principal opens extend to an adically complete
target when the regular-pair hypotheses hold on its thickenings. -/
theorem exists_algHom_lift_of_regularPair_isAdicComplete
    (I : Ideal C) [IsAdicComplete I C] {x y : R}
    [Algebra.FormallyEtale R (Localization.Away (algebraMap R B x))]
    [Algebra.FormallyEtale R (Localization.Away (algebraMap R B y))]
    [Algebra.FormallyUnramified R (Localization.Away (algebraMap R B (x * y)))]
    (hx : ∀ n : ℕ, IsSMulRegular (C ⧸ I ^ n) x)
    (hy : ∀ n : ℕ, IsSMulRegular (C ⧸ I ^ n) y)
    (hxy : ∀ n : ℕ, IsSMulRegular ((C ⧸ I ^ n) ⧸ (x • (⊤ : Submodule R (C ⧸ I ^ n)))) y)
    (hx₀ : IsSMulRegular (C ⧸ I) x) (f₀ : B →ₐ[R] C ⧸ I) :
    ∃ f : B →ₐ[R] C, (Ideal.Quotient.mkₐ R I).comp f = f₀ := by
  classical
  let reduce (n : ℕ) (hn : 1 ≤ n) : C ⧸ I ^ n →ₐ[R] C ⧸ I :=
    quotientReduction ((Ideal.pow_le_pow_right hn).trans (pow_one I).le)
  have hLift (n : ℕ) (hn : 1 ≤ n) : ∃! g : B →ₐ[R] C ⧸ I ^ n, (reduce n hn).comp g = f₀ :=
    existsUnique_algHom_lift_of_regularPair (reduce n hn)
      (Ideal.Quotient.factor_surjective ((Ideal.pow_le_pow_right hn).trans (pow_one I).le))
      (quotientReduction_nilpotent (R := R) I n hn) (hx n) (hy n) (hxy n) hx₀ f₀
  let g (n : ℕ) : B →ₐ[R] C ⧸ I ^ n := if hn : 1 ≤ n then (hLift n hn).exists.choose else by
    haveI : Subsingleton (C ⧸ I ^ n) := Ideal.Quotient.subsingleton_iff.mpr (by simp [show n = 0 by omega])
    exact { toFun := fun _ => 0
            map_one' := Subsingleton.elim _ _
            map_mul' := fun _ _ => Subsingleton.elim _ _
            map_zero' := rfl
            map_add' := fun _ _ => Subsingleton.elim _ _
            commutes' := fun _ => Subsingleton.elim _ _ }
  have hg (n : ℕ) (hn : 1 ≤ n) : (reduce n hn).comp (g n) = f₀ := by
    simp only [g, dif_pos hn]
    exact (hLift n hn).exists.choose_spec
  have hCompatible (m n : ℕ) (hmn : m ≤ n) :
      (quotientReduction (Ideal.pow_le_pow_right hmn)).comp (g n) = g m := by
    by_cases hm : 1 ≤ m
    · have hComp : (reduce m hm).comp (quotientReduction (Ideal.pow_le_pow_right hmn)) =
        reduce n (hm.trans hmn) := by
        ext a
        obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective a
        rfl
      apply (hLift m hm).unique _ (hg m hm)
      rw [← AlgHom.comp_assoc, hComp, hg n (hm.trans hmn)]
    · haveI : Subsingleton (C ⧸ I ^ m) := Ideal.Quotient.subsingleton_iff.mpr (by simp [show m = 0 by omega])
      exact AlgHom.ext fun _ => Subsingleton.elim _ _
  obtain ⟨f, hf⟩ := exists_algHom_of_compatible_quotients I g hCompatible
  refine ⟨f, ?_⟩
  have hq : (reduce 1 le_rfl).comp (Ideal.Quotient.mkₐ R (I ^ 1)) = Ideal.Quotient.mkₐ R I := rfl
  rw [← hq, AlgHom.comp_assoc, hf 1, hg 1 le_rfl]

private theorem regular_on_quotSMulTop_pow
    {M : Type*} [AddCommGroup M] [Module R M] {f x : R}
    (hf : IsSMulRegular M f) (hx : IsSMulRegular (QuotSMulTop f M) x) (n : ℕ) :
    IsSMulRegular (QuotSMulTop (f ^ n) M) x := by
  apply (isSMulRegular_on_quot_iff_smul_mem_implies_mem _ _).mpr
  intro a ha
  obtain ⟨b, _, hb⟩ := ha
  have h : x ^ 1 • a = f ^ n • b := by simpa only [pow_one] using hb.symm
  obtain ⟨c, hc, _⟩ := exists_common_value_of_regularPair hf hx 1 n h
  exact ⟨c, Submodule.mem_top, hc.symm⟩

private def quotSMulTop_swap {M : Type*} [AddCommGroup M] [Module R M] (a b : R) :
    QuotSMulTop a (QuotSMulTop b M) ≃ₗ[R] QuotSMulTop b (QuotSMulTop a M) := by
  let e (N : Submodule R M) (c : R) :
      QuotSMulTop c (M ⧸ N) ≃ₗ[R] M ⧸ (N ⊔ c • (⊤ : Submodule R M)) :=
    Submodule.quotEquivOfEq _ _ (by rw [Submodule.map_pointwise_smul, Submodule.map_top, Submodule.range_mkQ]) ≪≫ₗ
      Submodule.quotientQuotientEquivQuotientSup N (c • ⊤)
  exact e (b • ⊤) a ≪≫ₗ Submodule.quotEquivOfEq _ _ (sup_comm _ _) ≪≫ₗ (e (a • ⊤) b).symm

private def quotSMulTop_scalarPowEquiv (a : R) (n : ℕ) :
    QuotSMulTop (a ^ n) C ≃ₗ[R] C ⧸ (Ideal.span {algebraMap R C a}) ^ n := by
  let I := Ideal.span {algebraMap R C a}
  change QuotSMulTop (a ^ n) C ≃ₗ[R] C ⧸ ((I ^ n : Ideal C).restrictScalars R)
  apply Submodule.quotEquivOfEq
  ext c
  rw [Submodule.mem_smul_pointwise_iff_exists]
  change (∃ d : C, d ∈ (⊤ : Submodule R C) ∧ (a ^ n) • d = c) ↔ c ∈ I ^ n
  simp only [I, Ideal.span_singleton_pow, Ideal.mem_span_singleton, Submodule.mem_top, true_and,
    Algebra.smul_def, map_pow, dvd_def]
  exact exists_congr fun _ => eq_comm

private def quotSMulTop_congr {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    (a : R) (e : M ≃ₗ[R] N) : QuotSMulTop a M ≃ₗ[R] QuotSMulTop a N := by
  have h₁ : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id := LinearMap.ext e.apply_symm_apply
  have h₂ : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id := LinearMap.ext e.symm_apply_apply
  exact LinearEquiv.ofLinear (QuotSMulTop.map a e.toLinearMap) (QuotSMulTop.map a e.symm.toLinearMap)
    (by rw [← QuotSMulTop.map_comp, h₁, QuotSMulTop.map_id])
    (by rw [← QuotSMulTop.map_comp, h₂, QuotSMulTop.map_id])

set_option maxHeartbeats 1300000 in
/-- For a finite étale target, a regular triple on the base supplies the
regular pairs on the thickenings required by the adic lifting theorem. -/
theorem exists_algHom_lift_of_regularTriple_isAdicComplete
    [IsLocalRing R] [IsNoetherianRing R] [Module.Finite R C] [Algebra.Etale R C]
    {a x y : R} (ha : IsRegular R [a, x, y])
    [IsAdicComplete (Ideal.span {algebraMap R C a}) C]
    [Algebra.FormallyEtale R (Localization.Away (algebraMap R B x))]
    [Algebra.FormallyEtale R (Localization.Away (algebraMap R B y))]
    [Algebra.FormallyUnramified R (Localization.Away (algebraMap R B (x * y)))]
    (f₀ : B →ₐ[R] C ⧸ Ideal.span {algebraMap R C a}) :
    ∃ f : B →ₐ[R] C, (Ideal.Quotient.mkₐ R (Ideal.span {algebraMap R C a})).comp f = f₀ := by
  let I := Ideal.span {algebraMap R C a}
  letI : Module.Flat R C := etale_flat_of_isNoetherianRing
  have hFlat {rs : List R} (hr : IsRegular R rs) : IsWeaklyRegular C rs :=
    ((TensorProduct.lid R C).isWeaklyRegular_congr rs).mp hr.toIsWeaklyRegular.isWeaklyRegular_rTensor
  obtain ⟨haC, hxy⟩ := (isWeaklyRegular_cons_iff C a [x, y]).mp (hFlat ha)
  obtain ⟨hxC, _⟩ := (isWeaklyRegular_cons_iff _ x [y]).mp hxy
  have hayx := hFlat (IsLocalRing.isRegular_of_perm ha (List.Perm.cons a (List.Perm.swap y x [])))
  obtain ⟨_, hyx⟩ := (isWeaklyRegular_cons_iff C a [y, x]).mp hayx
  obtain ⟨hyC, _⟩ := (isWeaklyRegular_cons_iff _ y [x]).mp hyx
  have hxay := hFlat (IsLocalRing.isRegular_of_perm ha (List.Perm.swap x a [y]))
  obtain ⟨_, hay⟩ := (isWeaklyRegular_cons_iff C x [a, y]).mp hxay
  obtain ⟨haQuot, hyQuot⟩ := (isWeaklyRegular_cons_iff _ a [y]).mp hay
  have hyDouble := (isWeaklyRegular_singleton_iff _ y).mp hyQuot
  have hxN (n : ℕ) : IsSMulRegular (C ⧸ I ^ n) x :=
    ((quotSMulTop_scalarPowEquiv (C := C) a n).isSMulRegular_congr x).mp (regular_on_quotSMulTop_pow haC hxC n)
  have hyN (n : ℕ) : IsSMulRegular (C ⧸ I ^ n) y :=
    ((quotSMulTop_scalarPowEquiv (C := C) a n).isSMulRegular_congr y).mp (regular_on_quotSMulTop_pow haC hyC n)
  have hxyN (n : ℕ) : IsSMulRegular (QuotSMulTop x (C ⧸ I ^ n)) y := by
    let e := (quotSMulTop_swap (M := C) (a ^ n) x) ≪≫ₗ
      quotSMulTop_congr x (quotSMulTop_scalarPowEquiv (C := C) a n)
    exact (e.isSMulRegular_congr y).mp (regular_on_quotSMulTop_pow haQuot hyDouble n)
  have hx₀ : IsSMulRegular (C ⧸ I) x :=
    ((Ideal.quotientEquivAlgOfEq R (pow_one I)).toLinearEquiv.isSMulRegular_congr x).mp (hxN 1)
  exact exists_algHom_lift_of_regularPair_isAdicComplete I hxN hyN hxyN hx₀ f₀

/-- A lift across a regular hypersurface exists in every finite étale
target over a complete noetherian local ring. -/
theorem exists_algHom_lift_of_regularTriple_completeLocal
    [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [Module.Finite R C] [Algebra.Etale R C]
    {a x y : R} (ha : IsRegular R [a, x, y]) (ham : a ∈ IsLocalRing.maximalIdeal R)
    [Algebra.FormallyEtale R (Localization.Away (algebraMap R B x))]
    [Algebra.FormallyEtale R (Localization.Away (algebraMap R B y))]
    [Algebra.FormallyUnramified R (Localization.Away (algebraMap R B (x * y)))]
    (f₀ : B →ₐ[R] C ⧸ Ideal.span {algebraMap R C a}) :
    ∃ f : B →ₐ[R] C, (Ideal.Quotient.mkₐ R (Ideal.span {algebraMap R C a})).comp f = f₀ := by
  letI : IsAdicComplete (Ideal.span {algebraMap R C a}) C := isAdicComplete_principalImage_of_finite ham
  exact exists_algHom_lift_of_regularTriple_isAdicComplete ha f₀

end

end EValuesFactorization
