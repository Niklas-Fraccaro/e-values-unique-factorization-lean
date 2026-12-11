import EValuesFactorization.GeometricIntegrality

/-! Specializing unit identities over an algebraically closed coefficient field. -/

namespace EValuesFactorization

open scoped TensorProduct

set_option maxHeartbeats 1300000 in
/-- An endomorphism fixing every unit continues to fix every unit after
extending the coefficients to a domain over an algebraically closed field. -/
theorem tensorEndomorphism_fixes_units
    {k A C : Type} [Field k] [IsAlgClosed k] [CommRing A] [IsDomain A] [Algebra k A]
    [CommRing C] [Algebra k C] (e : C →ₐ[k] C)
    (hFixed : ∀ v : Cˣ, e (v : C) = v) (u : (A ⊗[k] C)ˣ) :
    Algebra.TensorProduct.map (AlgHom.id k A) e (u : A ⊗[k] C) = u := by
  classical
  let x := (u : A ⊗[k] C)
  let y := (↑(u⁻¹) : A ⊗[k] C)
  obtain ⟨S, hS, hcover⟩ := tensorProduct_exists_finiteType_left (k := k) (s := {x, y}) (by simp)
  letI : Algebra.FiniteType k S := hS
  let j := Algebra.TensorProduct.map S.val (AlgHom.id k C)
  obtain ⟨x₀, hx⟩ : ∃ w, j w = x := hcover (Set.mem_insert x {y})
  obtain ⟨y₀, hy⟩ : ∃ w, j w = y := hcover (Set.mem_insert_of_mem x (Set.mem_singleton y))
  have hj : Function.Injective j := by
    change Function.Injective j.toLinearMap
    have h : j.toLinearMap = TensorProduct.map S.val.toLinearMap (LinearMap.id : C →ₗ[k] C) :=
      TensorProduct.ext' fun _ _ => rfl
    rw [h]
    exact TensorProduct.map_injective_of_flat_flat _ _ Subtype.val_injective Function.injective_id
  have hUnits : IsUnit x₀ := isUnit_of_mul_eq_one x₀ y₀ (hj (by
    rw [map_mul, hx, hy, map_one]
    exact u.mul_inv))
  let d := Algebra.TensorProduct.map (AlgHom.id k S) e x₀ - x₀
  have hSpec (φ : S →ₐ[k] k) : Algebra.TensorProduct.map φ (AlgHom.id k C) d = 0 := by
    let g := Algebra.TensorProduct.map φ (AlgHom.id k C)
    let l := Algebra.TensorProduct.lid k C
    let ψ := l.toAlgHom.comp g
    have hψ : ψ.comp (Algebra.TensorProduct.map (AlgHom.id k S) e) = e.comp ψ := by
      apply Algebra.TensorProduct.ext'
      intro s c
      change φ s • e c = e (φ s • c)
      exact (map_smul e _ _).symm
    have hU : IsUnit (ψ x₀) := hUnits.map ψ
    have heU : e (ψ x₀) = ψ x₀ := by
      rw [← hU.unit_spec]
      exact hFixed hU.unit
    apply l.injective
    change ψ d = l 0
    unfold d
    rw [map_zero, map_sub, show ψ (Algebra.TensorProduct.map (AlgHom.id k S) e x₀) =
      e (ψ x₀) from AlgHom.congr_fun hψ x₀, heU, sub_self]
  let b := Basis.ofVectorSpace k C
  have hd : d = 0 := by
    apply (b.baseChange S).repr.injective
    rw [map_zero]
    ext i
    by_contra hn
    have hn' : (b.baseChange S).repr d i ≠ 0 := by simpa using hn
    obtain ⟨φ, hφ⟩ := exists_algHom_ne_zero_of_finiteType (k := k) (A := S) hn'
    apply hφ
    rw [← tensorProduct_baseChange_repr_map b φ d i, hSpec, map_zero, Finsupp.zero_apply]
  have he : Algebra.TensorProduct.map (AlgHom.id k S) e x₀ = x₀ := sub_eq_zero.mp hd
  have hMap : (Algebra.TensorProduct.map (AlgHom.id k A) e).comp j =
      j.comp (Algebra.TensorProduct.map (AlgHom.id k S) e) :=
    Algebra.TensorProduct.ext' fun _ _ => rfl
  change Algebra.TensorProduct.map (AlgHom.id k A) e x = x
  rw [← hx, show Algebra.TensorProduct.map (AlgHom.id k A) e (j x₀) =
    j (Algebra.TensorProduct.map (AlgHom.id k S) e x₀) from AlgHom.congr_fun hMap x₀, he]

/-- Constant units stay constant after every domain-valued extension of an
algebraically closed field. The augmentation is used to recover the scalar. -/
theorem constantUnits_tensor_of_constantUnits
    {k A C : Type} [Field k] [IsAlgClosed k] [CommRing A] [IsDomain A] [Algebra k A]
    [CommRing C] [Algebra k C] (ε : C →ₐ[k] k)
    (hUnits : ∀ u : Cˣ, ∃ c : k, algebraMap k C c = (u : C)) (u : (A ⊗[k] C)ˣ) :
    ∃ a : A, algebraMap A (A ⊗[k] C) a = (u : A ⊗[k] C) := by
  let p := (Algebra.ofId k C).comp ε
  have hp (v : Cˣ) : p (v : C) = v := by
    obtain ⟨c, hc⟩ := hUnits v
    rw [← hc, p.commutes]
  have h := tensorEndomorphism_fixes_units (A := A) p hp u
  let r : A ⊗[k] C →ₐ[k] A := ((Algebra.TensorProduct.rid k A A).restrictScalars k).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id k A) ε)
  let j : A →ₐ[k] A ⊗[k] C := Algebra.TensorProduct.includeLeft
  have hMap : j.comp r = Algebra.TensorProduct.map (AlgHom.id k A) p := by
    apply Algebra.TensorProduct.ext'
    intro a c
    change (ε c • a) ⊗ₜ[k] (1 : C) = a ⊗ₜ[k] algebraMap k C (ε c)
    rw [TensorProduct.smul_tmul, Algebra.algebraMap_eq_smul_one]
  exact ⟨r (u : A ⊗[k] C), (AlgHom.congr_fun hMap (u : A ⊗[k] C)).trans h⟩

/-- If the units of a tensor model come from the left factor, the units of the
augmented right factor already come from the original field. -/
theorem constantUnits_of_tensorModel
    {k B C E : Type} [Field k] [CommRing B] [Nontrivial B] [Algebra k B]
    [CommRing C] [Algebra k C] [CommRing E] [Algebra B E]
    (e : B ⊗[k] C ≃ₐ[B] E) (ε : C →ₐ[k] k)
    (hUnits : ∀ u : Eˣ, ∃ b : B, algebraMap B E b = (u : E))
    (u : Cˣ) : ∃ c : k, algebraMap k C c = (u : C) := by
  let j : C →ₐ[k] B ⊗[k] C := Algebra.TensorProduct.includeRight
  let v : Eˣ := Units.map e.toMonoidHom (Units.map j.toMonoidHom u)
  obtain ⟨b, hb⟩ := hUnits v
  have h : algebraMap B (B ⊗[k] C) b = (1 : B) ⊗ₜ[k] (u : C) :=
    e.injective ((e.commutes b).trans hb)
  let r : B ⊗[k] C →ₐ[B] B := (Algebra.TensorProduct.rid k B B).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id B B) ε)
  have hb' : b = algebraMap k B (ε (u : C)) := by
    have h' := congrArg r h
    rw [r.commutes] at h'
    change b = ε (u : C) • (1 : B) at h'
    exact h'.trans (Algebra.algebraMap_eq_smul_one _).symm
  refine ⟨ε (u : C), ?_⟩
  apply Algebra.TensorProduct.includeRight_injective (A := B) (algebraMap k B).injective
  change (1 : B) ⊗ₜ[k] algebraMap k C (ε (u : C)) = (1 : B) ⊗ₜ[k] (u : C)
  rw [← h, hb', ← IsScalarTower.algebraMap_apply k B (B ⊗[k] C)]
  exact (Algebra.TensorProduct.algebraMap_apply' _).symm

end EValuesFactorization
