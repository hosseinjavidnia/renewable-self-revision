import RenewableSelfRevision.Coefficient.Projected

/-!
# Canonical forced and free coordinates

A resource is forced precisely if some nonnegative combination of resources,
vanishing on every zero-mark displacement, gives it positive coefficient.
Restriction and extension of the coefficients identify this definition with
the two clauses of the support split. There is no nonemptiness hypothesis.
-/

namespace RenewableSelfRevision.Coefficient

variable {ι E κ I F V : Type*}

noncomputable def coordinateWeight [Fintype I] (p : I → ℝ) : (I → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ i, p i * x i
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.mul_sum, mul_left_comm]

theorem coordinateWeight_unit [Fintype I] [DecidableEq I] (p : I → ℝ) (i : I) :
    coordinateWeight p (unitCoord i) = p i := by
  simp [coordinateWeight, unitCoord, Pi.single_apply]

theorem sum_unit_eval [Fintype I] [DecidableEq I]
    (a : (I → ℝ) →ₗ[ℝ] ℝ) (x : I → ℝ) :
    (∑ i, a (unitCoord i) * x i) = a x := by
  have hh : x = ∑ i, x i • unitCoord i := by
    convert (Finset.univ_sum_single x).symm using 1
    refine Finset.sum_congr rfl fun i _ => ?_
    ext j
    simp [unitCoord, Pi.single_apply, mul_ite]
  conv_rhs => rw [hh]
  simp [map_sum, mul_comm]

variable [Fintype κ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (ℓ : κ → E →L[ℝ] ℝ) (L : (ι → ℝ) →L[ℝ] E) (H : E →L[ℝ] V)

def supported (i : κ) : Prop :=
  ∃ p : κ → ℝ, (∀ j, 0 ≤ p j) ∧ (∀ v, H (L v) = 0 →
    (∑ j, p j * ℓ j (L v)) = 0) ∧ 0 < p i

def partition [DecidablePred (supported ℓ L H)] :
    {i // supported ℓ L H i} ⊕ {i // ¬supported ℓ L H i} ≃ κ :=
  Equiv.sumCompl (supported ℓ L H)

variable [Fintype I] [Fintype F] [DecidableEq I] [DecidableEq F]

theorem support_split_of_equiv (e : I ⊕ F ≃ κ)
    (hi : ∀ i, supported ℓ L H (e (.inl i)))
    (hf : ∀ j, ¬supported ℓ L H (e (.inr j))) :
    driverSplit (ℓ ∘ e) L H := by
  constructor
  · intro i
    obtain ⟨p,hp,hz,hpos⟩ := hi i
    refine ⟨coordinateWeight (fun k => p (e (.inl k))),
      coordinateWeight (fun k => p (e (.inr k))), ⟨?_,?_,?_⟩,?_⟩
    · intro k
      rw [coordinateWeight_unit]
      exact hp _
    · intro k
      rw [coordinateWeight_unit]
      exact hp _
    · intro v hv
      have hh := hz v hv
      rw [← Equiv.sum_comp e, Fintype.sum_sum_type] at hh
      exact hh
    · rw [coordinateWeight_unit]
      exact hpos
  · intro a b hab j
    by_contra hn
    let p : κ → ℝ := fun k => Sum.elim (fun i => a (unitCoord i))
      (fun j => b (unitCoord j)) (e.symm k)
    apply hf j
    refine ⟨p,fun k => ?_,fun v hv => ?_,?_⟩
    · obtain ⟨i,rfl⟩ := e.surjective k
      cases i with
      | inl i => simpa [p] using hab.1 i
      | inr j => simpa [p] using hab.2.1 j
    · rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
      simp only [p, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr,
        sum_unit_eval a (fun i => ℓ (e (.inl i)) (L v)),
        sum_unit_eval b (fun j => ℓ (e (.inr j)) (L v))]
      exact hab.2.2 v hv
    · simpa [p] using lt_of_le_of_ne (hab.2.1 j) (Ne.symm hn)

theorem partition_split [DecidableEq κ] [DecidablePred (supported ℓ L H)] :
    driverSplit (ℓ ∘ partition ℓ L H) L H :=
  support_split_of_equiv ℓ L H _ (fun i => by simpa [partition] using i.property)
    (fun j => by simpa [partition] using j.property)

end RenewableSelfRevision.Coefficient

