import RenewableSelfRevision.Tenure.Average

noncomputable section
namespace RenewableSelfRevision.Tenure.Feeder
open Matrix Sparse Finset Filter Topology
open scoped Classical
variable {S : Type*} [Fintype S] (F : Feeder S) {i j : S} {h : S → ℝ}

def terminal (i : S) := ∀ j, reach F.P i j → reach F.P j i

theorem reached (i : S) : ∃ j, reach F.P i j ∧ F.terminal j := by
  let R : Finset S := univ.filter (reach F.P i)
  have he (j : S) : j ∈ R ↔ reach F.P i j := by simp [R]
  obtain ⟨j,hj,hmin⟩ := exists_min_image R (height F.P) ⟨i,(he i).mpr .refl⟩
  have hr := (he j).mp hj
  refine ⟨j,hr,fun k hk => ?_⟩
  by_contra hn
  have hh := height_lt hk (fun ha => hn ha.2)
  exact hh.not_ge (hmin k ((he _).mpr (hr.trans hk)))

theorem propagate {x : ℝ} (hi : h i = x) (hi' : (F.P *ᵥ h) i = h i)
    (hu : ∀ k, edge F.P i k → h k ≤ x) (he : edge F.P i j) :
    h j = x := by
  have ht : ∑ k, F.P i k = 1 := by
    simpa [mulVec,dotProduct] using congrFun F.total i
  apply (hu _ he).eq_of_not_lt
  intro hc
  have hh : (F.P *ᵥ h) i < ∑ k, F.P i k*x := by
    refine sum_lt_sum (fun k _ => ?_) ⟨j,mem_univ _,mul_lt_mul_of_pos_left hc he⟩
    rcases (F.nn i k).eq_or_lt with hz|hh
    · simp [←hz]
    exact mul_le_mul_of_nonneg_left (hu k hh) hh.le
  rw [←sum_mul,ht,one_mul,hi',hi] at hh
  exact lt_irrefl _ hh

theorem same_class (hh : F.P *ᵥ h = h) (ht : F.terminal i) (hj : reach F.P i j) :
    h j = h i := by
  let R : Finset S := univ.filter (reach F.P i)
  have he (j : S) : j ∈ R ↔ reach F.P i j := by simp [R]
  obtain ⟨k,hk,hmax⟩ := exists_max_image R h ⟨i,(he i).mpr .refl⟩
  have hr := (he k).mp hk
  have ha (l : S) (hl : reach F.P k l) : h l = h k := by
    induction hl with
    | refl => rfl
    | @tail a b hy hx ih =>
      exact F.propagate ih (congrFun hh a)
        (fun m hm => hmax m ((he _).mpr ((hr.trans hy).tail hm))) hx
  exact (ha _ ((ht k hr).trans hj)).trans (ha i (ht k hr)).symm

theorem max_principle (hh : ∀ i, ¬F.terminal i → (F.P *ᵥ h) i = h i)
    (ht : ∀ i, F.terminal i → h i = 0) : h ≤ 0 := by
  intro i
  letI : Nonempty S := ⟨i⟩
  obtain ⟨k,hk⟩ := Finite.exists_max h
  by_contra! hi
  have hp : 0 < h k := hi.trans_le (hk i)
  obtain ⟨j,hj,hj'⟩ := F.reached k
  have ha (l : S) (hl : reach F.P k l) : h l = h k := by
    induction hl with
    | refl => rfl
    | @tail a b hy hx ih =>
      have hn : ¬F.terminal a := fun h => hp.ne ((ht a h).symm.trans ih)
      exact F.propagate ih (hh a hn) (fun m _ => hk m) hx
  exact hp.ne ((ht j hj').symm.trans (ha j hj))

theorem unique {v : S → ℝ}
    (hh : ∀ i, ¬F.terminal i → (F.P *ᵥ h) i = h i)
    (hv : ∀ i, ¬F.terminal i → (F.P *ᵥ v) i = v i)
    (ht : ∀ i, F.terminal i → h i = v i) : h = v := by
  apply le_antisymm
  · apply sub_nonpos.mp
    exact F.max_principle (fun i hi => by rw [mulVec_sub,Pi.sub_apply,hh i hi,hv i hi]; rfl)
      (fun i hi => by rw [Pi.sub_apply,ht i hi,sub_self])
  apply sub_nonpos.mp
  exact F.max_principle (fun i hi => by rw [mulVec_sub,Pi.sub_apply,hh i hi,hv i hi]; rfl)
    (fun i hi => by rw [Pi.sub_apply,ht i hi,sub_self])

end RenewableSelfRevision.Tenure.Feeder
