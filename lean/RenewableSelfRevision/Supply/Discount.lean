import RenewableSelfRevision.Supply.Slots

noncomputable section
namespace RenewableSelfRevision.Supply
open Finset Matrix Relation Sparse Set
open scoped Classical
variable {S : Type*} [Fintype S] {K J : Matrix S S ℝ} {ν : S → ℝ} {z : ℝ}

def reduced (K J : Matrix S S ℝ) (z : ℝ) := K - z • J

omit [Fintype S] in
theorem reduced_nn (hn : NN J) (hs : NN (K-J)) (hz : z ≤ 1) : NN (reduced K J z) :=
  fun i j => sub_nonneg.mpr ((mul_le_of_le_one_left (hn i j) hz).trans (sub_nonneg.mp (hs i j)))

omit [Fintype S] in
theorem reduced_le (hn : NN J) (hz : 0 ≤ z) (i j : S) : reduced K J z i j ≤ K i j :=
  sub_le_self _ (mul_nonneg hz (hn i j))

omit [Fintype S] in
theorem reduced_reach (hn : NN J) (hz : 0 ≤ z) {i j : S}
    (h : reach (reduced K J z) i j) : reach K i j :=
  ReflTransGen.mono (fun a b h => lt_of_lt_of_le h (reduced_le hn hz a b)) h

theorem block_rho (nn : NN K) (i : S) :
    rho (block K (component K i)) = root K i := by
  letI : Nonempty (component K i) := ⟨⟨i,self_mem K i⟩⟩
  have hn : NN (block K (component K i)) := fun _ _ => nn _ _
  obtain ⟨v,_,hv,_,he,_⟩ := irreducible_vectors hn (Sparse.irreducible K i)
  exact eigen hn hv ENNReal.toReal_nonneg he

theorem strict_discount (nn : NN K) (hn : NN J) (hs : NN (K-J)) (hz : z ∈ Ioc (0:ℝ) 1)
    (hp : 0 < peak K ν) (hm : ∀ i, ((K-J) *ᵥ 1) i < peak K ν) :
    peak (reduced K J z) ν < peak K ν := by
  let W := reduced K J z
  have hw : NN W := reduced_nn hn hs hz.2
  by_contra! h
  obtain ⟨o,⟨a,ha,hh⟩,he⟩ := peak_pos (hp.trans_le h)
  let T := component W o
  let B := block W T
  haveI : Nonempty T := ⟨⟨o,self_mem _ _⟩⟩
  have hB : NN B := fun _ _ => hw _ _
  have hR : ∀ i j, reach B i j := Sparse.irreducible W o
  have he' : peak K ν ≤ rho B := h.trans_eq (he.symm.trans (block_rho hw o).symm)
  obtain ⟨v,_,hv,_,hK,_⟩ := vectors nn
  have hu (i : T) : i.val ∈ component K o :=
    ⟨reduced_reach hn hz.1.le i.property.1,reduced_reach hn hz.1.le i.property.2⟩
  have hl := root_le (K:=K) (u:=ν) (i:=o) ⟨a,ha,reduced_reach hn hz.1.le hh⟩
  have hd (i : T) (j : S) :
      (if j ∈ T then W i.val j*v j else 0) ≤
      if j ∈ component K i.val then K i.val j*v j else 0 := by
    split
    next hj =>
      rw [if_pos (member_trans (member_symm (hu i)) (hu ⟨j,hj⟩))]
      exact mul_le_mul_of_nonneg_right (reduced_le hn hz.1.le _ _) (hv j).le
    split
    · exact mul_nonneg (nn _ _) (hv _).le
    · exact le_rfl
  have hc (i : T) : rowSum K (component K i.val) v i.val ≤ peak K ν * v i.val := by
    rw [hK,root_eq (hu i)]
    exact mul_le_mul_of_nonneg_right hl (hv _).le
  have hh' (i : T) : (B *ᵥ fun j : T => v j.val) i =
      ∑ j, if j ∈ T then W i.val j*v j else 0 := by rw [sum_over]; rfl
  by_cases hm' : ∃ i j : T, 0 < J i.val j.val
  · obtain ⟨i,j,hj⟩ := hm'
    apply he'.not_gt (strict_super hB hR (v:=fun i => v i.val) (fun _ => hv _)
      (fun a => by rw [hh']; exact (sum_le_sum fun b _ => hd a b).trans (hc a)) ?_)
    refine ⟨i,?_⟩
    rw [hh']
    refine lt_of_lt_of_le (sum_lt_sum (fun b _ => hd i b) ⟨j.val,mem_univ _,?_⟩) (hc i)
    rw [if_pos j.property,if_pos (member_trans (member_symm (hu i)) (hu j))]
    exact mul_lt_mul_of_pos_right (sub_lt_self _ (mul_pos hz.1 hj)) (hv _)
  push Not at hm'
  have hu' (i : T) : (B *ᵥ 1) i < peak K ν := by
    refine lt_of_le_of_lt ?_ (hm i.val)
    change (∑ j : T, W i.val j.val * (1:ℝ)) ≤ _
    rw [←sum_over T (fun j => W i.val j * 1)]
    refine sum_le_sum (s:=univ) fun j _ => ?_
    split
    next hj =>
      have hz' := le_antisymm (hm' i ⟨j,hj⟩) (hn i.val j)
      simp [W,reduced,hz']
    exact mul_nonneg (hs _ _) one_pos.le
  exact he'.not_gt (strict_ceiling hB hR (fun i => (hu' i).le) ⟨⟨o,self_mem _ _⟩,hu' _⟩)

end RenewableSelfRevision.Supply
