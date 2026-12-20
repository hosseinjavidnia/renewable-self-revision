import RenewableSelfRevision.Supply.Bin

noncomputable section
namespace RenewableSelfRevision.Supply
open Finset Matrix Relation Sparse Set
open scoped Classical
variable {b u q v : ℝ} {M : ℕ}

theorem turn_pos (hb : 0 < b) (hu : u ∈ Ioo (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1)
    (hv : 0 < v) (i : ℕ) (a : Flag) : 0 < turn b u q v i a := by
  have hp (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) (f : Bool) : 0 < coin r f := by
    unfold coin
    split
    · exact hr.1
    · exact sub_pos.mpr hr.2
  exact mul_pos (mul_pos (hp u hu a.1) (hp q hq a.2)) (mul_pos (pow_pos hb _) (pow_pos hv _))

theorem stock_nn (hb : 0 < b) (hu : u ∈ Ioo (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1)
    (hv : 0 < v) (M : ℕ) : NN (stock b u q v M) := by
  intro i j
  rw [stock,of_apply]
  apply sum_nonneg
  intro a _
  split
  · exact (turn_pos hb hu hq hv _ _).le
  · exact le_rfl

theorem stock_reach (hb : 0 < b) (hu : u ∈ Ioo (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1)
    (hv : 0 < v) (i j : Bin M) : reach (stock b u q v M) i j := by
  have step (i : Bin M) (a : Flag) : 0 < stock b u q v M i (deliver M i a) := by
    rw [stock,of_apply]
    apply sum_pos'
    · intro f _
      split
      · exact (turn_pos hb hu hq hv _ _).le
      · exact le_rfl
    · exact ⟨a,mem_univ _,by rw [if_pos rfl]; exact turn_pos hb hu hq hv _ _⟩
  have h (n : ℕ) (hn : n ≤ M) :
      reach (stock b u q v M) 0 ⟨n,by omega⟩ ∧ reach (stock b u q v M) ⟨n,by omega⟩ 0 := by
    induction n with
    | zero => exact ⟨.refl,.refl⟩
    | succ n ih =>
      have h1 := step ⟨n,by omega⟩ (false,true)
      have h2 := step ⟨n+1,by omega⟩ (true,false)
      rw [show deliver M ⟨n,by omega⟩ (false,true) = ⟨n+1,by omega⟩ by
        ext; simp [deliver,after,refill,take,offer,hn]] at h1
      rw [show deliver M ⟨n+1,by omega⟩ (true,false) = ⟨n,by omega⟩ by
        ext; simp [deliver,after,refill,take,offer]; omega] at h2
      exact ⟨(ih (by omega)).1.tail h1,(ih (by omega)).2.head h2⟩
  exact (h i.val (by omega)).2.trans (h j.val (by omega)).1

theorem scalar_power (hb : 0 < b) (hu : u ∈ Ioo (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1)
    (hv : 0 < v) (M : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ h ≤ M, ∀ n : ℕ,
      c * rho (stock b u q v M)^n ≤ scalar b u q v M h n ∧
      scalar b u q v M h n ≤ C * rho (stock b u q v M)^n := by
  obtain ⟨c,C,hc,hC,h⟩ := irreducible_power (stock_nn hb hu hq hv M) (stock_reach hb hu hq hv)
  refine ⟨c,C,hc,hC,fun i hi n => ?_⟩
  simpa only [←stock_eq] using h ⟨i,by omega⟩ n

theorem stock_rows (b u q v : ℝ) (M : ℕ) (i : Bin M) :
    (stock b u q v M *ᵥ 1) i = if i.val = 0 then b else ideal b u v := by
  rw [stock_mul,Fintype.sum_prod_type]
  by_cases h : i.val = 0
  · simp [turn,flag,coin,take,offer,h]
    ring
  · have hh : min i.val 1 = 1 := min_eq_right (by omega)
    simp [turn,flag,coin,take,offer,h,hh,ideal]
    ring

theorem stock_gap (hb : 0 < b) (hu : u ∈ Ioo (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1)
    (hv : b < v) (hM : 0 < M) :
    b < rho (stock b u q v M) ∧ rho (stock b u q v M) < ideal b u v := by
  have nn := stock_nn hb hu hq (hb.trans hv) M
  have hh := stock_reach (M:=M) hb hu hq (hb.trans hv)
  have he : b < ideal b u v := profitable hu.1 hv
  constructor
  · apply strict_rows nn hh
    · intro i
      rw [stock_rows]
      split
      · exact le_rfl
      · exact he.le
    · exact ⟨⟨1,by omega⟩,by simpa only [stock_rows,if_neg (by decide : (1:ℕ) ≠ 0)] using he⟩
  · apply strict_ceiling nn hh
    · intro i
      rw [stock_rows]
      split
      · exact he.le
      · exact le_rfl
    · exact ⟨0,by simpa only [stock_rows,Fin.val_zero,if_pos rfl] using he⟩

end RenewableSelfRevision.Supply
