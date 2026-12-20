import RenewableSelfRevision.SupplyAudit.Passage

noncomputable section
namespace RenewableSelfRevision.Supply.Inlet
open Matrix Sparse Finset Filter Topology Set
open scoped Classical
variable {S : Type} [Fintype S] [DecidableEq S] {K : Matrix S S ℝ} {ν : S → ℝ}
  {b u q v s : ℝ} {M : ℕ}

variable (nn : NN K) (hb : 0 < b) (hu : u ∈ Ioo (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1)
include nn hb hu hq

theorem crossing (hm : 0 < M) {i j : S} (e : reach K i j) :
    reach (kernel K b u q M) (Fin.last M,i) (Fin.last M,j) := by
  induction e with
  | refl => exact .refl
  | tail _ h ih =>
    refine ih.tail ?_
    have r := power nn hb hu hq (Fin.last M) hm h true
    simpa [Fin.last, Nat.sub_add_cancel hm] using r

theorem connected (hm : 0 < M) (ir : ∀ i j, reach K i j) (live : ∃ i j, edge K i j)
    (x y : Bin M × S) : reach (kernel K b u q M) x y := by
  obtain ⟨h,i⟩ := x
  have hc : reach (kernel K b u q M) (h,i) (Fin.last M,i) :=
    pos_reach (kernel_nn nn hb hu hq M) M
      ((pow_pos (mul_pos (mul_pos (sub_pos.mpr hu.2) hq.1) hb) M).trans_le (full nn hb hu hq _ _))
  have hp (j : S) : ∃ p, edge K p j := by
    obtain ⟨a,c,e⟩ := live
    rcases (ir c j).cases_tail with rfl|⟨k,_,ek⟩
    · exact ⟨a,e⟩
    exact ⟨k,ek⟩
  have done (n : ℕ) (g : Bin M) (j : S) (hg : g.val+n = M) :
      reach (kernel K b u q M) (Fin.last M,i) (g,j) := by
    induction n generalizing g j with
    | zero =>
      have : g = Fin.last M := Fin.ext hg
      rw [this]
      exact crossing nn hb hu hq hm (ir _ _)
    | succ n ih =>
      let k : Bin M := ⟨g.val+1,by omega⟩
      obtain ⟨p,e⟩ := hp j
      refine (ih k p (by simp only [k]; omega)).tail ?_
      simpa [k,min_eq_right (Nat.le_of_lt_succ g.isLt)] using
        power nn hb hu hq k (Nat.succ_pos _) e false
  exact hc.trans (done (M-y.1.val) y.1 y.2 (by omega))

theorem primitive (hm : 0 < M) (ir : ∀ i j, reach K i j) (live : ∃ i j, edge K i j) :
    Primitive (kernel K b u q M) := by
  have km := kernel_nn nn hb hu hq M
  have h (x y : Bin M × S) : ∀ᶠ n : ℕ in atTop, 0 < (kernel K b u q M ^ n) x y := by
    obtain ⟨n,hn⟩ := reach_pos km (connected nn hb hu hq hm ir live x y)
    have hloop : 0 < kernel K b u q M y y := by
      obtain ⟨g,i⟩ := y
      have hh := blind nn hb hu hq g i false
      have hl := (mul_pos (mul_pos (sub_pos.mpr hu.2) (sub_pos.mpr hq.2)) hb).trans_le hh
      simpa [min_eq_right (Nat.le_of_lt_succ g.isLt)] using hl
    filter_upwards [eventually_ge_atTop n] with m hm'
    induction m,hm' using Nat.le_induction with
    | base => exact hn
    | succ m _ ih => exact power_join km ih (by simpa using hloop)
  have he : ∀ᶠ n : ℕ in atTop, ∀ x y, 0 < (kernel K b u q M ^ n) x y :=
    eventually_all.mpr fun x => eventually_all.mpr (h x)
  exact ((eventually_gt_atTop 0).and he).exists

end RenewableSelfRevision.Supply.Inlet
