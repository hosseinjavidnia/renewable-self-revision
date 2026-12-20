import RenewableSelfRevision.Supply.Simplex

/-! Compact entropy hypograph with downward free disposal. Separating a point
strictly above the feasible maximum requires no strictly positive slack. -/
noncomputable section
namespace RenewableSelfRevision.Supply
open Finset Real Entry Entry.Graph
open scoped Classical
variable {S E J : Type*} [Fintype S] [Fintype E] {G : Graph S E} {D : Set E}
  {g : E → J → ℝ} {a : ℝ} {x : E → ℝ}

theorem supporting (hx : x ∈ feasible g D) (hc : ∀ y ∈ feasible g D, G.entropy y < a) :
    ∃ L : ((J → ℝ) × ℝ) →L[ℝ] ℝ, (∀ z, 0 ≤ z → 0 ≤ L z) ∧ 0 < L (0,1) ∧
      ∀ y ∈ face D, L (mean g y,G.entropy y) < a * L (0,1) := by
  have hn : (0,a) ∉ down g G D := by
    rintro ⟨y,hy,h⟩
    exact (hc y ⟨hy,h.1⟩).not_ge h.2
  obtain ⟨L,u,hl,hu⟩ := geometric_hahn_banach_closed_point
    (down_convex g G D) (down_closed g G D) hn
  have he (r : ℝ) : L (0,r) = r * L (0,1) := by
    change _ = r • L (0,1)
    rw [← map_smul]
    simp
  rw [he] at hu
  have h0 : (0,G.entropy x) ∈ down g G D := ⟨x,hx.1,hx.2,le_rfl⟩
  have h := hl _ h0
  refine ⟨L,?_,?_,fun y hy => (hl _ ⟨y,hy,le_rfl⟩).trans hu⟩
  · intro z hz
    by_contra! hneg
    let r := (L (0,G.entropy x)-u) / L z
    have hr : 0 < r := div_pos_of_neg_of_neg (sub_neg.mpr h) hneg
    have hd : (0,G.entropy x) - r • z ∈ down g G D :=
      ⟨x,hx.1,fun j => (sub_nonpos_of_le (mul_nonneg hr.le (hz.1 j))).trans (hx.2 j),
        sub_le_self _ (mul_nonneg hr.le hz.2)⟩
    have hd' := hl _ hd
    rw [map_sub,map_smul,smul_eq_mul,show r * L z = _ from
      div_mul_cancel₀ _ hneg.ne,sub_sub_cancel] at hd'
    exact lt_irrefl _ hd'
  · rw [he] at h
    exact pos_of_mul_pos_right (show 0 < (a-G.entropy x)*L (0,1) by
      rw [sub_mul]; exact sub_pos.mpr (h.trans hu)) (sub_pos.mpr (hc _ hx)).le

variable [Fintype J]

def charge (g : E → J → ℝ) (w : J → ℝ) (e : E) := ∑ j, w j * g e j

theorem total_charge (g : E → J → ℝ) (w : J → ℝ) (y : E → ℝ) :
    ∑ e, y e * charge g w e = ∑ j, w j * mean g y j := by
  simp only [charge,mean,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..

theorem separator (hx : x ∈ feasible g D) (hc : ∀ y ∈ feasible g D, G.entropy y < a) :
    ∃ w : J → ℝ, 0 ≤ w ∧
      ∀ y ∈ face D, G.entropy y + ∑ e, y e * charge g w e < a := by
  obtain ⟨L,hL,hα,hu⟩ := supporting hx hc
  let v (j : J) : (J → ℝ) × ℝ := ((fun i => if i = j then 1 else 0),0)
  have he (u : J → ℝ) (r : ℝ) : (u,r) = r • (0,1) + ∑ j, u j • v j := by
    ext <;> simp [v,Prod.fst_sum,Prod.snd_sum,Finset.sum_apply,mul_ite]
  refine ⟨fun j => L (v j) / L (0,1),fun j => div_nonneg
      (hL _ ⟨fun i => by simp [v]; split <;> simp,le_rfl⟩) hα.le,?_⟩
  intro y hy
  have h := hu y hy
  rw [he,map_add,map_smul,map_sum] at h
  simp only [map_smul,smul_eq_mul] at h
  rw [total_charge]
  apply lt_of_mul_lt_mul_right _ hα.le
  rw [add_mul,sum_mul]
  refine lt_of_eq_of_lt ?_ h
  congr 1
  exact sum_congr rfl fun j _ => by field_simp

end RenewableSelfRevision.Supply
