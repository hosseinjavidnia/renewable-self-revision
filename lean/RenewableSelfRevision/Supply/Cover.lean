import RenewableSelfRevision.Supply.Design

/-! Exact finite-capacity supremum via covered starts. The threshold
statement also covers zero, arbitrary fixed multiplicative prices and
an empty set of covered returns. -/
noncomputable section
namespace RenewableSelfRevision.Supply
open Finset Matrix Relation Sparse Filter Topology
open scoped Classical
variable {X W : Type} {S : Type*} [Fintype S] [DecidableEq S] {K : Matrix S S ℝ}
  {u v : S → ℝ} {a r : ℝ} {i j : S} {n : ℕ}

theorem powered (nn : NN K) (n : ℕ) (h : active (K^n) u i) : active K u i := by
  obtain ⟨j,hj,h⟩ := h
  refine ⟨j,hj,?_⟩
  induction h with
  | refl => exact .refl
  | tail _ he ih => exact ih.trans (pos_reach nn n he)

theorem floor_power (nn : NN K) (hi : active K u i) (hp : 0 < v i)
    (hl : a • v ≤ K^n *ᵥ v) : a ≤ peak K u ^ n := by
  have ht := (continuousAt_id (x:=peak K u)).continuousWithinAt (s:=Set.Ioi (peak K u))
  refine ge_of_tendsto (ht.tendsto.pow n) ?_
  filter_upwards [self_mem_nhdsWithin] with b hb
  obtain ⟨w,hw,hh⟩ := majorant nn hb
  let f (s) := if s = i then (1:ℝ) else 0
  have he (j) (hj : active (K^n) f j) : active K u j := by
    obtain ⟨k,hk,hkj⟩ := powered nn n hj
    have hz : k = i := by by_contra h; simp [f,h] at hk
    exact active_next hi (hz ▸ hkj)
  exact comparison (pow_nn nn _) hw (u:=f)
    (fun j hj => super_power nn ((peak_nn _ _).trans (Set.mem_Ioi.mp hb).le) hh _ (he _ hj))
    (w:=v) (fun j _ => hl j) ⟨i,⟨i,by simp [f],.refl⟩,hp⟩

namespace Design
variable [Preorder X] [Fintype W] (D : Design X W) {p : W → ℝ} {x : X}

theorem upper_entry (hp : ∀ w, 0 < p w) (B : ℕ) (i : (D.bin B).S) (n : ℕ) :
    ((D.matrix p B)^n) i i ≤ D.tours p n ((D.bin B).state i) := by
  have h := D.projection hp (fun y => test (fun z => (D.bin B).state i ≤ z) y)
    (test_nonneg _) (Pi.single i (1:ℝ)) (fun j z hj => by
      by_cases h : j = i
      · subst j; simp [test,hj]
      rw [Pi.single_eq_of_ne h]; exact test_nonneg _ _) n i _ le_rfl
  rw [←kernel_power,mulVec_single_one] at h
  exact h

theorem repeatable (hp : ∀ w, 0 < p w) (hx : D.covered x) (n : ℕ) :
    ∀ᶠ B in atTop, D.tours p n x ≤ D.rate p B ^ n := by
  let f (y : X) := test (fun z => x ≤ z) y
  let g (B) := test (fun i => x ≤ (D.bin B).state i)
  have he (B i z) (hz : z ≤ (D.bin B).state i) : f z ≤ g B i :=
    test_mono fun h => h.trans hz
  filter_upwards [D.finite_fit hp f g (fun _ => test_nonneg _) he n x,D.reaches hx] with B hb hr
  obtain ⟨i,hi,hi'⟩ := hr
  have hh : 0 < g B i := by simp [g,test,hi']
  apply floor_power (kernel_nn hp _) ((D.accessible hp B i).mpr hi) hh
  rw [kernel_power]
  intro j
  rw [Pi.smul_apply,smul_eq_mul]
  by_cases hj : x ≤ (D.bin B).state j
  · rw [show g B j = 1 from if_pos hj,mul_one]
    exact hb j hj
  rw [show g B j = 0 from if_neg hj,mul_zero]
  exact expand_nonneg hp (test_nonneg _) _ _

theorem cover (hp : ∀ w, 0 < p w) (hr : 0 ≤ r) :
    (∃ B, r < D.rate p B) ↔ ∃ x n, D.covered x ∧ 0 < n ∧ r^n < D.tours p n x := by
  constructor
  · rintro ⟨B,hB⟩
    obtain ⟨i,n,hi,hn,hh⟩ := (threshold (kernel_nn hp _) hr).mp hB
    exact ⟨_,n,D.issued_covered ((D.accessible hp _ _).mp hi),hn,
      hh.trans_le (D.upper_entry hp B i n)⟩
  rintro ⟨x,n,hx,_,hh⟩
  obtain ⟨B,hB⟩ := (D.repeatable hp hx n).exists
  exact ⟨B,lt_of_not_ge fun h => hh.not_ge (hB.trans
    (pow_le_pow_left₀ (peak_nn _ _) h _))⟩

end Design
end RenewableSelfRevision.Supply
