import RenewableSelfRevision.Ensemble.Dominance

open Real Set Matrix Finset Filter Topology
open RenewableSelfRevision.Supply RenewableSelfRevision.Sparse
noncomputable section
namespace RenewableSelfRevision.Ensemble

variable {S : Type*} [Fintype S] [DecidableEq S] {K : Matrix S S ℝ} {ν : S → ℝ}
    {b u q l D : ℝ} {a A L U : ℝ}

theorem split_order (nn : NN K) (hn : 0 ≤ ν) (hr : 0 < peak K ν)
    (hb : b ∈ Set.Ioo (0:ℝ) 1) (ha : 0 < a) (hA : 0 < A) (hl : 0 < L) (hu : 0 < U) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n in atTop,
    ∀ {x s B : ℝ}, 0 ≤ x → 0 ≤ s → ∀ {w}, scaled w ν a A s →
      L*x*b^n ≤ B → B ≤ U*x*b^(n-1) →
      let f := x*b^n+s*comparisonTerm (exponent K ν) (peak K ν) n
      B + survival K w n ∈ Set.Icc (c*f) (C*f) := by
  obtain ⟨c,C,hc,hC,h⟩ := priced_kernel nn hn hr ha hA
  have hb' := hb.1
  refine ⟨min L c,max (U*b⁻¹) C,lt_min hl hc,hC.trans_le (le_max_right ..),?_⟩
  filter_upwards [h] with n hh
  intro x s B hx hs w hw h₁ h₂ f
  have he := hh hs hw
  change survival K w n ∈ _ at he
  have ht := term_pos hr (exponent K ν) n
  have hg : b^(n-1) ≤ b⁻¹*b^n := by
    rw [le_inv_mul_iff₀ hb',←pow_succ']
    exact pow_le_pow_of_le_one hb'.le hb.2.le (by omega)
  constructor
  · rw [show f = _ from rfl,mul_add]
    refine add_le_add (le_trans ?_ h₁) (le_trans ?_ he.1)
    · rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left ..) hx)
        (pow_pos hb' n).le
    exact mul_le_mul_of_nonneg_right (min_le_right ..) (by positivity)
  unfold f
  rw [mul_add]
  refine add_le_add (h₂.trans ?_) (he.2.trans ?_)
  · exact (mul_le_mul_of_nonneg_left hg (mul_nonneg hu.le hx)).trans
      ((mul_mul_mul_comm ..).le.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)))
  exact mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)

theorem independent_policy {H : Type*} {P : ℕ → H → ℝ} (hb : 0 ≤ b)
    (h₀ : ∀ i, P 0 i ≤ 1) (hh : ∀ n i (v : ℝ), 0 ≤ v →
      (∀ j, P n j ≤ v) → P (n+1) i ≤ b*v) (n : ℕ) (i : H) :
    P n i ≤ b^n := by
  induction n generalizing i with
  | zero => simpa using h₀ i
  | succ n ih => rw [pow_succ']; exact hh _ _ _ (pow_nonneg hb _) ih

namespace Machine
variable (M : Machine S b u q l D)

/-- The marked event is credited on fully returned paths. All
additional passive tails are allowed in the unmarked upper estimate. -/
theorem operative (hl : 2/3 < l) (ha : 0 < a) (hA : 0 < A) :
    ∃ (m : ℕ) (c C : ℝ), 0 < m ∧ 0 < c ∧ 0 < C ∧ ∀ᶠ n in atTop,
    ∀ {s : ℝ}, 0 ≤ s → ∀ {w}, scaled w M.ν a A s →
      let f := survival (slots M.K b u q) (atFull w)
      let y := s*comparisonTerm M.degree M.rate n
      c*y ≤ atFull w ⬝ᵥ Marks.enough M.trial id n (n/m) ∧
        atFull w ⬝ᵥ Marks.enough M.trial id n (n/m) ≤ f n ∧
        f n + Supply.exits b f n ≤ C*y := by
  obtain ⟨m,hm,h⟩ := M.frequent hl
  obtain ⟨c,_,hc,_,he⟩ := h ha hA
  have hr := M.profitable.1.trans_le M.profitable.2.1
  obtain ⟨_,C,_,hC,h'⟩ := M.paid
  refine ⟨m,c,A*(C+C/(M.rate-b)),hm,hc,mul_pos hA
    (add_pos hC (div_pos hC (sub_pos.mpr hr))),?_⟩
  filter_upwards [he] with n hn
  intro s hs w hw f y
  have hw' := scaled_full hw
  have hv : 0 ≤ atFull w := fun i =>
    (mul_nonneg (mul_nonneg ha.le hs) (M.commissioned.1 i)).trans (hw' i).1
  have hf (j : ℕ) : f j ≤ A*s*C * (1+(j:ℝ))^M.degree * M.rate^j := by
    have hu := (scaled_sum hw' (vec_nn (pow_nn (slots_nn M.nn M.hb.le
      (Ioo_subset_Icc_self M.hu) (Ioo_subset_Icc_self M.hq)) j) (fun _ => one_pos.le))).2
    exact hu.trans ((mul_le_mul_of_nonneg_left (h' j).2 (mul_nonneg hA.le hs)).trans_eq
      (by ring))
  refine ⟨(hn hs hw').1,sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
    (Marks.enough_le M.trial M.ordinary _ _ i) (hv i)),?_⟩
  refine (add_le_add (hf n) (convolution M.hb hr le_rfl (by positivity) hf n)).trans_eq ?_
  unfold y comparisonTerm
  ring

end Machine
end RenewableSelfRevision.Ensemble
