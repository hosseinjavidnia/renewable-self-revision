import RenewableSelfRevision.Spill.Transfer
noncomputable section
namespace RenewableSelfRevision.Spill
open Markov Markov.Law Upper Filter Topology Real Finset
open scoped Classical
variable {S A : Type*} [Fintype A] (Q : Law S A) (service : ℝ → S → List A → Prop)
  {F G : ℝ → S → List A → Prop}

def rare (F : ℝ → S → List A → Prop) : Prop :=
  ∃ k : ℝ, 0 < k ∧ ∀ᶠ B in atTop, ∀ᶠ n : ℕ in atTop, ∀ i,
    0 < mass Q.weightPath i (service B i) n ∧
    mass Q.weightPath i (fun w => service B i w ∧ F B i w) n ≤
      exp (n*(-k/B^2)) * mass Q.weightPath i (service B i) n

theorem smaller (hf : rare Q service F)
    (hi : ∀ᶠ B in atTop, ∀ᶠ n : ℕ in atTop, ∀ i w, w.length = n →
      Q.admissible i w → service B i w → G B i w → F B i w) :
    rare Q service G := by
  obtain ⟨k,hk,h⟩ := hf
  refine ⟨k,hk,?_⟩
  filter_upwards [h,hi] with B hB hiB
  filter_upwards [hB,hiB] with n hn hin i
  refine ⟨(hn i).1, le_trans ?_ (hn i).2⟩
  unfold mass
  refine sum_le_sum fun w hw => ?_
  split_ifs with h₁ h₂ h₂
  · exact le_rfl
  · apply le_of_not_gt
    intro ht
    exact h₂ ⟨h₁.1, hin i w ((mem_histories ..).mp hw) ((Q.weightPath_pos i w).mp ht) h₁.1 h₁.2⟩
  · exact Q.weightPath_nn i w
  exact le_rfl

theorem both (hf : rare Q service F) (hg : rare Q service G) :
    rare Q service (fun B i w => F B i w ∨ G B i w) := by
  obtain ⟨k,hk,h⟩ := hf
  obtain ⟨c,hc,g⟩ := hg
  let d := min k c / 2
  have hd : 0 < d := by unfold d; positivity
  refine ⟨d,hd,?_⟩
  filter_upwards [h,g,eventually_gt_atTop (0:ℝ)] with B hB gB hp
  have he : ∀ᶠ n : ℕ in atTop, log 2 ≤ n*(d/B^2) :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const
      (div_pos hd (by positivity : 0 < B^2))).eventually (eventually_ge_atTop _)
  filter_upwards [hB,gB,he] with n hn gn hlog i
  have pair (x : ℝ) (hx : min k c ≤ x) :
      2 * exp (n*(-x/B^2)) ≤ exp (n*(-d/B^2)) := by
    conv_lhs => lhs; rw [← exp_log (by norm_num : (0:ℝ) < 2)]
    rw [← exp_add,exp_le_exp]
    have ha := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (show 2*d ≤ x by unfold d; linarith) (sq_nonneg B))
      (Nat.cast_nonneg (α:=ℝ) n)
    rw [show (n:ℝ)*(2*d/B^2) = 2*(n*(d/B^2)) by ring] at ha
    simp only [neg_div,mul_neg]
    linarith only [ha,hlog]
  refine ⟨(hn i).1,?_⟩
  apply le_trans _ (le_trans (add_le_add (hn i).2 (gn i).2)
    (show _ ≤ exp (n*(-d/B^2)) * mass Q.weightPath i (service B i) n from ?_))
  · unfold mass
    rw [←sum_add_distrib]
    refine sum_le_sum fun w _ => ?_
    have hpw := Q.weightPath_nn i w
    by_cases hw : service B i w
    · by_cases hf : F B i w <;> by_cases hg : G B i w <;> simp [hw,hf,hg,hpw]
    simp [hw]
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith only [pair k (min_le_left k c), pair c (min_le_right k c)]) (hn i).1.le

theorem conditional {F : ℝ → S → List A → Prop} (hf : rare Q service F) :
    ∃ k : ℝ, 0 < k ∧ ∀ᶠ B in atTop, ∀ᶠ n : ℕ in atTop, ∀ i,
      0 < mass Q.weightPath i (service B i) n ∧
      mass Q.weightPath i (fun w => service B i w ∧ F B i w) n /
        mass Q.weightPath i (service B i) n ≤ exp (-(k*n/B^2)) := by
  obtain ⟨k,hk,h⟩ := hf
  refine ⟨k,hk,?_⟩
  filter_upwards [h] with B hB
  filter_upwards [hB] with n hn i
  rw [div_le_iff₀ (hn i).1, show -(k*n/B^2) = n*(-k/B^2) by ring]
  exact hn i

end RenewableSelfRevision.Spill
