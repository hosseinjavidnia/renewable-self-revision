import RenewableSelfRevision.Learning.Hazard
import RenewableSelfRevision.Learning.Priority
import RenewableSelfRevision.Learning.Gate

open Set Real

noncomputable section

namespace RenewableSelfRevision.Learning

def calm (k H : ℝ) := exp (-k*H)
def shield (k H τ ρ γ : ℝ) := exp (-γ-k*τ-ρ*k*(H-τ))

theorem shield_test (l u H τ ρ γ : ℝ) :
    calm l H < shield u H τ ρ γ ↔ γ < l*H-u*(τ+ρ*(H-τ)) := by
  rw [calm,shield,exp_lt_exp]
  constructor <;> intro h <;> linarith

theorem delayed_shield {k H τ ρ γ d : ℝ} (hk : 0 ≤ k) (hd : 0 ≤ d) (hr : ρ ≤ 1) :
    calm k d * shield k (H-d) τ ρ γ ≤ shield k H τ ρ γ := by
  rw [calm,shield,shield,← exp_add,exp_le_exp]
  linarith [mul_nonneg (sub_nonneg.mpr hr) (mul_nonneg hk hd)]

theorem reversal (L U H τ ρ γ : ℝ) (hl : (1-ρ)*L*(H-τ) < γ)
    (hu : γ < (1-ρ)*U*(H-τ)) :
    0 < calm L H - shield L H τ ρ γ ∧ 0 < shield U H τ ρ γ - calm U H := by
  rw [sub_pos,sub_pos,calm,calm,shield,shield,exp_lt_exp,exp_lt_exp]
  constructor <;> linarith

theorem explicit_reversal :
    0 < calm (1/100) 2 - shield (1/100) 2 (1/10) (1/10) (1/5) ∧
    0 < shield (1/5) 2 (1/10) (1/10) (1/5) - calm (1/5) 2 :=
  reversal _ _ _ _ _ _ (by norm_num) (by norm_num)

theorem one_hit_gap {a b c d p : ℝ} (hl : 0 < a-b) (hu : 0 < d-c)
    (hp : p ∈ Ioo (0:ℝ) 1) :
    mix p a d - max (mix p a c) (mix p b d) = min ((1-p)*(a-b)) (p*(d-c)) ∧
    0 < mix p a d - max (mix p a c) (mix p b d) := by
  have he : mix p a d - max (mix p a c) (mix p b d) = min ((1-p)*(a-b)) (p*(d-c)) := by
    unfold mix
    rcases le_total ((1-p)*a+p*c) ((1-p)*b+p*d) with h | h
    · rw [max_eq_right h,min_eq_left (by linarith)]
      ring
    rw [max_eq_left h,min_eq_right (by linarith)]
    ring
  exact ⟨he, he.symm ▸ lt_min (mul_pos (sub_pos.mpr hp.2) hl) (mul_pos hp.1 hu)⟩

theorem win_after_costs {a b c d p q e : ℝ}
    (hcost : e < min ((1-p)*(a-b)) (p*(d-c))) (hq : mix p a d - e ≤ q) :
    max (mix p a c) (mix p b d) < q := by
  rw [lt_min_iff] at hcost
  unfold mix at *
  apply max_lt <;> linarith

theorem one_hit_floor : 548/1000 < exp (-(3/5)) ∧ 0 < 185/100*exp (-(3/5))-1 := by
  have hh := exp_bound (x := -(3/5)) (by norm_num) (n := 6) (by norm_num)
  rw [abs_le] at hh
  norm_num [Finset.sum_range_succ, Nat.factorial] at hh
  constructor <;> linarith

theorem high_repair : 4/5 < 999/1000 * repair 50 1 2 * repair 5 1 2 := by
  have h : exp (-((5+1)*2)) ≤ 1/256 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3+1) (add_one_le_exp 3) 4
    rw [← exp_nat_mul] at hh
    norm_num at hh
    rw [exp_neg, inv_eq_one_div]
    norm_num
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hh
  have h' : exp (-((50+1)*2)) ≤ 1/256 :=
    (exp_le_exp.mpr (by norm_num : (-((50+1)*2):ℝ) ≤ -((5+1)*2))).trans h
  rw [repair_eq 50 1 2 (by norm_num), repair_eq 5 1 2 (by norm_num)]
  refine lt_of_lt_of_le (b := 999/1000 * (50/(50+1) * (1-1/256)) *
    (5/(5+1) * (1-1/256))) (by norm_num) ?_
  exact mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)

theorem accepted_channel {r t h a b P C : ℝ} (hr : 0 < r) (ht : 0 < t)
    (hh : 0 ≤ h) (ha : 0 < a) (hab : a < b) (hp : 0 < P) (hc : 0 < C) :
    let V := fun x => P*C*repair r h t*repair x h t
    0 < V a ∧ V a < V b ∧ ∃ η : ℝ, 0 < η ∧ ∀ u, 1-η < u → V a < u*V b := by
  let V := fun x => P*C*repair r h t*repair x h t
  have hr' : 0 < repair r h t := (repair_zero h t) ▸ repair_strict le_rfl hh ht hr
  have ha' : 0 < repair a h t := (repair_zero h t) ▸ repair_strict le_rfl hh ht ha
  have hA : 0 < V a := by unfold V; positivity
  have hB : V a < V b := mul_lt_mul_of_pos_left (repair_strict ha.le hh ht hab) (by positivity)
  have hV := hA.trans hB
  refine ⟨hA,hB,1-V a/V b,sub_pos.mpr ((div_lt_one hV).mpr hB),?_⟩
  intro u hu
  rw [sub_sub_cancel] at hu
  exact (div_lt_iff₀ hV).mp hu

theorem positive_floors {p a f : ℝ} (hp : 4/5 < p) (ha : 85/100 < a)
    (hf : p*a+(1-p)*(-1) ≤ f) : 0 < f := by nlinarith

end RenewableSelfRevision.Learning

