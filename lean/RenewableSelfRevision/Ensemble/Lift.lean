import RenewableSelfRevision.Ensemble.Positive

open Set Real Filter Topology MeasureTheory RenewableSelfRevision.Formation
open scoped Classical
noncomputable section
namespace RenewableSelfRevision.Ensemble.Grip

/- Projecting this branch law to current success retains both columns.
Projecting to continued operation keeps only retained grip. -/
variable {E : Type*}
    (p : E → ℝ) (changed : E → Prop) (Z D : E → ℝ) (κ τ : ℝ)

def intact (e : E) := if changed e then hold κ (Z e) τ (D e) else 1

def split (e : E) (ok : Bool) :=
  if ok then p e*intact changed Z D κ τ e else p e*(1-intact changed Z D κ τ e)

theorem rows (hp : ∀ e, 0 ≤ p e) (hZ : ∀ e, 0 ≤ κ*Z e) (hD : ∀ e, 0 ≤ τ*D e) (e : E) :
    (∀ a, 0 ≤ split p changed Z D κ τ e a) ∧
    ∑ a, split p changed Z D κ τ e a = p e := by
  have he : intact changed Z D κ τ e ∈ Icc (0:ℝ) 1 := by
    unfold intact;split
    · exact range (hZ e) (hD e)
    exact ⟨zero_le_one,le_rfl⟩
  refine ⟨fun a => ?_,by simp [split];ring⟩
  cases a
  · exact mul_nonneg (hp _) (sub_nonneg.mpr he.2)
  exact mul_nonneg (hp _) he.1

theorem credit {m l : ℝ} (focal : Finset E) (hp : ∀ e, 0 ≤ p e)
    (hk : 0 ≤ κ) (hm : 0 ≤ m)
    (h : ∀ e ∈ focal, changed e → m ≤ Z e ∧ D e = 0)
    (hf : l ≤ ∑ e ∈ focal, p e) :
    l*(1-exp (-(κ*m))) ≤ ∑ e ∈ focal, split p changed Z D κ τ e true := by
  refine (mul_le_mul_of_nonneg_right hf (sub_nonneg.mpr
    (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hk hm))))).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun e he => mul_le_mul_of_nonneg_left ?_ (hp e)
  unfold intact
  split
  · obtain ⟨hx,hy⟩ := h e he ‹_›
    rw [hy]
    exact guarantee hk hx _
  exact sub_le_self _ (exp_pos _).le

theorem rival_rows [Fintype E] {B V σ : ℝ} (hs : σ ∈ Icc (0:ℝ) 1)
    (hb : ∑ e, (if changed e then 0 else p e) ≤ B) (hv : ∑ e, p e ≤ V)
    (hh : ∑ e, (if changed e then split p changed Z D κ τ e true else 0) ≤
      σ * ∑ e, (if changed e then p e else 0)) :
    ∑ e, split p changed Z D κ τ e true ≤ ceiling B V σ := by
  refine preserving hs hb (t:=∑ e, if changed e then p e else 0) ?_ ?_
  · rw [←Finset.sum_add_distrib]
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) hv
    split <;> simp
  refine le_trans ?_ (add_le_add (le_refl _) hh)
  rw [←Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun e _ => by by_cases h : changed e <;> simp [h,split,intact]

theorem regime {κ m : ℝ} (h : log 1000 ≤ κ*m) :
    1-exp (-(0.05:ℝ)) ≤ 0.05 ∧ exp (-(log 20)) ≤ 0.05 ∧
    ceiling Plant.catalyst.locked Plant.catalyst.upper 0.05 = 0.78105 ∧
    ceiling Plant.exchange.locked Plant.exchange.upper 0.05 = 0.5235 ∧
    0.787 < 0.999^2*Plant.catalyst.lower*(1-exp (-(κ*m))) ∧
    0.907 < 0.999^2*Plant.exchange.lower*(1-exp (-(κ*m))) := by
  have he : exp (-(κ*m)) ≤ 0.001 :=
    (exp_le_exp.mpr (neg_le_neg h)).trans (by norm_num [exp_neg,exp_log])
  norm_num [Plant.lower,Plant.locked,Plant.upper,ceiling,exp_neg (log _),exp_log]
  constructor
  · linarith [add_one_le_exp (-(0.05:ℝ))]
  constructor <;> linarith

end RenewableSelfRevision.Ensemble.Grip
