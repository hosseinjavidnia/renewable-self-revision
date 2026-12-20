import RenewableSelfRevision.Nonlinear.Positive

/-! The finite real-time survival loss and its sharp finite-drift
comparison. The direction is that of a negative logarithm. -/
noncomputable section
namespace RenewableSelfRevision.Nonlinear
open Wiener Set Real MeasureTheory Filter Topology
open scoped NNReal Classical
variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
  {K H : ℝ≥0} {b c : (κ → ℝ) → (κ → ℝ)} {G : Set (κ → ℝ)}
  (D : (ι → ℝ) →L[ℝ] (κ → ℝ)) {T A p : ℝ}
  (hs : Function.Surjective D) (hb : LipschitzWith K b) (ho : Ordered b) (hg : Domain G)
include hs hb ho hg

theorem loss_spec :
    (∀ T : ℝ, 0 < T → -log (prob D b G T)/T ≤ loss D b G) ∧
    Tendsto (fun T => -log (prob D b G T)/T) atTop (𝓝 (loss D b G)) := by
  let f (t : ℝ) := log (prob D b G t)
  have hp := fun {t : ℝ} (ht : 0 ≤ t) => prob_pos D hs hb hg ht
  have hm (s t : ℝ) (hu : 0 ≤ s) (hv : 0 ≤ t) : f (s+t) ≤ f s + f t := by
    unfold f
    rw [← log_mul (hp hu).ne' (hp hv).ne']
    exact log_le_log (hp (add_nonneg hu hv)) (prob_submul D hb ho hg.down hg.compact.isClosed hu hv)
  have hu (s : ℝ) (h : 0 ≤ s) : f s ≤ 0*s := by
    rw [zero_mul]
    exact log_nonpos (hp h).le measureReal_le_one
  obtain ⟨R,hR,hr⟩ := prob_exp D hs hb hg
  have hl (s : ℝ) (h : 1 ≤ s) : -(2*R)*s ≤ f s := by
    have hh := log_le_log (exp_pos _) (hr s (zero_le_one.trans h))
    rw [log_exp] at hh
    exact le_trans (by nlinarith) hh
  let F (t : Ioi (0:ℝ)) := f t.val / t.val
  have hF : BddBelow (range F) := by
    refine ⟨-(2*R),?_⟩
    rintro _ ⟨t,rfl⟩
    exact Coefficient.subadd_lower hm hu hl t.property
  have he : Tendsto (fun T => -log (prob D b G T)/T) atTop (𝓝 (-(⨅ t, F t))) := by
    simpa only [neg_div] using (Coefficient.subadd_tendsto hm hu hl).neg
  have hh (t : Ioi (0:ℝ)) : -log (prob D b G t.val)/t.val ≤ -(⨅ t, F t) := by
    rw [neg_div]
    exact neg_le_neg (ciInf_le hF t)
  have e : loss D b G = -(⨅ t, F t) := by
    refine ciSup_eq_of_forall_le_of_forall_lt_exists_gt hh ?_
    intro z hz
    obtain ⟨s,h1,h2⟩ := ((he.eventually_const_lt hz).and (eventually_gt_atTop (0:ℝ))).exists
    exact ⟨⟨s,h2⟩,h1⟩
  rw [e]
  exact ⟨fun s ht => hh ⟨s,ht⟩,he⟩

theorem loss_limit :
    Tendsto (fun T => -log (prob D b G T)/T) atTop (𝓝 (loss D b G)) :=
  (loss_spec D hs hb ho hg).2

theorem loss_nonneg : 0 ≤ loss D b G := by
  refine le_trans ?_ ((loss_spec D hs hb ho hg).1 1 one_pos)
  exact div_nonneg (neg_nonneg.mpr (log_nonpos measureReal_nonneg measureReal_le_one)) one_pos.le

omit ho in
theorem finite_loss_compare (hc : LipschitzWith H c) (ha : Change D b c G A)
    (hp : 1 < p) (ht : 0 < T) :
    (1-1/p)*(-log (prob D c G T)/T) - (p-1)*A/2 ≤ -log (prob D b G T)/T := by
  have hpq := Real.HolderConjugate.conjExponent hp
  have he := log_le_log (prob_pos D hs hb hg ht.le) (compare_prob D hs hpq hb hc hg.compact ha ht.le)
  have hu := prob_pos D hs hc hg ht.le
  rw [log_mul (exp_pos _).ne' (rpow_pos_of_pos hu _).ne',log_exp,log_rpow hu] at he
  have hf : 1/p.conjExponent = 1-1/p := by
    rw [one_div,one_div]
    linarith [hpq.inv_add_inv_eq_one]
  rw [hf] at he
  apply (le_div_iff₀ ht).mpr
  rw [sub_mul,mul_assoc,div_mul_cancel₀ _ ht.ne']
  linarith

theorem loss_compare (hc : LipschitzWith H c) (ho' : Ordered c) (ha : Change D b c G A)
    (hp : 1 < p) :
    (1-1/p)*loss D c G - (p-1)*A/2 ≤ loss D b G := by
  refine le_of_tendsto_of_tendsto
    (((loss_limit D hs hc ho' hg).const_mul _).sub_const _) (loss_limit D hs hb ho hg) ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T ht
  exact finite_loss_compare D hs hb hg hc ha hp ht

end RenewableSelfRevision.Nonlinear
