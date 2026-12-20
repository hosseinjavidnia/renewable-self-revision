import RenewableSelfRevision.Remote.Sine

/-! Portmanteau keeps one inequality on the closed interval, the
other on the open interval. No regularity of boundary mass is assumed. -/
noncomputable section
namespace RenewableSelfRevision.Remote.Killed
open Markov Markov.Law RobinPass Real Set Filter Topology MeasureTheory
open scoped Classical

variable {x d h ε σ T c : ℝ}

def box (σ x d T : ℝ) :=
  {w : C(Time T,ℝ) | ∀ t, x + σ*w t ∈ Icc 0 d}
def interiorBox (σ x d T : ℝ) :=
  {w : C(Time T,ℝ) | ∀ t, x + σ*w t ∈ Ioo 0 d}

theorem box_closed (σ x d T : ℝ) : IsClosed (box σ x d T) := by
  rw [box,setOf_forall]
  exact isClosed_iInter fun t => isClosed_Icc.preimage
    (show Continuous (fun w : C(Time T,ℝ) => x+σ*w t) by fun_prop)

theorem box_open (σ x d T : ℝ) : IsOpen (interiorBox σ x d T) := by
  have hh := ContinuousMap.isOpen_setOf_mapsTo (isCompact_univ (X:=Time T))
    (isOpen_Ioo (a:=(0:ℝ)) (b:=d) |>.preimage (show Continuous (fun y : ℝ => x+σ*y)
      by fun_prop))
  simpa [interiorBox,MapsTo] using hh

theorem finite_closed (σ x d : ℝ) (ht : 0 ≤ T) {N : ℝ} (hN : 0 < N)
    {w : List Bool} (hw : w.length = horizon T N) :
    Q.scaledPath Y () T N w ∈ box σ x d T ↔ inside d (σ/N) x w := by
  constructor
  · intro hh
    rw [cuts]
    intro n hn
    have hu : (w.length : ℝ) ≤ N^2*T := by rw [hw]; exact Nat.floor_le (by positivity)
    obtain ⟨t,htt⟩ := at_cut (t:=(⟨T,ht,le_rfl⟩ : Time T)) hN hn hu
    specialize hh t.val
    change x + σ*(N⁻¹ * Q.line Y () w (N^2*(t.val:ℝ))) ∈ _ at hh
    rwa [htt,line_at_nat,←mul_assoc,←div_eq_mul_inv] at hh
  intro hh t
  change x + σ*(N⁻¹ * Q.line Y () w (N^2*(t:ℝ))) ∈ _
  rw [←mul_assoc,←div_eq_mul_inv]
  exact line_inside hh _

theorem closed_mass (hs : 0 < σ) (hd : 0 < d) (ht : 0 < T) (hx : x ∈ Icc 0 d) :
    phi d x * exp (-(cost σ d)*T) ≤ (Wiener.window L T).real (box σ x d T) := by
  have he := (Q.row_invariance () () Y centered ht.le).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine Heat.port_upper he (box_closed _ _ _ _) ((power_limit hs hd ht).const_mul (phi d x)) ?_
  have hl := ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_div_atTop σ).const_mul 2
  rw [mul_zero] at hl
  filter_upwards [eventually_gt_atTop (0:ℕ),hl.eventually_lt_const hd] with n hn hm
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hσ : 0 < σ/n := by positivity
  rw [Function.comp_apply,Heat.prob_word _ (box_closed _ _ _ _).measurableSet]
  refine (lower hd hσ.le hm.le (x:=x) ⟨by linarith [hx.1],by linarith [hx.2]⟩ _).trans ?_
  exact Q.probability_mono fun _ hw => (finite_closed σ x d ht.le hn' hw).mpr

theorem open_mass (hs : 0 < σ) (hd : 0 < d) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 0 < T → ∀ x ∈ Icc 0 d,
      (Wiener.window L T).real (interiorBox σ x d T) ≤ C * exp (-(cost σ (wider d ε))*T) := by
  obtain ⟨c,hc,hc'⟩ := floor_exists hd he
  refine ⟨c⁻¹,inv_pos.mpr hc,fun T ht x hx => ?_⟩
  have hd' : 0 < wider d ε := by unfold wider; positivity
  have hi := (Q.row_invariance () () Y centered ht.le).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine Heat.port_lower hi (box_open _ _ _ _) ((power_limit hs hd' ht).const_mul c⁻¹) ?_
  have hl := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_div_atTop σ
  filter_upwards [eventually_gt_atTop (0:ℕ),hl.eventually_lt_const he] with n hn hm
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hσ : 0 < σ/n := by positivity
  rw [Function.comp_apply,Heat.prob_word _ (box_open _ _ _ _).measurableSet]
  refine le_trans (b:=mass d (σ/n) x (horizon T n)) (Q.probability_mono fun w hw hh =>
    (finite_closed σ x d ht.le hn' hw).mp (fun t => Ioo_subset_Icc_self (hh t))) ?_
  rw [le_inv_mul_iff₀ hc]
  refine (upper hd he hc' hσ.le hm.le ⟨by linarith [hx.1],by linarith [hx.2]⟩ _).trans ?_
  exact mul_le_of_le_one_left (pow_nonneg (freq_nonneg hd' hσ.le
    (by unfold wider; linarith)) _) (sin_le_one _)

end RenewableSelfRevision.Remote.Killed
