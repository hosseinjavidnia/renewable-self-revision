import RenewableSelfRevision.Stroke.Window

/-! Exact finite-state history pressure for the zero current band. -/
noncomputable section
namespace RenewableSelfRevision.Stroke
open Filter Finset Topology Markov Markov.Law Real Perron Perron.Block
open scoped Classical
variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] (M : Block S A)
  (Y : S → A → ℝ) (o : S) {ε s r m C : ℝ} {w : List A}

def band (_ ε : ℝ) (i : S) (w : List A) : Prop :=
  |M.eigen.law.accumulated Y i w| ≤ ε*w.length

theorem band_tol : Upper.Tolerance (band M Y) :=
  fun _ _ _ _ h _ _ h' => le_trans h' (mul_le_mul_of_nonneg_right h (by positivity))

theorem tilt_sum (s : ℝ) (w : List A) :
    (M.tilt Y s).eigen.law.accumulated Y o w = M.eigen.law.accumulated Y o w := by
  induction w generalizing o with
  | nil => rfl
  | cons j w ih => rw [accumulated,accumulated,ih]; rfl

theorem lower_window (hm : ∀ t, m ≤ M.pressure Y t) (he : 0 < ε) (hr : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c * exp (n*(m-r)) ≤ Upper.mass M.weight o (band M Y 0 ε o) n := by
  obtain ⟨s,h1,h2⟩ := tilted_near M Y o hm he
  let N := M.tilt Y s
  let Q := N.eigen.law
  let G := fun w => |Q.accumulated Y o w| ≤ ε*w.length ∧ s*Q.accumulated Y o w ≤ r*w.length
  have hd : 0 < N.distortion := lt_of_lt_of_le zero_lt_one N.distortion_ge
  refine ⟨N.distortion⁻¹*(1/2),by positivity,?_⟩
  filter_upwards [typical Y o Q hr h1 h2] with n hn
  have h0 := (N.mass_shadow Q (i:=o) (z:=o) (fun _ => rfl) G n).1
  have h3 := (le_div_iff₀ (pow_pos N.eigen.pos n)).mp
    (le_trans (mul_le_mul_of_nonneg_left hn (inv_pos.mpr hd).le) h0)
  have h4 : N.mass o G n ≤ Upper.mass M.weight o (band M Y 0 ε o) n * exp (r*n) := by
    rw [mass,sum_filter,Upper.mass,sum_mul]
    refine sum_le_sum fun w hw => ?_
    have hl := (mem_histories ..).mp hw
    by_cases h : G w
    · have h' := h
      simp only [G,Q,N,tilt_sum,hl] at h'
      have hB : band M Y 0 ε o w := by unfold band; rw [hl]; exact h'.1
      rw [if_pos h,if_pos hB]
      unfold N
      rw [tilt_weight]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr h'.2) (M.weight_nn o w)
    · rw [if_neg h]
      split <;> simp [mul_nonneg (M.weight_nn o w) (exp_pos (r*n)).le]
  apply (mul_le_mul_iff_left₀ (exp_pos (r*n))).mp
  refine le_trans ?_ (h3.trans h4)
  rw [mul_assoc,← exp_add]
  have hp : N.eigen.root^n = exp (n * M.pressure Y s) := by
    rw [pressure,exp_nat_mul,exp_log N.eigen.pos]
  rw [hp]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith [hm s])) (by positivity)

theorem upper_window (s ε : ℝ) (n : ℕ) :
    Upper.mass M.weight o (band M Y 0 ε o) n ≤
      (M.tilt Y s).distortion * exp (n*(M.pressure Y s + |s| *ε)) := by
  rw [Upper.mass,← sum_filter]
  have hl (w) (h : w ∈ (histories A n).filter (band M Y 0 ε o)) :=
    (mem_histories ..).mp (mem_filter.mp h).1
  rw [show (n:ℝ)*(M.pressure Y s + |s| *ε) = n*M.pressure Y s - -(|s| *(ε*n)) by ring]
  refine M.event_upper Y s _ o n _ hl fun w hw _ => ?_
  have h := (mem_filter.mp hw).2
  unfold band at h
  rw [hl w hw] at h
  exact (abs_le.mp (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left h (abs_nonneg s) :
      |s*M.eigen.law.accumulated Y o w| ≤ |s| *(ε*n))).1

theorem current_rate (hm : IsGLB (Set.range (M.pressure Y)) m) :
    Upper.gammaSup M.weight (band M Y) o 0 = m ∧
    Upper.gammaInf M.weight (band M Y) o 0 = m := by
  have h1 : (m:EReal) ≤ Upper.gammaInf M.weight (band M Y) o 0 := by
    refine le_sInf ?_
    rintro _ ⟨ε,he,rfl⟩
    by_contra! h
    obtain ⟨x,hx,hx'⟩ := EReal.exists_between_coe_real h
    have hu : x < m := EReal.coe_lt_coe_iff.mp hx'
    obtain ⟨c,hc,hc'⟩ := lower_window M Y o (m:=m) (r:=(m-x)/2)
      (fun t => hm.1 ⟨t,rfl⟩) he (by linarith)
    obtain ⟨_,hk⟩ := (Upper.remove_costs (show x < m-(m-x)/2 by linarith) 0 (-log c)).exists
    apply hx.not_ge
    refine le_liminf_of_le (h:=?_)
    filter_upwards [hc',hk,eventually_gt_atTop (0:ℕ)] with n h3 h4 hn
    refine (Upper.rateOf_exp hn _).symm.trans_le (Upper.rateOf_mono n (le_trans ?_ h3))
    nth_rw 1 [← exp_log hc]
    rw [← exp_add]
    apply exp_le_exp.mpr
    linarith
  have h2 : Upper.gammaSup M.weight (band M Y) o 0 ≤ (m:EReal) := by
    by_contra! h
    obtain ⟨x,hx,hx'⟩ := EReal.exists_between_coe_real h
    have hu : m < x := EReal.coe_lt_coe_iff.mp hx
    obtain ⟨_,⟨t,rfl⟩,_,ht'⟩ := hm.exists_between hu
    have hd : 0 < (M.tilt Y t).distortion :=
      lt_of_lt_of_le zero_lt_one (M.tilt Y t).distortion_ge
    obtain ⟨ε,he,hk⟩ := ((show ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε from self_mem_nhdsWithin).and
      (Upper.remove_costs ht' |t| (log (M.tilt Y t).distortion))).exists
    apply hx'.not_ge
    refine le_trans (sInf_le (show Upper.timeSup M.weight (band M Y) o 0 ε ∈ _ from
      ⟨ε,he,rfl⟩)) ?_
    refine limsup_le_of_le (h:=?_)
    filter_upwards [hk,eventually_gt_atTop (0:ℕ)] with n h4 hn
    refine (Upper.rateOf_mono n ((upper_window M Y o t ε n).trans ?_)).trans_eq (Upper.rateOf_exp hn x)
    nth_rw 1 [← exp_log hd]
    rw [← exp_add,add_comm]
    exact exp_le_exp.mpr h4.le
  have h3 := Upper.gamma_le M.weight (band M Y) o 0
  exact ⟨le_antisymm h2 (h1.trans h3),le_antisymm (h3.trans h2) h1⟩

end RenewableSelfRevision.Stroke
