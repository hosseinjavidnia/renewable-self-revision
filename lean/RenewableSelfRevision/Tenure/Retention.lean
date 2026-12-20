import RenewableSelfRevision.Tenure.Envelope

noncomputable section
namespace RenewableSelfRevision.Tenure.Case
open Formation Filter Topology
open scoped Classical
variable (C : Case) {T t x u : ℝ}

theorem averaged (hT : C.wait ≤ T) (h : x ≤ C.σ*t) :
    x*T + (t-x)*C.wait ≤ t*C.credit T := by
  unfold credit
  linarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hT)]

theorem credit_nn (hT : C.wait ≤ T) : 0 ≤ C.credit T :=
  add_nonneg (mul_nonneg C.grip.1 (C.wait_pos.le.trans hT))
    (mul_nonneg (sub_nonneg.mpr C.grip.2) C.wait_pos.le)

/-- t is the entire mass of serviced changes conditional on the active
history, x the mass which retains grip. No pointwise grip test by sign.
The agreeing half can be given full active value. -/
theorem one_step {z : ℝ} (hT : C.wait ≤ T) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (ht : t ≤ z*C.H/2) (hx : x ≤ C.σ*t)
    (hu : u ≤ C.δ+C.H/2+(1-z)*C.J/2) :
    (u+x)*T+(t-x)*C.wait ≤ C.rival T := by
  have ha := C.averaged hT hx
  have hb := mul_le_mul_of_nonneg_right ht (C.credit_nn hT)
  have hc := mul_le_mul_of_nonneg_right hu (C.wait_pos.le.trans hT)
  have hl := mul_le_mul_of_nonneg_left (le_max_left (C.J*T) (C.H*C.credit T))
    (sub_nonneg.mpr hz.2)
  have hr := mul_le_mul_of_nonneg_left (le_max_right (C.J*T) (C.H*C.credit T)) hz.1
  unfold rival
  linarith

theorem disabled_bound {p : ℕ → ℝ} (h0 : p 0 ≤ 1) (hn : ∀ n, 0 ≤ p n)
    (h : ∀ n, p (n+1) ≤ C.b * p n) :
    ∑' n, C.ξ^n*p n ≤ C.wait := by
  have hm (n : ℕ) : C.ξ^n*p n ≤ (C.ξ*C.b)^n := by
    induction n with
    | zero => simpa
    | succ n ih =>
      rw [pow_succ',pow_succ']
      refine (mul_le_mul_of_nonneg_left (h _) (by
        have := C.eroded.1; positivity)).trans ?_
      exact (le_of_eq (by ring :
        C.ξ*C.ξ^n*(C.b*p n) = C.ξ*C.b*(C.ξ^n*p n))).trans
        (mul_le_mul_of_nonneg_left ih (mul_nonneg C.eroded.1.le C.passive.1))
  have hs := summable_geometric_of_lt_one (mul_nonneg C.eroded.1.le C.passive.1)
    (sub_pos.mp (C.denom C.passive.2))
  rw [wait,one_div,←tsum_geometric_of_lt_one (mul_nonneg C.eroded.1.le C.passive.1)
    (sub_pos.mp (C.denom C.passive.2))]
  exact (Summable.of_nonneg_of_le (fun n =>
    mul_nonneg (pow_nonneg C.eroded.1.le _) (hn n)) hm hs).tsum_le_tsum hm hs

theorem upper (P : Cohort C.ξ)
    (hu : ∀ n, P.p (n+1)*C.bound + P.w n ≤ P.p n*C.rival C.bound) :
    P.T ≤ C.bound := by
  have he : C.ξ ∈ Set.Ico (0:ℝ) 1 := ⟨C.eroded.1.le,C.eroded.2⟩
  have hm := P.identity he
  have hm' := (C.least.mp le_rfl).2
  have hs := Cohort.finite he P.bound
  have hn := Cohort.finite he P.exits
  have ht := Cohort.finite he (fun n => P.bound (n+1))
  have hl : P.a*C.bound + P.h ≤ C.rival C.bound := by
    rw [Cohort.a,Cohort.h,div_mul_eq_mul_div,←add_div,div_le_iff₀ hm.active_pos,
      Cohort.A,←tsum_mul_right,←tsum_mul_left,←(ht.mul_right _).tsum_add hn]
    exact ((ht.mul_right C.bound).add hn).tsum_le_tsum (fun n => by
      linarith [mul_le_mul_of_nonneg_left (hu n) (pow_nonneg he.1 n)]) (hs.mul_left _)
  rw [hm.formula.2,div_le_iff₀ hm.denom]
  unfold response at hm'
  linarith [mul_le_mul_of_nonneg_left hl he.1]

theorem sufficient (P F : Cohort C.ξ)
    (hu : ∀ n, P.p (n+1)*C.bound + P.w n ≤ P.p n*C.rival C.bound)
    {L : ℝ} (hl : L ∈ Set.Icc (0:ℝ) 1) (hF : ∀ n, L^n ≤ F.p n)
    (h : C.cutoff < L) : P.T < F.A := by
  have hm := F.identity ⟨C.eroded.1.le,C.eroded.2⟩
  rw [hm.formula.1]
  exact (C.upper P hu).trans_lt ((C.enough hm.denom).mpr
    (h.trans_le (F.primer C.eroded hl hF)))

end RenewableSelfRevision.Tenure.Case
