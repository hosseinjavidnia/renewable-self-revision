import RenewableSelfRevision.Entry.Compact

/-! Strict upper estimate at any price above all admissible graph flows.
The founding bill is divided by the actual time in service. -/
set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Entry
open Filter Finset Real Markov Graph
open scoped Topology Classical

theorem poly_log (k : ℕ) :
    Tendsto (fun n : ℕ => log (((n:ℝ)+1)^k) / n) atTop (𝓝 0) := by
  have hh : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have ht := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hh
  have h1 := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 1
  have h := (ht.mul (h1.const_add 1)).const_mul (k:ℝ)
  simp only [zero_mul,mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  change (k:ℝ)*(log (n+1) / ((n:ℝ)+1) * (1+1/(n:ℝ))) = _
  rw [log_pow]
  field_simp

theorem absorb_poly (k : ℕ) {b c : ℝ} (h : b < c) :
    ∀ᶠ n : ℕ in atTop, ((n:ℝ)+1)^k * exp (n*b) ≤ exp (n*c) := by
  filter_upwards [(poly_log k).eventually_lt_const (sub_pos.mpr h),eventually_gt_atTop 0]
    with n hn hp
  have hh := (div_lt_iff₀' (by positivity : (0:ℝ) < n)).mp hn
  rw [← log_le_log_iff (by positivity) (exp_pos _),log_mul (by positivity) (exp_pos _).ne',
    log_exp,log_exp]
  linarith

namespace Ticket
variable {S E X : Type*} [Fintype E] [Fintype S] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T : Ticket S E X) (M a : ℕ) (C : Set X)

omit [Fintype S] in
theorem measured_distance (w : List E) :
    dist (T.mark (freq w)) (T.measured w) = ‖T.bill‖ / w.length := by
  rw [measured,dist_eq_norm,sub_add_cancel_left,norm_neg,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg (by positivity),div_eq_inv_mul]

omit [Fintype S] in
theorem near_freq {d ε : ℝ} (he : ε ≤ d/2) (n : ℕ) (hn : 0 < n) (hr : Nat.ModEq M n a)
    (h1 : 1/(n:ℝ) ≤ d) (h2 : ‖T.bill‖ / n ≤ d/2)
    (w : List E) (hw : w ∈ T.words C ε n) : T.near M a C d (freq w) := by
  obtain ⟨hl,hv,ht,y,hy,hd⟩ := T.mem_words.mp hw
  subst n
  exact ⟨freq_simplex w hn,T.witness_freq M a w hv ht hr,
    fun i => (T.graph.freq_balance T.start w hv i).trans h1,y,hy,
    (dist_triangle _ (T.measured w) _).trans
      ((add_le_add ((T.measured_distance w).trans_le h2) (hd.trans he)).trans_eq (add_halves d))⟩

theorem upper (hc : IsClosed C) {b : ℝ}
    (hb : ∀ x, T.allowed M a C x → T.graph.entropy x < b) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ᶠ n : ℕ in atTop, Nat.ModEq M n a → T.mass C ε n ≤ exp (n*b) := by
  obtain ⟨c,hc',h⟩ : ∃ c < b, ∀ x, T.allowed M a C x → T.graph.entropy x < c := by
    by_cases h : ∃ x, T.allowed M a C x
    · obtain ⟨x,hx,he⟩ := T.attained M a C hc h
      obtain ⟨c,hl,hu⟩ := exists_between (hb x hx)
      exact ⟨c,hu,fun y hy => (he y hy).trans_lt hl⟩
    exact ⟨b-1,by linarith,fun x hx => (h ⟨x,hx⟩).elim⟩
  obtain ⟨d,hd,hu⟩ := T.uniform_entropy M a C hc h
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (half_pos hd))]
    with ε he
  filter_upwards [absorb_poly (Fintype.card E) hc',eventually_gt_atTop 0,
    (ht.const_div_atTop 1).eventually_lt_const hd,
    (ht.const_div_atTop ‖T.bill‖).eventually_lt_const (half_pos hd)] with n hp hn h1 h2 hr
  refine le_trans ?_ ((T.graph.all_types T.start n hn (T.accepts C ε) c
    (fun w hw => (hu _ (T.near_freq M a C he.le n hn hr h1.le h2.le w hw)).le)).trans hp)
  exact sum_le_sum fun w _ =>
    mul_le_of_le_one_right (T.graph.product_pos w).le (T.prob _).2

end Ticket
end RenewableSelfRevision.Entry
