import RenewableSelfRevision.Entry.Round

/-! Transform a family bound into unconditional mass, with a positive
terminal weight, exact residue and the founding bill. -/
set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Entry
open Filter Finset Real Markov Graph
open scoped Topology Classical
variable {S E X ι : Type*} [Fintype E] [NormedAddCommGroup X] [NormedSpace ℝ X]

omit [NormedSpace ℝ X] in
theorem Simplex.lower_near {x : E → ℝ} (hx : Simplex x) {f : (E → ℝ) → X}
    (hf : Continuous f) {ε : ℝ} (he : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ z, Simplex z → (∀ e, x e - d < z e) → dist (f z) (f x) ≤ ε := by
  by_contra! h
  let d := fun n : ℕ => 1/((n:ℝ)+1)
  have hd : Tendsto d atTop (𝓝 0) :=
    (tendsto_atTop_mono (fun n : ℕ => le_add_of_nonneg_right zero_le_one)
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_div_atTop 1
  choose u hu hl he' using fun n => h (d n) (by unfold d; positivity)
  obtain ⟨y,_,φ,hφ,hy⟩ := isCompact_Icc.tendsto_subseq (fun n => (hu n).box)
  have hi := tendsto_pi_nhds.mp hy
  have hb (e : E) : x e ≤ y e := by
    have hh := (hd.comp hφ.tendsto_atTop).const_sub (x e)
    rw [sub_zero] at hh
    exact le_of_tendsto_of_tendsto' hh (hi e) (fun n => (hl (φ n) e).le)
  have hs : ∑ e, y e = 1 :=
    tendsto_nhds_unique (tendsto_finset_sum _ (fun e _ => hi e))
      (tendsto_const_nhds.congr (fun n => (hu (φ n)).2.symm))
  have hxy : x = y := by
    funext e
    by_contra hh
    have ht := sum_lt_sum (s := univ) (fun e _ => hb e)
      ⟨e,mem_univ _,lt_of_le_of_ne (hb e) hh⟩
    rw [hs,hx.2] at ht
    exact lt_irrefl _ ht
  subst y
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp ((hf.tendsto x).comp hy) ε he).exists
  exact (he' (φ n)).not_ge hn.le

namespace Ticket
variable (T : Ticket S E X) {C : Set X} {ε : ℝ} {M a : ℕ} {j : S} {x : E → ℝ}

theorem family_mass (B : T.graph.Family T.start j) (ht : 0 < T.terminal j)
    (h : ∀ w ∈ B.members, ∃ y ∈ C, dist (T.measured w) y ≤ ε) :
    B.mass * T.terminal j ≤ T.mass C ε B.n := by
  have hi : B.members ⊆ T.words C ε B.n := by
    intro w hw
    refine T.mem_words.mpr ⟨B.length w hw,(B.walks w hw).1,?_,h w hw⟩
    rwa [(B.walks w hw).2]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hi (fun w _ _ => T.value_nn w))
  rw [Family.mass,sum_mul]
  exact sum_le_sum fun w hw => by rw [value,(B.walks w hw).2]

theorem via_plan [Fintype ι] (A : T.graph.Family T.start j) (ht : 0 < T.terminal j)
    (ha : Nat.ModEq M A.n a) (hm : 0 < M)
    (hfill : ∃ d : ℕ, 0 < d ∧ d ∣ M ∧ ∃ c : ℝ, A.Adds d 0 c)
    (hx : T.mark x ∈ C) (he : 0 < ε) (δ : ℝ)
    (hδ : ∀ z, Simplex z → (∀ e, x e - δ < z e) → dist (T.mark z) (T.mark x) ≤ ε/2)
    (r : ι → ℝ) (N : ι → ℕ) (u : ι → E → ℝ) (c : ι → ℝ)
    (hr : ∀ b, 0 ≤ r b) (h : ∑ b, r b * N b = 1)
    (hc : ∀ b, A.Adds (N b) (u b) (c b))
    (hclose : ∀ e, x e - δ < ∑ b, r b * u b e) {q : ℝ} (hq : q < ∑ b, r b*c b) :
    ∀ᶠ n : ℕ in atTop, Nat.ModEq M n a → exp (n*q) ≤ T.mass C ε n := by
  obtain ⟨d,hd,hd',f,hf⟩ := hfill
  have h1 := (earning_limit A r N c hm hr h (f/d)).add
    (tendsto_natCast_atTop_atTop.const_div_atTop (log (T.terminal j)))
  rw [add_zero] at h1
  have h2 (e : E) := (accumulated_limit r u hm hr A.n e).eventually_const_lt (hclose e)
  filter_upwards [h1.eventually_const_lt hq,eventually_all.mpr h2,eventually_gt_atTop 0,
    eventually_ge_atTop A.n,(tendsto_natCast_atTop_atTop.const_div_atTop ‖T.bill‖).eventually_lt_const
      (half_pos he)] with n h1' h2' hn hA hb hn'
  obtain ⟨B,hl,hi,hb'⟩ := realize_plan A r N u c hm hr h hc hd hd' hf hA (ha.trans hn'.symm)
  have hg (w : List E) (hw : w ∈ B.members) : ∃ y ∈ C, dist (T.measured w) y ≤ ε := by
    have hw' := (B.length w hw).trans hl
    have hh := hδ (freq w) (freq_simplex w (hw'.symm ▸ hn)) (fun e => by
      rw [freq,hw']
      exact (h2' e).trans_le (div_le_div_of_nonneg_right (hi w hw e) (Nat.cast_nonneg _)))
    refine ⟨T.mark x,hx,(dist_triangle _ (T.mark (freq w)) _).trans ?_⟩
    rw [dist_comm,T.measured_distance,hw']
    exact (add_le_add hb.le hh).trans_eq (add_halves ε)
  have hu := T.family_mass B ht hg
  rw [hl] at hu
  refine le_trans ?_ hu
  rw [← log_le_log_iff (exp_pos _) (mul_pos B.mass_pos ht),log_exp,
    log_mul B.mass_pos.ne' ht.ne']
  rw [←add_div,lt_div_iff₀' (by positivity : (0:ℝ) < n)] at h1'
  exact h1'.le.trans (add_le_add hb' le_rfl)

end Ticket
end RenewableSelfRevision.Entry
