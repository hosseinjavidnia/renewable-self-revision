import RenewableSelfRevision.Entry.Ticket

/-! No component itinerary subsequence is needed. Every sufficiently
late approximant sees every edge of positive limiting frequency. -/
set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Entry
open Filter Finset Real Markov Graph
open scoped Topology Classical
variable {S E X : Type*} [Fintype E] [NormedAddCommGroup X]

theorem Graph.Simplex.box {x : E → ℝ} (h : Simplex x) : x ∈ Set.Icc (0 : E → ℝ) 1 :=
  ⟨h.1,fun e => (single_le_sum (fun a _ => h.1 a) (mem_univ e)).trans_eq h.2⟩

namespace Ticket
variable (T : Ticket S E X) (M a : ℕ) (C : Set X)

def near (ε : ℝ) (x : E → ℝ) :=
  Simplex x ∧ T.witness M a x ∧
  (∀ i, |T.graph.incoming x i - T.graph.out x i| ≤ ε) ∧
  ∃ y ∈ C, dist (T.mark x) y ≤ ε

theorem limit_allowed (hc : IsClosed C) {x : E → ℝ} {u : ℕ → E → ℝ} {d : ℕ → ℝ}
    (hu : Tendsto u atTop (𝓝 x)) (hd : Tendsto d atTop (𝓝 0))
    (h : ∀ n, T.near M a C (d n) (u n)) : T.allowed M a C x := by
  have h1 := tendsto_pi_nhds.mp hu
  have h2 : Simplex x := by
    refine ⟨fun e => ge_of_tendsto' (h1 e) (fun n => (h n).1.1 e),?_⟩
    exact tendsto_nhds_unique (tendsto_finset_sum _ (fun e _ => h1 e))
      (tendsto_const_nhds.congr (fun n => (h n).1.2.symm))
  refine ⟨⟨h2,?_⟩,?_,?_⟩
  · intro i
    have hi : Continuous (fun z => T.graph.incoming z i) := by
      apply continuous_finset_sum
      intro e _
      by_cases he : T.graph.dst e = i <;> simp [he,continuous_apply,continuous_const]
    have hl := (((hi.tendsto x).comp hu).sub
      (((T.graph.out_continuous i).tendsto x).comp hu)).abs
    exact sub_eq_zero.mp (abs_nonpos_iff.mp
      (le_of_tendsto_of_tendsto' hl hd (fun n => (h n).2.2.1 i)))
  · have hh (e : E) : ∀ᶠ n in atTop, 0 < x e → 0 < u n e := by
      by_cases he : 0 < x e
      · exact (h1 e |>.eventually_const_lt he).mono (fun _ q _ => q)
      exact Eventually.of_forall fun _ q => (he q).elim
    obtain ⟨n,hn⟩ := (eventually_all.mpr hh).exists
    obtain ⟨w,hw,ht,hr,hv⟩ := (h n).2.1
    exact ⟨w,hw,ht,hr,fun e he => hv e (hn e he)⟩
  · choose y hy hm using fun n => (h n).2.2.2
    have hl := (T.continuous.tendsto x).comp hu
    apply hc.mem_of_tendsto (f := y) _ (show ∀ᶠ n in atTop, y n ∈ C from Eventually.of_forall hy)
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [hd.eventually_lt_const (half_pos he),
      Metric.tendsto_nhds.mp hl (ε/2) (half_pos he)] with n hn hn'
    refine (dist_triangle _ (T.mark (u n)) _).trans_lt ?_
    rw [dist_comm (y n)]
    exact (add_lt_add ((hm n).trans_lt hn) hn').trans_eq (add_halves ε)

theorem exact_near {x : E → ℝ} (h : T.allowed M a C x) : T.near M a C 0 x :=
  ⟨h.1.simplex,h.2.1,fun i => by rw [h.1.balanced,sub_self,abs_zero],
    T.mark x,h.2.2,by simp⟩

theorem compact (hc : IsClosed C) : IsCompact {x | T.allowed M a C x} := by
  refine isCompact_Icc.of_isClosed_subset ?_ (fun _ h => h.1.simplex.box)
  apply IsSeqClosed.isClosed
  intro u x h hx
  exact T.limit_allowed M a C hc hx tendsto_const_nhds (fun n => T.exact_near M a C (h n))

variable [Fintype S]

theorem attained (hc : IsClosed C) (h : ∃ x, T.allowed M a C x) :
    ∃ x, T.allowed M a C x ∧
    ∀ y, T.allowed M a C y → T.graph.entropy y ≤ T.graph.entropy x := by
  obtain ⟨x,hx,he⟩ := (T.compact M a C hc).exists_isMaxOn h
    T.graph.entropy_continuous.continuousOn
  exact ⟨x,hx,fun _ hy => he hy⟩

theorem uniform_entropy (hc : IsClosed C) {b : ℝ}
    (hb : ∀ x, T.allowed M a C x → T.graph.entropy x < b) :
    ∃ d : ℝ, 0 < d ∧ ∀ x, T.near M a C d x → T.graph.entropy x < b := by
  by_contra! h
  let d := fun n : ℕ => 1/((n:ℝ)+1)
  have hd : Tendsto d atTop (𝓝 0) :=
    (tendsto_atTop_mono (fun n : ℕ => le_add_of_nonneg_right zero_le_one)
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_div_atTop 1
  choose u hu he using fun n : ℕ => h (d n) (by unfold d; positivity)
  obtain ⟨x,_,φ,hφ,hx⟩ := isCompact_Icc.tendsto_subseq
    (fun n => (hu n).1.box)
  have ha := T.limit_allowed M a C hc hx (hd.comp hφ.tendsto_atTop) (fun n => hu (φ n))
  exact (hb x ha).not_ge (ge_of_tendsto' ((T.graph.entropy_continuous.tendsto x).comp hx)
    (fun n => he (φ n)))

end Ticket
end RenewableSelfRevision.Entry
