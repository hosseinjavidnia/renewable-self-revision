import RenewableSelfRevision.Upper.Rates

/-! A cumulative obstruction at fixed capacity. All transfers and
spills are included before taking the weighted sum. -/
noncomputable section
namespace RenewableSelfRevision.Leak
open Markov Upper Filter Topology Finset
open scoped Classical
variable {κ V S A : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

structure Cut (w : (κ → ℝ) →L[ℝ] ℝ) (g : V →L[ℝ] ℝ) (η C : ℝ) (n : ℕ) (Z : V) where
  deficit : ℕ → κ → ℝ
  use : ℕ → κ → ℝ
  added : ℕ → κ → ℝ
  transfer : ℕ → κ → ℝ
  spill : ℕ → κ → ℝ
  potential : ℕ → ℝ
  mark : ℕ → V
  total : ∑ j ∈ range n, mark j = Z
  relation : ∀ j < n, g (mark j) = w (use j) + potential (j+1) - potential j
  extra : ∀ j < n, η ≤ w (added j)
  conservative : ∀ j < n, w (transfer j) = 0
  discarded : ∀ j < n, 0 ≤ spill j
  update : ∀ j < n, deficit (j+1) = deficit j + use j + added j + transfer j + spill j
  bound : w (deficit n) + potential n - (w (deficit 0) + potential 0) ≤ C

variable {w : (κ → ℝ) →L[ℝ] ℝ} {g : V →L[ℝ] ℝ} {n : ℕ} {η C : ℝ} {Z : V}

theorem Cut.inequality (c : Cut w g η C n Z) (hw : Monotone w) :
    g Z ≤ C - n*η := by
  let f (j : ℕ) := w (c.deficit j) + c.potential j
  have he (j : ℕ) (hj : j < n) : g (c.mark j)+η ≤ f (j+1)-f j := by
    have hs : 0 ≤ w (c.spill j) := by simpa using hw (c.discarded j hj)
    unfold f
    rw [c.relation j hj,c.update j hj,map_add,map_add,map_add,map_add,c.conservative j hj]
    linarith [c.extra j hj]
  have h := sum_le_sum (s:=range n) (fun j hj => he j (mem_range.mp hj))
  rw [sum_add_distrib,← map_sum,c.total,sum_const,card_range,nsmul_eq_mul,sum_range_sub f] at h
  exact le_sub_iff_add_le.mpr (h.trans c.bound)

theorem Cut.abstract_bound (c : Cut w g η C n Z) (hw : Monotone w) :
    -(‖g‖ * ‖Z‖) ≤ C - n*η :=
  (neg_le.mpr ((neg_le_abs _).trans (g.le_opNorm Z))).trans (c.inequality hw)

variable [Fintype A]

theorem excluded (p : S → List A → ℝ) (F : ℝ → ℝ → S → List A → Prop) (i : S)
    (B ε : ℝ) (hf : ∀ᶠ n : ℕ in atTop, ∀ v, v.length = n → ¬ F B ε i v) :
    timeSup p F i B ε = ⊥ ∧ timeInf p F i B ε = ⊥ := by
  have h : timeSup p F i B ε ≤ ⊥ := by
    refine limsup_le_of_le (h:=?_)
    filter_upwards [hf] with n hn
    have he : mass p i (F B ε i) n = 0 :=
      sum_eq_zero fun v hv => if_neg (hn v (mem_histories .. |>.mp hv))
    simp [historyRate,he,rateOf]
  exact ⟨le_bot_iff.mp h,le_bot_iff.mp ((liminf_le_limsup (u:=historyRate p F i B ε)).trans h)⟩

theorem excluded_current (p : S → List A → ℝ) (F : ℝ → ℝ → S → List A → Prop)
    (i : S) (B : ℝ) (hη : 0 < η) (hw : Monotone w)
    (hf : ∀ ε : ℝ, 0 < ε → ∀ v, F B ε i v → ∃ z, ‖z‖ ≤ ε*v.length ∧
      Nonempty (Cut w g η C v.length z)) :
    gammaSup p F i B = ⊥ ∧ gammaInf p F i B = ⊥ := by
  obtain ⟨ε,hε,he⟩ := ((eventually_mem_nhdsWithin (s:=Set.Ioi (0:ℝ)) (a:=0)).and
    (eventually_nhdsWithin_of_eventually_nhds
      ((continuous_const.mul continuous_id).continuousAt.eventually_lt continuousAt_const
      (show ‖g‖ * (0:ℝ) < η by simpa using hη)))).exists
  have h : 0 < η-‖g‖*ε := sub_pos.mpr he
  have hr : ∀ᶠ n : ℕ in atTop, ∀ v, v.length = n → ¬ F B ε i v := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_gt_atTop (C/(η-‖g‖*ε)))] with n hn v hv hF
    obtain ⟨z,hz,⟨c⟩⟩ := hf ε hε v hF
    have hu := c.abstract_bound hw
    rw [hv] at hu hz
    linarith [(div_lt_iff₀ h).mp hn,mul_le_mul_of_nonneg_left hz (norm_nonneg g)]
  have he' : gammaSup p F i B ≤ ⊥ :=
    (sInf_le (show timeSup p F i B ε ∈ timeSup p F i B '' Set.Ioi 0 from ⟨ε,hε,rfl⟩)).trans_eq (excluded p F i B ε hr).1
  exact ⟨le_bot_iff.mp he',le_bot_iff.mp ((gamma_le p F i B).trans he')⟩

end RenewableSelfRevision.Leak
