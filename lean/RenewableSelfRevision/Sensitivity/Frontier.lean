import RenewableSelfRevision.Sensitivity.Exponents

/-! Exact outer comparison. Tolerance shrinks after optimizing over all
fixed capacities, and after the long-time upper limit at each one. -/
set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Sensitivity
open Markov Markov.Law Filter Finset Perron Perron.Block Real
open scoped Topology Classical
variable {S A : Type*} [Fintype A] [Fintype S] [Nonempty S] (M : Block S A)
  (J : S → A → ℝ) (o : S) (t : ℝ)
  (F : ℝ → List A → Prop) (H : ℝ → List A → Prop)

def capRate (ε : ℝ) :=
  sSup ((fun B => timeRate (M.mass o (fun w => F B w ∧ H ε w))) '' Set.Ici 0)

def frontier := sInf (capRate M o F H '' Set.Ioi 0)

theorem frontier_limit (h : Selects M J o t H) :
    Tendsto (capRate M o F H) (𝓝[>] 0) (𝓝 (frontier M o F H)) := by
  have hm : MonotoneOn (capRate M o F H) (Set.Ioi 0) := by
    intro ε he η _ heη
    apply sSup_le
    rintro _ ⟨B,hB,rfl⟩
    refine le_trans ?_ (le_sSup (show timeRate (M.mass o (fun w => F B w ∧ H η w)) ∈
      (fun B => timeRate (M.mass o (fun w => F B w ∧ H η w))) '' Set.Ici 0 from ⟨B,hB,rfl⟩))
    refine limsup_le_limsup (Eventually.of_forall fun n => Upper.rateOf_mono n ?_)
    apply sum_le_sum_of_subset_of_nonneg
    · intro w hw
      simp only [mem_filter] at hw ⊢
      exact ⟨hw.1,hw.2.1,h.1 ε η he heη w hw.2.2⟩
    · exact fun w _ _ => M.weight_nn o w
  exact hm.tendsto_nhdsGT (OrderBot.bddBelow _)

theorem frontier_upper (h : Selects M J o t H) {b : ℝ}
    (hu : ∀ B, 0 ≤ B → factor ((M.tilt J t).mass o (F B)) ≤ exp b) :
    frontier M o F H ≤ ((b-t*rate M J o t : ℝ) : EReal) := by
  have hh : Tendsto (fun ε : ℝ => ((b-t*rate M J o t + (1+|t|)*ε : ℝ) : EReal))
      (𝓝[>] 0) (𝓝 ((b-t*rate M J o t : ℝ) : EReal)) := by
    apply EReal.tendsto_coe.mpr
    simpa using (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)) (a := 0) |>
      tendsto_id.mono_left |>.const_mul (1+|t|) |>.const_add (b-t*rate M J o t))
  apply le_of_tendsto_of_tendsto (frontier_limit M J o t F H h) hh
  filter_upwards [self_mem_nhdsWithin] with ε he
  have hp : 0 < ε := he
  apply sSup_le
  rintro _ ⟨B,hB,rfl⟩
  have ht := eventual_mass (M.tilt J t) o (F B)
    ((hu B hB).trans_lt (exp_lt_exp.mpr (lt_add_of_pos_right b hp)))
  apply upper_time
  filter_upwards [ht] with n hn
  refine ((selected_upper M J o t h (F B) hp n).trans
    (mul_le_mul_of_nonneg_left hn (exp_pos _).le)).trans_eq ?_
  rw [← exp_add]
  congr 1
  ring

theorem frontier_lower (h : Selects M J o t H)
    (hl : ∀ d : ℝ, 0 < d → ∃ B, 0 ≤ B ∧ exp (M.pressure J t - d) <
      factor ((M.tilt J t).mass o (F B))) :
    ((base M J o t : ℝ) : EReal) ≤ frontier M o F H := by
  have hh : Tendsto (fun ε : ℝ => ((base M J o t - (1+|t|)*ε : ℝ) : EReal))
      (𝓝[>] 0) (𝓝 ((base M J o t : ℝ) : EReal)) := by
    apply EReal.tendsto_coe.mpr
    simpa using (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)) (a := 0) |>
      tendsto_id.mono_left |>.const_mul (1+|t|) |>.const_sub (base M J o t))
  apply le_of_tendsto_of_tendsto hh (frontier_limit M J o t F H h)
  filter_upwards [self_mem_nhdsWithin] with ε he
  have hp : 0 < ε := he
  obtain ⟨C,d,_,hd,ht⟩ := tilted_outside M J o t hp
  obtain ⟨κ,hκ,hkd⟩ := exists_between (lt_min hp hd)
  obtain ⟨B,hB,hb⟩ := hl κ hκ
  refine le_trans ?_ (le_sSup (show timeRate (M.mass o (fun w => F B w ∧ H ε w)) ∈
    (fun B => timeRate (M.mass o (fun w => F B w ∧ H ε w))) '' Set.Ici 0 from ⟨B,hB,rfl⟩))
  refine subtract_tail (c := t*rate M J o t + |t| * ε) (d := M.pressure J t-d) (C := C)
    ((M.tilt J t).mass_nn _ _) hb ?_ ?_ ?_
  · linarith [(lt_min_iff.mp hkd).2]
  · unfold base
    linarith [(lt_min_iff.mp hkd).1]
  · exact fun n => (selected_lower M J o t h (F B) hp n).trans (add_le_add le_rfl (ht n))

theorem frontier_cap (h : Selects M J o t H) :
    frontier M o F H ≤ ((base M J o t : ℝ) : EReal) := by
  refine frontier_upper M J o t F H h (b := M.pressure J t) ?_
  intro B _
  rw [pressure,exp_log (M.tilt J t).eigen.pos]
  exact maximum_mass _ _ _

theorem frontier_of_approach (h : Selects M J o t H)
    (hl : Tendsto (fun B => factor ((M.tilt J t).mass o (F B))) atTop
      (𝓝 (M.tilt J t).eigen.root)) :
    frontier M o F H = ((base M J o t : ℝ) : EReal) := by
  refine le_antisymm (frontier_cap M J o t F H h) (frontier_lower M J o t F H h ?_)
  intro d hd
  have he : exp (M.pressure J t - d) < (M.tilt J t).eigen.root := by
    exact (exp_lt_exp.mpr (sub_lt_self _ hd)).trans_eq (exp_log (M.tilt J t).eigen.pos)
  exact ((eventually_ge_atTop (0:ℝ)).and (hl.eventually (lt_mem_nhds he))).exists

theorem frontier_of_gap (h : Selects M J o t H)
    {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    (hu : ∀ B, 0 ≤ B →
      factor ((M.tilt J t).mass o (F B)) / (M.tilt J t).eigen.root ≤ r) :
    frontier M o F H < ((base M J o t : ℝ) : EReal) := by
  have hh (B : ℝ) (hb : 0 ≤ B) :
      factor ((M.tilt J t).mass o (F B)) ≤ exp (log r + M.pressure J t) := by
    rw [exp_add,exp_log hr,pressure,exp_log (M.tilt J t).eigen.pos]
    exact (div_le_iff₀ (M.tilt J t).eigen.pos).mp (hu B hb)
  refine lt_of_le_of_lt (frontier_upper M J o t F H h hh) ?_
  apply EReal.coe_lt_coe
  unfold base
  linarith [Real.log_neg hr hr']

theorem unrestricted_frontier (h : Selects M J o t H) :
    frontier M o (fun _ _ => True) H = ((base M J o t : ℝ) : EReal) := by
  refine frontier_of_approach M J o t _ H h (tendsto_const_nhds.congr' ?_)
  exact Eventually.of_forall fun _ => by
    simp only [factor,mass,sum_filter,if_true]
    exact ((M.tilt J t).unrestricted_rate o).limsup_eq.symm

open Transport
variable {V : Type*} [Fintype V] (R : Routes (M.tilt J t).eigen.law V)

theorem prescribed_current (h : Selects M J o t H)
    (hl : Passing (M.tilt J t) R o → Critical (M.tilt J t) R o →
      criticalLower (M.tilt J t) R o) :
    frontier M o (fun B => R.paid B o (fun _ => B)) H = ((base M J o t : ℝ) : EReal) ↔
      Passing (M.tilt J t) R o := by
  constructor
  · intro he
    by_contra hf
    obtain ⟨r,hr,hr',hu⟩ := uniform_loss (M.tilt J t) R o hf
    exact (frontier_of_gap M J o t (fun B => R.paid B o (fun _ => B)) H h hr hr' hu).ne he
  · intro hp
    exact frontier_of_approach M J o t _ H h
      (approach_of_critical_lower (M.tilt J t) R o hp (hl hp))

end RenewableSelfRevision.Sensitivity
