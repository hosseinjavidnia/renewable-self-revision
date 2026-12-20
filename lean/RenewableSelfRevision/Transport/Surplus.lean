import RenewableSelfRevision.Transport.Physical

set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Transport
open Markov Markov.Law Reserve Filter Finset Perron Perron.Block Real
open scoped Classical Topology
variable {S A V : Type*} [Fintype A] [Fintype S] [Nonempty S] [Fintype V]
    (P : Block S A) (R : Routes P.eigen.law V) (o : S)

def Critical : Prop :=
  ∃ l : Moving (R.lifted o) (R.lists o), drift P R o l = 0

def Passing : Prop := R.Cut ∧ ∀ l, drift P R o l ≤ 0

theorem surplus_of_noncritical (h : Passing P R o) (hc : ¬ Critical P R o) :
    meanSurplus (R.lifted o) (R.lists o) (R.start o) := by
  intro l
  exact lt_of_le_of_ne (h.2 l) fun hz => hc ⟨l,hz⟩

theorem surplus_root (h : Passing P R o) (hc : ¬ Critical P R o)
    (hne : Nonempty (Moving (R.lifted o) (R.lists o))) :
    ∃! α, 0 < α ∧ leastRoot (R.lifted o) (R.lists o) α :=
  least_root_exists _ _ _ (surplus_of_noncritical P R o h hc) hne

theorem physical_surplus {α : ℝ} (h : Passing P R o) (hc : ¬ Critical P R o)
    (hα : leastRoot (R.lifted o) (R.lists o) α) {δ : ℝ} (hd : 0 < δ) (hdα : δ < α) :
    ∀ᶠ B in atTop, ∀ n : ℕ,
      (P.distortion * exp 1)⁻¹ * exp (-exp (-(α-δ)*B)*n) ≤
        survival P R o B n / P.eigen.root^n ∧
      survival P R o B n / P.eigen.root^n ≤
        (P.distortion * exp 1) * exp (-exp (-(α+δ)*B)*n) := by
  filter_upwards [physical_mass P R o h.1, P.surplus_mass (R.lifted o)
    (R.lists o) (R.start o) hd hdα (surplus_of_noncritical P R o h hc) hα
    (i := o) (z := R.start o) (R.weight_start o)] with B hb hh
  rwa [hb]

theorem physical_surplus_loss {α : ℝ} (h : Passing P R o) (hc : ¬ Critical P R o)
    (hα : leastRoot (R.lifted o) (R.lists o) α) {δ : ℝ} (hd : 0 < δ) (hdα : δ < α) :
    ∀ᶠ B in atTop, 0 < factor (survival P R o B) ∧
      exp (-(α+δ)*B) ≤ log (P.eigen.root / factor (survival P R o B)) ∧
      log (P.eigen.root / factor (survival P R o B)) ≤ exp (-(α-δ)*B) := by
  filter_upwards [physical_mass P R o h.1, P.surplus_loss (R.lifted o)
    (R.lists o) (R.start o) hd hdα (surplus_of_noncritical P R o h hc) hα
    (i := o) (z := R.start o) (R.weight_start o)] with B hb hh
  rwa [hb]

theorem physical_surplus_limit {α : ℝ} (h : Passing P R o) (hc : ¬ Critical P R o)
    (ha : 0 < α) (hα : leastRoot (R.lifted o) (R.lists o) α) :
    Tendsto (fun B => log (log (P.eigen.root / factor (survival P R o B))) / B)
      atTop (𝓝 (-α)) :=
  log_limit (f := fun B => log (P.eigen.root / factor (survival P R o B))) ha
    fun _ hd hdα => (physical_surplus_loss P R o h hc hα hd hdα).mono fun _ hb => hb.2

omit [Fintype V] in
theorem factor_upper (B : ℝ) : factor (survival P R o B) ≤ P.eigen.root := by
  apply factor_le (C := P.distortion) (zero_lt_one.trans_le P.distortion_ge) P.eigen.pos.le
    (P.mass_nn _ _)
  intro n
  let F := R.paid B o (fun _ => B)
  have he := (P.mass_shadow P.eigen.law (i := o) (z := o) (fun _ => rfl) F n).2.trans
    (mul_le_of_le_one_right (zero_le_one.trans P.distortion_ge) (probability_le_one _ _ _ _))
  exact (div_le_iff₀ (pow_pos P.eigen.pos n)).mp he

omit [Fintype V] in
theorem approach_of_loss {f : ℝ → ℝ} (hf : Tendsto f atTop (𝓝 0))
    (h : ∀ᶠ B in atTop, 0 < factor (survival P R o B) ∧
      log (P.eigen.root / factor (survival P R o B)) ≤ f B) :
    Tendsto (fun B => factor (survival P R o B)) atTop (𝓝 P.eigen.root) := by
  have hh : Tendsto (fun B => P.eigen.root / exp (f B)) atTop (𝓝 P.eigen.root) := by
    simpa using (tendsto_const_nhds (x := P.eigen.root)).div hf.rexp (exp_pos _).ne'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hh tendsto_const_nhds ?_
    (Eventually.of_forall (factor_upper P R o))
  filter_upwards [h] with B hB
  have he := exp_le_exp.mpr hB.2
  rw [exp_log (div_pos P.eigen.pos hB.1),div_le_iff₀ hB.1,mul_comm] at he
  exact (div_le_iff₀ (exp_pos _)).mpr he

theorem approach_noncritical (h : Passing P R o) (hc : ¬ Critical P R o) :
    Tendsto (fun B => factor (survival P R o B)) atTop (𝓝 P.eigen.root) := by
  by_cases hn : Nonempty (Moving (R.lifted o) (R.lists o))
  · obtain ⟨α,⟨ha,hα⟩,_⟩ := surplus_root P R o h hc hn
    obtain ⟨δ,hd,hdα⟩ := exists_between ha
    apply approach_of_loss P R o (f := fun B => exp (-(α-δ)*B))
    · simpa only [add_zero] using exp_decay (sub_pos.mpr hdα) 0
    exact (physical_surplus_loss P R o h hc hα hd hdα).mono fun _ hb => ⟨hb.1,hb.2.2⟩
  · have hw (l : R.Label o) : ¬positiveCircuit (R.lifted o) (net (R.lists o l)) :=
      fun hp => hn ⟨⟨l,hp⟩⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [bounded_identity P R o h.1 hw] with B hB
    rw [funext hB]
    exact (P.unrestricted_rate o).limsup_eq.symm

end RenewableSelfRevision.Transport
