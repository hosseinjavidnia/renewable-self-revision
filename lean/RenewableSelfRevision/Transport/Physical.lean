import RenewableSelfRevision.Transport.Bridge

/-! Cases (i) and (ii), and the all-horizon physical event identity
for the remaining cases. -/
set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Transport
open Markov Markov.Law Reserve Filter Finset Perron Perron.Block
open scoped Classical Topology
variable {S A V : Type*} [Fintype A] [Fintype S] [Nonempty S] [Fintype V]
    (P : Block S A) (R : Routes P.eigen.law V) (o : S)

def survival (B : ℝ) (n : ℕ) := P.mass o (R.paid B o (fun _ => B)) n

def drift (l : R.Label o) :=
  (R.lifted o).mean (R.start o) ((R.lifted o).row (net (R.lists o l)))

theorem physical_mass (h : R.Cut) :
    ∀ᶠ B in atTop, survival P R o B =
      P.mass o (Perron.paid (R.lifted o) (R.lists o) B (R.start o) 0) := by
  filter_upwards [R.sufficient_eventually,eventually_ge_atTop (0:ℝ)] with B hb hB
  funext n
  rw [survival,mass,mass,sum_filter,sum_filter]
  refine sum_congr rfl fun w _ => ?_
  by_cases hw : P.eigen.law.admissible o w
  · simp only [R.full_equivalence o h hb hB w hw]
  · have hh := le_antisymm (le_of_not_gt fun h' => hw ((P.eigen.law.weightPath_pos ..).mp h'))
      (P.eigen.law.weightPath_nn o w)
    simp [P.eigen.telescoping,hh]

theorem inherited_use_bound (l : R.Label o) (B : ℝ) (hB : 0 ≤ B)
    (w : List A) (hw : (R.lifted o).admissible (R.start o) w)
    (hp : R.paid B o (fun _ => B) w) :
    (R.lifted o).accumulated (net (R.lists o l)) (R.start o) w ≤ B := by
  have ha : P.eigen.law.admissible o w := by
    rwa [← weightPath_pos,R.weight_start,weightPath_pos]
  have hi := R.projection o B (R.start o) (fun _ => B) w ha (fun _ => ⟨hB,le_rfl⟩) hp l
  let v := (R.lifted o).book (R.lists o l) (R.start o) w
  have h := funded_prefix hi v.length
  unfold v at h
  rw [List.take_length,book_sum,R.read_full,Pi.zero_apply,sub_zero] at h
  exact h

theorem drift_loss (l : R.Label o) (hd : 0 < drift P R o l) :
    ∀ᶠ s in 𝓝[>] (0:ℝ),
    Real.exp ((ofLaw (R.lifted o)).pressure (net (R.lists o l)) (-s)) < 1 ∧
    ∀ B, 0 ≤ B → factor (survival P R o B) / P.eigen.root ≤
      Real.exp ((ofLaw (R.lifted o)).pressure (net (R.lists o l)) (-s)) := by
  filter_upwards [P.dual_factor (R.lifted o) (net (R.lists o l)) (R.start o) hd] with s h
  refine ⟨h.1,?_⟩
  intro B hB
  let F (n : ℕ) := (histories A n).filter (R.paid B o (fun _ => B))
  refine h.2 B o (R.start o) F (fun _ _ hw => (mem_histories ..).mp (mem_filter.mp hw).1)
    (fun _ w _ => R.weight_start o w) ?_
  intro n w hw hp
  exact inherited_use_bound P R o l B hB w ((weightPath_pos ..).mp hp) (mem_filter.mp hw).2

theorem uniform_loss (h : ¬ (R.Cut ∧ ∀ l, drift P R o l ≤ 0)) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ B, 0 ≤ B →
      factor (survival P R o B) / P.eigen.root ≤ r := by
  by_cases hc : R.Cut
  · obtain ⟨l,hl⟩ := not_forall.mp (fun h' => h ⟨hc,h'⟩)
    obtain ⟨s,hs,hh⟩ := (drift_loss P R o l (lt_of_not_ge hl)).exists
    exact ⟨_,Real.exp_pos _,hs,hh⟩
  · obtain ⟨r,hr,hr1,hh⟩ := failed_cut_loss P R hc
    exact ⟨r,hr,hr1,fun B _ => hh B o _⟩

theorem bounded_identity (h : R.Cut)
    (hw : ∀ l, ¬positiveCircuit (R.lifted o) (net (R.lists o l))) :
    ∀ᶠ B in atTop, ∀ n, survival P R o B n = ∑ w ∈ histories A n, P.weight o w := by
  filter_upwards [physical_mass P R o h,P.unrestricted_identity (R.lifted o)
    (R.lists o) hw (i := o) (z := R.start o) (R.weight_start o)] with B hb hh
  rwa [hb]

end RenewableSelfRevision.Transport
