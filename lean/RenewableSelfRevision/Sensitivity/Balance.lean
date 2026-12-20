import RenewableSelfRevision.Sensitivity.Reprice

/-! Price-dependent balances on a single, physically fixed set of labelled
ports. The two reachable orbits need not be definitionally identical. -/
set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Sensitivity
open Markov Markov.Law Filter Finset Perron Perron.Block Real Transport
open scoped Topology Classical
variable {S A V : Type*} [Fintype A] [Fintype S] [Nonempty S] [Fintype V]
    (M : Block S A) (J : S → A → ℝ) (o : S) (s : ℝ)
    (R : Routes M.eigen.law V)

def balance (l : R.Label o) :=
  response (ofLaw (R.lifted o)) (pull (R.mode o) J) (net (R.lists o l)) (R.start o) s

theorem reprice_load (l : R.Label o) (k : (reprice M J s R).Label o)
    (hk : k.val = l.val) :
    Routed.load (reprice M J s R) o k = balance M J o s R l := by
  let T := reprice M J s R
  let L := ((ofLaw (R.lifted o)).tilt (pull (R.mode o) J) s).eigen.law
  let H := fun (i : T.Lift o) (j : R.Lift o) =>
    T.mode o i = R.mode o j ∧ (T.labels o i k).val = (R.labels o j l).val
  have hp : Projects (M.tilt J s) L (R.mode o) :=
    pull_projection _ _ _ _ (routed_projection M R o) s
  rw [Routed.load_eq]
  apply related_mean (T.lifted o) L (net (T.lists o k)) (net (R.lists o l))
    (T.start o) (R.start o) H ⟨rfl,hk⟩
  · intro i j h a
    rw [hp.rows,← h.1]
    rfl
  · intro i j h a ha
    have hu : 0 < (M.tilt J s).eigen.law.p (T.mode o i) a := ha
    have hv : 0 < M.eigen.law.p (R.mode o j) a := by
      rw [← h.1]
      exact (support_price M J s _ _).mp hu
    change T.mode o ((T.lifted o).dest i a) = R.mode o ((R.lifted o).dest j a) ∧ _
    constructor
    · rw [T.mode_succ o i a hu,R.mode_succ o j a hv,h.1]
      rfl
    · apply T.inject (T.mode o i) a hu (T.labels o i k).val
      · exact T.prev_label o i a hu k
      · rw [h.2,h.1]
        exact R.prev_label o j a hv l
  · intro i j h a
    change (R.use (T.mode o i) a (T.labels o i k).val).sum =
        (R.use (R.mode o j) a (R.labels o j l).val).sum
    rw [h.2,h.1]

theorem reprice_tests :
    tests o (reprice M J s R) ↔ R.Cut ∧ ∀ l, balance M J o s R l ≤ 0 := by
  rw [tests,reprice_cut]
  apply and_congr_right
  intro _
  constructor
  · intro h l
    let k : (reprice M J s R).Label o :=
      ⟨l.val,mt (reprice_label M J s R o l.val).mp l.property⟩
    rw [← reprice_load M J o s R l k rfl]
    exact h k
  · intro h k
    let l : R.Label o := ⟨k.val,mt (reprice_label M J s R o k.val).mpr k.property⟩
    rw [reprice_load M J o s R l k rfl]
    exact h l

variable (t : ℝ) (T : Routes (M.tilt J t).eigen.law V)

theorem shifted_supply {H : ℝ → List A → Prop} (h : Selects M J o (t+s) H) :
    frontier M o (full o T) H = ((M.pressure J (t+s) - (t+s)*current M J (t+s) : ℝ) : EReal) ↔
      T.Cut ∧ ∀ l, balance (M.tilt J t) J o s T l ≤ 0 := by
  have hh := supply (V := V) M J o (t+s) h
  rw [← tilt_add] at hh
  rw [← reprice_tests,← reprice_full (M.tilt J t) J s T o]
  exact (hh (reprice (M.tilt J t) J s T)).iff_tests

theorem shifted_window :
    frontier M o (full o T) (window M J o (current M J (t+s))) =
      ((M.pressure J (t+s) - (t+s)*current M J (t+s) : ℝ) : EReal) ↔
      T.Cut ∧ ∀ l, balance (M.tilt J t) J o s T l ≤ 0 := by
  apply shifted_supply M J o s t T
  rw [←rate_eq M J o (t+s)]
  exact selects_center _ _ _ _

end RenewableSelfRevision.Sensitivity
