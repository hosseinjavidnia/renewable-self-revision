import RenewableSelfRevision.HistoricalGradientAudit.Accounting
import RenewableSelfRevision.HistoricalTransitionAudit.Route

noncomputable section
namespace RenewableSelfRevision.HistoricalGradientAudit.Ledger
open RenewableSelfRevision.HistoricalFormation.Guard
variable {x y : State} {p z : Bool}

open Finset Relation
open scoped Matrix Matrix.Norms.Operator Classical

abbrev Node := {x : State // x.store ≤ 3}

def code (i : Node) : (Option Bool) × Bool × Bool × Fin 4 :=
  (i.val.route,i.val.ready,i.val.healthy,⟨i.val.store,Nat.lt_succ_of_le i.property⟩)

theorem injectiveCode : Function.Injective code := by
  rintro ⟨⟨r,u,b,n⟩,_⟩ ⟨⟨r',u',b',n'⟩,_⟩ h
  simp only [code,Prod.mk.injEq,Fin.mk.injEq] at h
  obtain ⟨rfl,rfl,rfl,rfl⟩ := h
  rfl

instance nodes : Fintype Node := Fintype.ofInjective code injectiveCode

def node (x : State) : Node :=
  ⟨⟨x.route,x.ready,x.healthy,min x.store 3⟩,min_le_right _ _⟩

theorem node_val (h : x.store ≤ 3) : (node x).val = x := by simp [node,min_eq_left h]

def rates (p z : Bool) : Matrix Node Node ℝ :=
  Matrix.of (fun i j => if active p z i.val j.val then 1 else 0)

def generator (p z : Bool) : Matrix Node Node ℝ :=
  rates p z - Matrix.diagonal (fun i => ∑ j, rates p z i j)

theorem rateLaw (p z : Bool) (i j : Node) :
    rates p z i j = if Step p z i.val j.val then 1 else 0 := by
  simp [rates,support]

theorem jumps (h : Step p z x y) : x ≠ y := by
  have he := paidOrCharged h
  intro hi
  subst y
  omega

theorem total (p z : Bool) (i : Node) : ∑ j, generator p z i j = 0 := by
  simp [generator,Matrix.diagonal_apply,sum_sub_distrib]

theorem markov (p z : Bool) : Predictor.Killed (generator p z) := by
  refine ⟨fun i j h => ?_,fun i => (total p z i).le⟩
  rw [generator,Matrix.sub_apply,Matrix.diagonal_apply_ne _ h,sub_zero,rateLaw]
  split <;> norm_num

theorem stepAt (p z : Bool) (i j : Node) :
    Sparse.edge (generator p z) i j ↔ Step p z i.val j.val := by
  rw [Sparse.edge,generator,Matrix.sub_apply,rateLaw]
  by_cases h : i=j
  · subst j
    have hc : ¬ Step p z i.val i.val := fun h => jumps h rfl
    have hn (k : Node) : 0 ≤ rates p z i k := by rw [rateLaw]; split <;> norm_num
    rw [if_neg hc,Matrix.diagonal_apply_eq,zero_sub]
    exact iff_of_false (not_lt_of_ge (neg_nonpos.mpr (sum_nonneg fun k _ => hn k))) hc
  rw [Matrix.diagonal_apply_ne _ h,sub_zero]
  split <;> simp_all

theorem transport (p z : Bool) (i j : Node) :
    Sparse.reach (generator p z) i j ↔ ReflTransGen (Step p z) i.val j.val := by
  constructor
  · exact ReflTransGen.lift Subtype.val (fun a b => (stepAt p z a b).mp)
  intro h
  have hl (a b : State) (hs : Step p z a b) :
      Sparse.edge (generator p z) (node a) (node b) := by
    rw [stepAt,node_val (safe hs).2.1,node_val (safe hs).2.2.2]
    exact hs
  have he := ReflTransGen.lift node hl h
  rwa [show node i.val = i from Subtype.ext (node_val i.property),
    show node j.val = j from Subtype.ext (node_val j.property)] at he

theorem timed {t : ℝ} (ht : 0 < t) (p z : Bool) (i j : Node) :
    0 < Predictor.flow (generator p z) t i j ↔ ReflTransGen (Step p z) i.val j.val :=
  (HistoricalTransitionAudit.Flux.flowRoute (markov p z) ht).trans (transport _ _ _ _)

theorem conservedTransition {S : Type} [Fintype S] {Q : Matrix S S ℝ}
    (h : ∀ i, ∑ j, Q i j = 0) {a : ℝ} (i : S) (n : ℕ) :
    ∑ j, (Predictor.Step Q a ^ n) i j = 1 := by
  have hr (k : S) : ∑ j, Predictor.Step Q a k j = 1 := by
    simp [Predictor.Step,sum_add_distrib,←mul_sum,h,Matrix.one_apply]
  induction n with
  | zero => simp [Matrix.one_apply]
  | succ n ih =>
    simp only [pow_succ,Matrix.mul_apply]
    rw [sum_comm]
    simp only [← mul_sum,hr,mul_one]
    exact ih

theorem totalFlow (p z : Bool) (t : ℝ) (i : Node) :
    ∑ j, Predictor.flow (generator p z) t i j = 1 := by
  have hh := hasSum_sum (s:=univ) (fun j _ =>
    HistoricalSignalAudit.Occupation.entry (show (0:ℝ) < 1 by norm_num) (generator p z) i j t)
  simp_rw [← mul_sum,conservedTransition (total p z),mul_one,one_mul] at hh
  exact hh.unique (Predictor.poisson_sum _)

theorem nonexplosive {t : ℝ} (ht : 0 ≤ t) {S : Type} [Fintype S]
    {Q : Matrix S S ℝ} (hk : Predictor.Killed Q) :
    let a := ‖Q‖+1
    0 < a ∧ Predictor.Subkernel (Predictor.Step Q a) ∧
    HasSum (Predictor.poisson (a*t)) 1 ∧ HasSum (fun n => Predictor.poisson (a*t) n * n) (a*t) ∧
    HasSum (fun n => Predictor.poisson (a*t) n • Predictor.Step Q a ^ n) (Predictor.flow Q t) ∧
    (∀ i j, 0 ≤ Predictor.flow Q t i j) := by
  have hp : 0 < ‖Q‖+1 := by positivity
  exact ⟨hp,hk.uniform hp (fun i =>
    (Predictor.diagonal_le _ i).trans (lt_add_one _).le),Predictor.poisson_sum _,
    Predictor.poisson_mean _,Predictor.uniformization _ hp _,
    (hk.subkernel ht).nn⟩

end RenewableSelfRevision.HistoricalGradientAudit.Ledger
