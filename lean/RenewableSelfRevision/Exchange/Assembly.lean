import RenewableSelfRevision.Exchange.Script

namespace RenewableSelfRevision.Exchange.Ledger
open Finset

def pay (x : Cell) (d : ℕ) := {x with H := x.H - d}
def groupPrice (a b c : Op) :=
  prep a + (prep b + prep c) + (disposal a + (disposal b + disposal c))

theorem price_rule (a b c : Op) : debit (slot a b c) = groupPrice a b c := by
  simp [debit,build,clear,Fintype.sum_option,slot,groupPrice]

theorem shift (r : ℕ) (x y z : Cell) (a b c : Op) :
    advance r (slot x y z) (slot a b c) =
      slot (execute r (pay x (groupPrice a b c)) a) (execute r y b) (execute r z c) := by
  ext i
  cases i with
  | none => simp [advance,charged,price_rule,slot,pay]
  | some i => cases i <;> rfl

theorem caps (W L : ℕ) (x y z : Cell) :
    readyCap W L (slot x y z) ↔ cap W L x ∧ cap W L y ∧ cap W L z := by
  simp [readyCap,Option.forall,slot,and_comm]

theorem guard (r : ℕ) (x y z : Cell) (a b c : Op) :
    check r (slot x y z) (slot a b c) ↔
      ordinary a ∧ groupPrice a b c ≤ x.H ∧
      (0 < groupPrice a b c → ready x ∧ a = .idle) ∧
      allowed r (pay x (groupPrice a b c)) a ∧ allowed r y b ∧ allowed r z c := by
  simp only [check,Option.forall,Bool.forall_bool,charged,price_rule]
  simp [pay,slot,and_comm,and_left_comm,and_assoc]

def stockPair (H L : ℕ) := {active with H := H, L := L}

theorem six : ({5,4,3,2,1,0} : Finset (Fin 6)) = univ := by decide

variable {W L r H M : ℕ}

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem assembled (hh : 12 ≤ H) (hw : H+M ≤ W) (hl : H ≤ L) (hm : M ≤ L) :
    let x := slot (stockPair H M) blank blank
    feasible r W L x assembly ∧
    endState r x assembly = slot (stockPair (H-12) M) active active := by
  intro x
  simp only [x,assembly,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
    feasible,endState,buildOne,tests, Bool.false_eq_true,if_false,if_true,
    shift,guard,caps,groupPrice,prep,disposal]
  simp [allowed,ordinary,ready,cap,execute,pay,stockPair,active,blank,six,Nat.sub_sub]
  omega



def store (K : ℕ) := 3 * due K + reserve K
def H₀ (K : ℕ) (e : Bool) := high (due K) (reserve K) e
def L₀ (K : ℕ) (e : Bool) := low (due K) e
def loadedCell (K : ℕ) (e : Bool) (C : ℕ) := stockPair (H₀ K e-C) (L₀ K e)
def tested (K : ℕ) (e : Bool) :=
  slot (loadedCell K e 12) (loadedCell K e 1) (loadedCell K e 1)

variable {K : ℕ}

theorem setup_spec (hK : 17 ≤ K) (e : Bool) :
    feasible (due K) (capacity K) (store K) empty (setup K e) ∧
    endState (due K) empty (setup K e) = tested K e := by
  have hh : 12 ≤ H₀ K e ∧ H₀ K e+L₀ K e ≤ capacity K ∧ H₀ K e ≤ store K ∧ L₀ K e ≤ store K := by
    cases e <;> simp [H₀,L₀,high,low,store,capacity,due,reserve] <;> omega
  have hg := assembled (r := due K) hh.1 hh.2.1 hh.2.2.1 hh.2.2.2
  have hf : feasible (due K) (capacity K) (store K) empty [hostOnly (load K e)] := by
    simp [empty,hostOnly,load,feasible,shift,caps,guard,groupPrice,prep,disposal,execute,
      cap,ready,active,blank,ordinary,allowed,pay]
    exact ⟨hh.2.1,hh.2.2⟩
  have ht : endState (due K) empty [hostOnly (load K e)] =
      slot (stockPair (H₀ K e) (L₀ K e)) blank blank := by
    simp [empty,hostOnly,load,endState,shift,execute,pay,active,blank,H₀,L₀,stockPair]
  simp only [setup,append,end_append,ht,hg.2, hf,hg.1,true_and]
  change feasible _ _ _ _ [tests (.feed (H₀ K e) (L₀ K e)) (.feed (H₀ K e) (L₀ K e)),
    tests (.fee 1) (.fee 1)] ∧ endState _ _
      [tests (.feed (H₀ K e) (L₀ K e)) (.feed (H₀ K e) (L₀ K e)),
       tests (.fee 1) (.fee 1)] = _
  simp [tested,loadedCell,stockPair,feasible,endState,tests,guard,shift,caps,groupPrice,prep,
    disposal,allowed,ready,ordinary,execute,pay,active,blank,cap]
  omega



def cleaned (K : ℕ) (e : Bool) := slot (loadedCell K e 14) blank blank

theorem measured_spec (hK : 17 ≤ K) (e : Bool) (j : Option (Fin 3)) :
    feasible (due K) (capacity K) (store K) (tested K e) (assay e j ++ teardown) ∧
    endState (due K) (tested K e) (assay e j ++ teardown) = cleaned K e := by
  cases j with
  | none =>
    cases e <;> simp [assay,teardown,cleaned,tested,loadedCell,stockPair,H₀,L₀,high,low,
      feasible,endState,tests,guard,shift,caps,groupPrice,prep,disposal,allowed,ready,ordinary,
      execute,pay,active,blank,cap,store,capacity,due,reserve,Nat.sub_sub] <;> omega
  | some j =>
    have hh : 14 ≤ H₀ K e ∧ H₀ K e+L₀ K e+1 ≤ capacity K ∧ H₀ K e ≤ store K ∧
        L₀ K e+1 ≤ store K := by
      cases e <;> simp [H₀,L₀,high,low,store,capacity,due,reserve] <;> omega
    fin_cases j <;> simp [assay,probe,teardown,cleaned,tested,loadedCell,stockPair,feasible,
      endState,tests,guard,shift,caps,groupPrice,prep,disposal,allowed,ready,ordinary,
      execute,pay,active,blank,cap,Nat.sub_sub] <;> omega

theorem finish_spec (hK : 17 ≤ K) (e : Bool) :
    feasible (due K) (capacity K) (store K) (cleaned K e) (finish e) ∧
    endState (due K) (cleaned K e) (finish e) = empty := by
  cases e <;> simp [finish,empty,cleaned,loadedCell,stockPair,H₀,L₀,high,low,
    feasible,endState,hostOnly,guard,shift,caps,groupPrice,prep,disposal,allowed,ready,ordinary,
    execute,pay,active,blank,cap,store,capacity,due,reserve,Nat.sub_sub] <;> omega

theorem script_spec (hK : 17 ≤ K) (e : Bool) (j : Option (Fin 3)) :
    feasible (due K) (capacity K) (store K) empty (script K e j) ∧
    endState (due K) empty (script K e j) = empty := by
  obtain ⟨h₁,h₂⟩ := setup_spec hK e
  obtain ⟨h₃,h₄⟩ := measured_spec hK e j
  obtain ⟨h₅,h₆⟩ := finish_spec hK e
  have hpre : endState (due K) empty (setup K e ++ (assay e j ++ teardown)) = cleaned K e := by
    rw [end_append,h₂,h₄]
  rw [script,List.append_assoc (setup K e) (assay e j) teardown,append,hpre,end_append,hpre,
    append,h₂]
  exact ⟨⟨⟨h₁,h₃⟩,h₅⟩,h₆⟩


end RenewableSelfRevision.Exchange.Ledger

