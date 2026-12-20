import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import RenewableSelfRevision.Exchange.Cell
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring

namespace RenewableSelfRevision.Exchange.Ledger
open Finset

abbrev State := Slot → Cell
abbrev Input := Slot → Op

def readyCap (W L : ℕ) (x : State) := ∀ i, cap W L (x i)

def build (a : Input) := ∑ i, prep (a i)
def clear (a : Input) := ∑ i, disposal (a i)
def debit (a : Input) := build a + clear a
def ctrl (a : Input) := clear a + ∑ i, control (a i)
def merit (a : Input) := ∑ i, units (a i)
def held (x : State) := ∑ i, stock (x i)
def fresh (a : Input) := ∑ i, imports (a i)
def waste (x : State) (a : Input) := ∑ i, exports (x i) (a i)

def charged (x : State) (a : Input) : State
  | none => {x none with H := (x none).H-debit a}
  | some i => x (some i)

def advance (r : ℕ) (x : State) (a : Input) : State :=
  fun i => execute r (charged x a i) (a i)

def ordinary : Op → Prop
  | .fill _ _ | .clear _ | .probe | .impact _ => False
  | _ => True

def check (r : ℕ) (x : State) (a : Input) :=
  ordinary (a none) ∧ debit a ≤ (x none).H ∧
  (0 < debit a → ready (x none) ∧ a none = .idle) ∧
  ∀ i, allowed r (charged x a i) (a i)

def endState (r : ℕ) (x : State) : List Input → State
  | [] => x
  | a::as => endState r (advance r x a) as

def feasible (r W L : ℕ) (x : State) : List Input → Prop
  | [] => readyCap W L x
  | a::as => readyCap W L x ∧ check r x a ∧ feasible r W L (advance r x a) as

def trace (r : ℕ) (x : State) : List Input → List (State × Input)
  | [] => []
  | a::as => (x,a)::trace r (advance r x a) as

def total (r : ℕ) (x : State) (as : List Input) (f : State → Input → ℕ) :=
  ((trace r x as).map (fun p => f p.1 p.2)).sum

variable {r W L : ℕ} {a : Input} {x : State} {as : List Input}

theorem finite_cells (W L : ℕ) : Finite {x : Cell // cap W L x} := by
  let code : {x : Cell // cap W L x} → Finset (Fin 6) × Fin (L+1) × Fin (L+1) ×
      (Bool → Bool) × Bool := fun x => (x.val.z, ⟨x.val.H,Nat.lt_succ.mpr x.property.2.1⟩,
        ⟨x.val.L,Nat.lt_succ.mpr x.property.2.2⟩,x.val.damaged,x.val.failed)
  apply Finite.of_injective code
  rintro ⟨⟨z,h,l,d,f⟩,hc⟩ ⟨⟨u,i,j,e,g⟩,he⟩ hh
  simp [code, Fin.ext_iff] at hh
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := hh
  rfl

theorem finite_hardware (W L : ℕ) : Finite {x : State // readyCap W L x} := by
  haveI := finite_cells W L
  letI : Fintype {x : Cell // cap W L x} := Fintype.ofFinite _
  let code : {x : State // readyCap W L x} → Slot → {z : Cell // cap W L z} :=
    fun x i => ⟨x.val i,x.property i⟩
  exact Finite.of_injective code fun x y h => Subtype.ext (funext fun i =>
    congrArg Subtype.val (congrFun h i))

theorem before (h : check r x a) :
    held (charged x a) + debit a = held x ∧ waste (charged x a) a = waste x a ∧
    ∀ i, (charged x a i).z = (x i).z := by
  have h1 := h.2.1
  refine ⟨?_,?_,fun i => by cases i <;> rfl⟩
  · simp [held,Fintype.sum_option,charged,stock]
    omega
  · simp only [waste,Fintype.sum_option, charged]
    rcases Nat.eq_zero_or_pos (debit a) with h0|h0
    · simp [h0]
    · rw [(h.2.2.1 h0).2]
      rfl

theorem one (h : check r x a) :
    held (advance r x a) + waste x a + build a + ctrl a + r*merit a =
      held x + fresh a := by
  obtain ⟨h0,h1,_⟩ := before h
  have he := sum_congr (s₁:=univ) rfl (fun i _ => work (h.2.2.2 i))
  simp only [sum_add_distrib,←mul_sum] at he
  change held (advance r x a) + waste (charged x a) a + (∑ i,control (a i)) + r*merit a =
    held (charged x a) + fresh a at he
  unfold debit at h0
  unfold ctrl
  omega

theorem fuel (h : feasible r W L x as) :
    held (endState r x as) + total r x as waste + (as.map build).sum + (as.map ctrl).sum +
      r*(as.map merit).sum = held x + (as.map fresh).sum := by
  induction as generalizing x with
  | nil => simp [endState,total,trace]
  | cons a as ih =>
    have hh := ih h.2.2
    have hu := one h.2.1
    simp only [endState,total,trace,List.map_cons,List.sum_cons,mul_add] at hh ⊢
    omega

theorem mass (h : feasible r W L x as) (i : Slot) :
    (endState r x as i).z.card + total r x as (fun y a => materialOut (y i) (a i)) =
      (x i).z.card + (as.map (fun a => materialIn (a i))).sum := by
  induction as generalizing x with
  | nil => simp [endState,total,trace]
  | cons a as ih =>
    have hh := ih h.2.2
    have hu := material (h.2.1.2.2.2 i)
    have hz := (before h.2.1).2.2 i
    have ho : materialOut (charged x a i) (a i) = materialOut (x i) (a i) := by
      cases a i <;> simp [materialOut,hz]
    rw [ho,hz] at hu
    change (advance r x a i).z.card + _ = _ at hu
    simp only [endState,total,trace,List.map_cons,List.sum_cons] at hh ⊢
    omega



theorem accumulated {I : Type*} [Fintype I] (f : Input → I → ℕ) (as : List Input) :
    (as.map (fun a => ∑ i, f a i)).sum = ∑ i, (as.map (fun a => f a i)).sum := by
  induction as with
  | nil => simp
  | cons a as ih => simp only [List.map_cons,List.sum_cons,sum_add_distrib,ih]

theorem work_account (h : feasible r W L x as) :
    held (endState r x as) + total r x as waste + (as.map build).sum + (as.map ctrl).sum +
      r*∑ i, ((as.map (fun a => transfer (a i))).sum +
        (as.map (fun a => maintenance true (a i))).sum +
        (as.map (fun a => maintenance false (a i))).sum) = held x + (as.map fresh).sum := by
  rw [← fuel h]
  have hu (i : Slot) : (as.map (fun a => units (a i))).sum =
      (as.map (fun a => transfer (a i))).sum +
      (as.map (fun a => maintenance true (a i))).sum +
      (as.map (fun a => maintenance false (a i))).sum := by
    clear h
    induction as with
    | nil => rfl
    | cons a as ih =>
      simp only [List.map_cons,List.sum_cons,ih,debits (a i)]
      omega
  unfold merit
  rw [accumulated]
  simp only [hu]

theorem material_account (h : feasible r W L x as) (i : Bool)
    (hx : (x (some i)).z = ∅) :
    (endState r x as (some i)).z.card +
      total r x as (fun y a => materialOut (y (some i)) (a (some i))) =
      ∑ j : Fin 6, (as.map (fun a => channel j (a (some i)))).sum := by
  rw [mass h,hx,card_empty,zero_add]
  simp only [feeds]
  exact accumulated (fun a j => channel j (a (some i))) as

theorem host (h : feasible r W L x as) :
    (endState r x as none).z.card + total r x as (fun y a => materialOut (y none) (a none)) =
      (x none).z.card := by
  rw [mass h]
  have hz : (as.map (fun a => materialIn (a none))).sum = 0 := by
    induction as generalizing x with
    | nil => rfl
    | cons a as ih =>
      have hh := h.2.1.1
      rw [List.map_cons,List.sum_cons,ih h.2.2,add_zero]
      cases he : a none <;> simp [he,ordinary,materialIn] at hh ⊢
  rw [hz,add_zero]

theorem end_append (r : ℕ) (x : State) (as bs : List Input) :
    endState r x (as ++ bs) = endState r (endState r x as) bs := by
  induction as generalizing x with
  | nil => rfl
  | cons a as ih => exact ih _

theorem append {bs : List Input} :
    feasible r W L x (as ++ bs) ↔ feasible r W L x as ∧
      feasible r W L (endState r x as) bs := by
  induction as generalizing x with
  | nil =>
    cases bs with
    | nil => exact ⟨fun h => ⟨h,h⟩,fun h => h.1⟩
    | cons b bs => exact ⟨fun h => ⟨h.1,h⟩,fun h => h.2⟩
  | cons a as ih =>
    simp only [List.cons_append,feasible,ih,endState,and_assoc]

theorem prefix_run (h : feasible r W L x as) (n : ℕ) : feasible r W L x (as.take n) :=
  (append.mp (by rwa [List.take_append_drop] : feasible r W L x (as.take n ++ as.drop n))).1


end RenewableSelfRevision.Exchange.Ledger

