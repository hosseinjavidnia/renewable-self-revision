import RenewableSelfRevision.Exchange.Probe
import RenewableSelfRevision.Response.Matched

noncomputable section
namespace RenewableSelfRevision.Exchange.Ledger
open Finset
open RenewableSelfRevision.Response.Matched Real Set

abbrev Test := Option (Fin 3)

def history (K : ℕ) (e : Bool) (l : List Test) :=
  l.flatMap (fun j => script K e j)

structure Clocks where
  u : ℝ
  l : ℝ
  h : ℝ
  k : ℝ
  p : ℝ
  input : Leg
  preparation : Bool → Fin 6 → Leg
  disposal : Bool → Leg
  readout : Leg
  active : 0 < u ∧ 0 ≤ l ∧ 0 < h ∧ 0 < k ∧ p ∈ Ioo (0:ℝ) 1

/-- Count a successful completion of each required positive-rate jump
in its own paid window. The inter-test and waiting exposures enter each Leg. -/
def legs (D : Clocks) : List Leg :=
  [D.input] ++ (List.finRange 6).map (D.preparation true) ++
    (List.finRange 6).map (D.preparation false) ++
    [D.input,D.input,D.readout,D.disposal true,D.disposal false]

def cycleMass (D : Clocks) (K : ℕ) (e : Bool) (j : Test) : ℝ :=
  readyMass (legs D) *
  (if j = none then factor D.u D.l D.h D.k else exp (-(D.u*D.l)))^2 *
  alive (H₀ K e) (L₀ K e) (due K) 15 D.u D.l D.h D.k D.p

def pathMass (K : ℕ) (e : Bool) (D : Test → Clocks) (l : List Test) :=
  (l.map (fun j => cycleMass (D j) K e j)).prod

variable {K : ℕ}

theorem win (hK : 17 ≤ K) (e : Bool) (j : Test) (D : Clocks) :
    cycleMass D K e j ∈ Ioo (0:ℝ) 1 := by
  obtain ⟨hu,hl,hh,hk,hp⟩ := D.active
  have hm := path_mass (legs D)
  have hc : 15 ≤ reserve K := by unfold reserve; omega
  have hs := ordinary_mem (limits K).2.1 hc hu hl hh hk hp e
  have he : (if j = none then factor D.u D.l D.h D.k else exp (-(D.u*D.l))) ∈
      Ioc (0:ℝ) 1 := by
    split
    · exact Ioo_subset_Ioc_self (factor_mem hu hl hh hk)
    · exact ⟨exp_pos _,exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hu.le hl))⟩
  have ht := mul_pos hm.1 (pow_pos he.1 2)
  have hd := mul_le_one₀ hm.2 (sq_nonneg _) (pow_le_one₀ he.1.le he.2 (n:=2))
  exact ⟨mul_pos ht hs.1,(mul_lt_of_lt_one_right ht hs.2).trans_le hd⟩

theorem finite_history (hK : 17 ≤ K) (e : Bool) (D : Test → Clocks) (l : List Test) :
    feasible (due K) (capacity K) (store K) empty (history K e l) ∧
    endState (due K) empty (history K e l) = empty ∧
    (history K e l |>.map build).sum = l.length*12 ∧
    (history K e l |>.map ctrl).sum = l.length*5 ∧
    pathMass K e D l ∈ Ioc (0:ℝ) 1 := by
  induction l with
  | nil => simp [history,endState,feasible,empty,caps,cap,active,blank,pathMass]
  | cons j l ih =>
    obtain ⟨h₁,h₂⟩ := script_spec hK e j
    obtain ⟨h₃,h₄⟩ := paid K e j
    have hh := win hK e j (D j)
    rw [show history K e (j::l) = script K e j ++ history K e l by simp [history],
      append,end_append,h₂,List.map_append,List.map_append,List.sum_append,List.sum_append,
      h₃,h₄,ih.2.2.1,ih.2.2.2.1,List.length_cons,pathMass,List.map_cons,List.prod_cons]
    have ht := ih.2.2.2.2
    exact ⟨⟨h₁,ih.1⟩,ih.2.1,by omega,by omega,mul_pos hh.1 ht.1,
      mul_le_one₀ hh.2.le ht.1.le ht.2⟩

def returnTo (K : ℕ) (e : Bool) := [hostOnly (load K e),hostOnly (.fee 1)]

theorem return_paid (hK : 17 ≤ K) (e : Bool) (l : List Test) (D : Test → Clocks) :
    let s := history K e l ++ returnTo K e
    feasible (due K) (capacity K) (store K) empty s ∧
    endState (due K) empty s = slot (loadedCell K e 1) blank blank ∧
    0 < pathMass K e D l * (D none).input.chance := by
  intro s
  obtain ⟨h₁,h₂,_,_,hp⟩ := finite_history hK e D l
  unfold s
  rw [append,end_append,h₂]
  refine ⟨⟨h₁,?_⟩,?_,mul_pos hp.1 (D none).input.positive.1⟩
  · cases e <;> simp [returnTo,hostOnly,load,feasible,empty,shift,guard,caps,cap,ready,
      ordinary,allowed,groupPrice,prep,disposal,execute,pay,active,blank,high,low,
      store,capacity,due,reserve] <;> omega
  · simp [returnTo,hostOnly,load,endState,empty,shift,groupPrice,prep,disposal,execute,pay,
      loadedCell,H₀,L₀,stockPair,active,blank]

theorem same_state (hK : 17 ≤ K) (e : Bool) (l : List Test) (D : Test → Clocks) (i : Bool) :
    endState (due K) empty (history K e l ++ returnTo K e) none =
      endState (due K) empty (setup K e) (some i) := by
  rw [(return_paid hK e l D).2.1,(setup_spec hK e).2]
  cases i <;> rfl


theorem no_uniform (hK : 17 ≤ K) (e : Bool) (D : Test → Clocks) (j : Test) :
    Filter.Tendsto (fun n => pathMass K e D (List.replicate n j))
      Filter.atTop (nhds (0:ℝ)) := by
  have hh := win hK e j (D j)
  simp only [pathMass,List.map_replicate,List.prod_replicate]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one hh.1.le hh.2

theorem balanced_run (hK : 17 ≤ K) (e : Bool) (D : Test → Clocks) (l : List Test) (n : ℕ) :
    let s := (history K e l ++ returnTo K e).take n
    let x := endState (due K) empty s
    held x + total (due K) empty s waste + (s.map build).sum + (s.map ctrl).sum +
      due K*∑ i, ((s.map (fun a => transfer (a i))).sum +
        (s.map (fun a => maintenance true (a i))).sum +
        (s.map (fun a => maintenance false (a i))).sum) = (s.map fresh).sum ∧
    (∀ i, (x (some i)).z.card +
      total (due K) empty s (fun y a => materialOut (y (some i)) (a (some i))) =
      ∑ j : Fin 6, (s.map (fun a => channel j (a (some i)))).sum) ∧
    (x none).z.card + total (due K) empty s (fun y a => materialOut (y none) (a none)) = 6 := by
  intro s x
  have he := prefix_run (return_paid hK e l D).1 n
  have h₀ : held empty = 0 := by decide
  exact ⟨(work_account he).trans (by rw [h₀,zero_add]),fun i =>
    material_account he i (by cases i <;> rfl),(host he).trans (by decide)⟩


end RenewableSelfRevision.Exchange.Ledger
