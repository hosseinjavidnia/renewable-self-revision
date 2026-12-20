import RenewableSelfRevision.Exchange.Mode
import RenewableSelfRevision.Exchange.Matched
import RenewableSelfRevision.Exchange.Witness

noncomputable section
namespace RenewableSelfRevision.Exchange
open Filter Topology Set Real Finset
open scoped Classical
open Ledger RenewableSelfRevision.Learning RenewableSelfRevision.Commit RenewableSelfRevision.Admission

def experiment : List Test := [some 0,some 1,some 2,none]

theorem fit_duration (n : ℕ) :
    ∃ t : ℝ, 0 < t ∧ n*t ≤ 1/5 := by
  refine ⟨1/(5*(n+1:ℝ)),by positivity,?_⟩
  field_simp
  linarith

theorem finite_choice (base price : ℕ) : ∀ᶠ K : ℕ in atTop,
    17 ≤ K ∧ base+price*digits K ≤ K ∧
    capacity K + 1 ≤ 2^digits K ∧ K < reserve K ∧ reserve K < due K := by
  filter_upwards [eventually_ge_atTop 17,logarithmic base price] with K hK hp
  exact ⟨hK,hp,(limits K).2.2.2,(limits K).1,(limits K).2.1⟩

theorem acquisition {K : ℕ} (hK : 17 ≤ K) (e : Bool) (p : Wiring) (D : Test → Clocks) :
    let l := history K e experiment ++ returnTo K e
    feasible (due K) (capacity K) (store K) empty l ∧
    endState (due K) empty l = slot (loadedCell K e 1) blank blank ∧
    0 < pathMass K e D experiment * (D none).input.chance ∧
    (∀ j z, z ≠ p (some j) → |observed K e p j z| < |observed K e p j (p (some j))|) ∧
    (∀ z, (∀ j, z ≠ p (some j)) ↔ z = p none) ∧
    ∀ a, (resolved K e (some a)).failed = true ↔ a ≠ e := by
  obtain ⟨h₁,h₂,h₃⟩ := return_paid hK e experiment D
  obtain ⟨hh,hc⟩ := identify_exact hK e p
  exact ⟨h₁,h₂,h₃,hh,hc,diagnosis hK e⟩

theorem compatible {x g : V} {R : ℝ → ℝ} {D : ℝ}
    (hR : HasDerivAt R D (x false)) (hD : 0 < D)
    {w : ℝ} (hw : 0 < w) (α : ℝ) :
    HasFDerivAt (protect R) (sketch (2*D)) x ∧
    (∀ z : V, sketch (2*D) z = 0 ↔ P z = z) ∧
    0 < w*(2*D)^2 ∧ protect R (x+P ((-α) • g)) = protect R x := by
  have hh := Commit.selection (show 0 < 2*D by positivity) hw
  exact ⟨protected_row hR,hh.2.2.1,hh.1,protected_invariant _ _ _ _⟩

/-- At the covered decision following acquisition the price of earlier tests
has already been spent. All guards on the new transaction still apply. -/
theorem joint (base price : ℕ) (D : Test → Clocks) (e : Bool) (p : Wiring)
    {g : V} (hg : sign e * g true < 0) :
    ∀ᶠ K : ℕ in atTop,
    let hist := history K e experiment ++ returnTo K e
    let x := pair 0 (start e)
    let α := 0.01 / |g true|
    let d := P ((-α) • g)
    base+price*digits K ≤ K ∧
    feasible (due K) (capacity K) (store K) empty hist ∧
    0 < pathMass K e D experiment * (D none).input.chance ∧
    (∀ j z, z ≠ p (some j) → |observed K e p j z| < |observed K e p j (p (some j))|) ∧
    0 < α ∧ target (cover 0.001 0.1 1 10) id e x < 0.95 ∧
    0.9588 < target (cover 0.001 0.2 1 10) id e (x+d) ∧
    ∀ C ≤ K, atGuard (due K) (reserve K) C e e ∧
      ∀ i, (1+margins (capacity K) (residual (due K) (reserve K) C e) i)⁻¹ < 10/11 := by
  filter_upwards [finite_choice base price] with K h
  obtain ⟨hf,_,hp,hw,_⟩ := acquisition h.1 e p D
  obtain ⟨hα,hb,hu⟩ := projected_witness e hg (l:=0.2) (a:=0.1)
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h.2.1,hf,hp,hw,hα,hb,hu,fun _ hc => ⟨(all_guards hc e e).1.mpr rfl,
    fun i => (all_margins hc e i).2.2⟩⟩


def returnBill (K C : ℕ) (e : Bool) :=
  [hostOnly (load K e),hostOnly (if C = 0 then .idle else .fee C)]

theorem charged_return {K C : ℕ} (hK : 17 ≤ K) (hc : C ≤ K)
    (e : Bool) (D : Test → Clocks) :
    let l := history K e experiment ++ returnBill K C e
    feasible (due K) (capacity K) (store K) empty l ∧
    endState (due K) empty l = slot (loadedCell K e C) blank blank ∧
    atGuard (due K) (reserve K) C e e := by
  intro l
  obtain ⟨h₁,h₂,_⟩ := finite_history hK e D experiment
  unfold l
  rw [append,end_append,h₂]
  refine ⟨⟨h₁,?_⟩,?_,(all_guards hc e e).1.mpr rfl⟩
  · cases e <;> by_cases hz : C=0 <;> simp [returnBill,hz,hostOnly,load,feasible,empty,Ledger.shift,
      Ledger.guard,caps,Ledger.cap,ready,ordinary,allowed,groupPrice,prep,disposal,execute,pay,
      Ledger.active,blank,high,low,store,capacity,due,reserve] <;> omega
  · by_cases hz : C=0 <;> simp [returnBill,hz,hostOnly,load,endState,empty,Ledger.shift,groupPrice,
      prep,disposal,execute,pay,loadedCell,H₀,L₀,stockPair,Ledger.active,blank]

theorem constructor_balance {r W L : ℕ} {l : List Input}
    (h : feasible r W L empty l) :
    let x := endState r empty l none
    let waste := total r empty l (fun y a => materialOut (y none) (a none))
    4 ≤ x.z.card ∧ (x.z.card-4)+waste = 2 := by
  let fixed : Finset (Fin 6) := {0,1,4,5}
  have hh {l : List Input} {x : State} (h : feasible r W L x l)
      (hx : fixed ⊆ (x none).z) : fixed ⊆ (endState r x l none).z := by
    induction l generalizing x with
    | nil => exact hx
    | cons a l ih =>
      apply ih h.2.2
      have hg := h.2.1.1
      rw [advance]
      cases ha : a none <;> simp only [ha,ordinary] at hg <;> try contradiction
      all_goals first | exact hx | skip
      · rename_i i;cases i <;> exact hx
      · rename_i i
        intro j hj
        have hn : constructorSite i ∉ fixed := by cases i <;> decide
        exact mem_erase.mpr ⟨ne_of_mem_of_not_mem hj hn,hx hj⟩
  have hc : 4 ≤ (endState r empty l none).z.card :=
    (show fixed.card = 4 by decide) ▸ card_le_card (hh h (subset_univ _))
  have hm := Ledger.host h
  have hi : (empty none).z.card = 6 := by decide
  intro x waste
  unfold x waste
  exact ⟨hc,by omega⟩


end RenewableSelfRevision.Exchange

