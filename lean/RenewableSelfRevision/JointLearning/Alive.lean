import RenewableSelfRevision.JointLearning.Slots
import RenewableSelfRevision.JointLearning.Shared
import RenewableSelfRevision.JointLearning.History

noncomputable section
namespace RenewableSelfRevision.JointLearning
open Filter Topology Set Real Finset
open scoped Classical
open RenewableSelfRevision.Learning RenewableSelfRevision.Commit RenewableSelfRevision.Predictor
open RenewableSelfRevision.Response.Ledger RenewableSelfRevision.Response.Matched
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I] {n : ℕ} {δ : ℝ} {C : ℤ}

structure Ended (C : ℤ) where
  z : Occupied
  work : ℤ
  dead : Bool
  shell : z.shell = 1
  bounds : 0 ≤ work ∧ work ≤ C

def Ended.state (s : Ended C) := station C s.z s.work s.dead

structure Exposure (C : ℤ) (W : Window X Y) where
  finish : X → Ended C
  live : X → List Leg
  localSupport : ∀ x, 0 < W.density x → W.enters x →
    ∃ l, Run C limit (assay_work C) l (finish x).state

omit [Fintype Y] in
theorem single_slot (hC : 8 ≤ C) (W : Window X Y) (P : Exposure C W)
    (b : Bool) {x : X} (hx : 0 < W.density x) (he : W.enters x) :
    ∃ l m r, Run C limit (ready_work C)
      (l++m++Response.Ledger.log (P.finish x).state closeTape++r) (ready_work C) ∧
    Run C limit (ready_work C) l (assay_work C) ∧
    Run C limit (assay_work C) m (P.finish x).state ∧
    (∃ h t, let u := station (C-4) operative (C-2)
      l=h++Response.Ledger.log u (variant b)++t ∧
        N (Response.Ledger.log u (variant b)) true .promote = if b then 1 else 0) := by
  obtain ⟨l,r,h₁,h₂⟩ := funded_setup hC b
  obtain ⟨m,hm⟩ := P.localSupport x hx he
  obtain ⟨t,ht,_⟩ := close_any hC (P.finish x).shell
    (P.finish x).bounds.1 (P.finish x).bounds.2 (P.finish x).dead
  exact ⟨_,m,t,by rw [List.append_assoc _ _ t];exact connect (connect h₁ hm) ht,h₁,hm,
    l,r,rfl,h₂⟩

def book (W : Window X Y) (v : I → Y → ℝ) (x : Fin n → X) (k : ℕ) (i : I) :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k), v i (W.report (x j))

omit [Fintype Y] [Fintype I] in
theorem record (W : Window X Y) (v : I → Y → ℝ) (x : Fin n → X)
    (j : Fin n) (i : I) :
    book W v x (j.val+1) i = book W v x j.val i + v i (W.report (x j)) := by
  have hh : univ.filter (fun b : Fin n => b.val < j.val+1) =
      insert j (univ.filter (fun b : Fin n => b.val < j.val)) := by
    ext b; simp [Fin.ext_iff];omega
  rw [book,hh,sum_insert (by simp),add_comm]
  rfl

theorem retained_reports (hC : 8 ≤ C) (W : Window X Y) (P : Exposure C W)
    (hw : 0 < W.entry) (b : Bool)
    (v : I → Y → ℝ) (hv : ∀ i j, |v i j| ≤ 1) (hn : 0 < n) (ha : δ ∈ Ioc (0:ℝ) 1)
    (he : Fintype.card I*δ < 1) :
    ∃ x : Fin n → X, 0 < ∏ j, W.density (x j)*readyMass (P.live (x j)) ∧
      (∀ j, W.enters (x j)) ∧
      (∀ i, book W v x 0 i = 0 ∧
        |book W v x n i/n - expectation W.marked (v i)| ≤ radius δ n) ∧
      (∀ i j, book W v x ((j : Fin n).val+1) i =
        book W v x j.val i + v i (W.report (x j))) ∧
      (∀ j, ∃ l m r : List Frame, Run C limit (ready_work C)
        (l++m++Response.Ledger.log (P.finish (x j)).state closeTape++r) (ready_work C) ∧
        Run C limit (ready_work C) l (assay_work C) ∧
        Run C limit (assay_work C) m (P.finish (x j)).state ∧
        (∃ h t, l = h++Response.Ledger.log (station (C-4) operative (C-2)) (variant b)++t)) := by
  obtain ⟨x,hx,hx',hi⟩ := realised_together W hw v hv hn ha he
  have hp (j : Fin n) : 0 < W.density (x j) := by
    refine (W.law.nn _).lt_of_ne (Ne.symm (fun h => hx.ne' ?_))
    exact prod_eq_zero (mem_univ j) h
  refine ⟨x,prod_pos (fun j _ => mul_pos (hp j) (path_mass _).1),hx',?_,
    fun i j => record W v x j i,?_⟩
  · intro i
    refine ⟨by simp [book],?_⟩
    simpa [book,loss,Fin.isLt] using hi i
  intro j
  obtain ⟨l,m,r,hl,hm,hr,h,t,he',_⟩ := single_slot hC W P b (hp j) (hx' j)
  exact ⟨l,m,r,hl,hm,hr,h,t,he'⟩

end RenewableSelfRevision.JointLearning

