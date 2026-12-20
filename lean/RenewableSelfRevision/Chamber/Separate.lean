import RenewableSelfRevision.Chamber.Operating

/-! Separation by rate perturbations at fixed work capacity and fixed
guard rules. The same incoming type serves throughout reconstruction. -/
noncomputable section
namespace RenewableSelfRevision.Chamber
open scoped Classical
variable {I J O : Type}
namespace TestRun

def keep (c : Bool) : List Entry :=
  [⟨readySet c,c,.reaction .decay⟩,
   ⟨cell c 8 1 none false,c,.reaction (.repair ())⟩,
   ⟨cell c 7 0 none false,c,.reaction .rebuild⟩,
   ⟨cell c 5 0,c,.reaction .input⟩,
   ⟨cell c 6 0,c,.reaction .input⟩,
   ⟨cell c 7 0,c,.reaction .input⟩,
   ⟨cell c 8 0,c,.reaction (.harm ())⟩]

theorem reconstruction (c e : Bool) {g : ℝ} (hg : 0 < g) :
    runs (clocks e 0 g) (readySet c) (keep c) (readySet c) ∧
    tally built (keep c) = 1 ∧ tally promoted (keep c) = 0 ∧
    ∀ s ∈ keep c, s.c = c := by
  refine ⟨⟨?_,?_⟩,rfl,rfl,?_⟩
  · simp only [keep,cons_step,nil_step,on]
    simp [readySet,Bounded,bounds,Live,cell,out,edit,react,price,enabled,
      guard,cost,fee,input,slots,funext_iff]
  · simp [keep,rated,rate,action,clocks,hg,cat_pos]
  simp [keep]

theorem zero_copy (e : Bool) (g : ℝ) (s : Entry) (u : Command) {i : Bool}
    (h : s.e = .reaction (.copy i)) :
    ¬ rated (clocks e 0 g) s ∧ rate mix (clocks e 0 g) u s.c (.copy i) = 0 := by
  simp [rated,h,rate,clocks,action]

theorem cannot_stage (e : Bool) (g : ℝ) (x : Z) :
    ¬ canStage bounds price mix (clocks e 0 g) x := by
  rintro ⟨i,hi⟩
  obtain ⟨j,_,hj⟩ := hazard_pos _ _ _ hi
  simp [rate,clocks] at hj

theorem no_restore (e : Bool) (b : ℝ) {x y : Z} {w : List Entry}
    (h : runs (clocks e b 0) x w y) (ht : contains promoted w) : y.kit = false := by
  by_contra hb
  obtain ⟨a,r,s,u,v,i,hw,_,_,_,hu,_⟩ :=
    irreversible_boundary h.1 ht (Bool.eq_true_of_not_eq_false hb)
  have he := h.2 u (by simp [hw])
  simp [rated,hu,rate,clocks] at he

theorem one_change (c e : Bool) {b : ℝ} (hb : 0 < b) :
    runs (clocks e b 0) (readySet c) (change c) (moved (!c) 2 0) ∧
    contains promoted (change c) ∧ (moved (!c) 2 0).active = some (!c) ∧
    Live bounds (moved (!c) 2 0) := by
  exact ⟨rates_change c e hb,⟨move c,by simp [change],rfl⟩,rfl,by simp [Live,bounds,moved]⟩

theorem rebuilding_not_opening (c e : Bool) {b g a t : ℝ} (hb : 0 < b) (hg : 0 < g)
    (ha : 0 < a) (ht : 0 < t) :
    0 < weight (clocks e b g) a t (complete c) ∧
    (target (!c)).kit = true ∧ Live bounds (target (!c)) ∧
    ¬ canStage bounds price mix (clocks e b g) (target (!c)) ∧
    0 < weight (clocks e b g) a t (cycle c) ∧
    canStage bounds price mix (clocks e b g) (readySet (!c)) := by
  obtain ⟨hk,_,_,hl,hn⟩ := insufficient (!c) e b g
  exact ⟨weight_pos ha ht (rates_complete c e hb hg),hk,hl,hn,
    weight_pos ha ht (rates_cycle c e hb hg),enough _ _ hb⟩

end TestRun
end RenewableSelfRevision.Chamber
