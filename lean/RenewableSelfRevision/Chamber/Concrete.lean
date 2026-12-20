import RenewableSelfRevision.Chamber.Family

/-! Payment, occupancy, damage, monitoring and completion in the
specified two-type system. -/
noncomputable section
namespace RenewableSelfRevision.Chamber
open scoped Classical
variable {I J O : Type}
namespace TestRun

theorem cons_step {x y : Z} {s : Entry} {w : List Entry} :
    Steps bounds price x (s::w) y ↔
      x = s.src ∧ Enabled bounds price s ∧ Steps bounds price (out price s) w y := by
  constructor
  · intro h
    cases h with
    | cons h ht => exact ⟨rfl,h,ht⟩
  rintro ⟨rfl,h,ht⟩
  exact .cons h ht

theorem nil_step {x y : Z} : Steps bounds price x [] y ↔ x = y := by
  constructor
  · intro h
    cases h; rfl
  rintro rfl
  exact .nil _

theorem on {s : Entry} :
    Enabled bounds price s ↔ Bounded bounds s.src ∧ Live bounds s.src ∧
      s.src.active = some s.c ∧ enabled s.src s.e ∧ cost price s.c s.e ≤ s.src.work ∧
      Bounded bounds (out price s) := by
  exact ⟨fun h => ⟨h.initial,h.live,h.token,h.enabledFrom,h.funded,h.fit⟩,
    fun ⟨a,b,c,d,e,f⟩ => ⟨a,b,c,d,e,f⟩⟩

theorem before_paid (c : Bool) : Steps bounds price (readySet c) (before c) (prepared c) := by
  simp only [before,cons_step,nil_step,on]
  cases c <;> simp [readySet,prepared,Bounded,bounds,
    Live,cell,out,edit,react,price,enabled,guard,cost,fee,input,slots,funext_iff,
    Bool.forall_bool]

theorem fixed_paid (c : Bool) :
    Steps bounds price (prepared c) [move c,fixDuty (!c)] (moved (!c) 2 0) := by
  simp only [cons_step,nil_step,on]
  cases c <;> simp [move,fixDuty,installed,prepared,Bounded,bounds,
    Live,cell,moved,out,edit,react,price,enabled,guard,cost,fee,input,slots,funext_iff,
    Bool.forall_bool]

theorem restored_paid (c : Bool) :
    Steps bounds price (moved c 2 0) [rebuild c] (target c) := by
  simp only [cons_step,nil_step,on]
  cases c <;> simp [rebuild,target,Bounded,bounds,Live,cell,moved,out,edit,
    react,price,enabled,guard,cost,fee,input,slots,funext_iff]

theorem recovery_paid (c : Bool) :
    Steps bounds price (target c) (recover c) (readySet c) := by
  simp only [recover,cons_step,nil_step,on]
  simp [target,readySet,Bounded,bounds,
    Live,cell,out,edit,react,enabled,guard,cost,fee,input,slots,funext_iff]

theorem all_paid (c : Bool) :
    Steps bounds price (readySet c) (cycle c) (readySet (!c)) :=
  (((before_paid c).append (fixed_paid c)).append (restored_paid (!c))).append (recovery_paid (!c))

end TestRun
end RenewableSelfRevision.Chamber
