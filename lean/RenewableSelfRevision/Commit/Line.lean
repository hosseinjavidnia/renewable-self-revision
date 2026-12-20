import RenewableSelfRevision.Chamber.Latch
import RenewableSelfRevision.Commit.Monitored
noncomputable section
namespace RenewableSelfRevision.Commit
open Filter Set Topology RenewableSelfRevision.Learning
open scoped RealInnerProductSpace

open RenewableSelfRevision.Chamber
namespace Line

abbrev J := Option Bool
abbrev Z := State Bool J
abbrev E := Event Bool J ℕ
abbrev S := Step Bool J ℕ
abbrev I := Bool × E
def cap (m : ℕ) : Capacity Bool J := ⟨2000,m,fun _ => 2,fun _ _ => 1,Set.univ⟩
def feeTable : Price Bool J ℕ :=
  ⟨fun _ _ => 1,fun _ => 1,fun _ => 1,1,1,1,fun _ => 1,1,1,1,1,
    fun k => k+1,fun _ => 0⟩
theorem charges : Charged feeTable := by constructor <;>intros <;>exact Nat.succ_pos _

def quickly (s : S) : Z := match s.e with
  | .reaction (.repair j) => {out feeTable s with
    damage := fun i => if i = j then s.src.damage j - 1 else s.src.damage i}
  | .reaction (.harm j) => {out feeTable s with
    damage := fun i => if i = j then s.src.damage j + 1 else s.src.damage i}
  | .reaction (.probe i b) => {out feeTable s with
    trial := fun j c => if (i,b) = (j,c) then s.src.trial j c + 1 else s.src.trial j c}
  | _ => out feeTable s

theorem equal (s : S) : quickly s = out feeTable s := by
  rcases s with ⟨x,c,e⟩
  rcases e with u|_
  · cases u <;>try rfl
    all_goals simp only [quickly,out,edit,react,State.mk.injEq,true_and,and_true]
    all_goals
      (funext i; rw [show (fun a b : J => Classical.propDecidable (a = b)) = (inferInstance : DecidableEq J) from Subsingleton.elim _ _,Function.update_apply])
  rfl

def check (x : Z) := x.work ≤ 2000 ∧ (∀ j, x.damage j ≤ 2) ∧
  (∀ i b, x.trial i b ≤ 1) ∧ x.occupied = 0

def starts (s : S) := check s.src ∧ (∀ i, s.src.damage i < 2) ∧
  s.src.active = some s.c ∧ enabled s.src s.e ∧
  cost feeTable s.c s.e ≤ s.src.work ∧ check (quickly s)

instance (x : Z) : Decidable (check x) := by unfold check;infer_instance
instance (x : Z) (e : E) : Decidable (enabled x e) := by
  rcases e with u|_
  · cases u <;>simp only [enabled,Chamber.guard] <;>infer_instance
  unfold enabled;infer_instance
instance (s : S) : Decidable (starts s) := by unfold starts;infer_instance

theorem file {x : Z} (h : check x) : Bounded (cap 0) x :=
  ⟨h.1,h.2.1,h.2.2.1,by simp [h.2.2.2,cap]⟩

theorem passes {s : S} (h : starts s) : Enabled (cap 0) feeTable s := by
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := h
  rw [equal] at h5
  exact ⟨file h0,⟨by rw [h2];rfl,fun _ _ => h1 _⟩,h2,h3,h4,file h5⟩

def expand (x : Z) : List I → List S
  | [] => []
  | (c,e)::w => ⟨x,c,e⟩ :: expand (quickly ⟨x,c,e⟩) w

def finish (x : Z) : List I → Z
  | [] => x
  | (c,e)::w => finish (quickly ⟨x,c,e⟩) w

def affordable (x : Z) : List I → Prop
  | [] => True
  | (c,e)::w => starts ⟨x,c,e⟩ ∧ affordable (quickly ⟨x,c,e⟩) w

instance (x : Z) (w : List I) : Decidable (affordable x w) := by
  induction w generalizing x with
  | nil => rw [affordable];infer_instance
  | cons a w ih =>
    rcases a with ⟨c,e⟩
    rw [affordable]
    exact @instDecidableAnd _ _ (inferInstanceAs (Decidable (starts _))) (ih _)

theorem legal {x : Z} {w : List I} (h : affordable x w) :
    Steps (cap 0) feeTable x (expand x w) (finish x w) := by
  induction w generalizing x with
  | nil => exact .nil _
  | cons a w ih =>
    rcases a with ⟨c,e⟩
    rw [affordable] at h
    rw [expand,finish]
    exact .cons (passes h.1) (by rw [←equal];exact ih h.2)

end Line
end RenewableSelfRevision.Commit
