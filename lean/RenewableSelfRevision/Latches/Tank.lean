import RenewableSelfRevision.Latches.Accuracy

noncomputable section
namespace RenewableSelfRevision.Latches
open Filter Set Topology RenewableSelfRevision.Learning

structure Tank where
  W : ℕ
  a : ℕ
  b : ℕ
  reserve : a+b ≤ W

namespace Tank
variable (B : Tank)

abbrev Stock := Fin (B.W+1)
abbrev State := Option (Bool × Bool × B.Stock)

def full : B.Stock := ⟨B.W,by omega⟩
def spend (w : B.Stock) (n : ℕ) : B.Stock := ⟨w.val-n,by omega⟩
def fill (w : B.Stock) : B.Stock := ⟨min B.W (w.val+1),by omega⟩
def startState : B.State := some (true,true,B.full)
def values (i : Fin 4) : B.State → ℝ
  | none => -1
  | some (l,r,w) => ![((w.val:ℝ)+1)/(B.W+2),1,
      if l then 1/2 else 1,if r then 1/2 else 1] i

def owes (l r : Bool) := (if l then B.a else 0)+(if r then B.b else 0)

/-- If both possible repair costs are reserved, the first to ring cannot
disable the other. The only other store event is a positive reload. -/
theorem invariant (l r : Bool) (w : B.Stock) (h : B.owes l r ≤ w.val) :
    B.owes l r ≤ (B.fill w).val ∧
    (l = true → B.a ≤ w.val ∧ B.owes false r ≤ (B.spend w B.a).val) ∧
    (r = true → B.b ≤ w.val ∧ B.owes l false ≤ (B.spend w B.b).val) := by
  cases l <;> cases r <;> simp [owes,fill,spend] at h ⊢ <;> omega

def rateTable (r k h d : ℝ) : Rates := ⟨B.W,B.a,B.b,r,k,h,d⟩

def jump (x y : B.State) : (B.State → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj y : (B.State → ℝ) →L[ℝ] ℝ) - (ContinuousLinearMap.proj x : (B.State → ℝ) →L[ℝ] ℝ)

def row (r k h d g : ℝ) : B.State → ((B.State → ℝ) →L[ℝ] ℝ)
  | none => 0
  | some (l,u,w) =>
    let x := some (l,u,w)
    let death := d+(if l then h else 0)+(if u then h else 0)
    (if l ∧ B.a ≤ w.val then r • B.jump x (some (false,u,B.spend w B.a)) else 0) +
    (if u ∧ B.b ≤ w.val then k • B.jump x (some (l,false,B.spend w B.b)) else 0) +
    death • B.jump x none +
    (if w.val < B.W then g • B.jump x (some (l,u,B.fill w)) else 0)

def dynamics (r k h d g : ℝ) : Gen B.State := ContinuousLinearMap.pi (B.row r k h d g)

def leftState : B.State := some (false,true,B.spend B.full B.a)
def rightState : B.State := some (true,false,B.spend B.full B.b)

theorem initial (r k h d g : ℝ) (f : B.State → ℝ) :
    B.dynamics r k h d g f B.startState =
    r*(f B.leftState-f B.startState) + k*(f B.rightState-f B.startState) +
    (2*h+d)*(f none-f B.startState) := by
  have ha : B.a ≤ B.W := by have := B.reserve;omega
  have hb : B.b ≤ B.W := by have := B.reserve;omega
  simp [dynamics,row,startState,leftState,rightState,full,ha,hb,jump]
  left; ring

theorem affine (r k h d g α β x : ℝ) :
    B.dynamics (r+x*α) (k+x*β) h d g =
      B.dynamics r k h d g + x • B.dynamics α β 0 0 0 := by
  ext f i
  rcases i with _|⟨l,u,w⟩
  · simp [dynamics,row]
  simp only [dynamics,ContinuousLinearMap.pi_apply,ContinuousLinearMap.add_apply,
     ContinuousLinearMap.smul_apply,Pi.add_apply,Pi.smul_apply,row]
  split_ifs <;> simp <;> ring

def model (r k h d g α β : ℝ) : TwoDamage B.State (B.rateTable r k h d) α β where
  v := B.values
  x := B.startState
  y := B.leftState
  z := B.rightState
  dead := none
  vx i := by simp [values,startState,start,rateTable,full]
  vy i := by
    have ha : B.a ≤ B.W := by have := B.reserve;omega
    simp [values,leftState,repair1,rateTable,full,spend,Nat.cast_sub ha]
  vz i := by
    have hb : B.b ≤ B.W := by have := B.reserve;omega
    simp [values,rightState,repair2,rateTable,full,spend,Nat.cast_sub hb]
  vd _ := rfl
  Q := B.dynamics r k h d g
  R := B.dynamics α β 0 0 0
  dynamics := B.initial r k h d g
  direction f := by simpa using B.initial α β 0 0 0 f

end Tank
end RenewableSelfRevision.Latches
