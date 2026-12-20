import Std
namespace RenewableSelfRevision.HistoricalDynamics.Token

structure Core where
  e : Nat
  q : Nat
  c : Nat

structure Meter extends Core where
  b : Nat
  w : Nat
  f : Nat

inductive Event where
  | step (cost next z : Nat)
  | shock (j : Nat)

def Allowed (x : Core) (a : Event) : Prop :=
  0 < x.e ∧ 0 < x.q ∧ match a with
    | .shock j => j ≤ x.q
    | .step cost _ _ => cost < x.e

def physical (x : Meter) (a : Event) : Meter :=
  match a with
  | .shock j => ⟨⟨x.e,x.q-j,x.c⟩,x.b+j,x.w+j,x.f⟩
  | .step cost next z =>
    let e := x.e - cost
    if next = z then
      let g := min 2 (12 - e)
      let r := min 1 x.b
      ⟨⟨e+g,x.q+r,next⟩,x.b-r,x.w+cost+4-g-r,x.f+1⟩
    else ⟨⟨e-1,x.q-1,next⟩,x.b+1,x.w+cost+2,x.f⟩

def projected (x : Core) (a : Event) : Core :=
  match a with
  | .shock j => ⟨x.e,x.q-j,x.c⟩
  | .step cost next z =>
    if next = z then ⟨min 12 (x.e-cost+2),min 6 (x.q+1),next⟩
    else ⟨x.e-cost-1,x.q-1,next⟩

def Bound (x : Meter) := x.q + x.b = 6 ∧ x.e ≤ 12

def Balanced (x y : Meter) :=
  x.e + x.q + x.w + 4*y.f = y.e + y.q + y.w + 4*x.f

theorem single (x : Meter) (a : Event) (h : Bound x) (g : Allowed x.toCore a) :
    Bound (physical x a) ∧ Balanced x (physical x a) ∧
    (physical x a).toCore = projected x.toCore a ∧ x.w ≤ (physical x a).w := by
  rcases x with ⟨⟨e,q,c⟩,b,w,f⟩
  cases a with
  | shock j =>
    simp [Allowed,Bound,Balanced,physical,projected] at *
    omega
  | step k c' z =>
    by_cases h' : c' = z <;>
      simp [Allowed,Bound,Balanced,physical,projected,h'] at * <;> omega

theorem congruent (x : Meter) (as : List Event) (h : Bound x)
    (g : ∀ l a r, as = l ++ a::r → Allowed (l.foldl projected x.toCore) a) :
    Bound (as.foldl physical x) ∧ Balanced x (as.foldl physical x) ∧
    (as.foldl physical x).toCore = as.foldl projected x.toCore := by
  induction as generalizing x with
  | nil => exact ⟨h,rfl,rfl⟩
  | cons a t ih =>
    obtain ⟨hb,he,hp,_⟩ := single x a h (g [] a t rfl)
    obtain ⟨hb',he',hp'⟩ := ih (physical x a) hb (by
      intro l c r hl
      rw [hp]
      exact g (a::l) c r (by simp [hl]))
    exact ⟨hb',by rw [List.foldl_cons]; unfold Balanced at *; omega, by simpa [hp] using hp'⟩

def viability (shortcut μ d e q : Nat) : Bool × Bool :=
  (decide (μ ≤ 2 ∧ e > shortcut + d + (d+1)*μ ∧ q > d),
   decide (μ ≤ 2 ∧ e > 4 + d+1 + (d+2)*μ ∧ q > d+1))

theorem swaps :
    viability 6 0 0 6 2 = (false,true) ∧ viability 6 0 0 7 1 = (true,false) ∧
    viability 7 1 0 8 2 = (false,true) ∧ viability 7 1 0 9 1 = (true,false) ∧
    viability 6 0 0 5 1 = (false,false) ∧ viability 7 1 0 6 1 = (false,false) := by
  decide

def count (μ d : Nat) : Nat :=
  (((List.range 12).flatMap (fun i => (List.range 6).map fun j =>
    viability 6 μ d (i+1) (j+1))).filter fun v => v.1 || v.2).length

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem counts : (List.range 4).map (fun μ => (List.range 6).map (count μ)) =
    [[41,29,19,11,5,1], [30,15,4,0,0,0], [24,5,0,0,0,0], [0,0,0,0,0,0]] := by
  decide +kernel

theorem binary : (List.range 6).map (fun d => (7-d)*(6-d)) = [42,30,20,12,6,2] := by
  decide

end RenewableSelfRevision.HistoricalDynamics.Token
