import RenewableSelfRevision.Response.Shell

namespace RenewableSelfRevision.JointLearning
open RenewableSelfRevision.Response.Ledger

def station (h : ℤ) (z : Occupied) (w : ℤ) (dead : Bool := false) : State :=
  fun i => if i then ⟨z,w,0,dead⟩ else ⟨⟨0,1,1,0,1,0⟩,h,1,false⟩

variable {W h w : ℤ} {x y z : State} {u v : List Frame}

theorem connect (hx : Run W limit x u y) (hy : Run W limit y v z) :
    Run W limit x (u++v) z := by
  induction hx with
  | start => exact hy
  | more he _ ih => exact .more he (ih hy)

theorem fill_shell (n : ℕ) {z : Occupied} (hz : z.shell = 1)
    (hh : 0 ≤ h) (hh' : h ≤ W) (hw : 0 ≤ w) (hw' : w + n ≤ W) :
    Run W limit (station h z w)
      (log (station h z w) (List.replicate n (pair idle fuel)))
      (station h z (w+n)) := by
  induction n generalizing w with
  | zero =>
    simp only [List.replicate_zero,log,Nat.cast_zero,add_zero]
    apply Run.start
    intro i
    cases i <;> simp [cap,limit,station,hh,hh',hw];omega
  | succ n ih =>
    rw [List.replicate_succ,log]
    have he : advance (station h z w) (pair idle fuel) = station h z (w+1) := by
      funext i;cases i <;> simp [advance,station,pair,fuel,idle,apply,step]
    refine Run.more (checked ?_) ?_
    · simp [checks,cap,Bool.forall_bool,station,limit,idle,pair,fuel,ready,advance,apply,
        step,ordinary,hz,hh,hh'];omega
    rw [he,show w+↑(n+1) = w+1+(n:ℤ) by omega]
    exact ih (by omega) (by omega)

theorem fill_host (n : ℕ) {z : Occupied}
    (hh : 0 ≤ h) (hh' : h+n ≤ W) (hw : 0 ≤ w) (hw' : w ≤ W) :
    Run W limit (station h z w)
      (log (station h z w) (List.replicate n (pair fuel idle)))
      (station (h+n) z w) := by
  induction n generalizing h with
  | zero =>
    simp only [List.replicate_zero,log,Nat.cast_zero,add_zero]
    apply Run.start
    intro i
    cases i <;> simp [cap,limit,station,hw,hw',hh];omega
  | succ n ih =>
    rw [List.replicate_succ,log]
    have he : advance (station h z w) (pair fuel idle) = station (h+1) z w := by
      funext i;cases i <;> simp [advance,station,pair,fuel,idle,apply,step]
    refine Run.more (checked ?_) ?_
    · simp [checks,cap,Bool.forall_bool,station,limit,idle,pair,fuel,ready,advance,apply,
        step,ordinary,hw,hw'];omega
    rw [he,show h+↑(n+1) = h+1+(n:ℤ) by omega]
    exact ih (by omega) (by omega)




def shell : Occupied := ⟨1,0,0,0,0,0⟩
def operative : Occupied := ⟨1,1,1,0,1,0⟩
def staged : Occupied := ⟨1,1,1,1,1,1⟩

def ready_work (W : ℤ) := station W blank 0
def assay_work (W : ℤ) := station W staged (W-2)

def copyTape : List Input :=
  [starter .copy,pair (tickWork .none 2) (tickWork .prepare 0),
    pair idle (tickWork .renew 2)]

def variant (opposite : Bool) : List Input :=
  (if opposite then [pair idle (tickWork .build 1),pair idle (tickWork .promote 1),
    pair idle (tickWork .renew 2)] else []) ++ [pair idle {idle with learn:=1}]

def setup (opposite : Bool) : ℕ := if opposite then 5 else 1

def stageTape : List Input :=
  [pair idle (tickWork .build 1),pair idle (tickWork .load 1)]

theorem opening (hW : 8 ≤ W) :
    ∃ l, Run W limit (ready_work W) l (station (W-4) operative (W-2)) := by
  have he : Run W limit (ready_work W) [(ready_work W,starter .spawn)]
      (station (W-1) shell 0) := by
    have hc : advance (ready_work W) (starter .spawn) = station (W-1) shell 0 := by
      funext i;cases i <;> simp [advance,station,pair,starter,apply,tickWork,idle,
        step,shell,ready_work,blank]
    refine Run.more (checked ?_) ?_
    · simp [checks,ready_work,cap,Bool.forall_bool,station,limit,idle,pair,starter,tickWork,
        ready,advance,apply,step,ordinary,blank];omega
    rw [hc]
    apply Run.start
    intro i
    cases i <;> simp [cap,limit,station] <;> omega
  have hh := fill_shell (h:=W-1) (w:=0) (W:=W) W.toNat (z:=shell) rfl
    (by omega) (by omega) (by omega) (by omega)
  rw [show (0:ℤ)+ (W.toNat:ℤ)=W by omega] at hh
  have hf : feasible W limit (station (W-1) shell W) copyTape := by
    simp [copyTape,feasible,checks,cap,Bool.forall_bool,station,limit,idle,pair,starter,tickWork,
      ready,advance,apply,step,ordinary,shell];omega
  have hf' := path hf
  have hx : endState (station (W-1) shell W) copyTape =
      station (W-4) operative (W-2) := by
    funext i;cases i <;>
      simp [copyTape,endState,advance,station,pair,starter,apply,tickWork,idle,
        step,shell,operative]
    omega
  rw [hx] at hf'
  exact ⟨_,connect (connect he hh) hf'⟩

theorem turn (hW : 8 ≤ W) (b : Bool) :
    let x := station (W-4) operative (W-2)
    let y := station (W-4) operative (W-2-setup b)
    Run W limit x (log x (variant b)) y ∧
      N (log x (variant b)) true .promote = if b then 1 else 0 := by
  intro x y
  have hf : feasible W limit x (variant b) := by
    cases b <;>
      simp [x,variant,feasible,checks,cap,Bool.forall_bool,station,limit,idle,pair,tickWork,
        ready,advance,apply,step,ordinary,operative] <;> omega
  refine ⟨?_,?_⟩
  · have hh : endState x (variant b) = y := by
      funext i
      cases b <;> cases i <;>
        simp [x,y,setup,variant,endState,advance,station,pair,apply,tickWork,idle,step,operative]
      omega
    rw [←hh];exact path hf
  cases b <;> simp [x,variant,log,N,sum,pair,tick,tickWork,idle]



theorem funded_setup (hW : 8 ≤ W) (b : Bool) :
    ∃ l r, let x := station (W-4) operative (W-2)
      Run W limit (ready_work W) (l++log x (variant b)++r) (assay_work W) ∧
        N (log x (variant b)) true .promote = if b then 1 else 0 := by
  obtain ⟨l,hl⟩ := opening hW
  obtain ⟨h,h'⟩ := turn hW b
  have hw : (setup b : ℤ) ≤ 5 := by cases b <;> decide
  have ht := fill_shell (W:=W) (w:=W-2-setup b) (h:=W-4) (2+setup b)
    (z:=operative) rfl (by omega) (by omega) (by omega) (by omega)
  rw [show W-2-(setup b:ℤ)+↑(2+setup b) = W by omega] at ht
  have hh := fill_host (W:=W) (h:=W-4) (z:=operative) (w:=W) 4
    (by omega) (by omega) (by omega) (by omega)
  rw [show W-4+↑(4:ℕ) = W by omega] at hh
  have hf : feasible W limit (station W operative W) stageTape := by
    simp [stageTape,feasible,checks,cap,Bool.forall_bool,station,limit,idle,pair,tickWork,
      ready,advance,apply,step,ordinary,operative];omega
  have hf' := path hf
  have hx : endState (station W operative W) stageTape = assay_work W := by
    funext i;cases i <;>
      simp [stageTape,endState,advance,station,pair,apply,tickWork,idle,
        step,operative,assay_work,staged]
    omega
  rw [hx] at hf'
  exact ⟨l,_,connect (connect hl h) (connect (connect ht hh) hf'),h'⟩

def closeTape : List Input :=
  [pair {idle with control:=1,learn:=1} idle,starter .dispose]

theorem close_any (hW : 8 ≤ W) {z : Occupied} (hz : z.shell = 1)
    (hw : 0 ≤ w) (hw' : w ≤ W) (dead : Bool) :
    let x := station W z w dead
    ∃ r, Run W limit x (log x closeTape++r) (ready_work W) ∧
      removed (log x closeTape) true Occupied.shell = 1 ∧
      (endState x closeTape true).z = blank ∧
      sum (log x closeTape) (fun _ e => (e false).learn) = 1 := by
  intro x
  have hf : feasible W limit x closeTape := by
    cases dead <;>
      simp [x,closeTape,feasible,checks,cap,Bool.forall_bool,station,limit,idle,pair,
        starter,tickWork,ready,advance,apply,step,ordinary,blank,hz,hw,hw'] <;> omega
  have hf' := path hf
  have hx : endState x closeTape = station (W-3) blank 0 := by
    funext i;cases i <;>
      simp [x,closeTape,endState,advance,station,pair,starter,apply,tickWork,idle,step]
    omega
  rw [hx] at hf'
  have hh := fill_host (W:=W) (h:=W-3) (z:=blank) (w:=0) 3
    (by omega) (by omega) (by omega) (by omega)
  rw [show W-3+↑(3:ℕ) = W by omega] at hh
  refine ⟨_,connect hf' hh,?_,by rw [hx]; rfl,?_⟩ <;>
    simp [x,closeTape,log,removed,sum,pair,station,advance,apply,step,drop,idle,
      starter,tickWork,hz]


end RenewableSelfRevision.JointLearning
