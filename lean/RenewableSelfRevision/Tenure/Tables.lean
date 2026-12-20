import RenewableSelfRevision.Tenure.Histories
import RenewableSelfRevision.Tenure.Primed
import RenewableSelfRevision.Formation.Exchange

noncomputable section
namespace RenewableSelfRevision.Tenure
open Filter Topology
open scoped Classical

def wall : Case where
  ξ := 0.99
  H := 0.819
  J := 0.737
  b := 0.420
  δ := 0.001
  σ := 0.05
  eroded := by constructor <;> norm_num
  aligned := by constructor <;> norm_num
  wrong := by constructor <;> norm_num
  passive := by constructor <;> norm_num
  exception := by constructor <;> norm_num
  grip := by constructor <;> norm_num

def pair : Case where
  ξ := 0.99
  H := 0.950
  J := 0.050
  b := 0.501
  δ := 0.001
  σ := 0.05
  eroded := by constructor <;> norm_num
  aligned := by constructor <;> norm_num
  wrong := by constructor <;> norm_num
  passive := by constructor <;> norm_num
  exception := by constructor <;> norm_num
  grip := by constructor <;> norm_num

def D (C : Case) := C.H+C.δ
def R (C : Case) := C.B+(D C-C.B)*C.σ

def L (l : ℝ) := 0.999^3*l
def A (l : ℝ) := 1/(1-0.99*L l)

def rounds (x y : ℝ) (n : ℕ) := |x-y| < 1/(2*10^n)

open Case
theorem grip_table : D wall = 0.820 ∧ wall.B = 0.779 ∧ R wall = 0.78105 ∧
    D pair = 0.951 ∧ pair.B = 0.501 ∧ R pair = 0.52350 := by
  norm_num [D,Case.B,R,wall,pair]

set_option maxHeartbeats 1300000 in
theorem duration_table :
    rounds wall.wait 1.711743 6 ∧ rounds wall.stay 4.370820 6 ∧
    rounds wall.change 2.894036 6 ∧ wall.cutoff = 0.779 ∧ wall.bound = wall.stay ∧
    rounds pair.wait 1.984088 6 ∧ rounds pair.stay 1.984088 6 ∧
    rounds pair.change 3.733549 6 ∧ rounds pair.cutoff 0.739554 6 ∧
    rounds pair.cutoff 0.7395538747144 13 ∧ pair.bound = pair.change := by
  norm_num [rounds,wall,pair,cutoff,bound,stay,change,wait,B,a,h,max_def]

set_option maxHeartbeats 1500000 in
theorem high_table :
    L 0.79 = 0.78763236921 ∧ rounds (A 0.79) 4.540420 6 ∧
    rounds (0.995*A 0.79) 4.517718 6 ∧ rounds (wall.bound/A 0.79) 0.962647 6 ∧
    L 0.91 = 0.90727272909 ∧ rounds (A 0.91) 9.823183 6 ∧
    rounds (0.995*A 0.91) 9.774067 6 ∧ rounds (pair.bound/A 0.91) 0.380075 6 ∧
    wall.bound < 4.38 ∧ 4.52 < A 0.79 ∧ 0.995*A 0.79 < 4.52 ∧ wall.bound < 0.995*A 0.79 ∧
    pair.bound < 3.76 ∧ 9.7 < A 0.91 ∧ pair.bound < 0.995*A 0.91 ∧
    (2.57:ℝ) < 9.7/3.76 ∧ 2*pair.bound < A 0.91 ∧
    (1:ℝ)/(1-0.99*0.951) < 17.1 := by
  norm_num [rounds,wall,pair,A,L,bound,stay,change,wait,B,a,h,max_def]

def wallSlot : Slot := ⟨0.99,0.40,0.999,0.999,(0.79+0.79*0.999)/2,
  by constructor <;> norm_num,by constructor <;> norm_num,by constructor <;> norm_num,
  by constructor <;> norm_num,by constructor <;> norm_num⟩
def pairSlot : Slot := ⟨0.99,0.49,0.999,0.999,(0.91+0.91*0.999)/2,
  by constructor <;> norm_num,by constructor <;> norm_num,by constructor <;> norm_num,
  by constructor <;> norm_num,by constructor <;> norm_num⟩

set_option maxHeartbeats 1500000 in
theorem optional_table :
    rounds (2*pair.cutoff/(0.999*0.999*0.91)-1) 0.6286488002 10 ∧
    rounds (pair.cutoff/(0.999*0.999*0.91)) 0.8143244001 10 ∧
    rounds wallSlot.time 4.566678 6 ∧ rounds pairSlot.time 9.966225 6 ∧
    rounds (wallSlot.threshold wall.bound) 0.779672 6 ∧
    rounds (pairSlot.threshold pair.bound) 0.739987 6 := by
  norm_num [rounds,wall,pair,cutoff,bound,stay,change,wait,B,a,h,max_def,Slot.threshold,
    Slot.time,Slot.den,Slot.c,wallSlot,pairSlot]

end RenewableSelfRevision.Tenure
