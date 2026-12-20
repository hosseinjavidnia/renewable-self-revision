import RenewableSelfRevision.Hardware.Tuning
import RenewableSelfRevision.Hardware.Growth
import RenewableSelfRevision.Formation.Races

open Set Real Filter Topology RenewableSelfRevision.Learning RenewableSelfRevision.Formation RenewableSelfRevision.Predictor
noncomputable section
namespace RenewableSelfRevision.Hardware.Bearing

/-- Boolean true denotes the positive sign. -/
def times (a b : Bool) : Bool := a == b

def pawl (P T Y impulse : ℝ) :=
  (decide (Y < P+T*impulse), decide (Y < -(P+T*impulse)))

theorem capture {P T Y H : ℝ} (hy : 0 < Y) (hp : Y < P) (ht : P < T-Y)
    (hh : P+T < H) :
    pawl P T Y 0 = (true,false) ∧ pawl P T Y 1 = (true,false) ∧
    pawl P T Y (-1) = (false,true) ∧
    ∀ x ∈ Icc (-1:ℝ) 1, |P+T*x| < H := by
  have he : 0 ≤ T := by linarith
  refine ⟨?_,?_,?_,?_⟩
  · simp [pawl];constructor <;> linarith
  · simp [pawl];constructor <;> linarith
  · simp [pawl];constructor <;> linarith
  intro x hx
  rw [abs_lt]
  constructor <;> linarith [mul_le_mul_of_nonneg_left hx.1 he,mul_le_mul_of_nonneg_left hx.2 he]

/- At each locked contact the propagating spin is multiplied by
the product of the pre-quench spins at its two ends. -/
variable {S : Type*}

def transmit (bond : S → S → Bool) (start : S) (input : Bool) : List S → Bool
  | [] => input
  | v::rest => transmit bond v (times input (bond start v)) rest

theorem telescope (s : S → Bool) (i : S) (z : Bool) (w : List S) :
    transmit (fun a b => times (s a) (s b)) i z w =
    times z (times (s i) (s (w.getLastD i))) := by
  induction w generalizing i z with
  | nil => cases z <;> simp [transmit,times]
  | cons v w ih =>
    rw [transmit,ih,List.getLastD_cons]
    generalize s i = a;generalize s v = b;generalize s (w.getLastD v) = c
    cases z <;> cases a <;> cases b <;> cases c <;> rfl

def torque (mount signal noise : Bool) := times (times mount signal) noise
def imprint (r mark mount : Bool) := times (times r mark) mount

theorem response (r mark mount e noise : Bool) :
    times (torque mount e noise) (times mark r) = e ↔
      imprint r mark mount = noise := by
  cases r <;> cases mark <;> cases mount <;> cases e <;> cases noise <;> decide

theorem first (r mount e noise : Bool) :
    imprint r (torque mount e noise) mount = true ↔ (r = e ↔ noise = true) := by
  cases r <;> cases mount <;> cases e <;> cases noise <;> decide

def bias (J : ℝ) := 1/(1+exp (-(2*J)))

theorem competition {a J : ℝ} (ha : 0 < a) (hj : 0 < J) (t : ℝ) :
    let l := a*exp J
    let r := a*exp (-J)
    repair l r t = bias J*(1-exp (-((l+r)*t))) ∧
    repair r l t = (1-bias J)*(1-exp (-((l+r)*t))) ∧ 1/2 < bias J := by
  intro l r
  have he : l/(l+r) = bias J := by
    unfold l r bias
    rw [show -(2*J) = -J + -J by ring,exp_add,exp_neg]
    field_simp
  have hp : 0 < l+r := by unfold l r; positivity
  have hh : r/(r+l) = 1-bias J := by
    rw [←he,add_comm r l,eq_sub_iff_add_eq,←add_div,add_comm r l,div_self hp.ne']
  rw [repair_eq _ _ _ hp,repair_eq r l t (by linarith),he,hh,add_comm r l]
  have hu : exp (-(2*J)) < 1 := exp_lt_one_iff.mpr (by linarith)
  refine ⟨rfl,rfl,?_⟩
  rw [bias,div_lt_div_iff₀ (by norm_num) (by positivity)]
  linarith

def aligned (h l p : ℝ) := (h*p+l*(1-p))/2
def inverted (h l p : ℝ) := (h*(1-p)+l*p)/2

theorem calibration {h l p q : ℝ} (hl : 0 < l) (hh : l < h)
    (hp : p ∈ Ioc (1/2 : ℝ) 1) (hq : 1/2 < q) :
    let a := aligned h l p
    let b := inverted h l p
    0 < a ∧ 0 < b ∧ a+b = (h+l)/2 ∧
    (a*q+b*(1-q))/(a+b)-1/2 = (h-l)*(2*p-1)*(q-1/2)/(h+l) ∧
    1/2 < (a*q+b*(1-q))/(a+b) := by
  intro a b
  have hu := hl.trans hh
  have hs : 0 < p := by linarith [hp.1]
  have hr := sub_nonneg.mpr hp.2
  have ht : a+b = (h+l)/2 := by unfold a b aligned inverted;ring
  have he : (a*q+b*(1-q))/(a+b)-1/2 = (h-l)*(2*p-1)*(q-1/2)/(h+l) := by
    rw [ht]
    unfold a b aligned inverted
    field_simp
    ring
  refine ⟨by unfold a aligned;positivity,by unfold b inverted;positivity,ht,he,?_⟩
  apply sub_pos.mp;rw [he]
  have hg : 0 < 2*p-1 := by linarith [hp.1]
  exact div_pos (mul_pos (mul_pos (sub_pos.mpr hh) hg) (sub_pos.mpr hq)) (by positivity)

def noisy (p : ℝ) : List ℝ → ℝ
  | [] => p
  | e::rest => noisy (p*(1-e)+(1-p)*e) rest

theorem transmission (p : ℝ) (errors : List ℝ) :
    noisy p errors = (1+(2*p-1)*(errors.map (fun x => 1-2*x)).prod)/2 := by
  induction errors generalizing p with
  | nil => simp [noisy]
  | cons e l ih => rw [noisy,ih,List.map_cons,List.prod_cons];ring

end RenewableSelfRevision.Hardware.Bearing
