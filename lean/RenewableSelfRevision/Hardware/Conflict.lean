import RenewableSelfRevision.Hardware.Threat
import RenewableSelfRevision.Learning.AFM

open Real Set RenewableSelfRevision.Learning RenewableSelfRevision.Formation
open scoped RealInnerProductSpace
noncomputable section
namespace RenewableSelfRevision.Hardware.Threat

theorem logistic (x : ℝ) :
    HasDerivAt routing (routing x*(1-routing x)*log 19) x := by
  have hh := ((((hasDerivAt_id x).neg.mul_const (log 19)).exp).const_add 1).inv
    (by simp;positivity)
  convert hh using 1
  · ext t; simp [routing]
  simp only [routing,Pi.neg_apply,id]
  field_simp
  ring

theorem slope : 0.139 < 0.95 * 0.05 * log 19 := by
  have hh : exp 3 < 19*1.07 := by
    have hu := pow_lt_pow_left₀ exp_one_lt_d9 (exp_pos _).le (show (3:ℕ) ≠ 0 by decide)
    rw [← Real.exp_nat_mul] at hu
    norm_num at hu
    linarith
  have ht : 2.93 < log 19 := by
    rw [lt_log_iff_exp_lt (by norm_num)]
    apply (mul_lt_mul_iff_left₀ (exp_pos 0.07)).mp
    rw [←exp_add,show (2.93:ℝ)+0.07 = 3 by norm_num]
    linarith [add_one_le_exp 0.07]
  linarith

def fraction (x y : ℝ) := y^2/(x^2+y^2)

theorem robust {x y : ℝ} (hx : |x| ≤ 0.13*|y|) (hy : y ≠ 0) : 0.98 < fraction x y := by
  have hh := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs,mul_pow,sq_abs] at hh
  rw [fraction,lt_div_iff₀ (by positivity)]
  linarith [sq_pos_of_ne_zero hy]

/-- Normalized short-horizon expansion. The error guard includes the
forecast remainder, the transfer error and the paid estimation widths. -/
theorem firstC {a b p x y : ℝ}
    (ha : a ∈ Icc (0:ℝ) 4.1) (hb : 0.5 ≤ b) (hp : p ≤ 0.35)
    (hx : |x-a/1000| ≤ 0.001)
    (hy : |y-(2*p-1)*(b/2-a/1000)| ≤ 0.001) :
    0.98 < fraction x y := by
  obtain ⟨hl,hu⟩ := ha
  have hh := mul_le_mul (show 0.30 ≤ 1-2*p by linarith)
    (show 0.2459 ≤ b/2-a/1000 by linarith) (by norm_num) (by linarith)
  have he : y < -0.07 := by linarith [(abs_le.mp hy).2]
  apply robust _ (by linarith)
  rw [abs_of_neg (show y < 0 by linarith), abs_le]
  constructor <;> linarith [(abs_le.mp hx).1,(abs_le.mp hx).2]

theorem firstX {a b p k d x y : ℝ}
    (ha : a ∈ Icc (1:ℝ) 2) (hb : b ∈ Icc (1:ℝ) 2)
    (hd : b-a ≤ 1/4) (hp : p ∈ Icc (0:ℝ) 0.35)
    (hk : k ∈ Icc (0:ℝ) 0.0012) (hs : 0.139 ≤ d)
    (hx : |x-k*(0.05*p*b + 0.95*(1-p)*a)| ≤ 0.001)
    (hy : |y-d*(p*b-(1-p)*a)| ≤ 0.001) :
    0.98 < fraction x y := by
  obtain ⟨hl,hu⟩ := ha
  obtain ⟨hl',hu'⟩ := hb
  obtain ⟨h0,h1⟩ := hp
  have hh : 0.2125 ≤ (1-p)*a-p*b := by
    linarith [mul_le_mul_of_nonneg_left hd h0,
      mul_le_mul (show 0.3 ≤ 1-2*p by linarith) hl (by norm_num) (by linarith)]
  have he : y < -0.028 := by
    linarith [(abs_le.mp hy).2,mul_le_mul hs hh (by norm_num) (by linarith)]
  have hm : 0.05*p*b+0.95*(1-p)*a ∈ Icc (0:ℝ) 2 := by
    constructor
    · have h : 0 < 1-p := by linarith
      positivity
    linarith [mul_le_mul_of_nonneg_left hu' h0,
      mul_le_mul_of_nonneg_left hu (show 0 ≤ 1-p by linarith)]
  have hg := mul_le_mul hk.2 hm.2 hm.1 (by norm_num)
  apply robust _ (by linarith)
  rw [abs_of_neg (show y < 0 by linarith), abs_le]
  constructor <;> linarith [(abs_le.mp hx).1,(abs_le.mp hx).2,mul_nonneg hk.1 hm.1]

end RenewableSelfRevision.Hardware.Threat

namespace RenewableSelfRevision.Hardware.Threat

abbrev Plane := EuclideanSpace ℝ Bool

/-- false is coordinate one, true is coordinate two. -/
def protect (second : Bool) : Plane →L[ℝ] Plane :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => WithLp.toLp 2 (fun i : Bool => if i && !second then x true else 0)
    map_add' := by intro x y;ext i;cases second <;> cases i <;> simp
    map_smul' := by intro r x;ext i;cases second <;> cases i <;> simp }

theorem projects (second : Bool) : Projector (protect second) := by
  have he (x : Plane) (i : Bool) : protect second x i =
      (if i && !second then x true else 0) := rfl
  constructor
  · intro x
    ext i
    cases i <;> cases second <;> simp [he]
  intro x y
  cases second <;> simp [PiLp.inner_apply,he]

theorem rows {a b d : ℝ} (ha : a ≠ 0) (hd : d ≠ 0) (v : Plane) (second : Bool) :
    protect second v = v ↔ a*v false = 0 ∧ (second = true → b*v false+d*v true = 0) := by
  have he (i : Bool) : protect second v i = (if i && !second then v true else 0) := rfl
  constructor
  · intro h
    have hh := congrArg (fun w : Plane => w false) h
    change protect second v false = v false at hh
    simp [he] at hh
    refine ⟨by rw [←hh];ring,?_⟩
    intro hs
    have hu := congrArg (fun w : Plane => w true) h
    change protect second v true = v true at hu
    rw [he] at hu
    simp [hs] at hu
    rw [←hh,←hu];ring
  rintro ⟨h,h'⟩
  have hx := (mul_eq_zero.mp h).resolve_left ha
  ext i
  rw [he]
  cases i
  · simp [hx]
  cases second
  · simp
  simpa [hx,hd,eq_comm] using h' rfl

theorem retained (v : Plane) (second : Bool) :
    Learning.fraction (ContinuousLinearMap.id ℝ Plane) (protect second) v =
    if second then 0 else fraction (v false) (v true) := by
  have he (i : Bool) : protect second v i = (if i && !second then v true else 0) := rfl
  cases second <;> simp [Learning.fraction,fraction,EuclideanSpace.norm_sq_eq,he,sq_abs,add_comm]

/-- At the scheduled live setup, the only potentially threatened
record is the second. No stage mark has preceded this allocation.
The count concerns setup itself and cannot depend on the result. -/
def operations (second : Bool) (bound : ℝ) (cost : ℕ) :=
  if second ∧ 0.185 < bound then cost else 0

theorem intervention {cost : ℕ} (hc : 0 < cost) (v : Plane)
    (hv : 0.98 < fraction (v false) (v true)) (second bit : Bool)
    (bound : ℝ) (h : 0.185 < bound ↔ bit = true) :
    let κ := Learning.fraction (ContinuousLinearMap.id ℝ Plane) (protect second) v
    (κ = 0 ↔ second = true) ∧ (0.98 < κ ↔ second = false) ∧
    (0 < operations second bound cost ↔ bit = true ∧ κ = 0) := by
  have hp := lt_trans (show (0:ℝ) < 0.98 by norm_num) hv
  cases second <;> cases bit <;> simp [retained,hv,hp.ne',operations,h,hc] <;> norm_num

theorem deadline {T : ℝ} (h : 0 < T) (eligible : Bool) :
    let t := if eligible then T else 2*T
    (t ≤ T ↔ eligible = true) ∧ (T < t ↔ eligible = false) := by
  cases eligible <;> simp
  linarith

theorem slot {n e : ℕ} (he : 0 < e) (h : e ≤ n) :
    n-e+e = n ∧ n-e+(e+1)>n ∧ n-e+1 ≤ n := by omega

end RenewableSelfRevision.Hardware.Threat





namespace RenewableSelfRevision.Hardware.Threat

theorem register (n : ℕ) :
    let w := ⌈log (2*(n:ℝ)+1)/log 2⌉₊
    2*n+1 ≤ 2^w ∧ ∀ z : ℤ, -(n:ℤ) ≤ z → z ≤ n →
      (z+n).toNat < 2^w ∧ (((z+n).toNat:ℤ) - n) = z := by
  intro w
  have hh : log (2*(n:ℝ)+1) ≤ w*log 2 :=
    (div_le_iff₀ (log_pos (by norm_num))).mp (Nat.le_ceil _)
  rw [← log_pow,log_le_log_iff (by positivity) (by positivity)] at hh
  have he : 2*n+1 ≤ 2^w := by exact_mod_cast hh
  exact ⟨he,by intro z hz h;omega⟩

theorem assessment (i : Plant) {S Q : ℝ} (hg : 0.80 ≤ S)
    (hu : Q ≤ 0.65 + 0.35 * 0.001 + 0.001 ∨ Q ≤ 0.65*0.95+0.35*0.05+0.001) :
    Q < 0.66 ∧ Q + 2*0.004 < i.lower ∧ 0 < 1.85*(0.995*S)-1 ∧
    (0:ℝ) < 1.1*(0.995*0.93)-1 := by
  cases i <;> unfold Plant.lower <;> rcases hu with h|h <;> norm_num
  all_goals repeat' first | constructor | linarith

end RenewableSelfRevision.Hardware.Threat
