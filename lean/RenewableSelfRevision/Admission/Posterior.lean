import RenewableSelfRevision.Admission.Conditional
noncomputable section
namespace RenewableSelfRevision.Admission
open RenewableSelfRevision.Predictor RenewableSelfRevision.Learning Set Real Filter Topology
open scoped Classical
variable (P : Plan)

def survived (p t : ℝ) := mix p (calm lowRate t) (calm highRate t)

def shifted (p t : ℝ) := p * calm highRate t / survived p t

variable {p t d k : ℝ}

theorem stay (hp : p ∈ Ioo (0:ℝ) 1) (ht : 0 ≤ t) :
    survived p t ∈ Ioc (0:ℝ) 1 := by
  have ha := sub_pos.mpr hp.2
  have hb := hp.1
  unfold survived mix calm
  have hl := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (by norm_num [lowRate] : -lowRate ≤ 0) ht)
  have hh := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (by norm_num [highRate] : -highRate ≤ 0) ht)
  exact ⟨by positivity,by linarith [mul_le_of_le_one_right ha.le hl,mul_le_of_le_one_right hb.le hh]⟩

theorem renormalize (hp : p ∈ Ioo (0:ℝ) 1) (ht : 0 ≤ t) (l h : ℝ) :
    mix (shifted p t) l h =
      mix p (calm lowRate t*l) (calm highRate t*h) / survived p t := by
  have hs := (stay hp ht).1
  unfold shifted mix
  field_simp
  unfold survived mix
  ring

def remaining (k t d : ℝ) := calm k (d-t) * shield k (2-d) (1/10) (1/10) (1/5)

theorem wait_split (k t d : ℝ) : calm k t * remaining k t d = waitInstall k d := by
  rw [remaining,waitInstall,←mul_assoc,calm,calm,calm,←exp_add]
  congr 2
  ring

theorem calm_split (k t : ℝ) : calm k t * calm k (2-t) = plain k := by
  rw [plain,calm,calm,calm,←exp_add]
  congr 1
  ring

def direct (p t : ℝ) :=
  max (mix (shifted p t) (calm lowRate (2-t)) (calm highRate (2-t)))
    (mix (shifted p t) (remaining lowRate t t) (remaining highRate t t))

theorem direct_upper (hp : p ∈ Ioo (0:ℝ) 1) (ht : 0 ≤ t) :
    direct p t ≤ passive p / survived p t := by
  rw [direct,renormalize hp ht,renormalize hp ht,wait_split,wait_split,calm_split,calm_split]
  exact max_le (div_le_div_of_nonneg_right (le_max_left ..) (stay hp ht).1.le)
    (div_le_div_of_nonneg_right (waiting_choice (Ioo_subset_Icc_self hp) ht)
      (stay hp ht).1.le)

def afterBranch (x : Bits P.n) (k t : ℝ) (y z : Bits P.n) :=
  if P.decision x y z then remaining k t P.d else calm k (2-t)

def afterTest (x : Bits P.n) (k t : ℝ) :=
  expectation (coins P.n (coupon P.t k)) fun y =>
    expectation (coins P.n (coupon P.t k)) fun z => afterBranch P x k t y z

theorem restore_time (x : Bits P.n) (k t : ℝ) :
    calm k t * afterTest P x k t = given P x k := by
  have hb (y z : Bits P.n) : calm k t * afterBranch P x k t y z = P.branch k x y z := by
    rw [afterBranch,Plan.branch]
    split
    · exact wait_split ..
    exact calm_split ..
  unfold afterTest given expectation
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [mul_left_comm, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun z _ => by rw [mul_left_comm,hb]

def conditionalTest (x : Bits P.n) (p t : ℝ) :=
  mix (shifted p t) (afterTest P x lowRate t) (afterTest P x highRate t)

theorem conditional_eq (x : Bits P.n) (hp : p ∈ Ioo (0:ℝ) 1) (ht : 0 ≤ t) :
    conditionalTest P x p t = benchmark P x p / survived p t := by
  rw [conditionalTest,renormalize hp ht,restore_time,restore_time,benchmark]

end RenewableSelfRevision.Admission
