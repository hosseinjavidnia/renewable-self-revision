import RenewableSelfRevision.Latches.Races
noncomputable section
namespace RenewableSelfRevision.Latches
open Filter Set Topology RenewableSelfRevision.Learning
open RenewableSelfRevision.Predictor Real
variable {r h k d t : ℝ}


def effect (r h t : ℝ) :=
  h/(r+h)^2 * (1-(1+(r+h)*t)*exp (-((r+h)*t)))

theorem effect_pos (hr : 0 < r) (hh : 0 < h) (ht : 0 < t) :
    0 < effect r h t := by
  have hw : 0 < (r+h)*t := by positivity
  apply mul_pos (by positivity)
  rw [sub_pos,exp_neg,←div_eq_mul_inv,div_lt_iff₀ (exp_pos _)]
  linarith [add_one_lt_exp hw.ne']

theorem survive_deriv (hr : 0 < r) (hh : 0 < h) (t : ℝ) :
    HasDerivAt (fun z => survive z h t) (effect r h t) r := by
  have hs : (fun z => survive z h t) =ᶠ[𝓝 r] fun z =>
      1-h/(z+h)*(1-exp (-((z+h)*t))) := by
    filter_upwards [Ioi_mem_nhds hr] with z hz
    change 0 < z at hz
    rw [survive,noProbeYet,repair_eq _ _ _ (by positivity)]
    field_simp
    ring
  have hf := (hasDerivAt_id' r).add_const h
  have ha := ((hf.mul_const t).neg.exp).const_sub 1
  have hc := (((hf.inv (by positivity)).const_mul h).mul ha).const_sub 1
  apply HasDerivAt.congr_of_eventuallyEq _ hs
  convert hc using 1
  simp only [effect,Pi.neg_apply,Pi.inv_apply]
  field_simp
  ring

theorem survive_pos (hr : 0 < r) (hh : 0 < h) (ht : 0 < t) :
    0 < survive r h t := add_pos (repair_range hr hh.le ht).1 (exp_pos _)

theorem cross (hr : 0 < r) (hk : 0 < k) (hh : 0 < h) (ht : 0 < t) (d : ℝ) :
    0 < deriv (fun z => 2*vital r z h d t-1) k ∧
    0 < deriv (fun z => damage r z h d t-1) k := by
  have he := survive_deriv hk hh t
  have hf := (he.const_mul (exp (-(d*t))*survive r h t)).const_mul 2
  have hg := (he.const_mul (exp (-(d*t)))).mul_const
    (2*repair r h t + 3/2*noProbeYet r h t)
  change 0 < deriv (fun z => 2*(exp (-(d*t))*survive r h t*survive z h t)-1) k ∧
    0 < deriv (fun z => exp (-(d*t))*survive z h t*
      (2*repair r h t+3/2*noProbeYet r h t)-1) k
  rw [(hf.sub_const 1).deriv,(hg.sub_const 1).deriv]
  have hx := effect_pos hk hh ht
  have hy := survive_pos hr hh ht
  have hz := (repair_range hr hh.le ht).1
  have hq : 0 < noProbeYet r h t := exp_pos _
  constructor <;> positivity

end RenewableSelfRevision.Latches
