import RenewableSelfRevision.Commit.Rates
import RenewableSelfRevision.Kinetic.First
noncomputable section
namespace RenewableSelfRevision.Commit
open Filter Set Topology RenewableSelfRevision.Learning
open scoped RealInnerProductSpace Classical

namespace Trial
open Act RenewableSelfRevision.Predictor
variable {X : Type*} {l : Filter X} {q : X → Trial} {p : Trial}
open Real

def access (M : ℕ) (k d : ℝ) :=
  repair k (1+d) 1 * repair 1 d k ^ M

theorem measure (M : ℕ) {k d : ℝ} (hk : 0 < k) (hd : 0 < d) :
    let F := fun r h t : ℝ => (Kinetic.First.law r h).real
      (Kinetic.First.take r h (Iic t))
    F k (1+d) 1 * (F 1 d k)^M = access M k d := by
  intro F
  exact congrArg₂ (· * ·) (Kinetic.First.local_repair hk.le (by positivity) zero_le_one)
    (congrArg (· ^ M) (Kinetic.First.local_repair zero_le_one hd hk.le))

theorem fill_limit : Tendsto (fun k : ℝ => repair 1 (1/k) k) atTop (𝓝 1) := by
  have hd : Tendsto (fun k : ℝ => 1/k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have ht : Tendsto (fun k : ℝ => (1+1/k)*k) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ tendsto_id
    filter_upwards [eventually_gt_atTop (0:ℝ)] with k hk
    simp [add_mul,hk.ne']
  have he := (tendsto_exp_neg_atTop_nhds_zero.comp ht).const_sub 1
  have hm := (tendsto_const_nhds (x:=(1:ℝ))).div (hd.const_add 1)
    (by norm_num : (1:ℝ)+0 ≠ 0)
  have hf := hm.mul he
  simp only [sub_zero,add_zero,div_one,mul_one] at hf
  refine hf.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with k hk
  exact (repair_eq 1 (1/k) k (by positivity)).symm

theorem access_limit (M : ℕ) :
    Tendsto (fun k : ℝ => access M k (1/k)) atTop (𝓝 1) := by
  have hh : Tendsto (fun k : ℝ => repair k (1+1/k) 1) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (repair_large (h:=2) (by norm_num) zero_lt_one) tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with k hk
      have hk' : 0 < k := by linarith
      exact repair_anti hk'.le zero_le_one (by linarith [(div_le_one hk').mpr hk])
    filter_upwards [eventually_gt_atTop (0:ℝ)] with k hk
    exact (repair_range hk (by positivity) zero_lt_one).2.le
  simpa only [one_pow,one_mul] using hh.mul (fill_limit.pow M)

theorem access_range (M : ℕ) {k d : ℝ} (hk : 0 < k) (hd : 0 < d) :
    access M k d ∈ Ioc (0:ℝ) 1 := by
  have h1 := repair_range hk (h:=1+d) (by positivity) zero_lt_one
  have h2 := repair_range zero_lt_one hd.le hk
  exact ⟨mul_pos h1.1 (pow_pos h2.1 _),
    (mul_le_of_le_one_left (pow_nonneg h2.1.le M) h1.2.le).trans (pow_le_one₀ h2.1.le h2.2.le)⟩

def waiting (p : Trial) (c : ℝ) : Trial := {p with pre := c*p.pre}

theorem paid (p : Trial) (c : ℝ) :
    (waiting p c).positive = c*p.positive ∧
    ∀ a, (waiting p c).overall a = c*p.overall a := by
  constructor
  · rw [funded,funded,waiting];simp;ring
  intro a
  simp [overall,live,prefixMass,mark,route,waiting,h,service]
  ring

theorem common (p : Trial) {c : ℝ} (hc : 0 < c) (a : Act) :
    (waiting p c).afterReport a = p.afterReport a := by
  have hl : (waiting p c).live true a = c*p.live true a := by
    cases a <;>simp [live,prefixMass,mark,route,waiting,h,service] <;>ring
  rw [afterReport,afterReport,hl,(paid p c).1,mul_div_mul_left _ _ hc.ne']

theorem sufficient (M : ℕ) {z : ℝ} (hz : 0 < z) :
    ∀ᶠ n : ℝ in atTop,
      (waiting (physical n (1/n) 50 5 1 (1/n) z) (access M n (1/n))).passes := by
  have ha := approaching z hz
  have hb := (access_limit M).mul ha.pre
  rw [one_mul] at hb
  have hh : Near (fun k : ℝ => waiting (physical k (1/k) 50 5 1 (1/k) z) (access M k (1/k)))
      atTop (ideal (rescue 50 5 1 0) (rescue 50 (5+z) 1 0)) :=
    ⟨ha.mh,ha.ml,ha.good,ha.bad,hb,ha.old,ha.turn,ha.wait,ha.current,ha.after⟩
  apply hh.stable
  have h1 := (repair_range (k:=50) (h:=1) (t:=2) (by norm_num) zero_le_one (by norm_num)).1
  have h2 := (repair_range (k:=5) (h:=1) (t:=2) (by norm_num) zero_le_one (by norm_num)).1
  apply strict
  · simp [rescue]
    linarith [high_repair,mul_pos h1 h2]
  exact mul_lt_mul_of_pos_left (repair_strict (by norm_num) zero_le_one (by norm_num)
    (by linarith)) (mul_pos (exp_pos _) h1)

end Trial
end RenewableSelfRevision.Commit
