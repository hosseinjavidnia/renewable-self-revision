import RenewableSelfRevision.Predictor.Coins

noncomputable section
namespace RenewableSelfRevision.Predictor
open Filter Topology Set Real Finset
open scoped Classical
open RenewableSelfRevision.Learning MeasureTheory

def plain (k : ℝ) := calm k 2
def install (k : ℝ) := shield k 2 (1/10) (1/10) (1/5)
def waitInstall (k d : ℝ) := calm k d * shield k (2-d) (1/10) (1/10) (1/5)

def lowRate : ℝ := 1/100
def highRate : ℝ := 1/5

def informed (p : ℝ) := mix p (plain lowRate) (install highRate)
def passive (p : ℝ) :=
  max (mix p (plain lowRate) (plain highRate)) (mix p (install lowRate) (install highRate))

theorem premium {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
    informed p - passive p =
      min ((1-p)*(plain lowRate - install lowRate))
        (p*(install highRate - plain highRate)) ∧ 0 < informed p - passive p :=
  one_hit_gap explicit_reversal.1 explicit_reversal.2 hp

theorem plain_range {k : ℝ} (hk : 0 ≤ k) : plain k ∈ Icc (0:ℝ) 1 :=
  ⟨(exp_pos _).le,exp_le_one_iff.mpr (by linarith)⟩

theorem install_range {k : ℝ} (hk : 0 ≤ k) : install k ∈ Icc (0:ℝ) 1 :=
  ⟨(exp_pos _).le,exp_le_one_iff.mpr (by linarith)⟩

theorem wait_ratio (k d : ℝ) :
    waitInstall k d = exp (-((1-1/10)*k*d)) * install k := by
  rw [waitInstall,install,calm,shield,shield,←exp_add,←exp_add]
  congr 1
  ring

theorem wait_value {k d : ℝ} (hk : 0 ≤ k) (hd : 0 ≤ d) :
    waitInstall k d ∈ Icc (0:ℝ) (install k) ∧ install k-k*d ≤ waitInstall k d := by
  have he : waitInstall k d ≤ install k := delayed_shield hk hd (by norm_num)
  rw [wait_ratio] at he ⊢
  have hu := install_range hk
  have hh := mul_le_mul_of_nonneg_right (add_one_le_exp (-((1-1/10)*k*d))) hu.1
  exact ⟨⟨mul_nonneg (exp_pos _).le hu.1,he⟩,by
    linarith [mul_nonneg hk hd,mul_le_of_le_one_right (mul_nonneg hk hd) hu.2]⟩

theorem waiting_choice {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) {d : ℝ} (hd : 0 ≤ d) :
    mix p (waitInstall lowRate d) (waitInstall highRate d) ≤ passive p := by
  refine le_max_of_le_right (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_left (wait_value (by norm_num [lowRate]) hd).1.2
      (sub_nonneg.mpr hp.2)
  exact mul_le_mul_of_nonneg_left (wait_value (by norm_num [highRate]) hd).1.2 hp.1

def noReportValue (p : ℝ) : Option ℝ → ℝ
  | none => mix p (plain lowRate) (plain highRate)
  | some d => mix p (waitInstall lowRate d) (waitInstall highRate d)

theorem no_report {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1)
    (plan : Ω → Option ℝ) (hd : ∀ ω d, plan ω = some d → 0 ≤ d)
    (hi : Integrable (fun ω => noReportValue p (plan ω)) μ) :
    (∫ ω, noReportValue p (plan ω) ∂μ) ≤ passive p := by
  have hh (ω : Ω) : noReportValue p (plan ω) ≤ passive p := by
    cases he : plan ω with
    | none => exact le_max_left ..
    | some d => exact waiting_choice hp (hd ω d he)
  simpa using integral_mono hi (integrable_const _) hh

theorem vital_floor {k d γ : ℝ} (hk : k ∈ Icc (0:ℝ) highRate)
    (hd : d ∈ Icc (0:ℝ) 2) (hg : γ ≤ 1/5) :
    0.548 < exp (-γ-k*d) ∧ 0 < 1.85*exp (-γ-k*d)-1 := by
  have hh : exp (-(3/5)) ≤ exp (-γ-k*d) := by
    have hu := mul_le_mul hk.2 hd.2 hd.1 (by norm_num [highRate])
    unfold highRate at hu
    exact exp_le_exp.mpr (by linarith)
  constructor <;> linarith [one_hit_floor.1,one_hit_floor.2]

theorem high_install : 1/2 < install highRate := by
  have h := (vital_floor (k:=highRate) (d:=1/10+1/10*(2-1/10))
    (γ:=1/5) (by norm_num [highRate]) (by norm_num) le_rfl).1
  rw [install,shield]
  refine (show (1:ℝ)/2 < 0.548 by norm_num).trans (h.trans_eq ?_)
  congr 1
  ring

end RenewableSelfRevision.Predictor
