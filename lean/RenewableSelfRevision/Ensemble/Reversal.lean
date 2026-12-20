import RenewableSelfRevision.Ensemble.Order
import RenewableSelfRevision.Ensemble.Changes

open Real Set Filter Topology Matrix
open RenewableSelfRevision.Supply RenewableSelfRevision.Size RenewableSelfRevision.Sparse
noncomputable section
namespace RenewableSelfRevision.Ensemble.Example

def toll (e : Bool) : ℝ := if e then 0.05 else 0

def test (e : Bool) : Machine Bool 0.40 0.50 0.80 0.79 0.90 where
  K := linked 0.80 (toll e)
  J := linked 0.40 0
  ν i := if i then 0 else 1
  start := ⟨false,one_pos⟩
  init i := by cases i <;> norm_num
  nn i j := by cases e <;> cases i <;> cases j <;> norm_num [linked,toll]
  marked i j := by cases i <;> cases j <;> norm_num [linked]
  sub i j := by cases e <;> cases i <;> cases j <;> norm_num [linked,toll]
  row i := by cases e <;> cases i <;> norm_num [linked,toll,mulVec,dotProduct]
  turns i := by cases i <;> norm_num [linked,mulVec,dotProduct]
  hb := by norm_num
  hu := by constructor <;> norm_num
  hq := by constructor <;> norm_num
  hl := by norm_num
  hD := by norm_num

theorem service (e : Bool) (n : ℕ) :
    survival (test e).K (test e).ν n = (1+n*(toll e/0.8))*(0.8:ℝ)^n := by
  simp only [survival,test,linked_power]
  simp only [mulVec,dotProduct,Fintype.sum_bool,linked,of_apply]
  cases n
  · norm_num
  simp
  ring

theorem index (e : Bool) : (test e).root = 0.8 ∧ (test e).degree = e.toNat := by
  have hr : 0 < (test e).root := lt_of_lt_of_le (by norm_num) (test e).rates.1
  have h := powered_order (test e).nn (test e).init hr
  have hp : powerBounds (survival (test e).K (test e).ν) 0.8 e.toNat := by
    refine ⟨1/16,1,by norm_num,one_pos,fun n => ?_⟩
    rw [service]
    refine ⟨mul_le_mul_of_nonneg_right ?_ (by positivity),
      mul_le_mul_of_nonneg_right ?_ (by positivity)⟩ <;>
      cases e <;> norm_num [toll] <;> linarith
  have hm : (0:ℝ) < 0.8 := by norm_num
  have h1 := included hr hm h hp (fun _ => le_rfl)
  have h2 := included hm hr hp h (fun _ => le_rfl)
  have he := le_antisymm h1.1 h2.1
  exact ⟨he,le_antisymm (h1.2 he) (h2.2 he.symm)⟩

def entry (e : Bool) := if e then log 2 else log 2 / 2

def deposit (e : Bool) := paidLayers 0.1 (exp (-(entry e))) id

def Z (e : Bool) := Size.mix (deposit e) (fun M n => (test e).unrestricted M (min M 1) n)

theorem slope (e : Bool) : (∀ᶠ n in atTop, 0 < Z e n) ∧
    Tendsto (fun n => loss (Z e) 0.6 n / log n) atTop
      (𝓝 (entry e / log 2 - e.toNat)) := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hk : 0 < entry e := by cases e <;> simp [entry] <;> positivity
  have hp : Formation (deposit e) (entry e) 1 := by
    simpa [deposit] using serial_price (show (0:ℝ) < 0.1 by norm_num)
      (show exp (-(entry e)) ∈ Ioo (0:ℝ) 1 from ⟨exp_pos _,exp_lt_one_iff.mpr (by linarith)⟩)
  have hr := (index e).1
  have hd : demand 0.40 0.50 (test e).root < 0.80 := by norm_num [demand,ideal,hr]
  obtain ⟨m,_,h⟩ := (test e).population (by norm_num) hd.le
  have hs := (h _ ((test e).prepaid (fun M => min M 1) (fun _ => min_le_left _ _)
    (fun _ h => le_min h le_rfl) m).1 hp).2 hd
  refine ⟨((test e).share hs).1,?_⟩
  have ha : Profiles.exponent (demand 0.40 0.50 (test e).root) 0.80 = log 2 :=
    by norm_num [Profiles.exponent,demand,ideal,hr]
  rw [ha] at hs
  have hv := ((test e).surplus_price hs hk hl).2.1 rfl
  rw [hr,(index e).2,show ideal 0.40 0.50 0.8 = 0.6 by norm_num [ideal]] at hv
  exact hv

/-- Charging the higher exponential preparation price still wins on raw mass. -/
theorem reversed : entry false < entry true ∧
    Tendsto (fun n => Z true n / Z false n) atTop atTop := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  refine ⟨by simp [entry,hl],win (slope true).1 (slope false).1 (by norm_num)
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    (slope true).2 (slope false).2 ?_⟩
  simp [entry]
  field_simp
  linarith

end RenewableSelfRevision.Ensemble.Example
