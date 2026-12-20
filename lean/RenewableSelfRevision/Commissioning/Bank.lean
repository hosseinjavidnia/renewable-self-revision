import RenewableSelfRevision.Commit.Digital
import RenewableSelfRevision.Learning.Weighted
import RenewableSelfRevision.Founding.Theorem

noncomputable section
namespace RenewableSelfRevision.Commissioning
open Filter Set Topology Finset RenewableSelfRevision.Learning RenewableSelfRevision.Commit
open scoped Classical

/-- Only the indicator of an eligible report and a signed, paid readout
are visible. A failed prefix has neither credit nor a signed observation. -/
structure Arm where
  amount : Device
  live : amount.S → Bool
  off : ∀ z, live z = false → amount.v z = 0

def Arm.pulse (A : Arm) : Device where
  S := A.amount.S
  outcomes := A.amount.outcomes
  p := A.amount.p
  v z := if A.live z then 1 else 0
  ok := A.amount.ok
  signed z := by split <;> norm_num

theorem Arm.bounded (A : Arm) : |A.amount.value| ≤ A.pulse.value := by
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro i _
  rw [abs_mul,abs_of_nonneg (A.amount.ok.nn i)]
  apply mul_le_mul_of_nonneg_left _ (A.amount.ok.nn i)
  change |A.amount.v i| ≤ if A.live i then 1 else 0
  cases h : A.live i
  · simp [A.off i h]
  simpa using A.amount.signed i

abbrev End := Bool × ((Bool × Bool) ⊕ Fin 4)
abbrev Index := Bool ⊕ (Bool × (Axis.Cell ⊕ End))
local instance : DecidableEq Index := fun _ _ => Classical.propDecidable _
abbrev Bank := Index → Arm
def values (A : Bank) := fun i => (A i).amount
def flags (A : Bank) := fun i => (A i).pulse
abbrev History (A : Bank) (n : ℕ) := Data (values A) n

variable {n q : ℕ} {δ α r : ℝ} (A : Bank)

def sound (δ : ℝ) (x : History A n) :=
  covered (values A) δ x ∧ covered (flags A) δ x

def paid (δ : ℝ) (x : History A n) :=
  if sound A δ x then chance (values A) x else 0

theorem nonnegative (δ : ℝ) (x : History A n) :
    paid A δ x ∈ Icc 0 (chance (values A) x) := by
  unfold paid
  have hh := (normalized (values A) n).nn x
  split <;> exact ⟨by linarith, by linarith⟩

theorem mass (hn : 0 < n) (ha : δ ∈ Ioc (0:ℝ) 1) :
    ∑ x : History A n, paid A δ x ∈ Icc (1-148*δ) 1 := by
  have hall := normalized (values A) n
  refine ⟨?_,(sum_le_sum (fun x _ => (nonnegative A δ x).2)).trans_eq hall.sum⟩
  have hh (x : History A n) :
      (if covered (values A) δ x then chance (values A) x else 0) +
      (if covered (flags A) δ x then chance (flags A) x else 0) ≤
      paid A δ x + chance (values A) x := by
    change (if covered (values A) δ x then chance (values A) x else 0) +
      (if covered (flags A) δ x then chance (values A) x else 0) ≤ _
    have hx := hall.nn x
    by_cases h : covered (values A) δ x <;> by_cases k : covered (flags A) δ x <;>
      simp [paid,sound,h,k,hx]
  have hb := sum_le_sum (s:=Finset.univ) fun x _ => hh x
  rw [sum_add_distrib,sum_add_distrib,hall.sum] at hb
  have hv := add_le_add (joint (values A) hn ha) (joint (flags A) hn ha)
  have hc : Fintype.card Index = 74 := by simp [Index,End,Axis.Cell,Axis.Side]
  rw [hc] at hv
  have hfinal := hv.trans hb
  norm_num at hfinal
  linarith only [hfinal]

def denominator (q : ℕ) (x : History A n) := Axis.record (flags A) q x
def read (q : ℕ) (x : History A n) (i : Index) :=
  Axis.record (values A) q x i / denominator A q x i

structure Cost (α r : ℝ) where
  q : ℕ
  n : ℕ
  hq : 0 < q
  hn : 0 < n
  ha : α/148 ∈ Ioc (0:ℝ) 1
  precision : 1/(q:ℝ) + radius (α/148) n < min 0.04 (r/20)

theorem purchase (ha : α ∈ Ioc (0:ℝ) 1) (hr : 0 < r) : Nonempty (Cost α r) := by
  have h : α/148 ∈ Ioc (0:ℝ) 1 := ⟨by linarith [ha.1],by linarith [ha.2]⟩
  obtain ⟨q,hq,hn⟩ := Axis.accuracy (r:=min 0.04 (r/20)) (by positivity) h
  obtain ⟨n,h₁,h₂⟩ := ((eventually_gt_atTop 0).and hn).exists
  exact ⟨q,n,hq,h₁,h,h₂⟩

def close (r : ℝ) (F : Index → ℝ) :=
  ∀ i, 0.25 ≤ (A i).pulse.value ∧
    |(A i).amount.value / (A i).pulse.value - F i| ≤ r/2

theorem accurate {F : Index → ℝ} (h : close A r F) (c : Cost α r)
    {x : History A c.n} (hx : sound A (α/148) x) (i : Index) :
    1/5 ≤ denominator A c.q x i ∧ |(read A c.q x i:ℝ)-F i| ≤ r := by
  obtain ⟨hp,he⟩ := h i
  have hv := Axis.stored _ c.hq x hx.1 i
  have hl := Axis.stored (flags A) c.hq x hx.2 i
  have hd : (0.2:ℝ) ≤ denominator A c.q x i := by
    change (0.25:ℝ) ≤ (flags A i).value at hp
    unfold denominator
    linarith [(abs_le.mp hl).1,(lt_min_iff.mp c.precision).1]
  refine ⟨by rw [←Rat.cast_le (K:=ℝ)];push_cast;linarith,?_⟩
  rw [read,Rat.cast_div]
  refine (abs_sub_le _ _ _).trans ((add_le_add (conditional_error (A i).bounded hv hl hd
    (by norm_num) (by linarith)) he).trans ?_)
  have hs := (lt_min_iff.mp c.precision).2
  norm_num at hs ⊢
  linarith only [hs]

def approved (c : Cost α r) := ∑ x : History A c.n, paid A (α/148) x

theorem credit (c : Cost α r) : approved A c ∈ Icc (1-α) 1 := by
  have hh := mass A c.hn c.ha
  rw [show (1:ℝ)-148*(α/148) = 1-α by ring] at hh
  exact hh

theorem marginal (c : Cost α r) (V : History A c.n → ℝ) (v : ℝ)
    (h : ∀ x, sound A (α/148) x → V x = v) :
    (∑ x, paid A (α/148) x * V x) = approved A c * v := by
  rw [approved,sum_mul]
  apply sum_congr rfl
  intro x _
  by_cases hx : sound A (α/148) x
  · rw [h x hx]
  simp [paid,hx]

end RenewableSelfRevision.Commissioning
