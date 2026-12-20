import RenewableSelfRevision.Recovery.Gauge
noncomputable section
namespace RenewableSelfRevision.Recovery
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation
open scoped RealInnerProductSpace Classical

variable {i : Plant} {C p ε : ℝ}
open MeasureTheory RenewableSelfRevision.Predictor
open scoped ENNReal
variable {α τ : ℝ} {n : ℕ}
namespace Tape
namespace Gauge
variable {h x d : ℝ}
open RenewableSelfRevision.Commit

abbrev Test := Bool × Bool

theorem between (hc : C ∈ survival i) : C ∈ Ioc (0.998:ℝ) 1 := by
  cases i
  · exact ⟨by linarith [show (0.999:ℝ) < C from hc.1],hc.2⟩
  exact hc

theorem nonnegative (hc : C ∈ survival i)
    {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) (x : Bool) : 0 ≤ weight (C*a) x := by
  have hh : 0 < C := by linarith [(between hc).1]
  cases x
  · exact sub_nonneg.mpr (mul_le_one₀ (between hc).2 ha.1.le ha.2.le)
  exact mul_nonneg hh.le ha.1.le

def diff (x : Test) : ℤ := x.1.toNat - (x.2.toNat:ℤ)
def meter (hc : C ∈ survival i) (hh : Good h) (b : Bool) : Device where
  S := Test
  outcomes := inferInstance
  p x := weight (C*f i b h) x.1 * weight (C*f i b (-h)) x.2
  v x := diff x
  ok := by
    refine ⟨fun x => mul_nonneg (nonnegative hc (hh.2.2 i b).1 _)
      (nonnegative hc (hh.2.2 i b).2.1 _),?_⟩
    simp [Fintype.sum_prod_type,weight]
    ring
  signed := by rintro ⟨_|_,_|_⟩ <;>norm_num [diff]

theorem expected (hc : C ∈ survival i) (hh : Good h) (b : Bool) :
    (meter hc hh b).value = C*f i b h-C*f i b (-h) := by
  simp [Device.value,expectation,meter,Fintype.sum_prod_type,weight,diff]
  ring

def reading (h : ℝ) (x : Fin n → Test) := ((∑ j, diff (x j)):ℝ)/n/(2*h)
def positive (h : ℝ) (x : Fin n → Test) := 0.02 < reading h x
theorem registered (hc : C ∈ survival i) (hh : Good h) (b : Bool) (x : Fin n → Test)
    (hx : |(meter hc hh b).average x-(meter hc hh b).value| ≤ 0.002*h) :
    |reading h x-C*deriv (f i b) 0| ≤ 0.002 ∧ (positive h x ↔ b = true) := by
  have hp := hh.1
  obtain ⟨hl,hu⟩ := between hc
  have he : reading h x = (meter hc hh b).average x/(2*h) := by
    simp [reading,Device.average,meter]
  have hb : (meter hc hh b).value/(2*h) = C*central (f i b) h := by
    rw [expected,central];ring
  have hw : |reading h x-C*central (f i b) h| ≤ 0.001 := by
    rw [he,←hb,←sub_div,abs_div,abs_of_pos (by positivity : 0 < 2*h),
      div_le_iff₀ (by positivity)]
    linarith
  have hv : |C*central (f i b) h-C*deriv (f i b) 0| ≤ 0.001 := by
    rw [←mul_sub,abs_mul,abs_of_pos (by linarith : 0 < C)]
    exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans (hh.2.2 i b).2.2.le
  have ht := (abs_sub_le (reading h x) (C*central (f i b) h)
    (C*deriv (f i b) 0)).trans (add_le_add hw hv)
  have he' := mul_le_mul hl.le (local_rate i b).2.1.le (by norm_num) (by linarith)
  refine ⟨by linarith,?_⟩
  rw [abs_le] at ht
  cases b <;>simp [sign,positive] at he' ⊢ <;>linarith [ht.1,ht.2]

theorem available (hc : C ∈ survival i) (hh : Good h) (b : Bool)
    (hn : 0 < n) (ha : α ∈ Ioc (0:ℝ) 1)
    (hu : radius α n < 0.002*h) :
    let B := meter hc hh b
    1-α ≤ (series B n).prob.real {x | positive h x ↔ b = true} := by
  intro B
  have hi : (1:ℝ) ≤ n := by exact_mod_cast hn
  refine le_trans (sub_le_sub_left (div_le_self ha.1.le
    (by nlinarith : 1 ≤ (n:ℝ)*(n+1))) _) ((B.coverage hn ha).trans ?_)
  rw [series_freq]
  apply Finset.sum_le_sum
  intro x _
  have hp := (B.normalized n).nn x
  split
  · rename_i h
    split
    · exact le_rfl
    rename_i hh'
    exact (hh' (registered hc hh b x (h.trans hu.le)).2).elim
  split <;>first | exact le_rfl | exact hp

end Gauge
end Tape
end RenewableSelfRevision.Recovery
