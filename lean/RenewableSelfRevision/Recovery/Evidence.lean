import RenewableSelfRevision.Recovery.Slot
noncomputable section
namespace RenewableSelfRevision.Recovery
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation
open scoped RealInnerProductSpace Classical

variable {i : Plant} {C p ε : ℝ}
open MeasureTheory RenewableSelfRevision.Predictor
open scoped ENNReal
variable {α τ : ℝ} {n : ℕ}
namespace Tape
open RenewableSelfRevision.Commit

def bit (hp : p ∈ Icc (0:ℝ) 1) : Slot := ⟨Bool,inferInstance,weight p,(Trial.flip p hp).ok⟩
theorem chance (hp : p ∈ Icc (0:ℝ) 1) :
    (bit hp).prob.real {x | x = true} = p := by
  rw [Slot.freq]
  change (∑ x : Bool, @ite ℝ (x ∈ {y : Bool | y = true}) (Classical.propDecidable _) (weight p x) 0) = p
  simp [weight]

def series (B : Device) (n : ℕ) : Slot :=
  ⟨Fin n → B.S,inferInstance,B.probability,B.normalized n⟩

theorem series_freq (B : Device) (E : Set (Fin n → B.S)) :
    (series B n).prob.real E = ∑ x, if x ∈ E then B.probability x else 0 := by
  rw [Slot.freq]
  rfl

theorem confidence (B : Device) (hn : 0 < n) (ha : α ∈ Ioc (0:ℝ) 1)
    (hu : radius α n < 0.009) :
    1-α ≤ (series B n).prob.real {x | |B.average x-B.value| < 0.009} := by
  rw [series_freq]
  have hi : (1:ℝ) ≤ n := by exact_mod_cast hn
  refine le_trans (sub_le_sub_left (div_le_self ha.1.le
    (by nlinarith : 1 ≤ (n:ℝ)*(n+1))) _) ((B.coverage hn ha).trans ?_)
  apply Finset.sum_le_sum
  intro x _
  have hp := (B.normalized n).nn x
  split
  · rename_i h
    split
    · exact le_rfl
    rename_i hn
    exact (hn (h.trans_lt hu)).elim
  split <;>first | exact le_rfl | exact hp

def loss (hs : C ∈ survival i) (b : Bool) :=
  Trial.flip (1-value i C b true) (by
    obtain ⟨hl,hu,hl',hu',_⟩ := tests hs
    rw [value];split <;>constructor <;>linarith)

def accepts (x : Fin n → Pairing) :=
  (n:ℤ) < 24*∑ j, count (x j)

def cleared (x : Fin n → Bool) :=
  1000*(∑ j,(x j).toNat) + 9*n < 200*n

theorem effect (hs : C ∈ survival i) (b : Bool) (hn : 0 < n)
    (x : Fin n → Pairing)
    (hx : |(pairs hs b).average x-(pairs hs b).value| < 0.009) :
    accepts x ↔ b = true := by
  have hh := (tests hs).2.2.2.2.1
  rw [mean,abs_lt] at hx
  have he : accepts x ↔ (1:ℝ)/24 < (pairs hs b).average x := by
    rw [Device.average,lt_div_iff₀ (by positivity)]
    change _ ↔ 1/24 * (n:ℝ) < ∑ j,(count (x j):ℝ)
    rw [accepts,←Int.cast_lt (R:=ℝ)]
    push_cast
    constructor <;>intro h <;>linarith
  rw [he]
  cases b <;>simp [sign] at hx ⊢ <;>linarith [hx.1,hx.2]

theorem validation (hs : C ∈ survival i) (b : Bool) (hn : 0 < n)
    (x : Fin n → Bool)
    (hx : |(loss hs b).average x-(loss hs b).value| < 0.009) :
    cleared x ↔ b = true := by
  obtain ⟨_,h₁,h₂,_⟩ := Calibration.gaps hs
  have hv : (loss hs b).value = 1-value i C b true := Trial.hit .. 
  rw [hv,abs_lt] at hx
  have he : cleared x ↔ (loss hs b).average x < 0.191 := by
    rw [Device.average,div_lt_iff₀ (by positivity)]
    change _ ↔ (∑ j, (bitValue (x j))) < 0.191*(n:ℝ)
    have ht (y : Bool) : bitValue y = (y.toNat:ℝ) := by cases y <;>norm_num [bitValue]
    rw [cleared,←Nat.cast_lt (α:=ℝ)]
    simp only [ht];push_cast
    constructor <;>intro h <;>linarith
  rw [he]
  cases b <;>simp [value] at hx ⊢ <;>linarith [hx.1,hx.2]

end Tape
end RenewableSelfRevision.Recovery
