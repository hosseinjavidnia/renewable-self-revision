import RenewableSelfRevision.Commissioning.Raw
noncomputable section
namespace RenewableSelfRevision.Commissioning
open Set Finset MeasureTheory RenewableSelfRevision.Predictor RenewableSelfRevision.Commit
open RenewableSelfRevision.Recovery RenewableSelfRevision.Recovery.Tape RenewableSelfRevision.Formation
open scoped Classical

variable {i : Plant} {ε α τ : ℝ} {n : ℕ} {d : Desk i n ε α τ} {Z : Shock d}

structure Tail (d : Desk i n ε α τ) (Z : Shock d) where
  eligible : Bool → Bool → Action → Bool → Set d.Ω
  selected : ∀ s b v, eligible s b (correct i b) v =
    {w | Outcome.point i (d.run s (Z s) v w)}
  rival : ∀ s b a, trial i a → a ≠ correct i b →
    d.Allowed s (Z s) b a.1 a.2 (eligible s b a)
  reading : Bool → Bool → Fin 4 → Batch d → ℝ
  price : ∀ s b k x, reading s b k x ∈ Icc (costFloor i) 1

namespace Tail
variable (L : Tail d Z)

def result (s b : Bool) := L.eligible s b (correct i b)
def value (s b : Bool) (k : Fin 4) (x : Batch d) :=
  if delivered d (L.result s b) x then L.reading s b k x else -1

theorem bounded (s b : Bool) (k : Fin 4) (x : Batch d) : |L.value s b k x| ≤ 1 := by
  have hh : 0 ≤ costFloor i := by cases i <;>norm_num [costFloor]
  rw [value]
  split
  · rw [abs_of_nonneg (hh.trans (L.price s b k x).1)]
    exact (L.price s b k x).2
  norm_num

def cell (s b : Bool) (k : Fin 4) : Arm := record d Z s b (L.value s b k) (L.bounded s b k)
def vital (s b : Bool) (k : Fin 4) :=
  (L.cell s b k).amount.value/(L.cell s b k).pulse.value

theorem safety (s b : Bool) (k : Fin 4) :
    (1+costFloor i)*d.score s (Z s) b (L.result s b)-1 ≤ L.vital s b k := by
  let B := L.cell s b k
  let A := score d Z s b (L.result s b)
  have he : A.pulse.value = B.pulse.value := rfl
  have hh := score_law d Z s b (L.result s b)
  have hp : 0 < A.pulse.value := lt_of_lt_of_le (by norm_num) hh.1
  have hc : (1+costFloor i)*A.amount.value-A.pulse.value ≤ B.amount.value := by
    change (1+costFloor i)*(∑ x : Batch d,pmf d x * (if flag d Z s b x then
          (if delivered d (L.result s b) x then 1 else 0) else 0)) -
      (∑ x : Batch d,pmf d x * (if flag d Z s b x then 1 else 0)) ≤
      (∑ x : Batch d,pmf d x * (if flag d Z s b x then L.value s b k x else 0))
    rw [mul_sum,←sum_sub_distrib]
    apply sum_le_sum
    intro x _
    change (1+costFloor i)*(pmf d x * (if flag d Z s b x then
          (if delivered d (L.result s b) x then 1 else 0) else 0)) -
      pmf d x * (if flag d Z s b x then 1 else 0) ≤ pmf d x *
        (if flag d Z s b x then L.value s b k x else 0)
    have hv := mul_le_mul_of_nonneg_left (L.price s b k x).1 ((normalized d).nn x)
    unfold value
    split_ifs <;>linarith
  rw [vital,←hh.2]
  change (1+costFloor i)*(A.amount.value/A.pulse.value)-1 ≤ B.amount.value/B.pulse.value
  rw [←he,←mul_div_assoc,div_sub_one hp.ne',div_le_div_iff_of_pos_right hp]
  exact hc

def mark (s : Bool) : End → ℝ
  | (b,.inl a) => d.score s (Z s) b (L.eligible s b a)
  | (b,.inr k) => L.vital s b k

def apparatus (s : Bool) : End → Arm
  | (b,.inl a) => score d Z s b (L.eligible s b a)
  | (b,.inr k) => L.cell s b k

theorem readout (s : Bool) (x : End) :
    targets (L.apparatus s x) (L.mark s x) ∧
    (L.apparatus s x).pulse.value = d.denominator s (Z s) x.1/2 := by
  rcases x with ⟨b,a|k⟩
  · exact ⟨score_law _ _ _ _ _,pulse d Z s b _ (by intro x;split <;>norm_num)⟩
  have hp : (L.cell s b k).pulse.value = d.denominator s (Z s) b/2 := pulse d Z s b _ _
  exact ⟨⟨hp.symm ▸ (reached d s b (Z s)).1.1,rfl⟩,hp⟩

theorem sound {F : Index → ℝ} (h : ∀ s x, F (endAt s x) = L.mark s x) :
    Nonempty (Terminals d Z F) := by
  refine ⟨L.eligible,fun s b a _ => h s (b,.inl a),?_,L.rival,?_⟩
  · intro s b
    rw [L.selected]
    intro x hx
    exact hx.2.2.2.2.1
  intro s b j
  rw [h,h]
  exact L.safety _ _ _

end Tail
end RenewableSelfRevision.Commissioning
