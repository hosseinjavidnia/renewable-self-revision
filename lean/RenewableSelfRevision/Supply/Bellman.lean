import RenewableSelfRevision.Supply.Timing

/-! Payment precedes capture. The disabled contribution for a deployment
with n later rounds is b^n * d n, independently of active stock. -/
noncomputable section
namespace RenewableSelfRevision.Supply
open Finset Matrix Sparse Filter Topology
open scoped Classical

structure Lane (S : Type*) where
  K : Matrix S S ℝ
  M : ℕ
  b : ℝ
  u : ℝ
  q : ℝ
  d : ℕ → S → ℝ
  nn : NN K
  hb : 0 < b
  hu : u ∈ Set.Icc (0:ℝ) 1
  hq : q ∈ Set.Icc (0:ℝ) 1

namespace Lane
variable {S : Type*} (D : Lane S)
abbrev Value (S : Type*) := ℕ → S → ℝ

def fill (F : Value S) (h : ℕ) (i : S) :=
  (1-D.q)*F h i + D.q*F (min D.M (h+1)) i
def bypass (F : Value S) (h : ℕ) (i : S) := D.b * D.fill F h i

theorem fill_le {F G : Value S} (h : ∀ i ≤ D.M, F i ≤ G i) {a : ℕ} (ha : a ≤ D.M) :
    D.fill F a ≤ D.fill G a := fun i =>
  add_le_add (mul_le_mul_of_nonneg_left (h _ ha i) (sub_nonneg.mpr D.hq.2))
    (mul_le_mul_of_nonneg_left (h _ (min_le_left _ _) i) D.hq.1)

theorem fill_mono {F : Value S} (h : ∀ i j, i ≤ j → j ≤ D.M → F i ≤ F j)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ D.M) : D.fill F a ≤ D.fill F b := fun i =>
  add_le_add (mul_le_mul_of_nonneg_left (h _ _ hab hb i) (sub_nonneg.mpr D.hq.2))
    (mul_le_mul_of_nonneg_left (h _ _ (min_le_min_left _ (Nat.add_le_add_right hab 1))
      (min_le_left _ _) i) D.hq.1)

variable [Fintype S]
def draw (n : ℕ) (F : Value S) (h : ℕ) (i : S) :=
  (D.K *ᵥ D.fill F (h-1)) i + D.b^n * D.d n i

def offerValue (n : ℕ) (F : Value S) (h : ℕ) (i : S) :=
  if h=0 then D.bypass F h i else D.draw n F h i

def greedy : ℕ → Value S
  | 0 => fun _ _ => 1
  | n+1 => fun h i => (1-D.u)*D.bypass (greedy n) h i + D.u*D.offerValue n (greedy n) h i

def gain (n h : ℕ) (i : S) :=
  D.offerValue n (D.greedy n) h i - D.bypass (D.greedy n) h i

def optimal : ℕ → Value S
  | 0 => fun _ _ => 1
  | n+1 => fun h i => (1-D.u)*D.bypass (optimal n) h i +
      D.u*max (D.bypass (optimal n) h i) (D.offerValue n (optimal n) h i)

theorem gain_zero (n : ℕ) : D.gain n 0 = 0 := by ext; simp [gain,offerValue]

theorem gain_eq {h : ℕ} (hh : 0 < h) (n : ℕ) (i : S) :
    D.gain n h i =
    (D.K *ᵥ D.fill (D.greedy n) (h-1)) i + D.b^n * D.d n i - D.b * D.fill (D.greedy n) h i :=
  by rw [gain,offerValue,if_neg hh.ne',draw,bypass]

theorem rec_greedy (n h : ℕ) (i : S) :
    D.greedy (n+1) h i = D.b * D.fill (D.greedy n) h i + D.u * D.gain n h i := by
  simp only [greedy,gain,bypass]
  ring

theorem criterion (hu : 0 < D.u) :
    (∀ n h, h ≤ D.M → D.greedy n h = D.optimal n h) ↔
    (∀ n h, h ≤ D.M → 0 ≤ D.gain n h) := by
  have he {F G : Value S} (hh : ∀ h ≤ D.M, F h = G h) (n h : ℕ) (hm : h ≤ D.M) (i : S) :
      D.bypass F h i = D.bypass G h i ∧ D.offerValue n F h i = D.offerValue n G h i := by
    have eq (a : ℕ) (ha : a ≤ D.M) : D.fill F a = D.fill G a := by
      ext
      simp only [fill,hh a ha,hh _ (min_le_left D.M _)]
    simp only [bypass,offerValue,draw,eq h hm,eq (h-1) (by omega)]
    simp
  constructor
  · intro h n a ha i
    have hh := congrFun (h (n+1) a ha) i
    obtain ⟨hb,ho⟩ := he (h n) n a ha i
    simp only [greedy,optimal,←hb,←ho] at hh
    have hu' := mul_left_cancel₀ hu.ne' (add_left_cancel hh)
    exact sub_nonneg.mpr (le_max_left _ _ |>.trans_eq hu'.symm)
  intro h n
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    intro a ha
    ext i
    obtain ⟨hb,ho⟩ := he ih n a ha i
    simp only [greedy,optimal,←hb,←ho,max_eq_right (sub_nonneg.mp (h n a ha i))]

theorem fixed_skip (n h : ℕ) (i : S) :
    D.bypass (D.greedy n) h i - D.greedy (n+1) h i = -D.u * D.gain n h i := by
  rw [rec_greedy,bypass]
  ring

end Lane
end RenewableSelfRevision.Supply
