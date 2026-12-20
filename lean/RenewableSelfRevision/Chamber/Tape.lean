import RenewableSelfRevision.Chamber.Owner

/-! Paths indexed by event boundaries, including deterministic checks and
the opening of a pending phase. The clock may give several distinct events
the same physical time. Valid events stop strictly before failure. -/
noncomputable section
namespace RenewableSelfRevision.Chamber
open scoped Classical
variable {I J O : Type}
open Set
variable {H : Type*}

structure Tape (I J O : Type) (H : Type*) where
  stamp : ℕ → ℝ
  active : ℕ → Prop
  display : ℕ → H
  book : ℕ → List (Step I J O)
  mounted : ℕ → State I J

def crossed (w : List (Step I J O)) :=
  ∃ a r b u v, w = a ++ r :: (b ++ u :: v) ∧ promoted r = 1 ∧ built u = 1

structure Recording (C : Capacity I J) (p : Price I J O)
    (readySet : Set H) (a : Tape I J O H) : Prop where
  paid : ∀ n, a.active n → Steps C p (a.mounted 0) (a.book n) (a.mounted n)
  kit : ∀ n, a.display n ∈ readySet → (a.mounted n).kit = true
  clock : Monotone a.stamp
  origin : ∀ i, 0 ≤ a.stamp i
  past : ∀ i j, i ≤ j → a.active j → a.active i
  launch : a.display 0 ∉ readySet
  recorded : ∀ i j, i ≤ j → a.active j → a.book i <+: a.book j

namespace Tape
variable {C : Capacity I J} {p : Price I J O} (R : Set H) (a : Tape I J O H)

def pivotAt (n : ℕ) := a.active n ∧ crossed (a.book n)

def firstIndex (P : ℕ → Prop) : ℕ :=
  if h : ∃ n, P n then Nat.find h else 0

def pivot := firstIndex a.pivotAt

theorem first_bounds {P : ℕ → Prop} {n : ℕ} (h : P n) :
    P (firstIndex P) ∧ firstIndex P ≤ n := by
  have he : ∃ n, P n := ⟨_,h⟩
  rw [firstIndex,dif_pos he]
  exact ⟨Nat.find_spec he,Nat.find_min' he h⟩

def opens (n : ℕ) := a.active n ∧ a.display n ∈ R

def gate :=
  a.pivotAt a.pivot ∧ ∀ n < a.pivot, ¬ a.opens R n

def enters (m n : ℕ) := m ≤ n ∧ a.opens R n
def first (m : ℕ) := firstIndex (a.enters R m)
def tag (n : ℕ) := contains promoted (a.book n)

def success (A : Set H) (D : ℝ) :=
  a.opens R (a.first R 0) ∧ a.stamp (a.first R 0) ≤ D ∧
  a.tag (a.first R 0) ∧ a.display (a.first R 0) ∈ A

theorem posted (h : Recording C p R a) {n : ℕ} (hn : a.opens R n) (ht : a.tag n) :
    a.pivotAt a.pivot ∧ a.pivot ≤ n := by
  apply first_bounds (P:=a.pivotAt)
  obtain ⟨b,r,l,u,v,i,hw,_,hr,_,hu,_⟩ :=
    irreversible_boundary (h.paid n hn.1) ht (h.kit n hn.2)
  exact ⟨hn.1,b,r,l,u,v,hw,by simp [promoted,hr],by simp [built,hu]⟩

theorem through (h : Recording C p R a) {A : Set H} {D : ℝ} (hs : a.success R A D) :
    a.gate R ∧ a.pivot ≤ a.first R 0 := by
  obtain ⟨hp,he⟩ := a.posted R h hs.1 hs.2.2.1
  refine ⟨⟨hp,?_⟩,he⟩
  intro n hn hr
  have hi : a.enters R 0 n := ⟨Nat.zero_le _,hr⟩
  exact (not_le_of_gt hn) (he.trans (first_bounds hi).2)

theorem aligned (hg : a.gate R) :
    a.first R a.pivot = a.first R 0 := by
  have he : a.enters R a.pivot = a.enters R 0 := by
    funext n
    apply propext
    exact ⟨fun h => ⟨Nat.zero_le _,h.2⟩,fun h => ⟨le_of_not_gt fun h' => hg.2 n h' h.2,h.2⟩⟩
  exact congrArg firstIndex he

def post (A : Set H) (d : ℝ) :=
  let n := a.first R a.pivot
  a.enters R a.pivot n ∧ a.stamp n - a.stamp a.pivot ≤ d ∧ a.tag n ∧ a.display n ∈ A

theorem split (h : Recording C p R a) (A : Set H) (D : ℝ) :
    a.success R A D ↔ a.gate R ∧ a.stamp a.pivot ∈ Icc 0 D ∧
      a.post R A (D - a.stamp a.pivot) := by
  constructor
  · intro hs
    obtain ⟨hg,he⟩ := a.through R h hs
    refine ⟨hg,⟨h.origin _,(h.clock he).trans hs.2.1⟩,?_⟩
    rw [post,a.aligned R hg]
    exact ⟨⟨he,hs.1⟩,by linarith [hs.2.1],hs.2.2⟩
  rintro ⟨hg,_,hu⟩
  rw [post,a.aligned R hg] at hu
  exact ⟨hu.1.2,by linarith [hu.2.1],hu.2.2⟩

theorem immediate (ha : a.opens R a.pivot) (A : Set H) {d : ℝ} (hd : 0 ≤ d) :
    a.post R A d ↔ a.tag a.pivot ∧ a.display a.pivot ∈ A := by
  have hh : a.enters R a.pivot a.pivot := ⟨le_rfl,ha⟩
  have he := first_bounds hh
  have hf : a.first R a.pivot = a.pivot := le_antisymm he.2 he.1.1
  rw [post,hf]
  simp [hh,hd]

end Tape
end RenewableSelfRevision.Chamber
