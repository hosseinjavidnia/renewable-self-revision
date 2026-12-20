import RenewableSelfRevision.Supply.Diagonal

/-! A label is a resolved one-period outcome. Distinct outcomes leading
to the same state are added, with no renormalization for missing ones. -/
noncomputable section
namespace RenewableSelfRevision.Supply
open Finset Matrix Relation Sparse Filter Topology
open scoped Classical
variable {X Y S W : Type*}

abbrev Next (X W : Type*) := X → W → Option X

def link (F : Next X W) (x y : X) := ∃ w, F x w = some y

abbrev arrive (F : Next X W) := ReflTransGen (link F)

def installedAt (A : Set X) (F : Next X W) (y : X) := ∃ x ∈ A, arrive F x y

def value (f : X → ℝ) : Option X → ℝ
  | none => 0
  | some x => f x

def expand [Fintype W] (p : W → ℝ) (F : Next X W) (f : X → ℝ) : ℕ → X → ℝ
  | 0 => f
  | n+1 => fun x => ∑ w, p w * value (expand p F f n) (F x w)

def test (D : X → Prop) (x : X) : ℝ := if D x then 1 else 0

def kernel [Fintype W] (p : W → ℝ) (F : Next S W) : Matrix S S ℝ :=
  of fun i j => ∑ w, if F i w = some j then p w else 0

theorem test_nonneg (D : X → Prop) : 0 ≤ test D := by
  intro i
  simp [test]
  split <;> simp

theorem test_mono {D : X → Prop} {E : Y → Prop} {x : X} {y : Y} (h : D x → E y) :
    test D x ≤ test E y := by unfold test; split_ifs <;> grind

theorem value_nonneg {f : X → ℝ} (hf : 0 ≤ f) (x : Option X) : 0 ≤ value f x := by
  cases x
  · exact le_rfl
  · exact hf _

variable [Fintype W] {p : W → ℝ} {F : Next X W}

theorem expand_nonneg (hp : ∀ w, 0 < p w) {f : X → ℝ} (hf : 0 ≤ f) (n : ℕ) :
    0 ≤ expand p F f n := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    intro i
    exact sum_nonneg fun w _ => mul_nonneg (hp w).le (value_nonneg ih _)

theorem expand_pos (hp : ∀ w, 0 < p w) {f : X → ℝ} (hf : 0 ≤ f) (n : ℕ) (x : X) :
    0 < expand p F f (n+1) x ↔ ∃ w y, F x w = some y ∧ 0 < expand p F f n y := by
  rw [expand,sum_pos_iff_of_nonneg (fun w _ => mul_nonneg (hp w).le
    (value_nonneg (expand_nonneg hp hf n) _))]
  constructor
  · rintro ⟨w,_,hw⟩
    cases he : F x w with
    | none => simp [he,value] at hw
    | some y =>
      rw [he,value] at hw
      exact ⟨w,y,he,pos_of_mul_pos_right hw (hp _).le⟩
  rintro ⟨w,y,he,hh⟩
  exact ⟨w,mem_univ _,by rw [he,value]; exact mul_pos (hp _) hh⟩

theorem scan (hp : ∀ w, 0 < p w) (x : X) (D : X → Prop) :
    (∃ n, 0 < expand p F (test D) n x) ↔ ∃ y, arrive F x y ∧ D y := by
  constructor
  · rintro ⟨n,h⟩
    induction n generalizing x with
    | zero => exact ⟨x,.refl,by by_contra hn; simp [expand,test,hn] at h⟩
    | succ n ih =>
      obtain ⟨w,y,he,hh⟩ := (expand_pos hp (test_nonneg D) n x).mp h
      obtain ⟨z,hz,hD⟩ := ih y hh
      exact ⟨z,hz.head ⟨w,he⟩,hD⟩
  rintro ⟨y,h,hy⟩
  induction h using ReflTransGen.head_induction_on with
  | refl => exact ⟨0,by simp [expand,test,hy]⟩
  | head h _ ih =>
    obtain ⟨n,hn⟩ := ih
    obtain ⟨w,he⟩ := h
    exact ⟨n+1,(expand_pos hp (test_nonneg D) _ _).mpr ⟨w,_,he,hn⟩⟩

variable {T : Next S W}

theorem kernel_nn (hp : ∀ w, 0 < p w) (T : Next S W) : NN (kernel p T) := by
  intro i j
  exact sum_nonneg fun w _ => by split; exact (hp _).le; exact le_rfl

theorem kernel_edge (hp : ∀ w, 0 < p w) : edge (kernel p T) = link T := by
  funext i j
  apply propext
  simp only [edge,kernel,of_apply,link]
  rw [sum_pos_iff_of_nonneg (by intro w _; split; exact (hp w).le; exact le_rfl)]
  simp only [mem_univ,true_and]
  apply exists_congr
  intro w
  split <;> simp_all

variable [Fintype S]

theorem kernel_value (p : W → ℝ) (F : Next S W) (f : S → ℝ) (i : S) :
    (kernel p F *ᵥ f) i = ∑ w, p w * value f (F i w) := by
  simp only [mulVec,dotProduct,kernel,of_apply,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  cases F i w <;> simp [value,ite_mul]

theorem kernel_power [DecidableEq S] (p : W → ℝ) (F : Next S W) (f : S → ℝ) (n : ℕ) :
    (kernel p F)^n *ᵥ f = expand p F f n := by
  induction n with
  | zero => simp [expand]
  | succ n ih =>
    rw [pow_succ',←mulVec_mulVec,ih]
    exact funext fun i => kernel_value p F _ i

end RenewableSelfRevision.Supply
