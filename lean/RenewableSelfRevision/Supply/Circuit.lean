import RenewableSelfRevision.Supply.Walk

noncomputable section
namespace RenewableSelfRevision.Supply
open Finset Matrix Relation Sparse Filter Topology
open scoped Classical
variable {X W : Type} {F : Next X W} {x y z : X} {v w : List W}
  {A : Set X} {m : W → ℝ} {a b : ℝ}

def score (m : W → ℝ) (w : List W) := (w.map m).sum

def circuit (A : Set X) (F : Next X W) (w : List W) :=
  0 < w.length ∧ ∃ x, installedAt A F x ∧ Walk F x w x

def high (A : Set X) (F : Next X W) (m : W → ℝ) (a : ℝ) :=
  ∀ C : ℝ, ∃ x ∈ A, ∃ w y, Walk F x w y ∧ a*w.length+C < score m w

theorem score_append (m : W → ℝ) (v w : List W) : score m (v++w) = score m v + score m w :=
  by simp [score]

theorem score_repeat (m : W → ℝ) (w : List W) (n : ℕ) :
    score m (List.replicate n w).flatten = n*score m w := by
  induction n with
  | zero => simp [score]
  | succ n ih =>
    rw [List.replicate_succ,List.flatten_cons,score_append,ih,Nat.cast_succ]; ring

theorem length_repeat (w : List W) (n : ℕ) : (List.replicate n w).flatten.length = n*w.length := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,List.flatten_cons,List.length_append,ih,Nat.succ_mul,add_comm]

theorem repeat_high (hc : circuit A F w) (hm : a*w.length < score m w) : high A F m a := by
  obtain ⟨_,i,⟨j,hj,hji⟩,h⟩ := hc
  obtain ⟨v,hv⟩ := walked hji
  intro C
  obtain ⟨n,hn⟩ := exists_nat_gt ((a*v.length+C-score m v)/(score m w-a*w.length))
  rw [div_lt_iff₀ (sub_pos.mpr hm)] at hn
  refine ⟨j,hj,_,_,hv.append (h.repeat n),?_⟩
  rw [List.length_append,length_repeat,Nat.cast_add,Nat.cast_mul,score_append,score_repeat]
  linarith

variable [Fintype W]

def words (W : Type) [Fintype W] (n : ℕ) :=
  (range (n+1)).biUnion fun i => Markov.histories W i

theorem word_iff (n : ℕ) (w : List W) : w ∈ words W n ↔ w.length ≤ n := by
  simp [words, Nat.lt_succ]

variable [Fintype X]

theorem deficit (m : W → ℝ) (a : ℝ) (n : ℕ) : ∃ C : ℝ, ∀ w : List W,
    w.length ≤ n → score m w ≤ a*w.length+C := by
  obtain ⟨c,hc⟩ := ((words W n).finite_toSet.image (fun w => score m w - a*w.length)).bddAbove
  refine ⟨c,fun w hw => ?_⟩
  have he : score m w - a*w.length ≤ c := hc ⟨w,(word_iff _ _).mpr hw,rfl⟩
  linarith

omit [Fintype W] in
theorem strip (hl : ∀ b : List W, circuit A F b → b.length ≤ Fintype.card X →
    score m b ≤ a*b.length) {C : ℝ}
    (hc : ∀ b : List W, b.length ≤ Fintype.card X → score m b ≤ a*b.length+C)
    (hx : x ∈ A) (h : Walk F x w y) : score m w ≤ a*w.length+C := by
  induction w using WellFounded.induction (measure List.length).wf with
  | h w ih =>
    by_cases hw : w.length ≤ Fintype.card X
    · exact hc w hw
    obtain ⟨u,b,v,z,eq,hu,hb,hv,hp,hn⟩ := h.pump (le_of_not_ge hw)
    have hg := hl _ ⟨hp,z,⟨x,hx,hu.reach⟩,hb⟩ hn
    have hh := ih (u++v) (by change (u++v).length < w.length; simp [eq]; omega) (hu.append hv)
    rw [eq]
    simp only [score_append,List.length_append,Nat.cast_add] at hh ⊢
    linarith

theorem high_iff :
    high A F m a ↔ ∃ w, circuit A F w ∧ w.length ≤ Fintype.card X ∧ a*w.length < score m w := by
  constructor
  · intro h
    by_contra! hh
    obtain ⟨C,hC⟩ := deficit m a (Fintype.card X)
    obtain ⟨x,hx,w,y,hw,hm⟩ := h C
    exact hm.not_ge (strip hh hC hx hw)
  rintro ⟨w,hw,_,hm⟩
  exact repeat_high hw hm

theorem marks :
    (∀ n : ℕ, ∃ x ∈ A, ∃ w y, Walk F x w y ∧ (n:ℝ) < score m w) ↔
      ∃ w, circuit A F w ∧ 0 < score m w := by
  constructor
  · intro h
    have hh : high A F m 0 := by
      intro c
      obtain ⟨n,hn⟩ := exists_nat_gt c
      obtain ⟨x,hx,w,y,hw,hg⟩ := h n
      exact ⟨x,hx,w,y,hw,by linarith⟩
    obtain ⟨w,hw,_,hg⟩ := high_iff.mp hh
    exact ⟨w,hw,by simpa using hg⟩
  rintro ⟨w,hw,hg⟩ n
  simpa using repeat_high (m:=m) (a:=0) hw (by simpa using hg) n

end RenewableSelfRevision.Supply
