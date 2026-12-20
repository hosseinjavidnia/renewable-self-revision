import RenewableSelfRevision.Predictor.Detector
import RenewableSelfRevision.Learning.Gate

noncomputable section
namespace RenewableSelfRevision.Predictor
open RenewableSelfRevision.Learning MeasureTheory ProbabilityTheory Set Real Topology Filter
open scoped ENNReal NNReal Classical

variable {Ω : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} {F : Filtration ℕ m}

def lo (y e : ℝ) := max 0 (y-e)
def hi (y e : ℝ) := min 1 (y+e)

theorem endpoints {S y p c β : ℝ} (hs : S ∈ Icc (0:ℝ) 1) (hy : |y-p| ≤ c)
    (ht : |p-S| ≤ β) :
    lo y (c+β) ≤ S ∧ S ≤ hi y (c+β) ∧
    S - 2*(c+β) ≤ lo y (c+β) ∧ hi y (c+β) ≤ S + 2*(c+β) := by
  rw [abs_le] at hy ht
  exact ⟨max_le hs.1 (by linarith),le_min hs.2 (by linarith),
    le_max_of_le_right (by linarith),min_le_of_right_le (by linarith)⟩

variable {B I : Type*}

theorem recovery_gate (l : List B) (o a : B) (paid : B → Prop) (s u S : B → ℝ)
    (f v : B → I → ℝ) (ha : a ∈ l) (hp : paid a) (hf : ∀ i, 0 ≤ f a i)
    (hv : ∀ b ∈ l, ∀ i, f b i ≤ v b i)
    (hg : u o < s a) (hl : ∀ b ∈ l, s b ≤ S b) (hu : S o ≤ u o) :
    ∃ b, chooseBundle (gate paid s (u o) f) s l = some b ∧
      b ≠ o ∧ paid b ∧ S o < S b ∧ ∀ i, 0 ≤ v b i := by
  cases h : chooseBundle (gate paid s (u o) f) s l with
  | none =>
    have hh := chosen_spec (gate paid s (u o) f) s l
    rw [h,chosen] at hh
    exact (hh a ha ⟨hp,hg,hf⟩).elim
  | some b =>
    have hb := certified_choice paid s S _ _ f v l b h hu hl hv
    exact ⟨b,rfl,fun he => (ne_of_lt hb.2.1) (by rw [he]),hb⟩

variable [Fintype B] [Nonempty B]

structure Block (μ : Measure Ω) (F : Filtration ℕ m) (B I : Type*) where
  trials : B → Assay μ F
  n : ℕ
  η : ℝ
  hn : 0 < n
  hη : η ∈ Ioc (0:ℝ) 1
  k : B → Ω → ℕ
  β : B → ℝ
  S : Ω → B → ℝ
  paid : Ω → B → Prop
  f : Ω → B → I → ℝ
  v : Ω → B → I → ℝ
  l : List B
  o : B

variable (b : Block μ F B I)

def Block.c := fixedRadius b.η (Fintype.card B) b.n

def Block.lower (ω : Ω) (i : B) :=
  lo (empirical (b.trials i) (b.k i ω) ω) (b.c+b.β i)

def Block.upper (ω : Ω) (i : B) :=
  hi (empirical (b.trials i) (b.k i ω) ω) (b.c+b.β i)

def Block.complete (ω : Ω) :=
  ∀ i, count (b.trials i) (b.k i ω) ω = b.n ∧ b.S ω i ∈ Icc (0:ℝ) 1 ∧
    |average (b.trials i) (b.k i ω) ω-b.S ω i| ≤ b.β i

def Block.gap (ω : Ω) :=
  ∃ a ∈ b.l, b.paid ω a ∧ (∀ j, 0 ≤ b.f ω a j) ∧
    4*b.c+2*(b.β a + b.β b.o) < b.S ω a - b.S ω b.o

def Block.success :=
  {ω | ∃ i, chooseBundle (gate (b.paid ω) (b.lower ω) (b.upper ω b.o) (b.f ω))
    (b.lower ω) b.l = some i ∧ i ≠ b.o ∧ b.paid ω i ∧ b.S ω b.o < b.S ω i ∧
      ∀ j, 0 ≤ b.v ω i j}

omit [Nonempty B] in
theorem Block.gap_success {ω : Ω} (h : ω ∉ missFamily b.trials b.η b.n)
    (hc : b.complete ω) (hg : b.gap ω)
    (hf : ∀ i ∈ b.l, ∀ j, b.f ω i j ≤ b.v ω i j) : ω ∈ b.success := by
  obtain ⟨a,ha,hp,hf',hd⟩ := hg
  have he (i : B) : b.lower ω i ≤ b.S ω i ∧ b.S ω i ≤ b.upper ω i ∧
      b.S ω i - 2*(b.c+b.β i) ≤ b.lower ω i ∧
      b.upper ω i ≤ b.S ω i+2*(b.c+b.β i) :=
    endpoints (hc i).2.1 (check_ok b.trials h i (hc i).1) (hc i).2.2
  exact recovery_gate b.l b.o a _ _ _ _ _ _ ha hp hf' hf
    (by linarith [(he a).2.2.1,(he b.o).2.2.2])
    (fun i _ => (he i).1) (he b.o).2.1

variable [IsProbabilityMeasure μ]

theorem Block.recovery {J D : Type*} [Fintype J] [Fintype D] [Nonempty J] [Nonempty D]
    (s : Schedule μ F J D) (R E : Set Ω) {ηF : ℝ} (he : μ.real E ≤ ηF)
    (hr : ∀ ω ∈ R, ω ∉ s.bad → b.complete ω ∧ b.gap ω)
    (hf : ∀ ω ∈ R, ω ∉ E → ∀ i ∈ b.l, ∀ j, b.f ω i j ≤ b.v ω i j) :
    max 0 (μ.real R - (s.η₀+s.ηd+b.η+ηF)) ≤ μ.real (R ∩ b.success) := by
  have hh := finite_checks b.trials b.hη.1 b.hη.2
    (show (0:ℝ)<b.n by exact_mod_cast b.hn)
  have he' := (measureReal_union_le ..).trans (add_le_add s.errors hh)
  refine first_passage ((measureReal_union_le ..).trans (add_le_add he' he)) ?_
  intro ω hω h
  have hc := hr ω hω (fun hs => h (Or.inl (Or.inl hs)))
  exact ⟨hω,b.gap_success (fun hs => h (Or.inl (Or.inr hs)))
    hc.1 hc.2 (hf ω hω (fun hs => h (Or.inr hs)))⟩

end RenewableSelfRevision.Predictor
