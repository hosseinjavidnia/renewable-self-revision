import RenewableSelfRevision.Predictor.Uniform

noncomputable section
namespace RenewableSelfRevision.Predictor
open RenewableSelfRevision.Learning MeasureTheory ProbabilityTheory Set Real Topology Filter
open scoped ENNReal NNReal Classical

variable {Ω : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} {F : Filtration ℕ m}

def signal (x y r b : ℝ) :=
  ∀ p ∈ Icc (0:ℝ) 1, |x-p| ≤ r → b < |y-p|

theorem quiet {x y r b p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (hx : |x-p| ≤ r)
    (hy : |y-p| ≤ b) : ¬signal x y r b :=
  fun h => (h p hp hx).not_ge hy

theorem loud {x y r b p q : ℝ} (hx : |x-p| ≤ r) (hy : |y-q| ≤ b)
    (h : 2*r+2*b < |q-p|) : signal x y r b := by
  intro w _ hw
  by_contra! h'
  rw [abs_le] at hx hy hw h'
  rcases lt_abs.mp h with h | h <;> linarith

theorem ring_size (J n : ℕ) :
    Fintype.card (Fin J → Fin n → Bool) = 2^(J*n) := by
  simp [←pow_mul,Nat.mul_comm]

theorem ring_count (T : Assay μ F) (skip n k : ℕ) (ω : Ω)
    (h : count T k ω = (skip:ℝ)+n) : count (T.skip skip) k ω = n := by
  rw [skip_count,h,add_sub_cancel_left,max_eq_right (by positivity)]

variable {J D : Type*} [Fintype J] [Fintype D]

structure Schedule (μ : Measure Ω) (F : Filtration ℕ m) (J D : Type*) where
  baseline : J → Assay μ F
  monitor : J → Assay μ F
  cell : D → J
  skip : D → ℕ
  old : J → ℝ
  before : J → Ω → ℕ
  after : D → Ω → ℕ
  n₀ : ℕ
  n : ℕ
  η₀ : ℝ
  ηd : ℝ
  old_prob : ∀ j, old j ∈ Icc (0:ℝ) 1
  hn₀ : 0 < n₀
  hn : 0 < n
  hη₀ : η₀ ∈ Ioc (0:ℝ) 1
  hηd : ηd ∈ Ioc (0:ℝ) 1

variable (s : Schedule μ F J D)

def Schedule.windows (d : D) := (s.monitor (s.cell d)).skip (s.skip d)

def Schedule.r := fixedRadius s.η₀ (Fintype.card J) s.n₀

def Schedule.b := fixedRadius s.ηd (Fintype.card D) s.n

def Schedule.bad :=
  missFamily s.baseline s.η₀ s.n₀ ∪ missFamily s.windows s.ηd s.n

def Schedule.reading (ω : Ω) (d : D) (q : ℝ) :=
  let j := s.cell d
  let i := s.before j ω
  let k := s.after d ω
  count (s.baseline j) i ω = s.n₀ ∧ average (s.baseline j) i ω = s.old j ∧
  count (s.monitor j) k ω = (s.skip d:ℝ)+s.n ∧ average (s.windows d) k ω = q

def Schedule.alarm (ω : Ω) (d : D) :=
  signal (empirical (s.baseline (s.cell d)) (s.before (s.cell d) ω) ω)
    (empirical (s.windows d) (s.after d ω) ω) s.r s.b

theorem Schedule.accurate {ω : Ω} {d : D} {q : ℝ}
    (h : ω ∉ s.bad) (hr : s.reading ω d q) :
    (q = s.old (s.cell d) → ¬s.alarm ω d) ∧
    (2*s.r+2*s.b < |q-s.old (s.cell d)| → s.alarm ω d) := by
  obtain ⟨hb,ho,hc,hq⟩ := hr
  have he := check_ok s.baseline (show ω ∉ missFamily s.baseline s.η₀ s.n₀
    from fun hh => h (Or.inl hh)) (s.cell d) hb
  have hl := check_ok s.windows (show ω ∉ missFamily s.windows s.ηd s.n
    from fun hh => h (Or.inr hh)) d (ring_count _ _ _ _ _ hc)
  rw [ho] at he
  rw [hq] at hl
  refine ⟨fun hq' => ?_,loud he hl⟩
  rw [hq'] at hl
  exact quiet (s.old_prob _) he hl

variable [IsProbabilityMeasure μ] [Nonempty J] [Nonempty D]

theorem Schedule.errors : μ.real s.bad ≤ s.η₀+s.ηd :=
  (measureReal_union_le ..).trans
    (add_le_add (finite_checks _ s.hη₀.1 s.hη₀.2 (by exact_mod_cast s.hn₀))
      (finite_checks _ s.hηd.1 s.hηd.2 (by exact_mod_cast s.hn)))

theorem Schedule.false_alarm (A : Set Ω)
    (ha : ∀ ω ∈ A, ∃ d, s.reading ω d (s.old (s.cell d)) ∧ s.alarm ω d) :
    μ.real A ≤ s.η₀+s.ηd := by
  refine (measureReal_mono ?_).trans s.errors
  intro ω hω
  obtain ⟨d,hd,h⟩ := ha ω hω
  by_contra hh
  exact (s.accurate hh hd).1 rfl h

theorem first_passage {R B A : Set Ω} {ε : ℝ} (hb : μ.real B ≤ ε)
    (h : ∀ ω ∈ R, ω ∉ B → ω ∈ A) :
    max 0 (μ.real R - ε) ≤ μ.real A := by
  refine max_le measureReal_nonneg ?_
  have h' : R ⊆ A ∪ B := by
    intro ω hω
    by_cases he : ω ∈ B
    · exact Or.inr he
    exact Or.inl (h ω hω he)
  linarith [(measureReal_mono (μ:=μ) h').trans (measureReal_union_le ..)]

variable [LinearOrder D]

def Schedule.first (checked : Ω → D → Prop) (ω : Ω) (d : D) :=
  checked ω d ∧ s.alarm ω d ∧ ∀ e < d, checked ω e → ¬s.alarm ω e

theorem Schedule.detect (R A : Set Ω) (τ W : ℝ)
    (checked : Ω → D → Prop) (time : Ω → D → ℝ)
    (hordered : ∀ ω ∈ R, ∀ e d, e ≤ d → checked ω e → checked ω d → time ω e ≤ time ω d)
    (hpre : ∀ ω ∈ R, ∀ d, checked ω d → time ω d < τ →
      s.reading ω d (s.old (s.cell d)))
    (hend : ∀ ω ∈ R, ∃ d q, checked ω d ∧ time ω d ≤ τ+W ∧ s.reading ω d q ∧
      2*s.r+2*s.b < |q-s.old (s.cell d)|)
    (hc : ∀ ω ∈ R, ∀ d, s.first checked ω d → time ω d ∈ Icc τ (τ+W) → ω ∈ A) :
    max 0 (μ.real R - (s.η₀+s.ηd)) ≤ μ.real A := by
  refine first_passage s.errors ?_
  intro ω hω he
  obtain ⟨d,q,hd,ht,hr,hg⟩ := hend ω hω
  let U := Finset.univ.filter fun e => checked ω e ∧ s.alarm ω e
  have hu : d ∈ U := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,hd,(s.accurate he hr).2 hg⟩
  let e := U.min' ⟨d,hu⟩
  have hem := Finset.mem_filter.mp (U.min'_mem ⟨d,hu⟩)
  have hec : checked ω e := hem.2.1
  refine hc ω hω e ⟨hec,hem.2.2,?_⟩ ⟨?_,?_⟩
  · intro j hj hjc hja
    have hh : j ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hjc,hja⟩
    exact hj.not_ge (U.min'_le j hh)
  · exact le_of_not_gt fun h => (s.accurate he (hpre ω hω e hec h)).1 rfl hem.2.2
  exact (hordered ω hω e d (U.min'_le d hu) hec hd).trans ht

end RenewableSelfRevision.Predictor


