import RenewableSelfRevision.Predictor.Detector

noncomputable section
namespace RenewableSelfRevision.Predictor
open RenewableSelfRevision.Learning MeasureTheory ProbabilityTheory Set Real Topology Filter
open scoped ENNReal NNReal Classical

variable {Ω : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} {F : Filtration ℕ m}

variable [IsProbabilityMeasure μ]

theorem eventual_bound {A : Set Ω} {U : ℕ → Set Ω} {b : ℝ} (hb : ∀ n, μ.real (U n) ≤ b)
    (h : ∀ ω ∈ A, ∀ᶠ n in atTop, ω ∈ U n) : μ.real A ≤ b := by
  let V := fun n => {ω | ∀ k ≥ n, ω ∈ U k}
  have hh : A ⊆ ⋃ n, V n := by
    intro ω hω
    exact mem_iUnion.mpr (eventually_atTop.1 (h ω hω))
  have hm : Monotone V := fun _ _ he _ hw k hk => hw k (le_trans he hk)
  refine (measureReal_mono hh).trans ?_
  have h0 := measureReal_nonneg.trans (hb 0)
  rw [measureReal_def,←ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _) h0,hm.measure_iUnion]
  exact iSup_le fun n => (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _) h0).mpr
    ((measureReal_mono (show V n ⊆ U n from fun _ h => h n le_rfl)).trans (hb n))

theorem partition_bound (p : Ω → ℕ) {X : ℕ → Set Ω} {b : ℝ} (h0 : 0 ≤ b)
    (hm : ∀ i, MeasurableSet {ω | p ω = i})
    (hp : ∀ i, μ.real ({ω | p ω = i} ∩ X i) ≤ b * μ.real {ω | p ω = i}) :
    μ.real {ω | ω ∈ X (p ω)} ≤ b := by
  let A := fun i => {ω | p ω = i}
  have h : {ω | ω ∈ X (p ω)} ⊆ ⋃ i, A i ∩ X i :=
    fun ω hω => mem_iUnion.mpr ⟨p ω,rfl,hω⟩
  refine (measureReal_mono h).trans (spending _ _ hp ?_)
  intro n
  have hd : (↑(Finset.range n) : Set ℕ).PairwiseDisjoint A := by
    intro i _ j _ hij
    exact disjoint_left.mpr fun _ hi hj => hij (Eq.trans (Eq.symm hi) hj)
  rw [←Finset.mul_sum,←measureReal_biUnion_finset (μ:=μ) hd (fun i _ => hm i)]
  exact mul_le_of_le_one_right h0 measureReal_le_one

def epoch (τ : Ω → ℝ) (n : ℕ) (ω : Ω) : ℕ := ⌈τ ω * (n+1)⌉₊

def tick (n i : ℕ) := (i:ℝ)/(n+1)

theorem epoch_le (τ : Ω → ℝ) (n i : ℕ) (ω : Ω) :
    epoch τ n ω ≤ i ↔ τ ω ≤ tick n i := by
  rw [epoch,Nat.ceil_le,tick,le_div_iff₀ (by positivity)]

theorem epoch_measurable (τ : Ω → ℝ) (n i : ℕ) {G : MeasurableSpace Ω}
    (h : ∀ t ≤ tick n i, MeasurableSet[G] {ω | τ ω ≤ t}) :
    MeasurableSet[G] {ω | epoch τ n ω = i} := by
  cases i with
  | zero =>
    simpa only [←epoch_le,Nat.le_zero] using h (tick n 0) le_rfl
  | succ i =>
    have he : {ω | epoch τ n ω = i+1} =
        {ω | τ ω ≤ tick n (i+1)} \ {ω | τ ω ≤ tick n i} := by
      ext ω
      simp only [mem_diff,mem_setOf_eq,←epoch_le]
      omega
    rw [he]
    exact (h _ le_rfl).diff (h _ (div_le_div_of_nonneg_right (by push_cast;linarith)
      (by positivity)))

theorem epoch_limit (τ : Ω → ℝ) (ω : Ω) (h : 0 ≤ τ ω) :
    Tendsto (fun n => tick n (epoch τ n ω)) atTop (𝓝 (τ ω)) := by
  have hu : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (by
      refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
      exact le_add_of_nonneg_right zero_le_one)
  have he := hu.const_add (τ ω)
  rw [add_zero] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
    (fun n => (epoch_le τ n _ ω).mp le_rfl) ?_
  intro n
  change tick n (epoch τ n ω) ≤ τ ω + 1/((n:ℝ)+1)
  rw [tick,epoch,add_div' _ _ _ (by positivity)]
  exact div_le_div_of_nonneg_right
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ τ ω * ((n:ℝ)+1))).le (by positivity)


structure Clock (μ : Measure Ω) (a : ℝ) where
  past : ℝ → MeasurableSpace Ω
  le : ∀ t, past t ≤ m
  N : ℝ → Ω → ℕ
  mono : ∀ ω, Monotone fun t => N t ω
  right : ∀ ω t, 0 ≤ t → ∃ d > 0, ∀ s ∈ Ico t (t+d), N s ω = N t ω
  fresh : ∀ t W, 0 ≤ t → 0 ≤ W → ∀ A : Set Ω, MeasurableSet[past t] A →
    μ.real (A ∩ {ω | N t ω < N (t+W) ω}) ≤ (1-exp (-(a*W))) * μ.real A

def Clock.arrival {a : ℝ} (C : Clock μ a) (τ : Ω → ℝ) (W : ℝ) :=
  {ω | C.N (τ ω) ω < C.N (τ ω+W) ω}

def Clock.epochOK {a : ℝ} (C : Clock μ a) (τ : Ω → ℝ) :=
  (∀ ω, 0 ≤ τ ω) ∧ ∀ t s, s ≤ t → MeasurableSet[C.past t] {ω | τ ω ≤ s}

theorem Clock.bound {a W : ℝ} (C : Clock μ a) (ha : 0 ≤ a) (hW : 0 ≤ W)
    {τ : Ω → ℝ} (hτ : C.epochOK τ) :
    μ.real (C.arrival τ W) ≤ 1 - exp (-(a*W)) := by
  let U := fun n i => {ω | C.N (tick n i) ω < C.N (tick n i + W) ω}
  have hh (n : ℕ) : μ.real {ω | ω ∈ U n (epoch τ n ω)} ≤ 1-exp (-(a*W)) := by
    have hm (i : ℕ) := epoch_measurable τ n i (hτ.2 (tick n i))
    exact partition_bound (epoch τ n)
      (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))
      (fun i => (C.le _) _ (hm i))
      (fun i => C.fresh _ _ (by unfold tick;positivity) hW _ (hm i))
  refine eventual_bound hh ?_
  intro ω hω
  obtain ⟨d,hd,he⟩ := C.right ω _ (hτ.1 ω)
  filter_upwards [(epoch_limit τ ω (hτ.1 ω)).eventually
    (gt_mem_nhds (lt_add_of_pos_right (τ ω) hd))] with n hn
  have hl := (epoch_le τ n (epoch τ n ω) ω).mp le_rfl
  change C.N _ ω < C.N _ ω
  rw [he _ ⟨hl,hn⟩]
  exact lt_of_lt_of_le hω (C.mono ω (add_le_add hl le_rfl))

theorem Clock.simple_bound {a W : ℝ} (C : Clock μ a) (ha : 0 ≤ a) (hW : 0 ≤ W)
    {τ : Ω → ℝ} (hτ : C.epochOK τ) :
    μ.real (C.arrival τ W) ≤ a*W := by
  linarith [C.bound ha hW hτ,add_one_le_exp (-(a*W))]

end RenewableSelfRevision.Predictor
