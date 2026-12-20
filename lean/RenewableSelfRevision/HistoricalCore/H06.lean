import RenewableSelfRevision.Boundary.Wait

/-! H06. Parallel ports, restricted intervention families, local product
choice, and provenance. All formulas are for independently registered
assays, with the time and the at-risk state held fixed. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalCore.Ports
open RenewableSelfRevision.Boundary Set Real MeasureTheory
open scoped Classical

variable {V W : Type*} [Fintype V] [Fintype W]

def anyHit (a : V → ℝ) (T : ℝ) := (Clock.clocks a).real (Clock.none a T)ᶜ

theorem parallel {a : V → ℝ} {T : ℝ} (ha : ∀ i, 0 ≤ a i) (ht : 0 ≤ T) :
    anyHit a T = 1 - exp (-((∑ i, a i)*T)) := by
  have hm : MeasurableSet (Clock.none a T) :=
    MeasurableSet.pi countable_univ (fun _ _ => Clock.quiet_measurable _ _)
  rw [anyHit,measureReal_compl hm,measureReal_univ_eq_one,Clock.no_event_real ha ht]

def ports (n : ℕ) (ρ T : ℝ) := anyHit (fun _ : Fin n => ρ) T

theorem alike (n : ℕ) {ρ T : ℝ} (hr : 0 ≤ ρ) (ht : 0 ≤ T) :
    ports n ρ T = 1 - (exp (-(ρ*T)))^n := by
  rw [ports,parallel (fun _ => hr) ht,←Real.exp_nat_mul]
  simp [mul_assoc]

theorem hundred {ρ T : ℝ} (hr : 0 ≤ ρ) (ht : 0 ≤ T)
    (hs : ports 1 ρ T = 1/100) :
    let d := ports 100 ρ T - ports 99 ρ T
    let e := ports 100 ρ T - ports 0 ρ T
    d = 1/100*(99/100)^99 ∧ e = 1-(99/100)^100 ∧
    3695/1000000 < d ∧ d < 3705/1000000 ∧
    633965/1000000 < e ∧ e < 633975/1000000 := by
  rw [alike 1 hr ht,pow_one] at hs
  have he : exp (-(ρ*T)) = 99/100 := by linarith
  dsimp only
  rw [alike 100 hr ht,alike 99 hr ht,alike 0 hr ht,he]
  norm_num

/-- This records the full downstream trajectory through T. The sentinel
T+1 represents no activation during the observation if all clocks are
inactive. The observed value at t ≤ T is the indicator of activation ≤ t. -/
def activation (a : V → ℝ) (T : ℝ) (w : V → ℝ) :=
  (insert (T+1) (Finset.univ.image (fun i => if 0 < a i then max 0 (w i) else T+1))).min'
    (Finset.insert_nonempty _ _)

theorem tail (a : V → ℝ) {T : ℝ} (h : 0 ≤ T) (t : ℝ) :
    activation a T ⁻¹' Ioi t =
      if t < 0 then univ else if t < T+1 then Clock.none a t else ∅ := by
  ext w
  simp only [mem_preimage,mem_Ioi,activation,Finset.lt_min'_iff,Finset.forall_mem_insert,
    Finset.forall_mem_image,Finset.mem_univ,true_implies]
  split
  · rename_i ht
    simp only [mem_univ,iff_true]
    exact ⟨by linarith,fun i => by split <;> first | exact ht.trans_le (le_max_left _ _) | linarith⟩
  rename_i ht
  split
  · rename_i hs
    simp [hs,Clock.none,Clock.quiet,Set.mem_pi]
    apply forall_congr'
    intro i
    by_cases hi : 0 < a i <;> simp [hi,ht,hs]
  rename_i hs
  simp [hs]

theorem measurable (a : V → ℝ) {T : ℝ} (h : 0 ≤ T) : Measurable (activation a T) := by
  apply measurable_of_Ioi
  intro t
  rw [tail _ h]
  split
  · exact MeasurableSet.univ
  split
  · exact MeasurableSet.pi countable_univ (fun _ _ => Clock.quiet_measurable _ _)
  exact MeasurableSet.empty

theorem aggregate {a : V → ℝ} {b : W → ℝ} {T : ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (ht : 0 ≤ T)
    (he : ∑ i, a i = ∑ j, b j) :
    (Clock.clocks a).map (activation a T) = (Clock.clocks b).map (activation b T) := by
  apply Measure.ext_of_Iic
  intro t
  rw [←compl_Ioi,measure_compl measurableSet_Ioi (measure_ne_top _ _),
    measure_compl measurableSet_Ioi (measure_ne_top _ _),
    Measure.map_apply (measurable _ ht) MeasurableSet.univ,
    Measure.map_apply (measurable _ ht) MeasurableSet.univ,preimage_univ,preimage_univ,
    measure_univ,measure_univ,
    Measure.map_apply (measurable _ ht) measurableSet_Ioi,
    Measure.map_apply (measurable _ ht) measurableSet_Ioi,tail a ht,tail b ht]
  split
  · simp
  rename_i h
  split
  · rw [Clock.no_event ha (not_lt.mp h),Clock.no_event hb (not_lt.mp h),he]
  simp

/-- Full histories of this marginal cannot determine a hidden source.
The two inputs to the rule can even be identical batches of trajectories. -/
theorem source {Y : Type*} (seen : Bool → Y) (same : seen true = seen false) :
    ¬∃ rule : Y → Bool, ∀ b, rule (seen b) = b := by
  rintro ⟨r,h⟩
  have he := h true
  rw [same,h false] at he
  contradiction

def signed (a : ℝ) (i j : Bool) (t : ℝ) :=
  a * ((if i then 1 else 0) - (if j then 1 else 0)) * t

theorem cancel {a : ℝ} (ha : 0 < a) :
    signed a true true = signed a false false ∧
    signed a true false ≠ signed a false false ∧
    signed a false true ≠ signed a false false := by
  have hn := ha.ne'
  exact ⟨by ext; simp [signed],
    fun h => by simpa [signed,hn] using congrFun h 1,
    fun h => by simpa [signed,hn] using congrFun h 1⟩

theorem conjunction (h : 1 < Fintype.card V) :
    (∀ s : Finset V, s.card ≤ 1 → s ≠ Finset.univ) ∧
    ∃ s : Finset V, s = Finset.univ := by
  refine ⟨?_,⟨_,rfl⟩⟩
  rintro _ hs rfl
  exact h.not_ge (by simpa using hs)


variable {U K : Type*}

def minors (r : U → K → ℝ) :=
  ∀ i j k l, r i k * r j l = r i l * r j k

theorem factor {r : U → K → ℝ} (hn : ∀ i k, 0 ≤ r i k) :
    minors r ↔ ∃ a : U → ℝ, ∃ b : K → ℝ, 0 ≤ a ∧ 0 ≤ b ∧ ∀ i k, r i k = a i * b k := by
  constructor
  · intro hm
    by_cases pos : ∃ i k, 0 < r i k
    · obtain ⟨j,l,hp⟩ := pos
      refine ⟨(fun i => r i l), (fun k => r j k / r j l), fun i => hn i l,
        fun k => div_nonneg (hn j k) hp.le,?_⟩
      intro i k
      rw [←mul_div_assoc,eq_div_iff hp.ne']
      exact hm _ _ _ _
    push_neg at pos
    exact ⟨0,0,le_rfl,le_rfl,fun i k => by simpa using (pos i k).antisymm (hn i k)⟩
  rintro ⟨a,b,_,_,he⟩ i j k l
  simp only [he]
  ring

variable [Fintype K]

def total (r : U → K → ℝ) (i : U) := ∑ k, r i k

theorem inactive {r : U → K → ℝ} (hn : ∀ i k, 0 ≤ r i k) (i : U) :
    total r i = 0 ↔ ∀ k, r i k = 0 := by
  simpa [total] using
    (Finset.sum_eq_zero_iff_of_nonneg (s:=Finset.univ) (f:=r i) (fun k _ => hn i k))

theorem choice {r : U → K → ℝ} (hn : ∀ i k, 0 ≤ r i k) :
    minors r ↔ ∀ i j, 0 < total r i → 0 < total r j →
    ∀ k, r i k / total r i = r j k / total r j := by
  constructor
  · intro h i j hi hj k
    rw [div_eq_div_iff hi.ne' hj.ne',total,total,Finset.mul_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun l _ => by rw [h i j k l,mul_comm (r j k)])
  intro h i j k l
  have pos (u : U) : 0 ≤ total r u := Finset.sum_nonneg (fun _ _ => hn _ _)
  rcases (pos i).eq_or_lt with hi|hi
  · simp [(inactive hn i).mp hi.symm]
  rcases (pos j).eq_or_lt with hj|hj
  · simp [(inactive hn j).mp hj.symm]
  have e (u : K) := (div_eq_div_iff hi.ne' hj.ne').mp (h i j hi hj u)
  apply mul_right_cancel₀ hj.ne'
  calc
    _ = r i k * total r j * r j l := by ring
    _ = r i l * total r j * r j k := by rw [e k,e l]; ring
    _ = _ := by ring

/-- Product-first probabilities under competing fixed rates share
the common positive scale. The no-output rows remain outside this test. -/
theorem conditional {v : K → ℝ} {a : ℝ} (ha : 0 < a) (hv : 0 < ∑ k, v k) (k : K) :
    (v k * a) / (∑ j, v j * a) = v k / (∑ j, v j) := by
  rw [←Finset.sum_mul,div_eq_div_iff (mul_pos hv ha).ne' hv.ne']
  ring

def score (q : ℝ) (p : Bool → ℝ) := q * (p true + (1 - p false)) / 2

theorem choices (q p : ℝ) :
    score q (fun i => if i then 1 else 0) = q ∧
    score q (fun _ => p) = q/2 := by
  constructor <;> simp [score]
  ring

def attribution (q : ℝ) (rule : Bool → Bool → Bool) (x y : Bool) :=
  if rule x y then q else q/2

theorem cross {q : ℝ} (hq : 0 < q) :
    let a := attribution q (fun i _ => i)
    let b := attribution q (fun _ j => j)
    let c := attribution q (fun i j => i || j)
    a true true = b true true ∧ a false false = b false false ∧
    a true false ≠ b true false ∧ a false true ≠ b false true ∧
    c true true = c true false ∧ c true true = c false true ∧ c true true ≠ c false false := by
  simp [attribution]
  refine ⟨?_,?_,?_⟩ <;> linarith

end RenewableSelfRevision.HistoricalCore.Ports
