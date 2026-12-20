import RenewableSelfRevision.Triangle.Physical

/-!
# Real capacities and integer packet increments

If the ceiling and the pooled test use a common divisible amount B, the
integer deficit process depends on the floor of B. Exact finite factors
must therefore use the floor as well.
-/

noncomputable section
namespace RenewableSelfRevision.TriangleAudit
open Triangle Triangle.Act Filter Real Topology

abbrev Stores := ℝ × ℝ

def levels (B : ℝ) (s : State) : Stores := (B - s.1, B - s.2)

def readyR (B : ℝ) (s : Stores) :=
  0 ≤ s.1 ∧ s.1 ≤ B ∧ 0 ≤ s.2 ∧ s.2 ≤ B ∧ B ≤ s.1 + s.2

def paidR (s : Stores) : Act → Prop
  | takeL => 1 ≤ s.1
  | takeR => 1 ≤ s.2
  | addL | addR => True

def executeR (B : ℝ) (s : Stores) : Act → Stores
  | takeL => (s.1-1,s.2)
  | takeR => (s.1,s.2-1)
  | addL => (min B (s.1+1),s.2)
  | addR => (s.1,min B (s.2+1))

def operationalR (B : ℝ) (s : Stores) : List Act → Prop
  | [] => readyR B s
  | a::w => readyR B s ∧ paidR s a ∧ operationalR B (executeR B s a) w

theorem real_ready {B : ℝ} (hB : 0 ≤ B) (s : State) :
    readyR B (levels B s) ↔ Valid ⌊B⌋₊ s := by
  rw [Valid,Nat.le_floor_iff hB,Nat.cast_add]
  simp only [levels,readyR]
  have hi := Nat.cast_nonneg (α := ℝ) s.1
  have hj := Nat.cast_nonneg (α := ℝ) s.2
  constructor
  · intro h
    linarith [h.2.2.2.2]
  · intro h
    exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

theorem real_step (B : ℝ) (s : State) (a : Act) :
    executeR B (levels B s) a = levels B (step s a) := by
  have he (n : ℕ) : min B (B - n + 1) = B - ((n-1:ℕ):ℝ) := by
    cases n with
    | zero => simp
    | succ n =>
      simp only [Nat.succ_sub_one,Nat.cast_succ]
      rw [min_eq_right (by linarith [Nat.cast_nonneg (α := ℝ) n])]
      ring
  cases a <;> simp only [executeR,levels,step,Nat.cast_add,Nat.cast_one,he,
    sub_add_eq_sub_sub]

theorem real_paid {B : ℝ} (hB : 0 ≤ B) (s : State) (a : Act)
    (h : Valid ⌊B⌋₊ (step s a)) : paidR (levels B s) a := by
  rw [← real_ready hB] at h
  cases a <;> simp only [paidR,levels] <;> try trivial
  all_goals simp only [step,readyR,levels,Nat.cast_add,Nat.cast_one] at h
  all_goals linarith [h.1,h.2.2.1]

theorem real_history {B : ℝ} (hB : 0 ≤ B) (s : State) (w : List Act) :
    operationalR B (levels B s) w ↔ survives ⌊B⌋₊ s w := by
  induction w generalizing s with
  | nil => exact real_ready hB _
  | cons a w ih =>
    rw [operationalR,survives,real_ready hB,real_step,ih]
    exact and_congr_right fun _ => ⟨And.right,fun h => ⟨real_paid hB _ _ (start_valid h),h⟩⟩

theorem real_from_full {B : ℝ} (hB : 0 ≤ B) (w : List Act) :
    operationalR B (B,B) w ↔ survives ⌊B⌋₊ full w := by
  simpa [levels,full] using real_history hB full w

open scoped Classical

def physicalR (B : ℝ) (n : ℕ) :=
  (words n).filter (operationalR B (B,B))

def measuredR (B : ℝ) (d : Bool) (ε : ℝ) (n : ℕ) :=
  (physicalR B n).filter (fun w => |2 * (changes d w:ℝ) - n| ≤ 2 * n * ε)

theorem real_experiment {B : ℝ} (hB : 0 ≤ B) (n : ℕ) :
    physicalR B n = experiment ⌊B⌋₊ n := by
  rw [physical_live]
  ext w
  simp [physicalR,real_from_full hB]

theorem real_measured {B : ℝ} (hB : 0 ≤ B) (d : Bool) (ε : ℝ) (n : ℕ) :
    measuredR B d ε n = measured ⌊B⌋₊ d ε n := by
  rw [measuredR,real_experiment hB,measured]

theorem real_factors {B : ℝ} (hB : 1 ≤ B) :
    Tendsto (fun n => rate (physicalR B n) n) atTop (𝓝 (log (factorB ⌊B⌋₊))) ∧
    ∀ d : Bool,
      let r := if d then factorB ⌊B⌋₊ else factorA ⌊B⌋₊
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, 0 < mass (measuredR B d ε n) n) ∧
      Tendsto (fun ε => limsup (fun n => rate (measuredR B d ε n) n) atTop)
        (𝓝[>] 0) (𝓝 (log r)) ∧
      Tendsto (fun ε => liminf (fun n => rate (measuredR B d ε n) n) atTop)
        (𝓝[>] 0) (𝓝 (log r)) := by
  have hp := Nat.floor_pos.mpr hB
  have hn := zero_le_one.trans hB
  simp only [real_experiment hn,physical_live,real_measured hn]
  exact ⟨(live_rate _).2,fun d => by
    cases d
    · exact measured_limit (current_first hp)
    · exact measured_limit (current_second hp)⟩

theorem floor_limit {f : ℕ → ℝ} {a : ℝ}
    (h : Tendsto (fun n : ℕ => (n:ℝ)^2 * f n) atTop (𝓝 a)) :
    Tendsto (fun B : ℝ => B^2 * f ⌊B⌋₊) atTop (𝓝 a) := by
  have hh := (h.comp (tendsto_nat_floor_atTop (α := ℝ))).div
    (tendsto_nat_floor_div_atTop.pow 2) (by norm_num)
  rw [one_pow,div_one] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with B hb
  have hB := zero_lt_one.trans hb
  have hp := Nat.floor_pos.mpr hb.le
  change (⌊B⌋₊:ℝ)^2 * f ⌊B⌋₊ / ((⌊B⌋₊:ℝ) / B)^2 = _
  field_simp

theorem real_limits :
    Tendsto (fun B : ℝ => B^2 * (-log (factorA ⌊B⌋₊))) atTop (𝓝 (5*π^2/4)) ∧
    Tendsto (fun B : ℝ => B^2 * (-log (factorB ⌊B⌋₊))) atTop (𝓝 (π^2/4)) ∧
    Tendsto (fun B : ℝ => (-log (factorA ⌊B⌋₊))/(-log (factorB ⌊B⌋₊))) atTop (𝓝 5) :=
  ⟨floor_limit scaled_A,floor_limit scaled_B,fivefold.comp tendsto_nat_floor_atTop⟩

theorem fractional_not_exact {B : ℝ} (hB : (⌊B⌋₊:ℝ) < B) :
    factorB ⌊B⌋₊ < cos (π / (2*(B+2))) ^ 2 := by
  have hh : π / (B+2) < π / ((⌊B⌋₊:ℝ)+2) := by
    exact div_lt_div_of_pos_left pi_pos (by positivity) (by linarith)
  have hp : 0 < B := (Nat.cast_nonneg _).trans_lt hB
  have hu : π / ((⌊B⌋₊:ℝ)+2) ≤ π :=
    div_le_self pi_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) ⌊B⌋₊])
  have he := cos_lt_cos_of_nonneg_of_le_pi (by positivity) hu hh
  rw [factorB,k,show 2*(π/(2*((⌊B⌋₊:ℝ)+2))) = π / ((⌊B⌋₊:ℝ)+2) by field_simp]
  have hc := cos_two_mul (π / (2*(B+2)))
  rw [show 2*(π/(2*(B+2))) = π / (B+2) by field_simp] at hc
  linarith

end RenewableSelfRevision.TriangleAudit



