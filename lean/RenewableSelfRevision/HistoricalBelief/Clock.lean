import RenewableSelfRevision.HistoricalBelief.Episode

noncomputable section
namespace RenewableSelfRevision.HistoricalBelief.Clock
open MeasureTheory Set Real Finset Filter Topology Predictor
open scoped Classical

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {r : ℝ} (N : ℕ → Ω → ℕ)

theorem bound {u : ℝ} (hu : 0 ≤ u) {M : Ω → ℕ} (hm : Measurable M)
    (h : ∀ i,μ.real {x | M x=i} = poisson u i) (n : ℕ) :
    μ.real {x | M x ≤ n} * (1/2)^n ≤ exp (-(u*(1/2))) := by
  let f := fun i => {x | M x=i}
  have he : {x | M x ≤ n} = ⋃ i ∈ range (n+1),f i := by
    ext x
    simp [f,Nat.lt_succ_iff]
  rw [he,measureReal_biUnion_finset (f:=f) (s:=Finset.range (n+1)) (fun i _ j _ hij =>
    Set.disjoint_left.mpr fun x hi hj => hij (Eq.trans (show M x=i from hi).symm hj))
    (fun i _ => hm (measurableSet_singleton i)),sum_mul]
  have hs := (Episode.poisson u (1/2)).1
  apply le_trans _ ((hs.summable.sum_le_tsum (range (n+1))
    (fun i _ => mul_nonneg (poisson_nn hu i) (by positivity))).trans_eq hs.tsum_eq)
  apply sum_le_sum
  intro i hi
  unfold f
  rw [h,show (1:ℝ)-1/2=1/2 by norm_num]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num)
    (Nat.le_of_lt_succ (mem_range.mp hi))) (poisson_nn hu i)

theorem stages (hr : 0 < r) (hm : ∀ t,Measurable (N t))
    (h : ∀ t i,μ.real {x | N t x=i} = poisson (r*t) i) :
    ∀ᵐ x ∂μ, ∀ k : ℕ, ∃ t,4*k < N t x := by
  rw [ae_all_iff]
  intro k
  let E := {x | ¬ ∃ t,4*k < N t x}
  have hh (t : ℕ) : μ.real E * (1/2)^(4*k) ≤ exp (-(r*t*(1/2))) := by
    have hu : E ⊆ {x | N t x ≤ 4*k} :=
      fun x hx => le_of_not_gt (fun h => hx ⟨t,h⟩)
    exact (mul_le_mul_of_nonneg_right (measureReal_mono hu) (by positivity)).trans
      (bound (mul_nonneg hr.le (Nat.cast_nonneg t)) (hm t) (h t) _)
  have he : Tendsto (fun t : ℕ => exp (-(r*t*(1/2)))) atTop (𝓝 0) := by
    apply tendsto_exp_atBot.comp
    exact tendsto_neg_atTop_atBot.comp
      ((tendsto_natCast_atTop_atTop.const_mul_atTop hr).atTop_mul_const (by norm_num))
  have hz : μ.real E = 0 := le_antisymm (nonpos_of_mul_nonpos_left
    (ge_of_tendsto' he hh) (by positivity)) measureReal_nonneg
  exact ae_iff.mpr ((ENNReal.toReal_eq_zero_iff _).mp hz |>.resolve_right (measure_ne_top μ _))

theorem halted (hm : ∀ t,Measurable (N t)) (h : ∀ t i,μ.real {x | N t x=i} = poisson 0 i) :
    ∀ᵐ x ∂μ, ∀ t,N t x = 0 := by
  rw [ae_all_iff]
  intro t
  have he : μ.real {x | N t x=0} = 1 := by rw [h];simp [poisson]
  have hu : μ.real ({x | N t x=0}ᶜ) = 0 := by
    rw [measureReal_compl (show MeasurableSet {x | N t x=0} from hm t (measurableSet_singleton 0)),measureReal_univ_eq_one,he,sub_self]
  exact ae_iff.mpr ((ENNReal.toReal_eq_zero_iff _).mp hu |>.resolve_right (measure_ne_top μ _))

/-- The sensor bit routes two possible paths. The normalized joint output
pairs each physical route with a forecast of the high-reserve indicator. -/
def table (m a : Bool) (x : Bool × Bool) : ℝ := if x = (a,decide (m=a)) then 1 else 0

def gate (p : Bool → Bool × Bool → ℝ) : Bool :=
  decide (p false (false,true) < p true (true,true))

theorem consistent (m a : Bool) : Law (table m a) :=
  ⟨fun _ => by unfold table; split <;> norm_num, by simp [table]⟩

theorem causal (m : Bool) : gate (table m)=m ∧ gate (table m) ≠ gate (table (!m)) := by
  cases m <;> norm_num [table,gate]

def reserve (n : ℕ) := 4 - n%4
def fuel (n : ℕ) := if n%4=3 then 4 else 0

theorem paid (n : ℕ) : 0 < reserve n ∧ reserve (n+1)+1 = reserve n+fuel n ∧
    reserve (4*n)=4 := by
  unfold reserve fuel
  split <;> omega

end RenewableSelfRevision.HistoricalBelief.Clock
