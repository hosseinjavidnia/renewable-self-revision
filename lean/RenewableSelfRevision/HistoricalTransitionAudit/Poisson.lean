import RenewableSelfRevision.HistoricalSignalAudit.Occupation
import RenewableSelfRevision.HistoricalDynamics.Policy
import RenewableSelfRevision.Response.Impact

noncomputable section
namespace RenewableSelfRevision.HistoricalTransitionAudit.Poisson
open Predictor HistoricalDynamics HistoricalSignalAudit.Occupation Filter Topology Finset Response
open scoped Matrix Matrix.Norms.Operator Classical

theorem smooth {x : ℕ → ℝ} {a L : ℝ} {F : ℝ → ℝ} (ha : 0<a)
    (hx : ∀ i, 0≤x i ∧ x i≤1) (hm : Antitone x)
    (ht : Tendsto x atTop (𝓝 L))
    (hf : ∀ t,HasSum (fun n => poisson (a*t) n*x n) (F t)) :
    Tendsto F atTop (𝓝 L) := by
  rw [tendsto_order]
  constructor
  · intro l hl
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t h
    apply hl.trans_le
    have hh := (poisson_sum (a*t)).mul_right L
    rw [one_mul] at hh
    exact hasSum_le (fun n => mul_le_mul_of_nonneg_left
      (le_of_tendsto ht ((eventually_ge_atTop n).mono fun _ he => hm he))
      (poisson_nn (mul_nonneg ha.le h) _)) hh (hf t)
  intro u hu
  obtain ⟨k,hk⟩ := (ht.eventually (gt_mem_nhds hu)).exists
  have hh : Tendsto (fun t => cdf k (a*t) + x k) atTop (𝓝 (x k)) := by
    simpa using ((cdf_decays k).comp (tendsto_id.const_mul_atTop ha)).add_const (x k)
  filter_upwards [eventually_ge_atTop (0:ℝ),hh.eventually (gt_mem_nhds hk)] with t h h'
  apply lt_of_le_of_lt _ h'
  let w := fun n => if n<k then poisson (a*t) n else 0
  have hw : HasSum w (cdf k (a*t)) := by
    have he : cdf k (a*t)=∑ i∈range k,w i :=
      sum_congr rfl fun _ hi => (if_pos (mem_range.mp hi)).symm
    rw [he]
    exact hasSum_sum_of_ne_finset_zero (fun i hi => by
      exact if_neg (fun h' => hi (mem_range.mpr h')))
  have hg := hw.add ((poisson_sum (a*t)).mul_right (x k))
  rw [one_mul] at hg
  refine hasSum_le (fun i => ?_) (hf t) hg
  have hp := poisson_nn (mul_nonneg ha.le h) i
  simp only [w]
  split
  · exact (mul_le_of_le_one_right hp (hx _).2).trans
      (le_add_of_nonneg_right (mul_nonneg hp (hx _).1))
  next h' =>
    rw [zero_add]
    exact mul_le_mul_of_nonneg_left (hm (le_of_not_gt h')) hp

variable {S : Type} [Fintype S] {Q : Matrix S S ℝ} {a : ℝ}

def rings (P : Matrix S S ℝ) (i : S) (n : ℕ) := ∑ j,(P^n) i j

theorem clock (ha : 0<a) (i : S) (t : ℝ) :
    HasSum (fun n => poisson (a*t) n * rings (Step Q a) i n) (∑ j,flow Q t i j) := by
  simp only [rings,mul_sum]
  exact hasSum_sum (fun j _ => entry ha Q i j t)

theorem decreasing {P : Matrix S S ℝ} (h : Subkernel P) (i : S) :
    Antitone (rings P i) := by
  apply antitone_nat_of_succ_le
  intro n
  simp only [rings,pow_succ,Matrix.mul_apply]
  rw [sum_comm]
  exact sum_le_sum fun k _ => by
    rw [←mul_sum]
    exact mul_le_of_le_one_right ((h.pow _).nn _ _) (h.rows k)

theorem survival (ha : 0<a) (hs : Subkernel (Step Q a)) (i : S) :
    Tendsto (fun t => ∑ j,flow Q t i j) atTop (𝓝 (⨅ n, rings (Step Q a) i n)) := by
  have hp (n : ℕ) : 0≤rings (Step Q a) i n := sum_nonneg fun _ _ => (hs.pow _).nn _ _
  exact smooth ha (fun n => ⟨hp n,(hs.pow n).rows _⟩) (decreasing hs i)
    (tendsto_atTop_ciInf (decreasing hs i) ⟨0,by rintro _ ⟨j,rfl⟩;exact hp j⟩) (clock ha i)

end RenewableSelfRevision.HistoricalTransitionAudit.Poisson
