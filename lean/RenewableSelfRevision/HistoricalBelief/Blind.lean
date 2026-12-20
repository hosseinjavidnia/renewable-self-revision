import RenewableSelfRevision.HistoricalBelief.Words

noncomputable section
namespace RenewableSelfRevision.HistoricalBelief.Blind
open Filter Topology
open scoped Matrix Classical

def uniform : Belief Bool := ⟨fun _ => 1/2, by
  constructor
  · intro;norm_num
  rw [Fintype.sum_bool];norm_num⟩

def resampled : Camera Bool Bool Unit where
  K a _ := Matrix.of fun i _ => if a=i then 1/2 else 0
  pos _ _ _ _ := by simp;split <;> norm_num
  sub _ _ := by simp; split <;> norm_num

theorem sees (i : Bool) : ∑ j,resampled.K i () i j = 1 := by
  simp [resampled]

theorem noSensor (a : Bool) :
    resampled.mass uniform a () = 1/2 ∧ resampled.post uniform a () = uniform := by
  have hh : resampled.mass uniform a () = 1/2 := by
    cases a <;> norm_num [Camera.mass,uniform,resampled,Predictor.alive,Matrix.vecMul,
      dotProduct,Fintype.sum_bool]
  refine ⟨hh,?_⟩
  apply Subtype.ext
  funext j
  have he := resampled.normalize uniform a () j
  rw [hh] at he
  have hx : (uniform.val ᵥ* resampled.K a ()) j = 1/4 := by
    cases a <;> norm_num [uniform,resampled,Matrix.vecMul,dotProduct,Fintype.sum_bool]
  rw [hx] at he
  change _ = 1/2
  linarith

theorem finite (π : Policy Bool Unit) (h : List (Bool × Unit)) (n : ℕ) :
    resampled.problem.play π (fun _ => 1) n uniform h = (1/2)^n := by
  induction n generalizing h with
  | zero => simp [Process.play]
  | succ n ih =>
    rw [Process.play]
    simp only [Fintype.sum_unique,Camera.problem,(noSensor _).1,(noSensor _).2]
    change (∑ a,π.k h a * (1/2*resampled.problem.play π (fun _ => 1) n uniform
      ((a,())::h))) = _
    simp_rw [ih]
    rw [←Finset.sum_mul,(π.law _).sum,pow_succ];ring

theorem zero : resampled.problem.value uniform = 0 := by
  have hx (n : ℕ) : resampled.problem.V n uniform = (1/2)^n := by
    obtain ⟨π,hπ⟩ := (resampled.problem.maximum n uniform).1
    exact hπ.symm.trans (finite π [] n)
  have he := resampled.problem.convergence uniform
  simp only [hx] at he
  exact tendsto_nhds_unique he (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))

end RenewableSelfRevision.HistoricalBelief.Blind
