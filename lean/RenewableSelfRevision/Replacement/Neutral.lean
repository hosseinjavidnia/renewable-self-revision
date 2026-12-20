import RenewableSelfRevision.Replacement.Passage
noncomputable section
namespace RenewableSelfRevision.Replacement
open Filter Topology
variable (N : ℕ) (r : ℝ)
def chance (j : ℕ) := ⨆ n, h N n j
def spent (j : ℕ) := ⨆ n, u N r n j

variable {N r}

theorem prob_limit (j : ℕ) :
    Tendsto (fun n => h N n j) atTop (𝓝 (chance N j)) := by
  refine tendsto_atTop_ciSup (monotone_nat_of_le_succ (fun n => h_inc n j)) ⟨1,?_⟩
  rintro _ ⟨n,rfl⟩
  exact (h_range n j).2

theorem time_limit (hr : 0 < r) (j : ℕ) (hj : j ≤ N) :
    Tendsto (fun n => u N r n j) atTop (𝓝 (spent N r j)) := by
  refine tendsto_atTop_ciSup (monotone_nat_of_le_succ (fun n => u_inc hr n j hj))
    ⟨(N/(2*r))*j*(N-j:ℝ),?_⟩
  rintro _ ⟨n,rfl⟩
  exact barrier hr n j hj

theorem chance_eq (hn : 0 < N) (j : ℕ) (hj : j ≤ N) :
    chance N j = j/(N:ℝ) := by
  apply harmonic hn _ _ _ j hj
  · apply tendsto_nhds_unique (prob_limit _)
    exact tendsto_const_nhds.congr (by intro n;cases n <;>simp [h,hn.ne])
  · apply tendsto_nhds_unique (prob_limit _)
    exact tendsto_const_nhds.congr (by intro n;cases n <;>simp [h])
  intro i hi
  apply tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).mpr (prob_limit _))
  exact (((prob_limit i).add (prob_limit (N:=N) (i+2))).div_const 2).congr
    fun n => (h_step n i hi).symm

theorem earned (hr : 0 < r) (i : ℕ) (hi : i+2 ≤ N) :
    spent N r (i+1) = (spent N r i+spent N r (i+2))/2 +
      holding N r (i+1)*chance N (i+1) := by
  apply tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).mpr
    (time_limit hr _ (by omega : i+1 ≤ N)))
  exact ((((time_limit hr i (by omega)).add (time_limit hr _ hi)).div_const 2).add
    (((tendsto_add_atTop_iff_nat 1).mpr (prob_limit _)).const_mul _)).congr fun n =>
      (u_step n i hi).symm

theorem neutral (hn : 2 ≤ N) (hr : 0 < r) :
    chance N 1 = 1/(N:ℝ) ∧ spent N r 1 / chance N 1 = ((N:ℝ)-1)/r := by
  have hp := chance_eq (N:=N) (by omega) 1 (by omega)
  rw [hp,Nat.cast_one]
  refine ⟨rfl,origin hn ?_ ?_ ?_⟩
  · apply tendsto_nhds_unique (time_limit hr _ (Nat.zero_le _))
    exact tendsto_const_nhds.congr (by intro n;cases n <;>simp [u])
  · apply tendsto_nhds_unique (time_limit hr _ le_rfl)
    exact tendsto_const_nhds.congr (by intro n;cases n <;>simp [u])
  intro i hi
  have hh := earned hr i hi
  rw [chance_eq (by omega) _ (by omega)] at hh
  have hv : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have he : 0 < (N:ℝ) - (i+1:ℕ) := sub_pos.mpr (by exact_mod_cast (by omega : i+1 < N))
  have hz : ((N:ℝ)-(i+1:ℕ))*2*(holding N r (i+1)*((i+1:ℕ)/(N:ℝ))) = 1/r := by
    rw [holding,rate]
    field_simp
  rw [Nat.cast_add,Nat.cast_one] at hz hh
  linarith [congrArg (fun x => ((N:ℝ)-(i+1))*2*x) hh]
end RenewableSelfRevision.Replacement
