import RenewableSelfRevision.Supply.Resolved

noncomputable section
namespace RenewableSelfRevision.Supply
open Finset PowerSeries Matrix Sparse
open scoped Classical
variable {S : Type*} [Fintype S] [DecidableEq S] (K : Matrix S S ℝ) (ν : S → ℝ)

abbrev rootprice := peak K |ν|
def periodLcm : ℕ := (univ.filter fun i => active K |ν| i ∧ root K i = rootprice K ν).lcm (period K)
def chain : ℕ := (univ.filter fun i => ν i ≠ 0).sup (depth K (rootprice K ν))
def exponent := chain K ν - 1
def age (t : ℕ) :=
  ∑ i, C (ν i) * sample K (rootprice K ν) (periodLcm K ν) t i

variable {K ν} {i : S}

theorem lcm_positive (nn : NN K) (hr : 0 < rootprice K ν) : 0 < periodLcm K ν := by
  apply Nat.pos_of_ne_zero
  apply lcm_ne_zero_iff.mpr
  intro i hi
  exact (period_positive nn (i:=i) (by rwa [(mem_filter.mp hi).2.2])).ne'

omit [DecidableEq S] in
theorem chain_entry (hi : ν i ≠ 0) : depth K (rootprice K ν) i ≤ chain K ν :=
  le_sup (mem_filter.mpr ⟨mem_univ _,hi⟩)

omit [DecidableEq S] in
theorem chain_positive (hr : 0 < rootprice K ν) : 0 < chain K ν := by
  obtain ⟨j,⟨a,ha,hh⟩,he⟩ := peak_pos hr
  have ht : top K (rootprice K ν) j = 1 := if_pos he
  have hi : ν a ≠ 0 := abs_pos.mp ha
  have hu : top K (rootprice K ν) j ≤ depth K (rootprice K ν) j :=
    (depth_spec _ _ _).2 (.last _)
  rw [ht] at hu
  exact hu.trans ((depth_path hh).trans (chain_entry hi))

omit [DecidableEq S] in
theorem chain_start (hr : 0 < rootprice K ν) :
    ∃ i, ν i ≠ 0 ∧ chain K ν = depth K (rootprice K ν) i := by
  obtain ⟨_,⟨j,hj,_⟩,_⟩ := peak_pos hr
  have h : (univ.filter fun i => ν i ≠ 0).Nonempty :=
    ⟨j,mem_filter.mpr ⟨mem_univ _,abs_pos.mp hj⟩⟩
  obtain ⟨i,hi,he⟩ := exists_mem_eq_sup _ h (depth K (rootprice K ν))
  exact ⟨i,(mem_filter.mp hi).2,he⟩

theorem solve_start (nn : NN K) (hr : 0 < rootprice K ν) (hi : ν i ≠ 0) :
    resolved K (rootprice K ν) (periodLcm K ν) i := by
  apply solve_rows nn hr (lcm_positive nn hr)
  · exact fun _ h => root_le ⟨i,abs_pos.mpr hi,h⟩
  · intro j h he
    exact dvd_lcm (mem_filter.mpr ⟨mem_univ _,⟨i,abs_pos.mpr hi,h⟩,he⟩)

theorem signed_age (nn : NN K) (hr : 0 < rootprice K ν) (t : ℕ) :
    ∃ a : ℝ, pole (chain K ν) (age K ν t) a := by
  have he (i : S) : ∃ a : ℝ, pole (chain K ν)
      (C (ν i) * sample K (rootprice K ν) (periodLcm K ν) t i) a := by
    by_cases h : ν i = 0
    · exact ⟨0,by simp [h,pole.zero]⟩
    obtain ⟨a,_,ha⟩ := ((solve_start nn hr h t).1).inc (chain_entry h)
    exact ⟨_,ha.scale (ν i)⟩
  choose a ha using he
  exact ⟨_,pole.sum univ (fun i _ => ha i)⟩

theorem positive_age (nn : NN K) (hr : 0 < rootprice K ν) (hu : 0 ≤ ν) (t : ℕ) :
    lead (chain K ν) (age K ν t) := by
  obtain ⟨j,hj,he⟩ := chain_start hr
  apply lead.sum (i:=j)
  · intro i
    by_cases h : ν i = 0
    · simp [h,degree.zero]
    exact (((solve_start nn hr h t).1).inc (chain_entry h)).scale (hu i)
  rw [he]
  have h := chain_positive hr
  rw [he] at h
  exact ((solve_start nn hr hj t).2 h).scale ((hu j).lt_of_ne (Ne.symm hj))

theorem age_coeff (K : Matrix S S ℝ) (ν : S → ℝ) (t n : ℕ) :
    coeff n (age K ν t) = survival K ν (periodLcm K ν*n+t)/rootprice K ν^(periodLcm K ν*n+t) := by
  simp only [age,map_sum,coeff_C_mul,sample,coeff_mk,row,survival,dotProduct,mulVec,unit_power,
    sum_div,div_mul_eq_mul_div,mul_div_assoc]

end RenewableSelfRevision.Supply
