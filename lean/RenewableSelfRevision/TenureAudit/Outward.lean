import RenewableSelfRevision.Tenure.Prices

noncomputable section
namespace RenewableSelfRevision.Tenure
open Case

set_option maxHeartbeats 1500000 in
theorem outward :
    pair.cutoff = 281251599/380299000 ∧
    wall.bound/A 0.79 = 2202439544821/2287900000000 ∧
    pair.bound/A 0.91 = 387144375158040691/1018599169900000000 ∧
    0.962646 < wall.bound/A 0.79 ∧ wall.bound/A 0.79 < 0.962647 ∧
    0.380075 < pair.bound/A 0.91 ∧ pair.bound/A 0.91 < 0.380076 ∧
    4.54041 < A 0.79 ∧ wall.bound < 4.37083 ∧
    9.82318 < A 0.91 ∧ pair.bound < 3.73355 ∧
    4.51771 < 0.995*A 0.79 ∧ 9.7 < 0.995*A 0.91 := by
  norm_num [wall,pair,A,L,bound,cutoff,stay,change,wait,B,a,h,max_def]

theorem odds {d x y t u : ℝ} (hd : 0 < d) (hy : 0 < y) (ht : 0 < t)
    (h : (A 0.79 ≤ t ∧ u ≤ wall.bound ∧ 0.962647 ≤ x/y) ∨
      (A 0.91 ≤ t ∧ u ≤ pair.bound ∧ 0.380076 ≤ x/y)) :
    y*u/d < x*t/d := by
  rw [better hd hy ht]
  rcases h with ⟨hl,hu,ho⟩ | ⟨hl,hu,ho⟩
  · exact lt_of_le_of_lt (div_le_div₀ wall.bound_pos.le hu (by norm_num [A,L]) hl)
      (outward.2.2.2.2.1.trans_le ho)
  exact lt_of_le_of_lt (div_le_div₀ pair.bound_pos.le hu (by norm_num [A,L]) hl)
    (outward.2.2.2.2.2.2.1.trans_le ho)
end RenewableSelfRevision.Tenure
