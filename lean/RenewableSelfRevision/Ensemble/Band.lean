import RenewableSelfRevision.Ensemble.Tails

open Real Set Matrix Finset Filter Topology
open RenewableSelfRevision.Supply RenewableSelfRevision.Sparse RenewableSelfRevision.Size RenewableSelfRevision.Ensemble.Profiles
noncomputable section
namespace RenewableSelfRevision.Ensemble.Machine

variable {S : Type*} [Fintype S] [DecidableEq S]
    {b u q l D : ℝ} (T : Machine S b u q l D)

theorem band (hl : 2/3 < l) (hd : demand b u T.root ≤ q) :
    ∃ (m M₀ n₀ : ℕ) (c C : ℝ), 0 < m ∧ 1 ≤ M₀ ∧ 0 < c ∧ 0 < C ∧
    ∀ M h n : ℕ, h ≤ M →
    let f := (1+(n:ℝ))^T.degree
    (M₀ ≤ M → n₀ ≤ n → 1 ≤ h →
      c*f*safe b u q T.root M h n ≤ T.funded M h n (n/m)) ∧
    T.unrestricted M h n + Supply.exits b (T.unrestricted M h) n ≤
      C*f*Supply.scalar b u q T.root (max M 1) (max M 1) n := by
  obtain ⟨m,c,C,A,r,hm,hc,hC,_,hr,hr',he⟩ := T.polynomial hl
  obtain ⟨M₀,hM₀,a,s,ha,hs,_,h⟩ := Profiles.floor T.inlet hd hr'
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.1 (power_gap 0 (T.hb.trans hr).le hs
    (C:=A) (mul_pos (half_pos hc) ha))
  obtain ⟨K,hK,ht⟩ := tails T.inlet
  refine ⟨m,M₀,n₀,c/2,C*(1+K),hm,hM₀,half_pos hc,by positivity,?_⟩
  intro M i n hi f
  constructor
  · intro hM hn hi'
    have hh := hn₀ n hn
    rw [pow_zero,mul_one] at hh
    apply le_trans _ (he M i n).1
    rw [mul_comm (c/2),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith [mul_le_mul_of_nonneg_left (h M hM i hi' n) (half_pos hc).le]
  let B := max M 1
  let G := Supply.scalar b u q T.root B B
  have hf : 0 ≤ f := by unfold f;positivity
  have hu (j : ℕ) (hj : j ≤ n) : T.unrestricted M i j ≤ C*f*G j := by
    refine (he M i j).2.trans ?_
    rw [mul_left_comm,←mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (by gcongr) _) hC.le)
      (scalar_mono T.inlet (le_max_left ..) (hi.trans (le_max_left ..)) _)
      (scalar_nn T.inlet _ _ _) (by positivity)
  have he' : Supply.exits b (T.unrestricted M i) n ≤ C*f*Supply.exits b G n := by
    rw [Supply.exits,Supply.exits,mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (hu _ (Nat.sub_le .. |>.trans (Nat.sub_le ..)))
      (pow_pos T.hb _).le
  refine (add_le_add (hu n le_rfl) he').trans ?_
  have hh := mul_le_mul_of_nonneg_left (ht B (le_max_right ..) n) (mul_nonneg hC.le hf)
  change C*f*Supply.exits b G n ≤ C*f*(K*G n) at hh
  change _ ≤ C*(1+K)*f*G n
  linarith only [hh]

end RenewableSelfRevision.Ensemble.Machine
