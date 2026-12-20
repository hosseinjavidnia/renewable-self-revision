import RenewableSelfRevision.Sparse.Recovery

noncomputable section
namespace RenewableSelfRevision.Sparse.Recovery
open Finset Matrix Relation Filter Real Asymptotics
open scoped Classical Topology
variable (d : ℕ) {p r : ℝ}

def reset := request (Pi.single (Fin.last d) 1)
def matrix (p : ℝ) := mix (quiet d) (reset d) p
def factor (p r : ℝ) (i : State d) := ((1-p)/r) ^ i.val

theorem reset_action (x : State d → ℝ) (i : State d) :
    (reset d *ᵥ x) i = if i = 0 then x (Fin.last d) else 0 := by
  simp [reset,requested]

theorem reset_nn : NN (reset d) := by
  intro i j
  simp [reset,request,Pi.single_apply]
  split_ifs <;> simp

theorem equation_vector (hr : 0 < r) (he : r = 1-p + p*((1-p)/r)^d) :
    matrix d p *ᵥ factor d p r = r • factor d p r := by
  ext i
  rw [matrix,mix,add_mulVec,smul_mulVec,smul_mulVec,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,
    Pi.smul_apply,smul_eq_mul,smul_eq_mul,smul_eq_mul,action,reset_action]
  by_cases hi : i = 0
  · subst i
    simpa [factor,after] using he.symm
  rw [if_neg hi,mul_zero,add_zero]
  have hi' : i.val ≠ 0 := fun h => hi (Fin.ext h)
  simp only [factor,after]
  conv_rhs => rhs; rw [←Nat.sub_add_cancel (Nat.one_le_of_lt (Nat.pos_of_ne_zero hi')),pow_succ]
  field_simp

theorem equation_root (hp : 0 < p) (hp' : p < 1) (hr : 0 < r)
    (he : r = 1-p + p*((1-p)/r)^d) : radius (matrix d p) = r :=
  positive_radius (mix_nn (stochastic d).1 (reset_nn d) hp.le hp'.le) hr.le
    (fun i => pow_pos (div_pos (sub_pos.mpr hp') hr) i.val) (equation_vector d hr he)

theorem renewal (hp : 0 < p) (hp' : p < 1) :
    let a := radius (matrix d p)
    1-p < a ∧ a ≤ 1 ∧ a = 1-p + p*((1-p)/a)^d ∧ (a-1+p)*a^d = p*(1-p)^d := by
  let f := fun t : ℝ => (t-1+p)*t^d
  have hc : Continuous f := by unfold f; fun_prop
  have h1 : f (1-p) < p*(1-p)^d := by
    have := sub_pos.mpr hp'
    simp only [f,show 1-p-1+p=0 by ring,zero_mul]
    positivity
  have h2 : p*(1-p)^d ≤ f 1 := by
    simp only [f,sub_self,zero_add,one_pow,mul_one]
    exact mul_le_of_le_one_right hp.le (pow_le_one₀ (sub_pos.mpr hp').le (by linarith))
  obtain ⟨r,⟨hl,hu⟩,he⟩ := intermediate_value_Icc (show 1-p ≤ 1 by linarith)
    hc.continuousOn ⟨h1.le,h2⟩
  have hh : 1-p < r := hl.lt_of_ne (fun h => h1.ne ((congrArg f h).trans he))
  have hr := (sub_pos.mpr hp').trans hh
  have he' : r = 1-p + p*((1-p)/r)^d := by
    rw [div_pow,←mul_div_assoc,←he]
    simp only [f]
    rw [mul_div_cancel_right₀ _ (pow_pos hr _).ne']
    ring
  dsimp only
  rw [equation_root d hp hp' hr he']
  exact ⟨hh,hu,he',he⟩

theorem deterministic_expansion :
    (fun p : ℝ => -log (radius (matrix d p)) - d*p^2) =O[𝓝 0] (fun p => p^3) := by
  simpa [matrix,reset,Pi.single_apply,ite_mul] using
    expansion (Pi.single (Fin.last d) 1) (by simp)

end RenewableSelfRevision.Sparse.Recovery
