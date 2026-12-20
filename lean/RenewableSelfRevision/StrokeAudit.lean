import RenewableSelfRevision.Stroke.History

/-! A posteriori *finite-time* certificates for the physical stroke model.
The three trial prices and row witnesses can be selected in any manner.
No asymptotic approximation or minimizer hypothesis occurs in the bounds. -/
noncomputable section
namespace RenewableSelfRevision.StrokeAudit
open Filter Finset Topology Markov Real Perron Perron.Block Stroke
open scoped Classical
variable {S A : Type*} [Fintype A] (M : Block S A)

def live (n : ℕ) (i : S) := ∑ w ∈ histories A n, M.weight i w

theorem live_succ (n : ℕ) (i : S) : live M (n+1) i = M.op (live M n) i := by
  have inj : Function.Injective (fun t : A × List A => t.1 :: t.2) := by
    rintro ⟨a,v⟩ ⟨b,w⟩ h
    simpa using h
  rw [live,histories,sum_image inj.injOn,sum_product,op_apply]
  simp only [live,weight,mul_sum]

def Rows (l h d : ℝ) : Prop :=
  ∃ v : S → ℝ, (∀ i, 1 ≤ v i ∧ v i ≤ exp d) ∧
    ∀ i, exp l * v i ≤ M.op v i ∧ M.op v i ≤ exp h * v i

variable {l h d : ℝ}
theorem iterate (r : Rows M l h d) (n : ℕ) (i : S) :
    exp (n*l-d) ≤ live M n i ∧ live M n i ≤ exp (n*h+d) := by
  obtain ⟨v,hv,hr⟩ := r
  have main (k : ℕ) (j : S) : exp (k*l-d)*v j ≤ live M k j ∧
      live M k j ≤ exp (k*h)*v j := by
    induction k generalizing j with
    | zero =>
      simp only [live,histories,sum_singleton,weight,Nat.cast_zero,zero_mul,zero_sub,exp_neg,
        exp_zero,one_mul]
      exact ⟨by rw [inv_mul_le_iff₀ (exp_pos d),mul_one]; exact (hv j).2,(hv j).1⟩
    | succ k ih =>
      rw [live_succ,Nat.cast_succ,show ((k:ℝ)+1)*l-d = (k*l-d)+l by ring,
        show ((k:ℝ)+1)*h=k*h+h by ring,exp_add,exp_add,mul_assoc,mul_assoc]
      have hl := M.op_mono (x:=exp (k*l-d) • v) (y:=live M k) (fun u => (ih u).1) j
      have hh := M.op_mono (x:=live M k) (y:=exp (k*h) • v) (fun u => (ih u).2) j
      rw [map_smul,Pi.smul_apply,smul_eq_mul] at hl hh
      exact ⟨(mul_le_mul_of_nonneg_left (hr j).1 (exp_pos _).le).trans hl,
        hh.trans (mul_le_mul_of_nonneg_left (hr j).2 (exp_pos _).le)⟩
  rw [exp_add]
  exact ⟨(le_mul_of_one_le_right (exp_pos _).le (hv i).1).trans (main n i).1,
    (main n i).2.trans (mul_le_mul_of_nonneg_left (hv i).2 (exp_pos _).le)⟩

private theorem single (s ε x a p : ℝ) (hp : 0 ≤ p) (ha : 0 ≤ a) :
    (if |x| ≤ ε then p else 0) ≤ exp (|s| *ε)*(p*exp (s*x)) ∧
    p*exp (s*x) ≤ exp (|s| *ε)*(if |x| ≤ ε then p else 0) +
      exp (-(a*ε))*(p*exp ((s+a)*x) + p*exp ((s-a)*x)) := by
  by_cases hx : |x| ≤ ε
  · rw [if_pos hx]
    have hb : |s*x| ≤ |s| *ε := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
    obtain ⟨hl,hu⟩ := abs_le.mp hb
    constructor
    · rw [mul_left_comm,← exp_add]
      exact le_mul_of_one_le_right hp (one_le_exp_iff.mpr (by linarith))
    · exact le_add_of_le_of_nonneg (by rw [mul_comm _ p]; gcongr)
        (by positivity)
  rw [if_neg hx,mul_zero,zero_add,mul_add]
  constructor
  · positivity
  rcases lt_abs.mp (lt_of_not_ge hx) with h | h
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [mul_left_comm (exp _),← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith)) hp
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    rw [mul_left_comm (exp _),← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith)) hp

variable [Fintype S] [Nonempty S] (Y : S → A → ℝ) {a s ε l' u : ℝ}

theorem three (n : ℕ) (i : S) (ha : 0 ≤ a) (s ε : ℝ) :
    Upper.mass M.weight i (band M Y 0 ε i) n ≤
      exp (|s| *(ε*n))*live (M.tilt Y s) n i ∧
    live (M.tilt Y s) n i ≤ exp (|s| *(ε*n))*Upper.mass M.weight i (band M Y 0 ε i) n +
      exp (-(a*(ε*n))) * (live (M.tilt Y (s+a)) n i + live (M.tilt Y (s-a)) n i) := by
  simp only [live,Upper.mass,band,tilt_weight,← sum_add_distrib,mul_sum]
  constructor <;> refine sum_le_sum fun w hw => ?_ <;> rw [← (mem_histories ..).mp hw]
  · exact (single s _ _ a _ (M.weight_nn i w) ha).1
  · exact (single s _ _ a _ (M.weight_nn i w) ha).2

theorem upper (n : ℕ) (i : S) (ε : ℝ) (r : Rows (M.tilt Y s) l h d) :
    Upper.mass M.weight i (band M Y 0 ε i) n ≤ exp (n*(h+|s| *ε)+d) := by
  refine ((three M Y n i le_rfl s ε).1.trans
    (mul_le_mul_of_nonneg_left (iterate _ r n i).2 (exp_pos _).le)).trans ?_
  rw [← exp_add]
  exact le_of_eq (congrArg exp (by ring))

theorem lower (n : ℕ) (i : S) (ha : 0 ≤ a)
    (r : Rows (M.tilt Y s) l h d)
    (rp : Rows (M.tilt Y (s+a)) l' u d)
    (rm : Rows (M.tilt Y (s-a)) l' u d)
    (gap : log 4 + 2*d ≤ n*(l+a*ε-u)) :
    exp (n*(l-|s| *ε)-d-log 2) ≤ Upper.mass M.weight i (band M Y 0 ε i) n := by
  have b := (iterate _ r n i).1.trans (three M Y n i ha s ε).2
  have err := mul_le_mul_of_nonneg_left (add_le_add (iterate _ rp n i).2
    (iterate _ rm n i).2) (exp_pos (-(a*(ε*n)))).le
  have aux : exp (-(a*(ε*n))) * exp (n*u+d) ≤ exp (n*l-d)/4 := by
    rw [← exp_add,← exp_log (by norm_num : (0:ℝ) < 4),← exp_sub,exp_le_exp]
    linarith
  rw [mul_add] at err
  apply le_of_mul_le_mul_left _ (exp_pos (|s| *(ε*n)))
  rw [← exp_add,show |s| *(ε*n)+(n*(l-|s| *ε)-d-log 2) = n*l-d-log 2 by ring,
    exp_sub,exp_log (by norm_num : (0:ℝ) < 2)]
  linarith only [b,err,aux]

variable {B : ℕ} (ρ : Coupling)

theorem physical (n : ℕ) (hn : 0 < n) (i : Fin (B+1)) (ha : 0 ≤ a)
    (r : Rows ((device ρ B).tilt mark s) l h d)
    (rp : Rows ((device ρ B).tilt mark (s+a)) l' u d)
    (rm : Rows ((device ρ B).tilt mark (s-a)) l' u d)
    (gap : log 4 + 2*d ≤ n*(l+a*ε-u)) :
    let p := Upper.mass (unscaled ρ B) i (accepted 0 ε i) n
    0 < p ∧ -h-|s| *ε-d/n ≤ -log p/n ∧ -log p/n ≤ -l+|s| *ε+(d+log 2)/n := by
  dsimp only
  rw [raw_mass]
  have hl := lower _ _ n i ha r rp rm gap
  have hu := upper _ _ n i ε r
  have hp := lt_of_lt_of_le (exp_pos _) hl
  rw [← le_log_iff_exp_le hp] at hl
  rw [← log_le_iff_le_exp hp] at hu
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  refine ⟨hp,?_,?_⟩
  · rw [le_div_iff₀ hn',sub_mul,div_mul_cancel₀ _ hn'.ne']
    linarith
  · rw [div_le_iff₀ hn',add_mul,div_mul_cancel₀ _ hn'.ne']
    linarith

end RenewableSelfRevision.StrokeAudit
