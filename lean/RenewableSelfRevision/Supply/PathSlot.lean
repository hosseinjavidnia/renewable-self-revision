import RenewableSelfRevision.Supply.PriceDrop

noncomputable section
namespace RenewableSelfRevision.Supply
open Finset Matrix Relation Sparse Set
open scoped Classical
variable {S : Type*} [DecidableEq S] [Fintype S] {K : Matrix S S ℝ}
  {b u q v : ℝ} {ν : S → ℝ}

theorem served_step (b u q : ℝ) (L : ℕ → ℝ) (M h n : ℕ) :
    served b u q L M h (n+1) =
      ∑ a, flag u q a * b^(1-take h a) *
        served b u q (fun k => L (take h a+k)) M (after M h a) n := by
  simp only [served,avg,uses,mul_assoc]
  refine sum_congr rfl fun a _ => congrArg (flag u q a * ·) ?_
  rw [←avg_mul]
  refine avg_congr _ _ fun w hw => ?_
  have h' := (uses_le (M:=M) (after M h a) w).trans ((offers_le _).trans hw.le)
  have ht := take_le h a
  rw [show n+1-(take h a + uses M (after M h a) w) =
    1-take h a + (n-uses M (after M h a) w) by omega,pow_add,mul_assoc]

theorem served_one (b u q : ℝ) (L : ℕ → ℝ) (h : Bool) (n : ℕ) :
    served b u q L 1 h.toNat (n+1) =
      if h then (1-u)*b*served b u q L 1 1 n +
        u*q*served b u q (fun k => L (k+1)) 1 1 n +
        u*(1-q)*served b u q (fun k => L (k+1)) 1 0 n
      else b*q*served b u q L 1 1 n + b*(1-q)*served b u q L 1 0 n := by
  rw [served_step,Fintype.sum_prod_type]
  cases h <;> simp [flag,coin,take,after,refill,offer,Nat.add_comm 1] <;> ring

def slotMass (K : Matrix S S ℝ) (b u q : ℝ) (ν : S → ℝ) (h : Bool) (n : ℕ) :=
  ν ⬝ᵥ fun i => ((slots K b u q ^ n) *ᵥ 1) (h,i)

theorem slot_mass_eq (K : Matrix S S ℝ) (b u q : ℝ) (ν : S → ℝ) (h : Bool) (n : ℕ) :
    slotMass K b u q ν h n = served b u q (survival K ν) 1 h.toNat n := by
  induction n generalizing ν h with
  | zero => simp [slotMass,served,avg,uses,survival]; rfl
  | succ n ih =>
    have he : (fun k => survival K ν (k+1)) = survival K (ν ᵥ* K) := by
      ext k
      rw [survival,survival,pow_succ',←mulVec_mulVec,dotProduct_mulVec]
    rw [served_one,he]
    change _ = if h then (1-u)*b*served b u q (survival K ν) 1 true.toNat n +
      u*q*served b u q (survival K (ν ᵥ* K)) 1 true.toNat n +
      u*(1-q)*served b u q (survival K (ν ᵥ* K)) 1 false.toNat n
      else b*q*served b u q (survival K ν) 1 true.toNat n +
        b*(1-q)*served b u q (survival K ν) 1 false.toNat n
    simp only [←ih,slotMass,pow_succ',←mulVec_mulVec,slots_mul,←dotProduct_mulVec]
    cases h <;> simp [dotProduct,mul_add,sum_add_distrib,mul_sum,mul_left_comm]

theorem slot_full_mass (K : Matrix S S ℝ) (b u q : ℝ) (ν : S → ℝ) (n : ℕ) :
    survival (slots K b u q) (atFull ν) n = served b u q (survival K ν) 1 1 n := by
  change _ = served b u q (survival K ν) 1 true.toNat n
  rw [←slot_mass_eq _ _ _ _ _ true]
  rw [survival,dotProduct,Fintype.sum_prod_type]
  simp [atFull,slotMass,dotProduct]

theorem one_factor_eq (hb : 0 < b) (hu : u ∈ Ioo (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1)
    (hv : b < v) : rho (stock b u q v 1) = one_factor b u v q := by
  obtain ⟨a,ha,h0,h1⟩ := one_vector hb hu hq hv
  apply eigen (stock_nn hb hu hq (hb.trans hv) _) (a:=fun i => a (decide (i.val = 1)))
    (fun _ => ha _) (peak_nn (one b u v q) 1)
  ext i
  rw [action_eq _ _ _ _ _ _ (fun j => a (decide (j=1)))]
  unfold one_factor at h0 h1
  fin_cases i
  · simp [action,receipt]
    linarith
  · simp [action,receipt]
    unfold coeffWeight at h1
    linarith

end RenewableSelfRevision.Supply
