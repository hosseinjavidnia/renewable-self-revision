import RenewableSelfRevision.Ensemble.Grip

open Real Finset
noncomputable section
namespace RenewableSelfRevision.Ensemble.Grip

variable (B G κ h c : ℝ)
def stroke (n : ℕ) := exp (-(h*n)) * (B+G*(1-exp (-(κ*n)))) - c*n
def marginal (n : ℕ) :=
  G*(1-exp (-h-κ))*exp (-(κ*n))-((B+G)*(1-exp (-h))+c*exp (h*n))

theorem value (A τ D : ℝ) (n : ℕ) :
    exp (-(h*n)) * (hold κ n τ D * A + (1-hold κ n τ D)*B) - c*n =
      stroke B ((A-B)*exp (-(τ*D))) κ h c n := by
  unfold stroke hold
  ring

theorem difference (n : ℕ) :
    stroke B G κ h c (n+1)-stroke B G κ h c n =
      exp (-(h*n))*marginal B G κ h c n := by
  unfold stroke marginal
  rw [Nat.cast_add,Nat.cast_one,show -(h*((n:ℝ)+1))= -(h*n)+ -h by ring,
    show -(κ*((n:ℝ)+1))= -(κ*n)+ -κ by ring,exp_add,exp_add,sub_eq_add_neg (-h),exp_add]
  have he : exp (-(h*n))*exp (h*n) = 1 := by rw [←exp_add,neg_add_cancel,exp_zero]
  linarith [congrArg (fun x => c*x) he]

theorem justified (n : ℕ) :
    stroke B G κ h c n ≤ stroke B G κ h c (n+1) ↔
      (B+G)*(1-exp (-h))+c*exp (h*n) ≤ G*(1-exp (-h-κ))*exp (-(κ*n)) := by
  rw [←sub_nonneg,difference,mul_nonneg_iff_of_pos_left (exp_pos _),marginal,sub_nonneg]

theorem tie (n : ℕ) :
    stroke B G κ h c n = stroke B G κ h c (n+1) ↔ marginal B G κ h c n = 0 := by
  rw [eq_comm,←sub_eq_zero,difference,mul_eq_zero,or_iff_right (exp_pos _).ne']

variable {B G κ h c}

theorem diminishing (hG : 0 ≤ G) (hk : 0 ≤ κ) (hh : 0 ≤ h) (hc : 0 ≤ c) :
    Antitone (marginal B G κ h c) := by
  intro i j hij
  unfold marginal
  have hp := sub_nonneg.mpr (exp_le_one_iff.mpr (show -h-κ ≤ 0 by linarith))
  gcongr

def stop (B G κ h c : ℝ) (cap : ℕ) :=
  Nat.find (show ∃ n : ℕ, n=cap ∨ marginal B G κ h c n < 0 from ⟨cap,Or.inl rfl⟩)

theorem optimal (hG : 0 ≤ G) (hk : 0 ≤ κ) (hh : 0 ≤ h) (hc : 0 ≤ c) (cap : ℕ) :
    let k := stop B G κ h c cap
    k ≤ cap ∧ (k=cap ∨ marginal B G κ h c k < 0) ∧
    (∀ i < k, 0 ≤ marginal B G κ h c i) ∧
    ∀ n ≤ cap, stroke B G κ h c n ≤ stroke B G κ h c k := by
  let H : ∃ n : ℕ, n=cap ∨ marginal B G κ h c n < 0 := ⟨cap,Or.inl rfl⟩
  let k := stop B G κ h c cap
  have he : k ≤ cap := Nat.find_min' H (Or.inl rfl)
  have hlo : k=cap ∨ marginal B G κ h c k < 0 := Nat.find_spec H
  have hhi (i : ℕ) (hi : i < k) : 0 ≤ marginal B G κ h c i :=
     not_lt.mp (fun h => Nat.find_min H hi (Or.inr h))
  refine ⟨he,hlo,hhi,?_⟩
  intro n hn
  change _ ≤ stroke _ _ _ _ _ k
  rcases le_or_gt n k with hnk|hnk
  · induction hnk using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ n hnk ih =>
      apply le_trans _ (ih ((show n+1 ≤ k from hnk).trans he))
      rw [←sub_nonneg,difference]
      exact mul_nonneg (exp_pos _).le (hhi n hnk)
  · have hm := hlo.resolve_left (by omega)
    have h' (i : ℕ) (hi : k ≤ i) : stroke B G κ h c (i+1) ≤ stroke B G κ h c i := by
      rw [←sub_nonpos,difference]
      exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
        ((diminishing hG hk hh hc hi).trans hm.le)
    exact antitoneOn_nat_Ici_of_succ_le h' (Set.left_mem_Ici) hnk.le hnk.le

theorem random (hG : 0 ≤ G) (hk : 0 ≤ κ) (hh : 0 ≤ h) (hc : 0 ≤ c)
    (cap : ℕ) {I : Type*} [Fintype I] (p : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hw : ∑ i, p i = 1) (k : I → ℕ) (hcap : ∀ i, k i ≤ cap) :
    ∑ i, p i * stroke B G κ h c (k i) ≤ stroke B G κ h c (stop B G κ h c cap) := by
  refine (sum_le_sum (s:=univ) (fun i _ => mul_le_mul_of_nonneg_left
    ((optimal (B:=B) hG hk hh hc cap).2.2.2 (k i) (hcap i)) (hp i))).trans_eq ?_
  rw [←sum_mul,hw,one_mul]

end RenewableSelfRevision.Ensemble.Grip
