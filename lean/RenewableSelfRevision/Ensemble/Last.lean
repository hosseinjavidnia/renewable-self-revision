import RenewableSelfRevision.Ensemble.Consumption

open Real Set Matrix Finset
open RenewableSelfRevision.Supply RenewableSelfRevision.Sparse RenewableSelfRevision.Ensemble.Profiles
noncomputable section
namespace RenewableSelfRevision.Ensemble.Machine

theorem snoc (u q : ℝ) (n : ℕ) (f : List Flag → ℝ) :
    avg u q (n+1) f = avg u q n (fun w => ∑ a, flag u q a * f (w++[a])) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    conv_lhs => rw [avg]
    conv_rhs => rw [avg]
    exact sum_congr rfl fun a _ => congrArg (flag u q a * ·) (ih (fun w => f (a::w)))

theorem last_free (M h : ℕ) (w : List Flag) (f y : Bool) :
    (noMiss M h (w++[(f,y)]) ↔ noMiss M h (w++[(f,true)])) ∧
    (0 < M → 0 < finish M h (w++[(f,true)])) := by
  have he : uses M h (w++[(f,y)]) = uses M h (w++[(f,true)]) ∧
      offers (w++[(f,y)]) = offers (w++[(f,true)]) := by
    induction w generalizing h with
    | nil => exact ⟨rfl,rfl⟩
    | cons a w ih => simp only [List.cons_append,uses,offers,(ih (after M h a)).1,
        (ih (after M h a)).2,and_self]
  refine ⟨by rw [noMiss,noMiss,he.1,he.2],fun hM => ?_⟩
  clear he
  induction w generalizing h with
  | nil => simp [finish,after,refill,hM]
  | cons a w ih => exact ih (after M h a)

variable {S : Type*} [Fintype S] {b u q l D : ℝ} (T : Machine S b u q l D)

theorem last_marks {g : ℕ → ℝ} (hg : Monotone g)
    (w : List Flag) (f y : Bool) (k : ℕ) :
    T.calls g (w++[(f,y)]) k ≤ T.calls g (w++[(f,true)]) k := by
  induction w generalizing k with
  | nil =>
    cases f
    · exact le_rfl
    simp only [List.nil_append,calls,if_true]
    exact add_le_add le_rfl (monotone_vec T.marked (fun _ => hg (by cases y <;> simp)))
  | cons a w ih =>
    rw [List.cons_append,List.cons_append,calls,calls]
    split
    · exact add_le_add (monotone_vec T.sub (ih _)) (monotone_vec T.marked (ih _))
    exact fun i => mul_le_mul_of_nonneg_left (ih _ i) T.hb.le

def serviceWord (M h m : ℕ) (w : List Flag) :=
  if noMiss M h w then T.ν ⬝ᵥ T.calls (fun j => if m < j then 1 else 0) w 0 else 0

def primedEnd (M h n m : ℕ) := avg u q n (fun w =>
  if 0 < finish M h w then T.serviceWord M h m w else 0)

theorem service_nn (M h m : ℕ) (w : List Flag) : 0 ≤ T.serviceWord M h m w := by
  unfold serviceWord
  split
  · exact T.test_pos (fun i => by split <;> simp) _
  exact le_rfl

theorem last_mono (M h m : ℕ) (w : List Flag) (f y : Bool) :
    T.serviceWord M h m (w++[(f,y)]) ≤ T.serviceWord M h m (w++[(f,true)]) := by
  simp only [serviceWord,(last_free M h w f y).1]
  split
  · refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (T.last_marks ?_ w f y 0 i) (T.init i)
    intro k j hj
    dsimp only
    split_ifs <;> first | omega | simp
  exact le_rfl

theorem terminal {M : ℕ} (hM : 0 < M) (h n m : ℕ) :
    q*T.funded M h (n+1) m ≤ T.primedEnd M h (n+1) m ∧
    T.primedEnd M h (n+1) m ≤ T.funded M h (n+1) m := by
  change q*avg u q (n+1) (T.serviceWord M h m) ≤ _ ∧
    _ ≤ avg u q (n+1) (T.serviceWord M h m)
  constructor
  · rw [primedEnd,snoc,snoc,←avg_mul]
    refine avg_mono T.hu.1.le T.hu.2.le T.hq.1.le T.hq.2.le ?_
    intro w _
    simp only [Fintype.sum_prod_type,mul_sum]
    refine sum_le_sum ?_
    intro f _
    rw [Fintype.sum_bool,Fintype.sum_bool,if_pos ((last_free M h w f true).2 hM)]
    refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg
      (flag_nn T.hu.1.le T.hu.2.le T.hq.1.le T.hq.2.le _)
      (by split;exact T.service_nn ..;exact le_rfl)))
    have hh := mul_le_mul_of_nonneg_left (T.last_mono M h m w f false)
      (mul_nonneg T.hq.1.le (flag_nn T.hu.1.le T.hu.2.le T.hq.1.le T.hq.2.le (f,false)))
    simp only [flag,coin,if_true,Bool.false_eq_true,if_false] at hh ⊢
    linarith
  refine avg_mono T.hu.1.le T.hu.2.le T.hq.1.le T.hq.2.le ?_
  intro w _
  dsimp only
  split
  · exact le_rfl
  exact T.service_nn ..

end RenewableSelfRevision.Ensemble.Machine

namespace RenewableSelfRevision.Ensemble.Machine
variable {S : Type*} [Fintype S] [DecidableEq S]
    {b u q l D : ℝ} (T : Machine S b u q l D)

theorem primed_eligible (h : ℕ → ℕ) (hc : ∀ M, h M ≤ M)
    (hi : ∀ M, 1 ≤ M → 1 ≤ h M) {m : ℕ} (hm : 0 < m) :
    T.Eligible m (fun M n => T.primedEnd M (h M) n (n/m)) := by
  obtain ⟨U,hU,hu⟩ := (T.prepaid h hc hi m).2.hi
  refine ⟨?_,⟨U,hU,fun M n => ?_⟩,⟨q,T.hq.1,fun M n hM ht => ?_⟩⟩
  · intro M n
    rw [←avg_const u q n 0]
    refine avg_mono T.hu.1.le T.hu.2.le T.hq.1.le T.hq.2.le ?_
    intro w _
    dsimp only
    split
    · exact T.service_nn ..
    exact le_rfl
  · obtain ⟨i,hi,he⟩ := hu M n
    refine ⟨i,hi,le_trans ?_ he⟩
    refine avg_mono T.hu.1.le T.hu.2.le T.hq.1.le T.hq.2.le ?_
    intro w _
    dsimp only
    split
    · exact le_rfl
    exact T.service_nn ..
  have hn := lt_of_lt_of_le (Nat.mul_pos (Nat.mul_pos (by decide : 0<2) hm) hM) ht
  cases n
  · omega
  exact ⟨_,hi M hM,hc M,(T.terminal hM _ _ _).1⟩
end RenewableSelfRevision.Ensemble.Machine
