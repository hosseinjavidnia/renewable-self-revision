import RenewableSelfRevision.Supply.Last

noncomputable section
namespace RenewableSelfRevision.Supply.Euler
open Finset Real Entry Entry.Graph Filter Topology
open scoped Classical Nat
variable {S E : Type*} [Fintype E] {G : Graph S E} {D : Set E} {c : E → ℕ} {e : E}
  {i r : S} {k : ℕ} {T : Tree G D r}

def permitted (G : Graph S E) (i : S) (c : E → ℕ) (e : E) := G.src e = i ∧ 0 < c e

def mass (G : Graph S E) (r : S) (p : ℕ → E → ℝ) : ℕ → S → (E → ℕ) → ℝ
  | 0,i,_ => if i = r then 1 else 0
  | n+1,i,c => ∑ e, if permitted G i c e then
      p n e * mass G r p n (G.dst e) (consume c e) else 0

theorem mass_nn {p : ℕ → E → ℝ} (h : 0 ≤ p) (n : ℕ) (i : S) (c : E → ℕ) :
    0 ≤ mass G r p n i c := by
  induction n generalizing i c with
  | zero => simp [mass]; split <;> simp
  | succ n ih =>
    rw [mass]
    refine sum_nonneg fun e _ => ?_
    split
    · exact mul_nonneg (h n e) (ih _ _)
    exact le_rfl

def places (G : Graph S E) (r : S) (c : E → ℕ) (i : S) :=
  amount G.src c i - (if i=r then 0 else 1)

theorem slots_left :
    (places G r c i : ℝ) ≤ ∑ e, if eligibleMove T c i e then (c e:ℝ) else 0 := by
  have hh (e) : (if G.src e = i then c e else 0) ≤
      (if eligibleMove T c i e then c e else 0) +
      (if T.chosen e ∧ G.src e = i then 1 else 0) := by
    unfold eligibleMove
    by_cases h : G.src e = i <;> by_cases ht : T.chosen e <;>
      simp [h,ht] <;> split_ifs <;> omega
  have hs : (∑ e, if T.chosen e ∧ G.src e = i then 1 else 0) ≤
      (if i=r then 0 else 1 : ℕ) := by
    by_cases h : ∃ e, T.chosen e ∧ G.src e = i
    · obtain ⟨e,he,hi⟩ := h
      rw [sum_eq_single e,if_pos ⟨he,hi⟩,if_neg (hi ▸ (T.step _ he).2.1 : i ≠ r)]
      · intro a _ ha
        exact if_neg fun h => ha (T.unique _ _ h.1 he (h.2.trans hi.symm))
      · simp
    · push Not at h
      simp [fun e => not_and.mpr (h e)]
  have hu := sum_le_sum (s:=univ) (fun e _ => hh e)
  rw [sum_add_distrib] at hu
  have hz : places G r c i ≤ ∑ e, if eligibleMove T c i e then c e else 0 :=
    Nat.sub_le_iff_le_add.mpr (hu.trans (Nat.add_le_add_left hs _))
  exact_mod_cast hz

theorem enough_slots (h : 0 < amount G.src c i) :
    (max 1 (places G r c i) : ℕ) ≤ ∑ e, if eligibleMove T c i e then (c e:ℝ) else 0 := by
  have hh := slots_left (T:=T) (c:=c) (i:=i)
  by_cases hz : 1 ≤ places G r c i
  · rwa [max_eq_right hz]
  have hs : amount G.src c i = 1 := by unfold places at hz; split at hz <;> omega
  obtain ⟨e,he,hc⟩ := (amount_pos G.src).mp h
  rw [max_eq_left (le_of_not_ge hz)]
  refine le_trans ?_ (single_le_sum (f:=fun a => if eligibleMove T c i a then (c a:ℝ) else 0)
    (fun _ _ => by dsimp; split <;> positivity) (mem_univ e))
  dsimp only
  rw [if_pos (show eligibleMove T c i e from ⟨he,hc,fun _ => Or.inr hs⟩)]
  exact_mod_cast hc

omit [Fintype E] in
theorem fact_drop {a b d : ℕ} (h : a+1=b) :
    ((b-d)!:ℝ) = ↑(max 1 (b-d)) * ((a-d)!:ℝ) := by
  by_cases ha : a < d
  · rw [show b-d=0 by omega,show a-d=0 by omega]
    simp
  rw [show b-d=a-d+1 by omega,max_eq_right (by omega : 1 ≤ a-d+1),
    Nat.factorial_succ]
  push_cast
  ring

variable [Fintype S]
def estimate (G : Graph S E) (r : S) (p : E → ℝ) (c : E → ℕ) :=
  (∏ i, ((places G r c i)!:ℝ)) * (∏ e, p e ^ c e) / ∏ e, ((c e)!:ℝ)

theorem drop (p : E → ℝ) (hc : 0 < c e) :
    estimate G r p c * (c e) =
      p e * estimate G r p (consume c e) * ↑(max 1 (places G r c (G.src e))) := by
  have hi : (∏ i, ((places G r c i)!:ℝ)) = ↑(max 1 (places G r c (G.src e))) *
      ∏ i, ((places G r (consume c e) i)!:ℝ) := by
    rw [←mul_prod_erase _ _ (mem_univ (G.src e)),
      ←mul_prod_erase _ (fun i => ((places G r (consume c e) i)!:ℝ)) (mem_univ (G.src e)),
      ←mul_assoc]
    congr 1
    · apply fact_drop (by simpa using cut_amount hc G.src (G.src e))
    refine prod_congr rfl fun i h => ?_
    have he := cut_amount hc G.src i
    rw [if_neg (ne_of_mem_erase h).symm,add_zero] at he
    simp [places,he]
  have h := cut hc e
  rw [if_pos rfl] at h
  have hk : (∏ a, p a ^ c a) = p e * ∏ a, p a ^ consume c e a := by
    rw [←mul_prod_erase _ _ (mem_univ e),
      ←mul_prod_erase _ (fun a => p a ^ consume c e a) (mem_univ e),←mul_assoc]
    congr 1
    · rw [←h,pow_succ']
    refine prod_congr rfl fun i hi => by simp [consume,ne_of_mem_erase hi]
  have hf : (∏ a, ((c a)!:ℝ)) = (c e:ℝ) * ∏ a, ((consume c e a)!:ℝ) := by
    rw [←mul_prod_erase _ _ (mem_univ e),
      ←mul_prod_erase _ (fun a => ((consume c e a)!:ℝ)) (mem_univ e),←mul_assoc]
    congr 1
    · rw [←h,Nat.factorial_succ,Nat.cast_mul]
    refine prod_congr rfl fun i hi => by simp [consume,ne_of_mem_erase hi]
  rw [estimate,estimate,hi,hk,hf]
  have he : (0:ℝ) < c e := by exact_mod_cast hc
  have hq : (0:ℝ) < ∏ a, ((consume c e a)!:ℝ) := prod_pos fun _ _ => by positivity
  field_simp

theorem tour {p : E → ℝ} (hp : 0 ≤ p) (h : safe T c) (hb : balance G r i c)
    (hk : (∑ e, c e) = k) :
    estimate G r p c ≤ mass G r (fun _ => p) k i c := by
  induction k generalizing i c with
  | zero =>
    have hz (a) : c a = 0 := Nat.eq_zero_of_le_zero ((single_le_sum (f:=c)
      (fun j _ => Nat.zero_le _) (mem_univ a)).trans_eq hk)
    simp [estimate,mass,end_at_root hk hb,places,amount,hz]
  | succ k ih =>
    let L : ℝ := ↑(max 1 (places G r c i))
    have hL : 0 < L := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.one_pos (le_max_left ..))
    have h0 : 0 ≤ estimate G r p c := div_nonneg
      (mul_nonneg (prod_nonneg fun _ _ => by positivity)
        (prod_nonneg fun a _ => pow_nonneg (hp a) _)) (prod_nonneg fun _ _ => by positivity)
    apply le_of_mul_le_mul_right _ hL
    refine le_trans (mul_le_mul_of_nonneg_left (enough_slots (T:=T)
      (continue_tour h hb (by rw [hk]; omega))) h0) ?_
    rw [mass,mul_sum,sum_mul]
    refine sum_le_sum fun e _ => ?_
    by_cases ha : eligibleMove T c i e
    · have he := ha.2.1
      rw [if_pos ha,if_pos (show permitted G i c e from ⟨ha.1,he⟩),
        drop p he,ha.1]
      apply mul_le_mul_of_nonneg_right _ hL.le
      exact mul_le_mul_of_nonneg_left (ih (cut_safe h ha)
        (cut_balance he (ha.1 ▸ hb)) (Nat.succ.inj ((cut_total he).trans hk))) (hp e)
    rw [if_neg ha,mul_zero]
    apply mul_nonneg _ hL.le
    split
    · exact mul_nonneg (hp _) (mass_nn (fun _ => hp) _ _ _)
    exact le_rfl

end RenewableSelfRevision.Supply.Euler
