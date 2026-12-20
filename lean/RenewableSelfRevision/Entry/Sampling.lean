import RenewableSelfRevision.Entry.Types

/-! A stationary experiment with an arbitrary conserved edge flow.
No irreducibility of the auxiliary experiment is required. -/
set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Entry.Graph
open Filter Finset Real Markov
open scoped Topology Classical
variable {S E : Type*} [Fintype E] (G : Graph S E) (x : E → ℝ)

def draw (i : S) (w : List E) := if G.valid i w then product (G.prob x) w else 0
def portion (i : S) (w : List E) := G.out x i * G.draw x i w

theorem draw_nn (h : G.Flow x) (i : S) (w : List E) : 0 ≤ G.draw x i w := by
  unfold draw
  split
  · exact product_nn _ (G.prob_nn x h.simplex.1) w
  · exact le_rfl

theorem portion_nn (h : G.Flow x) (i : S) (w : List E) : 0 ≤ G.portion x i w :=
  mul_nonneg (G.out_nn x h.simplex.1 i) (G.draw_nn x h i w)

theorem portion_cons (h : G.Flow x) (i : S) (e : E) (w : List E) :
    G.portion x i (e::w) =
      if G.src e = i then x e * G.draw x (G.dst e) w else 0 := by
  by_cases he : G.src e = i
  · subst i
    simp only [portion,draw,valid,true_and,if_true]
    split
    · change _ * (G.prob x e * product _ w) = _
      rw [←mul_assoc,G.reconstruct x h.simplex.1 e]
    · simp
  · simp [portion,draw,valid,he]

theorem portion_pos (h : G.Flow x) (i : S) (w : List E) :
    0 < G.portion x i w ↔
      0 < G.out x i ∧ G.valid i w ∧ ∀ e ∈ w, 0 < x e := by
  have he : 0 < G.portion x i w ↔ 0 < G.out x i ∧ 0 < G.draw x i w :=
    ⟨fun hp => ⟨pos_of_mul_pos_left hp (G.draw_nn x h i w),
      pos_of_mul_pos_right hp (G.out_nn x h.simplex.1 i)⟩,fun hp => mul_pos hp.1 hp.2⟩
  rw [he,draw]
  by_cases hw : G.valid i w
  · simp [hw,product_pos_iff _ (G.prob_nn x h.simplex.1),G.prob_pos x h.simplex.1]
  · simp [hw]

theorem positive_dst (h : G.Flow x) (e : E) (he : 0 < x e) : 0 < G.out x (G.dst e) := by
  rw [←h.balanced]
  refine he.trans_le (le_trans ?_ (single_le_sum
    (f := fun a => if G.dst a = G.dst e then x a else 0)
    (fun a _ => by dsimp; split <;> simp [h.simplex.1]) (mem_univ e)))
  simp

theorem portion_total (h : G.Flow x) (n : ℕ) (i : S) :
    ∑ w ∈ histories E n, G.portion x i w = G.out x i := by
  induction n generalizing i with
  | zero => simp [histories,portion,draw,valid,product]
  | succ n ih =>
    have inj : Function.Injective (fun t : E × List E => t.1 :: t.2) := by
      rintro ⟨a,v⟩ ⟨b,w⟩ h0
      simpa using h0
    rw [histories,sum_image inj.injOn,sum_product]
    refine sum_congr rfl fun e _ => ?_
    by_cases ha : G.src e = i
    · simp only [portion_cons G x h,ha,if_true,← mul_sum]
      rcases (h.simplex.1 e).eq_or_lt with hz|hp
      · simp [←hz]
      have hh := ih (G.dst e)
      simp only [portion,←mul_sum] at hh
      rw [mul_eq_left₀ (G.positive_dst x h e hp).ne'] at hh
      rw [hh,mul_one]
    · simp [portion_cons G x h,ha]

variable [Fintype S]

def average (n : ℕ) (f : List E → ℝ) :=
  ∑ i, ∑ w ∈ histories E n, G.portion x i w * f w

theorem average_one (h : G.Flow x) (n : ℕ) : G.average x n (fun _ => 1) = 1 := by
  simp only [average,mul_one,G.portion_total x h,G.out_total x h.simplex]

theorem average_succ (h : G.Flow x) (n : ℕ) (f : List E → ℝ) :
    G.average x (n+1) f = ∑ e, ∑ w ∈ histories E n, x e * G.draw x (G.dst e) w * f (e::w) := by
  have inj : Function.Injective (fun t : E × List E => t.1 :: t.2) := by
    rintro ⟨a,v⟩ ⟨b,w⟩ h0
    simpa using h0
  unfold average
  simp_rw [histories,sum_image inj.injOn,sum_product]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [sum_comm]
  simp [portion_cons G x h,ite_mul]

theorem average_tail (h : G.Flow x) (n : ℕ) (f : List E → ℝ) :
    ∑ e, ∑ w ∈ histories E n, x e * G.draw x (G.dst e) w * f w = G.average x n f := by
  simp_rw [mul_assoc,←mul_sum]
  rw [← collect x G.dst (fun i => ∑ w ∈ histories E n, G.draw x i w * f w)]
  change (∑ i, G.incoming x i * _) = _
  simp_rw [h.balanced,mul_sum,←mul_assoc]
  rfl

theorem average_count (h : G.Flow x) (n : ℕ) (a : E) :
    G.average x n (fun w => count w a) = n*x a := by
  induction n with
  | zero => simp [average,histories,count,tally]
  | succ n ih =>
    rw [G.average_succ x h]
    simp_rw [count_cons,mul_add,sum_add_distrib]
    rw [G.average_tail x h n (fun w => count w a),ih,Nat.cast_succ,add_mul,one_mul]
    rw [sum_comm]
    simp [mul_ite]
    rw [←mul_sum]
    rcases (h.simplex.1 a).eq_or_lt with hz|hp
    · simp [←hz]
    have hh := G.portion_total x h n (G.dst a)
    simp only [portion,←mul_sum] at hh
    rw [mul_eq_left₀ (G.positive_dst x h a hp).ne'] at hh
    rw [hh,mul_one]

end RenewableSelfRevision.Entry.Graph
