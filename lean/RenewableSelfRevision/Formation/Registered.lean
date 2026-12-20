import RenewableSelfRevision.Formation.Campaign

open RenewableSelfRevision.Perron RenewableSelfRevision.Markov RenewableSelfRevision.Markov.Law RenewableSelfRevision.Reserve Finset Real Filter Topology
open scoped Classical
noncomputable section
namespace RenewableSelfRevision.Formation.Supply
variable {S A : Type*} [Fintype A] [Fintype S] [Nonempty S] (s : Supply) (P : Block S A)
  (o : S) (J : S → A → ℝ)
  {B reserve : ℝ} {fresh free : Bool} {test : ℝ → Prop}

def gap (B k : ℝ) (_ : Unit) := max 0 (B-k)

def menu (B : ℝ) (fresh : Bool) : Soft.Offered S (Letter A) ℝ ℝ :=
  fun i k x j l m c => ∃ a : Bool, 0 ≤ k ∧ k ≤ B ∧ flag (pays a x) ≤ k ∧
    j = state P i a x ∧ l = after B k a x ∧ m = mark J (s.rate P.eigen.law o J fresh) fresh i a x ∧
    c = missed a x

theorem flag_bound (x : Bool) : flag x ∈ Set.Icc (0:ℝ) 1 := by cases x <;> norm_num [flag]

omit [Fintype A] in
theorem after_bounds {k : ℝ} {x : Letter A} {a : Bool} (hk : k ≤ B)
    (h : flag (pays a x) ≤ k) :
    0 ≤ after B k a x ∧ after B k a x ≤ B := by
  have h0 := (flag_bound (pays a x)).1.trans h
  exact ⟨le_min (h0.trans hk) (add_nonneg (sub_nonneg.mpr h) (flag_bound _).1),min_le_left _ _⟩

theorem accepted (hB : 0 < B) (fresh : Bool) :
    Soft.Menu (s.law P) (s.menu P o J B fresh) (Service.box Unit) ((1+1/B)*B)
      (1+|s.rate P.eigen.law o J fresh|) (Soft.lines bill (s.driver P.eigen.law o J fresh))
      (fun i a => read (s.driver P.eigen.law o J fresh i a)) (gap B) := by
  refine ⟨by positivity, ?_, ?_, ?_, fun _ _ => le_max_left _ _, ?_⟩
  · rintro i k ⟨f,b,a⟩ _ _ _ ⟨act,_,_,_,rfl,rfl,rfl,hm⟩
    cases act <;> cases f <;> first | rfl | contradiction
  · rintro i k ⟨f,b,a⟩ _ _ _ ⟨act,_,hk,_,rfl,rfl,rfl,hm⟩
    constructor
    · cases act <;> cases f <;> first | rfl | contradiction
    intro l
    change gap B k l + (flag f - flag b) ≤ gap B _ l
    have hh : pays act (f,b,a) = f := by cases act <;> cases f <;> first | rfl | contradiction
    rw [gap,gap,max_eq_right (sub_nonneg.mpr hk),after,hh]
    exact le_max_of_le_right (by linarith [min_le_right B (k-flag f+flag b)])
  · rintro i k ⟨f,b,a⟩ _ _ _ ⟨act,_,hk,_,rfl,rfl,rfl,hm⟩
    cases act <;> cases f <;> try contradiction
    constructor
    · simp [mark,Real.norm_eq_abs]
    intro l
    rw [gap,gap,max_eq_right (sub_nonneg.mpr hk),after]
    apply le_max_of_le_right
    have he := min_le_right B (k - flag (pays false (true,b,a)) + flag b)
    linarith [(flag_bound b).2,(flag_bound (pays false (true,b,a))).1,
      abs_nonneg (s.rate P.eigen.law o J fresh)]
  · rintro i k x _ _ _ _ ⟨act,_,hk,h,rfl,rfl,rfl,rfl⟩
    have he := after_bounds hk h
    exact outer (by positivity) (fun _ => le_max_left _ _) (by
      rw [gap,max_eq_right (sub_nonneg.mpr he.2),add_mul,one_mul,div_mul_cancel₀ _ hB.ne']
      linarith [he.1])

end RenewableSelfRevision.Formation.Supply

namespace RenewableSelfRevision.Formation.Supply
variable {S A : Type*} [Fintype A] [Fintype S] [Nonempty S] (s : Supply) (P : Block S A)
  (o : S) (J : S → A → ℝ)
  {B reserve : ℝ} {fresh free : Bool} {test : ℝ → Prop}

abbrev reference (fresh : Bool) :=
  Joint.basePrice (s.raw P) (event J fresh) 0 (s.rate P.eigen.law o J fresh)
abbrev valueLog (fresh : Bool) := Joint.logVector (s.raw P) id (event J fresh) 0

theorem restore (fresh : Bool) (i : S) (x : Letter A) (act : Bool) :
    s.probability P i act x = (s.law P).p i x *
      Soft.restore (s.reference P o J fresh) (s.valueLog P J fresh) 0 s.pivot i
        (state P i act x) (mark J (s.rate P.eigen.law o J fresh) fresh i act x) (missed act x) := by
  by_cases hm : missed act x
  · rcases x with ⟨f,b,a⟩
    cases act <;> cases f <;> try contradiction
    rw [probability,if_pos hm, Soft.restore,Soft.discount,if_pos hm,reference,s.base]
    simp only [state,pays,Bool.false_and,Bool.false_eq_true,if_false,
      ContinuousLinearMap.zero_apply,sub_zero,add_sub_cancel_right,exp_log s.Rpos]
    change s.u*s.b*s.coin b*P.eigen.q i a =
      s.d*s.coin b*P.eigen.q i a*(s.pivot*s.R)
    have h0 := s.Rpos
    have h1 := s.vpos
    rw [pivot,d,c]
    field_simp
  have he : state P i act x = (s.law P).dest i x := by
    rcases x with ⟨f,b,a⟩
    cases act <;> cases f <;> first | rfl | contradiction
  rw [probability,if_neg hm,Soft.restore,Soft.discount,if_neg hm,one_mul,he]
  have h := Joint.single_edge _ _ _ _ _ _ _ _ (s.lift P o J fresh) i x
  simp only [id_eq,ContinuousLinearMap.zero_apply,sub_zero] at h ⊢
  exact h.trans (mul_comm _ _)

theorem legal (hr : 0 ≤ reserve) (n : ℕ) (i : S) (k z : ℝ) (hk : k ∈ Set.Icc (0:ℝ) B) :
    Soft.physical (s.law P) (s.menu P o J B fresh)
      (s.reference P o J fresh) (s.valueLog P J fresh) 0 s.pivot test n i k z
      (s.play P J B reserve (s.rate P.eigen.law o J fresh) fresh free test n i k z) := by
  induction n generalizing i k z with
  | zero => rw [Soft.physical,play]
  | succ n ih =>
    rw [Soft.physical,play]
    intro y hy he
    have aux (act : Bool) :
        s.continuation P J B reserve (s.rate P.eigen.law o J fresh) fresh
          (s.play P J B reserve (s.rate P.eigen.law o J fresh) fresh free test n)
          i k z act ≤ ∑ x, (s.law P).p i x*y x := by
      refine sum_le_sum fun x _ => ?_
      split
      · rename_i h
        have h1 := sub_nonneg.mp (hr.trans h)
        have h2 := after_bounds hk.2 h1
        rw [s.restore P o J fresh,mul_assoc]
        apply mul_le_mul_of_nonneg_left _ ((s.law P).nn _ _)
        exact he x _ _ _ _ _ ⟨act,hk.1,hk.2,h1,rfl,rfl,rfl,rfl⟩ (ih _ _ _ h2)
      exact mul_nonneg ((s.law P).nn _ _) (hy _)
    split
    · exact max_le (aux _) (aux _)
    exact aux _

theorem fits (i : S) (hr : 0 ≤ reserve) (fresh free : Bool) (size : ℝ → ℝ) :
    Soft.admissible_mass (s.law P) (s.driver P.eigen.law o J fresh) bill read
      (s.reference P o J fresh) (s.valueLog P J fresh) 0 s.pivot (Service.box Unit) (fun B => 1/B)
      (1+|s.rate P.eigen.law o J fresh|) ℝ (Soft.symmetric size)
      (s.observed P o J i reserve fresh free size) := by
  filter_upwards [eventually_ge_atTop (1:ℝ)] with B hB
  intro ε _ n d _ h
  exact h _ _ (s.accepted P o J (one_pos.trans_le hB) fresh) i 1 _
    (s.legal P o J hr n i 1 0 ⟨zero_le_one,hB⟩)

end RenewableSelfRevision.Formation.Supply
