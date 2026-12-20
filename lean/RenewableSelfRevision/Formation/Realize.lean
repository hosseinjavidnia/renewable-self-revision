import RenewableSelfRevision.Formation.Registered
open RenewableSelfRevision.Perron RenewableSelfRevision.Markov RenewableSelfRevision.Markov.Law RenewableSelfRevision.Reserve Finset Real Filter Topology
open scoped Classical
noncomputable section
namespace RenewableSelfRevision.Formation.Supply
variable {S A : Type*} [Fintype A] [Fintype S] [Nonempty S] (s : Supply) (P : Block S A)
  (o : S) (J : S → A → ℝ)
  {B reserve : ℝ} {fresh free : Bool} {test : ℝ → Prop}

omit [Fintype S] [Nonempty S] in
theorem mass_succ (F : List A → Prop) (n : ℕ) (i : S) :
    Upper.mass P.weight i F (n+1) =
      ∑ a, P.p i a * Upper.mass P.weight (P.dest i a) (fun w => F (a::w)) n := by
  have inj : Function.Injective (fun t : A × List A => t.1 :: t.2) := by
    rintro ⟨a,v⟩ ⟨b,w⟩ h
    simpa using h
  unfold Upper.mass
  rw [histories,sum_image inj.injOn,sum_product]
  simp only [mul_sum,Block.weight,mul_ite,mul_zero]

def subset (B : ℝ) (fresh : Bool) (test : ℝ → Prop) (i : S)
    (k z : ℝ) (w : List (Letter A)) :=
  funded (B-1) (k-1) ((s.law P).book (ordered ()) i w) ∧
  test (z+read ((s.law P).accumulated (s.driver P.eigen.law o J fresh) i w))

theorem enough (hr : reserve ∈ Set.Icc (0:ℝ) 1) (i : S) (k z : ℝ) (x : Letter A)
    (w : List (Letter A)) (h : s.subset P o J B fresh test i k z (x::w)) :
    reserve ≤ k - flag x.1 ∧ s.subset P o J B fresh test ((s.law P).dest i x)
      (min B (k-flag x.1+flag x.2.1)) (z+(event J fresh i x-s.rate P.eigen.law o J fresh)) w := by
  obtain ⟨h,hz⟩ := h
  simp only [book,ordered,List.cons_append,List.nil_append,funded] at h
  obtain ⟨h0,h1,h2,_,_,_,hh⟩ := h
  refine ⟨by linarith [hr.2],?_,?_⟩
  · have he : min (B-1) (k-1-flag x.1) = k-1-flag x.1 :=
      min_eq_right (by linarith [(flag_bound x.1).1])
    rw [he,sub_neg_eq_add,show k-1-flag x.1+flag x.2.1 = k-flag x.1+flag x.2.1-1 by ring,
      min_sub_sub_right] at hh
    exact hh
  rw [accumulated,map_add,← add_assoc] at hz
  exact hz

theorem realizes (hr : reserve ∈ Set.Icc (0:ℝ) 1) (n : ℕ) (i : S) (k z : ℝ) :
    Upper.mass (s.raw P).weight i (s.subset P o J B fresh test i k z) n ≤
      s.play P J B reserve (s.rate P.eigen.law o J fresh) fresh free test n i k z := by
  induction n generalizing i k z with
  | zero =>
    simp [Upper.mass,histories,Block.weight,subset,accumulated,play]
    split_ifs <;> first | exact le_rfl | exact zero_le_one | grind
  | succ n ih =>
    rw [mass_succ]
    apply le_trans _ (s.always_greedy P J _ _ _ _)
    refine sum_le_sum fun x _ => ?_
    by_cases h : reserve ≤ k - flag x.1
    · apply le_trans _ (s.keep_reference P J n i k z x h hr.1)
      apply mul_le_mul_of_nonneg_left _ ((s.raw P).nn i x)
      refine le_trans ?_ (ih _ _ _)
      refine sum_le_sum fun w _ => ?_
      split
      · rename_i he
        rw [if_pos (s.enough P o J hr i k z x w he).2]
        exact le_rfl
      split
      · exact (s.raw P).weight_nn _ _
      exact le_rfl
    have hh : ¬∃ w, s.subset P o J B fresh test i k z (x::w) :=
      fun ⟨w,hw⟩ => h (s.enough P o J hr i k z x w hw).1
    rw [Upper.mass, sum_eq_zero (fun w _ => if_neg (fun hw => hh ⟨w,hw⟩)),mul_zero]
    split
    · exact mul_nonneg (s.prob_nn P i _ x) (s.play_nn P J n _ _ _)
    exact le_rfl

end RenewableSelfRevision.Formation.Supply

namespace RenewableSelfRevision.Formation.Supply
variable {S A : Type*} [Fintype A] [Fintype S] [Nonempty S] (s : Supply) (P : Block S A)
  (J : S → A → ℝ)
  {B reserve r : ℝ} {fresh free : Bool} {test : ℝ → Prop}

theorem prime_one (hr : reserve ∈ Set.Icc (0:ℝ) 1) (n : ℕ) (i : S) (k z : ℝ) (hk : 1 ≤ k)
    (a : A) :
    (s.raw P).p i (false,true,a) *
      s.play P J B reserve r fresh free test n i (min B (k+1)) (z-r) ≤
    s.play P J B reserve r fresh free test (n+1) i k z := by
  apply le_trans _ (s.always_greedy P J _ _ _ _)
  let act := decide (1 ≤ k)
  let f := s.play P J B reserve r fresh free test n
  let term (x : Letter A) := if reserve ≤ k - flag (pays act x) then
    s.probability P i act x * f (state P i act x) (after B k act x) (z+mark J r fresh i act x)
    else 0
  have hn (x : Letter A) : 0 ≤ term x := by
    unfold term f
    split
    · exact mul_nonneg (s.prob_nn P i _ x) (s.play_nn P J n _ _ _)
    exact le_rfl
  apply le_trans _ (single_le_sum (f := term) (fun x _ => hn x) (mem_univ (false,true,a)))
  simp [term,act,hk,pays,flag,hr.2.trans hk,probability,missed,state,after,mark,event,f,sub_eq_add_neg]

/-- A fixed sequence of no-opportunity periods and arrivals only. The
potential label can be held fixed on this lower event. -/
theorem fill (hr : reserve ∈ Set.Icc (0:ℝ) 1) (hB : 1 ≤ B) (m n : ℕ) (i : S)
    (k z : ℝ) (hk : 1 ≤ k) (a : A) :
    (s.raw P).p i (false,true,a)^m *
      s.play P J B reserve r fresh free test n i (min B (k+m)) (z-m*r) ≤
    s.play P J B reserve r fresh free test (n+m) i (min B k) z := by
  induction m generalizing k z with
  | zero => simp
  | succ m ih =>
    rw [Nat.add_succ,pow_succ',mul_assoc]
    apply le_trans _ (s.prime_one P J hr (n+m) i (min B k) z (le_min hB hk) a)
    apply mul_le_mul_of_nonneg_left _ ((s.raw P).nn _ _)
    rw [Nat.cast_succ, show k + ((m:ℝ)+1) = k+1+m by ring,
      show z - ((m:ℝ)+1)*r = z-r-m*r by ring]
    have he : min B (min B k+1) = min B (k+1) := by
      rcases le_total k B with hl|hu
      · rw [min_eq_right hl]
      rw [min_eq_left hu, min_eq_left (by linarith : B ≤ B+1),
        min_eq_left (by linarith : B ≤ k+1)]
    rw [he]
    exact ih _ _ (by linarith)

end RenewableSelfRevision.Formation.Supply
