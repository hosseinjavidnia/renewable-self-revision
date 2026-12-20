import RenewableSelfRevision.Perron.Scale
import RenewableSelfRevision.Perron.Blocks
import RenewableSelfRevision.Markov.Companions

/-! All carried surplus labels on a single, possibly periodic lifted chain. -/
set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Perron
open Filter Finset Real Markov Markov.Law Block Reserve
open scoped Topology Classical
variable {S A I : Type*} [Fintype A] (Q : Law S A) (L : I → S → A → List ℝ)

def paid (B : ℝ) (i : S) (x : I → ℝ) (w : List A) : Prop :=
  ∀ j, funded B (B-x j) (Q.book (L j) i w)

def update (i : S) (x : I → ℝ) (w : List A) := Q.balances L x i w

theorem paid_step (B : ℝ) : StepLaw Q (paid Q L B) (update Q L) := by
  intro i x v w
  simp only [paid,book_append,paid_join,sub_sub_cancel,forall_and,update,balances]

theorem paid_holds {K B : ℝ} (hK : 0 ≤ K) (hL : ∀ j, boundedLists (L j) K)
    (i : S) (x : I → ℝ) (hx : holds B x) (w : List A)
    (h : regenerate Q L K B i w) :
    paid Q L B i x w ∧ holds B (update Q L i x w) := by
  have hh (j : I) := reset Q (L j) hK (hL j) (hx j).1 (hx j).2 (i := i) (w := w)
    (fun hb => h ⟨j,hb⟩)
  exact ⟨fun j => (hh j).1,fun j => ⟨end_nonneg (hx j).1 _,(hh j).2⟩⟩

theorem paid_hit {B : ℝ} (n : ℕ) (i : S) (x : I → ℝ) (hx : 0 ≤ x) (j : I) :
    Q.probability n i (paid Q L B i x) ≤ 1 - hit Q (net (L j)) i B n := by
  rw [hit,← probability_compl]
  exact Q.probability_mono fun _ _ h => safe_no_hit Q (L j) (hx j) (h j)

variable [Fintype S] [Nonempty S] [Fintype I] (o : S)

omit [Nonempty S] in
theorem finite_lists :
    ∃ K : ℝ, 0 < K ∧ ∀ j, boundedLists (L j) K := by
  obtain ⟨K,hK,h⟩ := finite_bound (fun p : I × S × A =>
    ((L p.1 p.2.1 p.2.2).map (fun x => |x|)).sum)
  exact ⟨K,hK,fun j i a n =>
    (absolute_list_bound _ _).trans ((le_abs_self _).trans (h (j,i,a)))⟩

theorem uniform_lower {β : ℝ} (hb : 0 < β)
    (hm : ∀ j, Q.mean o (Q.row (net (L j))) < 0)
    (hz : ∀ j, ∃ t, β < t ∧ (shifted Q (net (L j)) t).eigen.root = 1) :
    ∀ᶠ B in atTop, ∀ (n : ℕ) i x, holds B x →
      exp (-1) * exp (-exp (-β*B)*n) ≤ Q.probability n i (paid Q L B i x) := by
  obtain ⟨K,hK,hL⟩ := finite_lists L
  filter_upwards [regeneration Q o L hb hL hm hz] with B hB
  refine lower_rate Q _ (update Q L) (fun _ x => holds B x) (paid_step Q L B)
    (long_pos β B) (exp_pos _).le ?_ ?_
  · rw [neg_mul,exp_neg,inv_mul_eq_div,one_le_div (exp_pos _)]
    exact Nat.le_ceil _
  · intro i x hx
    refine le_trans ?_ ((hB i).trans (Q.probability_mono
      fun w _ hw => paid_holds Q L hK.le hL i x hx w hw))
    rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 1])

theorem short_decay {δ c a : ℝ} (hd : 0 < δ) (hc : 0 < c) (ha : 0 < a) (t : ℝ) :
    ∀ᶠ B : ℝ in atTop, exp (-(t+δ)*B) * ⌈c*B⌉₊ ≤ a * exp (-t*B) := by
  have hh := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 δ hd).const_mul c
  have hu := hh.add (exp_decay hd 0)
  simp only [rpow_one,mul_zero,add_zero] at hu
  filter_upwards [hu.eventually (gt_mem_nhds ha),eventually_ge_atTop (0:ℝ)] with B hB hb
  have hcB := (Nat.ceil_lt_add_one (mul_nonneg hc.le hb)).le
  rw [show -(t+δ)*B = -t*B + -δ*B by ring,exp_add,mul_assoc,mul_comm a]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  exact (mul_le_mul_of_nonneg_left hcB (exp_pos _).le).trans (by linarith)

theorem uniform_upper {t δ : ℝ} (ht : 0 < t) (hd : 0 < δ) (j : I)
    (hm : Q.mean o (Q.row (net (L j))) < 0)
    (hz : (shifted Q (net (L j)) t).eigen.root = 1) :
    ∀ᶠ B in atTop, ∀ (n : ℕ) i x, 0 ≤ x →
      Q.probability n i (paid Q L B i x) ≤ exp 1 * exp (-exp (-(t+δ)*B)*n) := by
  obtain ⟨K,_,hL⟩ := finite_lists L
  let Y := net (L j)
  have hk (i : S) (a : A) : Y i a ≤ K := by
    simpa only [List.take_length] using (abs_le.mp (hL j i a (L j i a).length)).2
  let r := (shifted Q Y t).localMean Y o
  have hr : 0 < r := (normalized_derivative Y o Q hm ht hz).1
  let c := 2 / r
  have hc : 0 < c := by unfold c; positivity
  have hcr : 1/c < r := by
    rw [div_lt_iff₀ hc]
    unfold c
    rw [mul_div_cancel₀ _ hr.ne']
    norm_num
  obtain ⟨a,ha,hcross⟩ := crossing_lower Q Y o ht hz hk hc hcr
  have hs := short_decay hd hc ha t
  have hlim := (exp_decay ht 0).const_mul a
  simp only [add_zero,mul_zero] at hlim
  filter_upwards [hs,hcross,hlim.eventually (gt_mem_nhds zero_lt_one),
    eventually_gt_atTop (0:ℝ)] with B hB hb hu hpos
  intro n i x hx
  have hh : 0 < ⌈c*B⌉₊ := Nat.ceil_pos.mpr (mul_pos hc hpos)
  refine le_trans (upper_rate Q (paid Q L B) (update Q L) (fun _ x => 0 ≤ x)
    (paid_step Q L B) hh (exp_pos _).le hB ?_ ?_ n i x hx)
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hu.le) (exp_pos _).le)
  · exact fun i x hx w _ => Q.balances_nn L hx i w
  · intro i x hx
    refine (paid_hit Q L _ i x hx j).trans ?_
    have h := hb _ (Nat.le_ceil _) i
    unfold Y at *
    linarith [Real.add_one_le_exp (-(a*exp (-t*B)))]

end RenewableSelfRevision.Perron
