import RenewableSelfRevision.Entry.Graph

/-! A conserved flow permits zero components. The transition probability
at a row of zero mass is taken to be zero. -/
set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Entry.Graph
open Filter Finset Real Markov
open scoped Topology Classical
variable {S E : Type*} [Fintype E] (G : Graph S E) (x : E → ℝ)

def out (i : S) := ∑ e, if G.src e = i then x e else 0
def incoming (i : S) := ∑ e, if G.dst e = i then x e else 0

def Simplex (x : E → ℝ) := (∀ e, 0 ≤ x e) ∧ ∑ e, x e = 1

structure Flow : Prop where
  simplex : Simplex x
  balanced : ∀ i, G.incoming x i = G.out x i

def prob (e : E) := x e / G.out x (G.src e)
def score (e : E) := log (G.p e) - log (G.prob x e)
def objective := ∑ e, x e * G.score x e

theorem out_nn (h : ∀ e, 0 ≤ x e) (i : S) : 0 ≤ G.out x i :=
  sum_nonneg fun e _ => by split <;> simp [h]

theorem le_out (h : ∀ e, 0 ≤ x e) (e : E) : x e ≤ G.out x (G.src e) := by
  refine le_trans ?_ (single_le_sum (f := fun a => if G.src a = G.src e then x a else 0)
    (fun a _ => by dsimp; split <;> simp [h]) (mem_univ e))
  simp

theorem prob_nn (h : ∀ e, 0 ≤ x e) (e : E) : 0 ≤ G.prob x e :=
  div_nonneg (h e) (G.out_nn x h _)

theorem prob_pos (h : ∀ e, 0 ≤ x e) (e : E) : 0 < G.prob x e ↔ 0 < x e :=
  ⟨fun hp => (h e).lt_of_ne (by intro hz; simp [prob,← hz] at hp),
    fun he => div_pos he (he.trans_le (G.le_out x h e))⟩

theorem reconstruct (h : ∀ e, 0 ≤ x e) (e : E) :
    G.out x (G.src e) * G.prob x e = x e := by
  rcases (h e).eq_or_lt with hz|hh
  · rw [prob,←hz,zero_div,mul_zero]
  · exact mul_div_cancel₀ _ (hh.trans_le (G.le_out x h e)).ne'

theorem substochastic (i : S) : G.out (G.prob x) i ≤ 1 := by
  have he : G.out (G.prob x) i = G.out x i / G.out x i := by
    conv_rhs => lhs; unfold out
    rw [sum_div]
    refine sum_congr rfl fun e _ => ?_
    by_cases h : G.src e = i <;> simp [prob,h]
  rw [he]
  by_cases hz : G.out x i = 0
  · simp [hz]
  · rw [div_self hz]

theorem score_eq (h : ∀ e, 0 ≤ x e) (e : E) (he : 0 < x e) :
    G.score x e = log (G.p e * G.out x (G.src e) / x e) := by
  have hp := G.pos e
  have hu := he.trans_le (G.le_out x h e)
  rw [score,prob,log_div he.ne' hu.ne',log_div (mul_pos hp hu).ne' he.ne',
    log_mul hp.ne' hu.ne']
  ring

theorem out_continuous (i : S) : Continuous (fun z => G.out z i) := by
  apply continuous_finset_sum
  intro e _
  by_cases h : G.src e = i <;> simp [h,continuous_apply,continuous_const]

variable [Fintype S]

theorem collect (s : E → S) (f : S → ℝ) :
    ∑ i, (∑ e, if s e = i then x e else 0) * f i = ∑ e, x e * f (s e) := by
  simp_rw [sum_mul]
  rw [sum_comm]
  simp [ite_mul]

theorem out_total (h : Simplex x) : ∑ i, G.out x i = 1 := by
  simpa only [out,mul_one,h.2] using collect x G.src (fun _ => 1)

theorem conservation (h : G.Flow x) (f : S → ℝ) :
    ∑ e, x e * f (G.dst e) = ∑ e, x e * f (G.src e) := by
  rw [← collect x G.dst f,← collect x G.src f]
  exact sum_congr rfl fun i _ => congrArg (· * f i) (h.balanced i)

theorem return_edge (h : G.Flow x) (e : E) (he : 0 < x e) :
    G.reaches (G.dst e) (G.src e) := by
  let f := fun i => if G.reaches (G.dst e) i then (1:ℝ) else 0
  by_contra hn
  have hh : ∑ a, x a * f (G.src a) < ∑ a, x a * f (G.dst a) := by
    apply sum_lt_sum
    · intro a _
      apply mul_le_mul_of_nonneg_left _ (h.simplex.1 a)
      by_cases ha : G.reaches (G.dst e) (G.src a)
      · simp [f,ha,ha.trans (reaches.step G a)]
      · simp [f,ha]; split <;> simp
    · exact ⟨e,mem_univ _,by simp [f,hn,reaches.refl G,he]⟩
  exact hh.ne (G.conservation x h f).symm

theorem objective_eq (hx : ∀ a, 0 ≤ x a) :
    G.objective x = (∑ e, x e * log (G.p e)) + (∑ i, G.out x i * log (G.out x i)) -
      ∑ e, x e * log (x e) := by
  rw [show (∑ i, G.out x i * log (G.out x i)) =
    ∑ e, x e * log (G.out x (G.src e)) from collect x G.src (fun i => log (G.out x i)),
    ←sum_add_distrib,←sum_sub_distrib]
  refine sum_congr rfl fun e _ => ?_
  by_cases h : x e = 0
  · simp [h]
  have hz := ((lt_of_le_of_ne (hx e) (Ne.symm h)).trans_le (G.le_out x hx e)).ne'
  rw [score,prob,log_div h hz]
  ring

def entropy :=
  (∑ e, x e * log (G.p e)) + (∑ i, G.out x i * log (G.out x i)) -
      ∑ e, x e * log (x e)

theorem entropy_continuous : Continuous (fun z => G.entropy z) := by
  apply Continuous.sub
  · apply Continuous.add
    · exact continuous_finset_sum _ (fun e _ => (continuous_apply e).mul continuous_const)
    · exact continuous_finset_sum _ (fun i _ => (G.out_continuous i).mul_log)
  · exact continuous_finset_sum _ (fun e _ => (continuous_apply e).mul_log)

end RenewableSelfRevision.Entry.Graph
