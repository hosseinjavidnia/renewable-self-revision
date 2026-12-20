import RenewableSelfRevision.JointLearning.Perturb
import RenewableSelfRevision.Learning.Hazard
import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section
namespace RenewableSelfRevision.JointLearning
open Filter Topology Set Real Finset
open scoped Classical
open RenewableSelfRevision.Predictor
open scoped Matrix Matrix.Norms.Operator NNReal
variable {S : Type*} [Fintype S]
open RenewableSelfRevision.Response
open RenewableSelfRevision.Learning
variable {r : Bool → ℝ} {a h t k : ℝ}

/-- The two unresolved states remember which rate is high. Success is absorbing.
Failure by damage is the missing row mass. -/
def race (r : Bool → ℝ) (h a : ℝ) : Matrix (Option Bool) (Option Bool) ℝ :=
  Matrix.of fun i j => match i,j with
  | none,_ => 0
  | some b,none => r b
  | some b,some c => if b=c then -(r b+h+a) else a

theorem race_killed (hr : ∀ b, 0 ≤ r b) (hh : 0 ≤ h) (ha : 0 ≤ a) :
    Killed (race r h a) := by
  constructor
  · intro i j hij
    rcases i with _|i
    · exact le_rfl
    rcases j with _|j
    · exact hr i
    simpa [race,show i ≠ j from fun he => hij (congrArg _ he)] using ha
  intro i
  rcases i with _|i
  · simp [race]
  cases i <;> simp [race,Fintype.sum_option] <;> linarith

theorem cell (Q : Matrix S S ℝ) (i j : S) (t : ℝ) :
    HasDerivAt (fun s => flow Q s i j) ((Q * flow Q t) i j) t :=
  ((Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt t
    (backward Q t)

theorem absorbing (r : Bool → ℝ) (h a t : ℝ) :
    flow (race r h a) t none none = 1 := by
  have hh (s : ℝ) : HasDerivAt (fun u => flow (race r h a) u none none) 0 s := by
    simpa [Matrix.mul_apply,race] using cell (race r h a) none none s
  simpa [flow_zero] using is_const_of_deriv_eq_zero (fun s => (hh s).differentiableAt)
    (fun s => (hh s).deriv) t 0

def chance (r : Bool → ℝ) (h a : ℝ) (b : Bool) (t : ℝ) :=
  flow (race r h a) t (some b) none

theorem chance_zero (r : Bool → ℝ) (h a : ℝ) (b : Bool) :
    chance r h a b 0 = 0 := by simp [chance,flow_zero]

theorem chance_range (hr : ∀ b, 0 ≤ r b) (hh : 0 ≤ h) (ha : 0 ≤ a) (b : Bool) (ht : 0 ≤ t) :
    chance r h a b t ∈ Set.Icc 0 1 := by
  have hi := (race_killed hr hh ha).subkernel ht
  exact ⟨hi.nn _ _,(single_le_sum (f:=flow (race r h a) t (some b))
    (fun _ _ => hi.nn _ _) (mem_univ none)).trans (hi.rows _)⟩

theorem ode (r : Bool → ℝ) (h a : ℝ) (b : Bool) (t : ℝ) :
    HasDerivAt (chance r h a b)
      (r b - (r b+h) * chance r h a b t +
        a*(chance r h a (!b) t - chance r h a b t)) t := by
  have hu := cell (race r h a) (some b) none t
  rw [Matrix.mul_apply,Fintype.sum_option,Fintype.sum_bool,absorbing] at hu
  convert hu using 1
  cases b <;> simp [chance,race] <;> ring

theorem positive_forcing {f u : ℝ → ℝ} (h0 : 0 ≤ f 0)
    (hd : ∀ s, HasDerivAt f (u s-k*f s) s) (hu : ∀ s, 0 < s → 0 < u s)
    (ht : 0 < t) : 0 < f t := by
  let g := fun s => exp (k*s) * f s
  have hg (s : ℝ) : HasDerivAt g (exp (k*s) * u s) s := by
    convert (((hasDerivAt_id' s).const_mul k).exp.fun_mul (hd s)) using 1
    ring
  have hm : StrictMonoOn g (Set.Icc 0 t) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc ..)
      (fun s _ => (hg s).continuousAt.continuousWithinAt) ?_
    intro s hs
    rw [interior_Icc] at hs
    rw [(hg s).deriv]
    exact mul_pos (exp_pos _) (hu s hs.1)
  have he := hm (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le) ht
  have h1 : 0 ≤ g 0 := mul_nonneg (exp_pos _).le h0
  exact pos_of_mul_pos_right (h1.trans_lt he) (exp_pos _).le



theorem chance_lt (hr : ∀ b, 0 ≤ r b) (hh : 0 < h) (ha : 0 ≤ a)
    (b : Bool) (ht : 0 < t) : chance r h a b t < 1 := by
  apply sub_pos.mp
  apply positive_forcing (f:=fun s => 1-chance r h a b s)
    (k:=r b+h+a) (u:=fun s => h + a*(1-chance r h a (!b) s)) _ _ _ ht
  · simp [chance_zero]
  · intro s
    convert (ode r h a b s).const_sub 1 using 1
    ring
  exact fun s hs => add_pos_of_pos_of_nonneg hh (mul_nonneg ha
    (sub_nonneg.mpr (chance_range hr hh.le ha (!b) hs.le).2))

theorem advantage (hr : ∀ b, 0 ≤ r b) (hk : r false < r true) (hh : 0 < h)
    (ha : 0 ≤ a) (ht : 0 < t) :
    chance r h a false t < chance r h a true t := by
  apply sub_pos.mp
  apply positive_forcing (f:=fun s => chance r h a true s - chance r h a false s)
    (u:=fun s => (r true-r false)*(1-chance r h a false s))
    (k:=r true+h+2*a) _ _ _ ht
  · simp [chance_zero]
  · intro s
    convert (ode r h a true s).sub (ode r h a false s) using 1
    simp
    ring
  exact fun s hs => mul_pos (sub_pos.mpr hk) (sub_pos.mpr (chance_lt hr hh ha false hs))

theorem fixed_ode (hk : 0 ≤ k) (hh : 0 < h) (s : ℝ) :
    HasDerivAt (repair k h) (k-(k+h)*repair k h s) s := by
  have hp : 0 < k+h := by positivity
  have he : repair k h = fun x => k/(k+h)*(1-exp (-((k+h)*x))) :=
    funext fun _ => repair_eq k h _ hp
  rw [he]
  convert (((((hasDerivAt_id' s).const_mul (k+h)).neg).exp).const_sub 1).const_mul
    (k/(k+h)) using 1
  simp only [Pi.neg_apply]
  field_simp
  ring

theorem fixed_chance (hr : ∀ b, 0 ≤ r b) (hh : 0 < h) (b : Bool) (t : ℝ) :
    chance r h 0 b t = repair (r b) h t := by
  let f := fun s => exp ((r b+h)*s)*(chance r h 0 b s - repair (r b) h s)
  have he (s : ℝ) : HasDerivAt f 0 s := by
    convert (((hasDerivAt_id' s).const_mul (r b+h)).exp.fun_mul
      ((ode r h 0 b s).fun_sub (fixed_ode (hr b) hh s))) using 1
    ring
  have hh' := is_const_of_deriv_eq_zero (fun s => (he s).differentiableAt)
    (fun s => (he s).deriv) t 0
  have h0 : repair (r b) h 0 = 0 := by simp [repair]
  simpa [f,chance_zero,h0,sub_eq_zero] using hh'

theorem attenuation (hr : ∀ b, 0 ≤ r b) (hk : r false < r true) (hh : 0 < h)
    (ha : 0 < a) (ht : 0 < t) :
    repair (r false) h t < chance r h a false t ∧
    chance r h a false t < chance r h a true t ∧
    chance r h a true t < repair (r true) h t := by
  have hd (s : ℝ) (hs : 0 < s) : 0 < a*(chance r h a true s - chance r h a false s) :=
    mul_pos ha (sub_pos.mpr (advantage hr hk hh ha.le hs))
  refine ⟨sub_pos.mp ?_,advantage hr hk hh ha.le ht,sub_pos.mp ?_⟩
  · apply positive_forcing (f:=fun s => chance r h a false s - repair (r false) h s)
      (k:=r false+h) _ _ hd ht
    · simp [chance_zero,repair]
    intro s
    convert (ode r h a false s).sub (fixed_ode (hr false) hh s) using 1
    simp
    ring
  apply positive_forcing (f:=fun s => repair (r true) h s - chance r h a true s)
    (k:=r true+h) _ _ hd ht
  · simp [chance_zero,repair]
  intro s
  convert (fixed_ode (hr true) hh s).sub (ode r h a true s) using 1
  simp
  ring

theorem pair_mean (H L C w u : ℝ) :
    C*(w*H+(1-w)*L) - C*(u*L+(1-u)*H) = C*(w+u-1)*(H-L) := by ring

theorem matched_mean (H L C w : ℝ) :
    C*(w*H+(1-w)*L) - C*(w*L+(1-w)*H) = C*(2*w-1)*(H-L) := by
  rw [pair_mean,two_mul]

theorem strict_mean (hr : ∀ b, 0 ≤ r b) (hk : r false < r true) (hh : 0 < h)
    (ha : 0 < a) (ht : 0 < t) {C w u : ℝ} (hc : 0 < C)
    (hw : w ∈ Set.Icc 0 1) (hu : u ∈ Set.Icc 0 1) :
    |C*(w+u-1)*(chance r h a true t - chance r h a false t)| <
    C*(repair (r true) h t - repair (r false) h t) := by
  obtain ⟨hl,hm,hh'⟩ := attenuation hr hk hh ha ht
  have he : |w+u-1| ≤ 1 := abs_le.mpr ⟨by linarith [hw.1,hu.1],by linarith [hw.2,hu.2]⟩
  rw [abs_mul,abs_mul,abs_of_pos hc,abs_of_pos (sub_pos.mpr hm),mul_assoc]
  exact mul_lt_mul_of_pos_left ((mul_le_of_le_one_left (sub_pos.mpr hm).le he).trans_lt
    (by linarith)) hc


end RenewableSelfRevision.JointLearning

