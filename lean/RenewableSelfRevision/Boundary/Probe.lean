import RenewableSelfRevision.Boundary.Races
import RenewableSelfRevision.Boundary.Onset
import RenewableSelfRevision.Boundary.Selector

noncomputable section
namespace RenewableSelfRevision.Boundary
open MeasureTheory Set Real Finset

namespace Mass
variable {X : Type*} [Fintype X] (P Q R : Mass X)
    {d : ℝ} (hd : d ∈ Icc (0:ℝ) 1)

def suppress (hd : d ∈ Icc (0:ℝ) 1) : Mass X where
  p i := (1-d)*R.p i + d*P.p i
  nn i := add_nonneg (mul_nonneg (sub_nonneg.mpr hd.2) (R.nn i)) (mul_nonneg hd.1 (P.nn i))
  total := by rw [sum_add_distrib,←mul_sum,←mul_sum,P.total,R.total]; ring

theorem suppressed :
    (P.suppress R hd).tv (Q.suppress R hd) = d * P.tv Q ∧
    (P.suppress R hd).tv (Q.suppress R hd) ≤ d := by
  have he : (P.suppress R hd).tv (Q.suppress R hd) = d * P.tv Q := by
    rw [half_distance,half_distance,mul_div_assoc',mul_sum]
    congr 1
    apply sum_congr rfl
    intro i _
    simp only [suppress,add_sub_add_left_eq_sub,←mul_sub,abs_mul,abs_of_nonneg hd.1]
  refine ⟨he,he.le.trans (mul_le_of_le_one_right hd.1 ?_)⟩
  rw [P.overlap]
  exact sub_le_self _ (sum_nonneg fun i _ => le_min (P.nn i) (Q.nn i))

theorem uninformative (f : Rule X) : P.accuracy P f = 1/2 := by
  simp [identity,diff]

end Mass

namespace Contact
variable {d H L s : ℝ} (hd : d ∈ Icc (0:ℝ) 1)

/-- The contact is visible on each sign with the same probability.
The blank report carries no timing side channel. -/
def law (h : d ∈ Icc (0:ℝ) 1) (e : Bool) : Mass (Option Bool) where
  p y := if y = some e then d else if y = none then 1-d else 0
  nn y := by
    split
    · exact h.1
    split
    · exact sub_nonneg.mpr h.2
    exact le_rfl
  total := by cases e <;> simp [Fintype.sum_option]

def choose : Rule (Option Bool) where
  positive y := match y with | none => 1/2 | some true => 1 | some false => 0
  valid y := by rcases y with _|(_|_) <;> norm_num

theorem split : (law hd true).tv (law hd false) = d := by
  rw [Mass.half_distance]
  simp [law,Fintype.sum_option,abs_of_nonneg hd.1]

theorem follows : (law hd true).diff (law hd false) choose = d := by
  simp [Mass.diff,law,choose,Fintype.sum_option]

theorem attains (s H L : ℝ) :
    s*(law hd true).reward (law hd false) H L choose = probe s d ((H+L)/2) H := by
  rw [Mass.formula,follows]
  unfold probe payoff
  ring

theorem maximal (hh : L < H) (hs : 0 ≤ s) (f : Rule (Option Bool)) :
    s*(law hd true).reward (law hd false) H L f ≤ probe s d ((H+L)/2) H := by
  rw [← attains hd,Mass.formula,Mass.formula,follows]
  exact mul_le_mul_of_nonneg_left ((payoff_mono hh).monotone (((law hd true).diff_le (law hd false) f).trans_eq (split hd))) hs

/-- Probe only on blanks. The revealing report is exactly the no-probe
stratum. Its conditional success can exceed every no-probe policy. -/
def skip (d : ℝ) (hd : d ∈ Icc (0:ℝ) 1) :=
  ((law hd true).p (some true) + (law hd false).p (some false))/2

def done (d : ℝ) (hd : d ∈ Icc (0:ℝ) 1) :=
  ((law hd true).p (some true)*choose.positive (some true) +
    (law hd false).p (some false)*(1-choose.positive (some false)))/2

theorem selection (hp : 0 < d) (hu : d < 1) (f : Rule (Option Bool)) :
    (law hd true).accuracy (law hd false) f < done d hd / skip d hd := by
  have he : done d hd = skip d hd := by simp [done,skip,choose]
  have hs : skip d hd = d := by simp [skip,law]
  rw [he,hs,div_self hp.ne',Mass.identity]
  linarith [((law hd true).diff_le (law hd false) f).trans_eq (split hd)]

/-- Event values from the actual independent contact and failure clocks.
The branch with no report uses the same fair decision for both signs. -/
theorem timing {k r t : ℝ} (hk : 0 ≤ k) (hr : 0 ≤ r) (ht : 0 ≤ t) (H L : ℝ) :
    let μ := (Clock.timer k).prod (Clock.timer r)
    let Q := Clock.quiet k t
    let S := Clock.quiet r t
    μ.real (Q ×ˢ S)*((H+L)/2) + μ.real (Qᶜ ×ˢ S)*H = Exposure.V H L k r t := by
  rw [←Exposure.revealing]
  dsimp only
  rw [Clock.padded _ hr ht,Clock.padded _ hr ht,
    measureReal_compl (Clock.quiet_measurable _ _),measureReal_univ_eq_one]
  rw [measureReal_def,Clock.one hk ht,ENNReal.toReal_ofReal (exp_pos _).le]
  unfold probe
  ring

end Contact
end RenewableSelfRevision.Boundary
