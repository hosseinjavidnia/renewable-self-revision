import RenewableSelfRevision.JointLearning.Reversal

noncomputable section
namespace RenewableSelfRevision.JointLearning
open Filter Topology Set Real Finset
open scoped Classical
open RenewableSelfRevision.Predictor
open scoped Matrix Matrix.Norms.Operator NNReal
variable {S : Type*} [Fintype S]
open RenewableSelfRevision.Response
open RenewableSelfRevision.Learning

def rates (r x : ℝ) (b : Bool) := if b then r+x else r-x

def slope (b : Bool) : ℝ := if b then 1 else -1

def reading (r h t C a x : ℝ) := 2*C*chance (rates r x) h a true t - 1

theorem affine (r h a x : ℝ) :
    race (rates r x) h a = race (rates r 0) h a + x • race slope 0 0 := by
  ext i j
  rcases i with _|i <;> rcases j with _|j
  all_goals try cases i
  all_goals try cases j
  all_goals simp [race,rates,slope] <;> ring

def effect (r h t C x a : ℝ) :=
  2*C*linearFlow (race (rates r x) h a) (race slope 0 0) t (some true) none

theorem sensitivity (r h t C x a : ℝ) :
    HasDerivAt (reading r h t C a) (effect r h t C x a) x := by
  have hh : HasDerivAt (fun y => race (rates r y) h a) (race slope 0 0) x := by
    rw [show (fun y => race (rates r y) h a) = _ from funext (affine r h a)]
    simpa using ((hasDerivAt_id' x).smul_const (race slope 0 0)).const_add (race (rates r 0) h a)
  have he := ((Matrix.entryLinearMap ℝ ℝ (some true) none).toContinuousLinearMap
    ).hasFDerivAt.comp_hasDerivAt x (rate_deriv hh t)
  exact (he.const_mul (2*C)).sub_const 1

theorem continuous_linearFlow (U : Matrix S S ℝ) (t : ℝ) :
    Continuous (fun Q => linearFlow Q U t) := by
  let f := fun Q => hybrid Q U Q t
  have hc : Continuous f.uncurry := by
    unfold Function.uncurry f hybrid flow
    fun_prop
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ:=MeasureTheory.volume) hc 0 t

theorem continuous_effect (r h t C x : ℝ) : Continuous (effect r h t C x) := by
  have hq : Continuous (fun a => race (rates r x) h a) := by
    refine continuous_matrix fun i j => ?_
    rcases i with _|i <;> rcases j with _|j
    all_goals simp only [race,Matrix.of_apply]
    all_goals try split
    all_goals fun_prop
  have hm := (continuous_linearFlow (race slope 0 0) t).comp hq
  exact continuous_const.mul (hm.matrix_elem (some true) none)

theorem validated {r h t C x : ℝ} (hh : 0 < h) (ht : 0 < t)
    (hc : 0 < C) (hx : x ∈ Set.Ioo (-r) r) :
    ∀ᶠ a in 𝓝 (0:ℝ), 0 < deriv (reading r h t C a) x := by
  obtain ⟨d,hd,he⟩ := protected_row (by linarith [hx.1] : 0 < r+x) hh.le ht hc
  have he' : HasDerivAt (reading r h t C 0) d x := by
    have hu := he.scomp x ((hasDerivAt_id' x).const_add r)
    rw [one_smul] at hu
    apply hu.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    have hz : ∀ b, 0 ≤ rates r y b := by
      intro b
      cases b <;> simp [rates] <;> linarith [hy.1,hy.2]
    simp [reading,fixed_chance hz hh,rates]
  rw [he'.unique (sensitivity r h t C x 0)] at hd
  filter_upwards [(continuous_effect r h t C x).continuousAt.eventually (lt_mem_nhds hd)] with a ha
  rwa [(sensitivity r h t C x a).deriv]

end RenewableSelfRevision.JointLearning


