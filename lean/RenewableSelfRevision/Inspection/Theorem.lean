import RenewableSelfRevision.Inspection.Finite

/-! Initial sign, observations and validated cache are on the same product
space as the stable bank, all rejections and the final productive trial.
An additional missed window can be arbitrary on this space. -/
noncomputable section
namespace RenewableSelfRevision.Recovery.Tape.Desk
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation
open scoped RealInnerProductSpace Classical ENNReal
open MeasureTheory ProbabilityTheory RenewableSelfRevision.Predictor
open Guard Outcome

variable {i : Plant} {ε α τ : ℝ} {n : ℕ} (d : Desk i n ε α τ) (b : Bool)


namespace Frames
variable {d} {Z : Type*} [MeasurableSpace Z] (F : Frames d Z)

def site (s : Bool) (k : ℕ) (z : Z) :=
  if h : z ∈ F.qualified k then d.login s (F.data h).choose_spec.2.2.1
  else d.login s (d.exists_login s).choose_spec.choose

theorem approved (s : Bool) {k : ℕ} {z : Z} (hz : z ∈ F.qualified k) :
    ∃ j < k, F.matched j z = true ∧
      (∀ l < j, F.matched l z = false ∧ ¬accepts (d.train false (F.trial l z))) ∧
      ∃ h : F.trial j z ∈ Initial.clearedRoute i d, F.site s k z = d.login s h := by
  obtain ⟨hl,hm,hw,hf⟩ := (F.data hz).choose_spec
  exact ⟨_,hl,hm,hf,hw,by rw [site,dif_pos hz]⟩

def launchLaw (s : Bool) (k : ℕ) (outage : Set Z) :=
  (F.ν.restrict (F.qualified k \ outage)).map (F.site s k)

theorem load [Countable Z] [MeasurableSingletonClass Z] (s : Bool) {k : ℕ}
    (hf : F.Fresh k) (hk : (0.51:ℝ)^k < 0.001)
    (outage : Set Z) (hs : 0.998 ≤ F.ν.real F.start) (hl : F.ν.real outage ≤ 0.001) :
    ENNReal.ofReal 0.995 < F.launchLaw s k outage univ ∧ F.launchLaw s k outage univ ≤ 1 := by
  rw [launchLaw,Measure.map_apply (measurable_of_countable _) MeasurableSet.univ,
    preimage_univ,Measure.restrict_apply MeasurableSet.univ,univ_inter]
  have hh := F.launch hf hk _ outage hs hl (Subset.refl _)
  exact ⟨((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hh).trans_le
    ENNReal.ofReal_toReal_le,prob_le_one⟩

open Design
variable {H M : ℕ} {η u : ℝ} (c : Calendar H M η ε τ u)
  (f : Initial.Fixture c.study) (d : Desk i c.tests c.e c.level τ)
  (l : ℕ)

abbrev Scheduled := Trials d (f.bank i l) c.repeats
def appointed := experiment d (f.bank i l) (f.credit i l) c.repeats

theorem commissioned_word (hs : 1-5*c.level ≤ (f.bank i l).prob.real (f.credit i l))
    (outage : Set (Scheduled c f d l))
    (hl : (appointed c f d l).ν.real outage ≤ 0.001)
    (R : d.Cache → Bool → d.Ω → Path c.tests) (D : ℝ) (s : Bool) (w : List Bool) :
    let F := appointed c f d l
    let ν := F.launchLaw s c.repeats outage
    ENNReal.ofReal 0.995 < ν univ ∧ ν univ ≤ 1 ∧
    ENNReal.ofReal (0.995 * i.strong^w.length) ≤
      Renewal.advance (w.map (d.firstKernel R D)) ν univ ∧
    (∀ z ∈ F.qualified c.repeats \ outage, ∃ j < c.repeats,
      F.matched j z = true ∧
      (∀ m < j, F.matched m z = false ∧ ¬accepts (d.train false (F.trial m z))) ∧
      ∃ h : F.trial j z ∈ Initial.clearedRoute i d, F.site s c.repeats z = d.login s h) := by
  intro F ν
  have he : 0.998 ≤ F.ν.real F.start := by
    dsimp only [F,appointed]
    rw [experiment_start]
    linarith [d.share.2,d.small.2]
  obtain ⟨ha,hb⟩ := F.load s (independent _ _ _ _) c.retry outage he hl
  refine ⟨ha,hb,?_,fun z hz => F.approved s hz.1⟩
  have hi := (i.bounds.1.trans i.bounds.2.1).le
  rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_pow hi]
  exact (mul_le_mul' ha.le le_rfl).trans (d.first_word R D ν w)

end Frames







end RenewableSelfRevision.Recovery.Tape.Desk
