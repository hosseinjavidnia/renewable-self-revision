import RenewableSelfRevision.Kinetic.Registration
import Mathlib.Probability.Distributions.Poisson
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! A selected slot cylinder is measured by thinning the dominating
opportunity clock. Only the first label needs drawing to test this
cylinder. Its complement may include other successful physical paths. -/
noncomputable section
namespace RenewableSelfRevision.Kinetic.Relight
open Chamber Chamber.TestRun ProbabilityTheory Real
open scoped Classical ENNReal NNReal

abbrev Pick := Option (Label Bool Unit)
abbrev Draw := ℕ × Pick
structure Intensity where
  a : ℝ
  pos : 0 < a
  legal : ∀ (e : Bool) (x : Config cap) (v : Command),
    let f := hazard cap price mix (driver e) v x.val
    (∑ l, f l ≤ a) ∧ (∀ l, 0 ≤ chances a f l) ∧ ∑ l, chances a f l = 1

theorem finite_clock : Nonempty Intensity := by
  obtain ⟨a,ha,hu⟩ := dominates_all cap price mix driver
    (fun c => (legal_mix c).1) (fun _ => kinetic _ zero_le_one zero_le_one)
  exact ⟨⟨a,ha,hu⟩⟩

variable (R : Intensity) (e : Bool)

def label (s : Entry) : PMF Pick :=
  if h : Chamber.Bounded cap s.src then
    PMF.ofFintype (fun l => ENNReal.ofReal
      (chances R.a (hazard cap price mix (driver e) (issue s.e) s.src) l)) (by
        obtain ⟨_,hn,hs⟩ := R.legal e ⟨s.src,h⟩ (issue s.e)
        rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hn i),hs,ENNReal.ofReal_one])
  else PMF.pure none

def slot (t : ℝ≥0) (s : Entry) : PMF Draw :=
  (poissonPMF (⟨R.a,R.pos.le⟩ * t)).bind fun n =>
    (if n = 0 then PMF.pure none else label R e s).map (Prod.mk n)

theorem pair_mass (n : ℕ) (f : PMF Pick) (x : Pick) :
    f.map (Prod.mk n) (n,x) = f x := by
  rw [PMF.map_apply,tsum_eq_single x]
  · simp
  intro i hi
  simp [Ne.symm hi]

theorem one_tick (t : ℝ≥0) (x : Z) (c : Bool) (l : Label Bool Unit)
    (h : Enabled cap price ⟨x,c,.reaction l⟩) :
    slot R e t ⟨x,c,.reaction l⟩ (1,some l) =
      ENNReal.ofReal (rate mix (driver e) (issue (.reaction l)) c l * t * exp (-(R.a*t))) := by
  have ha := R.pos
  have hn := rate_nn mix (driver e) (issue (.reaction l)) c
    (fun i => (legal_mix i).1) (kinetic _ zero_le_one zero_le_one) l
  rw [slot,PMF.bind_apply,tsum_eq_single 1]
  · simp only [one_ne_zero,if_false,label,dif_pos h.initial,pair_mass,PMF.ofFintype_apply,chances,enabled_rate _ _ _ _ h]
    change ENNReal.ofReal (poissonPMFReal _ 1) * _ = _
    rw [← ENNReal.ofReal_mul poissonPMFReal_nonneg]
    congr 1
    simp only [poissonPMFReal,NNReal.coe_mul,NNReal.coe_mk,pow_one,Nat.factorial_one,Nat.cast_one,div_one]
    field_simp
  intro n hn
  simp [PMF.map_apply,Ne.symm hn]

theorem silence (t : ℝ≥0) (s : Entry) :
    slot R e t s (0,none) = ENNReal.ofReal (exp (-(R.a*t))) := by
  rw [slot,PMF.bind_apply,tsum_eq_single 0]
  · simp only [if_true,pair_mass,PMF.pure_apply_self,mul_one]
    change ENNReal.ofReal (poissonPMFReal _ 0) = _
    simp [poissonPMFReal]
  intro n hn
  simp [PMF.map_apply,Ne.symm hn]

def target (s : Entry) : Draw :=
  match s.e with
  | .instruction .. => (0,none)
  | .reaction l => (1,some l)

theorem attainable {s : Entry} (h : Enabled cap price s) (hr : positive e s)
    {t : ℝ≥0} (ht : 0 < t) : target s ∈ (slot R e t s).support := by
  rw [← PMF.apply_pos_iff]
  obtain ⟨x,c,u⟩ := s
  cases u with
  | instruction =>
    simp only [target,silence,ENNReal.ofReal_pos,exp_pos]
  | reaction l =>
    change 0 < rate mix (driver e) (issue (.reaction l)) c l at hr
    rw [target,one_tick _ _ _ _ _ _ h,ENNReal.ofReal_pos]
    exact mul_pos (mul_pos hr ht) (exp_pos _)

end RenewableSelfRevision.Kinetic.Relight
