import RenewableSelfRevision.TraceWalk.Gap

/-! Any touch without a positive uniform margin is null. The argument
uses equivalence under Gaussian translations in one common direction. -/
noncomputable section
namespace RenewableSelfRevision.TraceWalk
open scoped Classical
variable {ι : Type*} [Fintype ι] (v m : ι → ℝ) (G : Set (ι → ℝ)) (B : ℝ)
open Wiener MeasureTheory Function
variable {G} {x : ι → ℝ} {γ T : ℝ} (hg : Joint.Geometry G γ) (hT : 0 ≤ T)

def strict (G : Set (ι → ℝ)) (x : ι → ℝ) (T : ℝ) :=
  {w : C(Time T,ι → ℝ) | (0,w) ∈ inside G x T}

include hg in
theorem strict_open : IsOpen (strict G x T) :=
  (inside_open G x T hg.down).preimage (continuous_const.prodMk continuous_id)

def bad (G : Set (ι → ℝ)) (x : ι → ℝ) (hT : 0 ≤ T) :=
  {w : C(Time T,ι → ℝ) | w ⟨0,le_refl _,hT⟩ = 0} ∩
    (reflectedEvent T G x \ strict G x T)

include hg in
theorem bad_measurable : MeasurableSet (bad G x hT) :=
  (measurableSet_eq_fun (window_eval _) measurable_const).inter
    ((reflected_closed _ hg.compact.isClosed _).measurableSet.diff
      (strict_open hg).measurableSet)

def raised (T : ℝ) (r : ℝ) := translate T (fun _ : ι => r)

theorem raised_eval (r : ℝ) (w : C(Time T,ι → ℝ)) (t : Time T) (i : ι) :
    raised T r w t i = w t i + r * t.val := by
  simp [raised,translate,restrictPath,line,timePoint,mul_comm]

include hg in
theorem bad_disjoint (hx : 0 ≤ x) (hi : Room G x) :
    Pairwise (Disjoint on fun r => raised T r ⁻¹' bad G x hT) := by
  suffices hh : ∀ a b : ℝ, a < b → Disjoint (raised T a ⁻¹' bad G x hT)
      (raised T b ⁻¹' bad G x hT) by
    intro a b h
    exact h.lt_or_gt.elim (hh a b) (fun h => (hh b a h).symm)
  intro a b h
  apply Set.disjoint_left.mpr
  intro w ha hb
  exact ha.2.2 (gap hg (sub_pos.mpr h) (y:=raised T a w) (z:=raised T b w)
    (fun t i => by rw [raised_eval,raised_eval]; ring) hT ha.1 hx hi hb.2.1)

variable {κ : Type*} [Fintype κ] [DecidableEq κ] (L : (κ → ℝ) →L[ℝ] (ι → ℝ))

include hg in
theorem bad_null (hx : 0 ≤ x) (hi : Room G x)
    (hL : ∀ r : ℝ, ∃ g, drift L g = fun _ => r) :
    window L T (bad G x hT) = 0 := by
  let A (r : ℝ) := raised T r ⁻¹' bad G x hT
  have hA (r) : MeasurableSet (A r) :=
    (bad_measurable hg hT).preimage (translate_measurable _ _)
  have hc := Measure.countable_meas_pos_of_disjoint_iUnion (μ:=window L T) hA
    (bad_disjoint hg hT hx hi)
  obtain ⟨r,hr⟩ : ∃ r, window L T (A r) = 0 := by
    by_contra! h
    exact Set.not_countable_univ (α:=ℝ) (hc.mono fun r _ => bot_lt_iff_ne_bot.mpr (h r))
  obtain ⟨g,hg⟩ := hL (-r)
  have he := terminal_event L hT g (hA r)
  have hp : translate T (drift L g) ⁻¹' A r = bad G x hT := by
    rw [hg]
    ext w
    have hu : raised T r (raised T (-r) w) = w := by
      ext t i
      rw [raised_eval,raised_eval]
      ring
    exact Iff.of_eq (congrArg (· ∈ bad G x hT) hu)
  rw [hp,setIntegral_measure_zero _ hr] at he
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
    ((mul_eq_zero.mp he.symm).resolve_left (Real.exp_pos _).ne')

include hg hT in
theorem strict_ae (hx : 0 ≤ x) (hi : Room G x)
    (hL : ∀ r : ℝ, ∃ g, drift L g = fun _ => r) :
    ∀ᵐ w ∂window L T, w ∈ strict G x T ↔ w ∈ reflectedEvent T G x := by
  have hh : ∀ᵐ w ∂window L T, w ∉ bad G x hT := by
    rw [ae_iff]
    simpa using bad_null hg hT L hx hi hL
  filter_upwards [hh,window_start L hT] with w hw hw0
  exact ⟨inside_sub G x T hg.down,fun h => by_contra fun he => hw ⟨hw0,h,he⟩⟩



end RenewableSelfRevision.TraceWalk
