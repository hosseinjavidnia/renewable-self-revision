import RenewableSelfRevision.HistoricalFieldClosure.Heat

/-! Equilibrium is equivalent to the resolvent equation for the infinitesimal generator.
Eigenfunctions in the generator domain evolve by scalar exponentials. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldClosure.Heat
open MeasureTheory Filter Set Topology Real

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] (P : Heat K)

def Generator (f w : Profile K) :=
  HasDerivWithinAt (fun t => P.T t f) w (Ici 0) 0

theorem translate {f w : Profile K} (h : P.Generator f w) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt (fun t => P.T t f) (P.T s w) (Ici s) s := by
  have hh : HasDerivWithinAt (fun t => P.T t f) w (Ici 0) (s-s) := by
    rw [sub_self]
    exact h
  have he := hh.scomp (h:=fun t => t-s) s (((hasDerivAt_id' s).sub_const s).hasDerivWithinAt (s:=Ici s))
    (fun t ht => show (0:ℝ) ≤ t-s from sub_nonneg.mpr ht)
  rw [one_smul] at he
  have hc := (P.T s).hasFDerivAt.comp_hasDerivWithinAt s he
  refine hc.congr (fun t ht => ?_) ?_
  · simp only [Function.comp_apply]
    rw [P.comp s (t-s) hs (sub_nonneg.mpr ht),add_sub_cancel]
  · simp [P.zero]

theorem damp_translate (β : ℝ) {f w : Profile K} (h : P.Generator f w)
    {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt (fun t => P.damp β t f)
      (P.damp β s (w - β • f)) (Ici s) s := by
  have hh := ((((hasDerivAt_id' s).const_mul (-β)).exp).hasDerivWithinAt).smul (P.translate h hs)
  convert hh using 1
  simp only [damp,ContinuousLinearMap.smul_apply,map_sub,map_smul,
    mul_one,neg_mul,smul_smul]
  module

theorem resolvent (β : ℝ) (g f : Profile K) :
    P.Generator f (β • f - g) ↔ ∀ t ≥ 0, P.flow β g t f = f := by
  constructor
  · intro h t ht
    have he (s : ℝ) (hs : s ∈ Ico 0 t) :
        HasDerivWithinAt (fun u => P.flow β g u f) 0 (Ici s) s := by
      have hh := (P.damp_translate β h hs.1).add
        (P.forcing_deriv β g s).hasDerivWithinAt
      have e : β • f - g - β • f = -g := by abel
      rwa [e,map_neg,neg_add_cancel] at hh
    exact (constant_of_has_deriv_right_zero (P.flow_cont β g f).continuousOn
      he _ (right_mem_Icc.mpr ht)).trans (P.flow_zero β g f)
  intro h
  have hg := ((hasDerivAt_const (0:ℝ) f).sub (P.forcing_deriv β g 0)).hasDerivWithinAt
    (s:=Ici 0)
  rw [P.damp_zero,zero_sub] at hg
  have hd : HasDerivWithinAt (fun t => P.damp β t f) (-g) (Ici 0) 0 := by
    refine hg.congr (fun t ht => ?_) ?_
    · have hh := h t ht
      exact eq_sub_of_add_eq hh
    · simp
  have he := (((hasDerivAt_id' (0:ℝ)).const_mul β).exp.hasDerivWithinAt).smul hd
  have hh : (fun t => exp (β*t)) • (fun t => P.damp β t f) = fun t => P.T t f := by
    funext t
    simp [damp,smul_smul,← exp_add]
  rw [hh,mul_zero,exp_zero,one_smul,mul_one,P.damp_zero] at he
  change HasDerivWithinAt _ _ _ _
  convert he using 1
  module

theorem unique_resolvent (β : ℝ) (g : Profile K) (hb : 0 < β) :
    ∃! f, P.Generator f (β • f - g) := by
  simpa only [P.resolvent] using P.steady β g hb

theorem eigen {f : Profile K} {d : ℝ} (he : P.Generator f ((-d) • f)) {t : ℝ} (ht : 0 ≤ t) :
    P.T t f = exp (-d*t) • f := by
  have hh := (P.resolvent (-d) 0 f).mp (by simpa using he) t ht
  have e : exp (d*t) • P.T t f = f := by
    simpa [flow,damp] using hh
  calc
    _ = exp (-d*t) • (exp (d*t) • P.T t f) := by simp [smul_smul,← exp_add]
    _ = _ := by rw [e]

end RenewableSelfRevision.HistoricalFieldClosure.Heat
