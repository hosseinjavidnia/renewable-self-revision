import RenewableSelfRevision.HistoricalFieldRegular.Gate
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldRegular
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open HistoricalFieldForward HistoricalFieldAudit
open scoped NNReal
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem Fast.sum {J : Type*} (s : Finset J) (f : J → Form ℝ ι) (h : ∀ j, Fast (f j)) :
    Fast (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨continuous_const,1,one_pos,0,le_rfl,fun _ => by simp⟩
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (h j).add ih

theorem spatial {q h : Form ℝ ι} (h0 : Fast q) (hq : ∀ i, Smooth Fast i q)
    (hh : Fast h) (m : ι → Mode) (c : ι → ℝ) :
    ∃ R, PDE.Regular (fun t y => q (t,y)) R ∧
      ∀ s, ∃ d u v, PDE.Jet m c (fun y => q (s,y)) (fun y => h (s,y)) d u v ∧
        R s = PDE.op m d v (fun y => h (s,y)) := by
  choose u v hdu hdv hu hv using (fun i => (hq i).2)
  let A (i : ι) (z : ℝ × (ι → ℝ)) := (m i).a*z.2 i+c i
  have ha (i) : Slow (A i) := ((const _).mul (var i)).add (const _)
  have da (i) : D i (A i) (fun _ => (m i).a) := fun x y s => by
    simpa [A] using (((D.variable (X:=ℝ) i) x y s).const_mul (m i).a).add_const (c i)
  let d (i : ι) := u i*A i+q*(fun _ => (m i).a)
  have hd (i) : Fast (d i) := ((hu i).mul (ha i)).add (h0.mul (const _))
  let Z := h + ∑ j, (d j + v j * (fun _ => (m j).σ^2/2))
  have hz : Fast Z := hh.add (Fast.sum _ _ (fun j => (hd j).add ((hv j).mul (const _))))
  obtain ⟨K,hK⟩ := hz.unif
  refine ⟨fun t y => Z (t,y),
    ⟨fun t => h0.cont.comp (continuous_const.prodMk continuous_id),
    h0.section_int,hz.cont,⟨K,fun t y => hK (t,y)⟩,hz.envelope⟩,fun s => ?_⟩
  refine ⟨fun j y => d j (s,y),fun j y => u j (s,y),fun j y => v j (s,y),
    ⟨hh.section_int s,fun j => ?_,fun j => h0.partial (hu j) (hdu j) s,
      fun j => (hu j).partial (hv j) (hdv j) s⟩,?_⟩
  · have hh' := (h0.mul (ha j)).partial (hd j) ((hdu j).mul (da j)) s
    have e : PDE.flux m c (fun y => q (s,y)) j = fun y => (q*A j) (s,y) :=
      funext fun _ => mul_comm _ _
    rw [e]
    exact hh'
  · funext y
    simp [Z,PDE.op,PDE.divergence,Finset.sum_apply,mul_comm]

end RenewableSelfRevision.HistoricalFieldRegular
