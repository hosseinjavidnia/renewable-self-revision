import RenewableSelfRevision.HistoricalFieldRegular.Schedule
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldRegular
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open HistoricalFieldForward HistoricalFieldAudit
open scoped NNReal
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open HistoricalFieldClosure HistoricalFieldForward.Reaction
variable {I X : Type*} [TopologicalSpace I] [MeasurableSpace I] [BorelSpace I]
    [DiscreteTopology I] [Fintype I] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X]
variable (C : Channels I) (G : Gate (X × (ι → ℝ))) (b : Background X)
    (m : ι → Mode) (c : I → ι → ℝ)
variable [T2Space X] [TopologicalSpace.PseudoMetrizableSpace X] (x : State I X ι)
    (j : I) (ρ : ℝ → I → PDE.Data ι)

omit [DecidableEq ι] [T2Space X] [TopologicalSpace.PseudoMetrizableSpace X] in
theorem exchange_fast
    (hf : ∀ i, i = j ∨ C.go i = j ∨ C.loss i = j → Fast (fun z => ρ z.1 i z.2)) :
    Fast (fun z : ℝ × (ι → ℝ) => exchange C G b x (t:=z.1) (ρ z.1) j z.2) := by
  let w (i : I) (z : ℝ × (ι → ℝ)) := flow C G {j} (i,b.step z.1 x.2.1,z.2)
  let r (i : I) (z : ℝ × (ι → ℝ)) := ρ z.1 i z.2 * w i z
  have he : (fun z : ℝ × (ι → ℝ) => exchange C G b x (t:=z.1) (ρ z.1) j z.2) = ∑ i, r i := by
    funext z; simp [Finset.sum_apply,r,exchange,w]
  rw [he]
  refine Fast.sum _ _ fun i => ?_
  by_cases hi : i = j ∨ C.go i = j ∨ C.loss i = j
  · have hs : Slow (w i) := by
      refine bounded (B:=(C.marks G).B) ?_ (fun z => ?_)
      · exact (flow_cont C G {j}).comp (continuous_const.prodMk
          ((b.joint.comp (continuous_fst.prodMk continuous_const)).prodMk continuous_snd))
      simpa only [Complex.norm_real,Real.norm_eq_abs] using
        (flow_bound C G {j} (i,b.step z.1 x.2.1,z.2))
    exact (hf i hi).mul hs
  push Not at hi
  have hz : r i = 0 := by
    funext z; simp [r,w,flow,flag,hi.1,hi.2.1,hi.2.2]
  rw [hz]
  exact ⟨continuous_const,1,one_pos,0,le_rfl,fun _ => by simp⟩

theorem precursor {a d : ℝ} (ha : 0 < a)
    (hρ : ∀ s ∈ Icc a d, ∀ i, ∀ᵐ z, ρ s i z = (q C G b m c x i s z).toReal)
    (hi : ∀ s ∈ Icc a d, ∀ i, Integrable (ρ s i))
    (hf : ∀ i, i = j ∨ C.go i = j ∨ C.loss i = j → Fast (fun z => ρ z.1 i z.2))
    (hs : ∀ k, Smooth Fast k (fun z => ρ z.1 j z.2)) :
    ∃ R, PDE.Regular (fun s => ρ s j) R ∧
      (∀ s, ∃ D U DD, PDE.Jet m (c j) (ρ s j)
        (exchange C G b x (t:=s) (ρ s) j) D U DD ∧
          R s = PDE.op m D DD (exchange C G b x (t:=s) (ρ s) j)) ∧
      ∀ u ∈ Ioo a d, ∀ y, HasDerivAt (fun s => ρ s j y) (R u y) u := by
  obtain ⟨R,hr,hj⟩ := spatial (hf j (.inl rfl)) hs
    (exchange_fast C G b x j ρ hf) m (c j)
  exact ⟨R,hr,hj,fun _ hu y =>
    classical_law C G b m c x j ha hu y hρ hi hr (fun s _ => hj s)⟩
end RenewableSelfRevision.HistoricalFieldRegular
