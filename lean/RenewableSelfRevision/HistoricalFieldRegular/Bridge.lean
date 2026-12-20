import RenewableSelfRevision.HistoricalFieldRegular.Smooth
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldRegular
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open HistoricalFieldForward HistoricalFieldAudit
open scoped NNReal
variable {ι : Type*} [Fintype ι]

variable {X : Type*} [TopologicalSpace X] {f g : Form X ι}

variable {b v : X → ι → ℝ} {M l U : ℝ} (hb : Continuous b) (hv : Continuous v)
    (hB : ∀ x j, |b x j| ≤ M) (hl : 0 < l) (hu : 0 < U)
    (hr : ∀ x j, v x j ∈ Icc l U)

variable [DecidableEq ι]
include hb hv hB hl hu hr in
theorem gaussian_second (i : ι) : Smooth Fast i (N b v) := by
  have hn := gaussian hb hv hB hl hu hr
  have hp (x j) := hl.trans_le (hr x j).1
  have hd := normalD b v hp i
  have hi : Bdd (fun z : X × (ι → ℝ) => (v z.1 i)⁻¹) :=
    ⟨Continuous.inv₀ (by fun_prop) (fun z => (hp _ i).ne'),l⁻¹,
      fun z => by rw [abs_of_pos (inv_pos.mpr (hp _ _))];exact inv_anti₀ hl (hr z.1 i).1⟩
  have hc : Slow (fun z : X × (ι → ℝ) => b z.1 i) := bounded (by fun_prop) (fun z => hB _ i)
  have he : Slow (score b v i) := by
    have e := (hc.add ((const (-1)).mul (var i))).mul hi.slow
    simpa only [Pi.mul_def,Pi.add_def,neg_one_mul,← sub_eq_add_neg,score] using e
  have hh : Slow (fun p : X × (ι → ℝ) => - (v p.1 i)⁻¹) := by
    simpa only [Pi.mul_def,neg_one_mul] using (const (-1)).mul hi.slow
  exact ⟨hn,_,_,hd,hd.mul (scoreD b v i),hn.mul he,
    ((hn.mul he).mul he).add (hn.mul hh)⟩

end RenewableSelfRevision.HistoricalFieldRegular
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldRegular
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open HistoricalFieldForward HistoricalFieldAudit
open scoped NNReal
variable {ι : Type*} [Fintype ι]

variable {X P : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    [TopologicalSpace P] [MeasurableSpace P] [BorelSpace P] (μ : Measure P)
    [IsFiniteMeasure μ] {f g : Form (P × X) ι}

variable [DecidableEq ι] {i : ι}
theorem average_fast (h : Smooth Fast i f) : Smooth Fast i (avg μ f) := by
  obtain ⟨hf,u,v,hu,hv,au,av⟩ := h
  exact ⟨hf.avg μ,_,_,hu.avg μ hf.bdd au.bdd,hv.avg μ au.bdd av.bdd,au.avg μ,av.avg μ⟩

theorem average_bdd (h : Smooth Bdd i f) : Smooth Bdd i (avg μ f) := by
  obtain ⟨hf,u,v,hu,hv,au,av⟩ := h
  exact ⟨hf.avg μ,_,_,hu.avg μ hf au,hv.avg μ au av,au.avg μ,av.avg μ⟩

theorem bridge_density {W : Form (P × X) ι} (hw : Smooth Bdd i W)
    {b v : P × X → ι → ℝ} {M l U : ℝ} (hb : Continuous b) (hv : Continuous v)
    (hB : ∀ x j, |b x j| ≤ M) (hl : 0 < l) (hu : 0 < U)
    (hr : ∀ x j, v x j ∈ Icc l U) : Smooth Fast i (avg μ (N b v * W)) :=
  average_fast μ ((gaussian_second hb hv hB hl hu hr i).fast hw)

end RenewableSelfRevision.HistoricalFieldRegular
