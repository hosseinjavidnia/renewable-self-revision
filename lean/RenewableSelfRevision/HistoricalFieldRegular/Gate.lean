import RenewableSelfRevision.HistoricalFieldRegular.Bridge
import RenewableSelfRevision.HistoricalDynamics.Fields
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldRegular
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open HistoricalFieldForward HistoricalFieldAudit
open scoped NNReal
variable {ι : Type*} [Fintype ι]

variable {X : Type*} [TopologicalSpace X] {f g : Form X ι}

variable [DecidableEq ι] {i : ι} {u v : Form X ι}

open HistoricalDynamics.Fields
omit [Fintype ι] in
theorem logistic {k : ℝ} (hk : 0 < k) (hc : Continuous f) (hd : D i f g)
    (hg : Bdd g) (h0 : D i g 0) : Smooth Bdd i (fun z => ligand k (f z)) := by
  let l := fun z => ligand k (f z)
  have hl : Bdd l := ⟨(continuous_iff_continuousAt.mpr fun x =>
    (ligandDerivative hk x).continuousAt).comp hc,1,fun z => by
      unfold l; rw [abs_of_pos (HistoricalDynamics.Fields.range hk _).1];exact (HistoricalDynamics.Fields.range hk _).2.le⟩
  let r := fun z => 1-l z
  have hr : Bdd r := ⟨continuous_const.sub hl.cont,1,fun z => by
    have hh : l z ∈ Ioo (0:ℝ) 1 := HistoricalDynamics.Fields.range hk _
    unfold r
    rw [abs_of_pos (sub_pos.mpr hh.2)]
    linarith [hh.1]⟩
  let u := l*r*g
  have hu := (hl.mul hr).mul hg
  have du : D i l u := fun x y s => (ligandDerivative hk _).comp s (hd x y s)
  have dv : D i r (-u) := fun x y s => (du x y s).const_sub 1
  have hv : Bdd (-u) := by
    obtain ⟨C,hC⟩ := hu.unif
    exact ⟨hu.cont.neg,C,fun z => by rw [Pi.neg_apply,abs_neg];exact hC z⟩
  have hz : Bdd (0 : Form X ι) := ⟨continuous_const,0,fun _ => by simp⟩
  exact ⟨hl,_,_,du,(du.mul dv).mul h0,hu,
    (((hu.mul hr).add (hl.mul hv)).mul hg).add ((hl.mul hr).mul hz)⟩

omit [Fintype ι] in
theorem Smooth.fixed {c : X → ℝ} (hc : Continuous c) {M : ℝ} (h : ∀ x, |c x| ≤ M) :
    Smooth Bdd i (fun z : X × (ι → ℝ) => c z.1) :=
  ⟨⟨hc.comp continuous_fst,M,fun z => h z.1⟩,0,0,D.const c,D.const (fun _ => 0),
    ⟨continuous_const,0,fun _ => by simp⟩,⟨continuous_const,0,fun _ => by simp⟩⟩

omit [Fintype ι] in
theorem Smooth.add (h : Smooth Bdd i f) (l : Smooth Bdd i g) : Smooth Bdd i (f+g) := by
  obtain ⟨hf,u,v,hu,hv,au,av⟩ := h
  obtain ⟨hg,w,z,hw,hz,bw,bz⟩ := l
  exact ⟨hf.add hg,_,_,hu.add hw,hv.add hz,au.add bw,av.add bz⟩
end RenewableSelfRevision.HistoricalFieldRegular
