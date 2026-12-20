import RenewableSelfRevision.Commit.Paths
noncomputable section
namespace RenewableSelfRevision.Commit
open Filter Set Topology RenewableSelfRevision.Learning
open scoped RealInnerProductSpace Classical

namespace Trial
open Act RenewableSelfRevision.Predictor
variable {X : Type*} {l : Filter X} {q : X → Trial} {p : Trial}

structure Near (q : X → Trial) (l : Filter X) (p : Trial) : Prop where
  mh : Tendsto (fun x => (q x).reportHi) l (𝓝 p.reportHi)
  ml : Tendsto (fun x => (q x).reportLo) l (𝓝 p.reportLo)
  good : Tendsto (fun x => (q x).good) l (𝓝 p.good)
  bad : Tendsto (fun x => (q x).bad) l (𝓝 p.bad)
  pre : Tendsto (fun x => (q x).pre) l (𝓝 p.pre)
  old : Tendsto (fun x => (q x).old) l (𝓝 p.old)
  turn : Tendsto (fun x => (q x).turn) l (𝓝 p.turn)
  wait : Tendsto (fun x => (q x).wait) l (𝓝 p.wait)
  current : Tendsto (fun x => (q x).current) l (𝓝 p.current)
  after : Tendsto (fun x => (q x).after) l (𝓝 p.after)

variable (H : Near q l p)
include H
theorem Near.prefix (s m : Bool) :
    Tendsto (fun x => (q x).prefixMass s m) l (𝓝 (p.prefixMass s m)) := by
  have hh : Tendsto (fun x => (q x).h s) l (𝓝 (p.h s)) := by
    cases s
    · exact H.ml
    exact H.mh
  apply (H.pre.div_const 2).mul
  cases m
  · exact hh.const_sub 1
  exact hh

theorem Near.operative (s : Bool) (a : Act) :
    Tendsto (fun x => (q x).route s a) l (𝓝 (p.route s a)) := by
  have hh (i : Bool) : Tendsto (fun x => (q x).service i) l (𝓝 (p.service i)) := by
    cases i
    · exact H.bad
    exact H.good
  cases a
  · exact (H.old.mul (hh (!s))).mul H.current
  · exact (H.turn.mul (hh s)).mul H.current
  exact (H.wait.mul (H.turn.mul (hh s))).mul H.after

theorem Near.phase (m : Bool) (a : Act) :
    Tendsto (fun x => (q x).live m a) l (𝓝 (p.live m a)) :=
  tendsto_finset_sum _ fun s _ => (H.prefix s m).mul (H.operative s _)

theorem Near.stable (hp : p.passes) : ∀ᶠ x in l, (q x).passes := by
  have hw : Tendsto (fun x => (q x).positive) l (𝓝 p.positive) :=
    (H.prefix true true).add (H.prefix false true)
  have he (a : Act) : Tendsto (fun x => (q x).afterReport a) l (𝓝 (p.afterReport a)) :=
    (H.phase true a).div hw hp.1.ne'
  have ht (a : Act) : Tendsto (fun x => (q x).overall a) l (𝓝 (p.overall a)) :=
    (H.phase false a).add (H.phase true a)
  have hb : Tendsto (fun x => (q x).blind) l (𝓝 p.blind) :=
    ((H.good.add H.bad).div_const 2).mul H.current
  have lt {f g : X → ℝ} {a b : ℝ} (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b))
      (hs : a < b) : ∀ᶠ x in l, f x < g x := by
    obtain ⟨c,hc,hc'⟩ := exists_between hs
    filter_upwards [hf.eventually (gt_mem_nhds hc),hg.eventually (lt_mem_nhds hc')] with x hx hy
    exact hx.trans hy
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := hp
  exact (hw.eventually (lt_mem_nhds h0)).and (((he combined).eventually
    (lt_mem_nhds h1)).and ((lt (he hold) (he replace) h2).and
    ((lt (he replace) (he combined) h3).and
    (((ht combined).eventually (lt_mem_nhds h4)).and
    (lt hb (ht replace) h5)))))

end Trial
end RenewableSelfRevision.Commit
