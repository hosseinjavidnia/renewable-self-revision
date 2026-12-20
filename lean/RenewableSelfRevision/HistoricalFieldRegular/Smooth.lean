import RenewableSelfRevision.HistoricalFieldRegular.Average
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldRegular
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open HistoricalFieldForward HistoricalFieldAudit
open scoped NNReal
variable {ι : Type*} [Fintype ι]

variable {X : Type*} [TopologicalSpace X] {f g : Form X ι}

variable [DecidableEq ι] {i : ι} {u v : Form X ι}

variable {A : Form X ι → Prop}

def Smooth (A : Form X ι → Prop) (i : ι) (f : Form X ι) :=
  A f ∧ ∃ g u, D i f g ∧ D i g u ∧ A g ∧ A u

omit [DecidableEq ι] in
theorem Bdd.slow (h : Bdd f) : Slow f := by
  obtain ⟨K,hK⟩ := h.unif
  exact bounded h.cont hK

omit [Fintype ι] [DecidableEq ι] in
theorem Bdd.add (h : Bdd f) (l : Bdd g) : Bdd (f+g) := by
  obtain ⟨C,hC⟩ := h.unif
  obtain ⟨B,hB⟩ := l.unif
  exact ⟨h.cont.add l.cont,C+B,fun z => (abs_add_le ..).trans (add_le_add (hC z) (hB z))⟩

omit [Fintype ι] [DecidableEq ι] in
theorem Bdd.mul (h : Bdd f) (l : Bdd g) : Bdd (f*g) := by
  obtain ⟨C,hC⟩ := h.unif
  obtain ⟨B,hB⟩ := l.unif
  refine ⟨h.cont.mul l.cont,C*B,fun z => ?_⟩
  rw [Pi.mul_apply,abs_mul]
  exact mul_le_mul (hC z) (hB z) (abs_nonneg _) ((abs_nonneg _).trans (hC z))

omit [Fintype ι] in
omit [TopologicalSpace X] in
theorem Smooth.product {B : Form X ι → Prop}
    (add : ∀ {g h}, A g → A h → A (g+h)) (mul : ∀ {g h}, A g → B h → A (g*h))
    (h : Smooth A i f) (l : Smooth B i g) : Smooth A i (f*g) := by
  obtain ⟨hf,u,v,hu,hv,au,av⟩ := h
  obtain ⟨hg,w,z,hw,hz,bw,bz⟩ := l
  exact ⟨mul hf hg,_,_,hu.mul hw,(hv.mul hw).add (hu.mul hz),
    add (mul au hg) (mul hf bw),
    add (add (mul av hg) (mul au bw)) (add (mul au bw) (mul hf bz))⟩

theorem Smooth.fast (h : Smooth Fast i f) (l : Smooth Bdd i g) : Smooth Fast i (f*g) :=
  Smooth.product Fast.add (fun h k => h.mul k.slow) h l

omit [Fintype ι] in
theorem Smooth.mul (h : Smooth Bdd i f) (l : Smooth Bdd i g) : Smooth Bdd i (f*g) :=
  Smooth.product Bdd.add Bdd.mul h l

omit [Fintype ι] in
theorem Smooth.const (c : ℝ) : Smooth Bdd i (fun _ : X × (ι → ℝ) => c) :=
  ⟨⟨continuous_const,|c|,fun _ => le_rfl⟩,0,0,D.const (fun _ => c),D.const (fun _ => 0),
    ⟨continuous_const,0,fun _ => by simp⟩,⟨continuous_const,0,fun _ => by simp⟩⟩

omit [Fintype ι] in
theorem Smooth.exponential (h : Smooth Bdd i f) : Smooth Bdd i (fun z => exp (f z)) := by
  obtain ⟨hf,u,v,hu,hv,au,av⟩ := h
  obtain ⟨C,hC⟩ := hf.unif
  have he : Bdd (fun z => exp (f z)) := ⟨hf.cont.rexp,exp C,
    fun z => by rw [abs_of_pos (exp_pos _)];exact exp_le_exp.mpr ((le_abs_self _).trans (hC z))⟩
  have hd : D i (fun z => exp (f z)) ((fun z => exp (f z))*u) :=
    fun x y s => (hu x y s).exp
  exact ⟨he,_,_,hd,hd.mul hv,(he.mul au),((he.mul au).mul au).add (he.mul av)⟩

end RenewableSelfRevision.HistoricalFieldRegular
