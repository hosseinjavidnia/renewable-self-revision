import RenewableSelfRevision.Recovery.Interface
import RenewableSelfRevision.JointLearning.Dynamics
noncomputable section
namespace RenewableSelfRevision.Recovery
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation
open scoped RealInnerProductSpace Classical

variable {i : Plant} {C p ε : ℝ}
open RenewableSelfRevision.Latches RenewableSelfRevision.JointLearning
namespace Forecast
variable {B : Tank} {d g α β s t : ℝ}

def env (B : Tank) (d p : ℝ) :=
  firstRates B.W B.a B.b 50 4 1 d 1 p
structure Allowed (B : Tank) (d p : ℝ) : Prop where
  debit : (B.a:ℝ) = ((B.W:ℝ)+2)/1000
  both : B.b = B.a
  loss : d ∈ Icc (0:ℝ) 0.001
  high : p ∈ Icc (0.995:ℝ) 1

theorem forecast :
    ∃ C > (0:ℝ), ∀ᶠ v : ℝ in atTop, ∀ B : Tank, ∀ d p g α β : ℝ,
      Allowed B d p → g ∈ Icc (0:ℝ) 1 → |α| ≤ 1 → |β| ≤ 1 →
      let t := Scaling.forecast v
      rows (env B d p) α (-β*(2*p-1)) C t
        (mixedBase B 50 4 1 d g t 1 p) (mixedColumn B 50 4 1 d g t 1 p α β) := by
  obtain ⟨C,hC,h⟩ := mixed_table (M:=130) (by norm_num)
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with t ht
  intro B d p g α β ha hg h1 h2
  have hh (q b : ℝ) (hq : |q| ≤ 1) (hb : |b| ≤ 1) :
      Tank.majorant 50 (4+q) 1 d g α b ≤ 130 := by
      have hw : |4+q| ≤ 5 := (abs_add_le ..).trans (by linarith [show |(4:ℝ)|=4 by norm_num])
      norm_num [Tank.majorant,Tank.ceiling,abs_of_nonneg ha.loss.1,abs_of_nonneg hg.1]
      constructor <;>linarith [ha.loss.2,hg.2]
  exact ht B 50 4 1 d g α β 1 p
    ⟨by linarith [ha.high.1],ha.high.2⟩
    (hh 1 β (by norm_num) h2) (hh (-1) (-β) (by norm_num) (by simpa))

theorem second (B : Tank) (d p : ℝ) :
    (env B d p).r2 = 4+(1-2*p) := by simp [env,firstRates,switchRate]

theorem work (ha : Allowed B d p) :
    decline (env B d p) 0 = (50+(env B d p).r2)/1000 +
      (2+d)*(1+((B.W:ℝ)+1)/(B.W+2)) := by
  let X := env B d p
  change (50*(B.a:ℝ)+X.r2*(B.b:ℝ))/(B.W+2)+(2*1+d)*(1+((B.W:ℝ)+1)/(B.W+2)) = _
  rw [ha.both,ha.debit]
  unfold X
  field_simp

theorem bands (h : Allowed B d p) :
    let X := env B d p
    Urgent X ∧
    decline X 0 ∈ Ioc (2:ℝ) 4.1 ∧ decline X 1 ∈ Icc (4:ℝ) 4.01 ∧
    decline X 2 < -1 ∧ decline X 3 ∈ Icc (0.5:ℝ) 1.51 ∧
    baseMass X ∈ Ioo (6:ℝ) 10 := by
  intro X
  have hr : X.r2 ∈ Icc (3:ℝ) 5 := by
    rw [show X = _ from rfl,second]
    constructor <;>linarith [h.high.1,h.high.2]
  have hw : ((B.W:ℝ)+1)/(B.W+2) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hc : 0 ≤ ((B.W:ℝ)+1)/(B.W+2) := by positivity
  have hu : Urgent X := by
    refine ⟨?_,?_,(show (0:ℝ) < 3 by norm_num).trans_le hr.1,?_,?_⟩
    · change 0 < (B.a:ℝ);rw [h.debit];positivity
    · change 0 < (B.b:ℝ);rw [h.both,h.debit];positivity
    · change X.r2 < 6*1+3*d;linarith [hr.2,h.loss.1]
    change 6*1+3*d < (50:ℝ);linarith [h.loss.2]
  have a : decline X 0 ∈ Ioc (2:ℝ) 4.1 := by
    have ha := mul_le_mul (show 2+d ≤ 2.001 by linarith [h.loss.2])
      (show 1+((B.W:ℝ)+1)/(B.W+2) ≤ 2 by linarith) (by linarith) (by norm_num)
    have hb := mul_nonneg (show 0 ≤ 2+d by linarith [h.loss.1]) hc
    have he : decline X 0 = (50+X.r2)/1000 +
      (2+d)*(1+((B.W:ℝ)+1)/(B.W+2)) := work h
    constructor <;>linarith [hr.1,hr.2,h.loss.1]
  have b : decline X 1 ∈ Icc (4:ℝ) 4.01 := by
    change 2*(2*1+d) ∈ _
    constructor <;>linarith [h.loss.1,h.loss.2]
  have c : decline X 2 < -1 := by
    change 3*1+3*d/2-50/2 < -1;linarith [h.loss.2]
  have e : decline X 3 ∈ Icc (0.5:ℝ) 1.51 := by
    change 3*1+3*d/2-X.r2/2 ∈ _
    constructor <;>linarith [hr.1,hr.2,h.loss.1,h.loss.2]
  refine ⟨hu,a,b,c,e,?_⟩
  rw [baseMass,Fin.sum_univ_four]
  simp only [coeff,max_eq_right (show 0 ≤ decline X 0 by linarith [a.1]),
    max_eq_right (show 0 ≤ decline X 1 by linarith [b.1]),max_eq_left (show decline X 2 ≤ 0 by linarith),
    max_eq_right (show 0 ≤ decline X 3 by linarith [e.1])]
  constructor <;>linarith [a.1,a.2,b.1,b.2,e.1,e.2]

end Forecast
end RenewableSelfRevision.Recovery
