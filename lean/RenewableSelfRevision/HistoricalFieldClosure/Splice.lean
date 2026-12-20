import RenewableSelfRevision.HistoricalFieldClosure.Physical
import RenewableSelfRevision.Wiener.Scaling

/-! Exact restart of the OU convolution from independent Brownian paths.
A scalar splice rescales the post-cut Wiener clock by the mode-specific factor. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldClosure
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
open scoped NNReal
open HistoricalFieldAudit
namespace Noise
variable (m : Mode)

def rescale (s : ℝ≥0) : Path → Path :=
  Wiener.amplify (m.c s)⁻¹ ∘ Wiener.speed (m.c2 s)
def join (s : ℝ≥0) (p : Path × Path) := Wiener.splice (m.U s) (p.1,rescale m s p.2)
def BM := Wiener.law scalar

instance : IsProbabilityMeasure BM := by unfold BM; infer_instance

theorem rescale_law (s : ℝ≥0) : MeasurePreserving (rescale m s) BM BM := by
  have he := Wiener.rescale_law scalar (a:=m.c2 s)
    (show (0:ℝ) < m.c s ^ 2 from sq_pos_of_pos (m.cpos s))
  have eq : Real.sqrt (m.c2 s : ℝ) = m.c s := Real.sqrt_sq (m.cpos s).le
  rw [eq] at he
  exact he

theorem join_law (s : ℝ≥0) : MeasurePreserving (join m s) (BM.prod BM) BM :=
  (Wiener.splice_law scalar (m.U s)).comp
    ((MeasurePreserving.id BM).prod (rescale_law m s))

theorem U_cut (s h : ℝ≥0) : m.c2 s * (m.U (h+s) - m.U s) = m.U h := by
  have hs : m.U s ≤ m.U (h+s) := m.Umono le_add_self
  apply NNReal.eq
  rw [NNReal.coe_mul,NNReal.coe_sub hs]
  simp only [Mode.c2,Mode.U,NNReal.coe_mk,NNReal.coe_add,m.c_sq,mul_add,exp_add]
  have e : exp (-(2*m.a*s)) * exp (2*m.a*s) = 1 := by rw [← exp_add,neg_add_cancel,exp_zero]
  rw [← sub_div,← mul_div_assoc]
  congr 1
  linear_combination m.σ^2 * (exp (2*m.a*h)-1) * e

theorem join_past (s : ℝ≥0) (w v : Path) {u : ℝ≥0} (hu : u ≤ s) :
    join m s (w,v) (m.U u) = w (m.U u) + rescale m s v 0 := by
  simp [join,Wiener.splice,min_eq_left (m.Umono hu),tsub_eq_zero_of_le (m.Umono hu)]

theorem join_future (s : ℝ≥0) (w v : Path) (h : ℝ≥0) :
    join m s (w,v) (m.U (h+s)) = w (m.U s) + (m.c s)⁻¹ * v (m.U h) := by
  have he : m.U s ≤ m.U (h+s) := m.Umono le_add_self
  simp [join,Wiener.splice,min_eq_right he,rescale,Wiener.amplify,Wiener.speed,U_cut]

variable {ι : Type*} [Fintype ι]

def law (ι : Type*) [Fintype ι] := Measure.pi fun _ : ι => BM

instance : IsProbabilityMeasure (law ι) := by unfold law; infer_instance

def glue (M : ι → Mode) (s : ℝ≥0) (p : (ι → Path) × (ι → Path)) (i : ι) :=
  join (M i) s (p.1 i,p.2 i)

theorem glue_law (M : ι → Mode) (s : ℝ≥0) :
    MeasurePreserving (glue M s) ((law ι).prod (law ι)) (law ι) :=
  (measurePreserving_pi (fun _ => BM.prod BM) (fun _ => BM)
    (fun i => join_law (M i) s)).comp
    (measurePreserving_arrowProdEquivProdArrow Path Path ι (fun _ => BM) (fun _ => BM)).symm

theorem raw_drivers : MeasurePreserving (fun w : Wiener.Sample ι => fun i => raw (w i))
    (Wiener.base ι) (law ι) :=
  measurePreserving_pi (fun _ => gaussianLimit) (fun _ => BM) (fun _ => raw_law)

end Noise
end RenewableSelfRevision.HistoricalFieldClosure
