import RenewableSelfRevision.Founding.Survival
noncomputable section
namespace RenewableSelfRevision.Recovery.Tape.Desk
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation MeasureTheory
open scoped ENNReal Classical
variable {i : Plant} {ε α τ : ℝ} {n : ℕ} {d : Desk i n ε α τ}
namespace Screen
variable (Y : d.Screen)
open RenewableSelfRevision.Perron RenewableSelfRevision.Sensitivity RenewableSelfRevision.Formation.Supply
variable {b u : ℝ} (hb : 0 < b) (hu : u ∈ Ioo (0:ℝ) 1) (hc : b < i.lower)

theorem signpos (e : Bool) : 0 < Y.signed e :=
  (half_pos i.bounds.1).trans (Y.signs e).1

def signalBlock : Block Unit Bool where
  p _ e := Y.signed e
  dest _ _ := ()
  nn _ e := (Y.signpos e).le
  live _ := ⟨true,Y.signpos true⟩
  reach _ _ := .refl

def turn (_ : Unit) (e : Bool) : ℝ := if e then 1 else 0
def frequency := Y.signed true/Y.massBoth

theorem mass_positive : 0 < Y.massBoth := add_pos (Y.signpos _) (Y.signpos _)

theorem comparison : i.lower < Y.massBoth ∧ Y.massBoth ≤ i.upper := by
  unfold massBoth
  constructor <;> linarith [(Y.signs true).1,(Y.signs false).1,(Y.signs true).2,(Y.signs false).2]

theorem freq_range : Y.frequency ∈ Ioo (0:ℝ) 1 := by
  exact ⟨div_pos (Y.signpos true) Y.mass_positive,(div_lt_one Y.mass_positive).mpr
    (lt_add_of_pos_left _ (Y.signpos false))⟩

def certificateSignal : Y.signalBlock.Eigen where
  root := Y.massBoth
  v _ := 1
  pos := Y.mass_positive
  positive _ := one_pos
  row j := by simp [signalBlock,Block.op_apply,massBoth,add_comm]

theorem signal_price : Y.signalBlock.eigen.root = Y.massBoth :=
  Y.signalBlock.eigen.root_unique () Y.certificateSignal

theorem signal_values (x : Unit) (e : Bool) :
    Y.signalBlock.eigen.law.p x e = if e then Y.frequency else 1-Y.frequency := by
  rw [same_law _ _ Y.certificateSignal]
  have hm := Y.mass_positive
  cases e
  · simp [Block.Eigen.law,Block.Eigen.q,certificateSignal,signalBlock,frequency]
    field_simp
    unfold massBoth;ring
  simp [Block.Eigen.law,Block.Eigen.q,certificateSignal,signalBlock,frequency]

theorem numeric_moments :
    Sensitivity.mean turn () Y.signalBlock.eigen.law = Y.frequency ∧
    covariance turn turn () Y.signalBlock.eigen.law = Y.frequency*(1-Y.frequency) := by
  have he : Y.signalBlock.eigen.law.row turn = fun _ => Y.frequency := by
    funext j
    simp [Markov.Law.row,signal_values,turn]
  have hm : Sensitivity.mean turn () Y.signalBlock.eigen.law = Y.frequency := by
    rw [Sensitivity.mean,he,Markov.Law.mean_constant]
  have hi (j : Unit) (e : Bool) :
      innovation turn () Y.signalBlock.eigen.law j e = turn j e-Y.frequency := by
    rw [innovation,hm,show Y.signalBlock.eigen.law.dest j e = j by rfl]
    ring
  refine ⟨hm,?_⟩
  rw [covariance,←Y.signalBlock.eigen.law.mean_constant () (Y.frequency*(1-Y.frequency))]
  apply congrArg
  funext j
  simp [Markov.Law.row,hi,signal_values,turn]
  ring

def operatingLaw (hb : 0 < b) (hu : u ∈ Ioo (0:ℝ) 1) (hc : b < i.lower) (q : ℝ) (hq : q ∈ Ioo (0:ℝ) 1) : Supply where
  b := b
  v := Y.massBoth
  u := u
  q := q
  hb := hb
  hv := hc.trans Y.comparison.1
  hu := hu.1
  hu1 := hu.2
  hq := hq.1
  hq1 := hq.2

def balancedLaw (hb : 0 < b) (hu : u ∈ Ioo (0:ℝ) 1) (hc : b < i.lower) : Supply :=
  let L := Y.operatingLaw hb hu hc u hu
  Y.operatingLaw hb hu hc L.d ⟨L.dpos,L.d_range.2⟩

end Screen
end RenewableSelfRevision.Recovery.Tape.Desk

