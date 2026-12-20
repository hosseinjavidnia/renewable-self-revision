import RenewableSelfRevision.NonlinearBlock.Other

/-! Specialization of the nonlinear law to the same inherited labels as
the linear physical model. Only their critical records are replaced. -/
noncomputable section
namespace RenewableSelfRevision.NonlinearBlock
open Markov Markov.Law Coefficient Joint Transport Filter Topology Reserve Routed
  Lower Nonlinear Set Wiener
open scoped NNReal Classical
variable {S A V m : Type*} [Fintype S] [Nonempty S] [Fintype A] [Fintype V] [Fintype m]
    (M : Perron.Block S A) (J : S → A → Vec m) (t : Vec m →L[ℝ] ℝ)
    (R : Routes (Routed.law M J t) V) (o : S)
    (U : Book (R.Lift o) A (CriticalLine R o))
    (G : Set (State R o)) {γ : ℝ} {K : ℝ≥0} {b : State R o → State R o}

local notation "W" => obs M J t R o
local notation "Q" => R.lifted o
local notation "P" => signal (CriticalLine R o) m
local notation "L" => lawMap Q (R.start o) W

abbrev ports := ContinuousLinearMap.pi (resource (ι:=CriticalLine R o) m)
local notation "X" => ports M J t R o

def test := counted Q W P (entire R o U G) currentSize

theorem issued {z : R.Lift o} {w : List A} (h : (Q).admissible z w) (B ε : ℝ) :
    test M J t R o U G B ε z w ↔
      entire R o U G B z w ∧
      currentSize ((Routed.law M J t).accumulated J (R.mode o z) w -
        w.length • current M J t o) ≤ w.length*ε := by
  rw [test,counted,actual_mark M J t R o z w h]

theorem complete (hcut : R.Cut) (hmean : ∀ l, load R o l ≤ 0)
    (hg : Geometry G γ)
    (hb : LipschitzWith K b) (ho : Nonlinear.Ordered b)
    (hu : Nonlinear.Nonexpansive b)
    (ht : Tracks Q (R.start o) W X U b)
    (hs : positiveStock ((X).comp L)) (hr : positiveResidual X L P) :
    Upper.Bounds (physical M (R.mode o))
      (counted Q W P (entire R o U G) currentSize) (basePrice M J t (current M J t o))
      (minRate L X b G (priceMap P)) := by
  obtain ⟨_,hk⟩ := max_gauge (m:=m)
  have hRank := (rank_iff X L P).mp ⟨hs,hr⟩
  exact bounds Q (R.start o) W X P U (surplus R o) M (R.mode o) J t (current M J t o)
    (entire R o U G) currentSize hb ho hu hg hRank
    ht (obs_center M J t R o) (surplus_mean R o) (obs_lift M J t R o)
    hk (whole_access R o U hg hcut hmean)

set_option maxHeartbeats 600000 in
theorem limits (hcut : R.Cut) (hmean : ∀ l, load R o l ≤ 0)
    (k : CriticalLine R o) (hg : Geometry G γ)
    (hb : LipschitzWith K b) (ho : Nonlinear.Ordered b)
    (hu : Nonlinear.Nonexpansive b)
    (ht : Tracks Q (R.start o) W X U b)
    (hs : positiveStock ((X).comp L)) (hr : positiveResidual X L P) :
    let p := physical M (R.mode o)
    let F := counted Q W P (entire R o U G) currentSize
    let a := basePrice M J t (current M J t o)
    let χ := -minRate L X b G (priceMap P)
    let d := fun B => a - (Upper.gammaSup p F (R.start o) B).toReal
    0 < χ ∧
    IsGreatest (range fun z => loss ((X).comp L) (plus b (X (drift L (priceMap P z)))) G -
        (energy L (priceMap P z):ℝ)/2) χ ∧
    (∀ᶠ B in atTop, ∀ i, Upper.finiteRate (Upper.gammaSup p F i B) ∧
      Upper.finiteRate (Upper.gammaInf p F i B)) ∧
    Tendsto (fun B => B^2*d B) atTop (𝓝 χ) ∧
    Tendsto (fun B => B^2*(a-(Upper.gammaInf p F (R.start o) B).toReal)) atTop (𝓝 χ) ∧
    (∀ᶠ B in atTop, 0 < d B) ∧
    Tendsto (fun B => d (2*B)/d B) atTop (𝓝 (1/4)) := by
  have H := complete M J t R o U G hcut hmean hg hb ho hu ht hs hr
  have hj := (rank_iff X L P).mp ⟨hs,hr⟩
  obtain ⟨hd,hp⟩ := Nonlinear.joint_rank L X P hj
  have hn := rate_negative L X (priceMap P) hd hp hb ho (domain hg) k
  have hv := H.capacity (fun _ => R.start o)
  exact ⟨neg_pos.mpr hn,Nonlinear.formula L X (priceMap P) hd hp hb ho (domain hg),
    H.finite,hv.1,hv.2,H.doubling hn (fun _ => R.start o)⟩

theorem direct_records (b : State R o → State R o) :
    Tracks Q (R.start o) W X (direct W X b) b := tracks_direct Q (R.start o) W X

theorem ordered_records (b : State R o → State R o)
    (I : R.Lift o → A → Parts.Items (CriticalLine R o))
    (hc : ∀ i j, Parts.ticks (I i j) = 1)
    (he : ∀ i j k, Parts.total (I i j) k = net (critical R o k) i j) :
    Tracks Q (R.start o) W X (Parts.ordered I b) b :=
  Parts.tracks_ordered Q (R.start o) W X I b hc (fun i j => funext (he i j))

end RenewableSelfRevision.NonlinearBlock
