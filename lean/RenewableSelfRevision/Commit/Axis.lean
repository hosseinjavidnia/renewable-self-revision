import RenewableSelfRevision.Commit.Acquisition
noncomputable section
namespace RenewableSelfRevision.Commit
open Filter Set Topology RenewableSelfRevision.Learning
open scoped RealInnerProductSpace Classical

open RenewableSelfRevision.Latches RenewableSelfRevision.Predictor
namespace Axis
variable (B : Tank) {d m t : ℝ}

def tank (n : ℕ) (hn : 2 ≤ n) : Tank := ⟨n,1,1,hn⟩
def plan (d : ℝ) := B.rateTable 50 5 1 d
def arm (d a b : ℝ) := B.model 50 5 1 d 1 a b
def score (d t : ℝ) (i : Fin 4) := baseline (arm B d 1 0) i t
def one (d t : ℝ) (i : Fin 4) := physicalRow (arm B d 1 0) i t
def two (d t : ℝ) (i : Fin 4) := physicalRow (arm B d 0 1) i t
def wgt (d u : ℝ) (L : Four) := weights u (shortfall (start (plan B d)) L)
def accurate (d t : ℝ) (L : Four) :=
  ∀ i, 0 ≤ score B d t i-L i ∧ score B d t i-L i ≤ t^2

theorem urgent {n : ℕ} (hn : 2 ≤ n) (hd : d ∈ Ioo (0:ℝ) 1) :
    Urgent (plan (tank n hn) d) := by
  constructor <;>norm_num [tank,plan,Tank.rateTable] <;> linarith [hd.1,hd.2]

theorem sum_neg {n : ℕ} (hn : 2000 ≤ n) (hd : d ∈ Ioo (0:ℝ) 1) :
    leadingGradient (plan (tank n (by omega)) d) 1 1 < 0 := by
  let p := plan (tank n (by omega)) d
  have hh : Urgent p := urgent _ hd
  have hw : 0 ≤ p.W := Nat.cast_nonneg n
  obtain ⟨h0,hb,_,h2,h3⟩ := urgent_coefficients hh hw
  have h4 : decline p 3 ≥ 1/2 := by
    change 3*1+3*d/2-5/2 ≥ (1:ℝ)/2
    linarith [hd.1]
  have h5 : maxWork p < 62 := by
    norm_num [maxWork,p,tank,plan,Tank.rateTable]; linarith [hd.2]
  have h6 : 2000 ≤ p.W := by change (2000:ℝ) ≤ n; exact_mod_cast hn
  have h7 : 0 < p.W+2 := by linarith
  have he : leadingGradient p 1 1 = decline p 0*2/(p.W+2)-decline p 3/2 := by
    have h1 : p.b1 = 1 := by simp [p,plan,Tank.rateTable,tank]
    have h8 : p.b2 = 1 := by simp [p,plan,Tank.rateTable,tank]
    simp only [leadingGradient,gradient,Fin.sum_univ_four,max_eq_right h0.le,
      max_eq_left h2.le,max_eq_right h3.le]
    simp [sensitivity,h1,h8]
    ring
  change leadingGradient p 1 1 < 0
  rw [he,sub_neg,div_lt_iff₀ h7]
  nlinarith

theorem sum_rows (d t : ℝ) (i : Fin 4) :
    physicalRow (arm B d 1 1) i t = one B d t i + two B d t i := by
  have eq : B.dynamics 1 1 0 0 0 = B.dynamics 1 0 0 0 0+B.dynamics 0 1 0 0 0 := by
    simpa using B.affine 1 0 0 0 0 0 1 1
  let L := readMargin (arm B d 1 1) i
  let Q := B.dynamics 50 5 1 d 1
  change responseSlope L Q (B.dynamics 1 1 0 0 0) t =
    responseSlope L Q (B.dynamics 1 0 0 0 0) t + responseSlope L Q (B.dynamics 0 1 0 0 0) t
  rw [eq]
  simp only [responseSlope,(response_slope ..).deriv,map_add,mul_add]

theorem added (d t : ℝ) (w : Four) :
    gradient w (fun i => physicalRow (arm B d 1 1) i t) =
     gradient w (one B d t) + gradient w (two B d t) := by
  simp only [gradient,sum_rows,mul_add,Finset.sum_add_distrib,neg_add]

end Axis
end RenewableSelfRevision.Commit
