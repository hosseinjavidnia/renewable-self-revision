import RenewableSelfRevision.Commit.Register
noncomputable section
namespace RenewableSelfRevision.Commit
open Filter Set Topology RenewableSelfRevision.Learning
open scoped RealInnerProductSpace Classical

open Act RenewableSelfRevision.Predictor
namespace Integrated
variable {R : Design} {D : Instruments} {n : ℕ} {δ : ℝ} {y : Board}

open Real
variable {k d : ℝ} {p : Trial}

/-- One unit for registering a symbol, an interval of guarded latency, and
the monitored restore circuit from the one common work store. -/
def issue (k d : ℝ) :=
  exp (-(1+d)) * Trial.access 3 k d

/-- Two ordered preparatory reaction slots, followed by two input slots. -/
def load (k d : ℝ) :=
  (repair k (1+d) 1)^2 * (repair 1 d k)^2

/-- Require absence of *attempted* refill in the one-unit assay and
the five deployment units, and pay the cleanup and apparatus slots.
The admission clock is running in the readout and refill windows. -/
def close (k d : ℝ) :=
  exp (-6) * exp (-(1+d)) * repair k (1+d) 1 * Trial.access 48 k d

/-- Credit only a specific reported path in the true reversed regime.
Other report paths keep their ordinary probabilities in the comparison. -/
def access (k d : ℝ) (p : Trial) := Trial.waiting p (Trial.access 10 k d)
def front (k d : ℝ) (p : Trial) := load k d * (access k d p).positive
def returnMass (k d : ℝ) (p : Trial) :=
  load k d * (access k d p).prefixMass true true * p.route true combined * close k d

def mass (k d : ℝ) (p : Trial) (R : Design) (x : Records D n) :=
  issue k d ^ bill D n R * front k d p ^ (3*n) * volume x * returnMass k d p

theorem alive (hk : 0 < k) (hd : 0 < d) (hp : Trial.Admissible p) :
    Trial.Admissible (access k d p) := by
  have ha := Trial.access_range 10 hk hd
  refine ⟨?_,Trial.times ha hp.paid,hp.reportHi,hp.reportLo,hp.good,hp.bad,
    hp.old,hp.turn,hp.wait,hp.current,hp.after⟩
  rw [access,(Trial.paid _ _).1]
  exact mul_pos ha.1 hp.positiveReport

theorem factors (hk : 0 < k) (hd : 0 < d) (hp : Trial.Admissible p) :
    issue k d ∈ Ioc (0:ℝ) 1 ∧ front k d p ∈ Ioc (0:ℝ) 1 ∧
    returnMass k d p ∈ Ioc (0:ℝ) 1 := by
  have ha := alive hk hd hp
  have hg := Trial.laplace (show 0 ≤ 1+d by positivity)
  have hc := Trial.times hg (Trial.access_range 3 hk hd)
  have h1 := Ioo_subset_Ioc_self (repair_range hk (h:=1+d) (by positivity) zero_lt_one)
  have h2 := Ioo_subset_Ioc_self (repair_range zero_lt_one hd.le hk)
  have hl : load k d ∈ Ioc (0:ℝ) 1 := by
    rw [load,sq,sq];exact Trial.times (Trial.times h1 h1) (Trial.times h2 h2)
  have hr : close k d ∈ Ioc (0:ℝ) 1 :=
    Trial.times (Trial.times (Trial.times (Trial.laplace (by norm_num)) hg) h1)
      (Trial.access_range 48 hk hd)
  let a := access k d p
  have ht : a.positive ≤ 1 := by
    rw [Trial.funded]
    have hv : a.reportHi+a.reportLo < 2 := by linarith [ha.reportHi.2,ha.reportLo.2]
    linarith [mul_lt_mul_of_pos_left hv ha.paid.1,ha.paid.2]
  have hw : a.prefixMass true true ≤ 1 := by
    unfold Trial.positive at ht
    exact (le_add_of_nonneg_right (Trial.entered ha false true).le).trans ht
  exact ⟨hc,Trial.times hl ⟨ha.positiveReport,ht⟩,
    Trial.times (Trial.times (Trial.times hl ⟨Trial.entered ha true true,hw⟩)
      (Ioo_subset_Ioc_self (Trial.transfer hp true combined))) hr⟩

theorem supported (hk : 0 < k) (hd : 0 < d) (hp : Trial.Admissible p) (R : Design)
    (x : Records D n) (hx : 0 < volume x) : 0 < mass k d p R x := by
  obtain ⟨hi,hp',hr⟩ := factors hk hd hp
  exact mul_pos (mul_pos (mul_pos (pow_pos hi.1 _) (pow_pos hp'.1 _)) hx) hr.1

theorem sublaw (hk : 0 < k) (hd : 0 < d) (hp : Trial.Admissible p) (R : Design)
    (D : Instruments) (n : ℕ) :
    (∑ x : Records D n, mass k d p R x) =
      issue k d ^ bill D n R * front k d p ^ (3*n) * returnMass k d p ∧
    (∑ x : Records D n, mass k d p R x) ≤ 1 := by
  obtain ⟨hi,hp',hr⟩ := factors hk hd hp
  have hs : ∑ x : Records D n, volume x = 1 := (law D n).sum
  simp only [mass,←Finset.sum_mul,←Finset.mul_sum,hs,mul_one,true_and]
  exact (Trial.times (Trial.times
    ⟨pow_pos hi.1 _,pow_le_one₀ hi.1.le hi.2⟩
    ⟨pow_pos hp'.1 _,pow_le_one₀ hp'.1.le hp'.2⟩) hr).2

end Integrated
end RenewableSelfRevision.Commit
