import RenewableSelfRevision.Commit.Tests
noncomputable section
namespace RenewableSelfRevision.Commit
open Filter Set Topology RenewableSelfRevision.Learning
open scoped RealInnerProductSpace Classical

open Act RenewableSelfRevision.Predictor
namespace Integrated
variable {R : Design} {D : Instruments} {n : ℕ} {δ : ℝ} {y : Board}

open RenewableSelfRevision.Latches NormedSpace
namespace Wind

abbrev Rates := Fin 6 → ℝ
def center (k d : ℝ) : Rates := ![k,d,50,5,1,d]
def live (x : Rates) := ∀ j, 0 < x j
def primary (z : ℝ) (x : Rates) :=
  Trial.physical (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) z
def full (z : ℝ) (x : Rates) := access (x 0) (x 5) (primary z x)
def guard (x : Rates) (s : ℝ) :=
  Real.exp (-(x 5*2))*repair (x 2+s) (x 4) 2

def offset (h : ℝ) : Axis.Side → ℝ
  | none => 0
  | some (_,s) => if s then h else -h
def dir : Axis.Side → Bool
  | none => false
  | some (j,_) => j

def probe (B : Tank) (x : Rates) (t h : ℝ) (i : Axis.Cell) :=
  let v := offset h i.1
  let r := x 2 + v * Axis.a (dir i.1)
  let s := x 3 + v * Axis.b (dir i.1)
  exp ℝ (t • B.dynamics r s (x 4) (x 5) 1) (B.values i.2) B.startState

theorem standard (B : Tank) (k d t h : ℝ) (i : Axis.Cell) :
    probe B (center k d) t h i = Axis.truth B d t h i := by
  rcases i with ⟨_|⟨j,s⟩,i⟩
  · simp only [probe,offset,zero_mul,add_zero]
    rfl
  simp only [probe,offset,dir,B.affine]; rfl

theorem cell (B : Tank) {x : Rates} (hl : live x) (h₂ : 1 < x 2) (h₃ : 1 < x 3)
    {t h : ℝ} (ht : 0 < t) (hh : h ∈ Ioc (0:ℝ) 1) (i : Axis.Cell) :
    ∃ D : Device, D.S = B.State ∧ D.value = probe B x t h i := by
  have ha : -1 ≤ offset h i.1 := by
    rcases i with ⟨_|⟨_,_|_⟩,i⟩ <;>simp [offset] <;>linarith [hh.1,hh.2]
  have hr : 0 ≤ x 2 + offset h i.1 * Axis.a (dir i.1) := by
    unfold Axis.a;split <;>linarith
  have hk : 0 ≤ x 3 + offset h i.1 * Axis.b (dir i.1) := by
    unfold Axis.b;split <;>linarith
  obtain ⟨ha',hb,hc⟩ := observation B hr hk (hl 4).le (hl 5).le zero_le_one ht.le 1 0 i.2
  exact ⟨⟨B.State,inferInstance,_,B.values i.2,ha',hb⟩,rfl,hc⟩

set_option maxHeartbeats 1500000 in
theorem decompose (B : Tank) (r k h d : ℝ) :
    B.dynamics r k h d 1 =
    r • B.dynamics 1 0 0 0 0 + k • B.dynamics 0 1 0 0 0 +
      h • B.dynamics 0 0 1 0 0 + d • B.dynamics 0 0 0 1 0 + B.dynamics 0 0 0 0 1 := by
  ext f i
  rcases i with _|⟨l,u,w⟩
  · simp [Tank.dynamics,Tank.row]
  simp only [Tank.dynamics,ContinuousLinearMap.pi_apply,ContinuousLinearMap.add_apply,
     ContinuousLinearMap.smul_apply,Pi.add_apply,Pi.smul_apply,Tank.row]
  split_ifs <;> simp <;> ring

theorem drift (B : Tank) (t h : ℝ) (i : Axis.Cell) :
    Continuous (fun x : Rates => probe B x t h i) := by
  have hc : Continuous (exp ℝ : Gen B.State → Gen B.State) :=
    continuous_iff_continuousAt.mpr fun x => (exp_analytic x).continuousAt
  have hh (r s : Rates → ℝ) (hr : Continuous r) (hs : Continuous s) :
      Continuous (fun x : Rates => B.dynamics (r x) (s x) (x 4) (x 5) 1) := by
    conv => arg 1;ext x;rw [decompose]
    fun_prop
  unfold probe
  apply (continuous_apply B.startState).comp
  apply Continuous.clm_apply _ continuous_const
  apply hc.comp
  exact continuous_const.smul (hh _ _ (by fun_prop) (by fun_prop))

end Wind
end Integrated
end RenewableSelfRevision.Commit
