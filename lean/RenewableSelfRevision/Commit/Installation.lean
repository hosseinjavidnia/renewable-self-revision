import RenewableSelfRevision.Commit.Flight
noncomputable section
namespace RenewableSelfRevision.Commit
open Filter Set Topology RenewableSelfRevision.Learning
open scoped RealInnerProductSpace Classical

open Act RenewableSelfRevision.Predictor
namespace Integrated
variable {R : Design} {D : Instruments} {n : ℕ} {δ : ℝ} {y : Board}

variable {k d : ℝ} {p : Trial}

theorem handoff (hp : (access k d p).passes) (a : ℝ) (ha : 0 ≤ a) :
    let score := fun i => a + (access k d p).overall i
    4/5 < score combined ∧ p.blind < score replace ∧
    score hold < score replace ∧ score replace < score combined ∧
    (access k d p).afterReport replace < (access k d p).afterReport combined := by
  obtain ⟨hb,hc,h₀⟩ := Trial.comparison _ hp
  have he : (access k d p).blind = p.blind := rfl
  rw [he] at hb
  exact ⟨hp.2.2.2.2.1.trans_le (le_add_of_nonneg_left ha),
    hb.trans_le (le_add_of_nonneg_left ha),add_lt_add_left h₀ _,add_lt_add_left hc _,
    hp.2.2.2.1⟩

def Installed (k d : ℝ) (p : Trial) (R : Design) (D : Instruments) (δ : ℝ) (n : ℕ) :=
  ∃ x : Records D n, 0 < mass k d p R x ∧ eligible δ x ∧
    let y := observe R x
    let v := lift (control R y)
    let w := lift (proposal R y)
    let X := pair 50 5
    let F := stored R y
    ready R y ∧ select R y = some combined ∧
    control R y = (0,R.z) ∧ v = P w ∧ w false < 0 ∧ ‖w‖ < 2 ∧
    (F X - F (X+v))/(F X - F (X+w)) ∈ Ioo (1/2:ℝ) 1 ∧
    (∀ C H t, behaviour C H t (X+v) = behaviour C H t X) ∧
    (∀ i, (D.challenge i).value = (access k d p).afterReport i) ∧
    (∀ c, let N := bill D n R
          let m := 8*N
          Chamber.Steps (Line.cap m) Line.feeTable (Line.reserve m (Line.startCell c))
            (((Line.staged c N) ++ Line.expand (Line.startCell c)
              (Line.ready c)).map (Line.liftStep m))
            (Line.reserve m (Line.settled (!c))))

theorem installation {z : ℚ} (hz : z ∈ Ioc (0:ℚ) 1) (ha : δ ∈ Ioc (0:ℝ) 1)
    (hm : 27*δ < 1) :
    ∀ᶠ k : ℕ in atTop, let d := 1/(k:ℝ); let p := Trial.physical k d 50 5 1 d z
    p.passes ∧ Trial.Admissible p ∧ (access k d p).passes ∧
    ∃ (R : Design) (D : Instruments), Calibrated R 2000 z d p D ∧
      ∀ᶠ n : ℕ in atTop, exercised R D δ n ∧ Installed k d p R D δ n := by
  have hz' : (0:ℝ) < z := by exact_mod_cast hz.1
  filter_upwards [simultaneously (W:=2000) le_rfl hz.1 ha hm,
    tendsto_natCast_atTop_atTop.eventually (Trial.sufficient 10 hz'),
    eventually_gt_atTop 0] with k hk hc hk'
  intro d p
  have hk₀ : (0:ℝ) < k := by exact_mod_cast hk'
  have hd : 0 < d := one_div_pos.mpr hk₀
  obtain ⟨hp,hu,R,D,hC,hn⟩ := hk
  refine ⟨hp,hu,hc,R,D,hC,?_⟩
  filter_upwards [hn] with n hh
  obtain ⟨x,hx,hx',h₀,h₁,h₂,_⟩ := hh.2
  obtain ⟨hl,hw,hv,_,_,_,hf,ht⟩ :=
    strict_gain h₀ hC.positive.2.1 (hC.detent.symm ▸ hz)
  refine ⟨hh.1,x,supported hk₀ hd hu _ _ hx,hx',h₀,h₁,h₂,hv.symm,hl,hw,hf,ht,?_,
    fun c => (financed _ _ _ c).2.2.1⟩
  intro i
  rw [access,Trial.common _ (Trial.access_range 10 hk₀ hd).1]
  exact hC.matchU i

end Integrated
end RenewableSelfRevision.Commit
