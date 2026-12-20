import RenewableSelfRevision.Commit.Committee
noncomputable section
namespace RenewableSelfRevision.Commit
open Filter Set Topology RenewableSelfRevision.Learning
open scoped RealInnerProductSpace Classical

open Act RenewableSelfRevision.Predictor
namespace Integrated


theorem calibrated {d δ : ℝ} {p : Trial} {W : ℕ} (hw : 2000 ≤ W)
    (hd : d ∈ Ioo (0:ℝ) 1) (hc : Anchor.upright (Real.exp (-(d*2))))
    (hu : Trial.Admissible p) (hp : p.passes) (ha : δ ∈ Ioc (0:ℝ) 1) (z : ℚ) :
    ∃ (R : Design) (D : Instruments), Calibrated R W z d p D ∧
        ∀ᶠ n : ℕ in atTop, exercised R D δ n := by
  obtain ⟨s,a,b,hs,ha',hb,v,hv,hv'⟩ := Anchor.license hc ha
  obtain ⟨c,hc',_,q,hq,hq'⟩ := Trial.calibrate hu hp ha
  have hm := sub_pos.mpr (Trial.conditional hu hold).2
  obtain ⟨t,e,h,r,ht,he,hh,hr,k,hk,E,hE,hk'⟩ := Axis.issued hw hd hm ha
  let R : Design := ⟨W,z,t,e,h,r,k,s,a,b,v,c,q⟩
  let D : Instruments := ⟨E,Anchor.apparatus hc s,Trial.test hu⟩
  refine ⟨R,D,⟨hw,rfl,rfl,⟨ht,he,hh,hr⟩,⟨?_,ha',hb,hc'⟩,⟨hk,hv,hq⟩,hE,
      Anchor.sense hc s,fun i => Trial.hit _ (Ioo_subset_Icc_self (Trial.conditional hu i))⟩,?_⟩
  · exact_mod_cast (show (0:ℝ) < s from hs.1)
  filter_upwards [hv',hq',hk'] with n hx hy hz
  intro x hvx y
  have fa := hx.2.2 x.v hvx.2.1
  have fr := hy x.u hvx.2.2
  have fw := (hz x.j hvx.1).2 _ fr.2
  have hready : ready R y := ⟨fa.1,fw.1⟩
  exact ⟨hready,Trial.selected (paid:=fun i => i = combined → ready R y) hp
    (fun _ => hready) fr.1,fw.2 z⟩

def applied (p : Trial) (D : Instruments) (R : Design) (δ : ℝ) (n : ℕ) :=
  ∃ x : Records D n, 0 < volume x ∧ eligible δ x ∧
  ready R (observe R x) ∧ select R (observe R x) = some combined ∧
  control R (observe R x) = (0,R.z) ∧
  p.blind < p.overall replace ∧ p.overall replace < p.overall combined ∧
  p.afterReport replace < p.afterReport combined

theorem simultaneously {W : ℕ} {z : ℚ} {δ : ℝ}
    (hw : 2000 ≤ W) (hz : 0 < z) (ha : δ ∈ Ioc (0:ℝ) 1) (hm : 27*δ < 1) :
    ∀ᶠ k : ℕ in atTop, let d := 1/(k:ℝ); let p := Trial.physical k d 50 5 1 d z
    p.passes ∧ Trial.Admissible p ∧
    ∃ (R : Design) (D : Instruments), Calibrated R W z d p D ∧
      ∀ᶠ n : ℕ in atTop, exercised R D δ n ∧ applied p D R δ n := by
  have hz' : (0:ℝ) < z := by exact_mod_cast hz
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (Trial.attainable hz')] with k hk
  intro d p
  have hk' : (1:ℝ) < k := hk.1
  have hk₀ : (0:ℝ) < k := by linarith
  have hd : d ∈ Ioo (0:ℝ) 1 :=
    ⟨one_div_pos.mpr hk₀,(div_lt_one hk₀).mpr hk'⟩
  have hu : Trial.Admissible p := Trial.admissible hk₀ hd.1 (by norm_num) (by norm_num)
    zero_lt_one hd.1 hz'
  have hc : Anchor.upright (Real.exp (-(d*2))) :=
    ⟨hk.2.1,(Trial.laplace (mul_nonneg hd.1.le (by norm_num : (0:ℝ) ≤ 2))).2⟩
  obtain ⟨R,D,hC,hn⟩ := calibrated hw hd hc hu hk.2.2 ha z
  refine ⟨hk.2.2,hu,R,D,hC,?_⟩
  filter_upwards [hn,eventually_gt_atTop 0] with n he hp
  obtain ⟨x,hx,hx'⟩ := support D ha hm hp
  obtain ⟨h0,h1,h2⟩ := he x hx
  obtain ⟨h3,h4,_⟩ := Trial.comparison p hk.2.2
  exact ⟨he,x,hx',hx,h0,h1,h2,h3,h4,hk.2.2.2.2.2.1⟩

end Integrated
end RenewableSelfRevision.Commit
