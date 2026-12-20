import RenewableSelfRevision.Ensemble.Trig

noncomputable section
namespace RenewableSelfRevision.Ensemble.Stationary
open Multiplier Robin Filter Real Set Topology

def d : ℝ := 0.416784/0.656784
def omega : ℝ := 0.415872/0.833568
def x : ℝ := d*(1-d)*omega^2 / (2*(d*(omega*(1-omega))+d*(1-d)*omega^2))

theorem input : x ∈ Ioo (0.13338:ℝ) 0.13339 := by norm_num [x,d,omega]
theorem price : 1/x-1 ∈ Icc (6.49720526:ℝ) 6.49720527 := by norm_num [x,d,omega]

def a := π/2+0.0873100
def b := π/2+0.0873101

theorem endpoints : a ∈ Ioo (π/2) π ∧ a ∈ Icc (1.6581063267:ℝ) 1.6581063269 ∧
    b ∈ Ioo (π/2) π ∧ b ∈ Icc (1.6581064267:ℝ) 1.6581064269 := by
  unfold a b
  simp only [mem_Ioo,mem_Icc]
  constructor <;> repeat' first | constructor | linarith [pi_gt_d20,pi_lt_d20]

set_option maxHeartbeats 800000 in
theorem interval : beta a ∈ Icc (0.1451382489:ℝ) 0.1451382491 ∧
    beta b ∈ Icc (0.1451384247:ℝ) 0.1451384250 := by
  constructor
  · exact point (by norm_num) (by norm_num) endpoints.2.1 (by norm_num [S])
      (by norm_num [C]) (by norm_num [S,C]) (by norm_num [S,C])
  exact point (by norm_num) (by norm_num) endpoints.2.2.2 (by norm_num [S])
    (by norm_num [C]) (by norm_num [S,C]) (by norm_num [S,C])

theorem bracket : (1/x-1)*load a < 1 ∧ 1 < (1/x-1)*load b := by
  obtain ⟨_,⟨ha,_⟩,_,⟨hb,hb'⟩⟩ := endpoints
  obtain ⟨⟨he,hf⟩,⟨hg,_⟩⟩ := interval
  obtain ⟨hu,hv⟩ := price
  have ha' : 0 < a := by linarith
  have he' : 0 < beta a := by linarith
  have hb'' : 0 < b := by linarith
  have hg' : 0 < beta b := by linarith
  constructor
  · refine lt_of_le_of_lt (b := 6.49720527*(0.1451382491+
      (1+0.1451382491)*(0.1451382491/1.6581063267)^2)) ?_ (by norm_num)
    unfold load
    gcongr
  refine lt_of_lt_of_le (b := 6.49720526*(0.1451384247+
    (1+0.1451384247)*(0.1451384247/1.6581064269)^2)) (by norm_num) ?_
  unfold load
  gcongr

theorem max_root : ∃ k ∈ Ioo (1.6581063:ℝ) 1.6581065,
    (1/x-1)*load k = 1 ∧ K x = k^2-(1/x-1)*beta k^2 ∧
    (∀ z ∈ Ioo (π/2) π, (1/x-1)*load z = 1 → z = k) ∧
    k ∈ Icc (1.6581063267:ℝ) 1.6581064269 ∧
    beta k ∈ Icc (0.1451382489:ℝ) 0.1451384250 := by
  obtain ⟨k,hk,hg,he,hu⟩ := optimum (x:=x) (by norm_num [x,d,omega])
  have hp : 0 < 1/x-1 := by linarith [price.1]
  obtain ⟨ha,⟨hal,_⟩,hb,⟨_,hbr⟩⟩ := endpoints
  have hi := (load_strict.lt_iff_lt ha hk).mp
    ((mul_lt_mul_iff_right₀ hp).mp (bracket.1.trans_eq hg.symm))
  have hj := (load_strict.lt_iff_lt hk hb).mp
    ((mul_lt_mul_iff_right₀ hp).mp (hg.trans_lt bracket.2))
  refine ⟨k,⟨by linarith,by linarith⟩,hg,he,hu,⟨hal.trans hi.le,hj.le.trans hbr⟩,
    interval.1.1.trans (beta_mono (branch ha).2 (branch hk).2 hi).le,
    (beta_mono (branch hk).2 (branch hb).2 hj).le.trans interval.2.2⟩

def turn := d*(1-d)*K x
def fresh := d*(1-d)*π^2/4

theorem readings : turn ∈ Ioo (0.6057946:ℝ) 0.6057949 ∧
    fresh ∈ Ioo (0.5721592:ℝ) 0.5721593 ∧ turn-fresh ∈ Ioo (0.033635:ℝ) 0.033645 := by
  obtain ⟨k,_,_,he,_,⟨hk,hk'⟩,⟨hb,hb'⟩⟩ := max_root
  obtain ⟨hp,hp'⟩ := price
  have h1 : 0 < k := by linarith
  have h2 : 0 < beta k := by linarith
  have h3 : 0 < 1/x-1 := by linarith
  have hs : d*(1-d) > 0 := by norm_num [d]
  have ht : turn ∈ Ioo (0.6057946:ℝ) 0.6057949 := by
    rw [turn,he]
    constructor
    · refine lt_of_lt_of_le (b:=d*(1-d)*(1.6581063267^2-6.49720527*0.1451384250^2))
        (by norm_num [d]) (mul_le_mul_of_nonneg_left ?_ hs.le)
      gcongr
    refine lt_of_le_of_lt (b:=d*(1-d)*(1.6581064269^2-6.49720526*0.1451382489^2))
      (mul_le_mul_of_nonneg_left ?_ hs.le) (by norm_num [d])
    gcongr
  have hf : fresh ∈ Ioo (0.5721592:ℝ) 0.5721593 := by
    unfold fresh
    constructor
    · refine lt_trans (b:=d*(1-d)*3.14159265358979323846^2/4) (by norm_num [d]) ?_
      gcongr
      exact pi_gt_d20
    refine lt_trans (b:=d*(1-d)*3.14159265358979323847^2/4) ?_ (by norm_num [d])
    gcongr
    exact pi_lt_d20
  exact ⟨ht,hf,by constructor <;> linarith [ht.1,ht.2,hf.1,hf.2]⟩

end RenewableSelfRevision.Ensemble.Stationary
