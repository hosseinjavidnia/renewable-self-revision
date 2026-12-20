import RenewableSelfRevision.Commit.Open
noncomputable section
namespace RenewableSelfRevision.Commit
open Filter Set Topology RenewableSelfRevision.Learning
open scoped RealInnerProductSpace Classical

namespace Trial
open Act RenewableSelfRevision.Predictor
variable {X : Type*} {l : Filter X} {q : X → Trial} {p : Trial}
open Real

def rescue (r k h d : ℝ) :=
  exp (-(d*2))*repair r h 2*repair k h 2

def physical (H L r k h d z : ℝ) : Trial :=
  let base := exp (-(d*3))
  let tx := base*repair H 1 1
  ⟨repair H 1 1,repair L 1 1,repair H 1 1,repair L 1 1,
   exp (-d),base,tx,exp (-d),rescue r k h d,rescue r (k+z) h d⟩

theorem rescue_limit {r k h d : X → ℝ} {a b c e : ℝ}
    (hr : Tendsto r l (𝓝 a)) (hk : Tendsto k l (𝓝 b))
    (hh : Tendsto h l (𝓝 c)) (hd : Tendsto d l (𝓝 e))
    (ha : 0 < a+c) (hb : 0 < b+c) :
    Tendsto (fun x => rescue (r x) (k x) (h x) (d x)) l (𝓝 (rescue a b c e)) :=
  (((hd.mul_const 2).neg.rexp).mul (repair_tendsto hr hh (tendsto_const_nhds (x:=(2:ℝ))) ha)).mul
    (repair_tendsto hk hh (tendsto_const_nhds (x:=(2:ℝ))) hb)

theorem vary {H L r k h d z : X → ℝ} {A B a b c e f : ℝ}
    (hH : Tendsto H l (𝓝 A)) (hL : Tendsto L l (𝓝 B))
    (hr : Tendsto r l (𝓝 a)) (hk : Tendsto k l (𝓝 b))
    (hh : Tendsto h l (𝓝 c)) (hd : Tendsto d l (𝓝 e)) (hz : Tendsto z l (𝓝 f))
    (hA : 0 < A) (hB : 0 < B) (ha : 0 < a+c) (hb : 0 < b+c) (hf : 0 < b+f+c) :
    Near (fun x => physical (H x) (L x) (r x) (k x) (h x) (d x) (z x))
      l (physical A B a b c e f) := by
  have hi := repair_tendsto hH tendsto_const_nhds
    (tendsto_const_nhds (x:=(1:ℝ))) (show 0 < A+1 by linarith)
  have lo := repair_tendsto hL tendsto_const_nhds
    (tendsto_const_nhds (x:=(1:ℝ))) (show 0 < B+1 by linarith)
  have idle := (hd.mul_const 3).neg.rexp
  have hx := idle.mul hi
  exact ⟨hi,lo,hi,lo,hd.neg.rexp,idle,hx,hd.neg.rexp,rescue_limit hr hk hh hd ha hb,
    rescue_limit hr (hk.add hz) hh hd ha hf⟩

theorem approaching (z : ℝ) (hz : 0 < z) :
    Near (fun n : ℝ => physical n (1/n) 50 5 1 (1/n) z) atTop
      (ideal (rescue 50 5 1 0) (rescue 50 (5+z) 1 0)) := by
  have hs : Tendsto (fun n : ℝ => 1/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hi := repair_large (h:=1) (t:=1) zero_le_one zero_lt_one
  have hl := repair_tendsto hs tendsto_const_nhds (tendsto_const_nhds (x:=(1:ℝ)))
    (show (0:ℝ) < 0+1 by norm_num)
  rw [repair_zero] at hl
  have he := hs.neg.rexp
  have idle := (hs.mul_const 3).neg.rexp
  have hx := idle.mul hi
  simp only [neg_zero,exp_zero,zero_mul,one_mul] at he hx idle
  exact ⟨hi,hl,hi,hl,he,idle,hx,he,
    rescue_limit tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds hs
      (by norm_num) (by norm_num),
    rescue_limit tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds hs
      (by norm_num) (by linarith)⟩

theorem attainable {z : ℝ} (hz : 0 < z) :
    ∀ᶠ n : ℝ in atTop, 1 < n ∧ 999/1000 < exp (-(1/n*2)) ∧
      (physical n (1/n) 50 5 1 (1/n) z).passes := by
  have hs : Tendsto (fun n : ℝ => 1/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have ht := (hs.mul_const 2).neg.rexp
  simp only [zero_mul,neg_zero,exp_zero] at ht
  have h1 := (repair_range (k:=50) (h:=1) (t:=2) (by norm_num) zero_le_one (by norm_num)).1
  have h2 := (repair_range (k:=5) (h:=1) (t:=2) (by norm_num) zero_le_one (by norm_num)).1
  have ha : 4/5 < rescue 50 5 1 0 := by
    simp [rescue]
    linarith [high_repair,mul_pos h1 h2]
  have hb : rescue 50 5 1 0 < rescue 50 (5+z) 1 0 :=
    mul_lt_mul_of_pos_left (repair_strict (by norm_num) zero_le_one (by norm_num)
      (by linarith)) (mul_pos (exp_pos _) h1)
  exact (eventually_gt_atTop 1).and ((ht.eventually
    (lt_mem_nhds (show (999:ℝ)/1000 < 1 by norm_num))).and
      ((approaching z hz).stable (strict ha hb)))

end Trial
end RenewableSelfRevision.Commit
