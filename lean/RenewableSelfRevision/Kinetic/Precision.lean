import RenewableSelfRevision.Kinetic.Tilt

noncomputable section
namespace RenewableSelfRevision.Kinetic.Precision
open Set Real Filter Topology
open scoped Classical

variable {l H ε δ L η J r p : ℝ} {n : ℕ}

theorem roundable (hn : 0 < n) (hp : p ∈ Icc (0:ℝ) 1) :
    ∃ k : ℕ, k ≤ n ∧ |k/(n:ℝ)-p| ≤ 1/(2*n) := by
  have hn' : 0 < (n:ℝ) := by positivity
  have hx : 0 ≤ (n:ℝ)*p + 1/2 := by have := hp.1; positivity
  let k := ⌊(n:ℝ)*p + 1/2⌋₊
  have ht : (k:ℝ) ≤ n*p + 1/2 := Nat.floor_le hx
  have hu : n*p + 1/2 < (k:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨k,?_,?_⟩
  · have he : (k:ℝ) < ↑(n+1 : ℕ) := by
      push_cast
      linarith [mul_le_of_le_one_right hn'.le hp.2]
    exact Nat.le_of_lt_succ (by exact_mod_cast he)
  rw [←div_div,abs_le,←neg_div]
  constructor
  · rw [le_sub_iff_add_le,←le_sub_iff_add_le',←sub_div,le_div_iff₀ hn']
    field_simp
    linarith
  rw [sub_le_iff_le_add,div_le_iff₀ hn']
  field_simp
  linarith

theorem allowance (hη : 0 < η) (hJ : η ≤ J) (hn : 0 < n) :
    1/(2*n) < rad η J n := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : 0 < (n:ℝ) := by positivity
  have ht : 2 < 2*J*n*(n+1)/η := by
    rw [lt_div_iff₀ hη]
    have h₀ := hη.trans_le hJ
    have hu := mul_le_mul_of_nonneg_left hn' h₀.le
    nlinarith [mul_le_mul_of_nonneg_left hn' (mul_pos h₀ hn₀).le]
  have hl : 1/2 ≤ log 2 := by
    have hm := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<(2:ℝ)⁻¹)
    rw [log_inv] at hm
    linarith
  apply lt_sqrt_of_sq_lt
  rw [lt_div_iff₀ (by positivity)]
  exact lt_of_le_of_lt (by field_simp; linarith) (hl.trans_lt (log_lt_log (by norm_num) ht))

structure Choice (H ε δ L η J : ℝ) where
  s : ℚ
  count : ℕ
  high : 0 < H
  err : 0 < ε
  tilt : 0 < (s:ℝ)
  small : (s:ℝ) < ε/(12*H)
  many : 2*H < count
  guard : 12*H*penalty s L/ε < count
  marked : 2*rad η J count < δ
  alpha : 0 < L
  risk : 0 < η
  family : η ≤ J

theorem choose (hh : 0 < H) (he : 0 < ε) (hd : 0 < δ) (hl : 0 < L)
    (hη : 0 < η) (hJ : η ≤ J) :
    Nonempty (Choice H ε δ L η J) := by
  obtain ⟨s,h₁,h₂⟩ := exists_rat_btwn (show 0 < ε/(12*H) by positivity)
  have he' := (vanishes hη hJ).eventually (gt_mem_nhds (half_pos hd))
  have hg := tendsto_natCast_atTop_atTop (R:=ℝ)
  obtain ⟨n,h₃,h₄,h₅⟩ := (he'.and ((hg.eventually (eventually_gt_atTop (2*H))).and
      (hg.eventually (eventually_gt_atTop (12*H*penalty s L/ε))))).exists
  exact ⟨s,n,hh,he,h₁,h₂,h₄,h₅,by linarith,hl,hη,hJ⟩

namespace Choice
variable (C : Choice H ε δ L η J)

theorem pos : 0 < C.count := by
  have he : (0:ℝ) < C.count := by linarith [C.many,C.high]
  exact_mod_cast he

theorem marks (hp : p ∈ Icc (0:ℝ) 1) :
    ∃ k : ℕ, k ≤ C.count ∧
      let y := k/(C.count:ℝ)
      let e := rad η J C.count
      p ∈ Icc (lo y e) (hi y e) ∧ hi y e - lo y e < δ := by
  obtain ⟨k,hk,hf⟩ := roundable C.pos hp
  let y := k/(C.count:ℝ)
  let e := rad η J C.count
  exact ⟨k,hk,clip hp (hf.trans (allowance C.risk C.family C.pos).le),
    (sub_le_sub (min_le_right 1 (y+e)) (le_max_right 0 (y-e))).trans_lt
      ((show y+e-(y-e) = 2*e by ring).trans_lt C.marked)⟩

def spreadSet (l : ℝ) (possible : Set ℝ) :=
  {z | z ∈ Icc l H ∧ ∃ x ∈ possible,
    z*x ∈ Learning.interval C.s L C.count}

theorem narrow {D : Set ℝ} (hl : 0 < l) (hr : r ∈ Icc l H) (hd : D.Nonempty)
    (ha : ∀ A ∈ D, |A-C.count/r| < slack C.s L H) :
    r ∈ C.spreadSet l D ∧ C.spreadSet l D ⊆ Ioo (r-ε/3) (r+ε/3) := by
  have hp := hl.trans_le hr.1
  have hm (x) (hx : x ∈ D) := thin C.tilt hp hr.2 C.many C.small C.err C.guard (ha x hx)
  have hn (x) (hx : x ∈ D) : 0 < x :=
    lt_trans (div_pos (by exact_mod_cast C.pos) (mul_pos (by norm_num) C.high))
      (center C.tilt hp hr.2 C.many (ha x hx)).1
  have hi {x z : ℝ} (hx : x ∈ D) (hz : 0 ≤ z) :
      z*x ∈ Learning.interval C.s L C.count ↔
      left C.s L C.count x ≤ z ∧ z ≤ right C.s L C.count x := by
    simpa [left,right,hz] using Learning.common_rate_iff (k:=z) (b:=0) (s:=C.s)
      (L:=L) (M:=C.count) (hn _ hx)
  constructor
  · obtain ⟨x,hx⟩ := hd
    exact ⟨hr,x,hx,(hi hx hp.le).mpr ⟨(hm _ hx).1.le,(hm _ hx).2.1.le⟩⟩
  rintro z ⟨hz,x,hx,he⟩
  obtain ⟨h₁,h₂⟩ := (hi hx (hl.le.trans hz.1)).mp he
  obtain ⟨h₃,h₄,h₅⟩ := hm x hx
  constructor <;> linarith

theorem width {D : Set ℝ} (hl : 0 < l) (hr : r ∈ Icc l H) (hd : D.Nonempty)
    (ha : ∀ A ∈ D, |A-C.count/r| < slack C.s L H) :
    r ∈ C.spreadSet l D ∧ sSup (C.spreadSet l D) - sInf (C.spreadSet l D) < ε := by
  obtain ⟨he,hb⟩ := C.narrow hl hr hd ha
  have hs : (C.spreadSet l D).Nonempty := ⟨r,he⟩
  refine ⟨he,?_⟩
  have hu := csSup_le hs fun z hz => (hb hz).2.le
  have hd' := le_csInf hs fun z hz => (hb hz).1.le
  linarith [C.err]

end Choice
end RenewableSelfRevision.Kinetic.Precision
