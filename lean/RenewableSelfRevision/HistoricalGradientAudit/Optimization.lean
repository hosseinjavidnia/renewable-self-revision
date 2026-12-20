import RenewableSelfRevision.HistoricalGradientAudit.Batch
import RenewableSelfRevision.HistoricalFormation.Windows

noncomputable section
namespace RenewableSelfRevision.HistoricalGradientAudit
open Real Set RenewableSelfRevision.HistoricalFormation

variable {D P B C G w n s x y z : ℝ} {S : Set ℕ}

theorem separatedIff (hn : 0 < n) (hc : 0 ≤ C) :
    2*(B+C/√n) < G ↔ 2*B < G ∧ (2*C/(G-2*B))^2 < n := by
  refine ⟨required hn hc,?_⟩
  rintro ⟨hb,hk⟩
  have hh := sub_pos.mpr hb
  have hu : 2*C/(G-2*B) < √n := by
    have := sqrt_pos_of_pos hn
    nlinarith [sq_sqrt hn.le]
  have hv := (div_lt_iff₀ hh).mp hu
  have hm : C/√n < G/2-B := (div_lt_iff₀ (sqrt_pos_of_pos hn)).mpr (by linarith)
  linarith

theorem workCases (hw : 0 ≤ w) :
    n*w < G ↔ (w=0 ∧ 0 < G) ∨ (0 < w ∧ n < G/w) := by
  rcases hw.eq_or_lt with h|h
  · simp [← h]
  simp [h,h.ne',lt_div_iff₀ h]

theorem widthFormula {I D : Type*} [Fintype I] [Fintype D]
    {n : ℕ} {a b σ : ℝ}
    (hl : 0 ≤ 2*log (2*(Fintype.card I*Fintype.card D:ℝ)/a)) :
    scale I D*(b+σ*width I D n a) =
      scale I D*b+scale I D*σ*√(2*log (2*(Fintype.card I*Fintype.card D:ℝ)/a))/√n := by
  rw [width,radius,Fintype.card_prod,Nat.cast_mul,sqrt_div hl]
  ring

theorem cube (hz : 0 ≤ z) : (z ^ ((1:ℝ)/3))^3 = z := by
  rw [← rpow_mul_natCast hz]
  norm_num

def cost (D P n : ℝ) := D*n+2*P/√n

theorem effortCost (hn : 0 ≤ n) : effort D P (√n) = cost D P n := by
  rw [effort,cost,sq_sqrt hn]

theorem continuousBest (hD : 0 < D) (hP : 0 < P) (hn : 0 < n) :
    let a := (P/D)^((2:ℝ)/3)
    cost D P a = 3*(D*P^2)^((1:ℝ)/3) ∧ cost D P a ≤ cost D P n ∧
      (cost D P a = cost D P n ↔ n = a) := by
  let r := (P/D)^((1:ℝ)/3)
  have hr : 0 < r := by unfold r; positivity
  have hp : P = D*r^3 := by unfold r; rw [cube (by positivity),mul_div_cancel₀ _ hD.ne']
  have hx : (P/D)^((2:ℝ)/3) = r^2 := by
    unfold r
    rw [← rpow_mul_natCast (by positivity)]
    norm_num
  have hm := optimum hD hr hp (sqrt_pos_of_pos hn)
  dsimp only
  rw [hx,← effortCost (sq_nonneg _),sqrt_sq hr.le,← effortCost hn.le]
  refine ⟨?_,hm.2.1,?_⟩
  · have hf : 0 < effort D P r := by unfold effort; positivity
    apply (pow_left_inj₀ hf.le (by positivity) (show (3:ℕ) ≠ 0 by decide)).mp
    rw [hm.1,mul_pow,cube (by positivity)]
    ring
  rw [hm.2.2]
  constructor
  · intro h
    rw [← h,sq_sqrt hn.le]
  intro h; rw [h,sqrt_sq hr.le]

def Left (S : Set ℕ) (a : ℝ) (i : ℕ) :=
  i ∈ S ∧ (i:ℝ) ≤ a ∧ ∀ j ∈ S, (j:ℝ) ≤ a → j ≤ i

def Right (S : Set ℕ) (a : ℝ) (i : ℕ) :=
  i ∈ S ∧ a ≤ (i:ℝ) ∧ ∀ j ∈ S, a ≤ (j:ℝ) → i ≤ j

theorem hasLeft (h : ∃ n ∈ S, (n:ℝ) ≤ x) : ∃ i, Left S x i := by
  classical
  let p := fun i : ℕ => i ∈ S ∧ (i:ℝ) ≤ x
  obtain ⟨k,hk,hx⟩ := h
  have hr : p (Nat.findGreatest p ⌊x⌋₊) := Nat.findGreatest_spec (Nat.le_floor hx) ⟨hk,hx⟩
  exact ⟨_,hr.1,hr.2,fun j hj h => Nat.le_findGreatest (Nat.le_floor h) ⟨hj,h⟩⟩

theorem hasRight (h : ∃ n ∈ S, x ≤ (n:ℝ)) : ∃ i, Right S x i := by
  classical
  have hh := Nat.find_spec h
  exact ⟨_,hh.1,hh.2,fun j hj hv => Nat.find_min' h ⟨hj,hv⟩⟩

theorem nearest (hD : 0 < D) (hs : 0 < s) (hP : P = D*s^3)
    (hS : ∀ i ∈ S, 0 < (i:ℝ)) {k : ℕ} (hk : k ∈ S) :
    ∃ i, (Left S (s^2) i ∨ Right S (s^2) i) ∧ cost D P i ≤ cost D P k := by
  have hp := hS k hk
  rcases le_total (k:ℝ) (s^2) with h|h
  · obtain ⟨i,hi⟩ := hasLeft (S:=S) ⟨k,hk,h⟩
    refine ⟨i,Or.inl hi,?_⟩
    rcases (hi.2.2 k hk h).eq_or_lt with hki|hki
    · exact le_of_eq (by rw [hki])
    rw [← effortCost (hS i hi.1).le,← effortCost hp.le]
    exact (down hD hs hP (sqrt_pos_of_pos hp) (sqrt_lt_sqrt hp.le (by exact_mod_cast hki))
      (Real.sqrt_le_iff.mpr ⟨hs.le,hi.2.1⟩)).le
  obtain ⟨i,hi⟩ := hasRight (S:=S) ⟨k,hk,h⟩
  refine ⟨i,Or.inr hi,?_⟩
  rcases (hi.2.2 k hk h).eq_or_lt with hik|hik
  · exact le_of_eq (by rw [hik])
  have hi0 := (hS i hi.1).le
  rw [← effortCost hi0,← effortCost hp.le]
  exact (up hD hs hP ((Real.le_sqrt hs.le hi0).mpr hi.2.1)
    (sqrt_lt_sqrt hi0 (by exact_mod_cast hik))).le

theorem integerBest (hD : 0 < D) (hs : 0 < s) (hP : P = D*s^3)
    (hS : ∀ i ∈ S, 0 < (i:ℝ)) (h : S.Nonempty) :
    ∃ i ∈ S, (Left S (s^2) i ∨ Right S (s^2) i) ∧ ∀ k ∈ S, cost D P i ≤ cost D P k := by
  let T := {i | Left S (s^2) i ∨ Right S (s^2) i}
  have hone : (setOf (Left S (s^2))).Subsingleton :=
    fun _ ha _ hb => le_antisymm (hb.2.2 _ ha.1 ha.2.1) (ha.2.2 _ hb.1 hb.2.1)
  have htwo : (setOf (Right S (s^2))).Subsingleton :=
    fun _ ha _ hb => le_antisymm (ha.2.2 _ hb.1 hb.2.1) (hb.2.2 _ ha.1 ha.2.1)
  have hf : T.Finite := hone.finite.union htwo.finite
  obtain ⟨k,hk⟩ := h
  obtain ⟨i,hi,_⟩ := nearest hD hs hP hS hk
  obtain ⟨j,hj,hb⟩ := hf.exists_minimalFor (fun i : ℕ => cost D P i) T ⟨i,hi⟩
  change Left S (s^2) j ∨ Right S (s^2) j at hj
  refine ⟨j,hj.elim (fun h => h.1) (fun h => h.1),hj,fun l hl => ?_⟩
  obtain ⟨i,hi,hle⟩ := nearest hD hs hP hS hl
  exact le_trans (le_of_not_gt fun h => h.not_ge (hb hi h.le)) hle

theorem inclusive {N : ℕ} (hN : 1 < N) : cost 1 1 1 < cost 1 1 N := by
  have hp : (1:ℝ) < N := by exact_mod_cast hN
  rw [← effortCost zero_le_one,← effortCost (zero_le_one.trans hp.le),sqrt_one]
  exact up zero_lt_one zero_lt_one (by norm_num) le_rfl (by simpa using sqrt_lt_sqrt zero_le_one hp)

theorem noWear (hp : 0 < P) (hx : 0 < x) (h : x < y) : cost 0 P y < cost 0 P x := by
  simp only [cost,zero_mul,zero_add]
  exact div_lt_div_of_pos_left (by positivity) (sqrt_pos_of_pos hx) (sqrt_lt_sqrt hx.le h)

theorem noMinimum (hp : 0 < P) (hS : ∀ i ∈ S, 0 < (i:ℝ))
    (hu : ∀ i, ∃ j ∈ S, i < j) : ¬∃ i ∈ S, ∀ j ∈ S, cost 0 P i ≤ cost 0 P j := by
  rintro ⟨i,hi,h⟩
  obtain ⟨j,hj,hij⟩ := hu i
  exact (noWear hp (hS i hi) (by exact_mod_cast hij : (i:ℝ) < j)).not_ge (h j hj)

theorem noUncertainty (hd : 0 ≤ D) (h : x ≤ y) : cost D 0 x ≤ cost D 0 y := by
  simpa [cost] using mul_le_mul_of_nonneg_left h hd

theorem capBest (hp : 0 < P) (hS : ∀ i ∈ S, 0 < (i:ℝ))
    {i : ℕ} (hm : IsGreatest S i) :
    ∀ j ∈ S, cost 0 P i ≤ cost 0 P j := by
  intro j hj
  rcases (hm.2 hj).eq_or_lt with h|h
  · rw [h]
  exact (noWear hp (hS j hj) (by exact_mod_cast h)).le

theorem floorBest (hd : 0 ≤ D) (hS : S.Nonempty) :
    ∃ i ∈ S, ∀ j ∈ S, cost D 0 i ≤ cost D 0 j := by
  classical
  exact ⟨_,Nat.find_spec hS,fun j hj => noUncertainty hd (by exact_mod_cast Nat.find_min' hS hj)⟩

open Filter Topology in
theorem noWearLimit (P : ℝ) : Tendsto (fun n : ℕ => cost 0 P n) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop ⌈b^2⌉₊] with n hn
    have hh := Nat.le_ceil (b^2)
    have he : b^2 ≤ (n:ℝ) := hh.trans (by exact_mod_cast hn)
    exact le_trans (le_abs_self b) (by simpa only [Real.sqrt_sq_eq_abs] using sqrt_le_sqrt he)
  simpa [cost] using ht.const_div_atTop (2*P)

end RenewableSelfRevision.HistoricalGradientAudit
