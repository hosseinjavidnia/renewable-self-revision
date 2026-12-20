import RenewableSelfRevision.Commissioning.Theorem

noncomputable section
namespace RenewableSelfRevision.CommissioningExtra
open Filter Set Real MeasureTheory Finset RenewableSelfRevision.Learning RenewableSelfRevision.Formation RenewableSelfRevision.Recovery
open RenewableSelfRevision.Recovery.Tape RenewableSelfRevision.Commissioning RenewableSelfRevision.Commit
open scoped ENNReal Classical
local instance : DecidableEq Index := fun _ _ => Classical.propDecidable _

variable {α r : ℝ} {Ω : Type} [Fintype Ω] {I : Type} [Fintype I]

/-- Every scalar channel has its own trial law. All trial vectors can
be read from the same history and need not be mutually independent. -/
theorem simultaneous {n : ℕ} (p : Ω → ℝ) (hp : RenewableSelfRevision.Predictor.Law p)
    (D : I → Device) (X : Ω → Data D n)
    (marginal : ∀ i (f : (Fin n → (D i).S) → ℝ),
      ∑ w, p w * f (X w i) = ∑ z, (D i).probability z * f z)
    (hn : 0 < n) (ha : α/148 ∈ Ioc (0:ℝ) 1)
    (cap : (Fintype.card I : ℝ) ≤ 148*n*((n:ℝ)+1)) :
    (∑ w, if covered D (α/148) (X w) then p w else 0) ∈ Icc (1-α) 1 := by
  let δ := α/148
  let R := δ/((n:ℝ)*(n+1))
  let good := fun i (z : Fin n → (D i).S) => |(D i).average z-(D i).value| ≤ radius δ n
  let bad := fun i w => if good i (X w i) then 0 else p w
  have hb (i : I) : ∑ w, bad i w ≤ R := by
    have hm := marginal i (fun z => if good i z then 1 else 0)
    simp only [mul_ite,mul_one,mul_zero] at hm
    have hc : 1-R ≤ ∑ w, if good i (X w i) then p w else 0 :=
      ((D i).coverage hn ha).trans_eq hm.symm
    have ht : (∑ w, bad i w) + (∑ w, if good i (X w i) then p w else 0) = 1 := by
      rw [←sum_add_distrib,←hp.sum]
      apply sum_congr rfl
      intro w _
      simp only [bad]
      split <;>simp
    linarith
  have hz : (Fintype.card I:ℝ)*R ≤ α := by
    have hα : 0 < α := by linarith [ha.1]
    unfold R δ
    rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right cap hα.le]
  have ht : (∑ w, ∑ i, bad i w) ≤ α := by
    rw [sum_comm]
    refine (sum_le_sum (fun i _ => hb i)).trans ?_
    simpa using hz
  refine ⟨?_,(sum_le_sum (fun w _ => ?_)).trans_eq hp.sum⟩
  · have hh : 1 ≤ (∑ w, if covered D (α/148) (X w) then p w else 0) +
        ∑ w, ∑ i, bad i w := by
      rw [←sum_add_distrib,←hp.sum]
      apply sum_le_sum
      intro w _
      have hnn (i : I) (_ : i ∈ (univ : Finset I)) : 0 ≤ bad i w := by
        unfold bad
        split
        · exact le_rfl
        exact hp.nn _
      split
      · exact le_add_of_nonneg_right (sum_nonneg hnn)
      next h =>
        obtain ⟨i,hi⟩ := not_forall.mp (show ¬ ∀ i, good i (X w i) from h)
        simpa [bad,hi] using single_le_sum hnn (mem_univ i)
    linarith
  split
  · exact le_rfl
  exact hp.nn _

theorem size (ha : α ∈ Ioc (0:ℝ) 1) (hr : 0 < r) (m : ℕ) :
    ∃ c : Cost α r, m ≤ c.n ∧ (m:ℝ) ≤ 148*c.n*((c.n:ℝ)+1) := by
  have h : α/148 ∈ Ioc (0:ℝ) 1 := ⟨by linarith [ha.1],by linarith [ha.2]⟩
  obtain ⟨q,hq,hn⟩ := Axis.accuracy (r:=min 0.04 (r/20)) (by positivity) h
  obtain ⟨n,h₁,h₂⟩ := ((eventually_gt_atTop m).and hn).exists
  refine ⟨⟨q,n,hq,by omega,h,h₂⟩,h₁.le,?_⟩
  change (m:ℝ) ≤ 148*n*((n:ℝ)+1)
  have he : (m:ℝ) ≤ n := by exact_mod_cast h₁.le
  nlinarith

/-- Extra serial trials increase the number of frames. The common
service payment and W-relative feasibility test use the adjusted count. -/
theorem extra_frames (c : Cost α r) (l n P j k K e : ℕ)
    (h : Design.cost (mark c (l+e) n P k) 1 (2*j) K < K.sqrt) :
    let D := padding n P j K
    0 < D ∧ (frames c l k + e)*D < K.sqrt ∧ D ≤ K ∧
    ∀ a ≤ 1+74*c.n+5*k+l+e, a*D+D ≤ K := by
  intro D
  obtain ⟨hp,hh,hd,hf,_⟩ := payment c h
  refine ⟨hp,?_,hd,?_⟩
  · rw [show frames c l k + e = (1+74*c.n+5*k+(l+e))+1 by unfold frames;omega,
      add_mul,one_mul]
    exact hh
  rw [Nat.add_assoc]
  exact hf

variable {i : Plant} {ε τ : ℝ} {n : ℕ} (d : Desk i n ε α τ)
    {g : Pace.Setup n ε α τ} (f : Initial.Fixture g)

def debit (a₀ : ℝ) (s : Bool) (l k : ℕ) (T β : ℝ) (x : d.Cache) :=
  let v := d.applicant s l x
  let a := (f.bank i k).prob.real (f.credit i k)
  v*(1-a)+v*a*(1-exp (-(β*T))*a₀)

theorem support_mass {a₀ : ℝ} (hv : a₀ ∈ Icc (1-α) 1) (s : Bool) (l : ℕ)
    {k : ℕ} (hk : 0 < k) (hw : radius α k < f.threshold)
    {T β : ℝ} (ht : 0 < T) (hr : 0 < β) (h0 : β*T = 0.0005) :
    let a := (f.bank i k).prob.real (f.credit i k)
    let L := debit d f a₀ s l k T β
    d.Support s l L ∧ ∀ x, d.startRow s l L x =
      d.applicant s l x*a*exp (-(β*T))*a₀ := by
  intro a L
  let p := exp (-(β*T))
  let lost := fun x => d.applicant s l x*a*(1-p*a₀)
  have hp : 0 ≤ a := measureReal_nonneg
  have he : a ≤ 1 := measureReal_le_one
  have hu : p ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_pos hr ht).le)
  have hb : 0 ≤ p := (exp_pos _).le
  have ha : α ≤ 0.0005 := by linarith [d.small.2,d.share.2]
  have hh : 0 ≤ a₀ := by linarith [hv.1]
  have hj : 0 ≤ 1-p*a₀ := sub_nonneg.mpr (mul_le_one₀ hu hh hv.2)
  have hd : 1-p*a₀ ≤ 0.001 := by
    have hl : 1-0.0005 ≤ p := by unfold p;linarith [add_one_le_exp (-(β*T))]
    linarith [mul_le_mul hl (show 1-0.0005 ≤ a₀ by linarith [hv.1])
      (by norm_num) hb]
  have hl (x) : lost x ∈ Icc 0 (d.applicant s l x*a) :=
    ⟨mul_nonneg (mul_nonneg measureReal_nonneg hp) hj,
      mul_le_of_le_one_right (mul_nonneg measureReal_nonneg hp) (by linarith)⟩
  have hs : ∑ x, lost x ≤ 0.001 := by
    have h : (d.slate s l).real univ ≤ 1 := by
      simpa [measureReal_def] using ENNReal.toReal_mono (by finiteness) (d.slate_bounds s l).1
    unfold lost
    rw [←sum_mul,←sum_mul,d.applicants]
    exact (mul_le_of_le_one_left hj (mul_le_one₀ h hp he)).trans hd
  obtain ⟨hu',hb'⟩ := d.backed f hk hw lost hl hs
  refine ⟨hu',fun x => ?_⟩
  exact (hb' x).trans (by unfold lost a p;ring)

theorem register (p : Ω → ℝ) (hp : RenewableSelfRevision.Predictor.Law p)
    (A : Bank) (c : Cost α r) (D : I → Device) (X : Ω → Data D c.n)
    (hm : ∀ i (f : (Fin c.n → (D i).S) → ℝ),
      ∑ w, p w * f (X w i) = ∑ z, (D i).probability z * f z)
    (cap : (Fintype.card I : ℝ) ≤ 148*c.n*((c.n:ℝ)+1))
    (Y : Ω → History A c.n)
    (proj : ∀ w, covered D (α/148) (X w) → sound A (α/148) (Y w))
    {s old : Bool} (l : ℕ) {k : ℕ} (hk : 0 < k) (hw : radius α k < f.threshold)
    {T β : ℝ} (ht : 0 < T) (hr : 0 < β) (h0 : β*T = 0.0005)
    {F : Index → ℝ} (he : r ≤ 0.005) (h : close A r F) (hi : located i s F)
    (ho : i = .exchange → old = s) :
    let a := (f.bank i k).prob.real (f.credit i k)
    let wgt := fun w => if covered D (α/148) (X w) then p w else 0
    let L := debit d f (∑ w, wgt w) s l k T β
    d.Support s l L ∧
    ∀ (x : d.Cache) (V : Ω → ℝ) (v : ℝ),
      (∀ w, covered D (α/148) (X w) → V w = v) →
      (∑ w, wgt w *
        (d.applicant (install i old (read A c.q (Y w))) l x*a*exp (-(β*T))*V w)) =
          d.startRow s l L x*v := by
  intro a wgt L
  have hc := simultaneous p hp D X hm c.hn c.ha cap
  obtain ⟨hs,hx⟩ := support_mass d f hc s l hk hw ht hr h0
  refine ⟨hs,?_⟩
  intro x V v hv
  rw [hx,mul_sum,sum_mul]
  apply sum_congr rfl
  intro w _
  by_cases hh : covered D (α/148) (X w)
  · rw [installed he h c (proj w hh) hi old ho,hv w hh]
    unfold wgt a
    ring
  simp [wgt,hh]

end RenewableSelfRevision.CommissioningExtra





namespace RenewableSelfRevision.CommissioningExtra
open RenewableSelfRevision.Commissioning RenewableSelfRevision.Commit

/-- Literal inclusion of all 148 old readings as separate coordinates.
One physical measurement can supply multiple entries of this vector. -/
def extend (A : Bank) {J : Type} (R : J → Device) : Index ⊕ Index ⊕ J → Device
  | .inl i => values A i
  | .inr (.inl i) => flags A i
  | .inr (.inr j) => R j

def record {A : Bank} {J : Type} {R : J → Device} {n : ℕ}
    (y : History A n) (z : Data R n) : Data (extend A R) n
  | .inl i => y i
  | .inr (.inl i) => y i
  | .inr (.inr j) => z j

theorem projection {A : Bank} {J : Type} {R : J → Device} {n : ℕ}
    {y : History A n} {z : Data R n} {δ : ℝ} (h : covered (extend A R) δ (record y z)) :
    sound A δ y ∧ covered R δ z :=
  ⟨⟨fun i => h (.inl i),fun i => h (.inr (.inl i))⟩,fun i => h (.inr (.inr i))⟩

end RenewableSelfRevision.CommissioningExtra
