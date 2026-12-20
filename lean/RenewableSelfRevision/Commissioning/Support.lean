import RenewableSelfRevision.Commissioning.Orientation

noncomputable section
namespace RenewableSelfRevision.Commissioning
open Filter Set Real MeasureTheory Finset RenewableSelfRevision.Learning RenewableSelfRevision.Formation RenewableSelfRevision.Recovery
open RenewableSelfRevision.Recovery.Tape
open scoped ENNReal Classical
local instance : DecidableEq Index := fun _ _ => Classical.propDecidable _
variable {i : Plant} {ε α τ r : ℝ} {n : ℕ} (d : Desk i n ε α τ)
    {g : Pace.Setup n ε α τ} (f : Initial.Fixture g) (A : Bank) (c : Cost α r)

/-- On each history the support cost is shared across the full
padded frame sequence. Neither the bank nor the primer is resampled. -/
def loss (s : Bool) (l k : ℕ) (T β : ℝ) (x : d.Cache) :=
  let v := d.applicant s l x
  let a := (f.bank i k).prob.real (f.credit i k)
  v*(1-a)+v*a*(1-exp (-(β*T))*approved A c)

theorem support (s : Bool) (l : ℕ)
    {k : ℕ} (hk : 0 < k) (hw : radius α k < f.threshold)
    {T β : ℝ} (ht : 0 < T) (hr : 0 < β) (h0 : β*T = 0.0005) :
    let a := (f.bank i k).prob.real (f.credit i k)
    let L := loss d f A c s l k T β
    d.Support s l L ∧ ∀ x, d.startRow s l L x =
      d.applicant s l x*a*exp (-(β*T))*approved A c := by
  intro a L
  let p := exp (-(β*T))
  let lost := fun x => d.applicant s l x*a*(1-p*approved A c)
  have hp : 0 ≤ a := measureReal_nonneg
  have he : a ≤ 1 := measureReal_le_one
  have hu : p ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_pos hr ht).le)
  have hb : 0 ≤ p := (exp_pos _).le
  have ha : α ≤ 0.0005 := by linarith [d.small.2,d.share.2]
  have hv := credit A c
  have hh : 0 ≤ approved A c := by linarith [hv.1]
  have hj : 0 ≤ 1-p*approved A c := sub_nonneg.mpr (mul_le_one₀ hu hh hv.2)
  have hd : 1-p*approved A c ≤ 0.001 := by
    have hl : 1-0.0005 ≤ p := by unfold p;linarith [add_one_le_exp (-(β*T))]
    linarith [mul_le_mul hl (show 1-0.0005 ≤ approved A c by linarith [hv.1])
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

/-- The analyst's covered row is the marginal of the physical
installation from raw reports followed by the applicant frames.
The continuation value V may include the whole later history. -/
theorem one_bank {s old : Bool} (l : ℕ)
    {k : ℕ} (hk : 0 < k) (hw : radius α k < f.threshold)
    {T β : ℝ} (ht : 0 < T) (hr : 0 < β) (h0 : β*T = 0.0005)
    {F : Index → ℝ} (he : r ≤ 0.005) (h : close A r F) (hi : located i s F)
    (ho : i = .exchange → old = s) (x : d.Cache)
    (V : History A c.n → ℝ) (v : ℝ)
    (hv : ∀ z, sound A (α/148) z → V z = v) :
    let a := (f.bank i k).prob.real (f.credit i k)
    let L := loss d f A c s l k T β
    (∑ z, paid A (α/148) z *
      (d.applicant (install i old (read A c.q z)) l x*a*exp (-(β*T))*V z)) =
        d.startRow s l L x*v := by
  intro a L
  rw [(support d f A c s l hk hw ht hr h0).2]
  refine (marginal A c _ (d.applicant s l x*a*exp (-(β*T))*v) ?_).trans ?_
  · intro z hz
    rw [installed he h c hz hi old ho,hv z hz]
  ring

end RenewableSelfRevision.Commissioning
