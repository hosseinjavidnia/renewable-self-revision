import RenewableSelfRevision.WitnessAudit.Fold
noncomputable section
namespace RenewableSelfRevision.WitnessAudit.Reflection
open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped ENNReal NNReal
variable {L x d b : ℝ} {f : ℝ → ℝ}

theorem inside (hL : 0 < L) (hx : x ∈ Ico 0 (2*L)) :
    face hL x = min x (2*L-x) := by
  have hp : 0 < 2*L := by positivity
  have h : toIcoMod hp 0 x = x :=
    (toIcoMod_eq_iff hp).mpr ⟨by simpa using hx,0,by simp⟩
  simp only [face,Function.comp_apply,h,angle]

theorem fixed (hL : 0 < L) (hx : x ∈ Icc 0 L) : face hL x = x := by
  rw [inside hL ⟨hx.1,by linarith [hx.2]⟩,min_eq_left (by linarith [hx.2])]

theorem periodic_face (hL : 0 < L) (z : ℝ) (k : ℤ) :
    face hL (z + k • (2*L)) = face hL z := by simp only [face,Function.comp_apply,toIcoMod_add_zsmul]

theorem even_face (hL : 0 < L) (x : ℝ) : face hL (-x) = face hL x := by
  have hp : 0 < 2*L := by positivity
  let k := toIcoDiv hp 0 x
  let z := toIcoMod hp 0 x
  have hx : z + k • (2*L) = x := toIcoMod_add_toIcoDiv_zsmul hp _ _
  have hz : z ∈ Ico 0 (2*L) := toIcoMod_mem_Ico' hp _
  rw [←hx,neg_add,←neg_smul,periodic_face,periodic_face]
  rcases hz.1.eq_or_lt with he|ht
  · rw [←he,neg_zero]
  have hw : -z + (1:ℤ) • (2*L) = 2*L-z := by rw [one_smul];ring
  rw [←periodic_face hL (-z) 1,hw,inside hL ⟨by linarith [hz.2],by linarith⟩,
    inside hL hz,sub_sub_cancel,min_comm]

theorem project (hL : 0 < L) (x : ℝ) :
    (∀ d, face hL (x+d) = face hL (face hL x+d)) ∨
    (∀ d, face hL (x+d) = face hL (face hL x-d)) := by
  have hp : 0 < 2*L := by positivity
  let k := toIcoDiv hp 0 x
  let z := toIcoMod hp 0 x
  have hx : z + k • (2*L) = x := toIcoMod_add_toIcoDiv_zsmul hp _ _
  have hz : z ∈ Ico 0 (2*L) := toIcoMod_mem_Ico' hp _
  have hu (d : ℝ) : face hL (x+d) = face hL (z+d) := by
    rw [←hx,add_right_comm,periodic_face]
  have he : face hL x = min z (2*L-z) := rfl
  rcases le_total z L with hl|hl
  · left
    intro d
    rw [hu,he,min_eq_left (by linarith)]
  right
  intro d
  rw [hu,he,min_eq_right (by linarith),show 2*L-z-d = -(z+d)+(1:ℤ) • (2*L) by rw [one_smul]; ring,
    periodic_face,even_face]

theorem local_step (hL : 0 < L) (hx : x ∈ Icc 0 L) (hz : x = 0 ∨ x = L → b = 0) :
    ∀ᶠ d : ℝ in 𝓝 0,
      (face hL (x+d)-x)^2 = d^2 ∧ b*(face hL (x+d)-x) = b*d := by
  have hw : ∀ᶠ d : ℝ in 𝓝 0, d ∈ Ioo (-L) L :=
    Ioo_mem_nhds (by linarith) hL
  rcases hx.1.eq_or_lt with he|hl
  · obtain rfl := hz (Or.inl he.symm)
    rw [←he]
    filter_upwards [hw] with d hd
    rw [zero_add,sub_zero,zero_mul,zero_mul]
    rcases le_total 0 d with hd'|hd'
    · rw [fixed hL ⟨hd',hd.2.le⟩];simp
    rw [←even_face hL d,fixed hL ⟨by linarith,by linarith [hd.1]⟩,neg_sq];simp
  rcases hx.2.eq_or_lt with he|hr
  · obtain rfl := hz (Or.inr he)
    rw [he]
    filter_upwards [hw] with d hd
    rw [inside hL ⟨by linarith [hd.1],by linarith [hd.2]⟩,zero_mul,zero_mul]
    rcases le_total 0 d with hd'|hd'
    · rw [min_eq_right (by linarith),show 2*L-(L+d)-L = -d by ring,neg_sq]; simp
    rw [min_eq_left (by linarith),add_sub_cancel_left]; simp
  filter_upwards [Ioo_mem_nhds (show -x < 0 by linarith)
    (show 0 < L-x by linarith)] with d hd
  rw [fixed hL ⟨by linarith [hd.1],by linarith [hd.2]⟩,add_sub_cancel_left]
  simp

end RenewableSelfRevision.WitnessAudit.Reflection
