import RenewableSelfRevision.CountAudit.Gap

/-! A nonzero harmonic value propagates backwards. Its positive maximum
over reachable states occurs in a closed stochastic class. -/
noncomputable section
namespace RenewableSelfRevision.Counting.Changes
open Renewal Matrix Filter Topology Finset
open scoped Classical
variable {S : Type} [Fintype S] {M N : Matrix S S ℝ} {u : S → ℝ} (p : Split M N)
include p

theorem Split.maximum (hu : ∀ i, 0 ≤ u i)
    (h : 0 < ∑ i, u i * remaining M N i) :
    ∃ C : Set S, Class M C ∧ (∃ i ∈ C, reached u M i) ∧ ∃ i ∈ C, ∃ j, N i j < M i j := by
  let v := remaining M N
  let R := univ.filter (reached u M)
  have hr (i : S) : i ∈ R ↔ reached u M i := by simp [R]
  obtain ⟨i,hi,hv⟩ := (weighted_pos hu (fun x => (p.bounds x).1)).mp h
  have hi' : i ∈ R := (hr i).mpr ⟨i,hi,.refl⟩
  obtain ⟨b,hb,hb'⟩ := R.exists_max_image v ⟨i,hi'⟩
  have pos : 0 < v b := hv.trans_le (hb' i hi')
  let A := {x | x ∈ R ∧ v x = v b}
  have closed : stochasticSet M A := by
    rintro x ⟨hx,hx'⟩
    have follow (y) (hy : 0 < M x y) : y ∈ R := by
      obtain ⟨z,hz,hw⟩ := (hr x).mp hx
      exact (hr y).mpr ⟨z,hz,hw.tail hy⟩
    have le (y) (_ : y ∈ univ) : M x y * v y ≤ M x y * v b := by
      rcases (p.pos x y).eq_or_lt with he | hp
      · rw [←he,zero_mul,zero_mul]
      exact mul_le_mul_of_nonneg_left (hb' _ (follow y hp)) hp.le
    have lo : ∑ y, M x y * v y = v b := (p.harmonic x).symm.trans hx'
    have hi : ∑ y, M x y * v b ≤ v b := by
      rw [←sum_mul]
      exact mul_le_of_le_one_left pos.le (p.cap x)
    have he := le_antisymm (sum_le_sum le) (hi.trans lo.ge)
    constructor
    · rw [←sum_mul] at he
      exact mul_right_cancel₀ pos.ne' (he.symm.trans (lo.trans (one_mul _).symm))
    intro y hy
    exact ⟨follow y hy,mul_left_cancel₀ hy.ne' ((sum_eq_sum_iff_of_le le).mp he y (mem_univ _))⟩
  obtain ⟨a,ha,ha'⟩ := bottom (x:=b) M
  have hin : a ∈ A := stays closed (x:=b) ⟨hb,rfl⟩ ha
  let C := {y | follows M a y}
  have ac : a ∈ C := Relation.ReflTransGen.refl
  have hc : Class M C := by
    refine ⟨?_,?_,⟨a,ac⟩⟩
    · exact fun x hx => ⟨(closed x (stays closed hin hx)).1,
        fun _ hxy => Relation.ReflTransGen.tail hx hxy⟩
    exact fun x hx _ hy => Relation.ReflTransGen.trans (ha' x hx) hy
  refine ⟨C,hc,⟨a,ac,(hr a).mp hin.1⟩,?_⟩
  by_contra hn
  have e := p.on_class hc ac
  rw [if_neg hn] at e
  exact pos.ne (e.symm.trans hin.2)

theorem Split.criterion (hu : ∀ i, 0 ≤ u i) :
    (0 < ∑ i, u i * remaining M N i) ↔
    ∃ C : Set S, Class M C ∧ (∃ i ∈ C, reached u M i) ∧ ∃ i ∈ C, ∃ j, N i j < M i j := by
  refine ⟨p.maximum hu,?_⟩
  rintro ⟨C,hc,⟨x,hx,a,ha,e⟩,mark⟩
  have hp : 0 < remaining M N x := by rw [p.on_class hc hx,if_pos mark]; exact zero_lt_one
  have back (y z : S) (path : follows M y z) (hz : 0 < remaining M N z) :
      0 < remaining M N y := by
    induction path using Relation.ReflTransGen.head_induction_on with
    | refl => exact hz
    | @head l m hl _ ih =>
      rw [p.harmonic l]
      exact (weighted_pos (p.pos l) (fun j => (p.bounds j).1)).mpr ⟨m,hl,ih⟩
  exact (weighted_pos hu (fun j => (p.bounds j).1)).mpr ⟨a,ha,back a x e hp⟩

end RenewableSelfRevision.Counting.Changes
