import RenewableSelfRevision.ReturnTime.Race
noncomputable section
namespace RenewableSelfRevision.ReturnTime
open MeasureTheory Set Filter
open scoped ENNReal NNReal Classical
variable {S : Type*} {K Z : Rows S} {π u : Mass S}

theorem finite_dot (hp : ∑' i, π i = 1) (hu : u ≤ 1) : dot π u < ⊤ := by
  apply (dot_mono π hu).trans_lt
  simp [dot,hp]

/-- Equality under strictly positive stationary weights forces each
coordinate of the bounded subharmonic function to be harmonic. -/
theorem equal (hp : ∑' i, π i = 1) (hx : ∀ i, 0 < π i)
    (hs : send π K = π) (hu : u ≤ 1) (he : u ≤ act K u) :
    u = act K u := by
  have hh : dot π (act K u) = dot π u := by rw [←flip,hs]
  ext i
  apply le_antisymm (he i)
  by_contra! h
  have hl := ENNReal.tsum_lt_tsum (finite_dot hp hu).ne
    (fun j => mul_le_mul' (le_refl (π j)) (he j))
    ((ENNReal.mul_lt_mul_left (hx i).ne' (finite_at hp i).ne).mpr h)
  exact hl.ne hh.symm

theorem repeated (hp : ∑' i, π i = 1) (hx : ∀ i, 0 < π i)
    (hs : send π K = π) (hk : ∀ i j, 0 < K i j)
    (hl : Z ≤ K) {x y : S} (ha : Z x y < K x y)
    (hu : u ≤ 1) (he : u = act Z u) : u = 0 := by
  have hm : u ≤ act K u := by
    conv_lhs => rw [he]
    exact fun i => ENNReal.tsum_le_tsum fun j => mul_le_mul' (hl i j) le_rfl
  have hh := equal hp hx hs hu hm
  ext j
  apply le_antisymm _ (zero_le _)
  by_contra! hj
  have hy : 0 < u y := by
    rw [congrFun hh y]
    exact lt_of_lt_of_le (ENNReal.mul_pos (hk y j).ne' hj.ne')
      (ENNReal.le_tsum (f:=fun i => K y i*u i) j)
  have he' : act Z u x < act K u x := by
    have ht : act Z u x < ⊤ := (congrFun he.symm x).trans_lt ((hu x).trans_lt ENNReal.one_lt_top)
    exact ENNReal.tsum_lt_tsum ht.ne (fun k => mul_le_mul' (hl x k) le_rfl)
      ((ENNReal.mul_lt_mul_right hy.ne' ((hu y).trans_lt ENNReal.one_lt_top).ne).mpr ha)
  exact he'.ne ((congrFun he x).symm.trans (congrFun hh x))

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {mark : ℕ → Set Ω}

theorem persistent (hp : ∑' i, π i = 1) (hx : ∀ i, 0 < π i)
    (hs : send π K = π) (hk : ∀ i j, 0 < K i j)
    (hl : Z ≤ K) {x y : S} (ha : Z x y < K x y)
    (hu : u ≤ 1) (he : u = act Z u)
    (v : ℕ → Mass S) (hm : ∀ n : ℕ, μ {w | ∀ m : ℕ, w ∉ mark (n+m)} = dot (v n) u) :
    ∀ᵐ w ∂μ, ∀ n : ℕ, ∃ m : ℕ, w ∈ mark (n+m) := by
  have hz := repeated hp hx hs hk hl ha hu he
  rw [ae_all_iff]
  intro n
  rw [ae_iff]
  simp only [not_exists]
  rw [hm n,hz]
  simp [dot]

end RenewableSelfRevision.ReturnTime
